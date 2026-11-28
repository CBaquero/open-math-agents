import Mathlib

/-!
A simple supplier step sends q to 2^j*q-1. For a sequence of positive shifts,
the affine identity recovers a second base B modulo the last donor from the
initial equation q+1=2^k. When the donor divides the seed 2^a+1, powers of 2
modulo the donor have period dividing 2a. A square grid of integers 2^i*B^j
then bounds the donor by (2B)^floor(sqrt(2a)). The argument uses only the
oddness of B and B>1 to distinguish the grid entries as integers.

For an arbitrary bounded family of these shifts, prime counting bounds the
sum of all leaf exponents by o(a). Thus a fixed positive share of the
two-adic budget from such leaves forces bounded a. The product theorem
also places distinct terminal primes of a fixed path in an explicit gcd.
-/
open Finset
namespace MersennePathBound

/-- Read the shifts from the terminal donor back to the initial Mersenne prime. -/
def offset : List ℕ → ℕ
  | [] => 1
  | j :: js => 2^j * offset js + 1

def donor : List ℕ → ℕ → ℕ
  | [], q => q
  | j :: js, q => 2^j * donor js q - 1

theorem offset_pos (js : List ℕ) : 0 < offset js := by
  cases js <;> simp [offset]

theorem donor_ge {q : ℕ} (qp : 0<q) (js : List ℕ) (hj : ∀ j ∈ js, 0<j) :
    q ≤ donor js q := by
  induction js with
  | nil => simp [donor]
  | cons j js ih =>
    have tail := ih (fun i hi => hj i (by simp [hi]))
    have ht : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (hj j (by simp))
    change q ≤ 2^j * donor js q - 1
    have m := Nat.mul_le_mul ht tail
    omega

theorem donor_affine {q k : ℕ} (form : q+1=2^k) (qp : 0<q)
    (js : List ℕ) (hj : ∀ j ∈ js, 0<j) :
    donor js q + offset js = 2^(k+js.sum) := by
  induction js with
  | nil => simpa [donor,offset] using form
  | cons j js ih =>
    have ok : ∀ i ∈ js, 0 < i := fun i hi => hj i (by simp [hi])
    have pos : 0 < 2^j * donor js q := Nat.mul_pos (by positivity) (qp.trans_le (donor_ge qp js ok))
    change 2^j*donor js q-1+(2^j*offset js+1) = 2^(k+(j::js).sum)
    rw [List.sum_cons,show k+(j+js.sum)=j+(k+js.sum) by omega,pow_add,← ih ok,mul_add]
    omega

theorem proper_offset {js : List ℕ} (ne : js≠[]) (hj : ∀ j ∈ js, 0<j) :
    Odd (offset js) ∧ 1<offset js := by
  cases js with
  | nil => contradiction
  | cons j js =>
    have hv : 0<j := hj j (by simp)
    exact ⟨((even_two.pow_of_ne_zero hv.ne').mul_right (offset js)).add_one,
      by change 1 < 2^j*offset js+1; have := Nat.mul_pos (Nat.two_pow_pos j) (offset_pos js); omega⟩

theorem grid_unique {B : ℕ} (odd : Odd B) (big : 1<B) {i j r s : ℕ}
    (eq : 2^i * B^j = 2^r * B^s) : i=r ∧ j=s := by
  have vb (n : ℕ) : (B^n).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr (odd.pow : Odd (B^n))) (even_iff_two_dvd.mpr h))
  have cmp := congrArg (fun x : ℕ => x.factorization 2) eq
  simp only [Nat.factorization_mul (Nat.two_pow_pos _).ne' (pow_ne_zero _ odd.pos.ne'),
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,vb,Nat.add_zero] at cmp
  refine ⟨cmp,?_⟩
  rw [cmp] at eq
  exact (Nat.pow_right_inj big).mp (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq)

theorem terminal_bound {a p B v : ℕ} (ha : 0<a) (hb : 1<B) (odd : Odd B)
    (form : p+B=2^v) (seed : p∣2^a+1) :
    p ≤ (2*B)^(Nat.sqrt (2*a)) := by
  let n := Nat.sqrt (2*a)
  let x : ZMod p := 2
  have neg : x^a = -1 := by
    change (2:ZMod p)^a = -1
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  have per : x^(2*a)=1 := by rw [Nat.mul_comm,pow_mul,neg,neg_one_sq]
  have bb : (B:ZMod p)=x^v := by
    have z := congrArg (fun u : ℕ => (u:ZMod p)) form
    push_cast at z
    simpa [x] using z
  let ord := orderOf x
  have dvd : ord ∣ 2*a := orderOf_dvd_of_pow_eq_one per
  have op := Nat.pos_of_dvd_of_pos dvd (by omega : 0<2*a)
  have cap := Nat.le_of_dvd (by omega : 0<2*a) dvd
  let grid := range (n+1) ×ˢ range (n+1)
  let f := fun z : ℕ × ℕ => (z.1+v*z.2)%ord
  by_contra! large
  change (2*B)^n<p at large
  have upper {z : ℕ × ℕ} (mem : z∈grid) : 2^z.1*B^z.2<p := by
    obtain ⟨h1,h2⟩ := mem_product.mp mem
    have e1 := Nat.le_of_lt_succ (mem_range.mp h1)
    have e2 := Nat.le_of_lt_succ (mem_range.mp h2)
    rw [mul_pow] at large
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) e1)
      (Nat.pow_le_pow_right odd.pos e2)) large
  have rem (z : ℕ × ℕ) : ((2^z.1*B^z.2:ℕ):ZMod p) = x^(f z) := by
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,bb,← pow_mul]
    change x^z.1*x^(v*z.2)=x^(f z)
    rw [← pow_add]
    exact (pow_mod_orderOf x _).symm
  have cards := card_le_card_of_injOn (s:=grid) (t:=range ord) f
    (fun z _ => mem_range.mpr (Nat.mod_lt _ op)) (by
      intro u um z zm eqv
      have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp ((rem u).trans ((congrArg (x^·) eqv).trans (rem z).symm))
      obtain ⟨i,j⟩ := grid_unique odd hb (eq.eq_of_lt_of_lt (upper um) (upper zm))
      exact Prod.ext i j)
  simp only [grid,card_product,card_range] at cards
  have tooMany := Nat.lt_succ_sqrt (2*a)
  change 2*a < (n+1)*(n+1) at tooMany
  omega

theorem exponent_bound {a q k : ℕ} (ha : 0<a) (hq : 0<q) (form : q+1=2^k)
    (js : List ℕ) (ne : js≠[]) (hj : ∀ j ∈ js, 0<j) (seed : donor js q ∣ 2^a+1) :
    k ≤ 1+(Nat.log 2 (2*offset js)+1)*(2*a).sqrt := by
  obtain ⟨od,big⟩ := proper_offset ne hj
  have pbound := terminal_bound ha big od (donor_affine form hq js hj) seed
  let n := (2*a).sqrt
  have dom := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) (2*offset js)).le n
  rw [← pow_mul] at dom
  have le := (donor_ge hq js hj).trans (pbound.trans dom)
  change q ≤ 2^((Nat.log 2 (2*offset js)+1)*n) at le
  change k ≤ 1+(Nat.log 2 (2*offset js)+1)*n
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [← form,add_comm 1,pow_succ]
  omega

end MersennePathBound
open Finset
namespace MersennePathBound

theorem gcd_certificate {a p B v : ℕ} (form : p+B=2^v) (seed : p∣2^a+1) :
    p ∣ (2^(2*a)-1).gcd (B^(2*a)-1) := by
  have neg : (2:ZMod p)^a = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  have per : (2:ZMod p)^(2*a)=1 := by rw [Nat.mul_comm,pow_mul,neg,neg_one_sq]
  have bb : (B:ZMod p)=(2:ZMod p)^v := by
    have z := congrArg (fun u : ℕ => (u:ZMod p)) form
    push_cast at z
    simpa using z
  have one : (B:ZMod p)^(2*a)=1 := by
    rw [bb,← pow_mul,Nat.mul_comm v _,pow_mul,per,one_pow]
  have d {b : ℕ} (h : (b:ZMod p)^(2*a)=1) : p ∣ b^(2*a)-1 := by
    apply Nat.ModEq.dvd' (a:=1)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact h.symm
  exact Nat.dvd_gcd (d per) (d one)

theorem path_product {a : ℕ} (ha : 0<a) (js : List ℕ) (ok : ∀ j ∈ js, 0<j) (T : Finset ℕ)
    (prime : ∀ k ∈ T, (donor js (mersenne k)).Prime)
    (positive : ∀ k ∈ T, 0<k) (seeds : ∀ k ∈ T, donor js (mersenne k) ∣ 2^a+1) :
    let G := (2^(2*a)-1).gcd ((offset js)^(2*a)-1)
    (∏ k ∈ T, donor js (mersenne k)) ∣ G ∧ (∏ k ∈ T, mersenne k) ≤ G := by
  intro G
  let f := fun k => donor js (mersenne k)
  have affine k (hk : k∈T) := donor_affine (succ_mersenne k) (mersenne_pos.mpr (positive k hk)) js ok
  have inj : Set.InjOn f T := by
    intro k km l lm eq
    have x := affine k km
    change donor js (mersenne k)=donor js (mersenne l) at eq
    rw [eq,affine l lm] at x
    have := (Nat.pow_right_inj (by decide : 1<2)).mp x
    omega
  have g0 : 0<G := Nat.gcd_pos_of_pos_left _ (by
    apply Nat.sub_pos_of_lt
    exact one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : 2*a≠0))
  have subset : T.image f ⊆ G.primeFactors := by
    intro p h
    obtain ⟨k,km,rfl⟩ := mem_image.mp h
    exact Nat.mem_primeFactors.mpr ⟨prime k km,gcd_certificate (affine k km) (seeds k km),g0.ne'⟩
  have dv := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) subset).trans (Nat.prod_primeFactors_dvd G)
  rw [prod_image inj] at dv
  refine ⟨dv,le_trans (prod_le_prod' ?_) (Nat.le_of_dvd g0 dv)⟩
  intro k km
  exact donor_ge (mersenne_pos.mpr (positive k km)) js ok
end MersennePathBound
open Finset
namespace MersennePathBound

theorem prime_density (L : ℕ) : ∃ N : ℕ, ∀ n ≥ N, L*n.primeCounting ≤ n := by
  obtain ⟨u,hu⟩ := Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  obtain ⟨v,hv⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (3*(L+1:ℝ)))
  refine ⟨⌈max u v⌉₊,?_⟩
  intro n hn
  have floorLe : max u v ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have logBig := hv (n:ℝ) ((le_max_right _ _).trans floorLe)
  have ct := hu (n:ℝ) ((le_max_left _ _).trans floorLe)
  rw [Nat.floor_natCast] at ct
  have pos : 0<Real.log n := by linarith [(by positivity : (0:ℝ)≤L)]
  have num := (le_div_iff₀ pos).mp ct
  have C : Real.log 4+1 ≤ 3 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have top := num.trans (mul_le_mul_of_nonneg_right C (by positivity))
  have bottom := mul_le_mul_of_nonneg_left logBig (by positivity : 0≤(n.primeCounting:ℝ))
  have done : (L:ℝ)*n.primeCounting ≤ n := by nlinarith [(by positivity : (0:ℝ)≤n.primeCounting)]
  exact_mod_cast done

/-- Uniform over all sets of prime exponents ending on the seed, for any
collection of paths with offset at most Z. The sum is little-o of a. -/
theorem negligible (Z L : ℕ) : ∃ A : ℕ, ∀ a ≥ A, ∀ T : Finset ℕ,
    (∀ k ∈ T, k.Prime ∧ ∃ js : List ℕ, js≠[] ∧ (∀ j ∈ js, 0<j) ∧
      offset js ≤ Z ∧ donor js (mersenne k) ∣ 2^a+1) → L*(∑ k ∈ T, k) ≤ a := by
  let C := Nat.log 2 (2*Z)+2
  obtain ⟨N,density⟩ := prime_density (2*C^2*L)
  refine ⟨(N+1)^2,?_⟩
  intro a ha T good
  have a1 : 0<a := (by positivity : 0<(N+1)^2).trans_le ha
  let n := (2*a).sqrt
  have hn : N+1 ≤ n := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
  let U := C*n
  have cpos : 0<C := by dsimp [C]; omega
  have nh : n≤U := Nat.le_mul_of_pos_left _ cpos
  have bound (k : ℕ) (mem : k∈T) : k≤U := by
    obtain ⟨kp,js,ne,sh,cap,sd⟩ := good k mem
    have kbound := exponent_bound a1 (mersenne_pos.mpr kp.pos) (succ_mersenne k) js ne sh sd
    have log_mono := Nat.log_mono_right (b:=2) (Nat.mul_le_mul_left 2 cap)
    have k1 := (Nat.mul_le_mul_right n (Nat.add_le_add_right log_mono 1))
    change k≤1+(Nat.log 2 (2*offset js)+1)*n at kbound
    change k ≤ (Nat.log 2 (2*Z)+2)*n
    nlinarith
  have sz : T.card ≤ U.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (fun k h => Nat.mem_primesLE.mpr ⟨bound k h,(good k h).1⟩)
  have tot : (∑ k ∈ T, k) ≤ U.primeCounting*U := by
    calc (∑ k ∈ T, k) ≤ ∑ _k ∈ T, U := sum_le_sum bound
         _ = T.card*U := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ sz
  have ct := density U (by omega)
  have ct2 := Nat.mul_le_mul_right U ct
  have sq : n*n ≤ 2*a := Nat.sqrt_le _
  have lim : 2*C^2*(L*(U.primeCounting*U)) ≤ 2*C^2*a := by
    calc 2*C^2*(L*(U.primeCounting*U)) = (2*C^2*L*U.primeCounting)*U := by ring
         _ ≤ U*U := ct2
         _ = C^2*(n*n) := by dsimp [U]; ring
         _ ≤ C^2*(2*a) := Nat.mul_le_mul_left _ sq
         _ = _ := by ring
  exact (Nat.mul_le_mul_left L tot).trans
    (Nat.le_of_mul_le_mul_left lim (by positivity : 0<2*C^2))

end MersennePathBound
open Finset
namespace MersennePathBound

theorem bounded_if_positive_share (Z L C : ℕ) : ∃ A : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
    (∀ k ∈ T, k.Prime ∧ ∃ js : List ℕ, js≠[] ∧ (∀ j ∈ js, 0<j) ∧
      offset js ≤ Z ∧ donor js (mersenne k) ∣ 2^a+1) →
    a ≤ C+L*(∑ k ∈ T,k) → a≤A := by
  obtain ⟨N,small⟩ := negligible Z (2*L)
  refine ⟨max N (2*C),?_⟩
  intro a T ok share
  by_cases hn : N ≤ a
  · have two := small a hn T ok
    rw [mul_assoc] at two
    omega
  · omega
end MersennePathBound
