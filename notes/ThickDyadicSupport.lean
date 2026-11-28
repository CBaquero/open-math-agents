import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# The dyadic part of the exponent of an even unitary perfect number

Let a be the exponent of 2 in n. If at most k of its odd prime divisors do
not divide 2^a+1, then every power of 2 dividing a is O_k(log(a+1)).
In particular a is bounded when it grows at most polynomially in that
power of 2. The proof uses a uniform one-sided gap for finite products
and counts the reciprocal contributions of all seed primes in dyadic blocks.

The abundance identity and the cardinality bound for odd primes come from
the first Erdős 1052 reduction. The elementary product inequality comes
from Erdos1052C7. The following argument applies independently of the
thick-kernel hypotheses.
-/
namespace DyadicSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- A bounded number of factors of the form 1 + 1/d leaves a uniform
gap below 2 whenever their product with a bounded-denominator prefix is below 2. -/
theorem rational_product_gap (k D : ℕ) (hD : 0 < D) :
    ∃ M : ℕ, 0 < M ∧ M ≤ (8*(k+1)*D)^(2^k) ∧ ∀ (N d : ℕ) (U : Finset ℕ) (f : ℕ → ℕ),
      0 < d → d ≤ D → U.card ≤ k → (∀ p ∈ U, 0 < f p) →
      (N:ℚ)/d * ∏ p ∈ U, (1+1/(f p:ℚ)) < 2 →
      (N:ℚ)/d * ∏ p ∈ U, (1+1/(f p:ℚ)) ≤ 2-1/(M:ℚ) := by
  induction k generalizing D with
  | zero =>
    refine ⟨D,hD,by simp; omega,?_⟩
    intro N d U f hd dle card hf h
    have hu : U=∅ := Finset.card_eq_zero.mp (by omega)
    simp only [hu,Finset.prod_empty,mul_one] at h ⊢
    have hq : (0:ℚ)<d := by exact_mod_cast hd
    have n2 : (N:ℚ)<2*d := (div_lt_iff₀ hq).mp h
    have n2' : N < 2*d := by exact_mod_cast n2
    have ge : (N:ℚ)+1 ≤ 2*d := by exact_mod_cast (show N+1 ≤ 2*d by omega)
    have inv := one_div_le_one_div_of_le hq (show (d:ℚ) ≤ D by exact_mod_cast dle)
    have : (N:ℚ)/d ≤ 2-1/d := by rw [le_sub_iff_add_le,←add_div,div_le_iff₀ hq]; linarith
    linarith
  | succ k ih =>
    let X := 8*(k+1)*D
    have x0 : 0 < X := by dsimp [X]; positivity
    obtain ⟨M,hm,mBd,ih'⟩ := ih (D*X) (Nat.mul_pos hD x0)
    let L := max M (2*D)
    have hl : 0<L := hm.trans_le (le_max_left _ _)
    have be : 8*(k+1)*(D*X) = (8*(k+1)*D)^2 := by dsimp [X]; ring
    have mb : M ≤ (8*(k+1+1)*D)^(2^(k+1)) := by
      calc M ≤ _ := mBd
           _ = (8*(k+1)*D)^(2^(k+1)) := by rw [be,←pow_mul,pow_succ 2 k,Nat.mul_comm 2 (2^k)]
           _ ≤ _ := Nat.pow_le_pow_left (by nlinarith) _
    have db : 2*D ≤ (8*(k+1+1)*D)^(2^(k+1)) := by
      have base : 1 ≤ 8*(k+1+1)*D := by change 0 < 8*(k+1+1)*D; positivity
      calc 2*D ≤ 8*(k+1+1)*D := by nlinarith
           _ = (8*(k+1+1)*D)^1 := (pow_one _).symm
           _ ≤ _ := pow_le_pow_right₀ base (Nat.one_le_two_pow)
    refine ⟨L,hl,max_le mb db,?_⟩
    intro N d U f hd dle size hf h
    let g := fun p : ℕ => 1+(1:ℚ)/(f p:ℚ)
    change (N:ℚ)/d * (∏ p ∈ U,g p) < 2 at h
    change (N:ℚ)/d * (∏ p ∈ U,g p) ≤ _
    have hq : (0:ℚ)<d := by exact_mod_cast hd
    by_cases ex : ∃ p ∈ U, f p ≤ X
    · obtain ⟨p,hp,sm⟩ := ex
      have fp := hf p hp
      have fq : (0:ℚ)<f p := by exact_mod_cast fp
      have eq : (N:ℚ)/d * (∏ x ∈ U,g x) =
          ((N*(f p+1):ℕ):ℚ)/(d*f p:ℕ) * ∏ x ∈ U.erase p,g x := by
        rw [←Finset.mul_prod_erase U g hp,←mul_assoc]
        congr 1
        dsimp [g]
        push_cast
        field_simp
      rw [eq] at h ⊢
      have b := ih' (N*(f p+1)) (d*f p) (U.erase p) f (Nat.mul_pos hd fp)
        (Nat.mul_le_mul dle sm) (by rw [Finset.card_erase_of_mem hp]; omega)
        (fun x hx => hf x (Finset.mem_erase.mp hx).2) h
      have inv := one_div_le_one_div_of_le (show (0:ℚ)<M by exact_mod_cast hm)
        (show (M:ℚ) ≤ L by exact_mod_cast (le_max_left M (2*D)))
      exact b.trans (by linarith)
    · push Not at ex
      have gp : 1 ≤ ∏ p ∈ U,g p := one_le_prod_one_add U (fun p => (1:ℚ)/(f p:ℚ)) (fun _ _ => by positivity)
      have hd0 : 0 ≤ (N:ℚ)/d := by positivity
      have pre : (N:ℚ)/d < 2 := (le_mul_of_one_le_right hd0 gp).trans_lt h
      have n2 : N < 2*d := by exact_mod_cast (div_lt_iff₀ hq).mp pre
      have den : (N:ℚ)+1 ≤ 2*d := by exact_mod_cast (show N+1 ≤ 2*d by omega)
      have pre' : (N:ℚ)/d ≤ 2-1/d := by rw [le_sub_iff_add_le,←add_div,div_le_iff₀ hq]; linarith
      have qq : (0:ℚ)<D := by exact_mod_cast hD
      have inv := one_div_le_one_div_of_le hq (show (d:ℚ)≤D by exact_mod_cast dle)
      have px : (0:ℚ)<X := by exact_mod_cast x0
      have bsum : (∑ p ∈ U, (1:ℚ)/(f p:ℚ)) ≤ 1/(8*D) := by
        calc _ ≤ ∑ _p ∈ U,(1:ℚ)/X := Finset.sum_le_sum (fun p hp =>
                    one_div_le_one_div_of_le px (by exact_mod_cast (ex p hp).le))
             _ = (U.card:ℚ)/X := by simp [div_eq_mul_inv]
             _ ≤ ((k:ℚ)+1)/X := by gcongr; exact_mod_cast size
             _ = _ := by dsimp [X]; push_cast; field_simp
      have prod := one_sub_sum_mul_prod_le U (fun p => (1:ℚ)/(f p:ℚ)) (fun _ _ => by positivity)
      change (1-_) * (∏ p ∈ U,g p) ≤ 1 at prod
      have bprod := mul_le_mul_of_nonneg_right (sub_le_sub_left bsum 1) (by linarith : 0 ≤ ∏ p ∈ U,g p)
      have h1 : (1-(1:ℚ)/(8*D)) * (∏ p ∈ U,g p) ≤ 1 := bprod.trans prod
      have pos : 0 < 1-(1:ℚ)/(8*D) := by
        have : (1:ℚ) ≤ D := by exact_mod_cast hD
        rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith
      have prodle : ∏ p ∈ U,g p ≤ 1/(1-(1:ℚ)/(8*D)) := by
        rw [le_div_iff₀ pos,mul_comm]; exact h1
      have b := mul_le_mul (show (N:ℚ)/d ≤ 2-1/D by linarith) prodle (by linarith) (by linarith)
      have num : (2-1/(D:ℚ))*(1/(1-1/(8*D))) ≤ 2-1/(2*D) := by
        rw [mul_one_div,div_le_iff₀ pos]
        field_simp
        nlinarith [show (1:ℚ) ≤ D by exact_mod_cast hD]
      have il := one_div_le_one_div_of_le (show (0:ℚ)<(2*D:ℕ) by exact_mod_cast Nat.mul_pos (by decide : 0<2) hD)
        (show ((2*D:ℕ):ℚ) ≤ L by exact_mod_cast (le_max_right M (2*D)))
      push_cast at il
      exact (b.trans num).trans (by linarith)


theorem seed_progression {p t a : ℕ} (hp : p.Prime) (hp2 : p≠2) (hd : 2^t ∣ a)
    (hseed : p ∣ 2^a+1) : 2^t ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (2:ZMod p)≠0 := fun hz => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
  have neg : (2:ZMod p)^a = -1 := by
    have he := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hseed
    push_cast at he
    exact eq_neg_of_add_eq_zero_left he
  obtain ⟨u,eq⟩ := hd
  let v : ZMod p := (2:ZMod p)^u
  have vp : v^(2^t) = -1 := by simpa [v,←pow_mul,Nat.mul_comm u,←eq] using neg
  have hn1 : v^(2^t) ≠ 1 := by rw [vp]; intro e; apply hn; linear_combination -e
  have hv1 : v^(2^(t+1)) = 1 := by rw [pow_succ,pow_mul,vp]; norm_num
  have ord : orderOf v=2^(t+1) := orderOf_eq_prime_pow hn1 hv1
  have go : 2^(t+1) ∣ orderOf (2:ZMod p) := ord ▸ orderOf_pow_dvd (x := (2:ZMod p)) u
  exact (pow_dvd_pow 2 (Nat.le_succ t)).trans (go.trans (ZMod.orderOf_dvd_card_sub_one hn))

/-- Each block [2^j,2^(j+1)) contributes at most 1 to the reciprocal sum. -/
private theorem low_reciprocals (j : ℕ) (V : Finset ℕ) (hp : ∀ x ∈ V, 0<x)
    (bound : ∀ x ∈ V, x < 2^j) : ∑ x ∈ V, (1:ℚ)/x ≤ j := by
  induction j generalizing V with
  | zero =>
    have he : V=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have := hp x hx; have := bound x hx; simp only [pow_zero] at *; omega)
    simp [he]
  | succ j ih =>
    let B := 2^j
    have b0 : 0<B := Nat.two_pow_pos _
    let W := V.filter (fun x => x<B)
    have sub : W ⊆ V := Finset.filter_subset _ _
    have lo := ih W (fun x h => hp x (sub h)) (fun x h => (Finset.mem_filter.mp h).2)
    have bin (x : ℕ) (h : x ∈ V \ W) : B ≤ x ∧ x < B+B := by
      obtain ⟨xV,xW⟩ := Finset.mem_sdiff.mp h
      have notlo : ¬ x<B := fun e => xW (Finset.mem_filter.mpr ⟨xV,e⟩)
      have b := bound x xV
      rw [pow_succ] at b
      change 2^j ≤ x ∧ x < 2^j+2^j
      change ¬x<2^j at notlo
      omega
    have size : (V \ W).card ≤ B := by
      calc _ ≤ (Finset.range B).card := Finset.card_le_card_of_injOn (fun x => x-B)
             (fun x h => Finset.mem_range.mpr (by change x-B<B; obtain ⟨lo,hi⟩ := bin x h; omega))
             (fun x hx y hy eq => by have := bin x hx; have := bin y hy; dsimp at eq; omega)
           _ = B := Finset.card_range B
    have br : (0:ℚ)<B := by exact_mod_cast b0
    have high : (∑ x ∈ V \ W,(1:ℚ)/x) ≤ 1 := by
      calc _ ≤ ∑ _x ∈ V \ W,(1:ℚ)/B := Finset.sum_le_sum (fun x hx =>
               one_div_le_one_div_of_le br (by exact_mod_cast (bin x hx).1))
           _ = ((V \ W).card:ℚ)/B := by simp [div_eq_mul_inv]
           _ ≤ 1 := by rw [div_le_iff₀ br,one_mul]; exact_mod_cast size
    rw [←Finset.sum_sdiff sub]
    push_cast
    linarith only [high,lo]

theorem reciprocal_log_packing {Q : Finset ℕ} {s A : ℕ} (hs : 0<s)
    (hq : ∀ p ∈ Q, 1<p ∧ s ∣ p-1) (bound : Q.card ≤ A) :
    ∑ p ∈ Q,(1:ℚ)/p ≤ ((A.log2:ℚ)+2)/s := by
  let d := fun p : ℕ => (p-1)/s
  let V := Q.image d
  have eq (p) (hp : p ∈ Q) : d p*s=p-1 := Nat.div_mul_cancel (hq p hp).2
  have dp (p) (hp : p ∈ Q) : 0<d p := by
    have h := eq p hp
    have := (hq p hp).1
    by_contra! h0
    have zero : d p=0 := by omega
    rw [zero,zero_mul] at h
    omega
  have pos (x) (hx : x ∈ V) : 0<x := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact dp p hp
  have inj : Set.InjOn d Q := fun x hx y hy he => by
    have e := congrArg (fun b : ℕ => b*s) he
    change d x*s=d y*s at e
    rw [eq x hx,eq y hy] at e
    have := (hq x hx).1
    have := (hq y hy).1
    omega
  let j := A.log2+1
  let W := V.filter (fun x => x<2^j)
  have sub : W ⊆ V := Finset.filter_subset _ _
  have lo := low_reciprocals j W (fun x h => pos x (sub h)) (fun x h => (Finset.mem_filter.mp h).2)
  have size : (V \ W).card ≤ 2^j := (Finset.card_le_card Finset.sdiff_subset).trans
    (Finset.card_image_le.trans (bound.trans Nat.lt_log2_self.le))
  have high : (∑ x ∈ V \ W,(1:ℚ)/x) ≤ 1 := by
    have powpos : (0:ℚ)<(2^j:ℕ) := by positivity
    calc _ ≤ ∑ _x ∈ V \ W,(1:ℚ)/(2^j:ℕ) := Finset.sum_le_sum (fun x hx => by
           obtain ⟨xV,xW⟩ := Finset.mem_sdiff.mp hx
           have notlo : ¬ x<2^j := fun he => xW (Finset.mem_filter.mpr ⟨xV,he⟩)
           exact one_div_le_one_div_of_le powpos (by exact_mod_cast (show 2^j ≤ x by omega)))
         _ = ((V \ W).card:ℚ)/(2^j:ℕ) := by simp [div_eq_mul_inv]
         _ ≤ 1 := by rw [div_le_iff₀ powpos,one_mul]; exact_mod_cast size
  have vh : (∑ x ∈ V,(1:ℚ)/x) ≤ (A.log2:ℚ)+2 := by
    rw [←Finset.sum_sdiff sub]
    change (∑ x ∈ W,(1:ℚ)/x) ≤ ((A.log2+1:ℕ):ℚ) at lo
    push_cast at lo
    linarith only [lo,high]
  have sq : (0:ℚ)<s := by exact_mod_cast hs
  rw [le_div_iff₀ sq,Finset.sum_mul]
  calc (∑ p ∈ Q, (1/(p:ℚ))*s) ≤ ∑ p ∈ Q, (1:ℚ)/(d p:ℕ) := Finset.sum_le_sum (fun p hp => by
         have pr : (0:ℚ)<p := by exact_mod_cast (Nat.zero_lt_of_lt (hq p hp).1)
         have dq : (0:ℚ)<(d p:ℕ) := by exact_mod_cast dp p hp
         have le' : d p*s ≤ p := (eq p hp).le.trans (Nat.sub_le _ _)
         rw [one_div_mul_eq_div,div_le_div_iff₀ pr dq,one_mul,mul_comm]
         exact_mod_cast le')
       _ = ∑ x ∈ V,(1:ℚ)/x := (Finset.sum_image (f := fun v : ℕ => (1:ℚ)/v) inj).symm
       _ ≤ _ := vh

open OMA.R_Erdos1052_erdos_1052_R1

private theorem abundance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1+(1:ℚ)/(p^n.factorization p:ℕ)) = 2 := by
  have fn (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < p^n.factorization p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have val : ∀ p ∈ n.primeFactors, (1+(1:ℚ)/(p^n.factorization p:ℕ)) =
      ((1+p^n.factorization p:ℕ):ℚ)/(p^n.factorization p:ℕ) := fun p hp => by
    have pos : (0:ℚ)<(p^n.factorization p:ℕ) := by exact_mod_cast fn p hp
    rw [Nat.cast_add,Nat.cast_one,add_div,div_self (ne_of_gt pos),add_comm]
  rw [Finset.prod_congr rfl val,Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,
    prod_eq_two_mul h,prod_primeFactors_pow_self h.2.ne',Nat.cast_mul,Nat.cast_ofNat]
  field_simp [show (n:ℚ)≠0 by exact_mod_cast h.2.ne']

/-- If at most k odd prime divisors of an even unitary perfect n lie outside
2^a+1, then every dyadic divisor of a is bounded logarithmically in a. -/
theorem dyadic_divisor_log_bound (k : ℕ) : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ (a t : ℕ), a=padicValNat 2 n → 0<a → 2^t ∣ a →
    (n.primeFactors.filter (fun p => p≠2 ∧ ¬ p ∣ 2^a+1)).card ≤ k →
    2^t ≤ (2*(8*(k+1))^(2^k))*((a+1).log2+3) := by
  obtain ⟨G,hG,gBd,gap⟩ := rational_product_gap k 1 (by decide)
  intro n h a t ha apos divides count
  let s := 2^t
  let u := a/s
  let f := fun p : ℕ => p^n.factorization p
  let x := fun p : ℕ => (1:ℚ)/(f p:ℕ)
  let g := fun p : ℕ => 1+x p
  let W := n.primeFactors.filter (fun p => p≠2 ∧ ¬ p ∣ 2^a+1)
  let T := n.primeFactors \ W
  let Q := T.erase 2
  have hs : 0<s := Nat.two_pow_pos _
  have hsu : s*u=a := Nat.mul_div_cancel' divides
  have Wsub : W ⊆ n.primeFactors := Finset.filter_subset _ _
  have Tsub : T ⊆ n.primeFactors := Finset.sdiff_subset
  have Qsub : Q ⊆ T := Finset.erase_subset _ _
  have fpos (p) (hp : p ∈ n.primeFactors) : 0 < f p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have xp (p : ℕ) : 0 ≤ x p := by dsimp [x]; positivity
  have bal : (∏ p ∈ T,g p)*(∏ p ∈ W,g p)=2 := (Finset.prod_sdiff Wsub).trans (abundance h)
  have h2 : 2 ∈ T := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_of_one_le_padicValNat (by omega),h.2.ne'⟩,?_⟩
    simp [W]
  have tprod : 1 < ∏ p ∈ T,g p := by
    have a1 := one_le_prod_one_add Q x (fun p _ => xp p)
    have x2 : 0<x 2 := by dsimp [x]; exact div_pos (by norm_num) (by exact_mod_cast fpos 2 (Tsub h2))
    rw [←Finset.mul_prod_erase T g h2]
    change 1 < (1+x 2)*(∏ p ∈ Q, (1+x p))
    nlinarith [mul_le_mul_of_nonneg_left a1 x2.le]
  have wpos : 1 ≤ ∏ p ∈ W,g p := one_le_prod_one_add W x (fun p _ => xp p)
  have wlt : ∏ p ∈ W,g p < 2 := by nlinarith [mul_lt_mul_of_pos_right tprod (by linarith : 0 < ∏ p ∈ W,g p)]
  have wg := gap 1 1 W f (by decide) (by decide) count (fun p hp => fpos p (Wsub hp))
  simp only [Nat.cast_one,div_one,one_mul] at wg
  have wle : ∏ p ∈ W,g p ≤ 2-1/(G:ℚ) := wg wlt
  have lower : 1/(G:ℚ) ≤ 2*∑ p ∈ T,x p := by
    have h1 := one_sub_sum_mul_prod_le T x (fun p _ => xp p)
    change (1-_) * (∏ p ∈ T,g p) ≤ 1 at h1
    have h2' := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ ∏ p ∈ W,g p)
    rw [mul_assoc,bal,one_mul] at h2'
    linarith
  have qp (p) (hp : p ∈ Q) : p.Prime ∧ p≠2 ∧ p ∣ 2^a+1 := by
    obtain ⟨ne,tm⟩ := Finset.mem_erase.mp hp
    obtain ⟨pf,nw⟩ := Finset.mem_sdiff.mp tm
    exact ⟨Nat.prime_of_mem_primeFactors pf,ne,by_contra (fun nd => nw (Finset.mem_filter.mpr ⟨pf,ne,nd⟩))⟩
  have qc : Q.card ≤ s*u+1 := by
    have sub : Q ⊆ n.primeFactors.filter (fun p => p≠2) := fun p hp =>
      Finset.mem_filter.mpr ⟨Tsub (Qsub hp),(qp p hp).2.1⟩
    rw [hsu,ha]; exact (Finset.card_le_card sub).trans (card_odd_primeFactors_le h)
  have cp : Q.card ≤ a+1 := hsu ▸ qc
  have pack := reciprocal_log_packing hs (fun p hp => ⟨(qp p hp).1.one_lt,
      seed_progression (qp p hp).1 (qp p hp).2.1 divides (qp p hp).2.2⟩) cp
  have point (p) (hp : p ∈ Q) : x p ≤ 1/(p:ℚ) := by
    have pf := Tsub (Qsub hp)
    have hp' := (qp p hp).1
    have he := hp'.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    have ge : p ≤ f p := by
      change p ≤ p^n.factorization p
      simpa using (pow_le_pow_right₀ hp'.one_le (show 1≤n.factorization p by omega))
    exact one_div_le_one_div_of_le (by exact_mod_cast hp'.pos) (by exact_mod_cast ge)
  have qs := (Finset.sum_le_sum point).trans pack
  have power : s ≤ f 2 := by
    have ee : n.factorization 2 = a := ha ▸ Nat.factorization_def n Nat.prime_two
    change s ≤ 2^n.factorization 2
    rw [ee]
    exact (Nat.le_of_dvd apos divides).trans (Nat.lt_two_pow_self.le)
  have bin : x 2 ≤ 1/(s:ℚ) := one_div_le_one_div_of_le (by exact_mod_cast hs) (by exact_mod_cast power)
  rw [←Finset.sum_erase_add T x h2] at lower
  change 1/(G:ℚ) ≤ 2*((∑ p ∈ Q,x p)+x 2) at lower
  have gpos : (0:ℚ)<G := by exact_mod_cast hG
  have spos : (0:ℚ)<s := by exact_mod_cast hs
  have divs : 1/(G:ℚ) ≤ (2*((((a+1).log2:ℕ):ℚ)+3))/s := by
    have ee : (2*((((a+1).log2:ℕ):ℚ)+3))/s =
        2*(((((a+1).log2:ℕ):ℚ)+2)/s+1/s) := by ring
    rw [ee]
    linarith only [lower,qs,bin]
  rw [div_le_div_iff₀ gpos spos,one_mul] at divs
  have sharp : s ≤ (2*G)*((a+1).log2+3) := by exact_mod_cast (show (s:ℚ) ≤ (2*G)*(((((a+1).log2:ℕ):ℚ))+3) by linarith only [divs])
  simp only [mul_one] at gBd
  exact sharp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 gBd))
private theorem sq_le_two_pow {t : ℕ} (ht : 4 ≤ t) : t*t ≤ 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith [show 4*t ≤ t*t from Nat.mul_le_mul_right t ht]

/-- Fixed polynomial growth in the dyadic divisor, together with a bound on
the number of odd prime factors outside the seed, bounds the whole exponent. -/
theorem bounded_on_polynomial_rays (k B : ℕ) :
    ∃ A : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ (a t : ℕ), a=padicValNat 2 n → 0<a → 2^t ∣ a → a ≤ (2^t)^B →
    (n.primeFactors.filter (fun p => p≠2 ∧ ¬ p ∣ 2^a+1)).card ≤ k → a ≤ A := by
  let C := 2*(8*(k+1))^(2^k)
  have hC := dyadic_divisor_log_bound k
  let T := 4+C*(B+4)
  refine ⟨(2^T)^B,?_⟩
  intro n hn a t ha hp hd pol count
  have s : 2^t ≤ C*((a+1).log2+3) := hC n hn a t ha hp hd count
  have lg : (a+1).log2 ≤ t*B+1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.log2_lt (by omega)]
    rw [←pow_mul] at pol
    rw [pow_succ,pow_succ]
    have : 0 < 2^(t*B) := Nat.two_pow_pos _
    omega
  have bound : t ≤ T := by
    by_contra! bad
    have t4 : 4 ≤ t := by dsimp [T] at bad; omega
    have t1 : 1 ≤ t := by omega
    have sm : C*(B+4)<t := by dsimp [T] at bad; omega
    have g : (a+1).log2+3 ≤ (B+4)*t := by nlinarith
    have v := s.trans (Nat.mul_le_mul_left C g)
    rw [←Nat.mul_assoc] at v
    have less := Nat.mul_lt_mul_of_pos_right sm (show 0<t by omega)
    have sq := sq_le_two_pow t4
    omega
  exact pol.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) bound) B)

/-- Cardinality estimate from project PR 42857. -/
private lemma card_le_44 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 44 := by
  by_contra hlt
  have hk45 : 45 ≤ S.card := by omega
  have h48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz2 := (hadm1 z hz).2
    have hzq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz2
    have hk45q : (45 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk45
    have hden1 : (0 : ℚ) < (z : ℚ) := by linarith
    have hden2 : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [le_div_iff₀ hden2]
    have hmul : (1 + 48 / (z : ℚ)) * ((z : ℚ) - 2 - (S.card : ℚ)) =
        (z : ℚ) + 46 - (S.card : ℚ) - 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by
      field_simp
      ring
    rw [hmul]
    have h48z : 0 ≤ 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by positivity
    linarith
  have hprod48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := h48.trans hadm2
  have hscale := prod_one_add_mul_le S (fun z => 48 / (z : ℚ)) (5 / 48)
    (by norm_num) (by norm_num) (fun z _ => by positivity)
  have heq : ∏ z ∈ S, (1 + (5 : ℚ) / 48 * (48 / (z : ℚ))) = ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
    refine Finset.prod_congr rfl fun z _ => ?_
    ring
  rw [heq] at hscale
  have hbound : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 1 + 5 / 48 * (2101 / 2097 - 1) := by
    linarith [hscale, hprod48]
  linarith

/-- In the thick-kernel family the logarithmic bound only needs to count
simple odd primes outside the seed. The 44 accounts for repeated primes. -/
theorem thick_simple_log_bound {n a t k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : a=padicValNat 2 n) (hp : 0<a) (hd : 2^t ∣ a) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (hsize : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hsimple : (n.primeFactors.filter (fun p => p≠2 ∧ ¬ p^2 ∣ n ∧ ¬ p ∣ 2^a+1)).card ≤ k) :
    2^t ≤ (2*(8*(k+44+1))^(2^(k+44)))*((a+1).log2+3) := by
  let U := n.primeFactors.filter (fun p => p≠2 ∧ ¬ p ∣ 2^a+1)
  let V := n.primeFactors.filter (fun p => p≠2 ∧ ¬ p^2 ∣ n ∧ ¬ p ∣ 2^a+1)
  have sub : U ⊆ V ∪ S := by
    intro p hm
    obtain ⟨pf,ne,nd⟩ := Finset.mem_filter.mp hm
    by_cases sq : p^2 ∣ n
    · exact Finset.mem_union_right _ ((hS p).mpr ⟨Nat.prime_of_mem_primeFactors pf,ne,sq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pf,ne,sq,nd⟩)
  have count : U.card ≤ k+44 := (Finset.card_le_card sub).trans
    ((Finset.card_union_le V S).trans (Nat.add_le_add hsimple (card_le_44 hsize hadm hthick)))
  exact dyadic_divisor_log_bound (k+44) n h a t ha hp hd count

end DyadicSupport
