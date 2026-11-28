import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# Receiver primes at successive powers of three

Write a component exponent as e=c*3^r with 3 not dividing c. For each
j from 1 to r, the component sum has a prime of order 2*3^j for the
base p^c, apart from the first level when the base is 2. The global
inequality counts these primes across components with their multiplicities.

If the binary seed supplies the entire 3-part of n, then at least v3(n)-2
distinct prime divisors have prescribed orders for 2. Team note 209874
and PR 43670 motivate the valuation accounting. The donor classification
is from PR 44023.
-/
namespace DonorTower
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 hiding H1 H2 H3 main

private theorem new_factor {x : ℕ} (h : 2<x) : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q ∣ x^3+1 ∧ ¬ q ∣ x+1 := by
  let k := x-1
  have eq : x=k+1 := by dsimp [k]; omega
  let A := (k+1)*k+1
  have Agt : 3<A := by
    dsimp [A]
    have hk : 2 ≤ k := by omega
    nlinarith [Nat.mul_le_mul hk hk]
  have congr (m : ℕ) : (((k%m)+1)*(k%m)+1)%m = A%m :=
    ((((Nat.mod_modEq k m).add_right 1).mul (Nat.mod_modEq k m)).add_right 1)
  have n2 : ¬2 ∣ A := by
    have tab : ∀ v : Fin 2, ((v.val+1)*v.val+1)%2 ≠ 0 := by decide
    have ti := tab ⟨k%2,Nat.mod_lt _ (by decide)⟩
    exact fun hd => ti ((congr 2).trans (Nat.mod_eq_zero_of_dvd hd))
  have n9 : ¬9 ∣ A := by
    have tab : ∀ v : Fin 9, ((v.val+1)*v.val+1)%9 ≠ 0 := by decide
    have ti := tab ⟨k%9,Nat.mod_lt _ (by decide)⟩
    exact fun hd => ti ((congr 9).trans (Nat.mod_eq_zero_of_dvd hd))
  obtain ⟨q,pq,div,not3⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ q≠3 := by
    by_cases ha : 3 ∣ A
    · obtain ⟨d,hd⟩ := ha
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
      refine ⟨q,hq,hqd.trans (hd ▸ dvd_mul_left d 3),?_⟩
      rintro rfl
      exact n9 (hd ▸ Nat.mul_dvd_mul_left 3 hqd)
    · obtain ⟨q,hq,hqA⟩ := Nat.exists_prime_and_dvd (show A≠1 by omega)
      exact ⟨q,hq,hqA,fun eq => ha (eq ▸ hqA)⟩
  have eq3 : x^3+1 = (x+1)*A := by rw [eq]; dsimp [A]; ring
  have sub : A=(x-2)*(x+1)+3 := by
    obtain ⟨v,hv⟩ : ∃ v, x=v+2 := ⟨x-2,by omega⟩
    have k1 : k=v+1 := by omega
    dsimp [A]; rw [k1,hv,Nat.add_sub_cancel]; ring
  refine ⟨q,pq,fun e => n2 (e ▸ div),not3,eq3 ▸ div.mul_left _,?_⟩
  intro hq
  rw [sub] at div
  have d3 : q ∣ 3 := (Nat.dvd_add_right (hq.mul_left _)).mp div
  exact not3 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp d3)

/-- At level i+1 the new prime has multiplicative order exactly 2*3^(i+1).
The sole excluded input is b=2, i=0, for which 2^3+1=9. -/
theorem primitive_at_three {b i : ℕ} (hb : 2 ≤ b) (ok : b≠2 ∨ 0 < i) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q ∣ b^(3^(i+1))+1 ∧
      orderOf (b : ZMod q) = 2*3^(i+1) ∧ 2*3^(i+1) ∣ q-1 := by
  have xp : 2 < b^(3^i) := by
    by_cases hbi : 2 < b
    · have he : 1 ≤ 3^i := Nat.one_le_pow i 3 (by decide)
      have hpow := Nat.pow_le_pow_right (show 0<b by omega) he
      exact hbi.trans_le (by simpa only [pow_one] using hpow)
    · have hi : 0 < i := ok.resolve_left (by omega)
      have le : 2 ≤ 3^i := (show 2 ≤ 3^1 by decide).trans (pow_le_pow_right₀ (by decide) hi)
      have := Nat.pow_le_pow_left hb 2
      exact (show 2 < b^2 by omega).trans_le (pow_le_pow_right₀ (by omega) le)
  obtain ⟨q,pq,q2,q3,hd,hn⟩ := new_factor xp
  have good : q ∣ b^(3^(i+1))+1 := by simpa only [pow_succ 3 i,pow_mul] using hd
  have : Fact q.Prime := ⟨pq⟩
  have z0 : (2:ZMod q)≠0 := fun hz => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz)))
  have neg : (b:ZMod q)^(3^(i+1)) = -1 := by
    have zz := (ZMod.natCast_eq_zero_iff (b^(3^(i+1))+1) q).mpr good
    push_cast at zz
    exact eq_neg_of_add_eq_zero_left zz
  have ordneg : orderOf (-(b:ZMod q))=3^(i+1) := by
    apply orderOf_eq_prime_pow
    · rw [((by decide : Odd 3).pow).neg_pow]
      intro e
      apply hn
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast
      linear_combination -e
    · rw [((by decide : Odd 3).pow).neg_pow,neg,neg_neg]
  have ordtwo : orderOf (-1:ZMod q)=2 := by
    apply orderOf_eq_prime (by norm_num)
    intro he
    apply z0
    linear_combination -he
  have cop : Nat.Coprime (orderOf (-1:ZMod q)) (orderOf (-(b:ZMod q))) := by
    rw [ordtwo,ordneg]
    exact (show Nat.Coprime 2 3 by decide).pow_right _
  have ord := (Commute.all (-1:ZMod q) (-(b:ZMod q))).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [ordtwo,ordneg] at ord
  simp only [neg_mul_neg,one_mul] at ord
  have nz : (b:ZMod q)≠0 := by
    intro zero
    rw [zero,zero_pow (by positivity : 3^(i+1)≠0)] at neg
    have : (1:ZMod q)=0 := by linear_combination neg
    exact one_ne_zero this
  exact ⟨q,pq,q2,q3,good,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nz⟩


theorem donor_balance {n q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hq : q ≠ 2) :
    ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization q = n.factorization q := by
  have h := congrArg (fun t : ℕ => t.factorization q) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization q =
    (2*n).factorization q at h
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  simpa only [Nat.factorization_prod hne,
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hu.2.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply,
    if_neg (Ne.symm hq), zero_add] using h

theorem incidence_bound {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (A : ℕ → Finset ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2)
    (hA : ∀ p∈n.primeFactors, A p ⊆ Q)
    (hd : ∀ p∈n.primeFactors, ∀ q∈A p, q ∣ 1+p^n.factorization p) :
    ∑ p ∈ n.primeFactors, (A p).card ≤ ∑ q ∈ Q, n.factorization q := by
  calc
    _ = ∑ p ∈ n.primeFactors, ∑ q ∈ Q, (if q ∈ A p then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      have hs : Q.filter (fun q => q ∈ A p) = A p := by
        ext q
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hA p hp h,h⟩⟩
      simp [hs]
    _ = ∑ q ∈ Q, ∑ p ∈ n.primeFactors, (if q ∈ A p then 1 else 0) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← donor_balance hu (hQ q hq).2]
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with hm
      · exact (hQ q hq).1.factorization_pos_of_dvd (by positivity) (hd p hp q hm)
      · exact Nat.zero_le _


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)


/-- A seed b^(3^r)+1 has separate receivers at all levels i+1 above
the cutoff. Primes from different levels have different orders. -/
theorem receiver_set {b r l w : ℕ} (hb : 2 ≤ b) (start : l ≥ w)
    (ok : b≠2 ∨ 1 ≤ l) :
    ∃ T : Finset ℕ, T.card=r-l ∧ ∀ q ∈ T, q.Prime ∧ q≠2 ∧ q≠3 ∧
      q ∣ b^(3^r)+1 ∧ 2*3^(w+1) ∣ q-1 ∧
      ∃ i, l ≤ i ∧ i < r ∧ orderOf (b:ZMod q)=2*3^(i+1) := by
  classical
  let I := Finset.Ico l r
  have wit (i : ℕ) (h : i ∈ I) := primitive_at_three (i := i) hb (ok.imp_right
    (fun h1 => h1.trans (Finset.mem_Ico.mp h).1))
  let F := fun i => if h : i ∈ I then Classical.choose (wit i h) else 1
  let ordAt := fun q : ℕ => orderOf (b:ZMod q)
  have spec (i) (hi : i ∈ I) : (F i).Prime ∧ F i ≠ 2 ∧ F i ≠ 3 ∧
      F i ∣ b^(3^(i+1))+1 ∧ ordAt (F i)=2*3^(i+1) ∧ 2*3^(i+1) ∣ F i-1 := by
    have he : F i=Classical.choose (wit i hi) := dif_pos hi
    rw [he]
    exact Classical.choose_spec (wit i hi)
  have inject : Set.InjOn F I := by
    intro i hi j hj eq
    have h1 := (spec i hi).2.2.2.2.1
    rw [eq,(spec j hj).2.2.2.2.1] at h1
    have pp : 3^(j+1)=3^(i+1) := by omega
    have := Nat.pow_right_injective (by decide : 2 ≤ 3) pp
    omega
  refine ⟨I.image F,(Finset.card_image_of_injOn inject).trans (Nat.card_Ico l r),?_⟩
  intro q hq
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨pq,q2,q3,small,ord,div⟩ := spec i hi
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
  have e : 3^(i+1)*3^(r-(i+1))=3^r := by rw [←pow_add,show i+1+(r-(i+1))=r by omega]
  have odd : Odd (3^(r-(i+1))) := (by decide : Odd 3).pow
  have lift := odd.nat_add_dvd_pow_add_pow (b^(3^(i+1))) 1
  rw [one_pow,←pow_mul,e] at lift
  have lowdiv := Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (show w+1 ≤ i+1 by omega))
  exact ⟨pq,q2,q3,small.trans lift,lowdiv.trans div,i,lo,up,ord⟩

/-- Counts separate levels in every prime-power component. A receiver shared
by several components is charged at most its multiplicity in n. -/
theorem total_three_levels {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (w : ℕ) :
    (∑ p ∈ n.primeFactors, ((n.factorization p).factorization 3 - max w (if p=2 then 1 else 0))) ≤
      ∑ q ∈ n.primeFactors.filter (fun q => 2*3^(w+1) ∣ q-1), n.factorization q := by
  classical
  let R := n.primeFactors.filter (fun q => 2*3^(w+1) ∣ q-1)
  have get (p : ℕ) (hp : p ∈ n.primeFactors) :
      ∃ T : Finset ℕ, T.card = (n.factorization p).factorization 3 - max w (if p=2 then 1 else 0) ∧
        T ⊆ R ∧ ∀ q ∈ T, q ∣ 1+p^n.factorization p := by
    let e := n.factorization p
    let r := e.factorization 3
    let c := e/3^r
    let l := max w (if p=2 then 1 else 0)
    have ec : c*3^r=e := Nat.div_mul_cancel (Nat.ordProj_dvd e 3)
    have epos : 0<e := fact_pos hp
    have cpos : 0<c := by
      by_contra! bad
      have z : c=0 := Nat.eq_zero_of_le_zero bad
      rw [z,zero_mul] at ec
      exact (Nat.ne_of_gt epos) ec.symm
    have hpr := (Nat.prime_of_mem_primeFactors hp).two_le
    have bge : p ≤ p^c := by simpa using Nat.pow_le_pow_right (by omega : 0<p) cpos
    have ok : p^c≠2 ∨ 1 ≤ l := by
      by_cases eq : p=2
      · right; simp [l,eq]
      · left; omega
    obtain ⟨T,cardT,props⟩ := receiver_set (r := r) (l := l) (w := w) (hpr.trans bge)
      (le_max_left _ _) ok
    have dd (q) (hq : q∈T) : q ∣ 1+p^e := by
      have div := (props q hq).2.2.2.1
      simpa only [←pow_mul,ec,add_comm 1] using div
    refine ⟨T,cardT,?_,dd⟩
    intro q hq
    obtain ⟨pr,ne,_,_,modq,_⟩ := props q hq
    have qn := dvd_of_dvd_two_mul (cop2 pr ne) (dvd_two_mul_of_src h hp (dd q hq))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,qn,h.2.ne'⟩,modq⟩
  let A := fun p => if h : p∈n.primeFactors then Classical.choose (get p h) else ∅
  have spec (p) (hp : p∈n.primeFactors) : (A p).card = (n.factorization p).factorization 3 -
      max w (if p=2 then 1 else 0) ∧ A p ⊆ R ∧ ∀ q ∈ A p, q ∣ 1+p^n.factorization p := by
    dsimp only [A]; rw [dif_pos hp]; exact Classical.choose_spec (get p hp)
  have cap := incidence_bound h A R (fun q hq => by
    obtain ⟨pf,dd⟩ := Finset.mem_filter.mp hq
    refine ⟨Nat.prime_of_mem_primeFactors pf,?_⟩
    rintro rfl
    have h2 := (dvd_mul_right 2 (3^(w+1))).trans dd
    norm_num at h2) (fun p hp => (spec p hp).2.1) (fun p hp => (spec p hp).2.2)
  rw [Finset.sum_congr rfl (fun p hp => (spec p hp).1)] at cap
  exact cap



/-- Donor classification, from project PR 44023. -/
theorem three_dvd_one_add_pow_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ e % 2 = 1 := by
  constructor
  · intro h3
    by_cases hp3 : p = 3
    · subst hp3
      have h3p : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
      have : 3 ∣ 1 := (Nat.dvd_add_right h3p).mp (by rw [add_comm]; exact h3)
      omega
    · have hne0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
      · have := pmod_one (e := e) h1; omega
      · refine ⟨h2, ?_⟩
        by_contra hne
        have := pmod_two_even (e := e) h2 (by omega)
        omega
  · rintro ⟨h2, ho⟩
    have := pmod_two_odd h2 ho
    omega

/-- The full 3-adic budget. The two terms record the valuations of p+1
and of the exponent at p for each donor, respectively. -/
theorem exact_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 3 = ∑ p ∈ n.primeFactors.filter (fun p => p%3=2 ∧ n.factorization p%2=1),
      ((p+1).factorization 3 + (n.factorization p).factorization 3) := by
  rw [←donor_balance h (by decide : 3≠2),Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  split_ifs with hd
  · have hh : 3 ∣ p+1 := by obtain ⟨hm,_⟩ := hd; omega
    have hn : ¬3 ∣ p := by obtain ⟨hm,_⟩ := hd; omega
    have odd := Nat.odd_iff.mpr hd.2
    have hv := padicValNat.pow_add_pow (by decide : Odd 3) hh hn odd
    simp only [one_pow] at hv
    rw [add_comm 1,Nat.factorization_def _ Nat.prime_three,Nat.factorization_def (p+1) Nat.prime_three,
      Nat.factorization_def (n.factorization p) Nat.prime_three]
    exact hv
  · apply Nat.factorization_eq_zero_of_not_dvd
    exact fun v => hd ((three_dvd_one_add_pow_iff (Nat.prime_of_mem_primeFactors hp) (fact_pos hp)).mp v)

/-- The maximal contribution from the binary seed is equivalent to having no
odd donor, with no upper bound required on the exponent of 3. -/
theorem binary_saturation {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : (padicValNat 2 n)%2=1) :
    n.factorization 3 = 1+(padicValNat 2 n).factorization 3 ↔
    ∀ p ∈ n.primeFactors, p≠2 → p%3=2 → Even (n.factorization p) := by
  let D := n.primeFactors.filter (fun p => p%3=2 ∧ n.factorization p%2=1)
  let f := fun p : ℕ => (p+1).factorization 3+(n.factorization p).factorization 3
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have e2 := Nat.factorization_def n Nat.prime_two
  have d2 : 2 ∈ D := Finset.mem_filter.mpr ⟨h2,by decide,e2 ▸ odd⟩
  have f2 : f 2=1+(padicValNat 2 n).factorization 3 := by
    change (3:ℕ).factorization 3+(n.factorization 2).factorization 3=_
    rw [e2,Nat.prime_three.factorization_self]
  have tot := exact_three h
  change n.factorization 3 = ∑ p ∈ D,f p at tot
  rw [←Finset.sum_erase_add D f d2,f2] at tot
  constructor
  · intro sat p hp pn hm
    apply Nat.even_iff.mpr
    by_contra! ho
    have dp : p ∈ D.erase 2 := Finset.mem_erase.mpr ⟨pn,Finset.mem_filter.mpr ⟨hp,hm,by omega⟩⟩
    have hsum := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) dp
    have p1 : 0 < (p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
    dsimp only [f] at hsum
    change n.factorization 3=(∑ x ∈ D.erase 2,((x+1).factorization 3+(n.factorization x).factorization 3))+
      (1+(padicValNat 2 n).factorization 3) at tot
    omega
  · intro all
    have em : D.erase 2=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp hp
      obtain ⟨pf,mod,odd'⟩ := Finset.mem_filter.mp m
      have ev := Nat.even_iff.mp (all p pf ne mod)
      omega)
    simpa only [em,Finset.sum_empty,zero_add] using tot

/-- If the binary seed supplies every factor of 3, at least v3(n)-2
different odd prime divisors of n have distinct prescribed orders for 2. -/
theorem binary_order_family {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : (padicValNat 2 n)%2=1)
    (sat : n.factorization 3=1+(padicValNat 2 n).factorization 3) :
    ∃ T : Finset ℕ, T.card=n.factorization 3-2 ∧ T ⊆ n.primeFactors ∧
      ∀ q ∈ T, q ∣ 2^(padicValNat 2 n)+1 ∧ 18 ∣ q-1 ∧
        ∃ j, 2 ≤ j ∧ j < n.factorization 3 ∧ orderOf (2:ZMod q)=2*3^j := by
  let a := padicValNat 2 n
  let r := a.factorization 3
  let c := a/3^r
  have ac : 3^r*c=a := Nat.mul_div_cancel' (Nat.ordProj_dvd a 3)
  have oa : Odd a := Nat.odd_iff.mpr ha
  have oc : Odd c := (Nat.odd_mul.mp (ac ▸ oa)).2
  have dv := oc.nat_add_dvd_pow_add_pow (2^(3^r)) 1
  rw [one_pow,←pow_mul,ac] at dv
  obtain ⟨T,cardT,pr⟩ := receiver_set (b:=2) (r:=r) (l:=1) (w:=1) (by decide) (by decide) (Or.inr (by decide))
  have hs : n.factorization 3=1+r := sat
  have sup (q) (hq : q ∈ T) : q ∣ 2^a+1 := (pr q hq).2.2.2.1.trans dv
  have pf2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  refine ⟨T,by omega,?_,?_⟩
  · intro q hq
    have div : q ∣ 1+2^n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two,add_comm]; exact sup q hq
    exact Nat.mem_primeFactors.mpr ⟨(pr q hq).1,dvd_of_dvd_two_mul (cop2 (pr q hq).1 (pr q hq).2.1)
      (dvd_two_mul_of_src h pf2 div),h.2.ne'⟩
  · intro q hq
    obtain ⟨_,_,_,_,dd,i,lo,up,ord⟩ := pr q hq
    exact ⟨sup q hq,dd,i+1,by omega,by omega,ord⟩


end DonorTower
