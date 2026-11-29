import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1

/-! The least remaining prime in the 23,31 branch with valuations [2,1,1] is
61, 71 or 73. The numerical certificates exclude both 47 and every minimum
above 73. The sound finite-search engine is adapted from the merged [2,2]
proof in PR #67114 and the 37-present census in PR #43647. The new certificates
and their application to the [2,1,1] profile follow the engine. -/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument follows PR #42675 and the Graham path inequality path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

private def row (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def leaf (d k : Nat) (exps : List Nat) : Cache := row d k exps .nil .nil

private def rowTree64 : Cache := (row 549 6 [1,3,4] (row 73 47 [7,11,19] (row 31 37 [1,5,7,11,13,23,33,35,37] (row 9 43 [1,3,7,13,15,21,43] (leaf 1 53 [1,2,3,5,7,13,17,19,31]) (leaf 23 38 [4,6,12])) (row 61 9 [3,5,9] (leaf 37 40 [1]) (leaf 71 44 [2,14]))) (row 283 26 [11] (row 207 31 [2,9,12,17,20,21] (leaf 127 39 [25]) (leaf 279 33 [1,4,12,29])) (row 367 15 [1,5] (leaf 333 26 [3,8,11]) (leaf 487 12 [5])))) (row 1097 8 [4,6] (row 713 16 [2,6,10] (row 639 27 [1,4,13,15,24] (leaf 557 6 []) (leaf 657 32 [5,10,16,29,30])) (row 851 12 [] (leaf 733 28 [19]) (leaf 991 39 [3,11]))) (row 1277 24 [2,4,6,14,18] (row 1147 31 [1,9,17,25] (leaf 1143 32 [4,12,19,31]) (leaf 1151 29 [2,10])) (row 1633 24 [3,15,19] (leaf 1471 40 [13]) (leaf 1679 27 [4,8,20])))))
private def rowTree65 : Cache := (row 5701 26 [5,21] (row 2921 29 [10] (row 2547 7 [4] (row 2263 9 [] (leaf 2201 26 [2,6,26]) (leaf 2293 8 [])) (row 2663 21 [2,8,14] (leaf 2627 29 [6,10,22,28]) (leaf 2851 12 [1,3]))) (row 4383 8 [] (row 3937 28 [1,13] (leaf 3303 5 [3]) (leaf 3967 24 [1,5,9,17])) (row 4603 36 [] (leaf 4463 20 [2,6,12,14]) (leaf 4699 27 [1,3,15])))) (row 8773 13 [3] (row 7873 24 [3,11] (row 6597 16 [2,12,13] (leaf 6417 10 [2,6]) (leaf 7659 5 [5])) (row 7933 27 [3,7] (leaf 7927 22 [21]) (leaf 8191 37 [1,5,7,37]))) (row 9271 31 [1,3,15,31] (row 8919 31 [1,7,28,31] (leaf 8803 10 [3]) (leaf 9017 28 [2,4,10,16])) (row 9397 18 [1,9] (leaf 9343 32 [15]) .nil))))
private def rowTree32 : Cache := row 1951 6 [3] rowTree64 rowTree65
private def rowTree66 : Cache := (row 18287 27 [8,12,18] (row 13579 9 [3] (row 10651 20 [11] (row 10359 17 [1,9,11,12] (leaf 10323 12 [11]) (leaf 10471 16 [11])) (row 13063 18 [7] (leaf 11743 20 []) (leaf 13239 25 []))) (row 16381 28 [11] (row 15111 19 [2,5,9,10] (leaf 14697 5 [2,5]) (leaf 15583 20 [7])) (row 17851 23 [5,17] (leaf 17837 30 [2,8]) (leaf 18019 6 [1])))) (row 22723 9 [] (row 20367 6 [] (row 18793 30 [3] (leaf 18541 33 [7,9,13,15,17,23,27,29]) (leaf 19809 8 [8])) (row 20717 11 [] (leaf 20637 4 []) (leaf 21023 20 [6,18]))) (row 25659 3 [] (row 22807 5 [1] (leaf 22793 25 [4,8,16]) (leaf 23643 19 [6,11,14])) (row 26289 23 [11,12,23] (leaf 25667 13 [2,4,10,12]) (leaf 26387 14 [8])))))
private def rowTree67 : Cache := (row 45601 22 [7] (row 36067 8 [] (row 35433 25 [2,3,10,16] (row 27121 14 [3,5,7] (leaf 26863 11 [11]) (leaf 29371 17 [1,3,5,7])) (row 35703 7 [2] (leaf 35681 11 [6]) (leaf 36037 13 [1,5]))) (row 40167 8 [8] (row 37591 18 [1,7,13] (leaf 36667 21 [5,17]) (leaf 39587 9 [])) (row 42291 16 [5] (leaf 41427 27 [2,5,8,13,14,17,26]) (leaf 42587 10 [2,10])))) (row 60443 11 [2,8] (row 51309 20 [9,11] (row 45631 13 [7] (leaf 45613 9 []) (leaf 47249 6 [])) (row 54427 25 [13] (leaf 52049 5 []) (leaf 58741 10 []))) (row 63487 30 [] (row 62983 25 [] (leaf 61249 9 [1,5,9]) (leaf 63463 26 [])) (row 70857 18 [] (leaf 70423 19 [7]) .nil))))
private def rowTree33 : Cache := row 26473 21 [11] rowTree66 rowTree67
private def rowTree16 : Cache := row 10223 23 [4,12,20] rowTree32 rowTree33
private def rowTree68 : Cache := (row 85247 26 [14,16] (row 75181 22 [5,7,19] (row 72343 23 [11,15] (row 71397 15 [5,9] (leaf 71347 17 [9]) (leaf 72073 5 [])) (row 73727 34 [8,24] (leaf 73719 21 [3,13]) (leaf 74167 21 [13,21]))) (row 83439 20 [4] (row 81437 16 [2,4] (leaf 81153 14 [7]) (leaf 81727 17 [])) (row 84087 24 [5,13,16,18] (leaf 84023 14 []) (leaf 84573 10 [])))) (row 105983 33 [2,6,10] (row 102649 11 [1,5] (row 91241 17 [] (leaf 90551 9 [2,6]) (leaf 94207 25 [])) (row 104441 34 [2,10] (leaf 103861 7 [1,3]) (leaf 105869 24 []))) (row 122497 21 [] (row 108077 5 [] (leaf 107383 22 []) (leaf 117567 8 [4])) (row 126943 26 [7,11,15] (leaf 125857 18 [17]) (leaf 131071 34 [5,9,19,23])))))
private def rowTree69 : Cache := (row 165707 13 [] (row 147429 23 [9] (row 142811 5 [] (row 141731 15 [6,10] (leaf 140863 17 []) (leaf 142693 9 [])) (row 145669 17 [1,11,17] (leaf 144271 28 [19]) (leaf 146177 14 [2,8,10]))) (row 160659 18 [] (row 150343 19 [3] (leaf 149503 27 [23]) (leaf 160533 13 [3,6,10,12])) (row 163567 13 [1,5,13] (leaf 162179 4 []) (leaf 164583 18 [])))) (row 186817 26 [5,17] (row 181079 10 [4] (row 168127 22 [1,13] (leaf 166869 28 [1,4,16]) (leaf 169137 26 [8])) (row 182431 20 [9,15] (leaf 182321 13 []) (leaf 182459 11 []))) (row 205137 17 [10] (row 189073 11 [7] (leaf 188393 19 []) (leaf 189207 6 [])) (row 207391 7 [] (leaf 205297 7 []) .nil))))
private def rowTree34 : Cache := row 140247 10 [] rowTree68 rowTree69
private def rowTree70 : Cache := (row 281657 9 [2,4] (row 241767 4 [] (row 216967 25 [13,25] (row 213233 15 [] (leaf 210937 11 [5]) (leaf 214889 24 [4,12])) (row 237483 7 [2,4,7] (leaf 235129 7 [3]) (leaf 238257 6 [1,4]))) (row 253951 25 [1,5,7,17,25] (row 244089 8 [] (leaf 241771 10 [1,3]) (leaf 253921 14 [])) (row 279527 19 [4,6,14] (leaf 262111 31 [1,21,31]) (leaf 280453 6 [3])))) (row 303067 26 [9] (row 289633 8 [] (row 285631 16 [1,3,7,13] (leaf 283463 11 [2,6]) (leaf 289591 4 [])) (row 291337 10 [] (leaf 291301 6 [1]) (leaf 294911 27 []))) (row 325733 8 [4] (row 321129 5 [] (leaf 316913 15 []) (leaf 324333 6 [])) (row 327133 15 [] (leaf 325747 12 []) .nil))))
private def rowTree71 : Cache := (row 476491 6 [1] (row 410251 10 [] (row 362203 6 [] (row 336253 24 [] (leaf 333737 18 [2,4]) (leaf 338201 9 [2])) (row 376763 20 [12] (leaf 364687 22 [1]) (leaf 404771 15 []))) (row 423931 21 [17,21] (row 417763 27 [3,11] (leaf 410409 11 [3,8,9]) (leaf 420601 21 [7,19])) (row 429823 19 [3] (leaf 426443 20 [20]) (leaf 432239 10 [4])))) (row 524221 27 [19,27] (row 489843 12 [2,3,6] (row 483529 9 [] (leaf 476513 9 []) (leaf 483551 16 [14])) (row 507811 11 [5] (leaf 503809 9 [5]) (leaf 507901 25 [19]))) (row 566847 13 [5] (row 558983 6 [] (leaf 524287 28 [1,5]) (leaf 566801 13 [2])) (row 571167 20 [1,9,10,13] (leaf 570743 14 [2]) .nil))))
private def rowTree35 : Cache := row 333629 19 [] rowTree70 rowTree71
private def rowTree17 : Cache := row 207439 16 [7] rowTree34 rowTree35
private def rowTree8 : Cache := row 71343 18 [3] rowTree16 rowTree17
private def rowTree72 : Cache := (row 663543 25 [6,11,24] (row 581561 24 [] (row 576571 5 [] (row 571383 15 [8] (leaf 571261 20 [3,7,9]) (leaf 574729 5 [1])) (row 579109 19 [1,3,9] (leaf 578671 7 [1,7]) (leaf 579583 11 [3,11]))) (row 597943 21 [] (row 587263 18 [] (leaf 584581 24 [21]) (leaf 589751 21 [10])) (row 642123 14 [7,10,11] (leaf 606097 10 []) (leaf 651087 14 [1,2,4,8,10])))) (row 730111 17 [5,9] (row 681727 17 [] (row 667503 17 [2] (leaf 667187 12 [4,6]) (leaf 672767 26 [2,24])) (row 724027 9 [1,9] (leaf 681983 21 []) (leaf 729373 22 []))) (row 843683 6 [2] (row 756207 6 [5] (leaf 732933 3 []) (leaf 814959 3 [3])) (row 847871 18 [] (leaf 847863 22 [3,4,7,10,15]) (leaf 864593 4 [])))))
private def rowTree73 : Cache := (row 1142333 23 [4,12] (row 1007491 19 [7] (row 953847 11 [1,4,6] (row 939969 10 [1,4] (leaf 939871 8 [7]) (leaf 952821 19 [15,19])) (row 976319 9 [] (leaf 966447 19 [5,16,17]) (leaf 1006729 8 [1,7]))) (row 1048573 25 [11,23] (row 1040257 22 [17] (leaf 1015423 21 [3]) (leaf 1048447 27 [1,13,17])) (row 1133851 10 [1,5] (leaf 1132713 13 [11]) (leaf 1141631 18 [])))) (row 1165321 6 [1] (row 1157341 13 [] (row 1142783 15 [4,12] (leaf 1142487 3 []) (leaf 1153183 7 [])) (row 1163051 18 [] (leaf 1158217 16 []) (leaf 1163263 22 [7]))) (row 1186561 20 [13,17] (row 1178623 21 [19] (leaf 1173343 7 [3,7]) (leaf 1179639 21 [])) (row 1202743 19 [3] (leaf 1195813 18 [7]) .nil))))
private def rowTree36 : Cache := row 867871 8 [3] rowTree72 rowTree73
private def rowTree74 : Cache := (row 1352803 14 [] (row 1311021 2 [] (row 1302101 14 [6] (row 1284263 12 [2] (leaf 1284237 4 [1,2]) (leaf 1298439 14 [7])) (row 1302991 17 [] (leaf 1302173 13 []) (leaf 1303123 12 [3]))) (row 1334951 18 [] (row 1334303 23 [6,8,18] (leaf 1325663 15 [2]) (leaf 1334947 13 [5])) (row 1345471 19 [17,19] (leaf 1335023 15 []) (leaf 1345527 17 [1,2,8,10,14,17])))) (row 1640981 13 [6] (row 1512341 3 [] (row 1353311 13 [] (leaf 1353087 7 [1]) (leaf 1448609 17 [])) (row 1513151 9 [] (leaf 1513143 16 [3,7]) (leaf 1640889 5 [1]))) (row 1681353 16 [10,16] (row 1663889 17 [4] (leaf 1641879 16 [4,16]) (leaf 1672063 14 [])) (row 1688347 8 [] (leaf 1687237 12 [1]) .nil))))
private def rowTree75 : Cache := (row 2031103 17 [3] (row 1932529 9 [3,5] (row 1879937 6 [2] (row 1705841 6 [] (leaf 1695721 19 [1,3,5,13]) (leaf 1729163 5 [])) (row 1907693 6 [] (leaf 1881031 8 [1]) (leaf 1919097 12 [4,9,10]))) (row 1959371 8 [2] (row 1934167 10 [5] (leaf 1934001 18 [5,7,11]) (leaf 1952703 19 [])) (row 1994623 21 [7,11] (leaf 1959967 22 []) (leaf 2029567 22 [5])))) (row 2284703 19 [4,16] (row 2267077 11 [] (row 2096893 25 [] (leaf 2080387 17 [5,13]) (leaf 2265299 18 [8])) (row 2267701 9 [] (leaf 2267203 12 []) (leaf 2282971 11 [3,7,9]))) (row 2330371 8 [1] (row 2285537 18 [6] (leaf 2285047 20 [13]) (leaf 2285559 20 [7,12,13])) (row 2349019 19 [] (leaf 2330611 17 [5,15]) .nil))))
private def rowTree37 : Cache := row 1695537 9 [] rowTree74 rowTree75
private def rowTree18 : Cache := row 1267767 5 [2] rowTree36 rowTree37
private def rowTree76 : Cache := (row 2727899 24 [12,16] (row 2669921 11 [] (row 2604347 6 [] (row 2405791 7 [1] (leaf 2373247 19 [1]) (leaf 2570679 6 [5])) (row 2654199 16 [7] (leaf 2642657 12 [2,4,6]) (leaf 2669903 15 []))) (row 2691053 14 [2] (row 2690047 16 [1] (leaf 2670011 18 [10,14]) (leaf 2690783 32 [24,32])) (row 2706173 8 [] (leaf 2691067 20 [5,13]) (leaf 2727603 4 [])))) (row 3023899 12 [] (row 2991103 27 [3,11] (row 2919689 13 [8] (leaf 2894711 11 []) (leaf 2920417 5 [])) (row 3003633 9 [2,7,8] (leaf 3002661 8 [3]) (leaf 3014633 21 [2,10]))) (row 3282183 12 [] (row 3237671 15 [10] (leaf 3026277 20 []) (leaf 3259709 6 [4])) (row 3342103 12 [3,7] (leaf 3318233 12 []) (leaf 3362071 9 [])))))
private def rowTree77 : Cache := (row 4063201 19 [1] (row 3759867 8 [] (row 3438569 15 [8] (row 3391441 17 [5,11] (leaf 3390867 6 []) (leaf 3438223 19 [11])) (row 3642939 9 [4,8] (leaf 3438583 19 []) (leaf 3692259 5 []))) (row 3837987 16 [8,16] (row 3811261 8 [3,5] (leaf 3785409 7 [3,4]) (leaf 3815379 13 [1,7])) (row 3868407 13 [9] (leaf 3864317 18 [12]) (leaf 3918743 9 [])))) (row 4570087 16 [5] (row 4472431 15 [5,15] (row 4471793 19 [6,18] (leaf 4194271 31 [3,15]) (leaf 4472401 6 [3])) (row 4507577 18 [] (leaf 4506511 10 [9]) (leaf 4566271 21 [3,5,7]))) (row 4632871 18 [1,3,15] (row 4597759 8 [1,7] (leaf 4571109 12 []) (leaf 4632799 17 [])) (row 4636663 14 [7] (leaf 4635823 7 []) .nil))))
private def rowTree38 : Cache := row 3374473 17 [11] rowTree76 rowTree77
private def rowTree78 : Cache := (row 5211981 5 [1,2] (row 4849627 19 [17] (row 4718583 22 [3,4,19] (row 4717989 19 [1,4,5,11,17] (leaf 4681727 21 [4,14,16]) (leaf 4717997 21 [12])) (row 4811263 15 [] (leaf 4746493 18 [7]) (leaf 4811647 8 []))) (row 5208331 11 [] (row 5136913 10 [3] (leaf 5070577 7 [5]) (leaf 5141079 4 [1])) (row 5211931 11 [3] (leaf 5211727 8 [1]) (leaf 5211937 8 [])))) (row 5302651 16 [5] (row 5234687 11 [6] (row 5234143 7 [7] (leaf 5234049 2 [1]) (leaf 5234617 28 [1,9])) (row 5261229 20 [] (leaf 5244047 10 []) (leaf 5285367 8 []))) (row 5339791 14 [] (row 5307759 18 [9,12] (leaf 5303807 8 [4]) (leaf 5338027 16 [])) (row 5381487 11 [6] (leaf 5380093 16 []) .nil))))
private def rowTree79 : Cache := (row 6782953 20 [] (row 6052537 17 [1] (row 5836927 24 [9] (row 5791327 15 [1,5] (leaf 5382107 13 []) (leaf 5835007 18 [])) (row 5978143 18 [7] (leaf 5840873 9 [8]) (leaf 6028553 14 []))) (row 6725977 8 [1] (row 6137847 6 [] (leaf 6054903 11 [11]) (leaf 6564357 9 [9])) (row 6782903 19 [10] (leaf 6755071 13 []) (leaf 6782911 17 [13])))) (row 7736759 6 [] (row 7630757 13 [2,4] (row 6912229 16 [] (leaf 6877111 16 [3,9]) (leaf 6942967 12 [])) (row 7675243 6 [] (leaf 7630839 8 [1]) (leaf 7675951 6 []))) (row 8062849 23 [3,9,17] (row 7837483 14 [11] (leaf 7810839 4 [1]) (leaf 8059801 19 [])) (row 8123383 21 [] (leaf 8117281 14 []) .nil))))
private def rowTree39 : Cache := row 5382071 16 [] rowTree78 rowTree79
private def rowTree19 : Cache := row 4681471 20 [9,15,17] rowTree38 rowTree39
private def rowTree9 : Cache := row 2358999 21 [1,4,5,12,13,17] rowTree18 rowTree19
private def rowTree4 : Cache := row 571231 20 [15] rowTree8 rowTree9
private def rowTree80 : Cache := (row 9362313 11 [7] (row 9070783 12 [] (row 9012953 19 [2,10,16] (row 8126431 23 [1,3,5,15,17,19] (leaf 8126401 18 [1]) (leaf 8697287 15 [])) (row 9061823 3 [] (leaf 9061069 10 [3,5,7]) (leaf 9067419 4 []))) (row 9195517 19 [9] (row 9142241 4 [] (leaf 9138807 13 [2,6,8]) (leaf 9187561 11 [3])) (row 9265741 16 [3,13,15] (leaf 9233407 17 []) (leaf 9306041 20 [2])))) (row 9492991 19 [15] (row 9396187 16 [1] (row 9386743 11 [3] (leaf 9363329 18 []) (leaf 9395077 8 [])) (row 9436023 23 [4,16,19] (leaf 9435977 15 [2,8]) (leaf 9437157 20 [1,16]))) (row 9623167 9 [] (row 9621943 8 [] (leaf 9568183 21 []) (leaf 9623161 11 [3,7])) (row 10274111 7 [] (leaf 9698107 19 [1,5]) (leaf 10274679 11 [])))))
private def rowTree81 : Cache := (row 10764211 16 [5] (row 10469367 12 [9,10,12] (row 10417391 12 [10] (row 10379329 10 [7] (leaf 10342499 9 []) (leaf 10387583 12 [12])) (row 10424983 8 [] (leaf 10423843 17 [3]) (leaf 10469233 21 [15,19]))) (row 10674353 10 [2] (row 10605311 17 [6,14] (leaf 10570627 14 []) (leaf 10607607 13 [8])) (row 10753793 9 [] (leaf 10679049 15 [5,8,12]) (leaf 10762317 12 [2,4,12])))) (row 11964289 12 [1,7] (row 11581183 4 [] (row 10826369 19 [] (leaf 10824687 12 [9,10]) (leaf 10911707 13 [6,10])) (row 11669443 17 [3] (leaf 11582653 12 [11]) (leaf 11681723 7 []))) (row 12014559 10 [8] (row 12008727 13 [1,5] (leaf 12007273 14 []) (leaf 12014523 5 [])) (row 12048961 18 [1,17] (leaf 12015207 8 []) .nil))))
private def rowTree40 : Cache := row 10280997 16 [2,12] rowTree80 rowTree81
private def rowTree82 : Cache := (row 13564273 9 [] (row 12952601 13 [] (row 12105073 13 [11] (row 12058531 16 [15] (leaf 12057083 16 [2,10]) (leaf 12058601 16 [])) (row 12259301 5 [2] (leaf 12105143 12 []) (leaf 12950653 11 []))) (row 13264007 17 [] (row 13138313 6 [] (leaf 13127089 6 [5]) (leaf 13139003 11 [8])) (row 13459841 5 [] (leaf 13445363 17 [8,10]) (leaf 13516193 5 [])))) (row 15038033 7 [] (row 13743553 14 [7] (row 13565807 17 [2,4,16] (leaf 13565767 17 []) (leaf 13637641 14 [])) (row 14768829 9 [1,3,8] (leaf 13752689 9 []) (leaf 14975001 4 []))) (row 15473641 13 [] (row 15261551 12 [2,6] (leaf 15261489 14 [1,11,13]) (leaf 15457231 12 [])) (row 15679721 10 [] (leaf 15557119 14 []) .nil))))
private def rowTree83 : Cache := (row 18266103 18 [16] (row 16646017 20 [1,9] (row 16250851 16 [] (row 16233571 14 [] (leaf 16123903 14 []) (leaf 16248703 18 [7])) (row 16252861 18 [] (leaf 16252801 17 [17]) (leaf 16252897 12 [1]))) (row 17951607 16 [10] (row 17889601 6 [] (leaf 16777183 26 []) (leaf 17889727 15 [1,9])) (row 18122417 17 [4,10] (leaf 18030521 9 []) (leaf 18139103 12 [2,6,10])))) (row 18792373 14 [3] (row 18374131 17 [3,15] (row 18280447 8 [1] (leaf 18277327 22 [1,13]) (leaf 18284527 7 [])) (row 18723483 9 [7] (leaf 18609881 20 [6]) (leaf 18792337 11 [5]))) (row 18874313 16 [2,6,10,16] (row 18872037 20 [1,12] (leaf 18854531 6 []) (leaf 18874111 22 [5])) (row 18986881 14 [3] (leaf 18874367 20 [2,10]) .nil))))
private def rowTree41 : Cache := row 16121761 8 [] rowTree82 rowTree83
private def rowTree20 : Cache := row 12050431 30 [1] rowTree40 rowTree41
private def rowTree84 : Cache := (row 21813247 5 [1,5] (row 20938681 7 [] (row 20387691 6 [1] (row 19396213 15 [] (leaf 19396177 15 [5]) (leaf 19398619 17 [13])) (row 20565423 9 [3] (leaf 20562327 6 [1]) (leaf 20833793 10 []))) (row 21359223 12 [2,8] (row 21141171 9 [] (leaf 20938751 13 []) (leaf 21352129 14 [1])) (row 21517757 13 [4,10] (leaf 21444571 4 []) (leaf 21528503 21 [])))) (row 24096451 14 [13] (row 23928823 17 [] (row 23925911 8 [] (leaf 21820787 13 []) (leaf 23928577 25 [1,13])) (row 24029127 11 [6] (leaf 24017453 8 []) (leaf 24030099 6 [3]))) (row 24117179 18 [] (row 24100861 22 [17] (leaf 24097921 21 []) (leaf 24114281 14 [])) (row 24219477 5 [] (leaf 24210423 5 []) (leaf 24219603 10 [])))))
private def rowTree85 : Cache := (row 30522969 11 [11] (row 26900177 7 [] (row 26283007 8 [] (row 26258821 13 [5,13] (leaf 26257513 6 []) (leaf 26270207 6 [])) (row 26622223 10 [] (leaf 26622151 13 [7]) (leaf 26736823 18 [11]))) (row 27131903 9 [] (row 27108329 12 [4] (leaf 26919927 19 [14]) (leaf 27131697 6 [1,4])) (row 27290903 16 [2,12] (leaf 27273811 12 [3]) (leaf 27503699 13 [8])))) (row 31114469 10 [8] (row 30926303 17 [] (row 30703781 9 [] (leaf 30522977 8 [4]) (leaf 30703873 7 [])) (row 30947121 6 [1] (leaf 30946963 7 [7]) (leaf 30947247 8 [1]))) (row 32251903 12 [] (row 32247967 7 [] (leaf 31349951 7 []) (leaf 32251777 13 [13])) (row 32505727 19 [] (leaf 32501857 14 [1]) .nil))))
private def rowTree42 : Cache := row 26052399 3 [] rowTree84 rowTree85
private def rowTree86 : Cache := (row 36555263 12 [4] (row 36060971 12 [] (row 33548287 28 [] (row 33288097 19 [] (leaf 32505793 12 []) (leaf 33292033 14 [])) (row 35779453 11 [3] (leaf 33554167 28 [5]) (leaf 36051811 8 [3,5]))) (row 36530167 25 [21] (row 36275137 9 [1,5,9] (leaf 36061153 10 []) (leaf 36529663 8 [])) (row 36555227 10 [] (leaf 36554653 22 []) (leaf 36555247 13 [])))) (row 37421311 11 [5] (row 37062967 16 [] (row 36560893 11 [7] (leaf 36560767 12 [5]) (leaf 36568809 16 [15])) (row 37224163 17 [3,15] (leaf 37219691 15 [6]) (leaf 37224377 16 [16]))) (row 37744073 17 [14] (row 37743907 18 [9] (leaf 37453697 19 [2]) (leaf 37743983 17 [8,14])) (row 37748663 13 [] (leaf 37748439 19 [16]) .nil))))
private def rowTree87 : Cache := (row 41873407 13 [] (row 41096439 8 [3] (row 38792539 18 [1,9,15] (row 38273023 18 [] (leaf 38272951 20 [5,7,15]) (leaf 38489509 14 [])) (row 40568193 9 [4] (leaf 38797201 16 [3,7]) (leaf 41095303 12 []))) (row 41695673 8 [2] (row 41124653 7 [] (leaf 41123987 9 []) (leaf 41695191 14 [1,2])) (row 41697809 7 [] (leaf 41695839 5 []) (leaf 41872321 12 [1])))) (row 42704257 14 [1,13] (row 42461973 9 [2] (row 42135543 8 [7] (leaf 42133239 14 [11,13]) (leaf 42282511 7 [])) (row 42697411 11 [] (leaf 42466751 16 []) (leaf 42704131 17 []))) (row 43040731 15 [1,9] (row 42718437 10 [10] (leaf 42718303 15 []) (leaf 43005829 20 [1,3])) (row 43051823 5 [] (leaf 43049267 5 []) .nil))))
private def rowTree43 : Cache := row 38268133 9 [] rowTree86 rowTree87
private def rowTree21 : Cache := row 32505763 17 [] rowTree42 rowTree43
private def rowTree10 : Cache := row 19134103 19 [7] rowTree20 rowTree21
private def rowTree88 : Cache := (row 52101877 3 [] (row 47857153 12 [] (row 46315249 11 [] (row 43609051 4 [] (leaf 43299071 6 [6]) (leaf 43646643 9 [4,6,7,8])) (row 46696891 9 [9] (leaf 46680041 13 [6]) (leaf 47848901 7 []))) (row 48228539 16 [] (row 48058119 6 [] (leaf 48042243 8 [6]) (leaf 48228331 19 [11])) (row 48420837 12 [4,8,10] (leaf 48420793 15 [11]) (leaf 48438639 7 [])))) (row 54216703 7 [] (row 53803287 8 [1] (row 53055901 10 [] (leaf 52515063 13 [2,10,11]) (leaf 53572297 5 [])) (row 53839237 4 [] (leaf 53836927 14 []) (leaf 53839871 9 [2]))) (row 54584681 5 [] (row 54263071 14 [7] (leaf 54256977 8 []) (leaf 54263227 16 [])) (row 55016887 16 [] (leaf 54587521 9 [7]) (leaf 55296361 8 [])))))
private def rowTree89 : Cache := (row 65003683 10 [3] (row 61894541 7 [] (row 61888031 11 [] (row 61410253 12 [] (leaf 61046199 5 []) (leaf 61410977 9 [4,6])) (row 61894219 5 [] (leaf 61893999 8 [3,4]) (leaf 61894493 9 []))) (row 64502791 15 [15] (row 62210061 5 [] (leaf 61894583 8 []) (leaf 62486703 9 [6])) (row 64946143 21 [15] (leaf 64503427 16 [1,13]) (leaf 64979203 13 [])))) (row 72493433 13 [8,12] (row 66576067 17 [5] (row 65011447 16 [5,9] (leaf 65003713 15 [7]) (leaf 66572383 17 [])) (row 67108351 22 [3,15] (leaf 66584449 18 []) (leaf 72488551 4 []))) (row 72565641 6 [] (row 72546337 12 [] (leaf 72538209 11 [1,4,7]) (leaf 72550147 13 [])) (row 73108403 6 [] (leaf 73063457 18 [2,8,14]) .nil))))
private def rowTree44 : Cache := row 61046127 16 [4,16] rowTree88 rowTree89
private def rowTree90 : Cache := (row 75487967 12 [] (row 74439737 12 [2,10] (row 73546843 12 [] (row 73137879 16 [9] (leaf 73137609 11 []) (leaf 73500487 7 [])) (row 74125879 11 [3,7] (leaf 73858247 12 []) (leaf 74125927 15 [5]))) (row 74903551 14 [] (row 74582401 9 [3,5] (leaf 74448683 17 [4,8]) (leaf 74898377 6 [2])) (row 75483647 16 [10] (leaf 74907631 16 [5,11]) (leaf 75487823 16 [12,16])))) (row 77585077 20 [] (row 75938761 12 [9] (row 75497327 15 [2] (leaf 75497251 17 []) (leaf 75497467 24 [])) (row 76545829 14 [3] (leaf 76536631 18 [9]) (leaf 77585041 13 [9]))) (row 83390381 10 [2] (row 82688049 6 [5] (leaf 81549621 7 []) (leaf 83390309 13 [4])) (row 83391457 10 [] (leaf 83390743 16 []) .nil))))
private def rowTree91 : Cache := (row 87282963 8 [] (row 85436919 16 [1,8] (row 84565683 8 [] (row 84269961 4 [2] (leaf 83754369 3 [3]) (leaf 84564869 8 [])) (row 85408513 9 [7] (leaf 85395391 11 [9]) (leaf 85436891 15 [2,14]))) (row 86113647 10 [5] (row 86011657 18 [] (leaf 85441409 18 []) (leaf 86081461 19 [9,11])) (row 86597487 5 [] (leaf 86114143 13 [7,11]) (leaf 86611841 6 [])))) (row 93814587 14 [1,5,9] (row 93359137 15 [] (row 93354073 14 [11] (leaf 92630371 10 [1,5]) (leaf 93355543 12 [])) (row 93389377 16 [] (leaf 93388081 5 [3]) (leaf 93404671 17 [1,3,13]))) (row 105022783 12 [] (row 96468233 11 [] (leaf 96006137 8 [2,8]) (leaf 103605193 6 [])) (row 105024987 4 [] (leaf 105024233 10 [2]) .nil))))
private def rowTree45 : Cache := row 83391669 6 [5] rowTree90 rowTree91
private def rowTree22 : Cache := row 73110447 10 [] rowTree44 rowTree45
private def rowTree92 : Cache := (row 108526779 7 [] (row 108432257 4 [4] (row 107678601 3 [3] (row 107606573 11 [] (leaf 106947583 22 []) (leaf 107673833 9 [4])) (row 107679721 9 [9] (leaf 107679617 11 [4]) (leaf 107679743 5 []))) (row 108513747 4 [] (row 108452417 24 [6] (leaf 108440649 7 [1]) (leaf 108453879 14 [3])) (row 108526463 14 [4,6] (leaf 108526111 14 [5]) (leaf 108526591 13 [5,11])))) (row 119793827 5 [4] (row 109169339 8 [] (row 109099657 9 [] (leaf 108527409 4 [3]) (leaf 109163611 11 [9])) (row 116573409 10 [5] (leaf 110591251 8 [7]) (leaf 119791613 6 [2,6]))) (row 122092263 8 [4] (row 122091903 4 [] (leaf 121008267 11 []) (leaf 122092111 10 [1])) (row 123657811 6 [] (leaf 122738769 9 [9]) (leaf 123787633 6 [3])))))
private def rowTree93 : Cache := (row 145133441 8 [2] (row 130022401 12 [5,7] (row 128958847 15 [5] (row 125398337 15 [] (leaf 125074693 7 []) (leaf 128958721 14 [1,5,13])) (row 129006853 23 [] (leaf 128967613 8 []) (leaf 129891361 22 [13,17]))) (row 144208313 11 [6] (row 133168771 16 [11] (leaf 133152769 17 [5,11]) (leaf 139157657 15 [])) (row 145076417 12 [4,6] (leaf 145076291 14 [6]) (leaf 145115127 9 [])))) (row 146993047 14 [1,9,13] (row 146257659 13 [7,12,13] (row 146120671 17 [11] (leaf 146102139 7 []) (leaf 146242813 10 [7])) (row 146274367 14 [5,13] (leaf 146274047 5 []) (leaf 146275749 3 []))) (row 148157473 12 [] (row 147707477 11 [] (leaf 147093559 5 []) (leaf 147734401 15 [5,13])) (row 148158463 14 [] (leaf 148158391 13 [11]) .nil))))
private def rowTree46 : Cache := row 123788461 8 [] rowTree92 rowTree93
private def rowTree94 : Cache := (row 151895047 12 [] (row 150339583 10 [] (row 149814153 13 [3,11] (row 149685121 12 [1,11] (leaf 148897663 15 []) (leaf 149788817 5 [])) (row 150338437 5 [] (leaf 149814787 16 []) (leaf 150338983 14 []))) (row 150994647 17 [2] (row 150975647 9 [2] (leaf 150862721 9 []) (leaf 150976367 11 [])) (row 151869331 11 [] (leaf 151868251 9 []) (leaf 151887871 15 [1])))) (row 163101753 2 [] (row 153976831 14 [] (row 153064063 14 [3,7,11] (leaf 153047683 6 []) (leaf 153073189 14 [5])) (row 155188027 16 [] (leaf 155170303 13 [7]) (leaf 162273127 9 [1,9]))) (row 165479857 5 [] (row 164523383 12 [6,12] (leaf 164495943 13 [2]) (leaf 165367179 14 [9])) (row 166200191 5 [] (leaf 165479947 10 []) .nil))))
private def rowTree95 : Cache := (row 172197071 10 [2,6] (row 169684831 14 [] (row 166783319 4 [] (row 166780763 12 [6,10] (leaf 166780349 13 []) (leaf 166782883 9 [])) (row 168359201 6 [] (leaf 167488929 9 [1,9]) (leaf 169130047 6 [1]))) (row 170855441 5 [] (row 169868817 7 [4] (leaf 169866999 12 []) (leaf 169869303 10 [])) (row 170874817 5 [] (leaf 170873837 9 [8]) (leaf 170881929 9 [7])))) (row 186809341 11 [7,11] (row 185260741 11 [] (row 174565917 7 [1] (leaf 172206927 6 [5]) (leaf 182991169 6 [])) (row 185322463 9 [] (leaf 185322433 12 [7]) (leaf 186697463 9 []))) (row 192805441 14 [3,5] (row 187628647 6 [] (leaf 186907913 14 [8,12]) (leaf 192169161 8 [])) (row 193756527 6 [] (leaf 193680829 12 [1,5,9]) .nil))))
private def rowTree47 : Cache := row 166678271 16 [] rowTree94 rowTree95
private def rowTree23 : Cache := row 148879403 14 [8,10] rowTree46 rowTree47
private def rowTree11 : Cache := row 105029153 22 [22] rowTree22 rowTree23
private def rowTree5 : Cache := row 43057151 22 [] rowTree10 rowTree11
private def rowTree2 : Cache := row 8125441 16 [] rowTree4 rowTree5
private def rowTree96 : Cache := (row 218338793 9 [4] (row 215966299 8 [7] (row 214279099 5 [] (row 211496891 15 [] (leaf 210060287 10 [4,10]) (leaf 212222641 10 [])) (row 215359407 13 [] (leaf 215357193 10 [10]) (leaf 215359483 7 [7]))) (row 217028529 11 [9] (row 216907749 13 [1,13] (leaf 216881297 8 []) (leaf 217027471 9 [])) (row 217054611 10 [3] (leaf 217052911 14 [1,7,11]) (leaf 217055231 16 [])))) (row 247314817 10 [1] (row 239599359 3 [1] (row 219918913 9 [] (leaf 218350519 8 [1]) (leaf 221191291 13 [])) (row 244184221 12 [] (leaf 243922153 12 []) (leaf 245618127 10 [4,5]))) (row 255311743 10 [7] (row 247576853 7 [2,4] (leaf 247575193 6 []) (leaf 248915809 5 [1])) (row 257950081 10 [] (leaf 257755009 7 []) (leaf 259752001 21 [15])))))
private def rowTree97 : Cache := (row 292551543 13 [8] (row 290157281 9 [2] (row 286235617 11 [] (row 260046847 17 [] (leaf 260045791 18 [5,9,11,17]) (leaf 266305411 13 [1])) (row 288487271 3 [] (leaf 286235623 10 [3]) (leaf 289958671 9 []))) (row 292256801 13 [2] (row 290263199 10 [] (leaf 290200969 5 [1]) (leaf 292253827 11 [1])) (row 292437503 16 [2,4,10,14] (leaf 292417231 9 [7]) (leaf 292475009 8 [4])))) (row 298325413 10 [7] (row 296746159 6 [] (row 292551867 13 [8,9,10] (leaf 292551551 8 [6]) (leaf 293986093 9 [7])) (row 297793241 12 [2] (leaf 297758947 13 [5]) (leaf 297793303 16 [3]))) (row 299593507 7 [] (row 299559347 7 [2] (leaf 298330111 7 []) (leaf 299592873 5 [2,4])) (row 300641317 10 [] (leaf 299628297 11 [8]) .nil))))
private def rowTree48 : Cache := row 259979263 16 [7] rowTree96 rowTree97
private def rowTree98 : Cache := (row 330733367 8 [] (row 306151423 11 [] (row 301989307 14 [] (row 301934583 13 [] (leaf 300677947 7 []) (leaf 301987503 18 [4,14])) (row 303775741 22 [3,7,11,17] (leaf 303720121 10 []) (leaf 303792127 12 []))) (row 324546223 7 [] (row 310339423 10 [] (leaf 306181783 25 []) (leaf 310377607 13 [])) (row 328991877 8 [5,8] (leaf 328771503 9 []) (leaf 328997223 10 [3])))) (row 339442561 11 [1] (row 335617439 4 [] (row 333337783 10 [] (leaf 330975391 9 [3]) (leaf 334977787 15 [5])) (row 338260093 9 [] (leaf 337083273 8 []) (leaf 339369983 5 [2]))) (row 341581567 8 [1] (row 339696657 9 [] (leaf 339695847 14 [10]) (leaf 339737471 11 [10])) (row 341636059 8 [] (leaf 341635969 9 [9]) .nil))))
private def rowTree99 : Cache := (row 373372133 10 [] (row 344413781 5 [] (row 341766071 15 [] (row 341763731 7 [] (leaf 341747383 8 []) (leaf 341765509 12 [])) (row 344284111 13 [3] (leaf 344046631 7 [3]) (leaf 344323517 9 [2,8]))) (row 344457207 10 [2,5] (row 344454911 10 [2,6,10] (leaf 344454751 9 [5]) (leaf 344456559 13 [5])) (row 349131833 10 [2,10] (leaf 346443173 11 [2,4]) (leaf 349174809 5 [3])))) (row 384340571 7 [2] (row 375257263 5 [] (row 373563361 7 [7] (leaf 373561921 9 [7]) (leaf 373719169 7 [])) (row 384337179 11 [] (leaf 382858391 8 [6]) (leaf 384338313 7 [4]))) (row 387361621 10 [7] (row 385875209 10 [] (leaf 385565281 16 [3,7,13]) (leaf 387052461 12 [3,11])) (row 411184217 8 [4] (leaf 387361657 13 [5]) .nil))))
private def rowTree49 : Cache := row 341729441 10 [] rowTree98 rowTree99
private def rowTree24 : Cache := row 300676837 11 [9] rowTree48 rowTree49
private def rowTree100 : Cache := (row 433815497 14 [2,10] (row 424448153 12 [4] (row 420120369 5 [] (row 416837241 5 [] (leaf 416815591 11 []) (leaf 420115621 6 [])) (row 422605013 5 [2] (leaf 420163201 6 []) (leaf 424447081 5 [1]))) (row 430713007 10 [] (row 425955511 5 [] (leaf 425954593 9 []) (leaf 427789183 10 [3])) (row 433733263 16 [7,15] (leaf 430714377 8 [1]) (leaf 433814081 13 [])))) (row 436698263 8 [] (row 434110441 7 [] (row 434104553 10 [] (leaf 434056851 7 [2,3,5]) (leaf 434105821 14 [13])) (row 436404439 11 [1,7] (leaf 434110463 12 [2,8,12]) (leaf 436654321 8 []))) (row 445865947 10 [9] (row 436701037 7 [1,5] (leaf 436700041 7 []) (leaf 445811557 12 [])) (row 488367631 14 [] (leaf 445865983 20 [15]) (leaf 488367639 7 [5])))))
private def rowTree101 : Cache := (row 520029463 7 [] (row 495152503 6 [3] (row 494628163 13 [7,11] (row 490768259 8 [] (leaf 488369043 12 []) (leaf 491287689 5 [])) (row 495151919 9 [] (leaf 494629633 16 [11]) (leaf 495151983 11 []))) (row 519568417 15 [] (row 516026527 11 [1] (leaf 499893539 8 []) (leaf 519503011 10 [7])) (row 519962623 8 [3] (leaf 519825433 9 [7]) (leaf 520022017 6 [5])))) (row 576976601 9 [] (row 536866807 15 [] (row 532610821 19 [5,13,17] (leaf 520092673 9 [3]) (leaf 532672417 13 [])) (row 576906311 4 [] (leaf 572462279 5 []) (leaf 576974471 7 []))) (row 584443241 11 [] (row 580401049 9 [] (leaf 579916417 7 [5]) (leaf 580525119 9 [1])) (row 584507653 8 [] (leaf 584482687 9 [5]) .nil))))
private def rowTree50 : Cache := row 488368511 4 [] rowTree100 rowTree101
private def rowTree102 : Cache := (row 601353637 7 [1] (row 590938111 14 [1,5,7] (row 585103023 5 [] (row 584876291 9 [] (leaf 584875007 9 []) (leaf 585097441 13 [])) (row 588366811 7 [] (leaf 588365473 8 []) (leaf 588374617 8 []))) (row 599185619 8 [] (row 599151447 4 [1] (leaf 593006959 15 []) (leaf 599184603 11 [4,8])) (row 599261183 12 [] (leaf 599260041 7 []) (leaf 601282603 5 [])))) (row 603906047 5 [2,4] (row 603454337 10 [2] (row 601355857 6 [] (leaf 601354783 16 [7]) (leaf 603319813 4 [])) (row 603902587 9 [1] (leaf 603897857 15 [8]) (leaf 603905023 17 []))) (row 607501897 7 [] (row 603975159 10 [] (leaf 603971551 16 []) (leaf 603978587 10 [])) (row 607551487 11 [] (leaf 607551103 11 [7]) .nil))))
private def rowTree103 : Cache := (row 683271811 9 [7] (row 664796359 12 [5] (row 620755771 11 [5,7] (row 615902629 9 [3] (leaf 612366631 15 []) (leaf 620677663 12 [3])) (row 657983771 10 [] (leaf 657571113 15 []) (leaf 661919899 8 []))) (row 678739967 11 [2] (row 667133343 8 [3,4] (leaf 667129277 4 []) (leaf 674131959 5 [])) (row 679477203 11 [] (leaf 679475259 4 [1]) (leaf 683163133 8 [])))) (row 698342107 13 [] (row 688831361 3 [] (row 688565597 11 [2,8] (leaf 683523017 9 [4]) (leaf 688829679 8 [4])) (row 688912461 8 [2,3] (leaf 688840703 11 []) (leaf 698258177 9 [4]))) (row 698351579 9 [] (row 698349247 16 [] (leaf 698346287 6 []) (leaf 698349581 6 [])) (row 741289729 9 [7] (leaf 741045889 8 [3,7]) .nil))))
private def rowTree51 : Cache := row 607576063 10 [3] rowTree102 rowTree103
private def rowTree25 : Cache := row 584515287 17 [2,4,6,12] rowTree50 rowTree51
private def rowTree12 : Cache := row 414421817 16 [] rowTree24 rowTree25
private def rowTree104 : Cache := (row 771129091 16 [7] (row 765202303 24 [3,11] (row 747237367 6 [] (row 747122371 11 [] (leaf 747035551 9 [9]) (leaf 747126691 11 [1])) (row 750512781 10 [2,5,9] (leaf 747631721 11 [2]) (leaf 750514517 8 []))) (row 768604009 8 [5] (row 765716759 8 [4] (leaf 765626231 7 [2]) (leaf 768558519 5 [])) (row 768676617 5 [] (leaf 768672199 10 [7]) (leaf 768972681 4 [])))) (row 840280801 10 [3] (row 771745841 13 [2] (row 771610601 13 [] (leaf 771226177 16 []) (leaf 771649537 8 [])) (row 840186657 9 [6] (leaf 774104913 6 []) (leaf 840232233 11 [2,7,11]))) (row 855476231 11 [] (row 840900539 6 [] (leaf 840282271 8 [1]) (leaf 848894161 6 [])) (row 855580601 11 [] (leaf 855578623 11 []) (leaf 857105443 6 [])))))
private def rowTree105 : Cache := (row 891623077 7 [] (row 868211711 10 [] (row 863930659 7 [5] (row 861435031 7 [] (leaf 861429697 10 []) (leaf 863863873 7 [])) (row 868106753 7 [] (leaf 867631031 12 []) (leaf 868113679 10 [7]))) (row 879681463 24 [7,19] (row 873393097 5 [] (leaf 868214097 6 [6]) (leaf 879574153 7 [7])) (row 880273663 5 [3] (leaf 880185343 13 [3]) (leaf 880279529 10 [])))) (row 990303911 5 [] (row 976738167 5 [1,2] (row 976734999 11 [1] (leaf 891731857 9 [1]) (leaf 976735273 11 [])) (row 989262451 13 [] (leaf 989134067 9 [8]) (leaf 989640257 14 []))) (row 1032052927 7 [1] (row 1031724523 7 [3] (leaf 1031669641 14 [1,3,7]) (leaf 1031931007 2 [])) (row 1032056737 13 [1] (leaf 1032053023 5 []) .nil))))
private def rowTree52 : Cache := row 861428681 8 [] rowTree104 rowTree105
private def rowTree106 : Cache := (row 1177037119 6 [] (row 1153949053 7 [3] (row 1073602561 13 [1] (row 1039786243 6 [] (leaf 1039135843 15 []) (leaf 1040179177 4 [])) (row 1104555449 8 [8] (leaf 1073733343 18 [15]) (leaf 1153948871 7 []))) (row 1169022249 6 [] (row 1161050237 8 [] (leaf 1160902591 5 []) (leaf 1168936453 12 [])) (row 1169750011 9 [1,5] (leaf 1169027203 8 []) (leaf 1176749107 6 [])))) (row 1191179993 13 [10] (row 1185050683 8 [7] (row 1181867207 8 [6] (leaf 1181723761 6 []) (leaf 1181876221 11 [11])) (row 1191172963 16 [] (leaf 1191032383 14 []) (leaf 1191178927 9 []))) (row 1198369079 8 [] (row 1193320411 5 [] (leaf 1193315749 3 [1,3]) (leaf 1197481951 8 [])) (row 1198513223 8 [] (leaf 1198374921 4 []) .nil))))
private def rowTree107 : Cache := (row 1298075617 8 [5] (row 1224579073 10 [3] (row 1207721987 7 [] (row 1202711899 9 [9] (leaf 1202568709 9 [7]) (leaf 1202713231 11 [1,9,11])) (row 1207956031 13 [] (leaf 1207805173 14 [11]) (leaf 1215159241 14 [9]))) (row 1231659589 9 [7] (row 1224734359 15 [] (leaf 1224596353 11 []) (leaf 1224734431 11 [])) (row 1231805221 5 [1] (leaf 1231764607 7 []) (leaf 1241504179 8 [])))) (row 1342469629 7 [] (row 1334244871 15 [] (row 1323828061 9 [] (leaf 1322936441 5 [2]) (leaf 1329592591 8 [])) (row 1340061881 15 [14] (leaf 1334244943 7 []) (leaf 1340080057 6 [1]))) (row 1366972307 9 [2] (row 1348245649 9 [] (leaf 1346874497 10 [4]) (leaf 1348333083 9 [])) (row 1367054797 9 [5,9] (leaf 1366990839 9 [9]) .nil))))
private def rowTree53 : Cache := row 1198518939 12 [3] rowTree106 rowTree107
private def rowTree26 : Cache := row 1039010977 11 [] rowTree52 rowTree53
private def rowTree108 : Cache := (row 1493761289 8 [] (row 1377824849 8 [] (row 1377301949 4 [4] (row 1377294031 12 [] (leaf 1377131123 7 [2]) (leaf 1377296383 14 [])) (row 1377810103 9 [3] (leaf 1377658701 11 [11]) (leaf 1377819647 8 [2]))) (row 1396524559 13 [] (row 1377828827 19 [2,6,14] (leaf 1377828791 9 [6]) (leaf 1385772691 10 [3])) (row 1462058659 7 [] (leaf 1396686847 15 []) (leaf 1493687233 7 [7])))) (row 1537344271 5 [1,5] (row 1530218047 11 [] (row 1494253381 7 [] (leaf 1493762047 9 [1]) (leaf 1495263281 9 [])) (row 1531428991 9 [1] (leaf 1530404737 13 [1,5,13]) (leaf 1531442327 7 [4]))) (row 1543204867 7 [] (row 1542443527 15 [] (leaf 1542265537 13 []) (leaf 1542450883 12 [])) (row 1543492073 7 [6] (leaf 1543221247 9 [1]) (leaf 1549275877 6 [])))))
private def rowTree109 : Cache := (row 1759148233 15 [] (row 1722875513 9 [] (row 1711159873 10 [3] (row 1680564541 8 [] (leaf 1680459511 9 []) (leaf 1682171217 7 [1,2])) (row 1722763409 8 [] (leaf 1711161131 11 []) (leaf 1722873871 7 [3,7]))) (row 1736436887 6 [2,6] (row 1736227403 5 [2] (leaf 1735248969 5 [4]) (leaf 1736423407 8 [])) (row 1746691987 5 [] (leaf 1745431231 7 [1]) (leaf 1746786121 8 [5])))) (row 1965154671 5 [] (row 1783463713 12 [] (row 1760559103 5 [] (leaf 1759362853 15 [15]) (leaf 1777393663 11 [])) (row 1953476199 4 [4] (leaf 1911685093 4 []) (leaf 1963068337 5 []))) (row 2061663517 4 [] (row 1980625289 6 [] (leaf 1978268111 9 []) (leaf 2006623357 7 [])) (row 2063858077 9 [5] (leaf 2063339281 10 [5]) .nil))))
private def rowTree54 : Cache := row 1680371843 7 [] rowTree108 rowTree109
private def rowTree110 : Cache := (row 2307906617 9 [] (row 2080358881 6 [] (row 2078020963 14 [] (row 2064113347 11 [] (leaf 2064105853 6 []) (leaf 2064113473 8 [])) (row 2079833983 7 [] (leaf 2079453283 6 []) (leaf 2080112641 3 [3]))) (row 2147074051 5 [1] (row 2130434143 10 [] (leaf 2080366303 9 [7]) (leaf 2130702241 13 [])) (row 2147477503 17 [15] (leaf 2147205121 12 [7]) (leaf 2147483647 22 [])))) (row 2353650163 6 [] (row 2339500021 11 [3] (row 2321220529 8 [] (leaf 2307909173 5 []) (leaf 2338061147 11 [10])) (row 2340412119 10 [] (leaf 2339528963 9 []) (leaf 2351887777 9 []))) (row 2372664193 11 [] (row 2363734343 5 [] (leaf 2363454887 6 [4]) (leaf 2370535423 7 [])) (row 2382346423 10 [] (leaf 2382345857 11 [4]) .nil))))
private def rowTree111 : Cache := (row 2449008643 8 [] (row 2405137381 10 [1,7] (row 2397012097 12 [] (row 2396895377 9 [] (leaf 2396748699 9 []) (leaf 2396913151 10 [])) (row 2397044191 11 [1,7] (leaf 2397037751 6 []) (leaf 2397044609 11 [4]))) (row 2430187411 7 [] (row 2405426461 10 [] (leaf 2405137387 8 []) (leaf 2415616001 10 [10])) (row 2430205951 10 [1] (leaf 2430205927 11 []) (leaf 2430318409 8 [])))) (row 2666702191 8 [7] (row 2463319051 6 [] (row 2449454191 9 [1] (leaf 2449165183 14 []) (leaf 2463314479 4 [])) (row 2483008987 9 [] (leaf 2463624613 5 []) (leaf 2666685011 6 []))) (row 2714959867 11 [] (row 2668525291 7 [7] (leaf 2668489669 9 []) (leaf 2680123903 8 [])) (row 2733639767 4 [] (leaf 2732755139 6 []) .nil))))
private def rowTree55 : Cache := row 2386626799 4 [] rowTree110 rowTree111
private def rowTree27 : Cache := row 2064105727 10 [] rowTree54 rowTree55
private def rowTree13 : Cache := row 1377128567 4 [] rowTree26 rowTree27
private def rowTree6 : Cache := row 741691711 6 [] rowTree12 rowTree13
private def rowTree112 : Cache := (row 3062881733 9 [] (row 2987501303 6 [] (row 2734129143 4 [2] (row 2733981669 10 [1,3] (leaf 2733961361 6 [6]) (leaf 2734119881 13 [10])) (row 2793406279 9 [1,9] (leaf 2754601271 9 []) (leaf 2964183073 17 [3,7]))) (row 3060249277 7 [] (row 2988506623 9 [] (leaf 2987524093 11 []) (leaf 3002066783 5 [])) (row 3060809347 10 [] (leaf 3060435967 13 [13]) (leaf 3060809473 11 [7])))) (row 3360798113 8 [8] (row 3086984191 13 [] (row 3084529603 8 [] (leaf 3084522247 10 []) (leaf 3086983363 7 [7])) (row 3315375073 6 [] (leaf 3096419687 6 []) (leaf 3360775433 5 [4]))) (row 3395576521 4 [] (row 3364342433 4 [] (leaf 3362024927 6 []) (leaf 3380840081 10 [6])) (row 3407635753 9 [] (leaf 3407621879 5 []) (leaf 3428425783 6 [])))))
private def rowTree113 : Cache := (row 4128227329 8 [] (row 3927586181 7 [2] (row 3520668163 5 [] (row 3472418821 4 [3] (leaf 3455406949 9 []) (leaf 3493421033 6 [])) (row 3902751113 8 [6] (leaf 3554136427 9 []) (leaf 3906952389 7 []))) (row 3958141793 6 [] (row 3957059137 5 [] (leaf 3927640481 10 []) (leaf 3957060571 14 [])) (row 3961215571 8 [1] (leaf 3960834047 4 []) (leaf 4012739429 9 [])))) (row 4261379209 10 [1] (row 4159168771 8 [3,7] (row 4128235711 5 [] (leaf 4128231901 6 []) (leaf 4156522561 13 [3])) (row 4260632449 6 [] (leaf 4160716831 9 []) (leaf 4260888607 11 []))) (row 4615263623 8 [] (row 4294434817 8 [] (leaf 4261412863 19 []) (leaf 4451653467 5 [])) (row 4615827553 5 [] (leaf 4615812737 8 []) .nil))))
private def rowTree56 : Cache := row 3442012927 7 [1] rowTree112 rowTree113
private def rowTree114 : Cache := (row 4793223857 5 [] (row 4726639193 10 [] (row 4675535027 5 [] (row 4642440931 4 [] (leaf 4639337761 4 []) (leaf 4644238743 8 [6,8])) (row 4680779743 9 [7] (leaf 4676115753 12 []) (leaf 4703774563 5 []))) (row 4741068439 6 [3] (row 4727468701 4 [] (leaf 4726900757 8 [2,4,8]) (leaf 4727495879 9 [])) (row 4773253561 11 [] (leaf 4764692921 13 []) (leaf 4773281761 5 [])))) (row 4830937091 6 [2] (row 4794080201 3 [2] (row 4793497389 7 [] (leaf 4793497271 10 []) (leaf 4793827327 8 [1])) (row 4810274761 7 [] (leaf 4794088381 8 []) (leaf 4826581519 13 []))) (row 4860411901 13 [] (row 4831801263 9 [6] (leaf 4831800047 7 [2]) (leaf 4859800051 5 [5])) (row 4860664777 6 [] (leaf 4860608503 8 []) .nil))))
private def rowTree115 : Cache := (row 5461740283 6 [3] (row 4927244527 6 [] (row 4898909623 7 [] (row 4898413441 9 [] (leaf 4898342047 10 []) (leaf 4898908381 7 [5])) (row 4925852023 11 [] (leaf 4898937727 7 []) (leaf 4926652453 7 []))) (row 5259989169 8 [4] (row 4966041727 8 [] (leaf 4965421303 6 []) (leaf 5192271923 4 [])) (row 5337011233 6 [] (leaf 5260568877 4 []) (leaf 5429919743 7 [])))) (row 5510634497 10 [2] (row 5468257063 8 [] (row 5467959223 8 [] (leaf 5466172837 6 []) (leaf 5467963337 7 [2])) (row 5508540467 13 [4,8] (leaf 5468258177 7 [2]) (leaf 5509213531 9 []))) (row 5586747391 10 [] (row 5511304871 6 [] (leaf 5510725631 7 []) (leaf 5511315091 7 [])) (row 5977899007 12 [5] (leaf 5586812557 14 []) .nil))))
private def rowTree57 : Cache := row 4860673921 9 [9] rowTree114 rowTree115
private def rowTree28 : Cache := row 4639331209 6 [] rowTree56 rowTree57
private def rowTree116 : Cache := (row 6940954687 11 [] (row 6724140219 8 [3] (row 6631762363 6 [] (row 6169772641 8 [3] (leaf 6125778943 11 []) (leaf 6169774111 10 [5])) (row 6721856873 9 [8] (leaf 6721838021 7 []) (leaf 6722597977 6 []))) (row 6856930021 5 [] (row 6814954639 5 [1] (leaf 6814847329 6 []) (leaf 6856837843 6 [])) (row 6891429829 5 [] (leaf 6886820417 4 []) (leaf 6940173587 4 [])))) (row 7700121607 17 [] (row 7040930563 5 [] (row 6945692671 11 [] (leaf 6945673087 8 []) (leaf 6945712569 6 [5])) (row 7041482743 6 [] (leaf 7041482729 7 []) (leaf 7133801317 8 []))) (row 7922431799 8 [] (row 7917133167 6 [] (leaf 7859779937 4 []) (leaf 7921668087 9 [])) (row 8255471551 6 [1] (leaf 8255415229 4 []) (leaf 8256453769 9 [])))))
private def rowTree117 : Cache := (row 9288510633 9 [8] (row 8522760703 10 [] (row 8320475263 7 [] (row 8318158873 7 [] (leaf 8317330051 7 []) (leaf 8318329609 6 [])) (row 8321465311 10 [1,3] (leaf 8321304577 7 []) (leaf 8522760577 9 []))) (row 8902206603 6 [2] (row 8588861443 7 [] (leaf 8588345347 6 []) (leaf 8588877823 10 [])) (row 9231592393 9 [] (leaf 9159486563 17 [8,10]) (leaf 9279298879 3 [])))) (row 9586953521 7 [] (row 9454982741 6 [] (row 9407554081 7 [] (leaf 9352222587 10 [1,5]) (leaf 9413992729 8 [])) (row 9528287233 6 [] (leaf 9528286303 7 []) (leaf 9586429427 6 []))) (row 9620522113 5 [] (row 9588160529 8 [4] (leaf 9587636369 5 []) (leaf 9588178309 5 [])) (row 9621705817 6 [] (leaf 9621694267 8 [5]) .nil))))
private def rowTree58 : Cache := row 8317329793 5 [] rowTree116 rowTree117
private def rowTree118 : Cache := (row 10720556667 10 [4,10] (row 9796817539 12 [5] (row 9663471617 10 [6] (row 9662459647 8 [] (leaf 9662441471 6 [2,6]) (leaf 9662459903 5 [4])) (row 9720805267 4 [] (leaf 9663600087 9 []) (leaf 9721320283 5 []))) (row 10590578441 6 [] (row 10385480057 5 [2] (leaf 9853304779 9 [1]) (leaf 10520428077 7 [])) (row 10666808983 5 [] (leaf 10590624361 7 []) (leaf 10719291447 11 [5,6])))) (row 11173474303 12 [7] (row 10936479451 6 [] (row 10932345547 8 [] (leaf 10923480439 5 []) (leaf 10932355001 7 [])) (row 11017091513 4 [2] (leaf 11017081039 4 [3]) (leaf 11018352211 6 []))) (row 11947859113 8 [] (row 11860450879 9 [3,5] (leaf 11855967271 4 []) (leaf 11914452549 6 [])) (row 11949496393 8 [] (leaf 11948569253 6 []) .nil))))
private def rowTree119 : Cache := (row 13880322167 5 [4] (row 13443675097 7 [] (row 12395573023 8 [] (row 12346452991 6 [5] (leaf 12008203839 7 [7]) (leaf 12347805697 7 [])) (row 13263463211 5 [2] (leaf 12395667447 8 [6]) (leaf 13337893441 5 []))) (row 13689186311 4 [] (row 13582341697 5 [] (leaf 13443714737 7 [2]) (leaf 13582343041 6 [])) (row 13773456959 7 [] (leaf 13689278983 13 []) (leaf 13773642633 6 [4,6])))) (row 15925588799 8 [] (row 14265915397 6 [1] (row 13891297793 16 [] (leaf 13882057947 4 [1]) (leaf 13891346431 13 [])) (row 15704581661 7 [2] (leaf 15611019241 7 []) (leaf 15843336169 6 []))) (row 16642867327 11 [] (row 16624183297 6 [] (leaf 16512844927 5 []) (leaf 16626188353 15 [3,7])) (row 16642930621 11 [] (leaf 16642871017 5 []) .nil))))
private def rowTree59 : Cache := row 11953980001 4 [] rowTree118 rowTree119
private def rowTree29 : Cache := row 9621733339 12 [7] rowTree58 rowTree59
private def rowTree14 : Cache := row 6121618423 15 [] rowTree28 rowTree29
private def rowTree120 : Cache := (row 18910003201 8 [] (row 18702188667 10 [10] (row 18463326137 3 [] (row 18382445567 8 [2] (leaf 17176674313 4 []) (leaf 18463251161 8 [])) (row 18574722693 6 [3] (leaf 18557325217 10 []) (leaf 18577021257 5 []))) (row 18723045377 5 [] (row 18704497697 7 [] (leaf 18704244001 5 [1]) (leaf 18715936793 6 [])) (row 18907684181 6 [] (leaf 18723118081 5 []) (leaf 18909744241 5 [])))) (row 19327297527 10 [2,6,8] (row 19175254451 7 [] (row 19172950289 6 [] (leaf 18910019551 10 [3]) (leaf 19173907287 7 [])) (row 19324657697 10 [] (leaf 19307023363 4 []) (leaf 19324915711 6 [1]))) (row 19440295003 4 [] (row 19327352823 10 [] (leaf 19327351807 13 []) (leaf 19439255827 13 [])) (row 19595507713 3 [] (leaf 19441591993 5 []) (leaf 19708879429 5 [1])))))
private def rowTree121 : Cache := (row 23907958531 8 [] (row 21871853343 5 [] (row 21347937719 6 [] (row 19864184671 16 [9] (leaf 19864071859 4 []) (leaf 21181197263 5 [4])) (row 21742903297 4 [] (leaf 21648605317 7 []) (leaf 21864710107 7 [1]))) (row 22346947387 7 [] (row 22344176417 4 [4] (leaf 22036574017 5 []) (leaf 22344220709 10 [])) (row 23737304951 6 [2] (leaf 23721271393 8 []) (leaf 23907870271 4 [1])))) (row 27547284123 5 [] (row 24695866889 7 [] (row 24486477823 9 [] (leaf 24486291007 5 []) (leaf 24679236193 10 [])) (row 26885948017 7 [1] (leaf 26677647657 9 [4]) (leaf 27375134951 10 [2]))) (row 27764193857 5 [] (row 27763817281 6 [5] (leaf 27547285257 7 []) (leaf 27764114423 5 [])) (row 28312485211 7 [] (leaf 27779310113 15 [10]) .nil))))
private def rowTree60 : Cache := row 19861779967 6 [1] rowTree120 rowTree121
private def rowTree122 : Cache := (row 37405961893 10 [] (row 33285611521 5 [5] (row 33025949569 7 [] (row 31656484793 8 [2] (leaf 30978113431 5 []) (leaf 33025815457 5 [])) (row 33273151843 4 [] (leaf 33252179497 5 []) (leaf 33281218627 8 []))) (row 34355273761 7 [] (row 33285865471 10 [] (leaf 33285860863 9 [3]) (leaf 34355150881 14 [])) (row 37139562881 9 [] (leaf 36637764721 4 []) (leaf 37404376343 4 [])))) (row 38352715767 6 [1] (row 37815016081 5 [1] (row 37432000351 15 [5,11] (leaf 37408703049 9 [5,9]) (leaf 37630201747 3 [])) (row 38117543297 8 [2] (leaf 37928565793 6 []) (leaf 38352412881 3 [1]))) (row 38878493113 6 [] (row 38654107649 9 [4] (leaf 38649241667 5 []) (leaf 38654279681 9 [2])) (row 39191276911 7 [] (leaf 38880589933 4 []) .nil))))
private def rowTree123 : Cache := (row 49392123881 7 [] (row 44073708031 8 [7] (row 43729420177 5 [] (row 42881980121 5 [] (leaf 42876747847 8 [1]) (leaf 43439233671 7 [])) (row 44068114073 6 [2] (leaf 43743707109 9 [9]) (leaf 44073016963 5 []))) (row 47474609879 4 [] (row 44090079233 3 [] (leaf 44089923223 10 [7]) (leaf 44332668207 7 [])) (row 49358179657 7 [] (leaf 47815924417 9 []) (leaf 49391982569 6 [])))) (row 56299616833 6 [] (row 54757058567 5 [2] (row 53801091063 8 [] (leaf 53771894563 4 []) (leaf 54329363513 5 [])) (row 55521531383 6 [4,6] (leaf 55094388287 6 []) (leaf 55558758473 4 []))) (row 62444076941 6 [] (row 57063824869 4 [] (leaf 56624979841 4 []) (leaf 57070410499 9 [])) (row 62817776701 6 [] (leaf 62511234039 8 [3]) .nil))))
private def rowTree61 : Cache := row 39728133691 8 [] rowTree122 rowTree123
private def rowTree30 : Cache := row 28535368549 6 [] rowTree60 rowTree61
private def rowTree124 : Cache := (row 73852078081 6 [] (row 66571722487 9 [9] (row 66538630153 5 [3] (row 66043458433 5 [] (leaf 63337069121 5 []) (leaf 66504375841 5 [])) (row 66563350561 7 [] (leaf 66562754689 10 [5]) (leaf 66571091971 8 [7]))) (row 68706353251 3 [] (row 66571993057 6 [] (leaf 66571802593 6 [3]) (leaf 68182084489 8 [])) (row 68718821377 7 [] (leaf 68710170691 9 []) (leaf 68718952447 10 [])))) (row 76225781831 7 [] (row 75630032161 7 [1] (row 74817989797 12 [] (leaf 73852739113 5 []) (leaf 75311883793 8 [])) (row 75640078207 9 [] (leaf 75639554047 7 []) (leaf 75925244833 9 []))) (row 77299900407 4 [] (row 76705415167 9 [1] (leaf 76704386977 8 []) (leaf 77298851969 7 [])) (row 77309190107 12 [] (leaf 77308141571 6 [6]) (leaf 77765978611 5 [1])))))
private def rowTree125 : Cache := (row 98705080321 4 [1] (row 85753495693 14 [3] (row 79446589477 7 [1] (row 78822934903 7 [] (leaf 78382534039 4 []) (leaf 78826063201 5 [5])) (row 79456894939 9 [3] (leaf 79456667611 9 []) (leaf 85391750803 3 []))) (row 97933394557 6 [] (row 88146817651 5 [] (leaf 87482769281 4 []) (leaf 88164900287 12 [12])) (row 98011721807 4 [4] (leaf 97945724479 7 [7]) (leaf 98012495849 6 [])))) (row 137420996737 3 [] (row 114127648267 5 [] (row 111056773957 4 [] (leaf 98716384321 8 []) (leaf 111783538561 6 [1,3])) (row 133143444991 9 [] (leaf 126625939171 11 []) (leaf 136364134561 6 []))) (row 137437872127 11 [] (row 137422045183 9 [3] (leaf 137421905953 13 []) (leaf 137437511683 4 [3])) (row 151280156407 9 [] (leaf 149727862783 10 []) .nil))))
private def rowTree62 : Cache := row 78382479361 8 [] rowTree124 rowTree125
private def rowTree126 : Cache := (row 223439091529 4 [1] (row 176270883913 3 [] (row 154597630211 5 [] (row 153410830333 10 [3] (leaf 152471338937 13 []) (leaf 154449830701 8 [5])) (row 156766306231 8 [1] (leaf 154618003457 4 []) (leaf 157672275931 8 []))) (row 195867723199 6 [1,5] (row 189769080763 13 [3,7] (leaf 176293638077 3 []) (leaf 191292768223 6 [])) (row 219028462273 4 [3] (leaf 197541998851 4 [1]) (leaf 220525050881 6 [])))) (row 274842517603 5 [] (row 272729642881 5 [] (row 256815323419 5 [] (leaf 225326803397 4 []) (leaf 266286891007 4 [])) (row 274842255427 8 [] (leaf 272730423169 6 []) (leaf 274842255487 10 []))) (row 309231018017 5 [] (row 306821656447 13 [5,9] (leaf 302560313273 7 []) (leaf 306821660671 8 [])) (row 313496582281 7 [] (leaf 313494331393 5 []) .nil))))
private def rowTree127 : Cache := (row 1568196418561 4 [] (row 549687132289 8 [1] (row 352585816969 4 [] (row 336653657037 4 [1] (leaf 315293600119 6 []) (leaf 347886968841 6 [2])) (row 532573779967 12 [5] (leaf 430175566913 5 []) (leaf 549686607871 14 [13]))) (row 1099376361463 8 [3] (row 894268308487 8 [1] (leaf 605111671441 6 []) (leaf 1065147564031 8 [])) (row 1231581867391 6 [1] (leaf 1204166437363 7 []) (leaf 1410357111641 10 [])))) (row 9895528497157 7 [] (row 3158948444737 9 [] (row 2199001759777 6 [] (leaf 1778096185889 9 []) (leaf 2199002152993 9 [])) (row 7884924451841 5 [2] (leaf 4397484213313 7 []) (leaf 8001448045061 7 []))) (row 32195064358403 5 [] (row 17025120468991 6 [] (leaf 12635768111107 3 []) (leaf 19788716572837 5 [])) (row 50542773280801 8 [] (leaf 40127122374583 8 []) .nil))))
private def rowTree63 : Cache := row 313532612461 9 [1] rowTree126 rowTree127
private def rowTree31 : Cache := row 152470902713 8 [2,8] rowTree62 rowTree63
private def rowTree15 : Cache := row 63312915301 4 [] rowTree30 rowTree31
private def rowTree7 : Cache := row 17043546271 6 [] rowTree14 rowTree15
private def rowTree3 : Cache := row 2733836543 4 [] rowTree6 rowTree7
private def rowTree1 : Cache := row 208404587 6 [6] rowTree2 rowTree3

def table : Cache := rowTree1

def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_row {d k : Nat} {es : List Nat} {l r : Cache}
    (ok : (0 < d && es.map (fun j => 2^j*d-1) ==
      scan 0 (2^(k+1)*d-2) (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) : validate (row d k es l r) = true := by
  simp only [row, validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid64 : validate rowTree64 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid65 : validate rowTree65 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid32 : validate rowTree32 = true :=
  checked_row (by decide +kernel) valid64 valid65
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid66 : validate rowTree66 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid67 : validate rowTree67 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid33 : validate rowTree33 = true :=
  checked_row (by decide +kernel) valid66 valid67
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid16 : validate rowTree16 = true :=
  checked_row (by decide +kernel) valid32 valid33
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid68 : validate rowTree68 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid69 : validate rowTree69 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid34 : validate rowTree34 = true :=
  checked_row (by decide +kernel) valid68 valid69
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid70 : validate rowTree70 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid71 : validate rowTree71 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid35 : validate rowTree35 = true :=
  checked_row (by decide +kernel) valid70 valid71
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid17 : validate rowTree17 = true :=
  checked_row (by decide +kernel) valid34 valid35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid8 : validate rowTree8 = true :=
  checked_row (by decide +kernel) valid16 valid17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid72 : validate rowTree72 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid73 : validate rowTree73 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid36 : validate rowTree36 = true :=
  checked_row (by decide +kernel) valid72 valid73
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid74 : validate rowTree74 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid75 : validate rowTree75 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid37 : validate rowTree37 = true :=
  checked_row (by decide +kernel) valid74 valid75
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid18 : validate rowTree18 = true :=
  checked_row (by decide +kernel) valid36 valid37
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid76 : validate rowTree76 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid77 : validate rowTree77 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid38 : validate rowTree38 = true :=
  checked_row (by decide +kernel) valid76 valid77
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid78 : validate rowTree78 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid79 : validate rowTree79 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid39 : validate rowTree39 = true :=
  checked_row (by decide +kernel) valid78 valid79
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid19 : validate rowTree19 = true :=
  checked_row (by decide +kernel) valid38 valid39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid9 : validate rowTree9 = true :=
  checked_row (by decide +kernel) valid18 valid19
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid4 : validate rowTree4 = true :=
  checked_row (by decide +kernel) valid8 valid9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid80 : validate rowTree80 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid81 : validate rowTree81 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid40 : validate rowTree40 = true :=
  checked_row (by decide +kernel) valid80 valid81
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid82 : validate rowTree82 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid83 : validate rowTree83 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid41 : validate rowTree41 = true :=
  checked_row (by decide +kernel) valid82 valid83
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid20 : validate rowTree20 = true :=
  checked_row (by decide +kernel) valid40 valid41
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid84 : validate rowTree84 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid85 : validate rowTree85 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid42 : validate rowTree42 = true :=
  checked_row (by decide +kernel) valid84 valid85
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid86 : validate rowTree86 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid87 : validate rowTree87 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid43 : validate rowTree43 = true :=
  checked_row (by decide +kernel) valid86 valid87
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid21 : validate rowTree21 = true :=
  checked_row (by decide +kernel) valid42 valid43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid10 : validate rowTree10 = true :=
  checked_row (by decide +kernel) valid20 valid21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid88 : validate rowTree88 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid89 : validate rowTree89 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid44 : validate rowTree44 = true :=
  checked_row (by decide +kernel) valid88 valid89
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid90 : validate rowTree90 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid91 : validate rowTree91 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid45 : validate rowTree45 = true :=
  checked_row (by decide +kernel) valid90 valid91
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid22 : validate rowTree22 = true :=
  checked_row (by decide +kernel) valid44 valid45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid92 : validate rowTree92 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid93 : validate rowTree93 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid46 : validate rowTree46 = true :=
  checked_row (by decide +kernel) valid92 valid93
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid94 : validate rowTree94 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid95 : validate rowTree95 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid47 : validate rowTree47 = true :=
  checked_row (by decide +kernel) valid94 valid95
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid23 : validate rowTree23 = true :=
  checked_row (by decide +kernel) valid46 valid47
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid11 : validate rowTree11 = true :=
  checked_row (by decide +kernel) valid22 valid23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid5 : validate rowTree5 = true :=
  checked_row (by decide +kernel) valid10 valid11
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid2 : validate rowTree2 = true :=
  checked_row (by decide +kernel) valid4 valid5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid96 : validate rowTree96 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid97 : validate rowTree97 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid48 : validate rowTree48 = true :=
  checked_row (by decide +kernel) valid96 valid97
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid98 : validate rowTree98 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid99 : validate rowTree99 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid49 : validate rowTree49 = true :=
  checked_row (by decide +kernel) valid98 valid99
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid24 : validate rowTree24 = true :=
  checked_row (by decide +kernel) valid48 valid49
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid100 : validate rowTree100 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid101 : validate rowTree101 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid50 : validate rowTree50 = true :=
  checked_row (by decide +kernel) valid100 valid101
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid102 : validate rowTree102 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid103 : validate rowTree103 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid51 : validate rowTree51 = true :=
  checked_row (by decide +kernel) valid102 valid103
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid25 : validate rowTree25 = true :=
  checked_row (by decide +kernel) valid50 valid51
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid12 : validate rowTree12 = true :=
  checked_row (by decide +kernel) valid24 valid25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid104 : validate rowTree104 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid105 : validate rowTree105 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid52 : validate rowTree52 = true :=
  checked_row (by decide +kernel) valid104 valid105
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid106 : validate rowTree106 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid107 : validate rowTree107 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid53 : validate rowTree53 = true :=
  checked_row (by decide +kernel) valid106 valid107
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid26 : validate rowTree26 = true :=
  checked_row (by decide +kernel) valid52 valid53
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid108 : validate rowTree108 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid109 : validate rowTree109 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid54 : validate rowTree54 = true :=
  checked_row (by decide +kernel) valid108 valid109
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid110 : validate rowTree110 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid111 : validate rowTree111 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid55 : validate rowTree55 = true :=
  checked_row (by decide +kernel) valid110 valid111
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid27 : validate rowTree27 = true :=
  checked_row (by decide +kernel) valid54 valid55
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid13 : validate rowTree13 = true :=
  checked_row (by decide +kernel) valid26 valid27
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid6 : validate rowTree6 = true :=
  checked_row (by decide +kernel) valid12 valid13
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid112 : validate rowTree112 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid113 : validate rowTree113 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid56 : validate rowTree56 = true :=
  checked_row (by decide +kernel) valid112 valid113
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid114 : validate rowTree114 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid115 : validate rowTree115 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid57 : validate rowTree57 = true :=
  checked_row (by decide +kernel) valid114 valid115
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid28 : validate rowTree28 = true :=
  checked_row (by decide +kernel) valid56 valid57
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid116 : validate rowTree116 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid117 : validate rowTree117 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid58 : validate rowTree58 = true :=
  checked_row (by decide +kernel) valid116 valid117
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid118 : validate rowTree118 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid119 : validate rowTree119 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid59 : validate rowTree59 = true :=
  checked_row (by decide +kernel) valid118 valid119
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid29 : validate rowTree29 = true :=
  checked_row (by decide +kernel) valid58 valid59
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid14 : validate rowTree14 = true :=
  checked_row (by decide +kernel) valid28 valid29
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid120 : validate rowTree120 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid121 : validate rowTree121 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid60 : validate rowTree60 = true :=
  checked_row (by decide +kernel) valid120 valid121
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid122 : validate rowTree122 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid123 : validate rowTree123 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid61 : validate rowTree61 = true :=
  checked_row (by decide +kernel) valid122 valid123
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid30 : validate rowTree30 = true :=
  checked_row (by decide +kernel) valid60 valid61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid124 : validate rowTree124 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid125 : validate rowTree125 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid62 : validate rowTree62 = true :=
  checked_row (by decide +kernel) valid124 valid125
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid126 : validate rowTree126 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid127 : validate rowTree127 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid63 : validate rowTree63 = true :=
  checked_row (by decide +kernel) valid126 valid127
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid31 : validate rowTree31 = true :=
  checked_row (by decide +kernel) valid62 valid63
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid15 : validate rowTree15 = true :=
  checked_row (by decide +kernel) valid30 valid31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid7 : validate rowTree7 = true :=
  checked_row (by decide +kernel) valid14 valid15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid3 : validate rowTree3 = true :=
  checked_row (by decide +kernel) valid6 valid7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid1 : validate rowTree1 = true :=
  checked_row (by decide +kernel) valid2 valid3

theorem all_checked : validate table = true := valid1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

end

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound from PR #43647, using the Graham path inequality from PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · rw [choices_eq_reference]
    apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  rw [choices_eq_reference] at h
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound

namespace OMA.ElevenCensusReplay


def children (present : Bool) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else
    some (ps.map (after s))

theorem one_layer (present : Bool) (k : ℕ) (s : Node) :
    run present (k+1) s = ((children present s).map (fun xs => xs.all (run present k))).getD false := by
  by_cases o : 2*s.denominator ≤ 2^s.twos
  · simp only [run,children,if_pos o]; rfl
  by_cases g : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos
  · simp only [run,children,if_neg o,if_pos g]; rfl
  by_cases b : 2^128 ≤ ceiling s+1
  · simp only [run,children,if_neg o,if_neg g,if_pos b]; rfl
  by_cases u : ceiling s < floor s
  · simp only [run,children,if_neg o,if_neg g,if_neg b,if_pos u]; rfl
  cases h : choices present s (floor s) (ceiling s) with
  | nil => simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]; rfl
  | cons p tail =>
    simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]
    split <;> simp_all [List.all_map,Function.comp_def]

theorem link {present : Bool} {k : ℕ} {s : Node} {xs : List Node}
    (layer : children present s = some xs) (rest : xs.all (run present k) = true) :
    run present (k+1) s = true := by
  rw [one_layer,layer]
  exact rest

def cutRun (present : Bool) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s => if refs.contains (k+1,s) then true else
      match children present s with
      | none => false
      | some xs => xs.all (cutRun present refs k)

theorem cut_sound {present : Bool} {refs : List (ℕ × Node)}
    (known : ∀ z∈refs,run present z.1 z.2 = true) :
    ∀ k s, cutRun present refs k s = true → run present k s = true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known (k+1,s) seen
    · have skip : refs.contains (k+1,s) = false := by simpa using seen
      cases next : children present s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        apply link next
        have all : xs.all (cutRun present refs k) = true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact List.all_eq_true.mpr (fun q hq => ih q (List.all_eq_true.mp all q hq))

end OMA.ElevenCensusReplay


/- Reuse the proven remaining-weight cap on progressively shorter candidate
lists. A larger supplier horizon sharpens this cap while the next prime still
obeys the original smaller horizon. -/
/- Independent kernel-checked checkpoints for the extended-horizon pair search. -/
/- Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies the Graham path bound used in PR #42675 to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes true a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · exact Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed)) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes true a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes true a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes true a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes true a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenRapid

namespace OMA.ElevenRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices true s (floor s) C)).all (fun p=>run scale k (after s p))

end OMA.ElevenRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

private theorem no_prune {a s S x xs scan} (r : Realizes true a s S)
    (ha : 262  ≤  a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p  ≤  scan) : cut s x scan xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=prices s (x::xs) scan
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P yesParts.2
  change W   ≤   (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W   ≤   v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold   ≤   N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)   ≤   N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _   ≤   (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _   ≤   (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)  ≤  2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem mem_keep {a s S hi scan p} (r : Realizes true a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p  ≤  q) (hiP : p  ≤  hi) (wide : hi  ≤  scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x  ≤  p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

theorem run_sound {a s S} (ha : 262  ≤  a) (scale fuel : ℕ)
    (r : Realizes true a s S) : run scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi  ≤  scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  scan+1)
      then false else (keep s hi scan (ElevenCensusReplay.choices true s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos ∨ 2^128  ≤  scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p  ≤  scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenRapid

namespace OMA.ElevenRapid.Guided
open ElevenCensusReplay
inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=ElevenCensusReplay.choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)
end OMA.ElevenRapid.Guided
namespace OMA.ElevenRapid.Guided
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {a s S x xs scan rich codes} (r : Realizes true a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {a s S hi C p rich codes} (r : Realizes true a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes true a s S) : run fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=ElevenCensusReplay.choices true s (floor s) C
    have eqps : ps=choices true s (floor s) C := rfl
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (eqps ▸ mem) (eqps ▸ cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenRapid.Guided

namespace OMA.ElevenGuidedChunks
open ElevenCensusReplay ElevenRapid.Guided

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

def check (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>check refs k (after s p) t)

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenRapid.Guided.run q.1 q.2 (witness i)=true) :
    ∀k s t,check refs k s t=true → ElevenRapid.Guided.run k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenRapid.Guided.run k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check] at h
      simp only [fill,ElevenRapid.Guided.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check refs k (after s p) t)
            (fun t p=>ElevenRapid.Guided.run k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (p : Point) := ∃t,ElevenRapid.Guided.run p.1 p.2 t=true

theorem join (p : Point) (refs : List {q : Point // Closed q}) (tree : Tree)
    (yes : check (refs.map Subtype.val) p.1 p.2 tree=true) : Closed p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed p) :
    ∃t,ElevenRapid.Guided.run fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedChunks

namespace OMA.ElevenPair2331

/-- The residual balance leaves 37, 23 and 31 available as children. -/
def root (parts : List ℕ) : ElevenCensusReplay.Node :=
  ⟨[37,23,31],parts,257*3^4*37*23*31,30,32⟩

end OMA.ElevenPair2331


/-! Checked finite search in the 23,31 branch. -/
namespace CensusTail211
open OMA.ElevenGuidedChunks
private abbrev Box := Point × Tree
private abbrev Ticket := {x : Box // Closed x.1}
private abbrev good (x : Box) (rs : List Box) := check (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def give (x : Box) (rs : List Ticket) (ok : good x (rs.map Subtype.val)) : Ticket := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok

private def b0 : Box := ⟨(70,⟨[191,547,3967,9397,131071,524287,1048447],[2],649037719742955124484664039007881,110,1048448⟩), unpack 141 0x34afc17733898f98cf897ce662a43fc7b0d8a13e3e85201f8f602a43fcd610a13e6b0801f9a40219f369ccc33e1d0ff9d400201cc4c6519c2c62698ffb85dc20a3c8006901cd3631049ac0126b00081c623188a0d20503480040119f369d440c2711281316150112019fd184e60902f85c5802719cc3205f0b8b0017c089004be6e33e732000fcf6035cc58c80463180d20103088a0d6102b48405790141a40a069038626308b86630941a412003f7b0000fda400ff89e9cc43fe6899cc32007eb8b04801f91202bf12f8cf9b9d405487f8f6007fc74c61067cdcc610e6630688ff84beee681427cb7b08c79427d66fefa05487f8d6013734e6707131f75180c20003fd3d8812d6102b5800e0bef61901b7b0a406e2c00163000790a418f1ef57b08ab348009d8c8602c205004fbd83411b188069000d200100cf84dac63d708d8c4a03d8540ef600c1610808240be0f60684ec6101004c725f7315817c4a2c002f8690017c0890017c1a4013718c6024005fb580017ed601076308b2b58140d2004c630c803f1e4001e4037d0cf8b99400fc7908063d5ec2157849f6b161122bc8009eb18dc09b18400fc27db412007e1fef60003f348097c26e3fec621ff19f09eb186400fcf609003f3c80f7c6e233e750801fa512000890121fe2bd80e233e87e4bece0388cf8afd8c01fe18f1bf92be845fc27d6a3de7f0847c0fd26d05863c0fe4da01ff3857e2e6338ff88c610c67dcc6106e630067cdfcc4c7cea2047d257b00e3fe26300915e4025f319f13280725f15f8b98448af20⟩
private def b1 : Box := ⟨(71,⟨[191,547,3967,8191,9397,131071,524287],[2],5070612021794659553276305949193,103,524288⟩), unpack 92 0xafcf4125f753243fc18f57b0803f1a40b48af635487f87b10084057908519161051ec0007e3c8405791008403c800b58b0243fd418f7b105f941e44034800a7b0826dfc40597b0014f210100a1a42007e6b008fa5418f7b0851a4202f86b0808003fa4be05dccc27a0cf8ffb998a09f0f61b504f87d02c83fc6b018ff9ae7528135cc4143d82c2867dec00200120c131914b04fb6803098c40438880400200100609cc202001000d20010008020ddcc5205f16f60902f85c5800be0790033eb99000fc7b0009846021119f1cd8c1200fcd609003f3d801eb9d4200fc3c8003c80a079002e318418c6101a401fe15f915ec223e13e5063dec20bf03f0d60b01fc8d601ff704be2e63389ac610c7630805f1a4019f32bf125f3a88057900e23180057900f4433eca038ff84be2e61015e41a33e119cc61fe31e3de07f23d8001fc9a403fefa09cc21ff7d09cc001fd92f20⟩
private def b2 : Box := ⟨(73,⟨[191,547,3967,8191,9397],[2],73787819991507878409,67,9398⟩), unpack 100 0x63e633e6feeaa525fd119f3532144b584516403fe33e61319172a35852a1ac2146b01efb984ca53710cf98ce93e0e92fb28c05442d7058c006a6001a4205690ac15ec01469002e33eaa61051009aea6119f1d3aa800400a690849ac002002c8026d318b4233185412f60501e4031398c40348140790008003c800fd7234844a9ac322adac250690a5431e6d04863ed56c0188afd8c4254d2007ff454c4067c54c03454c04a8d20d302c6409f5a8d6095a96c07107fd8c4146900623feaa1025300a1a4014690016400590acacb20d046c250afa87bd2fe20bf0b57b080d2001a4001f04f80fc690001f9a42b21fe3de18f6b08c79427ecd61580fe4d61243fd4d610bf146908080e33ed163112f9f467c58c257e3fe6e2630803f93480e33ed16302445b10a95b02a4b6b0a9234842a5ac20348030a88c01f8d22007e3486c063d5ec450690245abd84040a0c784f87bdec063e3fe64be2a610236115a87bc27cd6037f2bf19f11ff363008ff92f995fbb184a04f9a40187f8d60⟩
private def b3 : Box := ⟨(71,⟨[191,547,3967,16381,75181],[2],1180611570596956596387,71,75182⟩), unpack 80 0x1a19f3a98ce25f353108cfe95f9994a15f95b358450d6102c840424a8d210a358404003fb18f4b580afcc7dc7fc4c6409f158c79ac203f48d2121f17f03f9b358417e29a45720be31e3588069025566b08c783dea6d0849ac40a69081a9ec00a690814f60585f94da09158c7ad84a16422c964231e23e595b0ac2fc63d56c228b6229cba10110080040539744022010009a4002201000807fcafcc67c2c620cf8e8c2301f8bfcd9ac02bf19f1d5308cf8dc54c6d18a98402fd5a4002fcb20017e569015f8cf8e98f98c003480497cc67c63100fc1a40125f319f53000fc1a4003f0b200c358060584609f10d2190afad8f620bf0b67b100af6002f893d840b6f61025ec4020015e4202a240512d21009f5690801f9ac202101ac015f704f893df4024be6731f19f73094e1e4030b60⟩
private def b4 : Box := ⟨(73,⟨[37,127,191,547,3967,16381],[2],73791167585361980373,67,16382⟩), unpack 79 0x18c7c5d8ce31e50f79ac323df6a24f36f7f092a1fe6b080bea9e19f6f0815ac403dead6002b48455e127ab68016a99417c1642ab04f9ac23de31f203f3585215a422c8d61055b0808006919807e348493c4a7c91ef7b1245fc7bc49eaf62029e449b00bef63047c96f1015ac40348003c8004200be3c807bcb21ec29057918a04f9ec602bd800c7807e8d0008050790850bf2e2c048bf81feb1602c818f7b0851ac2b013eda1010850f201279231eaf610100a17f66b01215e429b0af212c88f8c787bdec415f285fdb68a415ac2b20d6003fc0bf2da1013e56f00c7942fec3def615817e431ef6124ab7b0d8a4bd84147b0803fe5ec201e42004fac48006b081f8c78efc96f600ff013e3d8003e0ea611ff3df25f15fbb28069d8c2034805fc19ac211f04d61047c13d805047c5fdf402823ed60057e26c6155f19fcafc4dd400b46e610233fac60⟩
private def b5 : Box := ⟨(76,⟨[37,31,127,191,547],[2],35201686041369,46,548⟩), unpack 116 0x6898cf92fa99c25f3431a84909472109f51e805fc34b0005fad800b2100be6b62095b0a8490a9b4b6118f539740026b1027c2d8404401f8b2101a42053c8176c27c7fcd6050b6b0da85b00cf982a651a6a6618504401f8b215485fedac2152d212896b1015ac002031ff125fd530a407e59000bf11f5b10248840bf4b0ac89600ff027cb6000be17eb61002fb584356c05047d6c0610c40bf525802218405f16c050b201a6a602bf7067cd8cc01f696f82fc47db4408b63708b22092b61b087fd7c0ae04f9ac32701f9ac2092d62b0433ede1494690805a4005690881ac202102c80196c413eb09ac231e07f721ec490ff52af15fbe8013ea0f60505b0030ff3585457c93c1fe6d00e05f0bf6b08702f85fbd8007ed5047dac0233e629880bfb25b0017f646b000d203890c40921027c96100fc96104900cf98afd1420ff52581217f15b0008017c1ac8867c7fc11f16b18dc5b000d221ef00be17ed6202c8a4b2b5842a5ac2056b016d2b602df1ef0dbc17c2fdf400be716c061e33e08f8b78027c17c4b03988cfa184622888b217f5b00c5aa6038747fd8c6233a98813eab5b00235308cf84f7cd540506d2038747fd8c06e3a860⟩
private def b6 : Box := ⟨(72,⟨[37,127,547,557,6121],[],2252181928435237,52,6122⟩), unpack 74 0x2b23d4817c47da4449e631ea5d10d459201f84b481201fac8401f96c205900d4591042c880ad2102b480912c84096c205901278427dcd621226908a1a4413e52dbc1228d600303f690803f335840fc91ac5207e16c2a0b21928f79741607e48f7b682f4d47fcd601e46b103fc63cd4d62027ed4d620a13e6b088f803f358417e29ac2a256c3722ad8063c1bf509f3d845fec01f9ec211f90f7a8c7be85425ac37215ac120ff18f10dfbd84a0790c941fe31e7b02963581a55f205f11f7b0024852258c27cba5b08c78df80fccd6111f928d62b0bf516c250ba0911f50d61285f86d0ac0be37805248400fd64214b615492c013eba4b0832c8ca1642a0b61010007e65b058f781f996c005912c17e2feb6114962309612c92c01fe31e52e8017e463c960⟩
private def b7 : Box := ⟨(70,⟨[991,1093,6121,37591],[2],576468668072711709,60,37592⟩), unpack 78 0x1cf50ca17e56ad840401d21944c43158c96104921244b6001005f9492102f892101024a96004cc231988333000803a43068cf88ff9a9901fe31ea0bf6b08f780fe463d6fa1b90af94f6205f92c7b0829de409507fb5f42003f37d0802f2050590927a87f8c782fdac201fcadac407faa5ac217e0c795b41207fa9ac20be06908a93585491ac2036d100800420203df7d25f19f1631983fc63c93c17dac400fe4d23243fd4d6105f0348402d2190c7943fdac2b2b2d80b18f03f96b0ada457cd620bf0a69080d6114348450d60053484007ed61010a81ac1618f03f93580213f63de6b0803f9348642db58447d44b5840ad21017e4690829ac2034804be6fa2c621ff09b98c400fe4d206826c611ff692f89b18001f8d2037f371ffd1630807e1a40e296404847d6c00920⟩
private def b8 : Box := ⟨(72,⟨[37,127,991,1093,3061],[2],36036136543773141,56,3062⟩), unpack 73 0x3fe0ea995c7fcc7c4bea6300fa40dfb581616c03fee4be15318c78b5d0067cc7fd0c405f0ba0048210ffe88cfa98006b06b95f82c651c67dac64009f0c7bd8002fcd6109f005f3d80c7c1737f3731857c09f1ec01bf013e18f8b0198f90fcf7dcdfc60c25004fc4800690041ac4306b107f844bd88b2187dbd8807e25ac402002b48003f25ac6020010825ac0056b0a8cf896b0822c8408d6050ff04c58431e13e55e162c42c86df7161007e4bd8c0400210a3deb7d000af61525fb12f610d631eda1023484064f60581f927898b08a0f210f78ab7b09278c782bd8142dac0083d802057dac20815f7b01cc97cc7d4c4186b0821ac219f087b018f988ff95fa98457e219f25f630811ac0303d80e2189425804c67c7fd0c409f05fd7400e8cfa9847fc3a33ea60902b60⟩
private def b9 : Box := ⟨(74,⟨[37,127,383,991,1093],[2],4508931818446623,53,1094⟩), unpack 116 0x27298c585ac6242d601216b16853bd88548f79ec2a4847c63c97e2c4524f02ff5f4203480a3de95be80e24f2b684218f1ac419f10c79ac237ed359ec20ca79103fc653d8463c13e107fe34404f9478b082f82ce2c0907f948b1282d1600bf2822c205f022c202050af9d28d007fc431e1df7b00164213e18f0efaf8407eb2d8424d6109f0a690827c3fc53d8407e13e0f61007e1e4200fc3c81458dec203488b0d611211f6b08af849f211f7b001f98358807e63de358408c7877dec22be43e3b0efbe8413e28f2204f8af9423efa11ef027c02fc58c01f867de62c05027c4584007e7908085407b01413e6dc588504f8f60007e3cc584166b1a1b091468403c80abc13e2be508fc68403f0ff0afc2fe342013e02fc586407f8b16105f0116001f98f787b00cf8c497d4c8b2174418f9127ae8490c7ad840fc2fc2be358405f1640631ea1ac4790ef9ac437e350bf9ec409f17f21f02f9f4207f85f95ac0a2be53e908fa34418f09f1df017d1622463c47ca8b088f8a17e22c20bf00be7d080800544842fc05f089082fc05f1f4123de1fe017d16200fc47c6fd28b180ff0bf2bd807bc03f0bf15f22c002a24223e05f8af947be340518f09f1df5bd84481f88f9ec2b28af85f9ec0ab0ef9b40318f50f6000fb423fea611c233ec6202511012984c3fee4bea620b467d4c401f86b0803f0f6005a33ec6004f966b068ff84a600c1630851a40d098ffb188462988262986c07f25b000fc2c81a7be263feca0b28b60⟩
private def b10 : Box := ⟨(65,⟨[547,1531,4603,7927,16381,75181,131071,524287],[],664614303896777810948526612291486293,120,524288⟩), unpack 74 0x24a01ff123008f7dc58c87c63c29f02fbd84a08f8c79ec4034882d5ac002bc80017ed61002fb484005f7b007bc0bf42f2df58f1807fc962c4005f0ff458814d2000891029a40a06b04807fa8f7c584a1c5fdf42003f6b0023e04fabd8920c781f8f7bf840690815a40b05f807e8b0802f9de42a03c840402831e1fefa0002f912259b07b02d8c7897b0127827ca71ef8b114047e62c8002f8c7c5840a790818f16e2c165017e8b1140f21025ec2083d8164063df422c57b04815ec250b7b080d210a34824a0f600f781f8318f8b0831e06e3c231e4823eb1629b147b0964368406b04d8a3d805fd5619f04fc58417e539162008c7a2c6a00bf7b0941ac203f06b0807900017c891280f60504bd8000be4489640f605b097b05817c1bd85202f61b280bf7b0a4a368401f8d6100f20⟩
private def b11 : Box := ⟨(73,⟨[37,127,547,991,1151,1531],[],1153586230352888491,61,1532⟩), unpack 126 0x18f036b180bf8b690017c2fdac431e05fdad8000be17ef6036f42f047c5b4207f613e24f358ca17eb359141ef08fcbd840ad2001008fa5477c93db4813e5aad80127e8b5807bc17c11f96b002fcb6be00ff2556c203f0b210a9604a88f863cf644817c6b180d2003f4d96c0286900f7927817ee5ac492847dac76502fdac02a56c20201459026c56b0d9646b0005fb93d8c3fc2cb58c0690a9276b000fc05fb58007e1640053d88057905829ec2526dac02e5493df420a23e31ef6101a4037e49eab96b083fc63c56b0807f2348401f974003f09f16c0023e2d620b51ef7b10047d5eca05690018785fabd800ad2001a40034802af15f524f97d1003f1a40034800b210918f6b00ff808f8bd88218f1ac21ac5fcf61527f2c5fc93dec000bfd7b082f81ac0b02d6200b48897c90bf8bf8863c409f35892d05f358541ad81463c04f9ec323de31e01f9ec24b417cf625036b00180fde421278463cafdf40063c17e23ef6205358c06908a0f212405f3c8828d2148c7a8de05b48d607013e6b10af9803f3d8403e306d0014f60002f85fbd84005f0bf8b001f925b02ac1df37b081f8cfa46b0851ac2145fcd6221f013e23e7b106fc03f0bf3d8942bf6027e2c031e1fe28f62b903f18f1ac2524d21483fd4d211427d6d61010240fc63c0ff7b09578c7c81fd87fdf40005f3c86c13e017d16100fd26c584022420bf2078b08a0716118f058c58402c48552b1ec013e07f8bf9ac203f0690a827c7bc23e3fefa05816b0c863d53c47e2fe0⟩
private def b12 : Box := ⟨(60,⟨[1093,1151,6121,262111,524287,4194271,4811581,8126431],[],44601500138649432793949382304229850699950407,146,8126432⟩), unpack 72 0x521f11f9033f162b0bf05f0d8b1ac2fc0ef8c68d47be40bfa2c2e900be31f1630c79c3de58b0814891016c63e2c0a1218f8b0005891160c7962c0a03de98b00ca33e2e6c203224424231e8b0850890c850c78f7c781643916101512201662c002cc580044011200a1e42283c8853b1ec004fab8c787be34002f82242017c3d85560f60280e2c20220089000790daa419f7d01447c0e2c4017c2246502240902fb48b02560be19f7b0daa43c85c06f63180bd8c32bf1278bf8803c80084585404480339878bf8408c8b08028908058908044803018b00c05ec41817b08108b0808802240b6045803018b01cd1bf8000c58404207e91af6005f8af82f878b101fe0be0e2c200fc22c201e4002f87f838b0811f09f062c2007e224213eb00fcf60⟩
private def b13 : Box := ⟨(65,⟨[1093,1151,6121,75181,131071,253951,262111],[],1298078252605594156476073138634281,111,262112⟩), unpack 112 0x1a1fe653d9003f079100ff593d8417c07b00896bd841479081f88f92d7d00c0fec63c7b1162beb27b105f8a1ec402002f85be8403c82415f29ec2503fc7b080be04f9ec0083c885fc190cfbd840fc5fd7219f7b0c90f88f9433efa1b0bf05f1af62585f817d1a8c7c83d84cba08fbd88a48f2008e05fc5840c05f890a83b22c4032458063d41dbe8004401e40146908a1a423057b08085407b000be0f2100be3585561ac05037b0808803c800690daa433eda009f08dfd87fdec03de303fb18f22c6487f95b163010281fe362c405f0224601120525a458467c5391616830ff468430423f161060847e6c002fc9af61524d7b080790a863cb1ef7b002fc031620031615011212c8f7d8fa0017c112103fb05f87b00509f1e2c2003f1c58400c584022425127b08b18f53e8428791028f61162cc5801648b02c31e37eb28b105f851163010017c171a100890017c08b08082561bf2a3c20bf283fc8b100be027d160001f9121008902c290ffc58877d6190ffc5842ff2b50cfc58803e31e23ea9067e2c2b0bf15b1612417c3c5842838b0c80316101081fa41ec013e31e121fb12fc680709f11ec20c0fecf61010ff3d8847c04f610ff0bf0a7b1008804001120505bd800fc487f9ec3207e057cfa0⟩
private def b14 : Box := ⟨(64,⟨[1093,1151,6121,8191,75181,131071,507901,524287],[],42535425583916427919321702310810953957,126,524288⟩), unpack 82 0x7f987bd51630c7827c4458cb01fc867e2c4483fd5b16105f00e2c40162422817e7b08017edec20597b0d863c2be8000c58402242503d802844882fc28f16015f1413e78b0c801f9e2c2900c589404488a24f063e62c05487b0008403c842879100af2101ef05fb7d0028890003f9362c202205f00e24007e027c78d01603f922c22483fc8f085f85112109f05f022c20162c0a49e0ff31ef22c400fc224601feb28b082f808b0003f9b0cfc584027d4f1620089004f803161903f022c207f25867dec3255867dec201be8c017b18080044016240a03d80042a6811f8d0002f62011005890280f60010a808b0002f61003160101ff2d8b081489081f88f896c68000fc448818f01fcda2c2241fea8b105f85116102fc823401fe2827c8b14801f916004f801fa2c201121245a34228945804b25161092a24207e2fe5a5160027c431e458404f8863d1e0⟩
private def b15 : Box := ⟨(66,⟨[31,1093,1151,6121,75181,131071,262111],[],158457441911130174131065706761,98,262112⟩), unpack 99 0xcfac8f2306a69187bc3fcd4d6218f581fc897df42505f87fb5ec2007e3790802f6100f2103f92cd60027c433eda205348417c0d20307fab5ac600fc6d2100b58406909525b0483fd5ada00bf10ed6102f83690a82fc76d007bc1fe6a7b1003f0f24013ea77b0120ff53d842fc50fa03b0afa867dec631e504f9df4200bd85407909523582541fe6bd84a04f9df424817f0c8a1ec250690a81ac20358404202011f191afa105f9477b0a82fc3be84017b10079000790941ac0291af610a1e4207e23e935ec018f04f88f612c07f27b0850f22005f1ec20200ff017c13e7b0083fcc6b0809f1358427c0ff1368043e33eb23d841bfd0bf522c424f07f98b162007f622c6013ea18f8b0808000fe4f61001f9e400274588022421fe0be0631f16100662c56a49e1b78f7cc5845b07be62c22418f58b0852d161051ec00162422c57b0c962bd84147b08b50c7bf800fc04f9d161903f077b0001f8890890916205112103f17f2424f8d004f961157c6800ff324f162c4027c47bc8b0d803f93d8403c8817d20f602809f3c86400fcf61281ec2a03c8004f88f60913f8ffad9160⟩
private def b16 : Box := ⟨(69,⟨[31,1093,1151,6121,8191,37591],[],18890066517121916736181,75,37592⟩), unpack 102 0xc7bc16b18363de6b1185358ca0790a451e422bf229dec32a0c79df423df21278bf8bf84042486b0041ac428691005ac0016900a1a42020530c78d610566f08a934840400d479103fc31eb27b1014f2218f01fa6c3ff160027d6a7f0283fc31e3df28b0803f49122013e53c58417c038908084287b0120ff2a2c223e48a8d058df893cd463d1602bfd11ef1ac625f7918f1ec63fe37fa6b67b1807c2bee293d8807e07f994f619057dd4fa0519f15f72516228cf8afba51615343fcc8b10709f122c40607f68b1008afca2c40509f458047c25516150bf022c205f022c3205f063d71600087fa2c423e0145843fc2fc151620483fe2c402bc88057b0058b16002912101413f360502e2c007e121fe8b0c81f80afa3400c0fec8b0883067e2c223e02d8b084f8bf810cfc5800f7b84f8a2c207bdc27c51e0b51ff1bfd4a2c005f11bfd3b3586437fa367b0ba8dfea4f61b32af1bfd53e85222bee25f7d08a0ff33d8427c07f89f4203f027ecf611183d894079105fa81ec05013e790cd803f3d8403c8403d840420200bf043d843fc2fc21ec205f03c8520be0f61281ec0a3ffb63de6b0a867ec63cd61366cd610b2690c9ab67b0495f88f78d600c7bcabc2f60⟩
private def b17 : Box := ⟨(71,⟨[37,31,127,1093,1151,6121],[],288282398864470399,59,6122⟩), unpack 75 0x48b59143ad8067cc3dc578f7f0807c156c218f1ef0ad8c592c85449ac2524de00463c6b107f964691e84f87f8f7a9b4601fcb5ac031e603fb12fbe80603f1a44083fcd6101a42a17e0d60908af867dac223ea96b58542fc6b5840be0dac202f869100852a2d800fec17e5b0027ca5912c0fc27c6b1a407ed6b0803f736b0003f1a44283fcd60548af867db420348000fcd2155c8df9ac20be02fcd2301a40020005f358404203688040020104f8b620827cba1007e5908813e5b102f82d800b215027cb60b109f0cfae82457c9fd6c7d028dfac63cd601bf118f16c2a37f631e5b0029a440aed61063c6ba202c88c31ea5b0daa5ad600ff126b00cfac2b616a46b08cf8afb957c9b42194d2103fcc7bd4f61027c463c7b0803f9b3d840a79105f829ec01fe027d4f619007f67b005fd8ab60⟩
private def b18 : Box := ⟨(63,⟨[37,127,1093,4603,16381,524287,3135487,4194271,16248703],[],11150373049126097143175668774745118615163529,144,16248704⟩), unpack 77 0x90abc63d5362127828c78f7ce896bc48f15788fa8ffce8d65243df3641525c5805488b0851ac04ad48b0855b58048b716029258abeacb20166c604adce840400162400063d66c02925cd809141ef9b08c782a62c05a454d8c57e41516058a4c58403c8092818f9b0851316100b121023e4ac680b16455f3a101662c401f897b00058901e78c787bd6a8f08c79523d805011f8b00f7957890c781fcd90061e23f2b364282766c8284c58050989012151615481fe3def612546b08a1a4058661e8d0d8df8c78a49efa028093e76acd6501df99d114017f16028116100b1201426e6402826644a022401fe02c58090518f9b1480b12000b12050c78266c443e31e52c7be340020093c0c7a9cd8405b8b0ac87f86d002c17c7be2c2592af610a3480018f05f79b0831e2562c2143c80b202ff1610a1ec204bd8403c8402c4813614abe34231e591b40918f0a49f160⟩
private def b19 : Box := ⟨(69,⟨[37,127,1093,1531,3967,4603,16381],[],604473834686255355141389,80,16382⟩), unpack 71 0xb50f620a0c7be8427c02f88908f781f8c79b79691f33a136fb1ef924f0b3610bf18f0dfa8abc49f3a40b2bd8403c85205890007c509f1878c7ae6c601427e6ca031e29f1ef59d0580a7d6340050bfc680031eb716102e62c202bd84b058b024780bfd427e7c049e1b7aca13f3a51617f8c7ace8c15249f16100a3df361061e1666c2031e2af05f8d00282fde42b1ef1417f1a00a26e6440a4c5840166c203de166c00a0efcdd582e40b162281ec4286908080907b0808402240b90dbd5fc09063ca8b08f794047e34201e42020583de05f2af8b09879458c7c7880690940f20015e44485790851b4001624018f0a0bf30f9b112147be2c1a9058b09ca0c7bd8430d610631e6f00509f5927c78095863d62c615245807bca95a2c290a7b00a95a2c2053d8403c86c125ec2918f2cb1601bf245fc45842be483df1a0⟩
private def b20 : Box := ⟨(67,⟨[1093,3967,4603,8191,48991,75181],[],154745414622732395662001861,88,75182⟩), unpack 72 0x67c215f3588e31ac41fe3de647e23e847bc27c63c48fc4689637f2a2fe458ac48b161591ef0c788b085017f122283fd24588027d4f610a1e40013ea7b0807900abc3bea36f18f0bf9b008f940bf0c7c58817e0c782fae344016242241ef11f8b105017f122063c87c3df60bf16112b5458803c842879002c9ec0063c87c3df60bf361095a8c7cd8a4058b09408b001651200a112105017f3200916242a0c7d83bf16005f805f5c58405f098b0805890c82fac22c04a8448ac90b16159b1ef047f1a1000bf12349602fc580002fc484187863c6d3a315f050dfdcd841e7d807e31f3a19017c31e4be3de9b194b1bd80a5899b0141ef4edcd840594e800a0ff8b08003f89001529b0a849160017e00bf32011f282fc18f8b082fc31e0be5c68402c4841ef50c7847e3440017e2465a405f8b00005f8900b480bf3600017f161000bf1210b9017e6c0a3dee1b40d183fcf610afb813e7b08601f9e42a15f7027d160⟩
private def b21 : Box := ⟨(68,⟨[1093,1151,1531,7933,8191,18793],[],604469362537630130615299,80,18794⟩), unpack 93 0x384f8ef8c79ac8017ea7918c784f805f0ffc590a13e0f78c7bc58812a8b14828bfa344004fbd84003f7908003f8b01407f9ec007e03d84042a2cde0007e4bc84057b0a82dec090ff049eb1a004f824f1ef58b0243fc0f7ac5840918b0c815161281e424893ed5f4224f0f79463dec031e1fe05fa9ec2b09f02f8f62143fc97b08081207e2dec23de509f0c7bbd856245ec290a7b084fda86b048af823ea4befa009f0a692015ac031e07e05f8f64900be3c9090af61018bd802caf6109717b016c18f97f02ac3de97b09218f2bd84242f61051f42003f6b08007ef60518f02fc7b180af60242bd815625ec2053c84b02fcf610a34840be2c27dec628b7b08255ec0056b00157adbd80017c79100af20503de97b0814f21141ec202201a40503c8000be790aac4bd86c50dec2503e8063c27c23ea6b0c8c781f88f87fdb425b05f9ac322adac203482c27c2fea6b00607f66b1029ac2a06902849ec56a24f619b18f14f612c877b05a893d8009f17fb368403f49a42a047e4f61b1ef02fd4f61480be3c84512f60⟩
private def b22 : Box := ⟨(73,⟨[37,31,127,1093,1151,1531],[],72105922669744189,57,1532⟩), unpack 89 0xf789de07eede402c88516c2047d2d6101a42a0ff12f60549578da00b16b2c893c16d0048b588c1d5f48613fa1795f400957b081f84b580042020501dc58803c814c3c0ee34204ac5892de217bbfadc7800fc12f60015b1242e8057c7bc0b68003e0590ea876b0805ac40431eda115f12b7b0827c1b42a13e0d20013bd8142cdec207e33e25b42056b080dac2286902c0b58c02d239286b082f965b101fe2d880b6109f0bfd8da002c8457dc13e3580496c2e296c2714d6019f4a87b100fda5b358830d6202f811ac2023d80e49ac2194d61067cca7b0052c843fca31e5f080fc2d8803f174213e06b00af80fc1fe6d00c7d816d092fdc817b1356c6b19578c781f88fc9b4231e49f205f12fbd84506f6302b48003c85403fdac0142beda003f861ac20463cd610118f3d812a35ec223e951ac0ab06f6109f518fb1b40b063c5ac5691740a0379084faac31ed60⟩
private def b23 : Box := ⟨(74,⟨[37,31,127,1093,1531],[2],563816945289051,50,1532⟩), unpack 80 0xcf894c613a28063c0ad85601fad880fd62d84ca2d8a442d89641ac4750d6101a446a8d610ea3c86451ac2a06b080d21015ec003fe47b028cfc9878da118df8c78d6206c6b1051a43255e1ef51f4043e0c7c8f6109f15f147b0a83fc262c400fc2242092c4845858b10058900058909643be18f7d0812f6200f2200f200089000840224023e31e13e24f5234205f958af91610bf0a1fe44843fc00fd316204f803f5c586c07e31e262c009f02c585c63c0fc262c21958f61916c7b09491ec401ec60200110080040021010028f6100f610108080069080ff91ec09117c1220d612a46b0a867ec6b0952358407f8da101ac213e03d81e42d8463de49e0118a6211ca6170ca6119f3092fa984c67c4e4bec6131714c2627298462e5300bf88eb60⟩
private def b24 : Box := ⟨(78,⟨[37,31,127,137],[2,1],138479215167,38,138⟩), unpack 139 0x18fe88ffa1a4aff4dfcc54ca01f1ef097cd7403a4bee531805ac601691838b581c345ec2033d8405f8d621096b0a42b48431ea5b58457e42b58413ea1a4201f869080d219056d007f8c7817e3d800fc16c0016b0a80dec20348849e09f1b4007e603fdac25be07e60ff1f41209fcafc5f4005901475b05831ff6b002410083512057ee2a650359100ad8540da4213ea1efb5d001ad84056c403f50f785fcdac207fab2e84496c060ff8a98c0beb235ac207f092fb94c40590ad45b0bc83beba11a8b619086b0941a4325077dac0125f72985f497cca6138ff994c015fb8a98ac79e31ff6d0827c17e06690a4119f6b10a2c84416c2105fd7c06a07f8cfb68427c46b68407e1dac2602d6218f302d61918f10ef6109f5b0d61903f1ffb1ac2548d6115f4a8d6104f857c6b0807e1ac201ec207e03c8463c0fc27d622c201f82243203f58f7897e2c1661ef14f8be80c57ee2a6109d0c011d6c1a2e3530cd8833ed6018f11c97dac019f0a1881a18cae4b0008822084572d84196c204b215066b0282c800a086433e15b00080afcc750ce0904629240292401ff1743038686118504201f8b2034d0c4e33e3430814108164038a0841964063a189cc43082410852c80674300268220cf89a184c33e3aaa031ffd119f5300c750c3a131ff530808067c97cc4afd4c018a1880400200410097c750c00ea181c7fc2860⟩
private def b25 : Box := ⟨(70,⟨[37,127,191,557,733,3061,8191,524287],[],1237942434965413377143508161,91,524288⟩), unpack 77 0x79e21781fc85fe2c818f10f81f8f631496b080d21002fb584027d4f601434840b205c84da0918f10fa8f612426b08a1a42a06b0808061e36f502fe2c803fcc7c58b2ac987893c63dac20569189b56d1003f1a40007e3c8400fe5b4014690828f6009b57b0093cab3d88c5b3586c49358414d219594da005f21f90c7ad8004205910ca5908209f358404202018a6900dbc07fa4ef7d080d223946b01ca5b0cb831eba1298b2114c6b004babd81520f210a96b0a42b5803de903f2179b7c7900c780bef611217f57b082ac840ad60152b7b080852a2d8063ca95bd856c25ec24857900a0f21504bd84057908063c17dec40b97b0a84b580093ed5f4322d5b4251231efa0063c07e97b0851a433629ac01ff987a817f162501e4203485215ac01a6de0befa0⟩
private def b26 : Box := ⟨(66,⟨[37,127,191,733,991,4603,8191,48991,524287,67108351],[],10889035822015548723510676965123623453749,134,67108352⟩), unpack 76 0x75f5918fab52824fb09f4588063cab9b103de03fc6674c1495cd86431e0f780fe3436a90fa01201fa24001e4001e40001fbc8003c80c1449f160015e420a3d80049e15f59b0818787bdfbc3fd6bc212fa894d8412a8b1014f22015e40020509d45840a7b01b7830f07f966c65247b0829ac030f07bcabc13e24fab10144d8416a3df33602c1ef9017eb441494580c52c49f3a00f7818f2c5800f3cc3c3deb3a203deb157acd8c01feaf6009162c20ab7d004adbd8002c484018f2cd80007fc58c0544801207ef611201fa2400027e2420013f320006fd62c6018f2c5840c78599b0816c63ce7c201532024f1613eafa1580c79c58000ff589080abc1feb360282e2c20b97b000524f9ab10093c31eb3a204867d66c4a907b0851a4048524f18f9b000a89080599b0002af1ef5ab080b99b00117d4dbe66c2033fb24f59b18173160025ec002bd8006ff95bab0816b160⟩
private def b27 : Box := ⟨(68,⟨[37,127,191,733,991,4603,8191,48991,131071],[],40564897483228067059434782123467,106,131072⟩), unpack 87 0x57c8fc03f023f3a40b5e30fb42f2d59003e03de9518f9b0867c1457e2c2196458408790863d25ac58556251a20a1e4201e401422420112001ef5aa6c0a063d3716001f85f822c3661e2be0be1b78f7c68240fc47c11611ef5b0bf055f16148f7852af8f102f9648f7c582c31e2562c20162462d2a55f16001ef5ac584148be1ef9b080af2001278c7dacd8013e2fe005f9b190fa417c0f7c5849de2c63d6344157837f3716316c9459048af6002bf22c580c0af22518f12d6202b58027ca5b58407e16c201fa57c01ef1427cf622403f6b0000fedec4020015e420348005791063ca1ec0143c86c37ea1e7be8058af210b162c0246b00dbc13fa8f7c58418f05891009f2af5b7b100d212456b08a1a4250690815a4002bc88b013efa101007f863c01fbd8407e0d20031e24f166c03deb0bf059b1815fe417ee6c8031e958b1048f7abe8014c3d23e493e740031e09f7b012781ef02fbe800524f99b08f7818f262c4053c8491463d16000f21242a24000be4c4802fc05f04c847bc2fc63c0be24f7d02c2fc0b36200be2624023e0bf144be49f3a0⟩
private def b28 : Box := ⟨(69,⟨[37,127,191,733,991,4603,8191,48991],[],309487968225069367437761077,89,48992⟩), unpack 91 0x688fc90ff8d2007c105f8f6302fc0be3d80c017da46a03c84a0bf0f6002fc05f6b0805f1a40a60d610417e6b080d21240be6902805f9161b50ef82fc55f1e002fe284fc58f408f80fdec6111f017ef630c17c6b001f81a4209f02fadac002fc05f7b0ad82fc3d84017cd20b10ef80bf8b20605f1ec2083c8447daa1ec2043d88046a06900080054480287b084fd8368005f858908f7844bd8431f615ec2a968fe10a36800fe411f1ec209f017d6f6100fc4bd8120bf80bf16151ef90bf9716118f5a82fcf60003f08fbd8540d21b518f05f9b4029f0bf8a13f1a11ef007e047e6c650224363de02f893c63e2c25b031f31a10a04fbd81404484505f8890863d417e24f1ef8d002fe05f093c2fe7422be02f8b8b08abc2d927c58965af1278f7ac78c02c59003c8015689001569900079084a9ec0009f57b10079098515f6f000a8908848afbd8420da016cabc31efe10a368090af60902fe00fe6c25013e45814e1df04fbd86467cbfc41fe23f8d11404f85fe2c565017ef619b0c780bef612c8c788f8fa1b1463c2fcfa0b003f0bfc5852017c23f16109f2847c7b015c05fbc86c7bd74a7c17efa0⟩
private def b29 : Box := ⟨(71,⟨[37,127,191,733,991,1531,4603],[],1180771141597344562327,71,4604⟩), unpack 98 0x240ff8bd8c51e5ec40509f7b182fc2b581477c3fe09f6d0800bef221823de31ef6123f91ef02fd9ec428cfadac405691162b58405790851a400f796af600e56912c63ccad6126c47b0829bc01ef24f38c7abd8245fcc3c49ea79ef62285fd87bdac4017cb62245b0852c85229ac048b610a590a45358002fc9ac20c794d6118f2d2da101a42053c80a23e18f96b0805f4b5840ad61093584042286904d8bf867c0bef6090581fc584a07b00093cd62c2008afc5840ff12f619057c6d03946cc58c02fcaf221ef18f047c17c8b1a5411640a2dfb1ef8b08165ec20c781ff2f6101a420a3c80102fc93cdbe2c0283d824a6da2c05022c624f50e7ec7be2c44843eaf6302b58804002000afcbd88044021010007900027d5e426809f58b00915f4058b2f61141bfb7d0825b420210100080022409507b0c96c3d82c93ca17e3d8003e10d7c55e637f362067c53e08afcd881bf70bf86342a0af847c8b0c81bf08fbe84a017ef2118f181fe05f8b12c04f817e2c2003f22400813e4586c1027d1e0919f8a7c11bf9f00e0ef8c78c5864077c63c62c0291f8da0⟩
private def b30 : Box := ⟨(67,⟨[191,733,1151,1531,7927,9397,131071,262111],[],162259795695398719202075330282189,108,262112⟩), unpack 71 0x87cabcb245881fe31e05f4a34604fa87b1003f1a400be03c8009f508b1003f089002f80890007f21ec2027d47b082f80f201ef07f8c7817d29d2013ea1d363127806e6c448166c8055e1ff259d0a8027ee2c201624214b98b080af6100f21010000fd3121501e40043e3de1fe55eb363004faa2441203f2af8b002407e55f360058b3a101ef2887e6b4000ff90c7ad58c03de13ea9f000a4c8063c1259b00013eb1230110084040000fe240164c780015f09f59b007bc49463e742280c7c58803c8803c8059207f16009f055e37e31eb1a20b4ac5855690dfa2c2558f7c8c3e34001ef0ff959b10b4962c0a18f2d29b11561ef92742a26c63d162014e2c200624005979080afa018f55957c90fa3c000fcb98b002f80f78c63e6c0907fa88b10a09f1ec017e5078b0241fea1362b2827c26c017e5026c0b01fc88b08c7a41fea45842feca1160⟩
private def b31 : Box := ⟨(70,⟨[37,127,191,733,1151,1531,7927,8191],[],19345154773272097619854493,85,8192⟩), unpack 72 0x12fa415f8c588dbc431e3de3e889fcc3c536458c2be3de2916213bca63e3beb9d28518f13fae6c4063cdbc58d1015a400a690030f3cf92af2cd880abc58b000f7863cb361028e2c20200a112003de0ff0bf05f8d18007ef6201000448412af60002fcbd8802c5800432b62d802c07e99b10086e451f4031e2458b0a80f21b2863e5b42512d20028cfa2c201ec0017f4c58009fb15163007e1120013ea3d8417c0790013ea116200f2005f0112100463e2c2a0c7c55f316303817e34402bd8540da00217899fdce840224002bc8402c580057b0800bef620100005f8b0007d49fcc3c9b26c23dea5be6de9b26c01ac7b083de91ec20a3c847bc18f29161122a2c4020051ec05819f38b1090f62091ec237e53e49e61e923c03fe28c78f610ff8a31e45800718b0808f3360⟩
private def b32 : Box := ⟨(63,⟨[733,991,10651,12241,16381,131071,388111,524287],[],10633839458833048684255183679390687027,124,524288⟩), unpack 122 0x16213e69164027d4224418f09f5b11612c0fd21ef8b1093d250c7c68804facb1620b54c584013eaf6000890816a3df3622428f7c784287b00c78c3c5ac682c04f8b1232a43e86407b114027dec0503d852a01ff1a04ac31e58d025603f23422a44586c148b0a42fe11a1900be07fc58091431f16118f03fca98b12403f1ec201ec0902c484504584022c2021004c8247bc1fea31e458003fb187be2c41ef9047cb16229f0c17c15f8d102fc51df22c60b36f610596b0169163420a97b028585fbd8403c8017e1477c9b200f7ad8c7c5840c7da9f400c7893e459d0818fb52340a0b0bf8b08044800a17f71620017de40002fa24230b58b0c841ec2506b02863cbfc17e39f8f08b14f82f9b7c68424a8b180800a790014f2003fe463c48b08abc83ea1efb8d0831e05f4a2c424a458c0a4590292f200100b2863e3402c50c7ce803fc28fa0055bd8403d84042020063c0be92df8f02407e31ee458863ca3fe37f668b10047d3161005f8c78f7c68017e47063e2c6024c584245890c80b16018f286b8b1a42d62c2a9018f8b08508b080458404031f22cb1615b901ef8d092a1161008b100448004200990005316102ae2c200a242031e0dcd8050d716118f014c584125890cac16340a91bf18f722c22fe2d9916105f8a5c58805f1731a102562c0a04c58802c48002c481203f18f3a2c2a3df243e31e74584286890847c63d23de28b0817e51121b02fc63d47bd160⟩
private def b33 : Box := ⟨(63,⟨[127,191,733,991,10651,16381,131071,391711,524287],[],21267679421282385435065731364909511379,125,524288⟩), unpack 89 0x5827da0be26c6027d44489609f51161b48c781f88b10288d08c783de17f643e8d00b21df22c1231e07fa916026c4157cd8857c07e07bd336401f818f9458007e0abe431f36219f055e958f0007e2516001f84a2c320545841ef098d08058b0818f059d0027c07e1efb4780590b9b0c82bea2af0f7cd8522ad16000fc63cc26c20f78b2cd9895031f1610a2fe234202101016a1ff8f7cce88297f957831f3a20089080af6100f2000c78b36302ad36001431f75600291600a2e2c20262c20162c200b3602e45458055e3de2cb3622540c7c58402c488042015320008fa566c0480c7acd9002ccd8c01e64002fe166c2017f0b56000ef8b356008fe16fcdce90077d6b16200bf16240011f2a6c0010fcace8c00ff518f9d08003f1ef9d0066f01fea31f5e205063e67c006de00fc93eb400162c001ec2021008900043eb33610043eb35600a2e2c205ac58802c58401664002d66c01433fb18f9b0828f6001512112a0c7c588145fc8d08058b005087ee2c200afac58800ff58b08003f4d840400057d66c031e30f24f2cb3a0⟩
private def b34 : Box := ⟨(65,⟨[127,191,733,991,10651,12241,16381,131071],[],1267658131161631668162681003427,101,131072⟩), unpack 86 0x482c48d46fd211f3d8803fb31ec4013c8417e4e0c7bd8863ca49e6b7d184a9ec401bd8c01790a4b02fa2c002100890002f2104862c00ae7b0807b080840224164a8fe2019ec8013c852017c23f162010008004201120009e4200a2c0013c84014480a38f6200f62010804480042020031ec2023c840245805c95e42a247b0814f6100f61051e4028d6f611ef063c52f615a547b1005f80fdec028e7b1007b10080040033d84027b02857ecc7b088f9223d8417e52dec2a0c792f62015e4002bc8003e07e1fed0bf116201f813e02f9e4217e03f18f71ec360afc89ec45487b1028f609143d8057e41fea3d85457e47bc3fc7d0863c27d607e7b1007e91ec401ec0a167f0808001f8790c9653d86d491f42503d8803e8404001ec2021010490f9e7d95f8bf8b3e0⟩
private def b35 : Box := ⟨(73,⟨[37,127,191,733,991,1531],[2],2308698734385422781,62,1532⟩), unpack 81 0x31f125fd7318aca1ac2b5067db426a0d6208358941af62087bc37b0821ef0e2c1a624f1dec431e16af630f7ac93caf602863c27cd604943d88b03f18f358049e03f2af30fb7b00431e1bd8410c787160010a86b681407911435ec2a71af620877cb7b180bf15ec4022013481463ecc6b048e0be22c44a87b12541ec4a03d84040283c816d21ec2b928f61141ec004224218f2c49eb1622450f7c684057b100801258d01215f4001fb30f125f1df3780329f1df412a03fef6068ffb998c42e33e7a57ec630e9b92fb1884718ffb98cc4731884198c6b09f51ac010cc6119f384c616826300ff892f8cc6004fa869018e11ff7312543bc8069feedbe23feea0281bc80c71530989ca6100fc59008f4e4bee63711e98c4e657e3a651013ea34806273184903f1a4009f50d2070e8c97dcc42877901c7464bee60281e40e30a885cc74a2102c807be33ee657eca0⟩
private def b36 : Box := ⟨(63,⟨[191,733,4603,6121,7933,8191,18793,131071,524287],[],85070701828823345603266883828921052259,127,524288⟩), unpack 86 0x7e02648049e18f539d10127837eb363028c7ca6c2a090ff8d1092dbd80040031e55e3de1fe7361048f7d81faac402dcce814247bed361d905b8b08c0b1a00b18f4c781409890243fc50af8cfcd8817c07bc13ef36104da8afcd880a458e404f6128116150b22c251244800298b18915e40020031e0a674000bd842c18d004f8286fe34203f0f78e8f0807b01427c03ff66c2284f849e1ffb3a058df9252bf9b082f8157a467e6c601ff918b00031ea73622a42244063d494d8419fb09f1493e6c0a256f6158a97b0833f613e57b08351e40011200127957aecd847bc26d4dfe6c650f7a48b1828f22063c597b0014890018f29162090bd88147b0aac09f3e801218d00909162051e42050c7c6802424d802c6f61090bd841218b02c0c7a92fc58450c7b9f42a247b10148b02849ec201e4013f62af2887e34203f90f7b51a10ab3d85424f612848f7c7802be24a4bf36105f02af48cfcd8824f26c62c000c7a9cd896038b10a1316153a47b00a099b102889029d222c001120⟩
private def b37 : Box := ⟨(61,⟨[37,127,191,733,4603,16381,63463,131071,783421],[],83076791480302638419343124401724651,117,783422⟩), unpack 112 0x2f8c787bc266c6122c4846fc63c27c24f2c68813ea59ec009f5168b12825123010a45abe8404001624402bc800166c1258a3df1612a40c7c584156f61025ec202bc8402c58003f90f6100f21041e440a47b00108900bf96093d66c403de31e58b102c63d62c049e063ecb16158597d016f85f9485e18f1ef9b0857c24f1ef2c58809f1463d1611ff00fc97d0127827c31ea45896165f42009f57920080007e7b1012b1600100027d5ec2001fa2c0004fac5816255ec36914f614ea87b08ae35840cda1013484042a03e8017d36093e2c24fe5903df161b09f07bd48b19485e9b7f0c80dfabd88057908c78596b085ab5880400a69082ae80057910591ec00b2458245a8dbe2c60518f7b100af20025ec2020b033f524f8d2000fd31620063d62c002002d62442c30f58f005859b0006fd662ca027cabd47bdec0015f57b12c07e2af3f80027c58b0008804002000dfacc5840c781fe59b10058908017c8b0028f60006fd666c009b7b1004fae840400597b0806fd662c00a1efb8b100b71a200b1210059b000af2100b160016fa8f7c584063e6dfc2021010145cbd86c0efcabd8523fe17f53d845d08f9ec20269100cb580032f60⟩
private def b38 : Box := ⟨(63,⟨[37,127,191,733,4603,12241,16381,63463,131071],[],1298079837673976823305960889230071,111,131072⟩), unpack 70 0x13f831e1427e6c621fe0d8b2005891828f2011f24f48f78b161027c2bc8c06b080864b55f004a9ec2053d8412da101080800a7b100afa1508f83d8431e05f4ae2c160a7d002f8f787fc8c78f60901fac7b0943fd231e7b1014f221653e80057908efaa43e8417e0da2017c3480042017c3d8009f28f20901fac7b0943fd23d882fc2adec00a3c8403f2e5ec22c03f7b0013e1ef1e2c32063c18b1141fe93d8447c63d493d805fd4b262c20be03c840be23e90c7bf8013e03cd8c02c48847c48b16005f03fe47b0007e407e18f11602af15f14067eac8b03f0f7839b10abc3fd231e36f59d00a099910bf8ab266c0143fe48b08c787bd43fe455f1a018f1ef0ff157a879f3a12cacabc24f9b082f80c79336104ad66c3624f1ef2a53610089088f88262c401120005990480fc09909656093e6c217e140c7cd802be36f509de33f5a0⟩
private def b39 : Box := ⟨(66,⟨[37,127,191,733,4603,7933,8191,12241],[],619024963597253463860319601,90,12242⟩), unpack 98 0x48cfa81ff18f8b19cb7c1ac592463d4b3d8450790818f953d885a9ac02d43def610ff9257f08e918f6f08084052f6024788b15f8f20003f8b080af2105f5c8d6000f890f62512691041a46a03c8004017e259ac0ae24f614853d8404007e03c8640fc18f11a0907bc0ff7b084fa807fbd86c0ff46de04fc6852003f8b08bf941e2c320be079095693d843fc929ec010f8358b090f82be243fe6c4007e224460ff00fcf62900fc63ec8b0ac86fc63ec8b088f9431f245840be24f90f7dc68848a8b1049e3deba7f0028f6101ac202100f2002916151222c2053d8403d8404201624001f83c854079085f8b53c8492863dec414b7b0801fc9ec03de516f6149657b0927a5657d0483fc03f1360521f03fc09f8b08c7a93fa479e787f813f3e00c9fc08dfcd84087f88b0d89fc22be7d01cb7c6cc58810ff0f634843d88507904ac222c1a55ee13e1fc437eb6251610bf28b36f8d1161493e2c23de51231f1e159497b0808402c4800be90f60180fc3d8863de07e1f4231e5b24dbe340a31ef063d16191ef08c788b095361ef46806fc93c21fe234018758b099f861d67400bf3a0f6115c3d8497ce61fc2d087b09a11160⟩
private def b40 : Box := ⟨(68,⟨[37,127,191,733,4603,6121,7933],[],37789984946933707311991,76,7934⟩), unpack 80 0x16206f625b42f04be71a23a83d8893ec27d43e8450448855c8c7a2c405915f8b004ad8dfc5841521ff1a1019f2af03f7f0804fa10101418fb94588254f61054bd84069000f7caa2c2031eb28b083df22bd81a1ff21ec613e10c7ad16300f80fc0891480fc1160504f8b2bf8d000fc0890ad84f863c458027c40f641253d81427c18f5a3460112400efa84fc58640c783fdec00285fc580050bf8b0121493e34202a2c22c09f58b08489fc0fd3600089196d20bfc580a4823f1609518f588b028c7969458824a2ff16050c7ad28b08496e2c21a57b000fc49ec5203f07b0ac81ec2a03d840b2f60901f967b0584f88c787f001ff21f4204fa87b0c807e31e22c2509458540448007e07f20d615486b087fa8358809f0d6209f18f01f87b08c781fd89458027c07e1ac231e07f649ec4a03c8003c84914f210a9690851ac2022010008013ee1b4201f86b0803f0f60⟩
private def b41 : Box := ⟨(71,⟨[37,127,191,733,1151,3061,3967],[],2363070964397041750373,72,3968⟩), unpack 74 0x3f03bd88037b11863c25f17d1007d4b0716209f52c7b0a867d63d88a48f612c13e3d8057d467d23e8410af8f6318fb187d080885079005089001089180fec21f1ef0bf8b0027c01f912201fd84c586c07f20df92fc68063c07f6133621230f21f03fd9b08c7861e24f0ff919b18f7c957863c07e49f1624a8c796f605a8f7855e17f16124f2ac98b087bc9162c20c7944584487b0828f210291605927831f231e0598783de13eaabf36109f0c78f781feb1609b14264223eb202be3ff36105f9407fecd840bf5093c3ff67c122be083fc9b007f9279857c7d080fc09f1e4403f18f04f8f61000bf121018f5942f8d2000fc7bdec0053c88a02fdac023ea91ac205f0b61010079e48f930f17f59f1804484152f600017c7be2c0059458018f0f7cabf807bc07e31e09f23422c07e45844947bcdbe34201120950f7878b05805ec3231e057e31a0300bd8863cc05ec3231e20f16109f5b07b0c81f8ffd87b09521ec22be950f6104f81ec22af09f0c78fe0b31ef06fe31a0⟩
private def b42 : Box := ⟨(76,⟨[37,31,127,191,367,383],[2],9045674939050947,54,384⟩), unpack 102 0x98f9bfb4d8c8118f1dac2036b0d80b588b0cf8b588409fb0efbd940ff31f15ec8a0c7dad840440200100ab358804228b6005f092001088490842d804bab58045be49e33e17eda3013eab214a8b6012fa4463db4608d6c202b21506b600459004f9cab60903fd56c2b20ff2d8404001f053485425f918f6d0029a42a31e19f93580296c2013f6d6107f8c787be5bc0a0379084fad87bcd600afcc7dc58c6657e19f25f16312c86bd86c02f64069bd8406916817e3dead6218fb254f644a96d6018f952cf612926b02543488516c03de95b5d01449e46286b00a9358057d4b93d86c4a9ec2915cc3df40702f8f7cb7809fc917f0f7bd8007e00bc880be07e90d605b01c5840fc67e41ec2283d840fd23de1ec4245fc7b00518f23f22c237e7fe518f29f234007fb031ff7b0a408cfbd8850d6110d6d080d6110358541af6171057e6f62081ff37b093fb40cf8c685487c36e343215f07b0940f21928af927855f1a018cf825f18b0d8c12f8c5804027f5f4409f001fbbd85c1ef8f79bf8460d60131f25f1ff33188233efaa601ef106d60711ff25f31f3630cd8927833ef6018f10e4bef60⟩
private def b43 : Box := ⟨(79,⟨[37,23,31,127],[2,1,1],69745006179,37,128⟩), unpack 70 0x1c7467d0ca01f49f1ff1331f53424f95fb98cfa9a007e7be4be57e63e2aa2145b003fe4be6a61010a81a4025f731531195fb88cfa988040059000807fcafcc754cae25f1a98097c57fa6a610151080d20312f9d4c2e619f25f53012fbe89a985c26308406900ffe8cf8995fb18404006a2003aa60702a6025f31fd37530384be7ac6318a6900c03f348067dcafcdfcf59400c54c2059007ff4c54c205900cf83aa600c47fd4c03fe57fa62a6019f05d4c03174320ff867cc54ca7054c41a964063e6fee57e2aa0684d4c233e731530812c80c7f5cc97d4c818a201c467d4c1a70a980c7c7fdcc67d4c030a2038467d4c04be31431344d0c057e3fe26861041004dd0c07be62e86031f2bf71353207fc26a600ff8b9a9800944018944087ee3a860⟩
private def b44 : Box := ⟨(80,⟨[37,23,31],[2,1,1],549173277,30,74⟩), unpack 9 0x68b998c03e6e26623df131ff4500cf8992fa1807a2822718a18467cc24bea6004ca20⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok0 : good b0 [] := by decide +kernel
private def t0 := give b0 [] ok0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok1 : good b1 [b0] := by decide +kernel
private def t1 := give b1 [t0] ok1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok2 : good b2 [b1] := by decide +kernel
private def t2 := give b2 [t1] ok2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok3 : good b3 [] := by decide +kernel
private def t3 := give b3 [] ok3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok4 : good b4 [b3] := by decide +kernel
private def t4 := give b4 [t3] ok4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok5 : good b5 [b2,b4] := by decide +kernel
private def t5 := give b5 [t2,t4] ok5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok6 : good b6 [] := by decide +kernel
private def t6 := give b6 [] ok6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok7 : good b7 [] := by decide +kernel
private def t7 := give b7 [] ok7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok8 : good b8 [b7] := by decide +kernel
private def t8 := give b8 [t7] ok8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok9 : good b9 [b8] := by decide +kernel
private def t9 := give b9 [t8] ok9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok10 : good b10 [] := by decide +kernel
private def t10 := give b10 [] ok10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok11 : good b11 [b10] := by decide +kernel
private def t11 := give b11 [t10] ok11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok12 : good b12 [] := by decide +kernel
private def t12 := give b12 [] ok12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok13 : good b13 [b12] := by decide +kernel
private def t13 := give b13 [t12] ok13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok14 : good b14 [] := by decide +kernel
private def t14 := give b14 [] ok14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok15 : good b15 [] := by decide +kernel
private def t15 := give b15 [] ok15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok16 : good b16 [b13,b14,b15] := by decide +kernel
private def t16 := give b16 [t13,t14,t15] ok16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok17 : good b17 [b16] := by decide +kernel
private def t17 := give b17 [t16] ok17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok18 : good b18 [] := by decide +kernel
private def t18 := give b18 [] ok18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok19 : good b19 [b18] := by decide +kernel
private def t19 := give b19 [t18] ok19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok20 : good b20 [] := by decide +kernel
private def t20 := give b20 [] ok20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok21 : good b21 [] := by decide +kernel
private def t21 := give b21 [] ok21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok22 : good b22 [b17,b19,b20,b21] := by decide +kernel
private def t22 := give b22 [t17,t19,t20,t21] ok22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok23 : good b23 [] := by decide +kernel
private def t23 := give b23 [] ok23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok24 : good b24 [b5,b6,b9,b11,b22,b23] := by decide +kernel
private def t24 := give b24 [t5,t6,t9,t11,t22,t23] ok24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok25 : good b25 [] := by decide +kernel
private def t25 := give b25 [] ok25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok26 : good b26 [] := by decide +kernel
private def t26 := give b26 [] ok26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok27 : good b27 [b26] := by decide +kernel
private def t27 := give b27 [t26] ok27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok28 : good b28 [b27] := by decide +kernel
private def t28 := give b28 [t27] ok28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok29 : good b29 [b28] := by decide +kernel
private def t29 := give b29 [t28] ok29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok30 : good b30 [] := by decide +kernel
private def t30 := give b30 [] ok30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok31 : good b31 [b30] := by decide +kernel
private def t31 := give b31 [t30] ok31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok32 : good b32 [] := by decide +kernel
private def t32 := give b32 [] ok32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok33 : good b33 [] := by decide +kernel
private def t33 := give b33 [] ok33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok34 : good b34 [b32,b33] := by decide +kernel
private def t34 := give b34 [t32,t33] ok34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok35 : good b35 [b34] := by decide +kernel
private def t35 := give b35 [t34] ok35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok36 : good b36 [] := by decide +kernel
private def t36 := give b36 [] ok36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok37 : good b37 [] := by decide +kernel
private def t37 := give b37 [] ok37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok38 : good b38 [b37] := by decide +kernel
private def t38 := give b38 [t37] ok38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok39 : good b39 [b38] := by decide +kernel
private def t39 := give b39 [t38] ok39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok40 : good b40 [b36,b39] := by decide +kernel
private def t40 := give b40 [t36,t39] ok40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok41 : good b41 [b40] := by decide +kernel
private def t41 := give b41 [t40] ok41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok42 : good b42 [b25,b29,b31,b35,b41] := by decide +kernel
private def t42 := give b42 [t25,t29,t31,t35,t41] ok42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok43 : good b43 [b24,b42] := by decide +kernel
private def t43 := give b43 [t24,t42] ok43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok44 : good b44 [b43] := by decide +kernel
private def t44 := give b44 [t43] ok44
theorem certified : Closed (80,⟨[37,23,31],[2,1,1],549173277,30,74⟩) := t44.property
end CensusTail211

/-! Checked finite search in the 23,31 branch. -/
namespace CensusFirst47
open OMA.ElevenGuidedChunks
private abbrev Box := Point × Tree
private abbrev Ticket := {x : Box // Closed x.1}
private abbrev good (x : Box) (rs : List Box) := check (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def give (x : Box) (rs : List Ticket) (ok : good x (rs.map Subtype.val)) : Ticket := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok

private def b0 : Box := ⟨(75,⟨[37,8191,8647,131071,190207],[2],151116835453392886641189,78,190208⟩), unpack 82 0x1ff7d315328265129613e56b0852c854164250ba0143fe56c20be4dad842a58067f44caa102c807fcf4263195613e6b018cf95f8ff858cba2e4be63e652e88c67cc7d8c8702c2318f07691141a4407e0b20105b0808544ad80a07918a4b5800fc0d201126b08085449ac0056905831e56b0582fc31ead60b05f831eaf60d313a98017eb2b58405f1ef05fb68017e15a4202f92d610110080040308cf98c608d4c4017cb209017c690017e2b4800bf0af2019c67d4c2059012f8b95f8cf98c41427c63db4019f0b98c40569000af20143fd2d600a1ff2d600b8cf8c6105f54c04bfa3fe6263107fdc4cc600a348001f964018f09fb13585431e13f63d843deb03f93d8800fc790829ac2a069095231e6d0063d237ea7b088fa431e57b102fcab3d8023e915fc0b09f12d855613e3585463d613e6b08509fb6b082f8b96b018ffbe898c450690247bc3fc63c5ac0020⟩
private def b1 : Box := ⟨(72,⟨[37,23,47,8191,23773,131071,16777183,18874367],[],83076751757893074725819331121056457,117,18874368⟩), unpack 73 0x63e13eb166018f324f30f8b14927815f52af8b2eac8b7b10c5962c209261f71a102cbd8423e165ec072a5a4007e916f6204f8162c201f84c584092f6108f82bd84057900a25e405097b1815a4001624005690815ac04956f620a26240289790813ea358018f013e1ef9b1051e624600cc58802c4880579000af61015ec0021503680147b0485358050e99918592e2c122acf600a1e40592d6201080d20245d0480bf962c801e4214224004bd880579082127a6340a03c84ab13160029ec2053c880690850f602e454580b61b4007e31e2dbc0163deaf60036f25f42f58b181f85cbd8c0b20127855e958b11215ec20209162c588057900c7d853e8007e25b4005b7b00848c7bd81412f60⟩
private def b2 : Box := ⟨(73,⟨[37,23,47,8191,23773,131071,16777183],[2],39614084319809913229533683439,96,16777184⟩), unpack 127 0x61f39f985dcda10d4443feed1532808404029242292c202048ab210b2b210bf152c03ffa315310248012400920384a6219c67d4c45a56c048b6002c8003e0221d0d4c670544405900164005900164019f371530867cdc54c00318f7b10af80ffabd89402fc7bdec40210105802f9ec2009fb7b1003316100f2150358006af60509f06d00f7815ec490ad605906b0480fc35840fc0d2192831eda190b6b1141a422897b0144b484512f60184a62118a21086a63702a62086a6214590851ac001630b80b181216c019f054c405b004ad800b201051084686000b08cda119f6311c626318cf8c2aa2305110dc5308a2c842c9ac090b600453081641a1898c2d18994071898c033fa6e26718c4531b845310c2984916c005900229840b2002c8097dc5a6c620ff89cd8c20200101c5a6c610101b467c4c6131d19f73184237530826ea603d0ff88cfb18097d57c6fe7173306fc1b6b0027c0b5840690ad827cb6031fd3df12bf339985cf4aa002b480afc67cc7fc4c610cf98ff898c0d31ff19f1630016404bee633e26300828800ad20106610019a4001f8ed6049f55f61f1325f3a8c414401ff2bf3131800ad20105100c7c626fec60⟩
private def b3 : Box := ⟨(74,⟨[37,23,47,8191,23773,131071,524287],[2],1237940208781186923774541071,91,524288⟩), unpack 163 0x3447337f7380ff82e4bec65086633981531816420569001642286900c0b1801218410c20210101495b01495b0142d806098c560ad6001530582b58141efd96b1808804003480056c051341a21a98421aa800544002a200dfc497cd8cc31e033e07ef63db0ad6002b48031e033e07f1a002c800ad2303f017e6b10164449463dac00bf364b002584b24b0c8a960055b0282c81c119f318c63c6fc23f56b08afa84f8b6100fc5b084ad804c298021a880054420ab2024f036d60027c0fc6b080c7ab58021ff3319c33e43f1ff165201641602d600b36b0059b58004213e06b04807e5b081fc85b000dac407e06910017dac4016b1882d80017b0005a4202000b58804210690002f600ff03f0b6102d8544ae82c0dbc060758c5a21bb089413e1a421fe516c605b0027c2d8803f16c402002c8003f164200fc6b058af94ba0188a2118e94c121fe05ac1a0ff8bb1887a2eaa09b02d60046a6000f8c4531a81ac407e06b0281a4004f81f96c0613a985cc25305868957c5946fe407e36840fc0d2100fc348801f96c202114358001f87b0242b58827ca3b58640fc1a416915b4007f216f620ff2897b1584f82bd8a54063dec36a1ef0fa14d8c787b0240fc0f7be8406909491ec1613e0af61481f967b0da43582ca25ec231f6a25f404fea0c3df16230f27f50c3df1a109f18f0ff51ac013e50d2036f90e24f8b084f943480627531013e07e5b0395f98eaa8009f03f6927bd8009f03f1a40d312bf550813e07e5b01b8b4c6207f84f81f863dac1a2671ff630eb84cc6119fd713318013e07e19f730f7b01ef9b4233ee6301348001f8da40b7e6fe2fa6750982510019a4001f8ed20⟩
private def b4 : Box := ⟨(75,⟨[37,23,47,8191,23773,131071],[2],2361188068331251630833,72,131072⟩), unpack 115 0xe219f37f31ac13e07e2e8404205b0007ce6d53082410c807e5b0029a48b681f9ac4a907bdb4028b20027c231ed632c0fcb6114590017ec27d34001f869084f807e5b0013e55b0808015640b512f8c7b588355a42017e07eda103f05b080d2002b4840be16404be93e2731900b200cf9bf850fd8c261ef8bb290214c5205f0d60017c5b00c785f82bd800be25a400bf0ad2000fcb6b00ffe92f84c626b8d4c073144009f50d605bf4ff7119f329c03f09f4b0803f490580fe4ba2287f84f96c005908080afd0fcc7c2abec6703fd4b60692f84c7d8ca31f18aafb29404202101068ff9c4c650108080a16c212ba10559005c6a62145b00a2c80c428800690008446d55081a986416c0013eada0010009f2b58404019d4c01b94c031e07f8d5ec00a690818f196b182ac803fc17c4d0004fab4840fe42d81c67c7fc26fec6670994c830a189416c009042020902f869000be2c80e265300f788f952de1017c5900f42a61017c36900ddaa601be94c007579018f8cf95f894c05a863dac019f25f0a98009f524f5d006fe267bec6119f0257ec6102b48003f0d2025f09d0fd8c402a20095690027d492004fa8b2004fa8b20⟩
private def b5 : Box := ⟨(75,⟨[37,23,47,23773,262111],[2],576464129520991983,60,262112⟩), unpack 101 0x57e33e63e253516a2af6d1852d80512f8f7b58093c518f8f7be8047ca2d8c0be24800be16420ab2112ab610b2b210100c782f84bf6d62485690922b5840ad62010015ac01067e5ac2a069201640007eb21010144b004fa96b6002c8851640a487bdac0d3145102410854b00cf9c497d4c49156c0605446119fd753080800400ab2004910a490803f2d8804002103f0960524b603df19f2bf12990c7c97c74afcc681eb954633e134316b851c0a0b209287f96c0189442007e690063ca57e33ed601ff7131f3319451640d131f73288495a40388cfaa80915a4019f31d53034c4a600c7946b00cfb8b4c670a960b14b600a5b01c4663080d2001a4008d44012ad200a9200a590052c80120842a580952d803fe61530852c810fc97f446c650cfb894c44956c0e132988612980040548d6105348414d6015fe9898c42a47bdb404be7bee23fe63082ac80a0d203df1ff725f1328412400904209200a590067dc4a60⟩
private def b6 : Box := ⟨(75,⟨[23,8191,11887,27823,131071],[2],18889620203679864390639,75,131072⟩), unpack 75 0x68dc54cae61d532807e04fb48062e4bea62480fcb610100c5c97d4c010a2313df37f31f4ff3632be92f8ff9bf8b29863c47d496d0dc82f8b6128591282c8004033e26e3fea62389ea986560be358005f0d2008fa92d6018cfe92f8b18c173530805f1a4002f8979000be2c8026751080be1a4005f03c81600fda404be233fa57ea6018ff895fa980a25a4001f8b2000fc5900c4308c01f8d21007e368001f8d2101fe03f6b082f8c358097cc5c3fec6002c8013e09ac4a09f0d22b18f0df807efa1240c7be8403c80a09f07fb58401f827dac2003f69082f81a4320be16c0a09f01fef615027c3c84a09f03fdf4004a23137d18c6590ff0afb580b21fe3585431f21fe6b08903f3588284f9ac003480497cdf4c611ff09b95fb184afc67cc7c4c97d8c2684d8423fe25f7119f6300164090ff0ad80dc1d631941a4090ff05ac090ff09ac0020⟩
private def b7 : Box := ⟨(77,⟨[37,23,47,8191,11887],[2],9007665275272437,54,11888⟩), unpack 205 0x1c25160084a39012fb8994e00be13ed2d8c2a586c54b000fce590014902c831eb61055b0144908a49085490007d224b08a2c8922ac8400fd7422ad6c200fd2400ab21003f5d006a9222553412b12d84a92c855695b082ad84a16c003f0c7ba8d62244b615246b0a8c7926b0829ac12b10f622a46b0a863d26b0829ac20a6b01521e43255893dec075164409242a0bf16436a0bf2e82c5fcd46b0a447c4ba0598b60689a184ce2531142c812b15b02cc960725f337f131906e25310a2c809b15b024a3481631e6a6b00f44ec6126c4d60689a180516401a964017d4530164563be00fdac20be25640a17e07fad81c26865131042020010a82d804208dc7fc4ca6208ffe94c628b20145900a2c800b202892009ea184120841741009e8a63285b0142d85522d84040233e7a53082288417288004161a68c0460202892014590482962289211496059b16c22c9642929642017cb2102c800a485416c2b216c202002f8e6863285b0c82d840b215481fed607d1a1875c7fcd14039a18003f72d802e412807ee5d104f8bf87f82d6101f88f84f8d620af85f81f847dac0a027d64217e02f9644020b0bf017d74006b6202c88a16412a17f0ff1ef6b000ac8402d2101a42a027d64001fba58827c0ad89427c1fe5b0284f857c6b0a40fc1fe6b0813e03f358403f0d215126b0284b0c81fe9a104908a2c8097cf45d4c83fe33e2e6a6428af8ed61903fc6b080d211413e3c84b01f84f9ec2003f3c840579038cfe89a9886fa2a62119f37d318a541a40506900164020611141a405069012f8cf8b9aa84c7ff467c4c62283480a0d2071ff19f25f31630941a4000fdcd6019f1ff317530be8cf8ff98b1880690009a4033e4be2fa6c6101a402e33fa862480fcb6019f17d430007e2c801fe64b081490809f15b003fcc63c6b0813e366b0809f1b3d801fe61ef5b0812c8404f88c7b580e2288c0ff32e800ff34b00e3a63ec6018f0ff30f7ad801fe62d801fe64b034c67d27c58c204b20⟩
private def b8 : Box := ⟨(78,⟨[37,23,47,743,8191],[2],563026440609693,50,8192⟩), unpack 79 0x21f9bf8cfb9a99ce3a867598ba2145909447d2b6100be59082ac8405642122d6002c885164014690064b181fa45b05a452c214b224a8b61164b60285b080809258404214b2019f1ff33a99403e33efa4be6a64027ec6b080d215027ec7f0013e2d84042a04f8d60027ecb610c784fd97c03719f1530892f9b8cf98c25069003fc63580316c00cb600dd0c7a73431942d80a258073430032d801240633e3a8a2285b0024800b20049000fda2c3e4bea68017c92100be5b0023fe8640a5b1002fad8427c0d6101f8348014d600286103530814c1605fa68008ffa9807fc64be862017e5b000bf4b002fea96005fca3ded6005fcab60344f7d4c160bf0c7ad80124025f1ff3430067f4d0c00920⟩
private def b9 : Box := ⟨(74,⟨[37,751,3967,94207,131071,524287,18874367],[1],10384593742944732204633796550150367,114,18874368⟩), unpack 132 0x18897f4afddcdea2c2fcf610956b1284f001640506902415e407086e6a0a3580f7c4ff312f8c1a087e57e337f1733890b1600a1e400f7857f0070b0840690687fc233ec6101002ed63000800ad603df1ff67f31f19f73f79f1834851a401527901b847fc97cafdcca054c4804be1ff17d73200af2001a4001e4001e40020010008140d20055e5266c024a458033e27bee87e93e70e50c467dc7fdcc03fe71325f2bf730063a33e3fee60010008002c480e63ffa257ee60010014f2025f19f0ff89dcc2052240034800a4cc8055a5ec402bc8ac2cb58092d5ec2034800ad610a34805b4b58055a5ec12b5063df4290c787bd5ec2053c800a7908525ec0367f2bf05d464947b00c7a4a1ef7b068476301215e4048a7902c83584507902c05ec44802fc4842a4f617053d81200bef2114348414d21183480017918a1a4018fb02f61157cad82bf1611ef0c7cad9fc024f1ef123160584bd8806900079085089004e3633e9c62c650a5900c21c4831eb2a5ec248579000790028f20051e40a0690281a4002001080d203461732a80f2001a4001e4001e4002001a4002001000d202bf1067dcdcc8486b0097c7fcd31831c831e062c120c7818b00018b0002f20005e40096b0041ff725f3832001890002f20003120003120005e4001690002f20⟩
private def b10 : Box := ⟨(75,⟨[37,751,3967,94207,131071,524287],[2,1],4951760431833427306023252009,93,524288⟩), unpack 94 0xb7e63e287e9fe6c69067c4f7c97d8c8059000800ba9840400504001f061612121b42021051e4057e0758c40ab6005358014d2002c8033e26ffaec6605c33ec6703f486b000d625906b000d2070c758cc062c650101bf98fb493e2e62051e4002bc814b4b5824a31e1ef6f01a17630808120da018f906d0241ac090b60183aee61141e40189d8c801690802f6001ac005b007be626feeea001b58006d6001ac1a225f73654016c005b08084040007eb60001fb58000fcd60003f590000fdac04be63fe19f163080d20003f590001fac8000fd640003f69027f8cfadf95f9bf8b18c497cc7c633ec6702d89416c00210102407f6b6018f900fd6c03fe2e33e8604807f6d604807e69018f98cf92f8bb18457fa3fe26c6002c800b2031f49f4ff2bf3df16320e9efb8ff9b194a04fac80a164050b20099040506900985101c26aa031f1ff3df19f2bf1630816403fe4be37f43f16308164020a20026a60⟩
private def b11 : Box := ⟨(76,⟨[37,751,3967,94207,131071],[2,1],9444751504106390786007,74,131072⟩), unpack 140 0x2e33e6534807c61753188288c67f426aa1198f92f8a99c6fed316530080094c20ab6007fc46c6210510843530029a400200151082ac8006904949600101463c23eb615252c2152402374308468600100a4903b4c54c4512c25ca5806e253014490007e490007e1a41a33e6e2a6525f1c54c80aba0905b002ad8342ad8003f16406e1299046d531816456504fad81404fad82442e86d645b0942d81cc5aa61131ff6a984a164005f0b2002f8590017c2c81f467c4d4c210b200100cf8ff9b458cc01f86900df44c661d30ff8cfb1974473632841ff363180894164001e4002219a2c600100067c5cc202019f026c6304b58000bed2002c800690008004050690a81ac205b019da2c6418fb5077dac172a2d80267d6308a1a4005690141a4050b20007e3580e62531ac2b581416c2ab16c000fcb609507f8d6009b8c62900fc3c8001f8d20007e1e41a33e23fee65239e8ff8cf9948305f0d6018b8ffaa86c60be1bf6d00c17c5900c17c348006901f46a6002c81f467c43fec630100144002001001a8807fc97cc50c40211496019f1ff1d430eb8cf8a184124018a18c0a08801fa481c14501a286106821736a180c7c6286009b94c4e09444901f96c033ee1298003f164057e2e653081288467c62530046ea60⟩
private def b12 : Box := ⟨(77,⟨[37,751,3967,94207],[2,1],72058285235531817,57,94208⟩), unpack 73 0x97c7fc67c50ce57e26431b9890c827a4be8a3713218827431008804002004902c896104908080a24842a4840412225805248052480624300ff892fe94c8fa633e5328ca5b00dc514618a189492d845b2d804341094490024b048431eb60194b201be94c010b201459035cd0c439a18004028b206890c001f08823d1ff1749f551942c84416c250b20b00fe57c033ee3fe2530007e490003f2c80c67f45144548c7ad840ad219b0ad600e994c45907fad8097ce2530897dc4a603df19f31ff2b8b4dfdc467cc642a457cd602922be3def6028590698f98b98c2709a8801564063fe3a53184dca611459005cca2114348023fe6e6300e2820⟩
private def b13 : Box := ⟨(69,⟨[37,751,1048573,108526591,519962623,1073733343],[1],1361129468963582528386916787147253382979,131,1073733344⟩), unpack 116 0xdfc63e219f6330e9c6c2625f07fc2c652896900a95b01828880b201be8ffaa82d52358033e118c203480ed0b194549a4213e559b400348050d2001a40283c80e2d5310080040a12d2001000d200cfb42c6431f19f49f369cd231718c802bd800ad601ff18b98c00200534802a4f200ff99bf84f7dccc0a3c800ad201ff38cf858c402bd8418f5cabe81a1331887fcc7dc26ce00100165e2c00569003fe66fe27beea0054bc8024af2001a4057e33e4be67630029a4016ad6033a4f859440200100e6165080806985c501657b0098f98d7330225f36339b45d4c4548d2002c80255ac005690808012af2101a4003481da253080800690028f7dbe80040020302bc80233e631804be626b99c14d200cf88c7fd8c60348014d2002cbd80338b18c0400348003c81448f6001000800400348030984038c5842020501e40020147bd2da102b68067c7fce16329c61612808013288013d510808140d2001000800407d0a9800690067f5c2c64010008073153000d20⟩
private def b14 : Box := ⟨(70,⟨[37,751,1048573,33554167,108526591,519962623],[1],42535295944726348202615932446686061051,126,519962624⟩), unpack 81 0x313a1f92fb2a00ad200956b2015a4002bc849b2b58402d200596b1008004018fb4ab7812a5b58c040292d6102b580057b100af60015e4001f19f12f85d8c836858c657e138dcc663e87e7be25f37f1732940f2030308c069004c67f5d8c414690008004031e2da5ec01ff119f725f398c14790014f20010007900c2ed712028f20051e400b2448003c80041a3058c230b58c20200dc2c6043fd0ff84dd46182ee24195f89ae640cf8b998c60200534800a7902891ec00200100c230814079000807d18b98809984001e4002025f19f05d8c2d718b1880400348033e3fe176300467c3fe6c633df08cf87fcdd44143d8405790680cf8b9853fdcc7cd177012a358067c21ff363004dfc67be3fee62254b7b018f8137f19f7308afd57c263e33eea04a96d20⟩
private def b15 : Box := ⟨(72,⟨[37,751,3967,105983,1048573,33554167],[1],316912654179820401787953256827,99,33554168⟩), unpack 96 0xe57e3fe1d635016c4020010808092ad8944ae80517c202201000834271ff6549b8754c6ed18ffb18c0ad2002b480ed35300080c475108248122dac6b525ac631e51ef5b58050d202418f57b00a1a444a8d612d463c7b012a1ec02869092a5bd8003f360c7ad88b2b5b1052d880400200a96b08084156405916422c8d60590ed231436b1805ac6002fbc840ad20002fb484040005f690a82d80017b10063d5ec2020015ec2a06b00a24f36d016476b08b23bf80b21dec0b535ac248ed610a3690828dec018f495ac25a8da10a348814d61010028f60192f8758c60e8d8c419f08d8c20cf92f88dcc02bf0e8dcc0185d8c205a6e61051bd80325f0eb980dfdc2d6500f7cd80fd6c1231e03fb24f6b1164960292b61b0ab61485b08a2c8428d601ff1d74302463c07f6d6038cf854c24be17d530852c8000fcd203df11ffd19f363080d20⟩
private def b16 : Box := ⟨(75,⟨[37,751,3967,105983,131071,524287],[1],618970784014636947448187169,90,524288⟩), unpack 96 0x1ff0e998cca09f1642b03f0bf2d8402f96c2a0b2002309d27c24be63e6c6414b6d0815a44056b08080057b0007c02f96400590007e1a4023749f25f630c807e23e690dc80fc5fc7bdac003f0690021b0880ad21b1427cd60007e34800b2001a4010a2600fc2fcb2010ca62005f590a82c80432885c47aaa014590a82c880b20950b6030beaa846d153100a9880b2076854c026ba985c419f5300265308509f5b00a2c80df423fec65487fa8d620bf288f8d6295817cd6102b6800bf218f3780ca1a42118f04f9ac2007e690a92358414d214856b0815ac20569102ac80057903898ffb58c82c8d21705f94da11817c3deda11434840ad60730e98c4311d8c41895fbb284c137fd65098176311e8163195f9863e2c6302b5842fe0f7ab78140d2001a40034800690029a40e312bf19f6501cc74afd8c07136b18411f593580591a40007e69004c3084e27a6300df44c6001fd827cd601ffd13749f651001f9a403fe33ee267beca0⟩
private def b17 : Box := ⟨(70,⟨[37,23,786431,1048573,4194271,6152191,16248703],[2],680564805347957045114932311229047303327,130,16248704⟩), unpack 73 0x704c7fdccaa03c8863d4abe423f7f0855eab1ef7d1814f2400dec16495ac40569080d2105b6f01491ec02cb2f61051161015e40063c578b0014f2302b588a0d20281e4005b7b08058b000bb1601ef063d2da102b48418f2d5ec12a07b02a4112218f144c58830f2ac97e3460f78598b25922bd8c03c84b648f7be80a07b01408b0018f1663440a22c20200509b080800c78af1610509b100814045800f78599d00f7831e4be882caf62063cb57b08044849508b0031e5962c01657b0831e5962c002dc488063cb716100c796e6c003de2dcd8163de5262c22d8c78dbc2fe2c202bd8890af6024162c12a3deb05fe34008b7b0850f215b097b006d119f731092f8e7ae62281e40506900079018d119f730940f20⟩
private def b18 : Box := ⟨(73,⟨[37,23,751,126943,131071,786431,1048573],[2],20282421115468703109577204757007,105,1048574⟩), unpack 83 0x39bfa1f88ff8cf9ccc00fc69087bc07f231eda00dc54c8d09a98a401fac82400fdac0007eb20007e590001f9a40e1ffd3139984319f737f7340ff8897cc67d94dae219f36318cf887fccca23b44ca21463e4da0d1c4ce01526b00088dc18c62a4d6018318430c601b86300081251ac02869148b66b0281ac0a90d229b0ad614d8ada05b12d6102b581522dec5628c7a5f40a097b08495ec033e30eb18828d215486b00e86ec612d92d6004358003e305f031ef60b305f0af8f60b305f057c55f160182f81fe7b02df89bf98cfb9d4208b7b0040f201b5c58c819c58c4017c690005f0f20017c348005f0d20017c1e4070cf989bfba8805f079000be0890017c0f2002f81e4005f02241a1ff2bf733994ed3318c3398c204690021a40086901da33e6c630cfac6102348010d20043480e19f25f3398410790040f20081e40725f119f3180e4be57e233ec60⟩
private def b19 : Box := ⟨(75,⟨[37,23,751,126943,131071,524287],[2,1],38685734269786165391199729,86,524288⟩), unpack 157 0x7d43f1ff13298e31308c136b19b467c97c62c6138cf854c005690818f956d00c793f80fc7bcd62027ec6b2141a42146901207e5b0851a4001fc8d62053588005f790281a4000fe47d01607f26b08b03f93d802be1ef5358165be03f1ef3d8801fc8f254863c93d447dfc40b27b000d2101a420202c07f2de20a348048af60063c07f36f621607f27b08495161031e505fc5845805f8b0848c7863c02c598b0d8abc31e598d01607f23d84581fc916007bc07f231f716048af87bd4abdec40b2d6216a1ef7f02923584040287f87bdac0a027c63dac231e00fedac2951bf1ac4a48afad85201fac8c00fd7440200101203f5b0851ac2a24d602403f6b00b22be6b0804fad8400fd6c20215126b0003f4b580b03f9368097ce6263021f95f892f9bb28c01fc8f6012f95fbaaf8b2953fce663e2ca605348014d2002f92b60023fe6c633b05f18f2e81c25f19f1631008140d20010017c2c834233e4be6c620100081da33e62c6418f901fd9ac2b649ac2494d2128cf827cd6206358406908a1a420b2d60003f358424d61505b00409f18f6b09201fb58540d611463e4d6112368828d22053580147b0029a42053d807fcce2aa139854c2236a984a164011beb1841027da402c8d600534802c9ac001f827cd200ff88cf9e9cca49479102f80f2202f81ec005f027c7bc8fdf406287f857dec21013e7b09201f9ec32007e7b0007c01f8790003f04fb48057ee26a601ff19f1d33188e33e62631b8c433ec63d30b95fb28860be0ff358450d22b18f525ac25919f1ac2022010002f205486b00c4d630860be348028d200534834633e2630829a4014690007e09f348344dfdccc63187fc4c611ff18cf898c1a60a88497f4c67c54c031743004c97dcc60⟩
private def b20 : Box := ⟨(78,⟨[37,23,751,3967],[2,1],17592541535313,45,3968⟩), unpack 274 0x6fe57e6e86b18ff92f94c6a9164255e0bf03f7358c1df090fb58417c15fb5b0063e4569088f952b60582b210bf292c033e1d1ff3190a915f3580a918f1df3d80a164063ec3e3a33e63002ac80c2099f4497d0c613208852480524801240092049f125f7353287fc46a680153402ac800b2002f896004be2a6401001640231fd35318c7aa52c0020049000800be16c005f124005f0b2019f0afc54c1a93e33e26aa50827cb61156b600827cb6114590a895b0c8a5b0044118c48220a92030904233e13430024b0024b01f50fc5544084f96c0084f96c010b204a8b60285902545b06898cfa280a24803fe23530187f80fd2c20be6248097df44c7d4c80bf01fa581a26511016400590008004000fd2406fe7be233e6a6000fc920509215907f96c062e4be63ea6228590141a4002000f8ffb88640118987fd0c433e266fe8e004900ff8cf89aafaa8927c67cf7cafc5548b2b2d8463d2a5b08080905f4b00a4900c7cc67c54c6020028200a920240fcb2002c81f4467ca6471ff13298c4dc33ea6412f87fc54c6233ee68601ff19f68a9900b20049000800400201398ffa98d203f2d84040711ff353188dd0c421a188c208492580124060a1842a48041ff35510cf982a624aad6c063fa0a980a16404be317530388d0c052564050b20d130ffa98ce135110c4900c2c8004005900cf98ff894c003f07f8f7a8af9ac009209592c254a4855365b00c67c861308ff94c2512d200cf89a19867c625338cf8ffb8a184c241138e9a08462e8600a92008cfb9bfa98c09f18f03f5f00afc74c7d54609ba99804802101004ad800a08004004d4c60210110164212ad612c56b000d20055b00128880400504005f256c120be1ef5b5800be16400ff89a9841564008cfa18019f1430007e49015f8c7cc4c6300fc27c24f7b00c5d0c06fe4be57e62e7eca002f8f44a6100fc59004288403f0d20695f88d8c201f869006286202c80094445027d6c033e7125f53003308390ac8920718a18923de18f5d01b84a612c8b20067c4a6131c67cc61283481da65310ce2a601851021f98f92f89a999a2653181fea2be6b0aa43fc3d86c903f1bf24f7b08504fdbd894063e5f436057b0a4127dbe80007f2f61028c7bd89412f2128127cc58006b080840403fe731318ca55e1fe13e2bede019f18b92fb18809a88400fd640027c0fcd2068c54c000fcb2039e94c6a09f16c320af95ac45027d6c12a0ff2e80557f4c67cca22827c3fcd60283fe449ef6001035c67d0c2a1242b215f0ff5b0392f8ff98a988a25a42a91bfb1ec0263fefa6511643480b25b4804be63fe31f63118afc47fcdfce622923c80a4889000d2073df319f1318c63fe33fa2c6018ffb95f98c032bf7d1398033fa686204b0122d803218642581a2660068214d8b6068ca60⟩
private def b21 : Box := ⟨(74,⟨[37,6007,11903,94207,131071,524287],[2],39614146060482838761340510539,96,524288⟩), unpack 71 0xafc4dc4bec6428969039bf88cf998ce2371ff5329d80fcb62480fcb61010042c864365b05a84f8b60b504f8d6000fc5901413e5900ff88cf92fb98ca76892fb195520c7b5880ad220a35840ad2201000af605958d61145b08a2f80225ac40a6b0029ac2a24d61285d0017e45b04aca6b096435840690851ac2246b0808401fae5f412b1463dec231eb22dec29147b0828f61164be8403c840a4480afcc7fdc4ca10ff88f58c00348033ed35508164003480041a263ee33e63300d2005f96ad601b5d4c2059001640034800b2001a40056900428800403ffa13531067dcafc54c204a220559002ac807fc67dcc54c2059007fc4c67cc60⟩
private def b22 : Box := ⟨(77,⟨[23,31,6007,14207],[2],140742472105881,48,14208⟩), unpack 137 0x4827d713310241183fc63d4b61b01fc863dbc290afadb68417c6cb7802a48409f2ac8893ec77c0fe57c001fc96c2027d56c20be0b21005f5900e9b94c2189443a3fe62530124b00c7fc50ce022119f192fa98cdfdcc7c467d4c5214d6005590485348015640020005f591142c8817c25825431e5b02805fb584042059038686301184490044100c45108b8ffb54c60590a895b06867c6a63285901a35308164005900164002150358012c0a12c407f216c0f2268804415240a9164217e156c0021145900cf9a6a6473054c80348803f0d2018f181f87b0008803f1642481f8d6101029c27c6b00c153082184400fc69080d207087fc67d8c02e618c25069003fc05fb58012c00ff02fd6c023a188a16c0512c00590345d0ca4847d6c0190c626d2988c67c7fc97dd4c619f3715528ab5d02a4358428d60055b0808009a88c33e7a2a6102c81416400201c4d4c0059001640130cfa98049740252c0ab25843fc63ca5b101641607f21ac2915f55b5842fca2feb6b0815ac033e71a9882be91ac024b6002c8031e12d88916c414690a87f88fe4c3cfa1581f85fc93cf6052cba027f0c78477db40d319f4310e3aa62119f394c452cd60296b60123580da286102c800a485231e15b0097dcafcd4c2619f1d53080d20⟩
private def b23 : Box := ⟨(78,⟨[37,23,31,6007],[2,1],1099627958313,41,6008⟩), unpack 146 0x3fe6243688cc4c33e32188131182661076004cc209212859048a9206892fa186c13ea5900088124007e1d80c46640c924002114e4002210d0c9258ad84a49ac20200a96008860049003100088220847fc3a8610750c0132080a2485522d84a18f1ef5f0247a010d0c211a1803a41382fc3be23eb6203f23f1b7c987b58e40fc2d88a248004061e4fea3ded6b1141ac40a6b0008005f1640059082fca59100be490824800be16429156c320b61285908a1ac0017d243202f8bfad8005fa5843fc0be2e8463c0fc1ef96d08f7caacda00cf850c6fa6153284ab484156c009f02f96403fe26e86125f19f13450007c13e05f2c8017f2ad8012c0a4a5840b2302fc0beb220490480fc3df6d6101ff2ad215827d4d61240fcb610a5b0922d801243603f92d84a1642007eb2114590c8a5b028af8f788f82fdac063e57e715318258011f15ac002fcb60072002c80189745ccca017d2401188c04002150920011144b004c8200761010a84b039850c6021504f86b0027c4b01b88a6128590024801244096109f14b2002d8033308e286102d8243d007a86001f8b8cc03fe33e26613952c0e3ffa28621e92fa18895ad80925812718f5b0067dccc269980e26610c8600ff98a284d1298347fcccc019f31298033e62860⟩
private def b24 : Box := ⟨(76,⟨[37,23,31,751,49141],[2],2251908880866423,52,49142⟩), unpack 71 0x2351307fcafc67c54ca0348805f8d6105fc607f6f6200be1e4604be8d215ac005690863e42bd8005790920b12018f05f09f07b10f7ca83d8ca07b005fa81ec205f06b080d209b057b1851a420a3e80507b0807b080842898905941ec4906b1008050d604ac3d84590f210502fe2c201624160be13e0fa002f84f8690d82fc0fc6b08efc95781fadb402fe11f0a5ec202fc5790ae88f82fc7b08e17e0be6b0860be358428d22b90f7a9b40b20d60017e5bd8011f15f2e8405f96c200be690d8181fbd882fd43fc1ec231e0a7b008fc813d8450790ae88fc87b01a3feea6125f1c67cd8c2017e3d8242fe2e8019f25fd7630816401c6b0819ac2077c67b0072d840d6c205fc6d6015f8497d4c215fa1f892fb18063c72d8093ec3e287e6c60⟩
private def b25 : Box := ⟨(74,⟨[23,31,751,7103,131071,2096893],[2],2417852464818301617204771,82,2096894⟩), unpack 90 0x19f37fd11b1a8c0a9940b6101080d20d110c0512412a16c050b20106a66053480a16c2a256c0b20c7ae85416c0903fb2e80a24807fc43530007e2c84a94d00e11ff63401f83df2b6090524f7b0987836f518f7b102db58418f5cb5840420a3c8031e0f784fa2fbd907bc15bc403488069000af20010808016dac2031f2d6102b484057900a496fbe840ad6024a6b082ad840b6101080d2002f92b6002f896b0582f9255eda002f926b030f85cfcafcd9460a3ded6002c80054400a69008dcf7c7fd8ce30baa94013ed60145900a2c840b201459082ad80419f3550ca85b007f8827c7bd6c0118ffa98e562b585425ac40590015ac00ad6c00a56c031e20ff49ec0107fa5a40104f8d20083480516c07311ff532144900c5aa63503480040059000d200100081ae253080d2000f20⟩
private def b26 : Box := ⟨(76,⟨[23,31,751,7103,8191,131071],[2],9444749703168787604577,74,131072⟩), unpack 70 0xe1d55f37f633827c53480c97daea621d39a994c14c20921164b6002f89690bc856b08d43584116424897400c54c602f8b20017d2b6004ca6002f8590017c9590388cf8d4c2305f0d2001f813e6b10084040a0ff4ad8817ec95b0082c8544ad80257e33e87e6c6802b48818f487fb581405fad8003e15f8cf8a985c33e62a6202f892002f8348097c3ffa2a637d19f3153188c511c8ac6b095234856d23584951ac2286900c17ecb6009b8cfa980c5daa63902f869000be2c8005f164005f069001a88867cc7ff454c4090432096c008690020807fc97c67dcd4c27d3430007e13e5b012f87fdcdfc58c433fa4bee36308164002000b084c7fc33e2a6002c8063c0fc09f358013e09ac010a20⟩
private def b27 : Box := ⟨(76,⟨[23,751,7103,8191,253951],[2],590299035629646867327,70,253952⟩), unpack 73 0xd1194ce2e32888301fae80116400348c14d2054967b100af61580be3dede00bf0518f7f029c13e6b01c2865068213082010ea2219f13df731f570b988a23188a62d09d4c2a48d6150358406b04843580622886c17e2358010d201ff11d4c2115fbaa80303f49069850c2b12580314111469601ff18a180257e7aaa3013091200fdac030ff8cf8b18c00bed20133a4f8cfb29827cab5d012f823632a80f20010281a40020010280f2001000d200100ff98f8b5d8c214b20307fc67c58c4005f6900cf89aec6101000800b200413eba0013090ae09f3580ae04fb585431ee09f6b08301fb680467dc7ac620c26110a63580dff4cc7c5d8c0506900cfb83ac600101c413eb60⟩
private def b28 : Box := ⟨(76,⟨[23,31,751,7103,262111],[2],2305855890602028927,62,262112⟩), unpack 91 0x3fe3129a00cd23007f72d610a590280f22053480c14f610892af7d0001fac80e243280804209012400c420e40e22180040e2bf149f55182ad8097c4c7dd1c229340901f96c033e26431a84900080e2660049000881240a027d740022010282d80afc6263ea632bf1ff311efb29474e6a24725f319f15324b82f8b61298c7974214b22085b0042c84040319fd153158c17c6b018f95f9e8aa8060be1a407319f153002fd45900467dcd4c202f8690017c1a40007e6910a2c81522d84eca5b0a82d81c4afc67c6c6601a4032bf19f155080802d751181a88c67dda2a63518b200c590061a4030b200100ff867dcd4c40590008004000fcb2025f337f19f0b184040020003f3481209ac033ee143001ac80c7c67c2e57ec641ffd30a985c67c497cd4c2020292ed6031f19f0b95fb184069000800a0800b20⟩
private def b29 : Box := ⟨(77,⟨[23,31,751,7103,8191],[2],72058271495363487,57,8192⟩), unpack 82 0x10ff8cf9aaa812bfd551018f05f5b003430007dc46866718a191254b0008004005900080042233300090a16400200c2a2268c54c8020010016400348097dcc7fc54c03054400200496001f817c6bd05f6b10325b1029a44507bedb400a690052c84296c1215e9f4250690c8efa81feda00b9a190a676150922049028490808018a990a164214b21480fcb600cf84a63125f19f367f571812891492d8004017d288c61431024800b20d7194c2020010044100c7aac27d6c050b2019f25f094c2007eb2002c80c7fc25310ff984a6114590142c8018a980a248031430984821289201896018960316b98c6900bed20189d4c0910d20⟩
private def b30 : Box := ⟨(75,⟨[37,31,751,8191,35323,131071],[2],75557939812976452867983,77,131072⟩), unpack 84 0x1c67c263e3fec687684c7d8d611ef0cfa42c2bc90b15a400a3ded602c53d84040a496c0190da200fc590027d43484516c007f82d6202b48944ad81409f4b0282c8037e31e1578bd8540d200a3de6b08b255e6d001642b918f4d002ae840b210a348015dac920b619518fb4b0126b58851dac014b214ad4d6002c84040016b1122d8018f05b400ab2128eb212c92420961010007e4b0023ffaa61308cf94c209201ff133df7329033e257e6a60055900080e263fea60026a2002c8143fc918f6b00641118486102f859006430041ac601f8b2005f034800690a895b004e33ea64041080840a0834319f5313886a61182f8690024834275500081a22985c6288463a980aff4263e33ec610e36110cf9da6c6002c8061d4ff6508cf85aec60⟩
private def b31 : Box := ⟨(71,⟨[37,751,35323,253951,1048573,2096893],[2],1267651116102621800805173919207,101,2096894⟩), unpack 97 0xcfb4dcc7d94c04a20185ac6668c5d944e212f9b19012d6101a4202bc802be51ac0310cfbb1847be62e33e7501c50fc4be6ea038c4c7d9403a1d8cad1c58ca09b58ccfa33e13281a33e1725f730015a4000fcb60026a60007e5900ff8c497cc6268233e73100d20368467ce6108df58c00a69007a11ff732016dec2056b0003f4b58009eb18004f95ac012ad2000fc590482f966b0017cb7d367d0285f8b6b0c853584a43e91ef6f0017c5b580c2298d41640a06900164014690028f20053481cc2d63298876328c0b196c0dac20358a4a2c800420200b1bd8831e28f6192869000d601526d00a1a4205690850c7b586416c40be0b62010008004203480469b184a164120be0d21b905f067dac120bf607bdec32a23e063dec29516f6005f883ded6005f883ded60188a2304590021a4008b201946900c51e40314d20d70998c6305d8c60348003c800400348003c8067f46eaa101000d20⟩
private def b32 : Box := ⟨(74,⟨[37,751,8191,35323,253951,524287],[2],2475886989546038887834133871,92,524288⟩), unpack 101 0x7fc67cc263287bf543fcd6100fd66b085f863cb6d619b14d6307f8abe010faacda30559001fe18f96d1015a4402004abd8004201e400b2d220534840a7b00165ec03deb224f5d102f82c900be13e2d8c04000fcb20007e34800be4ad880b2114590a82c8415640056b08a1a43228d6102b4800be1fe95b080d2105f035800be2be4b5800b62011016421469000d2001080d200c07e6910a04fb488c2db5880ad2214358140d61010488f78be00bf156d610a1ff2da0001fb488c55b5840b21590b6051231ed601d413ed222446b1059358417c0d607164d610bf106b1141a42034800bf21ac202fd8da004b6b1054b48417c0d6102fa4b6031469085f883584a0d2114348033fa2e631b8467c612810c7b58400fedb4001f08ea22d08cfbaa85ccd53104288811641210d600459068467dd4c20ebaa80e119f25f6308cf8c23fec61d708cf98c270e98c04bee119f2bf630147bf64da037fd71331844bee62a601ffd1398c23a8d60⟩
private def b33 : Box := ⟨(75,⟨[37,31,751,35323,262111],[2],18446833010413311633,65,262112⟩), unpack 105 0x97f5c4a6725449ed6004910a4b058a31eba02bf711efa9975c7fc44bec673e847fd8d0b4927ab68c0564160c7cad8ca248804002048ab2224ab610a3580915ac091564248ad60145b001642022149201459002ac8016dac250ede201100800402831ed6301058a5b0052d842fc174205f0b21017c96d0282c8004005690016412a58cfb680233ee8620dd0c522a683467c68a0149204946b082ad8063a53183a8610a92004510852c80124031d2984312a806233ed63112f8c5ac6002c80e268610a920145b012559002ac80c7c7fdc493ec65388cf9a98c713532982ea6202c84a4ad840b20010016402194c8a0b21590b610102c8348540d6101006c5d0042d8004003480156406fe713570063ca1ef6b0803f4b58404202012a6908509f19f6d080807fdcc46fec6418f143fc7bdac0731430051a4019f3129800ad2002821049002ac800b20⟩
private def b34 : Box := ⟨(76,⟨[37,31,751,8191,35323],[2],576465730886133873,60,35324⟩), unpack 109 0x2bf319f71535007f4c4864d7114c463e2719f53184686150920046a230b2b6001510c80b58002d201459009daa6301001a98804002b20010054900085434b002485494b00ffb8994ce33e63fe257202b5f0852c894248004204f92c019f17431024b098a92104900e6821730a08861430822c8011640d119f2988116c2007eb21530b60015108cfe8ca6168ca60180fcb606a83fcd610418f6b1003f5b58417c07fcb581c03f0c7b58417c25a44036b0925b58a452c802964160be25ac03094ca6d098c650690815a4011d4c3a112faa806095fb28050ff2d8001f964202105590a895b08080504fac8400fd6c202005ca622a4b6025f0b954003f02c80e213e5b036443fd6c005f12798f795ac2ab48f622a41fed612ca13ed6114348440de092d47b095363d8454ad81664f008cfb4cc650b8d4c628b202443fd6c0638a98467cce2a602834812363581231e366b06867dc4c613e88c6114348026e8610100164010b20⟩
private def b35 : Box := ⟨(76,⟨[37,751,8191,8831,63487],[2],295154160923311451037,69,63488⟩), unpack 72 0x1b8ffea994531a46a07f927863df4600fe4d62007e13eba10100079084f96524f7d0003f1a4400fe56c20569081f831e09f6b081642b4aad85252d8451640007e97b0001fdcbd8800fe5ac202bc8427c49e3de2be80007f731600a13e6b100d22003f4bd90040007f2d61015e40003f97b0805890000fd3160902f86b0285fc09f1ef7b0d80be4be85207bd5f4231e516f60b14c57cf6025cb6203f0348ac27c2b58007e027dac20ff007ed610bf003f6908507fb580296441427d6c2a013ed615034842ada412143fdac04be1319f76318ff8cf85cd8c607fa457c7bdf4204f943fcf615027c0ff4585601f827d16069cc58c423ffa733988f7c467dc67508a09f07fbd80a0790067dc62c6031ff19f6b8ba843ae3398450790057d2e3d83497c3fe233e6e6138cf8f45cc2283c804e33faa612ac6b000d20⟩
private def b36 : Box := ⟨(72,⟨[37,9011,45631,131071,524221,524287],[2],1267653178254890282168752327557,101,524288⟩), unpack 76 0x3ffa6233e63204736130afcc465302e7ac652a469007a2a610a59000840b210559000ac8402d60033e62ee61901b7b001c0fdec1a08c6549a07ed600851081ae84056c2146902d809f6b0008140d20010808009448a0b2111f50b6102d80042a0b6002c85642d80414c26a164003480731319ac01f9b40007e13ed60d0c4c62000fde4402100890012f61503484a07b00b8ca6233854c4059088f945b004c5111945908d45d004c530042d82400fcf213506b0c8835840690aa43580027c5ac0e31298467dc62a60928af9dac0506900731610802f20005e40b01fc9b41a617318c01fc9ac000fc6b00ffb892f998c21ff713328001f8d20⟩
private def b37 : Box := ⟨(73,⟨[37,8191,9011,63487,94207,131071,524287],[2],2596157009944489865395561070008233,112,524288⟩), unpack 72 0x608e25d1ff130e631427c3d8031ff10cfb99473d1ff1753003f0f605013e3d8803c8403d8405790098358820de150348010d214886b0941a42a90d6019f04f4e6350116200f20501120007e1ec2206b080d2111f506b01c136313b426ca1137698c450690141a406e68b184a0d20b013e0c68004f82f60013e0bd80cdfce4be63fae6505f8a77b00467c7ac6302fca6b002e3630c80be1e4002f83c8017e50f20053bc80657e19f25f7730050f2012f8747fd8c2146900a0f20711ff331f1bfba8dc433e4bed732017c0de4031cc62017c348005f0d2002f81e4001bc8004031d19f1ff6501427c5be80a13e0f615584f87d0097cdc27310ff84da73115f8cf98f89ce62007e4bd807fc97dcc2731007903467c4ec60007e4bc80dfc97cdd6fc4ea025f3708e60⟩
private def b38 : Box := ⟨(76,⟨[37,23,8191,9011,63487],[2],9223588390105468881,64,63488⟩), unpack 118 0x3e8ff8cfaa9c971df35883fc00fcf6318f590b8b105f80fc5bd85648f79ec25a47bdb4017e0b58b2017c18f4be800be07b000b31635031e945800416093d23d663c160be098b0808007f6063dec201690287f85f824f7b0c80fc47c6b0943fc2fc6b005fd224f6f08511f35854027cf610c7817c55f6f6025cb63010808057c5337880ad2105f0358143fc027df44b03f07b028c784f83d880579082f80f609581f8d611427c6b0803f1a4200fe4de052cba004dd4c8fa31319846d318803f25a4063e26d318007e0791013e05ec001f897b0813e15ec20be03c8404001f19f37098c401f8690007e1a42a04f8d6001a4009f02d60d19f09a98c14d220596b0a825ec200bd8403c840690482dbd807ff426aa1119f7198c433e3a6318450d60283480f467ce2c6119f13718c2286900973583419f1363092fe8cf84d940abd2d883fc53358c13f65358c0ad2001fc86b0580fe418f7b0027c13589413e0f62283bc8447ca35f40b609f063dec202bc8009f0eb78243fc63c13d84a13f61ec2a04f8790803f93bd8407fa8dec20be047c6f60950c797c063e13d76320975b081fe95b0863c3fd2be02bf25f0b9b18ca37eb157be804be173630992f8ff867c4e621ff319fd09cc2283c80a013ef2072bf25f0ff98b984633fa13984507900971ec033e63e2bf173730867c97c2e6e602c52c02719fd53080d20⟩
private def b39 : Box := ⟨(74,⟨[37,31,8191,9011,73727,94207,131071],[],19807187204648545125953603201,95,131072⟩), unpack 72 0x57c574bd8f427c0dbd8c07e0790807e11f4be8403f0790c80c7abd80e07e08912cc9fc3be58b1121fe05f22c602cc58402ccd80509f08b1282dec0a0224000fc3c86540f61285be84172fe01df284f847c49f1620bf96c2fcf610bf02f83d8c31e0be2df4005f03d8640be3de49e18f7d0582f81ec3720be07bdec0a2fe908f893e340321f0bf8b1611df0847c24f8d0847d20be3c842fc0be0f620f782fc863cfa0b05f03d86e417c31e49e7b01c0fc1e42381f877e5f4200bf03f791802f6401a40a03d800420348004250690090ff05f6b085f803f3584042286910a1ac2496af2115f055ea3defa0027d43d8047c15f02f9bd8404f82f61003f1e42320d6101a42590d2114358406b0808404009f057b180fc0f20504f8a7c49f71a000fc1e42027c0bed60b15f1af8cc3d634290ff0431f1611427c3d854b09f0bfbd84027c0bef60⟩
private def b40 : Box := ⟨(77,⟨[37,23,31,8191,9011],[2],4503776207621553,53,9012⟩), unpack 149 0x25f3143f37f534824806fa865484b625486b1005ac405690852d800ad21285908085416c0b62ff235800b21508fcead80534b1024840412b0ad84a92d855695b080807fc67f44d4c833fae62a64027ed463db4401fc8d6090a3c84a12f2105f82bd8405f12f61010062511807c31288401fcad800b201cc4c2319f1ff7313188b01fcb5835c46631001f9a403fee633e2630829a40504fd9ac04bfae626300128840b2007f94cd61907f8c784f612827ec7b0a863c13f633ef61003f977b0893c0ff537f08a0ffcbd80c67f5c4c631ff3d71318850d20243fc63c5ac050690240b48033fa26a600cf9ba188ab2d8097c67cdd140059000fc31e6235889d5b58c0bea5e9ac2d24d62053488165ac2a05fd2f60905b7b0029a432d14fadbe814b0c7b580b10ef8c7bd854bd1ec2a21f58ef9ec20dfa45fcf6106fc5fe4f3cc3dfc018f312d88b12d8857c97358b43fc536b18c0fc348013e05ac4a09f07d0a407e1ec001f8690803f1ac2034814079115c27c3e84b303f1ec22c879085f8a1fe1ef7f0801f8f6095d0ff0f6005348813e29ac2a09f031ef60907f8a3def6052f56c2a2d6c212b6105590c82b580b10bfb58649fc31e26d0344c7c67d4c41e92fbb18c4be37d6318ff867c6ec632857d67b080ff49ec2053c86407f9463e2c019fd09b188d19f13630992fb467dc5cc23fe233e373984507901867f47fdc5cc24be6d719f17301a136309897f467dc5cc257e64be3fefa2e60297a7b0097cafcdf5940257e6fee3ffaca129618f7b000790198fe8cf8ffaa84c5a33ea6101a4163de625b0a463c43ded61b27f91ef1378033e4be87e63fec63063cc56c06d19f25f1ff63098b47fc67d8c201e40e19f37f11ff63080790062920⟩
private def b41 : Box := ⟨(73,⟨[31,751,16381,94207,131071,3636991],[2],39614090295777857687289781611,96,3636992⟩), unpack 82 0x33e4bee263ec67725f0b58cce33e0aa8417f62d80a0a7c2fdf40119f0ff9b19067c6131980c584605690127cf7c87e26ea101080800ad20701632882888239b1840690829b4050b20083631008011cdcc005b000d6002b5800b20b056d08c7a85d000a880e11b18067c6ffa3fe2ca3494b6024fb00bed615a92d6218f28b614da9740286b0851a44020051ec071898c408d4c0185d94028b20140bf69007fc276318cf98fe8ff858c8005f69088fe456f0c82d84a1642282fcd6037fd719f0b18c516403deb017dac009944005900017da405017ed6043f1ff0a4fbb280afdc97c5ac61140bf69000d20027cab60027d423ed61010a895b035c4a64505b084ad86417c03114c60200cf89ba9841564002090b6da090ab60b0afa8d600dc54c200fc690028f20⟩
private def b42 : Box := ⟨(72,⟨[31,14207,16381,94207,4194271,6152191],[2],40564823351237688028096478160027,106,6152192⟩), unpack 73 0x2730ffb2a0d45b5880ad6104b5840ad2104abd800ad6101a42b12da0184a63145b01825114847c63c7bd6c450bf164402f8b22010008008facb68802f8d60916ada1010a8935800b2100bf36d203df3d125f570008809442a0b22017d2b20282fd6d60010141a46292da09056b0a42b681425ac0a03c8c512f61015ec202bc840958b05944bd8523de127abf8463c247bdfc2b0a31ef60504bd84057908063d5f4010b6202c8a452d81416c00590ac85b0045b58850d22b127aa5b40a12d601434856c4b580230cfb284afce2d6508ff8cfb42c6319f71858c828b609287bcda06984c6002c800b20b48ad60698867d8c2257e66b284a0d20⟩
private def b43 : Box := ⟨(71,⟨[751,16381,94207,253951,909247,1048573],[2],649037259156676093134957599415201,110,1048574⟩), unpack 94 0x3119f7319dc33fa62c6628348450d610a3480a90f612543d84147900ce26320b2358068bb18a4b1ac4246f0829a42053d80a0d211493c801858c402630815ac00a690017308c4a9ac03fed17318540d23010141a4202bc80a0790029a4028690141a442c8d6050358021984433e1ff31d6310ffb44ec62b146b080d6101080790095358014d201434807313188a0d201cc4c600b26b00867dccc67305f0c78d62031eb6d621656b1015a40056910a1a40283c807fcb2b584e25bc4086912c23681610fa0043484087b0017c1a43618f15ac20ff12da3011808001f8d20007e1e40056910080057b0008401f87900623191572378004005cc2105348004120be31e1ac250bfb1ac214690482f863c3d84a17eb1ec20a3c82c2fc2b58017e29ac016998c0164d201526900549e40152d20⟩
private def b44 : Box := ⟨(75,⟨[31,751,14207,16381,94207],[2],1180601221969317543957,71,94208⟩), unpack 122 0x57e1735331bfa1f89e98d03d12994042a916c120ff52d8009f2ac8009f29a400ab2000fe95fb8867d8d203f05f94b2008fa831ed6018f11f50d601b894c602f8b20017c348005f16400bf28d2005f943c800b2005f946900cf8ff95fe998ca715f51ac208b62145b001642a0b6038cf98a990352c85222d84516432297403d1298c32ad82c65358032ad8032ac80329a4070ad203e8cf9a9841164030690016401907bdb401ffd73531942c8073151101640034800b2002b4800a08867cc4aff54c230ea988516400590024100ff8cf84d4c670f7a84fb681a6fe62aa2d12fb98b19cc16b19404010dd8c4056b08082415a4002001000d20310cfb98ce506b048835886a1ac403580069016435864a1b4030ad611434880690808140d6019f1399946a907b1050f610a4bc81407b0808010d610a348540d60688cca0b30a7b00c2b58062d3280a91ac0548d2028348019f731630828f20051e403fe325f15308080709b08caff4c4c7c7fd8c605f24431ed6037f25fd312bf6300ffb99ef8cf8b18830c7ab581a6257e3fec612bf69892fb180315a4014690c85b3d804a5804afc33ee6c6107fc62c6107fc62c60⟩
private def b45 : Box := ⟨(76,⟨[23,31,751,14207,16381],[2],288235779775327773,59,16382⟩), unpack 170 0x3fe57e62a6968897d4c4a0b21314b61085b08a2c840400590062531e8dfcc497d8c671358d008a2402c8021a8844aad80a16c0d13a98028d609286b048a1ec014b200a348028d200a3481618f5358061ff1d630050ff5b00ff897c754c04d817dac5a0be90ff3584abed463c6d082fd831e4beda1156b61350b2308961010a84900c79a8ba01a86b048b617f7b09490ff6b0800fda4001f55863d6c61fe495a4235b1ac607facad84516402fe591ac3a23e1df53584a0d2300b58c0690895b3d8047d22d844aad800c7817dac320b605036b180d2112a3d805fd6c5d080805817dac4246b1282c84042a069080d2002c8414d20905b00b2b58400bed630a34842a5b4017e0b6004b58641741a149ac270ad2153a56c015244152c0ab4ad842964014b230a5910509f5900c79ca13ed629056b00b2348417c0d6102b48c0691015a4002bc8014d610b53d800b2f600a5908284fb48925b3585ca4b484615ac228690851ac04d80fdac2164d613023ead6091ff1ef28afb580afce33fa2c6668c54c407f94d61b001fbc88a07fc9ec20569084ab78047d491ec3617e15ac2905f0d6114358047fdc6631242be49eada002308408c2025f19f1b8b18c1479101fe55ea2be7d01a13e50ff448831e312781fdc58477d2118f22c233e284485467c5fd2b4580703f2af04f8afc6841d8f781fa2c22fe06c8b0e88f85944845fdc2fc2a3421022c428224522ac49f1a050922c0282242b20c78f160684cc622bf38c4e63283fd22bef612c07e31e13ef615813ea7b018f8cf8cdfc497dcc3a57e131f31ff730801fd9ec04be349f1737f730809f29e400a69008ffe9cce6248ff8af946fdec087e233ee93e663eea010fac31e17ef60125b0092d80c97c3ae7310c67c2ec6048a3c8073430892d805a33eea612ac6b000d20⟩
private def b46 : Box := ⟨(78,⟨[37,23,31,751,8191],[2,1],1126069004080719,51,8192⟩), unpack 182 0x7beabe233faa6c25f755f137f532807c07e1ef719ac24e96f6312e6b081fe2ff23deda1027ca6b0a813e1ec2007e3c84a16f62010941ac1649e0f795ec24943defa20b2bd8140d220534800a790297a3d8433e1fe91ec40a3c8809f287f9ec2a04f8ef83fd1611ef9057c47c0fd16111f18f502fc8b0d94087e2c449f2058b09463c2e2c602000f222863d36f60051120501e44021015ec2056b0149116050262c20027e2420262c4020501ec1207f9457d160051e43219f0ff28afa2c0a58abc63dec01ef71ad84b11ac425d6c2a15f5ae814bd3585459ac207fa4d6105348640ff28afbd81a3fe87e64bec631f467d4c223ea984069009f497c67d8c462d1ff19f6308a0f2000f20369bf88ffb18403c800be3a341184c8622c4b611626b0033e24bea61704b60127e9d7401d1a98033e137f531867cc4a65017c27d24005f8ad2037f55fd133290094443d7298dc2653195fb8ff995c21a964030b2018a690075ca6002c800b20282fc3fcd60282fc3fcd602bf1892f98c4017c690005f2c8012084124005900e5358072ad8033e7be68a235d0c8059092782fa43fcd610656b081b3584156400504405908481fb484a0d213056b0841ac228690808018a884aff462a60558afa68067dae6aa107fa457cd606850c23956c01ff68a9980fea7258412488125840964403f0b2202c81413e5b58243fc115f6b00df827c487d7406fe4bee63e8a10c86102590809ac0d19efa99030ffa98c18d61013584027b018f864beaa0b0cb60067daada0346a601ef69d6c031fd0a984395ac00cfb55ac087e63e62e7ea69319f721847fdcc860d15f8a288e2ad80e2180c731f5318c3fe33eaa2243580916c0934d6049ab600e861033e8a00cfb8a18473298057e3fe27bea62067f44ca031f0cfe8a981c1430a42d8057e3fe2e63095f87fc67c4c6012f8ff8ba984afc3fe33e2a601082025f19f1a183497c33e6a6168cf8d4c01ff0a181a3fe6860⟩
private def b47 : Box := ⟨(79,⟨[37,23,31,751],[2,1],137476377009,38,752⟩), unpack 79 0x1898fa1b003efa241282589254b099496002c84abc27cae6b0829a4623e05f0d6102f85b080854b95b02827c5b0a895b08a95b081642020d0df85f95ac23296c0a625843fc22be5d0827c1fe5b0a827c5900472104960099042d132980fa253000ff43fe62a6555f68a4fa99827c63c4b108f81f896109f05f0b200490922d8033ed4318208c17e16c21fe53e17e31e37e6d0024843fc17e2d81a4be3feea602c5b0025800be25f31f11ff551831e53580156c00cfb54c0354d601aab6004900c286102c81a9fe62aa105358006900ff87514607f0721591d8019f3431833083301a286202861055b00d55b003430027c587cf51c016a08404009880104021881c23fe860⟩
private def b48 : Box := ⟨(75,⟨[37,47,7933,131071,211711],[1],295149091479465193437,69,211712⟩), unpack 75 0x1c3aa6700fc13eb6004823300fd2c000fcb60131042e27a8a011897dd8ce00fc69018fe8cf95f858c600fc13ed6019f31fd1ff0b184900fda40003f6902c07e18f09f7b0920ff03f6d08a09f36840fc16c2a0b203d7118c60e867d8c72355b401cdfc58c84be2bf715310e867dd5465256c03fe2e450142c800400ead619143ded61055b0808001fcad807fc12f8b180c12880907f81fb58c040007e6b00a09f358400fd64203f0b60480fc63c3fdac024be0cf9b18c007ed2205f096b0003f1a4207e917402719f2988f4233ea6302f8591142d800fc248017e01fad802375309848602813eb201ff12bf0cf9b182403f1a4060944200fcb20027d4b60308a22007e34854027da4217e007ed2102f8969081f82c840b21905b10080a1640e61d53001fe07e3581c63aa60⟩
private def b49 : Box := ⟨(74,⟨[37,47,827,8191,126943,131071,524287],[1],79228394485143933866465528763,97,524288⟩), unpack 108 0xfa33e155f31f7731e8b833ee6524a224217e292789fee3c249e0be02bf31a00c27712867d6ff4d87c5d46287f8f7a5ec2013e57b00230cfb988d0fd3fc467cc7ddd46003f6b00c1d63068825f37308080007ed2019f6df37155f31f770801f9a400a3c8417c12f212c2bd8493cabec1bf57d06a7f92f989dd4411f4a863dec011f4a863dec04947901251e40257e4be63b98b44be23df373102fca1e400bf28790050f202c0fe47b0007e0f200c784fd8a8b11607f218f4584915f55a2c001fc968b0389e87fc97dccc6257eed19f753009f55bd8038eb18c01f8c79b580abc03f1ef76b0003f4b4840ad615958d61156b6102c881564005690028f2003f126910a1ef96b1282c8c156405256c0512d601256b080802fc29a4320be0d212896b0d82b584b363584156440ab6002b58044be67d7313833e2cfe57eea305f8515f7b087bc17c18f97b080d21548cf8d610a358406da101080af2008f9527b01c14ff1ff7500549e4033e233eb98403c82431e07f63d84b62bf23d845fcb724fe7f018e9cc63138cf98ffb18c14d210bf1ef15dac0e188cfb1884a9a40254d2001a4000fc6900cf98eba1fb280a31e13f63d803fd47bc27c63cd603d170cf8ffb98403f079018b9a33ee64901fd87b0189dac6119f3176b18003f0790007e1a4001f83c81c4f43fec60⟩
private def b50 : Box := ⟨(75,⟨[37,47,827,8191,126943,131071],[1],151116458132938512430149,78,131072⟩), unpack 106 0x33e3898d0349f08cfb1984dc531c81f9ab6295047d6c413e12c203f12c228b205017eb612817eba09512c32a2584a2481c4c67ca61171a284c24110c47fd0c233e31451067c7fc5140092018ff8a18043410e8b9a18031f0bb198042059102ac840400569015f9bfb98f8a988747fc67cd4c8050c6d734310088124050b201cd0c0152c0152c05496c050b2038cfe8a980040033ead6290c7847d5ac607e0d6c40590240b580296c20202a4b6050590007e95b012f893eabe2c620100e95f8d540020027ed56c0125f1a98403f164003f0cd2000fc669004daec6403fd52d600b9ea98809f18f55d082ac85642d84525840440200100e26a2130504007faa5ac007e0b210b2b21b0bf0f7aae84a16420ab212c8b6101000fc1a4201fc863dac0e7a1531b88cf98c620a34842feca3581cc23184951a4001f8690829a4217e14d60308a22007e590803f95f0398e94c001f73d098c401f83c85409fb1ec02e633e1ff6309413e34801fe149ec1a33e4be23184a0d20⟩
private def b51 : Box := ⟨(76,⟨[37,47,827,8191,126943],[1],1152935875463973819,61,126944⟩), unpack 109 0x1c7fc4a2900f8d98ba302c80041208d615b90d6255c8d6102b488a04f9ac2007eb202827c57cd610a13eb610a59082cb580069080d21282bf2d600d52441524402052457d6c161aad807bc52d85252d88594d00c796c93c27dac01ff7119f5520e26a66003f59000841564037143f57181319f63288cf9cd4c3207e16c037f1c58c64be63e33e1550015ac002003fee2c6525f1c5546007eb61010815a4000fc3fd6c00201656b0482b48000fd6400569001753000d2011b9bfaa80069008184870c58441207ed200903f6900079008e36108481fb58140d2010510808004004b615009f6b0a81a421207ed200686117694c4506b0a81a420569009e867d4c2e3a3fe33eaa0319f1ff17338b4c67c7fc587d9c24863c43fdf409047b0033e2532016c20215246b0034311f4d14267d155114935804144205900e86a61283480d3298867c71318dcda26310a91ec0e6d13280a24f6019f0ffb89940e194c026998c5a2198c2283c80a24f200c5b00cf8ffbea281c63ffa6308ffb8f4c60⟩
private def b52 : Box := ⟨(75,⟨[37,827,3967,8191,131071,144383],[],4835731261552425072887303,83,144384⟩), unpack 88 0x125a4818f09f01f87fb688509f1a4213eb03f15f5b080fc09f5b0a82d8645ad800b2003fd46b1ac27d443ed6100fc27c57c3fdac20590a42d880b211496904ac9a02c27d43def630903f3d8c30f18f0b78012d635166b002ac80042020b053d86e41878c7be80507f8afb68001f87f8afcbd840ad215b031eda128590015a42036b101640a0691031e1ef2bd82542d8142be91ec418f0ff28f635584f87b200790aa7a8f7879eefe30c783fd2af62b5031ed614a8f7adac048ad614856b0051a44056908164001fe579080d20b063c17b115208fbd855231e1fe6b10903f34802c9ac052411f8b12a463c1fe7b10901f9ec01647b01231ea3e84481f8f20141e420be31e26dec2483fc57d5ec4143c8806fc93d43fe3496013eaf6202b484040003f3d8016af60009f2bd80007ed6090a31ed600a358028d210bf0a1feda092c0fc7b09521fe3d8009f01f8f6200f2105fb1231ef60007e3680abc63c3fca30f7f00c7a86fe47b048df8d8de0⟩
private def b53 : Box := ⟨(73,⟨[37,47,3967,131071,211711,524221],[1],77371427823728705509943523,87,524222⟩), unpack 87 0x18b58cc2d25f33df2bf7525807e37e97b0940ff15f6b0805a4200bd800a7f8ffeb99443fe19f36318174003f06b080d20d0cf84d8c66fa1309000fd640007e690008000fd640059000d20155f0f7dcdd4c003f6b000af61000fde4203680dfc1b8b9a04c6b19c02d22049e05f6b0002f6009f0358804009f2cde0143586c63ca3781c67c4d6321b8ff8a635c8ba018fb916c2b952d84951b42020098cf94c21ff1319f318120d605946b02d43581c229880b205a8b6001a40286902c03f1ef09f7d0001f84fb48031e04f95ec0e20d8c00348004001e400161080d20015e4002002f83582c17c49ec03fec3e24f8bb98860584002bc80a0d2019f1698ffb2804e4be66319c26aa03d08cf98c42718cfb18c0690388ca6138995401718cfb181207f81fb58347fc62630800fda4000fc3c88027d5a41600fc63c27df4000fcb20b027c0fc57dac2900fd74004a20⟩
private def b54 : Box := ⟨(72,⟨[37,3967,131071,211711,262111,524287,770047],[1],332307320685930634284858657688330191,119,770048⟩), unpack 91 0xc7dc657e3ae662bf071733a80dec60200b0bd885942bf16190a3c80005f790815a42e2a5ac0018f0c5841658b080af21d0a97b04d851ef7b10c6fd66d1022d8004201e403deb21b78c7be81200fdac0001fbc80aff413650009b280007e7900ce16311827631800fdac0620c6201a40020010000fda40233e6fa3fe7beea41ef502bf2f61001fb48407f21a4214690dc946d009c33e63fee65015e41a233b188e11b1884618c62063200d2128348c04050690815a40283c82e403f3781203f1b40620ca0007e348001f8d20d388ff9b181f413630e9b8cf858c200fc69006d119f731e82e19f731988318cc418c6034800400200100081cc16b98c057901cc26300080057903861630b98463080807fc6d119f7300cf87a23fee62d70c58c3ae6131840403fe33e7be7a24beea0d138d8c09b06fc0fdec03fe3a633eec60003f04fbd803345c444803f79000d2000f20⟩
private def b55 : Box := ⟨(74,⟨[37,47,3967,131071,211711,262111],[1],38685787708438530180814593,86,262112⟩), unpack 75 0x2bf1ffd316df673803f04fb58640af81fb581c315319c26a21138a6331ca6308ca62505900233181216c090b600c530816c005906b826c620e863238f46320c5f4c639286b04943584a07900237398428790241ac0906b0241ac0370c6201ac003580069000d20001fb48000fcd615009f6b0007c4376b99c07eb00fc3de13f163003f1bf4c58401feaf2100df45206d0808450790002f61003160140ff97b04ac00fe2422fea907bee2c22be23ea91ec0007e690815a40271867dcc8a057c13ef6111f001fbd8023fe633e6308833e6630d82f896d0388cafdae61d3388c7dcc24803f79012f89cc33ee60b1ef027c0fc57dec25903fdac214690817c1a4202f86d005a6630689cc3fee60d25f1ff7155f671007fa8afbd8000fd6400a3c800b20⟩
private def b56 : Box := ⟨(76,⟨[37,47,827,3967,8191,131071],[1],4722426517518627090981,73,131072⟩), unpack 148 0x7bfae57e2634007c32ac8804faac8809f03f0ff5b0808400fd6c1604f81f8afb588a0d21001fb58001f827dac2013e07eda1003f36b0586fcc57d5ac049e4ff69358828d231427cba1505900c79427c0ff7b19607e37e97b1063c03f76b0004fab4840abcdbc4005f690005ac200be80a07fcb5826c00fde44590afd9f421fe284f9ac209f00fcd2017f5907bedec22be23eb2358090ff03f15f6b08509f5b02c57c27cba00ff98b98cc03f057c64d615057d237ef6191ef03fc0fc57dec4007e09f7b14807f81fbd80027c07ef60001fb48450d210bf15cde0d389a988467caff46ca2281fe09f7b0c863c0ff03f7b0800fcf625004fbd8003c804c67ce4bec6273d08cfb18b4c5c67cc627d1319f1ff630e9b8467d8c20348067f4c5c7fd8c1a6e3fe233ec6019f71d1b187467c5c6c6001fe213ed6012bf1ff39a1fbb907fc4afc67c67beea3142be94586c057d46fe2c2901fe07e2bf1a1000fdec202105f243e80907f8b580c67dda257ee6219f1718ff92fb989ae61630e9cc67c58c03ffae6119f730e8ffb98cf89cc01d33b18121bf1b22c0907f89ac0fa19f11cc43feed115fb984b14f205853c807fc33e62630815f193d80092f2018f98ffba1fb29415f90f7b68428d2118f03fd47b0803f49ec2a027c1fef6035cd4c4d7315311b5c4c635813e07e7b0801fa5ec2a013e7b01823088027c0fdac1a6713180027c0fda40007e69038cfb4c58c4503fc27cf60d19f398b18057e233e66318ff897c4c732e99c47328a15f922c02827cd60d71887fdcc473098c2003f690004f81f9ec07119842003f690000fcf20286fe568b0144b4807fc33fa2398814790067da2630028f201ff0cf8b98c20a3c8012af2025f15f9e89cc83ffa19f13398c50afc91601434807fc67da2657eea0292b4480a25a4057e25f3d13df75012f87fcf4c7d9401bf3b1ac019d44261ff1d7630a411e40e7be624bfa73118fb95f988cf9cc2484b8902421120⟩
private def b57 : Box := ⟨(78,⟨[37,47,827,3967],[1],4398672925221,43,3968⟩), unpack 126 0x38ff890d009f2a584040e63e24340e286114ec003f1c86407e4b015f98cfb94d209f03f16c203f0b200af84faa586c13e03f5b19413e5d02c81feb210bf007eb6202f86ba005f807ebe000fc13eb600a591007e4905827ca6b1144b48403fd5ac40590005a4001fa6dac001f00fc590c83fc0fc6b0026823119fd1a98ca1640907f81f9ac1a633ee2a6102510801fac8004000fcb2012bf6998fb191229a4033e3a31ff631121fe07e3d8067f4dc4c61d19f7313181203f59e404be33e3fee26308ff92f8cfb898c014b2019fd372980c3fc4b0807e4914807e5b0ad813eba2145b081f8490001fad82407e4b003900a4b08a2be9a009904604f92c033e335069c4a610a5900248097c7fcf7c4a68187f92c8092003f0590a82c84256c2a0b2128c781fed600427d2c2a027d742b216c2a9164004f93c201f9243201f974003f02f9b8c78b6209d96c40c96c414b22b007e13ed620a348427c515f5b0142c80287fad8400fd640a24d610c78a1fed62001fb481200fda4120ada4372118f3580762d84322d8643636802b4b007bd64b600ff8cf89efaa88d331f5519565b007430b47fdd1c03894c260b98c43fe6098c22927901425e401d96c0d2bf3298cb62d80233fa860695f994c055a58409f3b016cec0b231e4b00248027c63ca960⟩
private def b58 : Box := ⟨(76,⟨[37,31,47,827,6143,16381],[],1152977505589699333,61,16382⟩), unpack 96 0xc79493dac6a0b221607eb61003f5904aac6b059256928dfa5657b10521f2af36f7b202ac84255ac0126b0a93f926b0943fc63cb60501feb6006de09f18f7b0800fede4218f055e07f716024a6b08a47e3df2d6102c81251ac60201ef24c3d43fdf422463c7bc0fdec00ab22055900595900cfc8a6b18d463cba005358c291f92fcbd8866f36f48f03f18f7d08a7e07e24f0bf18f8d20c7847e5b7b0a42fe56b08a2d8014f8c7a9ec008fc63caf6100bf56b0015a40056900080549ac031ee14f634887bc7b02cd43de7d00ca18f3d84007ed21513ad60496ba018fb24af601578c7857c61524250b22055b0142c840b21245b0051a4612ad220956b19437e96d0015ac22887e5b4231e027d5ac2905fd5b4400beb2101004f802fb58431e15ac2a06b08082421f2b5840ad211ef027cad610102972b60303f2cd6108afacd6111f2a4d210bf05f06b1007f81fb5800be03fdac32007ed217506b0cb831e6b094c34845359ec122be28f60125b082ac881564212ad6102b48406902b855f2da0⟩
private def b59 : Box := ⟨(75,⟨[31,827,8191,24571,27823],[],36894704841066007927,66,27824⟩), unpack 82 0xf7ba9ad905fc22e900be248ad4c5b1808004050b21b05f0b60902f92401fe17e11ac8112da202b58463c57e2b68009f15a4201f92d61010a82e81c0fcc3588a13e1a4023e22be1ac217e50d210bf02f86b1000fdb4005f0bf057dac202f8690027c17c358143fc2fc1ec3249e1fe0be1ec2509f70fa111f00fc18f7b0817c13e0c7bd8023e32d8b417e15b1942c8417c16c002f8b22503581432d84040ba0bf1b42b309ac62869082f81ac02fe911ac0910d619588d60017c59100be2c8540d2128b6b0815b40a05f8d60517f39742d0bf174402f8b22017c5b0580be358404002f8b2118f382f8da1143480b12d884b9ac40ff14dac401f86902827c1ec4504f87b09203f1ec2283c840412a0ff0fa007f926d0829a42a09f07b0a407e1ec025d6c2a2d6c0052422c56c00c7985ac22c4d619031e2d60⟩
private def b60 : Box := ⟨(79,⟨[37,31,47,827],[1],34373294853,36,828⟩), unpack 168 0x395f8a1a84dc8ea23f28bfa5840fc19f95b1827ca96002c81427ce9600110a72114ec009201ef0c79a58c524881242a12c0a5cae8404092a486d255b0016443deb94b02863d6b60076105f0e4237e0be11f4d00c79c961289211423eb601463d2c20ec20203d19841d801c804be26621ccc20ec019d8026450007c431282484524856515f5b00390aacec1a2e4719ca9610100c491044d1022c8c07e16c003f0b2090ff08de00c96104d080840b200c79956c1a4be6450d9496102c8413ea1a4203f582fdac21469000801c80c05fb5b092f87bd2ad6301f9d25b08f78c79a96c423ea62d8c21644007eb20509215912c005f027d6c20a56c0a17e03fdac450bf0d6190c782f8d610296b08a15f96b05817c09f6b0a5c03f6b08a1ac3223e52e8031f623584b9d3585418fb35803fe31e52af6b1017c33f605f24f6b086a34841ad9ec0602fa484afc493d2b6258f7956c431e4a6842a48457d655d0127a47bdd7462c56c818f156c202fc8d620bb6d6202c800ad20055b080840ba01296114591827c0be96004f94b6100fc59083fe40fcba011f02fc96420ab2009358814d22d04f8ad21480bf6d22003f35880420358004203584042053c8017c09f1ac615f489ac01fe17e01f9b420348017e01f9ac2021286fceda0910f8f794f6025f1bf24f25b4205690a857c7bcdbd2fe1007f23c8404f95dec21fe00fc13ef6100f20125b0a8b5b0063cb6b6127f0c796db4018f5a5801242adb4b027fa4f8e94cf2a2580a0bfb5d0144901495b0144905a817eb601efb894c42124005900390024800400920⟩
private def b61 : Box := ⟨(78,⟨[31,887,2161],[2],137440812321,38,2162⟩), unpack 86 0x6fa66731231808004011888040118825676228e400e42a4a5807fc2686518504870544a1c55c61c54c609a049f3df38ab8415642056b004ad801240a0afdad8003f16c1a719f1531024814164002002c8021fe4b10a13e9600bf2924011a08467c97c4d1c0303f24802be595b08c780fcb6b11413e5b0242be56b105f82b5840ad20548b601492118f04fa96c019f2bf31531942c8401f964200fed74025f71ff15308ff8c4a61007e59015fe9894c205900a4900484612110862373135188623072001f8e41207e390046225092104900c4cc0152412a3900467ccc012100a7210a9201d333084ccc03fe6e6a3129610a92190aba024ec229c86454b004ccc260a185254901369600720⟩
private def b62 : Box := ⟨(78,⟨[47,887,2851],[2],274912399107,39,2852⟩), unpack 72 0x8c44293e7a8a70a17eb6112d2c0152421524033e09a998a24806d1531871531582b580156400569002ac8021ff75310a2c805248064be15321855b0074ca670596b088f796ba0028203050c6252c0252c0a124014d74014d740e1d450008031288c296c070944205690015a4028b2071bf92f8a98dc2ad8038a89004002005590015a4005900080525842a58023d00143100844208852480124070a188a25801042190400210282102820399a8c3a6641ccc42d2c00ec00ec00960072004cc209600720⟩
private def b63 : Box := ⟨(73,⟨[23,31,3547,16381,131071,524287,770047],[2],5070604024629666434400991906977,103,770048⟩), unpack 110 0x3725fd27f8baa002c26381632121ac048b6002c81561ac00369000834afc0b188a027dac0b249e6b780040a0690009f5b3d8c06900175ec20b57b18080027d5ac2005f69081fac0bf6b1289590015a4002a2c4020010003f1ac2021003f3584040083fe6e6a01ff16312804fb58141641a0dfc4dcca0515f7b0482b5800401061000af2050492fc5800be12f6201000af2002f891ff7b100800a7b00ff80b18c33e0ff8b18541641a3fe15f8b188013ed20505900080033e2e632bf07be62ea45b122bef621435840402809f7b0812f62010808140d21281e413615ac003480040053c80057901ef80cf8b98c0a79000af20015e4001e4001e4018867d8ca09b58ca3fe08d8c8a077b0029ac0146b0067c0b182428f6005348028d20027630013b18e428f6005348028d20051e400a690051a4013712fb18c132988094c2a069000d2004dac61051e401257900dc67c2c620f42c61003f1e4001e40abe633ee3df17508288900495120⟩
private def b64 : Box := ⟨(72,⟨[23,31,47,16381,131071,1048573,1816063],[2],316912686351377654013060573207,99,1816064⟩), unpack 81 0x91f136df43f19f75400802bf0bb18c2bf18ffb28d416c202001ac20210100098c2d0273002ac800ad2001ff16330d9231ed620cad74214b21505b08080929a436928c7b5803de30f918f57f000840ad220a3584017d6f600a1ec0022168d4c0233e7298004033e07fc58c1203f0f792787fbd88a15f8c784fbd8850d601ef1279607efe1281ec0512d6202b489521ac4506902d435840690850f2028358406b0015a425047cd612c0bf6b0d805f3582403f0f792787fc588a36f12f8c784fc68814ef6018f049e3dea8b114924f0f7c781e40c7abe80a12f62015e44a2433ef622a43c8162b5ec200bc8828790aa43580284485520f602923d8403d84042020015e425485fcf61063ca11f7b0d802f9ec0027d431ef6002abe57eee61103630805842e60cf8b18041bb187443fe6eca0⟩
private def b65 : Box := ⟨(73,⟨[23,31,47,3547,16381,131071,1048573],[2],618970431360771371248864083,90,1048574⟩), unpack 110 0x1a7bee27f8b9ac09f51ac201f86d6114b6b0007c0ad2202b481492d801b24f36842fc5b358404217f2dad8805f248017e174202f8b2100be3580233e37f7652817531a8c796b600c7956d60010a895b0003f1a420ab20103fe6c635034847bc93c5b6b0a45358c04202014d6d00a2d8412c2020504bc847bc16dec29594f63011008003c80156f6105cbe8405790812b1601646d0816c402001080800be25ac006a620153101640a06900164008a607ff12bfd79f7671830b19640c78b588a027da4565027dac212b620559084ab58015642056900a2d864a2e80a027da4228b6102c84b231e5d0480c78bd88a013ef22b2809f7b0818fb56d0829a4412ad600953d8050d619287bedbc05009f7908a1ac203484518f935845a9ac2246b0829a42053c8017e29ac0016308058c00c2c600b26b002e5500360cfbd8447c535ec1a70c7cdcca11f0a7901c653106430805f49001640e0b206890fdd94003bc801b0f6018cf894c223d430098cf9ac60⟩
private def b66 : Box := ⟨(74,⟨[23,31,47,3547,16381,131071,524287],[2],309485510829331615364836977,89,524288⟩), unpack 83 0x57e24be31bfb9b85c67cc93eca5017f16b0811f04fb6840fc164203f06b000cf8b190007ed2100ff81fbd800b600151080a9803458c03de0be0ff936857207e358802fcd620108080017cd229017c6b085cabd840b2f60002f9ec04a8d21010807901bf8e98f7d94231e05f0ff91ec005f24790007c31e07f61b7be8850ff0c7b58050ff9358007e3de31e07e49e4bd88a15f93bd88549ac20a6b000ff51bd8401f813ef22003f04fbd840fc0da150358027c01f9ac0b915a4223e951ac01ef09f51ac228b210101c47fc33ec620497f5d944225f3719f652009848a03c88a07d00084a06f60017c358402f8de000b08402c206867c4d8c1617e14f6005f856b0043fe7aca002eaa02c0fc63cd6009f01f869080fee47bcd6117f4ad9a43617e29bc2506d600ff98cf88afdcc60c781fd9ac038867d8c233e09d8c063ed710ffb98009f15a4001f8690067cc44beca11c467d4c0d125f31ff630007e0f20⟩
private def b67 : Box := ⟨(75,⟨[23,31,47,3547,16381,131071],[2],590297891859480809871,70,131072⟩), unpack 155 0xdfd6fc4ccfecab07fa855e6f6402c84017d642005f6b002eb584416c02857edac001f869084f807e5b0022894c219f533044113468a3087fd0c6020505f93400200a9210bab6002fc9600292050d7e6db4322d5ac251d6c205b0807e2d8009a9983fe1298dc233e861028213050c20200100623190040a0b2050348004054a581c19f1532092d842964205f94d6028922010802fac80526802735318ffb895fa38404204a2015f88d54029240110c2090c056cad80a949001353004353080a8841564001f92404be626fe33eaa0099044020900fcb2037115fa98c17e5b5b0824802643080be2c8017e51a400ab21509201d7228013e2ad8403f92d840400ff29279ac00ff4a92fb58817e565901d646b1029a4612ad62007e590803f4b0014f21007eb6b005bf366d149aab630a5b0852c80299ac21469082cb58400bed20289200534840a7b005ab49443f653788069001fe61ef3d824a2d88a16c00469080d215096b02925b11413f6ba005358401f8d215013f6d6002b484057b00b15ec00d96c22c96c207e12c202000f9c67c4afd4c401f8b212859082f82d880b212456b00080171ff53012fe84d4c5ae233e5310c75d4c40c54ca0a69080d60010842c800b2202d84040a0b6101000a984c0aa81c129840b2000be34800bf03fb5b0067cc7fc54c07be33e57e2e7e6fece203fca3ded6018f04f94d600dfa6d5ac0164d20⟩
private def b68 : Box := ⟨(75,⟨[23,47,3547,16381,253951],[2],36893754440306303121,66,253952⟩), unpack 91 0xf7da26a68694b620a5908509f5d006534882c9ac20a13eda101b5801b6b584296401ff5a9ac61a96c213e118f2d842a5840420210100593488296c002101b4807bda593d8c2c9ac20a6b080812118f1ec20b21fefa101de403a92f61036d7b0829a40633e143180fc4900468627699efaa88a4ad8031288414d200109b882019f1d1a988612885f445108ff9b8cfea98827aea2204dd4c200fc690007e1a4019f37d530695fb92f8a98467dcc97c54c2d314301d25d0852c86429ac2146b00e3fe2a640a5b0829a442a4d6201001f82d8404001690822d80c7c173190e19f153088288860aa84044020010016404bfa2bf11ff63112b56b018cf87fc758c405900747610149b6b015f8266fec61055900141012f8afdc554014b21b25f19f3cf536804dfc7a631874afcd540119f198c22ba5ac0524d2002820⟩
private def b69 : Box := ⟨(75,⟨[3547,8191,23311,94207],[2],147576710468502756477,68,94208⟩), unpack 71 0x1d343292e96209f02b62509f06f0a40fc378007e1642a09f16c0252c2152432156c04be31d53305359102ac8803f164200fcb205027c6d0801f9a4250690aa4358406b08084041615f29b5807fc67c97c4d4ca07f965ac404f8ad22007e4bd8001f8d61003f348140ff25f42900fc7b0a401f9ec007fa57420ab21b027cad61007e3480156440ab2150c784f8da12a43fcd60903fcad6025f19f1ff1353095f8ffe8cf98b1883ffa6e2c62d184c6318ff8cfe8b18dc233fa3feca302f834800be0d2001a40020010001f9a403ffa31318019f71363012f8cfbe89b1843ffa6e2c6011ff19f25f73630870b08497dae33e2c600a6690d86fca631ef60076b6012eb60725f2bf13d630a453480b14b0198fe8a288ab18f5b0024800b20⟩
private def b70 : Box := ⟨(76,⟨[23,3547,8191,23311],[2],36029852779258053,56,23312⟩), unpack 84 0xe3fe657e8675e81f96c629dad880bf2ad81425a44512d6154847cd610a0bf6905a877d2da014c691859348c0fc13e23e5b00285fb48863c1df15e44506900bfc941ef7b082fc05f358405f0d6150348009f05f1ac200fecafdac205902857c911f7b087bc13e0be31f7b1063c13e3bd8c50d20143485572358428d6102b482c20f6100f212c86908b23685651b400c780fecafdf421469007f8af94d6c2a13e0d2200fc27c691001f9a442817ed210bf005f6b0817d2358414d200ff146908bf87f87bd42fdb401ef03f09f11f3781413e1fe348403f09f11f358401f85f9ac213e017cd210bf03f06b0817c1ac2a0690829b420220100082c87ca631e3bef6090c781f96c001f918f12584b7a3deb6152c63d6c214b220a590a81fe96b0801f9a422869085f8a3582415f5b6b02c49611bf58974093e633e24beaa32c4b603688cfa98d218f03f358067cc286002c80bd03f3580124834c497d0c2007eb20⟩
private def b71 : Box := ⟨(77,⟨[23,31,47,3547,8191],[2],2251962399698811,52,8192⟩), unpack 139 0x33fa6eb7ea6d18f88cf9a9b84c25f533054900c4310080124019f3218c524802a48052480156400ab20055900b25911495908549024a96014591028cfb580a2484042020240beb621ef254d63b14b61101feba02ac63cd610100a13e55e6d0008003e48c7a684424841242a4a58007e282fd64231e282fdac01417ed220a590a87f831f2d6100fc3484069084f85358063c24f505fbd8013411027c4b008cf87fcd4c2171a980b94b0160bf5b01211f5b01897cdfdc58c6139a9806715300c33ee2c6018f78a688124882a48144ac86d495d0077ab6251c63d6c2d0ff4ad881564404f95641604f95ac200fc6b0801fcb5801564231e709f2b584303f1ac21427eda40a5ead800be1fe625842248411efb5b01cc50481ff174320118f5b0809a440569100fc47c13e6b0807e1a44a06b080d6101080800690ac8b6d0480fc5fc1fe7b0803f0f2300f20501ec201ec202101000790ac85be82457c0dbd800a58457c0ae80d7153180ad80c97da2aa128b6b000d20029200c2b610616b00e69a012f9898fa985c4be3aa61015901cc67d0c61863d6c0192c0192c0730a898736f2af56d0062511832d80196c00c758c16316c0183fd6c01863d6c0398a1fb181a26610c96068ead606b8ff9a98871ad8071ad8063dc35b01c62beb6038cb60⟩
private def b72 : Box := ⟨(78,⟨[23,31,47,3547],[2],274931314821,39,3548⟩), unpack 80 0xe282619f31ff333807e4b087f85f9463d6c07133283d068cf89a19007e258013e2ad8012433607e2d807fdf42a62918f0ff2ad85207e2d8403f164033e6e1530b44caa024ec00ec0252c00e421fe4a5842a486c13e55b0807e2d801c8412c071d432007e4b00258001f96c0e3330007e720072000f92f9e998b4c67cccc1333200802a480042a12c0050441524202114960d38a180925842a4882a482cc5fcab61085f8c796c009e8427c2584c0fc49012f9eba19097c67cdd148709f2584042a04f96c0d0ff4ad8415642a07f8f7cb681a26862027c960168cf9a984a4ac8012c00960125b00258074ccc40e40092007200cf8998412c00e400c40020⟩
private def b73 : Box := ⟨(74,⟨[887,3967,16381,34591,131071],[2],604465604583130547790957,80,131072⟩), unpack 72 0x19f1ff18a98c13e1fe2b586407e1fe31e6b09409f348417c0d6201a4002101ac402101000840403fefa0b191613e31e56b12a4348c01fa5ac2007f6da00a1ff2d61063d43fe5bc02fea9b3581207f6358450d2101a40d1325f3188c33e3a6320c4d6318afc633e6510098c40161088cfb8d4c210b20009c422718cfb18002c610cf83a7301463c11f6b08017da44240bed610593d84491ac01205f7b003ae6508508fb581c198c805f483fdac20348017e29a41a6098c405f94d2002fc53c8017e29a400348006903b4c7c497d8c24be6711ff63080d2019f1325f18c6e33e125f318d203f0ff18f6b00f42611031308c28d200a348033e3fe63ac6001a403d118420348003f0d200cf8992f98c033e3fe6e63e2c61007e3482c6fc13eab60⟩
private def b74 : Box := ⟨(74,⟨[23,47,3967,16381,56767,73727],[],75558605496898968305131,77,73728⟩), unpack 73 0x31e1bf929f6b10f795223ed630c78b57d11208f8c7bd85402fda42500bf7b000d2101a4018f05f9b5d08595d081640b05f1ef24f3584b2cb58c29640056b000d212813e1fed6118f2813eda015f007f223ef64527f0bfb18f067e2c6015fb58b2000fc57ce2c46057b0852047e2c0090ff7b0a8027dec236f1bf1278c3c0fe340003f22426003f7f05804faec584d4063dec36207d0a40f615483d84a908b00007ef20285fd8c790f9f40515f9b1ec002f869088f8b26b082fc5358560be04fb5840690027c17c93cabc7b1011f15e4417e01f83fdac205f013eda00bf0ab7b100d20b05f013e7b0800fcf20b05fc57910bf81feb2da105f80fc6b100d20010c837f66d00bf80bf3643efe205f856b1008005f0d6101002fc2dbd8a40be35ec4507790140f20017c4bd84057b08007ef610027dec203484a0790057c47e40fc63efe0⟩
private def b75 : Box := ⟨(73,⟨[47,3967,16381,56767,94207,131071],[2],4951785591325378036860822603,93,131072⟩), unpack 78 0x23761203fc01fcbd8803f4d9ec004f857b0c807eb3d85201f9b401413ed2100fc1e44503c8447ca48afbe81640f2117f2936f6108f8597b0817e15f42017c3e8403c80aff467c137318ffe8992f95f9cc6e33e57e23fe4be731b8c67c97f4e6431a2733017d604fbe84003f790585f853d82c2fc29ec1617e0a8b002fc29e400bf0a790014f2000f2000f200b8ff95fe8cfb991c0cf89b99817e0af62017e43e88b28f6000f20017c1ec2017d27d00c788f8597b0ac2fc2bd84905f0f610a1ec3206cf6019a17320c7847c597b00c7847c2cc58011f165ec019a2ea008f8597900c788f82cc58023e165e40503c80a07900633e4befae6100f20184388403c8097c7ff44cafce61725f1ffd37f12bf73092f88cfe99ef8ffb988524f20141e41a4be33e2657e63ee6025f7d31f37f0b988afc7fcdcc7c2ea2d25f19f095f9b988e3ffa4be2c611ff18cfb8b184069015fb8ffe992f8b98403c803ffa266300cf8ff8995f98fbb985a33e264bec6012fbe82e611ff31f25f3737f17301f446c60⟩
private def b76 : Box := ⟨(75,⟨[23,47,3967,16381,56767],[2],9223587687985279677,64,56768⟩), unpack 104 0x97c57e63fea6800fb433e2a651413eb2118fb2827dac250691029a40a26dac248ade069854c6b2a5ac22a6dac014b2101a4255a5ac2056b0851a44021010028fa025f1ff711b18808c22d188c2207a2c68053485215a44483fd5b40481feafa0905690941ac29159ac00e2c649056b04815ec0056b0015a4005690015a4002bc800ad2002b48006900098404be33e663e6fe2c6131f25f19f337f163000fc156432595ac05857e5ac0a31e1bfb5b11578f7da574249564231eb54b58828d2026d4d610a34800ad220dfc83fd5ac23de15f504fdbd89203fb18f3d88507fc9ec0a90dfd8c7bd8404004fda8f62007f23d8800fd2f61015ec2a247b000d20900fec63cf6128969082f81ac203482487cabec2beaf6002c88916c02be907f9ac01ff08cfa98c97cdff557c5d94809fb52d8037eb29ec2a15f4ad162580fe463c7bdec24857d6dec01ef04f8c7a91610b3631e8b085f8b2a2c402002f890cfc5840544801fe91ac0233e339cc617d331802e33e6398450ff49ec0524790124b0031e93580f7c7fc4be233ec6310f8c7a4d60241feb60063c37f27b0016400920⟩
private def b77 : Box := ⟨(76,⟨[23,47,887,3967,16381],[2],144121096398311397,58,16382⟩), unpack 110 0x6fe23fea6c36ba195a143182ac807fc67dc2a6305590a54590852c800944238d4cc5caad82c595b01a33e6aa273454c5362ad826c2b58015641a18a98c156400ab2002b480156400ab2025fd331f153081640152400922007e921950ff1640b604fad8003e15f1ef94f000ff95b01a2866013eab6102b4880bf51bf3586c63c09f05f6b096457cb61b1457d6c25027d6442827d642003f6b080805027dac003484b223e2feba0013e96068d0c6711ff353107fcc50c20904322a4807fccdfc67c54c2059002ac86415ac009601ff25f39a98c1fe2ad800ad2190df8abc3fd5f400ff027d6c0252c003fe56c003f1df2cb6202c887bc23e95d0017e2b486c87c17e15f57b0016420bfa4d6002ff66b100d220b96b087f8c7877d2af62242bd802bea0bfb3d809fc0afdcbd800690808fc9ec012f8ff9a99493c15fb5f084ad8457c93c7bc96d001ff35310164237f625ac205690c857c2bd80c7c0cf8b184172f6002c840be0afdb58012f8ff9b18406900164120f78c7ad840b211431f6d60145fcba00dfc47fd4c417e0c797400c7cc67d8c2059005f831e5b007be6fe23fec6101a40020⟩
private def b78 : Box := ⟨(77,⟨[23,47,887,4463,8191],[],9008370710977007,54,8192⟩), unpack 97 0x11f2ac8c93f46d3441956460ab2204fdeaad8063c13f633ead6100fd2690803f1ac249f203f0c7b682457c7bc6d6c63dea1fe31e96d1941a440348831e91ac2b28f79ac24893d4f6104abe84041251279b40900fcd61143484ab1b42146b02447c57d4d62142fc3fcd600bf288f8d6008f8afaa5ac402f84f8d200bf08f8ad2017f09fb2ac880be13e2d8817c62c800b2005f94b63181f8b20017c27cb6205f0cbe00607eb600bf02f8b6102f8cb20285908a13f6b61047c0fe56c2027d56c20be0b60b1bf24f32b5814b4b081f849100fd2921958f7aad8447c95591017e45b0852c8017e52d8405f16c204b20b03f127cad803feab5b1585fe4b620b2b639063d4d61292b602d4b610a9e00559013fa82fecda291bf16cf64287f87be5b42481fadac007fa54f24928afd957b680b03f18f13fbf84287fc8afbe840ad602c0fc63c33ef6112a6b080d2192849ed612d8b610a590013e3dea1ff7b0803f1ac20a6b0143fc96b0ae40fc31ed60287f927b0803f0f210c783fd20befa11434802bea95b0064b081490ac15b0067d56b610c96102921162b60⟩
private def b79 : Box := ⟨(79,⟨[23,31,47,887],[2],68752206441,37,888⟩), unpack 90 0x57eabee286700f80fc0be6ffa63e28636b8a19ca3b083b0839087fa49601ff1998da3310cfb4cc25934009600cf899881d8012c00e4019984133082580714310263e863055b001430484b002ad80e62863049002ad8031430024800b2025f37129a40fe752584325840a484056c063e33e2686315fe8a1843aad8012403a96c019f314308ea5b007fcc4a63364ad60067cc54c00590016400569007fcdc54c0059018fe8998467cc7fcccad133182488124214b2150ff18f23f930f6d0120ff5b003109ae86004108248053b00a4b03467ccc217e1d801d8017c248813e05f1c8405f390d863cf4251c85644908a4908080042090422bf1d4308310097d3fcc54c42374308268213df09a2804be9fe62aa0⟩
private def b80 : Box := ⟨(73,⟨[37,991,2161,8191,16777183,67108351],[2,1],5070602520066857613446447690679,103,67108352⟩), unpack 81 0x719fd11b1a867c5a6a67d1114813208b5cc5311cc53081288009440090401104433fa24be6feae008820108231492068994c6020145900a2c801240310c0e0954630a6304510811840a0b21283fc6b0013e2e80614c4a0b21283fc6b0013e2e82416c004a63384aa20298a418f2f800b60905b01c255081640059034e2a6319f1c55446e6a985216c1ae119f531184b0016c1a30aa8067c623fea6204900164033e38a98df41530816403fe33e715508164005106982a6102c8097f4e2a6102c80c5a531016c202101a402924013715fb1885164004a610253005cc33ec6214590012984094c033ee37f15500dc4a6009b9440131440173d53005cf4c60⟩
private def b81 : Box := ⟨(74,⟨[37,991,2161,8191,131071,524287,18874367],[1],649037136538515612939296118420513,110,18874368⟩), unpack 130 0x21f95fe8c7c5cce02019f3dfd13b19863e6257eec680663e2c6701000800d4c20ab2002b48004002010590015a42143c800ad2148b67b0015a42143c8404007e496c20a69080800690828f20125b0057e2d373080af2037f09ac6802b484057b0018f1ef96d0016c20590941a400358012d6004b58027c16c00358004002001000804e633e6318467f4cafd94a0590829ac017eb0d6035c4c6201ac003580069000d202bf31398fb2900b60053580069000d200100cf897cf7ce2e673149fd25f19f6328cf984ec6c01a40a069004da3fec64503580040633e27530008020c245036b0008041a8800400569080af2002b48405790082d8420d6001ac023e12d6004b5800b600cf984eea04a8b603892f9a98831ff1530e833e2a6019f2bf11ff355025434812a1a403d2bf4ff0b9a4516f6190378050d2005c7fcc620a5900a1a40286900a1a40286900a0f20143480a07902415ec0034806058400348006900ff897dcdfc58c63a33e2bf36728a2c80516400994c414b20145900a1a40286900164005900cf95fba1fb45ccc02bd800400203e88d8c002001000af20⟩
private def b82 : Box := ⟨(75,⟨[37,991,2161,8191,131071,524287],[2,1],309485040152426861067905751,89,524288⟩), unpack 97 0x349f25f10cfb2a4046900fd6c5252580288f9ac203480e135309c26a605059021f92f895f867d9520ca62013e5b0016c0e26df355389f4d4ce33e3ae8609b2a5842a48023308390017c2c800be24800be24800be2481cc430024301c4530027530184860045303984a6502530c82d804c431024801240090c03094c01894c001fd1ff119f7532046ea61048600b9a1806e28600b8d440e3129840400e867d8c0d0867d8c071d29806fe33e57e2a65041015f8497dd548059002480220841240020d12f8cf8aa8c625f1532016c1a33e24508c43102484040912c05916c03fe219f35510a2d8033ed1530046530824300468203398f8a98d22ad80a24802343001753000fc612a8800fd6c3201f97406172984042092043f310cfab84f7cafc4eae018f8467dd8c4605442e64be253018f82e6c6101510688cf994c233fa2653024f88cf98c7d8c24be3fe257eea60⟩
private def b83 : Box := ⟨(72,⟨[37,2161,131071,2029567,2096893,18874367],[1],649037126119845021347991547076349,110,18874368⟩), unpack 99 0x7fdc2c651d719f2a8c17c164205690016c005900c7c97c4afdd8c8026c29031e56b0892b480165ac205901a3163380c7ab588495ac40200596d0808016db400b2d6202b4800405256401847fd8c64be87e31570815ac00597b0015a400c54c40569002ac800b2f200596900319f532052c84297405496c05256400c67d4c07194482924014b2002c800b200559000d2001000d2001a4005900080cdfcafdcc7c58c6e325f131f6340080c7c56fc33e7aea8107bc97d000af60319f07733828f20281ec05097b0141a40d0373106d76308080040370c61010008074319f632008037298404002001a40a0979000af600ff89bf9d9420200106803f96f0015a41a611ff31f6319b8754c2a0b2001a40020d18cf8a9840b20010015a40506b0141a40257fa31f363200d200100080040020⟩
private def b84 : Box := ⟨(75,⟨[37,991,2161,131071,1048447],[2,1],75557943179904943753641,77,1048448⟩), unpack 128 0x263e67574861511808407fcad80156c2a0b200559008c8250882130ba18026410b8cf89a280f45d1421b8a98cc1288c63fe233ea61095b08955b009833ea62095b082ac80516400590026511183aa6202c8004002070994420207119f3430388ff9ea980104631208c1040110443ae4310084040512c002030904209201890c6059095726b000844218003f2581cf486030ff892fa9987be2633ea651ff04d4c6021010003f490801fad803fe09b18003ee57e33e26a6331d74310468a201081440020313a28412403d0a98b42353081640020086a210101b450c23fe64be28a04ff61f1319f550075d142284fa580f467dca651190c402f92c0e27a8600b8d4c402fc96c031e05fb4b58026e53080bf2348026288405f164010d44202f92d20316a184040d19f129800a20125f71aa9c46411003f49002480264301be8a673110c202f92401314c202f869004c862017c920017c5903982aa1017c5900dc550864300dc860d372180c4410014407d14300cf8b8d4c06714311b850c2092001004c8613090c04be93e2355139890c008a2008820⟩
private def b85 : Box := ⟨(76,⟨[37,991,2161,8191,131071],[2,1],590296994112817714473,70,131072⟩), unpack 104 0x3867c2a6c00faafe98554631f16a98c042b364b007fdc50c4292c01524020d4462e64308248067c47fcd14002002c8012407a0a98ccd1532024801564005f124005f0b2001001641a33e1298b467dc2a64028230431808012c0612c009200c8650482401000804248031298012c0096004b0184b035c67c54c4a0b21003f590800fdb4020a22285b014490480fc5b03e8ff92f8a980f424bea6102f8590695f84a63481f9342a12c2022010008019446d08cfa98c54ad82c31e51ef6b0964b6b1063ca5d082ad81252d84592d80fa2530824100080040e61444092002c8097cafc231935c67c2612018cfb18d404f9ac431f601fad84b22c81600fcf6100f214856b000da1010941a4006a602827cb20013e34800a790007e95d0007e2d83497c231840b2019f11a18007ee23d530807e490388d1401104271218067c464bea6104820⟩
private def b86 : Box := ⟨(74,⟨[37,991,2161,524221,524287],[2,1],151116030388963799738811,78,524288⟩), unpack 87 0x63fe219f555898532008052480a164029241a612988f5c2a6239854c2a0b2002c801564030944829242a12c057e233ed5318a4900a2c8051640092002c80afdc4c6326b88cf8d8ca50b2101048c796c77dbc0928d6039e858c248579000af20145900a2c800b2004d0404bee23554087aa62505900164067d453389ea18403f248067cc286011ba188c14310c2861010824800a180054c41854c2236a984296c0670aa8023430e88cf9a280c4410188820d312184fa28a2048200882201008490098ffe94cc110c229240622184040d19f129840b2038e94c2059004288021440e23450044300441004c510688ca61049018cfb8a18426e86004821028201ff1d32a8462430046860⟩
private def b87 : Box := ⟨(76,⟨[37,991,2161,262111],[2,1],144116026772317623,58,262112⟩), unpack 116 0xaff448681ff0995fa9986e1532054900ff815320b886104b002bf1531001fad80124002002c8004002031d721fb2980404be57e058ca3ae19f55182f82c800b6002d8033e1ef8b291458dfb584a07fae800ad6101080800b2002c80040034800ad200596b0144b480a1640059002f82c8000fc63db4002002820047fd1480504260a0842a481c0a989c135311495d0699c54c2e62430016400be124000fed6c07bfa2432807f4243182f8490005f2d840fc2580040050440be124000beb6030504019f71298804002019f1ff1329a34c257ea6505f05909495b01205fb6b1015ac014b21505908084196c0292c02e1a98847a86201f892001f892030b54c2059039890c0338a98c17c164205901202fb5840ad2010ca21710d4c063fee25308cf89b95c202f924025fd71318c97d0fdc67c2ca301a402e3fe33e6a6101f859034c7c4cc6101000800944013743012f8cf89954433e61d5300c5d040308cfa980264100cf848620490003f2c807343082480c141007fc67c4a60⟩
private def b88 : Box := ⟨(77,⟨[37,991,2161,8191],[2,1],4503643018767063,53,8192⟩), unpack 126 0x3497c486a00f8cf8990ce13a0905390144900a7201492002c84156c0021149200151281640059001644020055b0067f44a6230867d4c809ba9981728886143100840401854c00590282c84040a12d6101002ad80156c0050c0152401524014b201c4a2104900cfe84a60010024b0024b00233e8254817cb6103f0920482f924213e53d012feb894cab905f2d88156c029242a12420210c961029e10102e40beb61055900ff988a64145900868210c50c209042020025110549007fdc4a60149201459002410007e490005f49000fc7a2531e95f8c4c65283486447d43580a027cf61b0c7807e7b0a402f8c7be840fc0d60484ba0372bf19f1318dc497f433ec63d313a885cda2a2102c80902fac8067dc47ff4ca019f131ffd5302405f590695f8c4dfd94008b200413e6b00c486310ca6428590c88fa8b602813e6b0d803f3585202f9ac207e0b2102c81214b03e84c7d543a6129875c4860049200427cb60731ff12a947a25310a2c805027da404be62e55188fa44b602443fcd602452403119f753108fa44b6024423ed60d31729816fcc497dcce00cf890c0d12180e33e2860⟩
private def b89 : Box := ⟨(76,⟨[37,47,991,2207,8191,73727],[],590299182061898386507,70,73728⟩), unpack 102 0x14f9887f8da605f817cb6109f51240581f8d6370590842d8804492a58015640021010017eab6d0d82b5847be42b58404201690282c8a4755b0da92b6000bf2b212859003617eb61b0bfa417dac4908fa9b452017cd6128348002fa5ac2056b080d2002fca6b0c80be3581418f09f1ec833ea49ac2a33f62ff26b0861a4402202b481425ac0052d6102b485618f2b6802c0fcf62558bfc8f63017ea18f7d15805f4bd8002fa6dec007e069103fca17e6b0c805f3584a0d2150358007e488fb780488fa9ec201e42580bf2f61122bc86428f6128348011f482f9ec213e08f95b4017e00fcd629b18f1df05f358c50d23509690d82b585631e2b680017cd212896b0005f1a42017d6da009f28b22b15f285fad86542c88a16c205904a85b08164003f488fad840ff50bf5b0a82c85416405911f1ac2034852a1a440209286d080d611856b0017c5fc17e6b084f94590805f2c86542c86542d840b20b063c0fc7b0a477ec17c7b084f82fea6b080fc04fb48409f02f9ac2a12d60064b600463c27cd60⟩
private def b90 : Box := ⟨(74,⟨[37,991,131071,207457,262111],[2],604464729529216220194707,80,262112⟩), unpack 110 0x67c7ff44aa525f119f15463ae6551c803fb6b1016c0512d61b056b0a42b584517c0e314508c486130904209202827cb2001038ff98a6102f85903988aa402c80104a110486d7430825804e43082585424840b201096001002484a2480dc28232c924429340152425124215342020480fd2417201fac814248004033e263fe53138cf8ff894c4059001640020007e920d130c6609b8afd8cb60ad2102b488040020013e56d05813e5690a6c0fcba0b013e5790a463ec0fcda0d1894c050f78afcb58062289c214466d3a9840b6011ca6102d840b212834800400ff481fae801fea09f5b0942c80f5c67c54ca900fd64228b6102d840ba01ff137298d449ac520ad62283580a0d60053584069013607eb6019f1ffd13530b467c4d5417200fda40007eb20003f5900a2c8011a884007ed2001a4057e7a263e63198ffe88cf98ca0bf18f5b358023e54b4802a5a40319f1d31840bf0af20015e40286900a1a40007eb201ff719f118c20348004f82fac800b20⟩
private def b91 : Box := ⟨(75,⟨[37,991,8191,131071,207457],[2],18889594864671112847667,75,207458⟩), unpack 94 0x12f8ff8994cc01f057c427cda2027c0be6b1003f4b4800fc09f2d8063c0ff01f8f7be89201fadec52143fc63dec20a97b200d20015ec0a097b00080027caf211207eb7b08c7803f96f0003f25ec32287f87bdec01ff132a8c7fc33e1329001f8d2114348417e45b584495ac2141fed605827c0bed621413e6d0003f1a407bee63e616528818481b88ffb18e401fdb584a25ac3618f15ac2506908ab5d04801fdbd84a12f6118f02bd85250f6105b6b0825ac20569080af200dc47fd8c02730cfb18a403f1a41200fd6f6001038e8cf8c602407e6b08a1a40230cfa98846751199f454c9a23298c06900a2d86452e81f4c2a611b854c17200fdac0900fd640900fd6401d73530800fda4003481c1288467dcafc497d4c033e3098c2086109b8cfe92f98c237d19f31834c2318400fd640e3fe62bf1651803f1ac0261442e11443ae233e5306984630003f2c800ff10bf5b0092f8ff8cc632857c27cd60280bf690d942be17ed60d31f25f1ff1318497cc67f44c621413e69068ff8b9a98000fd64004b20⟩
private def b92 : Box := ⟨(73,⟨[37,47,991,2207,131071,524221,524287],[2],316913922716220206452542671703,99,524288⟩), unpack 135 0x93e7be4be33e26fe732942bf617e7b1eac13ead6108348450d202c13ea7b10079080af61010a813e3580480fcf61051e420be907b0850fe0b0c7827c17dac45027cd6105f03484017ed61002fb484005f7b01203f358428d210100cf8ffe9898c233fae26630b5cc4c602bf1ff19f711b99347fdc4c732804fa9ec02e33e64be3fec630ff8b8cfeb18cda176321887fceca4283582e417c3582e417c1ec0905f0d60905f0690017c1a4005f03c834319f763100d2001000d2019f1e88ffb18803f0d2005c61080d2001f83480e33e6139883fe7a24be7308cf897cf453fddc03fe63ee33e627301c67cc4730800fda40007e690004fa9e40e4be33fa26c6118ffeb8b1804be33fa6273068ff8cfb898c8371184a02f827cda03d172989c97c47fc67d4c627a75328833e6aa55059000d2005f0590817d65f039b454c610a22055b10080317420210100a2c802144402302f85b0008405f0d600100a56b600101c15308315308081521fe5d0803f2c883fc18f55d08164401fa564001fa4d6002c845aad88496c52296c450b2028348015642056b05925b082ac84915ac005f9164005f90d2002f85900cf987ff54c4a0b2002c800b2019f171a985a315308128840b2019f73118c43ffa624be630e9c461080d20003f59034dc4c60003f590017c09f348060a8847fcf5c54c04be33fae263018f92fb8867cdcc8027d479001376109c67f44d8c00a690097c67cc74e60⟩
private def b93 : Box := ⟨(75,⟨[37,47,991,2207,131071,262111],[2],302233821608025129566979,79,262112⟩), unpack 153 0x7be6fe57fa263384fe49e2bee6defa301ff20bed2201a42056b080814079080af6101002bf607e3d92c03f0f784fa2c56a0afa5161b5013e37ef60281fe4c581c09f5358004fa8f6203f0348417c0d215035854027da40007e3d8403c8490af6118f2809f7b080d20b027c17cd6209f503fd6c217e07e16c205f0b20007e35840690015fb03f22c833f604fa8c7bd84607f95ec0b027d431f16302562420162c43de6de0b7c93d62c002bc800fd207f9ec217e1fe50f61501ec2a009f7901201fae2c2144c4849058b18058b0855e10f8b3600100c794262c201e41631e04f82f8f7bd8ca07fa5ec217e057b004fad82bed6111f03f48da102f84f86b0803f1a40900fd6f6118fb506fe5ec003fe417c3df16109f007e0ff7b080fc04f9ec20be09f1ef063df40003f6910b03f348463c0ff905f3d8801fa4f6200f212927897d080d2001082f825ec013f601f9ac203f90d210bf07fa8d61905f06b0808141bf18f09f3d8038a8887fdae2a61d70998c8620c24d0ffb8cf9b190236b1964a1bc2516da1011015a4001e4125b07bdfc218f296f610110079082c3162010014890120b12019f075d8c6950d60143580afc67c7fc75d940286900a1a405013ed20503480040119f7d3188473318c042146b0482f83582417c0f6001a41a624be33e65080d200102c09f56d01cc1631062308744be623fec6019f31f732bf16301cc26300ffb5cc58c433e7313188027d5a4019f398b1800ad20057ec2fd6c2059080ff905f6b0809f53584481f9ac20a1fed2043f2bf133df319003e10f8f78bfbb580094402bf1ffd131804c7cafc7fcd0fcea4486fc447cdfdf44292d20142bf617ef601ff1d73318063e4be3ffa273092f867f4c4e62029e4033e3fe7316303897c7fc4c6125f119fd3318805f0d2019f1ff173530043e3de2feed60⟩
private def b94 : Box := ⟨(77,⟨[37,47,991,2207,8191],[2],72058982985298269,57,8192⟩), unpack 158 0x19f55f3df11ff5350c78d85fa58463ed20beb624aad6c05256c001f3817c57d64607f82f96c6017d2c002fc96c2021010580bf231ed622af063cad6102c8404402001004fa85b0808012485405fad866c05f5b0942d840b209087f8d62484b602813e6b0d803f3585202f9ac213e516c0d24f1df75b18217e9620104805f5b003de2feeb622417cb2310921010052e8544ad8142488040092018f2417cd643059080800691284b58050d605059100824a2d8028d61001fb4824231e23e6b1a436b6048463c47dac023f2117f5b00c7bc3fcb6215f1ef581f9ac52507918595ec001f83c84516fa1031e96d0816420569005fa8b3c840be26dec20597b080af21b503ded61485d08a2d8143fc63e46d107f80fe4ba200fc590a82d854164003f04f974201f8b61505b00c7827ed493db42b03f91b42284f8d60063c27cb61003f590831f607e6b09720be6b084f8a59080fc2d8403f16c0308fa58857c3617eb6118f0ff2417dac401f86918a1a420bf207f9ac2007e6b0141a420be12d6101a402869085f8a358013e29b4202105f907f8d6050c788fa5810fc67cdfc7fcc58d003f02f8b7f4abc6fdcf6202348542c2fde436a0df8c785fbd82443e23de1fe458d215f1b3d81221f11ef0ff46805fe443e21fe7d0087cc7bc3fcd600ff88cfba984c3fe233eec61283480318f11f5b00cfa1fe9bf8ff89dc418f2df2af1bf73d803de5bfa55e47eef60073480633ee86325f39a18ca0ff2e8400fd64400fcb21900be6b100d2028590a82c840b205013e6b00628220c50c223fe32984a05fac8043fe6530942c8031410887fcca612859015c57cb6018cfba3806fe3fee6a6549b793f8ff9ac0507f96c0119f7430024806fe3fee6a600ff89fc67cd60⟩
private def b95 : Box := ⟨(78,⟨[37,47,991,2207],[2],8797336465059,44,2208⟩), unpack 79 0xe19f1432b92f8cf8a2a85164405f0b205092014962010052c80b34b0a925d1142c8164490124b01276019f698a99c220935c28a11310c4020905f2d741a257e35308cfb985542059001f827c96000fc9200afaccd62027cab21007e358141fe91ec4b04f94f61007e1bf97b0808017c63c13e368401f8d2007fa4b60389a1844c7dc6ae109f18f07faad8401f964402105f05b002f82c8417e42d801fe94b01e847fc97d8c61fea0d2207fa8afc9ac017e1fea2be5b02c6fc31e6de00b8c67d8c00cb2009988ca2680266613050c25124060a08412400f7e96c009201b998003ea124451d844391c876004f8ec2a1c854258022581d44b09969610c92c243e192e8024be6e01ff39a18823900cf8c50c230b20⟩
private def b96 : Box := ⟨(75,⟨[23,47,991,8191,10651,524287],[1],37778971144902859733847,76,524288⟩), unpack 99 0x7fcafc0b1a0dfd57c1d634008017c4ad803fe87e37f163280ac81416432a25801208404002b2003dfa07ed602bfd37f18f8b191c465308a2c8006d2008ff867cd94848b60304a6108590008005640059000800544202013714c002006fe62c6901002fd92b601082037f68c7c58ce63ae5308a49000da421fe296c203f0b2200fc5b0851a4001f86b034dfc33e2c690486014590016420ff2a58413e258403f248401f96c03fed0a9880fc2480732990040020119f1a1882e43080840944002a211c2a600ff8c67d4c020a210a52c002b200159000800402621800b2001018cf92f8554002b6025f3454c2020106a6000b480040530da102d81a0a99097f4afc2a62285b01c7fc97c54c202014960055b00433e6a63010884100a4900a2c80dfcf4abe2c630f798afd5ac0298d202b92d200990420924027164070ad20⟩
private def b97 : Box := ⟨(76,⟨[23,47,991,8191,10651],[1],72057806401651881,57,10652⟩), unpack 94 0x1892fa9a867c5a86000f808b4c48a1010084100c0be5b1022c8142484040022188b200b9a188614520084124002204900084124259164011a685524b09449019c50c221a1892a4b004686018924017e25ad8811642007eb217512c32525800be6d5b10248031e275b018ff82a630c56b0092fe8d54aed0a990a1ad80a1642a9174004b6013d72984a1640d13a994027d744021010284908080121841208b4c7530801fac8004013e0a6800974008b600292102961010808032ac802e686071d1a98020bf3df1ef6d08e2b58c156c031e09dac008ed61005f5b0a82e834c7c15324aead6c25196429096c02e3431b84d04462743105cd0c409200100080e268a019f11a384ca760351c83447fceaa01ff31f054c0017cb20⟩
private def b98 : Box := ⟨(78,⟨[23,47,991,2663],[1],2199504692883,42,2664⟩), unpack 149 0x37f1d4332479b7a9f9dfaae84abc63c3be2b630c7a8ef85faf85405f9ac800be692082d8404205900a1ac0286900084a047db40ea16c23516405057c2fdb42286901423e17e6d0063c77c2fd3401ef929a44a2bf695b1483fd46b19413e358c50d2105f009f6b0800fdac0480fcda02407e6b01427c11f6b11207e0ff6b01607e17e6b01413e3584901f87fb5800ff955b0813ea5b0803f2c8063cb7ec47e0be3def6248afa847dac2287f82fdac22c27c17dac2007e6b0246fd447c7b1121fea6b00a1fe0bf1ef7b0850ff0bf30f7f0033e286418f152c00e400c40092025f0ff8cf8a99803fa57e6fe2ea6871ea29404201fca4842a4854258052485405fad8520ff05f5b0852c804c75321c46a630bf28b601457c17ed6033854c200beb20285901405fb480a164033a1840400202477c47d74200beb21481f9240e2144811b8cfb194c58bfb58026dac01223ed60123be23ed6025f4ff37f09eb98403c80c1640059001640319f143182e33ea633023eb6002c800b203092004900c7fc97cc7c58ca03481c18f0b5800690016402c2d6001000ac800416649ed5b1022c849118f3581664b002480e3fe686002c800447131188c824b15f354b102485413e49002490057dd4b6111f1956c202001f992c2a09f24841240e3a6860010a8490185d0c409202859038cf9998142484124200beb2207f882fc63dac849f207ee368003f164001f8691015a4028cd2111f18f299ac009fd02fdb585413e2d84044504f96c00bf216c01bf1ff17f05f5d00afc97c51420920⟩
private def b99 : Box := ⟨(71,⟨[37,6143,7927,8191,17293,524287,4194271],[2],1298074368958554818749470369478191,111,4194272⟩), unpack 97 0x867daeea69056b00cf8611ff73280448097cc13b98da21b184069068cf886c60043080aff421ff19f73184d319f733a42b584c15b4212e5bc202058b2da11459007fc13b990b2cb585492e8070a9804618c00a6901278b1bd88a0d20015bf84156c01ff10d8c20cf817308915ec21497b010fc38ec288302e615243d8063c49e58e2c0710d8c019f313b188c23b18828d200a34834625300cfe984ee621ffd711b180e62318097f4219f37f7308cfeb8457eea10c46103461630280c7dcc58c0958b0812b162015e440200b162c001e403de172b1a228112259497b00f7831e93d840a79085027d16058518f98b11229f4217e05791017c1a400bf02c580916b1610a5bd8012b716102a62c204ac58403c80138dcc63fe0c2e63d72bf0897dcc4a92cf6202b4866ca5b0942d82c25ac20569082827dfc0310c2058597b0922b68063c255ec033e098e6102cbd8012af200e3173195f92f8c2731031e95b7b004adbc802e55e4009579002e33984254f20⟩
private def b100 : Box := ⟨(74,⟨[37,6143,7927,8191,17293],[2],590301650822777007183,70,17294⟩), unpack 97 0xcfb8c54d00be0b6013061468cfb98f8cea400f943fc3df249ef602896901bfeb92f8cea001fda4d6124f09f50c78f7b58a412fab58ca59ac212ad611696b0808404050b20283484516c0b0ad621566b0ad92b6018f58ada001fda4d60b03f24d610bf92ad61505facd610a590863d2b6d6001f8348428d2001f8348428d203df130cfbb28802c23338867d8c4027d5640027d479038aff42ca102f834800400161168ff8cf9c58c203480069004c763001289814d222ca6d0007908495ec21257f06b8467d4c80861300d2118f16cd632809f6910a2e805fd201fb684069080be25e412143fdac250b204856b09201fb584013ed615059095235800690847c2b581218f2b680ab1b41a621ff76309c467c6ce1010062761004f8a590052c80156400261287fa8abe47bdb40524d602896b0141a4033e6e1d630052c80296400ab200f79acde0719f3098c8908d20283481221a40908d20045900164010b20⟩
private def b101 : Box := ⟨(72,⟨[37,7927,8647,49141,262111],[2],75558079606443681582639,77,262112⟩), unpack 93 0xd1715fa994c475321e92f8a6537114c6a9057dac2003f690893c9b6d1125590801fac80165ac215f166f6100fc3480416403114c005f0b20911f156c03d2280124028b2019f10d4c2633fa1530942c8011641a4be21b194f44c7c6339b8833ec687d10d8ca1fe24d60309ac620853100be2d8005f16400348028d60b02f92d61285b004c5102a40c7bd8405790826dec20597b0887c1662c061144a12ba000be5b03898a6202f85b09431e13eba1010017c2c840b220ff0ab6002b482405f2c8005f16402069000be1a4002f86900c476308080069002fd417f6b0816400bf0ad61017c18f6b0816c01732988132986405f1a4002f86900a2c80624be31840579000af200a3480c7cc67c163112235804c7cf4630942c81624b581215b580352c885fc5b5b0940bf5908efa92b611492148961149210a59008f852b6105f86d74002fc96c0a0b20⟩
private def b102 : Box := ⟨(74,⟨[37,7927,8191,8647,24571],[2],1180623522765092352129,71,24572⟩), unpack 89 0x7fc75c67d4cc233e6299c03e0bfb11ac23de05f90f62482bc885079080af6095857d000af220108165e41216af6005f88b61b02f86b12423584a0d600435804f42bf63287fa85f8c78d6190ff2af05f18f36841a9ac623e14d611ef17f0ad611df592dac228b2159463d6c24ad6c214b2103fcb2d6006a6d085f82b58400bed2017f0d47bdb4050bfb1ac050bfb1ac3202fd9ac253c9ac20a69082fc53682e463c46d0198f8e8afd8c257e26e25f63095f8ff89867d8c004b2002c8009640b1ef11b421fe518f31ec409f1df5b127be8813e0be047dec2020027c162c602000fc18f05fc5807bc03f0c782fe2c201ef0ff7b08b1ef521f7b1815a4012ad600918f57b0814f2118f0ff057d0487f831e24584a13eb116150f784f91fd9161007e2ff2458407f85f8b162000bf120003f262c0b096c22be91ef7378428d2204f96cda100fc93d81413e59ec2b01fa4fa00cf9cf58c61ffd25f376319561ec0558d600cfb8ff89b185c33e63fe1730828f2024e3d80069018ff8e8cfab84069000d20⟩
private def b103 : Box := ⟨(76,⟨[37,23,47,6143,7927,8191],[2],36900253544175212211,66,8192⟩), unpack 96 0xd16130cfb92f898fa995a31532029a4231e494f61063d567b0052c86429ac2034804e31ff63187fa863e4d602ad2d602834800b2000f80fc30d600c5b0187c67f4c58cc0590d82d842fc16c213e0be0d21501e4417e5a8f610a1ec402000f20287f8c7c8f61027ed47b0807f23bd840179030f93fdc557d8cc19f68ffa99067c7d53202fc1ac411f05f0d60017c1e4261e1fe17e0be06fe2c209f05f702bf16129f01f8ef893c13f16100f210bf17f11f14f60386a6219f25f331f3df1651005f0f2118f04f817c458403f1ad1610bf02a2403a3fe61cc41fea2be0bf1ec0503c800bf0d60505908afa88f86b03437630817e0f60063c56f012f867daaa090c78b6019f25f68ffa98c0a2301a4205f83d8023e17401ffd38cfb180b0d6002d816fc87e2abe33eca5055b005a9ec0056b00dfc4bee57ec6201ac005b0485b580156c005b7b0015ac015fb8a9840ad6025f0ff98a98406900164001e407096c03df0ffe8b18c19f2bf3530833e57e6a60346a6118fe92f9a98063eb7fa62c6202c8003c800d44006a20⟩
private def b104 : Box := ⟨(71,⟨[37,991,16381,17293,49141,131071],[2],154743482330069416562434473,88,131072⟩), unpack 71 0x15f898f8cc640af85f807e7b0d80fcc7bc63c8b2013e5063e2c224f01f83df31a12c4ac584057b00dfa857d72f6200f21015e42206904807e1ec4503d88037b0280f21049ec0503d8540790807b0831e3cbf80a044842fc5fcb522c205f94458805f94abc93e3c23de08f849eb16111f5091ef8b082fd41ec002f84c5843de05f093c63e3403df221f118fb458447ca0c7ca2420bf18f2d516214262c60162c200e34031e02c584a1631f162025ec202bd8402c581416f61015e4402bd8402c48002c5802878d0092863e2c40a4c58ac058b00058b00f78a262c2b02c580dfc97dcafc273202be17e03f3d840ff05f05f9ec21fe01f99ac203f069085f8bf8dfad5b4202f82fcd610b66b084f81b420348403f48f6028af85f823ef6018f51bf027cf602bf19f11ff37f33a8809f05f0f200c5cc211ff7d1325f630017e01fb48005f0d20⟩
private def b105 : Box := ⟨(78,⟨[37,23,47,991,6143],[2],563192964119493,50,6144⟩), unpack 71 0x31bf8ba990263ee6a6300f82e8610682107fcd0c21ff19f1430816c009240118fb9b190afc7fc4ea630ffb8d4c63fe331f15518164424ba00935800a247169a89417c0d2150bf18fb1ac005f02fd642a069095726b0972a6d080d2001f847c09f3581ccdfda2c6101a4003484903fcf60582feba00cfb87ff58c003581416c231ea17420591017c2c803fc2fc6fc358019f1a98497da153080d600cfb8d4c4a0b21065b1012d880964402fad6c0a0bf0d619017c6b0946358404011f0cd61515f11f1bf1b40b096c2584d6015fe8d4c225f70a98418d6096896c031f15f98b18c63c2b96d0022d80c2bf176308475300c78572d60045900c750c2110420924010b20⟩
private def b106 : Box := ⟨(78,⟨[23,47,991,7103],[2],17600167292769,45,7104⟩), unpack 76 0x711a08c64be286237f5bf11ff35518ffe95f9a18c7a4318164424b6009f2c6b002e862734d4c409f06b0016c0059002e53080d201ff1d218c116c40cb6203f03485427c23e35800b61010a81ac00c6b0a87f8bf86d0067f5d0c46b9a98867f4e6aa2287f86b01c62a613384c612834800cd6016ba1840b200cfeb94c22d72984069015fe98ffa188e2411012d8404d602bf3df7119f550032d809fe3fe33e2ae2029a00f7f4d4c43fe0cfa1843fe19f43007bfa6aa06852c00988413300c4be2a63048230ff890c4190c4152c521fe258012c2092102d8033e2185a19f430816c009215912c019f121841242b2d4b04867c52c0312f8a9841164008b2018988462660⟩
private def b107 : Box := ⟨(79,⟨[37,23,47,991],[2,1],275041330353,39,992⟩), unpack 110 0x1a33e6fe2869119f73329b8ccce1218c473551142d80a92c80040092008cc421a0842a480041a2643289e9146059085f956b601190c60203090c2092001000fc7200882302c804c410a8490024802208c04021a08542480124002a2119f0754c1a125f430b8282030988407e2480231080802310808003ed198c57e47e038cc40c4409211bf4847d6c076a18012c1a33e330ac4b00866250ec20ec20e4213e12c03fe233038ccc003f02f81fc13ed31f1431b9f847fcf7d4cc233e7431084110467c86119f0ffea189a7431016c20348640fc47c3de31e7b00e353080d60165b0074860068211ff19f2bf3430198f87fc54c210cf9a9841218067c4e8601ff13a181c25f15309d3fc97c554008ff9efa980c26603050401325f43f53308f50c460a1886143082410824806143002e86105d0c0e125f35308c151082ac8027a86009ea1834257e6a616895f9a980264be87ea60371330046820⟩
private def b108 : Box := ⟨(73,⟨[37,1151,1471,131071,745951,1048573],[1],4951761086417268463110569811,93,1048574⟩), unpack 91 0x7433e6c65b903f063db44595ad84d2ad84017d6440920005f3580a16402d19f353302ac804be27aa677090c602004905c89e1010852c807315338955b080fc2c88040020028640100988610451080806218404204a200a960254b62055910084040056b00a2d8415644021010015a41a0ba990156c250b201b4544605d080840401854c20c2c600da2c600b6b60055b01572b600c467d4c22556c005900549002ac80296401374500a2c804341108cf9d0c40220100080a94b00248067c63ee2a6205590095590024800b20007e5900cf84c3fec641607f2d61010a6c5f080842c9a4038b58c600fd2d61010183aa61d115f9a9840b20304a60013e56b06b8c54c0027cad20⟩
private def b109 : Box := ⟨(75,⟨[37,1151,1471,23311,131071,524287],[1],77371444484217889200976449,87,524288⟩), unpack 74 0x2fa3fe665292f8ff8467cc6500f8c7457ec6415f992f858c633e4be63fe16320cf98e94c805b08080a16c005900a2c8029640056900a1a4003480414401427d6c014b2011b47fd8c3a4be172bf6309c263fec61003f348003f09f1ac000fcd6404be57e3fe233e630007e09f1e460af80fd6f61015e40487f84f610bf143d840be07b00c787bc0fc27cde0d0b98f98c80cf8998cc6094c41854461cd4c802a225059000800be101080d2002e840420200353001640020025108eb8cf94c1a3898ca0bf06db400bf056c0059002fc1358017e0ad8004d2001590008004d20d11ff319f5508cfb8754c200fcb2000fc59018f9e892f98c400fc690003f2c8057e27a6313b44d4c2b01f9ad8003f19a4033e26e3fea60⟩
private def b110 : Box := ⟨(78,⟨[37,31,47,1151,1471],[1],70372608651519,47,1472⟩), unpack 98 0x1d75349b4864d325f1299407e13e2d81427c4b0807e4b0007cfa2530813faa6b003fc33ea13ed6008cc60210292010c46090480200990c6021549340052c060a184a2481f44d0c2052400524011884534b01449009f50c413a18451ad80a1640492c031f367601092208ec207e12402e56c360c7cad8019f14320cfbe8a18831289006900435320c7807e5d01848a150920904b6036854c250b203985544021590b60b4856c000fcb200eab60149231092101059496052463d6c0252c207e04f96c04be38ffa985f435311c67c6a61325f719f1ff1631009f6abd8401f827cf21009f0bd842fc02fa0308ec2118cf8beb1805c67cafcc7cd8c2519f0ff0ffcbd8031d55205f83de2b6202f89210ff02f85fd7c005f0f7c9ac207e2d6c207fa56c20ab21503484b231e1fe6f0025800a084e0a98018f89b189c09ac06054c023e18ad8823e64d0047c55e62d60069601d4ba01ff1ba181ffce3a3feca0⟩
private def b111 : Box := ⟨(77,⟨[37,1151,2161,3967],[1],281480551398399,49,3968⟩), unpack 140 0x82419f172191cc74a670b994cc286900248033e26531861511816421124208b60285b0061530008004018a084040d3129883129843119f5300081c7ff44a6102c803de23e13ea6d1017e07e18f6d10080007ed6000be59081642020164b6100fc5b1008004005faa48405f248404322a5834467cca6318ba1841208404202038e9542e30a985cc25300ffe8994c0317430862860398954063e264510b25b00a720164b202552403ea18b4625310b8ffe998c801f83c8815f525ec048afaadec2007e3c882c57c17dec2121fe7d08284fb48561427df40056b0188cfbe99460cf9898c6a04fdad840b20305cc6205f956d6005f8a690051a4001f8b2000fc590345ccc62007e590007e1a4001f8b20053480188843110eb9a28826e863149600a96004d0c0e3141082480a248047430942c80c7dc7fc67caa10c822309045ae233e6a65283480232894dc233ea621c2a24013e07eb6201000d20013e07eb62007e5d0001fdb680d715308731630800fda400cfbe8b180041a317550807e2c80c17531817c2c800be164005f0b200100080ce151198b8a231459082fcd8b60711ea98823e595b00c2ea610a59001640901f96c033e7ae2ae001511007e2c8067cdf454c001f8b20480fcb201698cfa984a0ff09f358074660⟩
private def b112 : Box := ⟨(78,⟨[37,31,1151,2161],[1],2199621147807,42,2162⟩), unpack 167 0x232bf434007c67c2432824b1854b0094b0808804010b20095b080880b21901f86b0942c842fca2d81743fc96b00872250e4405f1c84040a17e23e4b094c960089600496428921928b600a92301002fd4591942c80a248017ea49e6debe0289210102c31f2b6214921b04fa96c201f8b60515fb187af8017ec760188617090427094c033ee6430ac4b0027ca5909b784f8cfa97425fe732e883be32f840b22485fecd610afa82fd6c4a13e3ad8847d427c5d0808520be2d84a17e2d840b2000fc6b61015b081642a17eb2d8005f817da44902d61143485447d2358009f05f3b58447c09f05f36800fec2fe96018f0c56c2b0f789ac213e18f0ad8043fd296132c7fd6ca4956c02be0ed620896d10164017e0ad6001f831f6d6200fc590283fd2b600a96150960092b2318aba0092ba19056b1141a400a6902b896b0c9c56b094c358408d600a59105d5908f783b5880ad21010015a44020548b6051233ed602bf725f12a95a07e75b0852c85423e935817427c961049102fa49210a9210a92128960095b007fc27cab625863c56ca1ef156c02a56c32b51ac02c964449e17e18f51ef6b1a541ef6d02c3de56b1015a42a916c048ad201256b1053b580951ac214b200a59082ad842dad80958c7b5882be595b0813e5348ca49a425063c47dac21fe017ed6104f805f6b0807e25ec001fc8d61013ea6902407f66b08a4b4807fc6fd2b6d0854b48542beb4bd85609f15ec200fe47b08c780be49f72f624a83c803de31e2b58017d631e9600cf81fb56c2381f927af8097c467ccae353e97420cba1025b08af813681c07e4b0344ea600a59000800400920⟩
private def b113 : Box := ⟨(75,⟨[37,31,47,4603,70621],[],4503697753369819,53,70622⟩), unpack 70 0x912d8855e55b588495a49a0ff29ac6301f96c001f86908164405b0016c20210100c07e1e442d84f9ac4146b0a81ac1229742a0b21285d000fc0f220a4bd88526dec2146b05a8918f7b09643581431e1fe0f7bd8063c6fca358ca13e2d8093e43fc53e8d221f157abd882fc16dec40957f0a80f7cbd88057910080147fd316090b6d0944b58409f07f95ec202bc8448af6002f896b08081525b581603f2af18f6b0803f915f6b084ad8542484a4ad8003f16f620c7803f6b08164004f857b0a84b580a13e2c8801f96c200fcb20007e921010013e2d8063c43e92bd82449e535800fd218f5b0c8a5b08c7925b125c9610490852c8404014b21b0c794d60⟩
private def b114 : Box := ⟨(76,⟨[37,31,47,1151,2207,16381],[],576517462275417121,60,16382⟩), unpack 85 0x14d23035b098c782b624acb63152690a8df8c78c3e43fdf421ef0ff929ec204fa87b081bf5918f7b08955bd881463e5ec41257900255e42035840420200a31e97b08495e4203588040021010152591944908084042020b1427d6c4a069080840b60285b089559049566b02e4961149215b916c228b21256d7401b0f79ac207e15fb2d864b2d84a92c86c63d46fe4d60055b09815918418f5b102ac85215ac2506908a1a42056b0013e5b586457c5b68058ad89649ac415f2493db44603f0d2108f78afadac223e525a4217e0beb1ac4146b100d605049fada005f82facde050ff12d61284f863cda051bf18f2dac007e596c2a2d6c20ab2205590da431eada11526d02de92d60183de2d6019f175dac4d15dac2207bcdac410b61043580031e2f6109f0367b019c7bf4de119cb60⟩
private def b115 : Box := ⟨(74,⟨[23,47,1151,2293,6143,8191,131071,524287],[],2535311573974923432679972172531,102,524288⟩), unpack 80 0xa2beb4916403fd257b12863c27c7bcef6302bf217b085f851ec20569100d21b126b080d212453c800be0d212a46b0d8bf926b12447ca691005f09f3588040007e690005f04f9ec4020001f9e4003484911f29e40240fecf6100f201607e37b0850f215009f6b0800fda420214966b0013e53bd8401fa4f6003fd25458cb09f29ec6240fecf620109602fdec2002fbc84b900bf1600a2bf27b0003f49ec2021141ec21ef50c78fe01207eb7b08284f9ec1224f0ff56a34400fc63c68b1801fcae2c00a4c5880224120a37efa0136145842fc29716111f05f127b101427dec001e42a2c13ef611ef1203f7b0ac51ec32b0de12a46908a91f4050c784f8f791a109522c217e0a458009f29d161013e5157c780a2beb937f7d0c87bc3fd47b11413f63e8803fd4fa0003f1ec050c784fd9ec21207e7b05857e4a458521fea19f15fc584509fb07fe2c2007e3c5841431e7160⟩
private def b116 : Box := ⟨(75,⟨[23,47,1151,2293,6143,8191,131071],[],4835732287802145452166413,83,131072⟩), unpack 97 0xdf98c7acaf6607fc947b296436f77b18a59ec9624af610118080b00fdac002001a4012ad6101a40056b080840be1640292d61013eab21007e5b082481437f276b09525d0496c36fd8d1852d163b07bf261eb1610182fbd90249ac03003f790a8c3580027b0340c17e34002bc80057b080840be0d21017d2b7b0141fe4bd89404f9b4205f06900a1ac0a0afc9df44524da105348047e0ff548f37f0803f907fbc8800fc13ef6101a4007e12d61b03f1ef25bc00afc85ac217e28d6105591017c2f800be164250b61911f0ba1285f8b6000fc63c67b1003f95bd80292f6200f2090a6d0013ea368407fa9b400a6920164120ff075ec223f2075f4001f86d2201a42a027d6c000fc6d02827ce6b0803f1ac2034804a9a443df21fe51ec618f509f1ef1ec44956fa0496c31ef6218f027d47b1140f205807f2de00bf0ab7d08495f44093d82c29579f40509f0c78f610a4bd8031ea13e1ef3d84928f6105f04bd82c63c6fe54da000f857c6d2d600af8da4f61095690d82bf2ad60⟩
private def b117 : Box := ⟨(78,⟨[23,47,1151,2293],[1],2199679717593,42,2294⟩), unpack 129 0x97c3a86631f319f1433124b081f82c84ab4b04831e9a12892109f05b08085413e1ac061d800ff54b08390924b01c4cc1207fa580156463fe61e2af03f1ef6b29253591492d8404031e29cf632a41ef7b1008047c29ac20210bf2831ed600a3bc8804023e245ac402202c8017c1da461207ed210100240fdec21469000dac2034800be0d2115f02fc96c214b6048ad7b0092b6854b1b6840420590495a6b0a4a36807655b18080040a48d6248ab6214590016413651ac254adbc001f12787be463dac62e57441524415242a0b6048ab612859080804aac85449ac2b0ad6100b68063d725b0852c85431f726b002db48463c49e1ef5b7d0343de07eba004909695b005f831eab6037f1ff0cf8a99497dc48613050c80524010d4487a2e53102ac8023d5308164011ba9841564008a22010184ea600159002ad84056424857402ed43084c8213090c07156c41656c73615ac2a916c40bf2a5864258023ea2d84156417212d84a248005640303fd6c20924204b600cfad56c2157caae8412421fe256c063ee315325855b002480e2430016400590098cc251d8012400920⟩
private def b118 : Box := ⟨(77,⟨[37,47,2851,4603],[1],17595116724657,45,4604⟩), unpack 81 0x4be6245458a591144900c7a896b1a6c56b002ac8454ad800ad2101a42a0b2016961049084ad80c67c293ea66d09d4c6020010008063dd23deb6309f16ada104f8a3ded600a5918a49100814164092dad8645ab58414d2102b48400fd6c0a92dac2b2a5ac2056f002490cac4b601882519f3094c3a6129801242b216c073218c044112412216c002271894c20200100b5ca61283581c64d01874a614846b00525d090fb526d1029a4601f8b200af8a6b084e81fbd8141fe04f8f7bd89203f2dec0901fadac004b21907f84da0189600e9d0fd8c2e10d60072107610760509212896116961049082ac86c57c2b582c24f0092f990c49526803a6600a920⟩
private def b119 : Box := ⟨(74,⟨[47,1151,5701,8191,14207,131071],[],1208935874348375120711083,81,131072⟩), unpack 86 0x12e6b48c2bf253592c13ea0c7bd88509f35ec202bd8c2817ef6200bf3584017cd6002fe02fbd8424d60901ef57b082cdec292cda1010851a40a06b0141a4019f0ff92b688703f1ac0381f8d620c0fc690008417c19ac004f94d61007e96b080d2105f0f7c90bdbc1215f51ac2027d4d6201080ad84042b216c32156c0481f8d6101a420a6b0d82b584a0d6101ac202013fc863ddac415f929ac9609f50fa0027d469100d20007e35840690013e53586403f2d8401f9640a0ff92c85609f55b0803f2e8400fd6400afc94f645827d47b18a0f20007eb3e8400fc7901203f1ec21413e7b02c13e53d8801f87b05a407e6b08a09f35800ff50f62b027d4d610108a19f18f6b0009f51ec2007e6b028c783fe4d610c7d827d5ac228691000fda420200bf146d0493f9278863ddf4491bf18f15bd8450ff25ec3628afa5ec0515f2cdec360afa45ec290a790da42bead60⟩
private def b120 : Box := ⟨(72,⟨[47,16381,131071,170347,182431],[1],2417866886424928808901459,82,182432⟩), unpack 82 0x70cf8d4ca0590801f9a4063a75329413f6b6019fd71331a1cd31631801f9ac2003f6d00709f56b08303f3684042a06b0699c4ca131f7137f3d670b8c1630a40b580ab15f93d806233ee63307bc13ea6d018f84c4bec6358f781fa5bc0284f87bdac224f30f509f37804be1337f630685cd5452097432a16420827d6c27007eda0003f59018e24bec6402fd8d7c00bf5a9ac00bf14d2005f8b6d2001000d20590cfadac4292d212834854047dac2005f6908017cf6014348417e3ab48405f19ac2016b0c81bf16f02c13e56b09207f66b0852c8417c164214b207d3098c63712888381fad801328841564000fe6dac03711842059035cc54c2007eb20007e3481c74ca621413f6d601427cb20283fd2d202859002ac85404f9ac29680fdac1a619f0b18f4c4e6310a04f9ec0e7a1318400fcd20281e4033e271b1840690699ca60⟩
private def b121 : Box := ⟨(75,⟨[37,47,1151,5701,16381],[1],144118832414406639,58,16382⟩), unpack 100 0x67be63e25330b69610ff12b610a590388cf90c5a27298c4c2890017d6420be0b219053c1a64be233e6320c4d631057fa16318084296c214be0d18f92f858c3ae25f37f16310c33e57e2c621526b00233faa60143480463fa3630942c8003f1640b03f0c785fb58003f585fb5807ff4c467cc6000fc590007e1a4009f0b60319f25f398c2506906988a104b0063e4be263298b3588213e2d89413e2c88525ac2056b082be05fb5840b21003f348029640a0690803f1a440348404401691005ac000bd8002d2200b580017b0141a4217f629ac205f90d610a348021fe9358540ff49ec2b04f94f62067c0fe56f6048ff81fd863dec031f12f9a99003e03f0ff17404be63e1ff153101ac86431e37e76b008ff98f867cd8c43fe2e33e36308a0f202d8df86f60075b00ff98fa4f8cf999c607fa4d60031ea6b012fe8cf9d540126b001ef53581ca31e5b081fb896104922909342b216c20590d86ab61285b04825b004afdd0c633e1a18c03f25807fc67c68615a52c0252c003f124063e257ee8602bf125f329840b20⟩
private def b122 : Box := ⟨(77,⟨[37,47,1151,5701],[1],8797926403419,44,5702⟩), unpack 85 0x15f8497d0cab0d6c7218f72d88a94b08164031e48db68d62cb588915a40056902ca96b1015a40a916c0152d615059081640b4a5883fd255b0a8afa46b0054908955b0852d840b20249600490a431e96228f7da5881d8405f3900df927863dd74209fb52d842964217e02f964204b21010ad85b00a7212d52c04be3fe119f5320c788abc7fd6c653248c5248822480040292442924014b2102c82ca65b0007d7a3df2b6124ab2226d56c2a5c927b68964ab58850d2006a6b02453584041648c7ab58007e351644b3524f358427cba5b100fc75b1281fe5b1004fae89404fac800b21001fb48240ff2d840b211413e6908d03f96b0d8607e6b0863c0bfb6d0802f9a422c0bf2f60035b080ac866c4be2be2de0b09f1bf52e8057ecd52c07321800400920⟩
private def b123 : Box := ⟨(74,⟨[37,47,1151,8191,22807,24571],[],2361217261194174414671,72,24572⟩), unpack 78 0x31e19f24f53590a32d880b2112ab6090223eda1280bf6b0aac0bf6b0815a4037f2718f53d9007e0d2007faa47b2007e1ac003f03c8403c8003f044880ff0c78f796340507f87bd3160027c5b7b0803f24f4be802bea3b6d0a83fc4bd89609f15f44480fc63cfa0007e1ec0b609f0f62007e1ec201e42283d8640da1283484507b01203f1ec2283c842fc52df4122be0d9162287f89458850ff2493e342a584f88b1001f893e62c01207eb8b092151620a1ec0a4818f8b08058910058b0802be59b0002cd8240ff151612827c22c2007e22c2007e18f98d0143fc922c3207f948b09413e11611413e49e1ef8d02db2be224ab23928ba1285b01255d080d209146b0941ac2286900c7c9d56c33609ac4590d620a348828d200102ae46b0851ac290ad602c86b0aae46b0851ac20a69048f7893d4da0⟩
private def b124 : Box := ⟨(78,⟨[37,47,1151,2851],[1],4399734814269,43,2852⟩), unpack 87 0x1c628a600f80fc4b95b10cf8956b180f79b58892ad84591ac20a6b0016c0d15dac605f0431eb610631f6d6151bf063edbc0307bc5ac408b610231e6b00224f93d8427c124f18f6b034576b12c43deb620bf0ab620102985b10084916c002021f5887bdb40307bc5ac41df3127ae8030d9ec16218f95b018896119f1256c49156c40591825805cad806fc5cb58063c1efb5b10b95b0024843fd22d81467ed2b611cab620c78927dad8c296472a0d2048aba1017c590282c845164202f8b2025d2c413e056c403f06919427c3580a0d21010008404003f0b21504f8b6012961129e02f47be5ac21bf58c7cb5844dab486c37e918f57f0023df6b62029610ff06b6101100fc2c81413eb358008f7db580dfcc263ea633892c202150960919f15ad840b2154ad6c06fe257e65508275b004720⟩
private def b125 : Box := ⟨(73,⟨[37,47,4603,7933,94207,262111],[1],1208929041610144580441487,81,262112⟩), unpack 111 0x1198f8cfb1b0425ac2021010882c85416c0233e67531008004037149f43f653383aa63d18cf8ffa9941564290ad6004b0098cfea18c273532494590067cc51c20200100a2c80a248026660095b00cfb8d0c00200100080156400ab20d04d4c0020743f115fe9b9a34dfc46ec66d308c290153202af800400ab20055900c784b6800b601ef16ada0095b0025ac033ee61530867dcc7fc58c012b6069a1f88cf92fb9801bf858ca056b000800ad2002b4800ad2001a401314c802001000800400200101425e4090ad60015ec0056900cf992fb899400348003c80042a256c0034880ad22095b04824f56d01c55f0027363200af600cf98b98ca05691008006901b467c54c40200dc54c4020010144b581a232bf631015a4005690015a4002002b480007f2f6202b58240af602bf09d4c2d71298c156c009042712080e6253082ac8067ce22bf6312d8969000d2050348342e57ea60⟩
private def b126 : Box := ⟨(73,⟨[37,47,7933,8191,94207,441887],[],1208930918051813569414721,81,441888⟩), unpack 77 0x19f181f863dac610b23017c348450d2004590805f2c81462d817404fdbf8c30af2300be4bd84042a06b0011f15ec005f857b00615e445916f6216447cd61053584042b60d60124b7d08525ec26057d0aac0c7bd882898b10592f8e2c001e42a06b0122b68403f0d202833d88511f1b58402d210110164228b62010008147bec0bf6f00818c7bd84027908825ec5204beafa37056b080840400597b1006dec20205059000b3163006e2c2020503480017b0815a40a12d219516d60518f712f62044bd84042021103585561ac1618f32b584b223e3588017d642059048a3680e14b58430d2158cad214856d6114590882d8404220b60⟩
private def b127 : Box := ⟨(73,⟨[37,47,4603,7933,8191,94207,524287],[1],19807131206141850691698475089,95,524288⟩), unpack 157 0x33ee18f895fb9a0a027cf64141ec4a48790050f21015e4202bc8050d62503481491ac12507b0acac3d825601f9ec2503d85425ac033f212df442897b0ab6c97b080af61b24f061eafa01496b0ab6d2d611ef0cade073107fc67dcc8284c58a4058910058908abc07bd62c0016240a5898b08058900cf98bb4dfdcc63a6fe3fe6eb7eea521f867c5c97dd4c1497d08080512f610100a25ec202031a2c620100d3163100800401497b007bfa263feea1015e40625f7119f399854adec04857b01215e4033e624befac610a3480507900c97dc467ce60141e404857901215e403a3395fb988507901215e4001e40e63a1ff19f751886d773238c7cf4557dd4a020015e4002bc834c3fe1630008004002bc80057900ff895f9b5dcc402000f2001039883fe33eea02804fdc58c512f62015e445256fe101080d20284bd84040a592f61015ec165098b0ad863c4c5849058b04863c01fdc584a098b0c815e42924f0afe037f13067d945a57e6231f6310b92f8cf998c81c467d8cc046c6202b481425a4005690122b580915ac0e054427054c01c467d8c1a64be33e26310a1a4048ad2001a40056900b8ff9897d8c203481cdfcc433ec62312bf76b18b44be2363100800ad200100cf98f899d8c202025f7118e63d25f319f11cc8e63ffa255f7522964bd8448af610100cf9c4c732050f20125690092b48090af2000f2001a412a079015f8ff9e896fdd4201e4001e41a4be2321fb98540790007900e995fb9ffddc633fa24be673f771c941e4033e62d761112fe89b98c20348004057efa137f19f7308080a07900ffb988cf98c257e33e63a6300ffb863e257eea0⟩
private def b128 : Box := ⟨(74,⟨[37,47,4603,7933,8191,94207],[1],37779176684033460092847,76,94208⟩), unpack 91 0xd118f995fb1b4069102ad800ad609007f6da302b580156c120ad6101a4001f0496b100af232807fbd8403deafa150b97d1141b4202f83c8047e12b1a102562c201e405097b0811a4061e3fe10bd5fc0034856c4b58007e33e62753298cf88ec6601a40022083584a0d60083580a07d10a0fa0141ec0633fae1632023763300d202c86b00b2358004d8c6146b0051a40e02c61010051a40146900267652141ac0286b0011b188040020010141a405069008cfeb8d8c8099d8c80200100080040fa621ff6318a1a4002001a40034800403ae1b18404008b6102c84a1642020025b0011ac20215906b0022884f47fc5d4c23fee33e26a6002fb43fca6d00e53581cc43fe33ec620607eb7b00ffb988cf98c0384f947bdec07312980afdc497ccc60⟩
private def b129 : Box := ⟨(71,⟨[37,23,47,7933,131071,441887,524221],[],2475883742878797582096774469,92,524222⟩), unpack 75 0x303f0791853e37eb57b1127807e4bd8ca16c205b0808450d2001a4405b0808414d202456d0825ac4021010015a4202bd81203f1b40056902849e4423e11fb55ec405f0631ef63017c3580403fe5ec8a009f7b11405fb5840a790922dbe8067ec2b68e5d45b0821a40306d10080040b20d62145b1144b5840ad6101024a59016463c3e82c00fc27dec49003f7b0824f62002f9e42002fa2c0056b0800bef602834800691582b58804254ac63dec0b216422a4d60001fb584007eda002b586415bc002f8b6002f85fc63def62017c17e6b000be2c80c21f6abd880af8d5ec6021103485425ac003484c01f9a42a027cd601057c649efa10813eb600896b058c0fc3ded60⟩
private def b130 : Box := ⟨(69,⟨[37,23,47,262111,441887,524287,1015423,4194271],[],2658456674819891462140311469749792163,122,4194272⟩), unpack 86 0xefa4a7c1ff58b1017c0ee2ca02f83d80401ff31635030f4c788a07b0808160af6200f620108c7d853d800429156f611463c97b1063cb2bd8824af61283480b495ec2146b0808058af610c7ac57d02c81ec4286b1008004290ad602c822c031e061e07f31a25830f2c6841728d200840400522c7607bcaf6001000abd647be7400957b080b3161010015a4202bd80a079000af22b02bd8404201120015ec202bd84040004fac49052cf6014348093c3de027d62c007eb12f60580be84003f790a4a358005f0d6002f847c318f8b200be0bf1ec20ab7b080da000be07fcc490017c13ef60005f358002f81ff31610c780beb7d08c7855be88057902415ec44857b08058b08058b0120b16003f017e18f7b0005f85ec200be09f790a402fb58540d211906b1254348450d610100641ec002f82fcd60⟩
private def b131 : Box := ⟨(67,⟨[37,23,47,7933,262111,1048573,4194271,14140381],[],1329228096787532858302603553213423921,121,14140382⟩), unpack 100 0xc02beb126000fdec32587bc0fdf40106b04883589490c7b58431e55b585631e4b784915ac226cafa0b50c7893dac202052478a9e2bf31a230f536f123d31e32c96f1815ac0286b180d2000f200a5d0092b584147b0815b405897b180af630c79257b000af61063c92c58002c58050791050f610100508b00b25fc0218f90fa51946b1021a40083d80651ac2083d805a9ac6186f1811ac002001080a5ec01469180840ad2006a6b0808f2006a3d81491ac40a6b1008405790029b400a3d84147d0050f620a1ec2a097b1008002c582416fa1281ec22822c05a87b0cac0c7be84a90f6115222c0512792f60180afac584057910f7aa43d90a0d22143580507b0141a42283d80287b10080057910084022400162c0b14d6124358428d21051ec00c78f78af6126c57b1029bc2022010008006b0808404007e616f60⟩
private def b132 : Box := ⟨(71,⟨[37,23,47,7933,131071,262111,441887,524287],[],649038068049077755428931324396873,110,524288⟩), unpack 82 0x603f089224bfc43e2c688abc01f8b7e62c4506b080d61010807902403f1f40047c57b080bf15ec0a31e4897ee2c401f14887c33f71a31437ed98b18525ec220979180af6100c7abd88069000790815a4202bd8020d60504bd802827cf613003f3c88206f61501e4250b7b080af610102804f9ec0203fc63df1a31807e2248180fc1fefa25073d84d41ac20358540d21281ec0046d1281ac0a06b00601fb58540d21481f86b10080903f0f605013e15fb8b081fc85bd8805791282dec205f86b0282dec2906b080be1a40289790cad81ef7b1142df44286901625f40548d61063d46b0851a44a0690028f6009f3807e31ef603813e17b0a809f07fbd8427ec01fb68407e0d615034802027dac01496fa00a41fe7b005212fdc68477c5fe07fd62c2a9e2feb5e3378cfac78805f07b0850f2001fd927980fc3defe0⟩
private def b133 : Box := ⟨(72,⟨[23,4603,7933,131071,262111,445183],[1],9903554029354307542213057941,94,445184⟩), unpack 70 0xcf8c5f58cad11bb18dc54b580292f600497dcd8c8605d8c805f12d210835801c58c802f86b05817c96f000be4b4807fc38b1800be0d2002f83480a4db5800ff98b1880400569000807ff42377329a81fe3d8420d61010a81ac09144580625f1ff71733028f61003f1e406067c5dcca0bf28ef61081ec00e62e65017c1ec002f83d80c25f17d732005f0f607067c26e640100080040020010008005f07900cf831d730808017e50f6005f943d8067c4d7373080be0f202d927b0043fe33e6ee63141e404947b002d36300a0f20242bc81e7ccafc97d0ff45dc660cf98f8bb9900be0790017c0f2002f81e4005f03c800579000af20007e1e40027c0fcda0007e348004f81f8f60⟩
private def b134 : Box := ⟨(71,⟨[37,23,47,4603,7933,131071,524221,524287],[1],40564893670998085724841805641621,106,524288⟩), unpack 146 0x10fc633ef5fe32ff0ed43f31f384dd50a06b00013ef20737f25f13fc5d4c500ff7d0141ac05009f7b01403fdec05013ed60281e4001e400200100079000790003f13161580cf84fc58160a8908bf92fc819f58d01ef98dfda33e30690a0c7cc581cafe47c3fe6287f0e802f84a2c602000b161012fabe84041205f0d6005f943e82447ca0c7bf8017e1607f162017c1ec2020017c4dc586405f1ac00bf28b8b00cf9e84be2e61d7187fc5cc4017c3c8097f5cc3fe2e6005f943c8097c33e7d149f83192f8cf9e858c002f8944810fc97c67cfa29ff0a05941ef98b00a0f20242bc80b0a8900a0890097cc717300ff8cf8b46e600c780fc12fdcd807fc67c87e1d732014f210bf1ef1607ef6102fc86b06988e57ee6505f94690051a40143c807fdcc4630051a4028690015a40b609f1ac023fe4ff2bf1a0ce518f48f7dbd8447c90c7abd840be24f62010a81ac0050ff7b081427de4054833f716111f06ac58423e61e3563c01ff231e03f3680afda1ff0a7fc1902feb61ef97b0047d643d803beb60ffcc5804bee19f5bf149f8308508901449e40503c80a128900cfe2723eef3f0a81578162c200afcc688005f791000bef60000bf1600027d1210013e99015f833e266fee682407e6f05813e51bf7b0004fadbd8004f94f2202b48000fcd60003f1e4202bc8418f506fdec64893cafe05246b1029b400a3e8048d6101a42053c80f3e73125f752381363158a09f6b000d2010e6c63010ac966b0000fdac06e058c203480027d6dec0007e3c807ff4119f63038cf862c61001fb48001f87bedec013e01f8d6037f34afde7c59fe14a02bc8003c80019f589000ef200067d6240053c8004002a24123de03f031f16072bf24f989cc4901f831ef602bf31ff0baafbb840690003f0f2000fc1120⟩
private def b135 : Box := ⟨(70,⟨[37,23,4603,131071,262111,524287,770047,1015423],[1],42535357959410235981755657703752377341,126,1015424⟩), unpack 71 0x712f86257f0640aff4c7c67c557e14c60cf92f8b9bfc2a00be098b0017c0f6005f8162c2905f07d0047c097d634254818f8b1831e0ff2bd8455cb5840fd2b358428d210100a936807bc2adec218f097b09215ec2242c5801e88ff92fc19802c5854c3d6262c401e46003f3c80287908007e89005089000791001f8f200a11201037732480bf63e80dc05cc802001000800400200103813d732005f0f60d31bf85dd460200100080040020017c262c03fe0be8cf92fc18802c48002c48002c48017e058b0688e33e6e61017c1e403fe26b9b98405f079002931610f3ca4c7805027cf602925c5805257160067c47fcdd06300b1201a2657ee60005c40900fc4480afcc33e171ff8310a08900a0f20281120⟩
private def b136 : Box := ⟨(72,⟨[37,23,47,4603,7933,131071,262111,524287],[1],20282485526140652983043431145511,105,524288⟩), unpack 104 0x3867c63e24be57f06a2bf11b5dcc9a901fadec0480fcb8b018cfb8afc75cc4900fd6f601ff1d3719f398450790067c63e317310ffb4c7c26e6200f20010007902c13e01f8c7c590901f971602407eb7b04ac07e0c7c58400fc3df3160007e1121504bc842fc0af61015e40504f818f8b1001f88908e1bf162c20497b0921378000fc7909a54bd8417c3063df4402002b4880ad2302b5800ad61015ec002bd800420569019bf8433efb064003f0991090df8b362004f8b362001feb36100c780fe3400112000b16100b160051336000f9868bc188c7c0dc60c6011200100044800224000fc2240507f813e1ef9d1001f88910b2a62c417e02c688040016243202c684040242be58b082a5f4002dc4845fc058d0001f84c84a483ff73611df60f501ff99f01ef88cfae62731f25f0995fb98819fd2bf13991c31d399417e51ac049e2fea25f40308ffb95fb98c0bf0af6019f1847fd9403fe30bb280057900cf9823fec60143480a24f20067f4afc4e60003f1e40663e05dcc26fe657e0bb980a0d2118f9507f9bc04be27d1a4fc18dc67c119bfc1925603f07be2c0007e3c8000fcd2049f719f31f11b6fc282401f8890001f8f201ff3853fcc97e0c5201f8448067dc3a66fee60007e1120⟩
private def b137 : Box := ⟨(73,⟨[37,23,47,4603,7933,131071,262111],[1],38685844825716931724500953,86,262112⟩), unpack 76 0x15fba1f89bfb6fbaa809f03f063dec4053c8415f1487dec40be196c031e03f0ffc3fdf4205b1016c2a0b61010482d82c5093e62c2284c58817c31ac2056900c7867c162c4056da101ac2a12d612818f97d04a81e4033e15f09f5157be90603f1ac208f94d6201a4205690017e03f358003e03f180fc690c842bf6d6111f512d6105f85691063c2fc56d0884b78042fc1ac2305f1643205f16c005f0cf8c7c497cafdcd207f04e6c23300fc6b0003f0f60370ff898c233e6e131f65001fe07e1ec400fc3d8001f8d2003fca1ef7b018433efae62007e1121055cc78403fcb31a0d124fb99d424bee189efb9845079001fe07e07be2c200fc3c85448c7dbe8417c24f61010021b085c97c26630483fc0fcb6025f388ce61900fc3c8013e18e98c40348004f81f8f6006fc3fca7b0028f207188ffe9cc2027c0fc458015f09f29160⟩
private def b138 : Box := ⟨(74,⟨[37,23,47,4603,7933,8191,131071],[1],1208937263096349972932793,81,131072⟩), unpack 273 0x18feba4f88f7dcde09f007e7b3007e1a417207e07fcdbe34001f83c8850ff25ec0287f92f6000fc348940ff4b5840ad6102b5800ad211256b0d8f7952da000fc1e4250afa6dec223e2831ef6102f863c97b1008404402001000be1ac0a09f2c63dec3201fadac2512d2105f246b0816c033e13e2063df4631e33e07e1716001f85bd8003f0790a467c0fc18f7d0821fe1ec60957b1816400b2d6101000b3161015e40146b00509f36802bee51ec805b7908bf80ffabe840be0d2000fc348804f807efa1017ec3d81409f0afb581413e093c63e2c8901f96f60007e1122009f162c40212c01fbd85720c79ec32b51a42013e57b0801f8f60902bd88a0d60950b7b0009f0b1630108a5b5840ad2202b584005f790014f600109200fdec2b247b1281a44548da02a43e8003c844948904815ec45b49ac12516f621ef518f91b425069016c4bd8450d60007e1e44486fc57d5f42152da0037e15f57b0815a40a3de09f0c7c63e2c202a24223e019f58b0817c0f60027c56da024f27f15f28f62487f81f8d6191411f7b0127c87f807e1ef8b2a407e5bd845079085f8a5be803dea13e063e2c448bf90f8cfd63c4013e2c58c2813f716105358000fc13ef60003f1ec20215486b000af61092bd84040141df98b007bd427c18f7b11651df97b181f825ec017e143defa2010002fadf42a097b0824f6200c7cbe840400569080af602437e2feaf610a96b0014f22007e0ff97b0ad8c78ba011f017f03f7b0817c1ac1649ea13e18f8f7c584a907fee2c4057c758b110bc13e0dc68cb525ec203480042a4d8f60003f358003c805fc033eb1610bfad79b7833eb1e0284f82bf18f8b0d9427c1ef7d003fcc0fc6b1007e1a40a09f07b15a827c3d853603f1ec25907f8f6105f123d84147902d827c3d84a09f0fa000f83fcc0fc3d8641fe21161b504f84586463d41fe127c58097c87f43fd47b1343fcc0fcd61501e4431ea709f1ec2b1ef181f9ec4023ea7b100790850f22143fc97b00a0ff262c0017e07e7b02463c367b088f9643d84447c91f4205f947b09817c1ec4020501ec12ad0ff1fc163fe37e607e22c4503c8863cae13e3d85463c3dee13e7b09210ff3d88007e79005f8a5bd8442fc2dec202f897b089255e1ef7f080840440212453d8004125d0ff1ec09d0ff1116118f2b84f88b0a8c78abdc27c49f1612c607e1ef8b0921b0c7c68447c51316110bf05c58805f098b1005f0f6030162c4a242be8b114f80b1630a1ec00162441413e7b081f8027dec002f83c803be05be59b105027d16103f00f784fc58005f04480a07910a0f61008900a08b0005891140f205b242be55f160085f863c7f01cc7467d8c864bfa219f1ff732241fe23e86ca09f1ec2b618f04f9ec24807e7b08a04f9ec0907f88f60483fc44586ca09f1161918f283fc8d00cf892fbb47fdcc223fe657ee33e4bee617319f0e9c4257e7a3fe2e33ee6003fcc0fcd600234800ff303f1ec0657e243f737f3df8340f443fe33ee63243fc47b0162be607e478067c2ed398447fc6e33e730e88ff92f98cf9cc018f21f709f2a34258af981f893e3c018f1bf72916019f3d115f8ff92fc188b15f303f093e7404bfa2e1ff19f41844aff4dc97c67d0611ff12bf7325fd418031e43ee13e526c03d10cf8ffb9847fc7a233e7300c7d8df981f9ac06fe23fe31f32bf4184cf7f47fcdfc4afd06131f33df19f37f125f4181ae63fe630811a4021fd0ff29ec03947900cfeb995f8ff9d401bf709f29160⟩
private def b139 : Box := ⟨(75,⟨[37,23,47,4603,7933,8191],[1],9223529713638790983,64,8192⟩), unpack 141 0x63eed130b830cf8b1a1aabe136360208409f268000fd6c1200fc63dac0007eb2002b58003fd5b40319f25f155180800400200559000800ad20010015a400623def65010008f81fb58427c16c002001001f84b58350fde7dc55cc0920055b038e90c20201850c20200559004620509a007fc2ec6803f096004ea65003f5b0001fac84ab4d0008097cafc4eaa4003f590894b082484156400e41a6e286214921509615a52c0e264108a49001640020055900080355ac01aad60010015a40016d0815a42020015b00080607e2d8803f1741210da19506b0acd86b08a1ac001f01f87fc6fca6d081fe5348c01f964400fcb615246b0281ac20348404007f94d6190c781f855efe2285be84152f61092bd80a2dac2a958dfb68063c0ff29ec02e13e1ac4109f0d6200fc348a433e07e30fb7d080790480fc3582403f0f619503d865463c5bd84a07900c78b84f83defa00ff946b0a9624f6d0816c202150358043e51ac0709f16c2a0ff16c076898ca50ff0d60490fa8d600c2a62045313897cc67c7fd944900fcd2028348001f9641a08ff98c2900fcd2008c87ec6319f6a7f9a1f9dc86ffa125f328031e0ff29e40b147900cfb8cafc7fce600453001fe5348097c2327fb989a125f318007f94f20384f86b007fc6fd46b0067cc2a2119f688c61063480afc97c4655f731067f446301a0f20⟩
private def b140 : Box := ⟨(75,⟨[23,47,3967,4603,8191,14207],[],590338760437913273629,70,14208⟩), unpack 74 0x1467d696b107bc4ff26b1922b5880b2095a8d6128590816400c794d6124f1ef2a4f652dc8d610a35844a9a4018fb1ef51ec00a6902e5419f7b0063d641ff7b08b23480cfd23c63c43ea7d09878dfda827c6ff1e5281e44027d47b0803f584fbd84003f7b008f96415f7d007bc27c93d44586c31e43e3de01fc588027d48b180790001fa762c20215012784fc68000fd3b161001f827e3c023e2c88b1482f85be84a07b002fc511610089007bc27c93d47b1013ea0ff3d82c31e00fde4495a8c79f420202a43c8463c47c596b0817e2b484905f1ac21469080d2101ac2021010063c27d40ffc5880ff507161157da857cfa0b0c781f8f783ff1614ad47b080af2007fac825f8b1007f61ec031e03f1ef013f1625857c03f7b10a09f5bd8404017e507b0c82f83584040b01f8c7833f1e01cab61045b1012d840cd6150ff18f0df9b40042bed60⟩
private def b141 : Box := ⟨(75,⟨[37,23,47,3967,4603,16381],[1],9224129293007445447,64,16382⟩), unpack 87 0x4be57e3ae6354831e3688a59ac431e52db429057909521e4217f59b378057c24f61029e42a15f123df160283584507b001f96358c027d74005b10164003485427c57c1ec0126b080d215853d81c52d80928c7b58920ff2d8851642a275ac52b2ad880b20145b00f7a92ede00ff2827c57dac3637e0c780fdec223ea4b5ec320be03fdac45013ede0283484007ed2128358640d6148b6f00164448b6109fb15f51ac037eb49ac0370a991416c405b101f81a432507908bfca967d00084042592dac291ef51b40009f6b0800fda43609f007ef6100f2114b09f7b10007ef21025ec202bc8402c580003f790807f8bfcbe8c040013e23eafa2003f0bf3d8400fcd20001f85fa2c2003f3c80027caf61004f88fac680132889a135108e0b184069034263fec600dc54c204f584203480370b180fa253058a18f6b0052d804aad80c7c67c7fc5cc60⟩
private def b142 : Box := ⟨(77,⟨[37,23,47,3967,4603],[1],563099279226387,50,4604⟩), unpack 157 0xcc7dc4aab063d6cda124a31ed63585b185f81fe37eba002c88496c02be483fdac00590891ac018f296c223e496c405f0b21505f86b002fc5348546fc47cb7d27f00b635845fe5b42f6f002ac8c01f8d259053c80042a0ba0003f358404000fcb610104807f66b0009f4b1803f4b01449004fd807eba090c7956c0e87fa2575807c1208c63fe33e864d3df1319f5334855b01eb8a18c04001f92c0e2643080807a286300fc92000fc92000fc92001f859000fc49000fc2c826c4d06a5d2c06125f1ff530941a40d314c405b001640092018f27f49742b28ffad843fc2eb58c07e17c1643e245ec290b6f2108fc8ad6102f83488a1640034840ad6301000ff15f4007e0690803f2c854164217e5164205f0b2102c8541642a12c03de07e0db40512c0152c209610490816c0b22afb5d0863d49a103fc9a104b0142c801240b518f2e8023fe6861149200e90c06fe9fe3ffa26358ff8b92f94c4d19f1298c7fcdfdf4afcca390ff0c78d6068c7fcc63d04facd61010ab427c93ecf6068c7fcc611695f98ff9cc4504fac8b0140f2030cf8497ce612811200335800b20168a61285b0347fc467cc620935804c7f50fc67cca12966b00c78926b1d8a358ca25ac052d740506b1284b58004018f149ac258ff94f61927f0c794fa00c789261ef60394b606a5574003f02f829a402be3fe5b36800b200ff8c7ad9b4019f25f315308164013218d42485615f4d102485404fad8012422be3de92e80120880fc258052580124121564002001002ac800400ab20⟩
private def b143 : Box := ⟨(70,⟨[37,23,47,1151,7933,16381,131071,1048573,100646911],[],21267647990166064618932007324746578671,125,100646912⟩), unpack 153 0x17fe463c6cf5c6f3cf9f482fc3de05f21f7b2815a42a0c7cad80040e1427dac2a0691142c865565b02c8b6b000beb358005f18f5b6841564017f049eaf6424f18f0f79d5f4450b602835840420ab20157817c19f98b180800a7d01651bd8240be3b68063c17e02fb584a1642059021794f847c07e18f8d287bc2fc31e57d1141ef4bd840bf0af60145900af8f788f857b0940f2102f815fb7b0808055e23e49e0bf2c594b49455f361017e49e2c586402fdb6801ef0bf02f9ec2017c6b04863c17ec7b0005f1a40017c3c8061e2fe2af08f966c80f785f80be8b1005f0f6000be4bd82431e0beb22c2017c3c8002f8790005f08909d253d86c05f95ec45172f605b02fc93c63df42950d6201000d2005fc11f57b0d863c2fcada011f82fc1fe07e8d3023e1ef03f3e8424afa015f05f807e7d0a80c7cbd8ad449ec003484007ed2002fca6b1141a42003f6b0140f210481fbe8017f05f127ca34616594d8c27c148b00f7850c7957ccd84a04484005f448014448403c8005f863c17dec200be6b0480bf63d8017f1b780fc47d363017e0c782fc589412fe0005f1ec1202f863d71615093d8403c849007ef6019f02fc518f8b0de80be1ef7d002fe01f88fbd86c0bf01fb682c5fc05f09f6b1817c4b488c0be2d8240bf65b02447c0be6b0805fb4bd8424afa0488f803f7b0b942fc6b0802fac84116c202011f81fe598b181f85fc13eb7b100fc17e1ec204f817cb8b0057c23e03f4c586405f08914a81ec231ea26dec25097b08081202f8fa005fcb598b0817f558dbe74011f81fe599b0280afa624613ea3be07f8c7bd8813ea23e1ec200be2244027c17ce49f160900be7458007e17f027ee3c20af88f807f31a19017c22452a16f61b51ef12fe0281bd8401790802f20291f818f98b08a47e063e66c052ff02be49f336009f23f01fe18f8d100fc4b48803f11f4b58407f85f95ec32017c7b0808003f17f25ec003f04c48403f11f063d336017f82fe13e49ef61011f03f3c8411f847c0fd160⟩
private def b144 : Box := ⟨(70,⟨[37,23,47,6143,7933,16381,131071,1178623,16777183],[],21267649171800703730467863472790477509,125,16777184⟩), unpack 84 0x1f923e493c6fee74e01e4002bc8017fcabe40fc7be74802bd840a448000ff124f9b28007e31f1625801fbd86ca4b580001f8c7cd80009f0f7ce90093c0be8d000800a09f8b08018f03f9b0c80b12101028246fe2c201457e6c20007f3635095c5880a7b1015a40053c800b2f6100c7abd84057b0008002c585416f600027d161504bd84a098b0481ac2a0690940f600483fe2c002bd80047f2b160902bf57b1285f80afbd8806b0a81a40004fbd80a0ef610bfa86d0006fe1feb3630b2cc582c06de33e31f3642ff05a66c81df0958b082fe0a49f36107bc47c2c68053e1259b180be0f7ae34002f86b0053e125ab0047c25160911f06b0a81a4250bf07b0142dec05005fc584097b080af2124162c0ea049f31e0007fc0fc63e6c400bc8002c58016b31625026245202c48812af210534840be1640905acd800958b080b716102fc1ec0a04c484bfd40efdcc68001fa4f60⟩
private def b145 : Box := ⟨(69,⟨[37,23,47,1151,7933,16381,1572607,4194271,16777183],[],170141188974615523687845321297546540517,128,16777184⟩), unpack 94 0x91e6de55e37eb3675063c97b2017d2063e2c24947b0a80f20911f0c7a9ac00bfb51ac00c7c80bef6112a6d0036f063d6e748093d52f6024f0dbee4b1a102933222af08f9498b0863c0b1a1145cc680abd618f5187c7802ca8b080c7d953a050348814d202893d804ef153e54c3e74e240bf6fa101001ef01fae2c618f152f60157960bf2ce8c18f16b16215fb05f8af6104fa8b7b0808160bf07bd62c44817d6fa0142624202bd82431e0b1a10a262c055eb2831f1a0160bf57b1587bcb2d600a348429640093c55e13eb1a402dcc584057b00495ec00a69081640031e1ef54f880598b1940f2001000589080790482916050348c0ad6102b4802a5ac05256f60031e951ef8b10b2863e2c20a127ccd8402c58402c580063d2a3df360000fc31f3245093c92af8b080f78dfd493e6c20a1ff4cd8802c58002c58402c5800f780fedec2160bf58b1582cbd8063c49e92bf80496fa006de1e781f863eac121579661f16003de924f58d085a5ec00f3d2af1a1091ec4096b0a8b96d08255ec122c7d002d662c402bd800a1fef61010014f20⟩
private def b146 : Box := ⟨(72,⟨[37,23,47,1151,6143,7933,16381,131071,524287],[],649037734495344508876692150524837,110,524288⟩), unpack 165 0x12781fa47ac49f99b2aa7861ecfe31e7be3fe3df36800fac442f97f08a17f0ff6b084f82d8407e164201f86b0063c5fe25f1c69002fc5ac4017e2d61002f9ec207e06b0002fc5ec02e87d107f8f7817e6d08017da4204f8c7817cf605036b11463c66d0808803c800fc49ac0518f0cfa0142feb7b105b3782c51ac02b56f610a3581629f51ff37d01d88fd467c8b2011f19ec83817cd62061e4007f632d80d0bf1b4402000be358004d62011828f200a34800fc17401c27b028c18f1ef7d0812c63e342017c9b8b081f825f40285fdcf61b2877f4fa00ce855efe10a11f6b0c808fb584a02fda42280bf7b00642fe3d84191b400a6900abc37f91df58d100ffa85fbd880d6c01a0beda001a402cf8f7a7fd95fac5800ff063cc3c493e6d206be31eb71612926b0808007bd6e62c200f7ac58001f93716200efa9c58403d800538b0817316001f809f55bd8400fd2f60013eab7b0009f093c6fd66c7600fd2f61283bd8000fc15f99b08044894098d0281316009f007e5c5807bc09f5b3d8001fa437f736109f007eb18f8b024e7c7bec55eb1640b2a2ca01ac582415ac00a4c58c005f7b0008003c8063c287fe62c85077b00079000d20019e40053c80515fb96b0809f5b6b1015ac2a0690001f9ac2020299f8c7c893c47e3442556f61092bd88057d0028f6102b5800afca9ec203fd64f61003f1ec202016e431ef605a95782bf99d190bc49b7ac689602fcf6214348417e07bd5ec20a97b00a1a44053c82c595d0015ac00c1e9de85e333a705cac5800be05f097b080af20b05f097b0940f2002f84bd840422d863e5f44017cb45841479080af600a93d8414da001e7a566c485e061e1bf59b194047c63e2c449e50c7adfc02863c23efa0281121091ec4123d8544adf42054c58245863dfc018f02c5800fc1731610100123cf3e566c207e49e07bee62c201e40287fc8f600f781f893c79f3160⟩
private def b147 : Box := ⟨(74,⟨[37,23,47,1151,6143,7933,16381],[],9444832165188672002981,74,16382⟩), unpack 96 0x6fcc3c93d47b20505fb584495a444a96429296404ad9ac225574037eb5eb509f1b7c69407e31eb0f7bd8003e09f18f287bdf4407fa4af62007e1ec401e4002150358004fa8f6102b586415b4024a790027c52e2c52b2af1ef1b7ac5848fd43df630f98b0847c95690817e5b6b0805f1ac2021009f358400fcd61001f84fbe8003f24f0c7ae2c2057d455f716304abd80042a18f12fa0003f3484a0d219286b00f787f95218f8b0ac27d463c7be49f1a11647bc3ff71a2003f4bc8404017e14e3df16300f78afac58c003f18f8b100af60015ec160b249f1634893c57f0140df9bd84013ed610f7809f6f01a80c7bd80057b0d8abc7bc57d08b5116212017e2c2054c58003c84164f6005f853d8017e15ac007f8f7a9ac6007eb610a59048b66b180d21053484063c0fdb4125b0ffb5882c5ac2003f6908085416c06dea31f219f6d0acb2b6028590942c840b205187ac27cfa34863cad604853d89520f2000f20b1ef164f61496c3fef61051bd841207ef60027ed4d22007f2b215096b0cd856b0941a42020b027c63d4f60⟩
private def b148 : Box := ⟨(70,⟨[37,23,47,1151,7933,8191,49141,131071,1048573],[],5192296911288699100254814413682711,113,1048574⟩), unpack 142 0x42f0f3d21fe9de33f36b16c3fe459c28bf8efb5840c7a88fb5840b200a34804a8f61093d45fc7b0850f200a358028d210a17eb610100951ec2063d447dac202012a77b0000fcf253026908463e6d7442556c44956c2059082ad816595b00595b0aac63e57c20590011a42a13e18f2d84192d88952d81252d80381f9ac00c7b8af601b787bf407ef1e00e04fac59004602b2001348002790000fcf22021e400603f45801858b0853067c63e7400e04facd812a3fe0c7bf8d40d6302c8028d60051ec0066b09c31e66f004f8e368407e0d2100fc63d8121ff5116324f19f0c7ba5f462ccaf6409f287bcd6100be3584165a404a8c78f61051ec201e4201e421431f2fa024a31e24f8b08127aa62c36144588a0ef60280c7cc6840958b024a1e422ac7b100be90f7bd8002f87908955bd800ad2201348018f71abd8004201224019f0c7b827df460603f7b2481368028790a891ec00a2242a124580488f60001fb48804d2124367b0800bef200e303f7b00084024482d4abc7fc23425013f6f2214c3d842988b00ad04fdc580dbec6fe0cc68d239ac407e93ad8829ac801fe51b5800421467901b78c7ad8cf8fa251ef90c79b4007e069100fd2e6b08299e422c32fa2051e440b67b00165ec22817e7b00915e421257b0828f61002fb58007e939ec1602bf2f624d8b6114590859358120af2126c2c5803de18f1dec2494d620a5b007f8f794be001a40b0a3def611459002af284f9b7c584063c0fdac01ef063c0fcf60⟩
private def b149 : Box := ⟨(68,⟨[37,23,47,1151,7933,8191,1572511,4194271,16777183],[],85070594272657111027004339678007283351,127,16777184⟩), unpack 84 0x2ff10bc37eb3670cde7be1bfacd881b78cfb07b6340033e83fab1a200da2ca02005abd9014d20010015a42056902805fb580047caf600105a17813f800400262c001e2423de09b8b0a415e42d9058b014f8491fedcd9c3de0af6332863cd6009f063c17b0031e2af162c09022c4022053484a0d2114348007e026400210a1e4005f0b7d080d61010820f2002f811632c4bd8890af2000f2104f8c7b893cb160241ec401e4002101f8c2241205c584a098b083fd41336002f80c7cc5880ad220ff48ad6104f9567b01631e2bd8031e24f61029e420ff48a8b0017c1a400bf0a7b080be2d80011f58b281f80f2101f80e2c001ec0002fbd8003c84147901b78047d63c0017d36f6202b585493b582c165ec36a07b1241ac228690850f205a87bcde0502fc31f63df16307f80be6b080d21503480a2e5f40502fcde0⟩
private def b150 : Box := ⟨(69,⟨[37,23,47,1151,7933,8191,524287,1572511,4194271],[],2658456229477176160563726594432653239,122,4194272⟩), unpack 121 0x5f0d73cf9b500be245fe2c22be057b10017ef61010808063c3fc02fdec2903f0d615ac87b0a80f214817ec7b0007c05f063c7bdec4a31e047cf6224358450d212543c8403c80b02fdb42480beda10a1ec0017c6b000be2dec3643e0be25ec031e05f0d7cdf423df20be063dec417e02fe0befa32af18f017e33efe402c8428d20127d80bfafa315c8d6201a424a8da00a358404013e507b080fd2358428d2007bc63c2c7836e405f6b100d2000f21b1a8c79ac290d9ac228690a81ac20200c7805f77b0805890d827d43d856c13e3584901f9ac2286b0a81a4005f0ba101101f82c8028d20005f8c7bd8800bed220ff300bed6104f883d80e9017dec0005f77b0857c017de2c043f6a0efb5896a0efb686c02fdac4005f691254358172017dec0005f69092017dec0482f8d210c787f817ed61063c3fc17eda0017cb3d8405f079085fa817f1ef7b0817c1ac2096b0808403c8005f06f61017c1e4495079028c7d85f8d601af848f142f99b2893d40c7cc58c905f0f601df0c78958d048f782f8b18f8b116c4bd80a12f2124f30f5b25f4018f11f028b10bfa408f81fc58817e50f7b68028790812f6224b57b104f829ec01494484152f60015e4215f0b58b001fac2fc6b0153c1e789b7ccd8853e3de08fd62c2a17fb25ec007e18f26dec030fb0231f1a009f283c8027c0be093c63e2c203f05f87b0808542fc0f6005fc18c5840145840fc0d20⟩
private def b151 : Box := ⟨(71,⟨[37,23,47,1151,7933,8191,49141,131071,524287],[],2596150931531536845956643824041309,112,524288⟩), unpack 112 0x49e07e6055f73650487fa178cfcd9d6682f9ec413e15f09ac203f18f59ac02acc31f16102be917b0814f21092bd84152f2059a05f98b10a1a42057d22f61029e42a097b01238c7966c231e2d991612923c845027cf6101081f849f40b352f621434840ad210956d001f81a4203f49c63dec0b067c17e8b19578ffc87bf4fa10f7a863dcf600017de442accf629031e05f7b0d81f893d84a48f21015ec0a48f78c7b68416db42020067e4705f8b048c78c3c7fcabc47d1a0127811f17b08f7ac26f000d20001f9ec001f087c15faa47ce8c01b8d0003f071a0004c3e66cc01e40a009f791017c02fdec4033e05f7b1281ac031e1caf627902d605830c5864a1efb3d84a959ec1206b0941a429507b00afa835840be0d6000f21000fdec204bd8640d6003f018f4c6864058b01b7804c3e66c207f216f6003f01e40b5055f316402562c60200100c780b1620d4bd840579080cb160281e42a06d60037e0c7ac5980690009f1dfa8c7c68c04002128358520d61010808000fc7b000af60013e28c7c58c042a023ed609007e6d0001f8f60003f1e42053d800af960bf1e1003f3580509f1ac200fc69082be07e368124fe093d62c22897b020fda945eabe31f33e201f8a0f20⟩
private def b152 : Box := ⟨(70,⟨[37,23,47,1151,49141,131071,1015423,1048447],[],81129714074933599328537303889889,107,1048448⟩), unpack 108 0x2c20c7cc59001f82bf312400f220a76d601219f02fc480003f790001f9ac013e00fd6fa001512302f84dc6943fc0be1ac1605f0da02af23f015f58b28559ec05077b0a921ec6013e2c68028d61007e3480a91bc0504c48c2a5a422857c7f08080487b2050f210d46fd68b081b4bd88057b0807900495ec32147d080d200a1e46095790a81ac0485661f1e11228f7c58405448c0579000af20501ec0b2863cfa00534896209f3585201f9a42b721ac21fe31f2a1ef6b0827d4b6b0093de4a7d0050f2105112018f0bf51ef2d8120be2dec4126d0829ac0246b0851a4202bc8120be0f61303486c41ac2906b0cac18f6d0023e15ec6017ecda000f20b2818f7b0941b4002f809f7d000d21017c13e6d008fc5be6ac7840bf0af604d825f58b10bf8067d62c604ac59004002024f007fac58c0a79014063dec002bc8406b080800fc12f6101a4005f069000cfc6634801e4002f86b000be04fb58005bf2b16103f01ec20348142df067e62c65027cd61003f358013f9ab162015e42018f57d000ff2562c8007e18f7d0001f9ac0007e69007f809f2be80a12f6029f58857f31a0⟩
private def b153 : Box := ⟨(72,⟨[37,23,47,1151,7933,8191,49141,131071],[],4951774374591658473234399907,93,131072⟩), unpack 135 0x57c47c509f187c699222dec217e116fa000f827c17c0c7be8c09f0af60027c2bc8003c8401f92f6004f82f80c7c58e560c3d62c447f2061eb1610bf8127ac58c05f0d6002562c602101ac2021015e41202f8da01ef010fac58803c8160af6101ac2021010047c07bd62c202f83d82d521878c7c5852a0ff3580b10c3e634413f81ef58b1008016af601df0157ac585477c2a7957cc68405f0d21010007e6063e34217e0af86deb1a3015ec21497b100d2001fe2bd8404005f127b0824f6018f05f027cd601ef09f05f061e31f16201fac0fcc24f1ef8b097f9647be31f71a117f23f057ea91f1622c130f1ef8d280d20b017f958b301f830f25f97f2145e927c6864a5b581641ac050690242b580037d0802fa1010a80f60002fdbe84067d0808422cf60105be84097b0a825ec2504c580a0ef6101ac202100f2030f9023ea3df1a102b48850d60242bd8002f96f6201ac00348540d212c83d80a7c08fc27d63c403481447c48f7be8027c51ac005f0bf0ef6090ff05f07be3df16200fcc25f18f8b1a849e4417e057b10485e42090c5800be063e5ec203481407fa5ec4013e57b1015a40007e979080d202896b000a8908bf91f80cfac6809107fee34200cfac4842fe033eb16102f818c7c58c05f07b000be1ac1205f0d6018f01f996f622ffb01f8dbe5ec211f0df863c17dec80590d84f831eba02c27ca7d1805f2c84a16c290b6101080d20017e07e49eda101a402fe01f92fa1010017e2b68005f04f9ac0b0863e5ec2485790d91fa461eafa0⟩
private def b154 : Box := ⟨(72,⟨[23,47,7933,8191,49141,170347],[],151116427158172109212877,78,170348⟩), unpack 71 0x2fe607e359405f1db42a0b60905f031ed640435840690484b6b102f8736d1017c49004f82f85b01419f96b0a819f96b0831e316b1054b001f925b0021b59004017e02d6000b48402d61001fb58002d215036b05a98b6128590817c2c8417c16c0a11f027cfa45817c6b02c0be1ec6a90790caac15f7f01211ec0043d82c63c0be0f7bd893616bd8847c50df420bf003f7b082f80f202c877b0850dec4001fbd80017b0808406b0a81a42503d81212dec223e033eaf6105f801fbd8c2fc017cf20017e4b61524b60505fd8d60918f02f833ef62021bd8d40d600bf00bc8001790a80dec16a31e33584a91a4005f89742017cb21482b220bf28b6028590c945b0017e2358402f8d21918f017cda0⟩
private def b155 : Box := ⟨(73,⟨[37,23,47,1151,7933,8191,49141],[],37779328566896250682717,76,49142⟩), unpack 84 0xbfc67c57c93e485efe502f811f6b12818f96b105ab684165bc12a1740031e0bed610b56b1282c80165ac2a124001f01f88fc3fc63d47b1823e07f26b1017e5358a412dec1602f8d614826b085f82b58005f94f62b18f017c7b12415bd813609ec20be0b7b0806f610108079000bf29fc01df09fb51ec408f9427c49f1645817c3d8c057908079000af20141e420200f7817c5c58e431e0abd62c32a18f0abee2c29559b40042af98b01610f7cc5842fc0b716302f81ec017f01ef58d100af6118f04bd84a0d210a04fbc8077c0a1ff160b05f06b00c7927817c31fb8b12c212fcc58805be37162000fde400202ff2819f98d082fca368163de05f12f8c7c6800bf00fc31f16100be0ffdc585412f2150b97b08255ec2053c8414d20047c0fe4da090ef81fd88b11423e93d8463c3de0bf53d85602f863dec202bc8805790031e15f40508fa48b08f780bf5127c58431e02f971612415c58417c055f3161162bd84013eaf600c0fc690d877cc0fc63cf60⟩
private def b156 : Box := ⟨(72,⟨[37,23,47,1151,8191,24571,63463,131071],[],19807188458916598023239298487,95,131072⟩), unpack 142 0x21f5e8f7a897e2c803f03c8c0ff0af6105f01ec002bc8455e345f440201ef2af0cfdc5f4207f20d6000fc4bd8415f0af6007f964d8b2813e2dbe84292f6004f8a1ef78f107fe2562c42fe06de49eb16202f8358017e0afa00a1ef97b1001f9a42a06901278a1ef97f012097d62c447e025f58d09600fdec203480286f6130f3cf286fe02af01f80c79cd903de45f12b36223f483cf30f59d1017c0f61010047c0b1a100b16150af85c58401f92f6100b121001f847e2c209d05f8b01250f7dc5882827cf615008fbd807bca0ff0c7cc58405790063d20c7d66c453ed9f2213cafd67c45801fc584017f6f6005f943e80928f1612af2857c38d080845907bdec025f858cd84bfc0959b085f88f824f2c5803de0919b097f863c2467c004f8aef61037e0bd8405790817c1a42a0690013e28f7bc58401f838b0828abe62c202bc8800bf7b1281a440202809f3d8003fc93e5fc0035802be53b3d8541fe2463e2c418f04f8a8b12863c13e22c40a4c58049431f160007e1121052e2c1249e0ff1463e2c2504f8b8b0801f93161003f1120915f06c19f9b1943fc4ec58818f09f15e2c4a0c784f8f162015f062c401fe2c58002c4840be0790aad23d802457c3162050ff4c5800a989082f88f84be8001f838b0807f8316100b12105f0bf03d8240ff1762c2504f878b0801f8716100ff0634217e02c4840be07b0143fc4927ecd8850ff25b36150abc27c3cd8800fc1cd880a24f99b080589105b05fe2c602be13e07f7121b063c13e07ef60029e469057b02429e42011220b481fc5800c7ac27c0fe34090544801245840a4484050ff99b005b1ec0161878ce8477c02af59b0817c13121b0162c32a1ef18f03fe2c003de07e1cd84063e419b0824599082f88f848c7c582ca2be49578cfce80a1fe49b361b28afa493e33f3a0⟩
private def b157 : Box := ⟨(73,⟨[37,23,47,1151,8191,24571,63463],[],151118008246802099802697,78,63464⟩), unpack 95 0x1ef1ff2af515fbd940c9deca00bd800ad63501e40056d080d20503584040a1257ef1a358062c92a093ecf3e2c0482af58b08525ec000f7ac58403c809058b082f921ec0b00c58c9058b0850f61501e4006ac58401790a80f2159585fdac048d58b082f923bd81463c0716200316100c796340580c5849058b0850f60029bc880a6f61501bf84057b0482bbd80146f2190a77b00a676b1051b5882d5ac405b0016400b57b200d6002b4800400597b100800412047bddec25037b0a87bc1bd8403de2f6100c782fbd840ad2000f831e33f26d10b5358e451ac8512da0015e423df20afa0285b0141a402d4da1504bd8920af60281bc82428f6228358450d20284bd8403c807bd7aa6b0cd823d8cb21ac414691051a4002055c8d610a35840405916f621643d844a8f610a1e42a03c824b60c7be80b20f2192d87b04893cabd457efa0⟩
private def b158 : Box := ⟨(71,⟨[47,7933,8191,24571,94207,131071,170347],[],40565092427163403879003453099093,106,170348⟩), unpack 78 0x43e9d0ff57b182be509f3f8c03f0791003f0f6050348417c0d21010003f0891801f88b0003f08b02c81e4217e507d0808004f807efa1003f1f4162be0827dec831f21fe007f165480fc22c2282240901f8d8b08a08909408908af9643e8403c82c63d427c0ffc7816a13e11625483fc7b08084504f8f60480fc22c36509f08d01427c1161501e42021007e1e40509f07918a13e1ec4a027c7b080790008417d20fa0b284f87b0a403f1ec4007e3c80504f8f605487f87b0243fc01fbd88509f0f214807e3d8800fc7900a09f1ec0a90ff0f61b1427cd614807e6d0801f9a4031f21fe09f4161bf0c0fd1a2483fc14688504f88b14801f91222920ff458417c045840405013e458417c045814b04f9161001f91a0b2827c45856c31e09f22c24807e45845027c8d0141fe027e2c56504f88b0ad863c13e4584900fc8b08a04f9160901fe01fc585207f807f1e0⟩
private def b159 : Box := ⟨(73,⟨[37,47,1151,7933,8191,24571,94207],[],77372818089593559003583643,87,94208⟩), unpack 77 0x7bc487cc3e4f632743fcd6209f02b7b1a84f82e3c6509f0b8b1003f0f60007e1e41631e37e0b16111f59018f8f1017c0f61010585f943e8162be0b16200fc263402feb058d000fc0f2218f01f89790803f0f2301a41200fcd60015ec2a03c8428da0504f8b7b000fc0f2151ef09f16f60121fe31eda10a13e690c801fdbd84a12f61b02bc84a12fa201a40a0690031e3fe37e55ea8b1007c487f8c7aa2460a13f6f22057ca13f6f61503fc4c589604f8b1625481fe458447d5211a0003f1160b18f027c58b0a403f11609057c03fb8b0940ff262c231e503fd31a010fa43fc63d5161b10f9427c63c55f3a14857c03fb1ef9d08a0ff2463e742003f266449037e2cd842fca0b9b0817c08b024b0df966c223e52418f9b082fc15161017c1161008900c789fd21fe3dea9b001f863c7fc6fedac2a0c78dfdb584487fab4883de90ff56b0c863c03f3d88a90f62051e44a487b0008014790a451f4055813ef61b2a47f00c7927921feaf60⟩
private def b160 : Box := ⟨(75,⟨[37,1151,6143,7933,8647],[],4612045674651864887,63,8648⟩), unpack 75 0x1475b103fc25b112a59089576b0851b5840c7d8b58416dac20590013e31f66b0857c13f6b61007f2b2118f90ff15ac53603f1ef18f6b10a4b484027d5ac20202c869088f8a31f2d2102f936d6216b2de205358028d2128358423ea1bc024ad61b24ade0284f8c7adac20a69001ad880b233a8d6c40ab23055b002f84d02895b0808077c0ad841564202f924037e2fe09fb35840bf01fac8813e22d8c0b2002c880be16c005f0b210100085409f2d807bc13e0bf66b14d857c4da211f590d6202f835840400bf28d62010017c1ac20202c83fcd610a09f6b1000fdac0003f690800fdb4007f9a9bc2034880be0d2050bf06b001f8bf83fd2c0b096c24acd6107fa4b610a590a81a42284f8d211427d6da0⟩
private def b161 : Box := ⟨(76,⟨[37,23,47,1151,6143,7933],[],576572380513318601,60,7934⟩), unpack 70 0x18f12bf91ef378867c4aebd9403e55e65be363d9827c29ac80597b080d2001a40a06910f7831e56b0a41ac20590851a4001f92d60509f06b0807e4b58007e05f03fac457c6b093a1fe3d8546fd62be3d8049e24fe6df245840fc3de4be43f67b0a83de43f67b09578b7c63c6fe4f61162bea7908f78abcb7ec57d516018df96d620647bcd620631f6d6209f053d8807e24f62010ae4518f7b149457d6d612972d6025418fb8d0801fc9ec0053c8007e12f6100fc1e40172de1095690c829ec401e42020482be803a8c79ec2a37e0c7d9ec205691015a4200fc3c8801f8790140f20503fc97b0021fe1ef6b0810ff24f1ef7b01c6fcc3ccda10c26b0811ef18f3d840fc38c7b58542dac3615f25ac205690aac57c97b0347bdd493efa11c24f37b0831ac009f⟩
private def b162 : Box := ⟨(71,⟨[37,1151,6143,17293,126943,131071,262111],[],5070626778759630934846946548703,103,262112⟩), unpack 70 0x12a79103fc953d86c07f23de31e458c0c7a4b164281ffb09f8b18bf957849ea13f71a205f8f7863d48b002fc7bc18f166c402fd921ef9b05817c7bc31e0bf8b04ac19f57d0160cfc81fc5840eaf600c79257f0828f2302b588040020051e42016242063d258d001531600b2bd85561ef04fbd88296f62015e444863cafa02c1ef2c68140d222c86b0850f602c83d80a59b4031e01f8c3c93ee2c4918f2adec23be2acf6102f81ec0b9287bc57e2c32518f2dec003fc87e55162009f518f45880509f8b12863c584fc58004201e4405f03c84172b16002f81120001fa62c2000fe240027c6fd463d161003f18f4c584003f0ff8b08121ff16100f2048a22420be0abe571622af0535f98d08c7807bd62c25907b00127aa63c249e063c55eb1621255c5843de2899b0960abd1fd674090f794fe003fc95458409fb2863e2c200fc2242007f231f71a0⟩
private def b163 : Box := ⟨(67,⟨[37,8647,49141,126943,131071,1048447,1048573,1178623],[],87112350204518391658355347008185370746627,137,1178624⟩), unpack 72 0x1bf18f35458c17c04f987ae2c41463d6f61029e4061e3be36f01fa63423be02c58417f618f162c402fc863c7bdf42059791028f200481fdc5841207f71a002fcac93c8b083dea918f7d0812f62015e4402bc8401f844840a98b0a81312104962c001624001e4201624003fe458b1801f817f160031e07e13e4680027d42ff1a2051e4201e40003f05fc58540c79579e2c8a03c8c31e58f7abf80a12f6028262c16097d0a415ec2482c680c3c24abc63c602bc8405448055e1493ee34401e4001e4658579000af20161624002bd80a2cf6009162440bf0a44840bf0b71a102d62c322cc3c93c634449e018f98f1a415ec01ef0b58d10dbcb52bf98d000c79b788f9bfacd84120be3ff7362524b45892057d5ec0149458405fc3fd51e0162cc58031e12b161063c2567400b97b080af2102562c122fe2cb160⟩
private def b164 : Box := ⟨(71,⟨[37,1151,8191,8647,49141,126943,131071],[],633828723464772864956862755839,100,131072⟩), unpack 73 0xaf847c7bc64f6204f92782fd8abdec2063cd47bdec417e07f98795f44034840690815a40900fc23ef6117f002fbd8417f615ec4146b1122b58012d6101080af2002fc83d8428d6101ac202100f20122bc8823e2a5e4205f831eaf62001f9e43203de2f62015e44503c812058b0025ac20569080afa000be4bd8406d0808404123be595ec0a2be11f1ef4a2c320ff2af05f18f22c4509f24fdb22c401f007e31f21ef8b0877c43f6a18f8b088f877d22c6842548d196284fbe8803c8002240a127d012785b22c56a018f8b14a831eb7b0da926b0829a42146908080a07902429e424854580a55e13e49fb68b081ef03f18f945843be18f21fb545845fc3beb92c5840be0bf057d162005f1161b0a22c217eb6055f1e0005f07fa2c23de1413e8b085fa80c7a2c231f6098b1120b12000890857e40b360⟩
private def b165 : Box := ⟨(70,⟨[3967,8647,49141,131071,170347,262111],[],2535310310005804706651484435791,102,262112⟩), unpack 76 0x5f04fb48c1a9ac80be069102f87f8358d249eb56b0d9526b096b231ed62125690029a42034800b2200fc59080fd231e6b0003f1a40b09f0c7ae8403f164203f12d2102b5840412007ed61907f86b1815a44b18f5935849b55b0482b58003f49ac2594d6002c84504f9a40a04f8d6101a4002305f901fed60007e3481409f1ac017e08d6102f8348404320af80fdb4004fed81fb58401fc9ac3223e0afab584a0d2102f82fc6b0805f1ac2035840420201ef027f6c0fdec406a7b182f809f1e40a03c8c1b2f6100f2100d6240020001f9e4404bd8403c8402c480042a487b005f811ec205f03c8405f0790807902c03f93d8645fec1bf57b09521e4205f05f87b1005f0f6100f610108080017c7b0a80f60⟩
private def b166 : Box := ⟨(66,⟨[3967,8647,131071,340693,1048447,1048573,1572511],[],680564749028196600194380239223254603239,130,1572512⟩), unpack 73 0x17c079102fc8c78df8abcfa30f79427c93edec658afca9ec2496cf620a96b004f8ab3c845965f440a3c8005790d8a1ec05857e551612c47ea31e8b10517f4bd803fc928c7a2c20522480112000b122000bf120000bf120015e400162420017e24018f16f81f8f7cbd84b1578c7abd86c549f440b2d62010015a400a97b1008005790090ff18f6b10509f34882be509fb6b006fc509fb7b000d210509f3c80487f9ac41469103fca13e31ed6007f8a13e31ef6001a420a13e7904863c01fbd86ca31e37e3d8ca487f8c7bd8c027caf2109f0a3d80013ea8911851ec01fe1648b08079000df81fcbd88057c7bd5ec42ca7b02804f9ec0018f57b0d815f405487f8c79ec403fc63d4f624a83c81404f8f6001bf24f518f8b11208bfa2c0009f2c584007e458404201e420a0bf79024b15f6b08a1a421521fef60⟩
private def b167 : Box := ⟨(69,⟨[3967,8191,8647,49141,131071,340693,524287],[],83076962887468811735936655116322863,117,524288⟩), unpack 75 0x2c57c17c7bc13ef620f7a84fed9ec803fcd4f6500fa809f1ec201e4001e4201e4320c7807ef6001182fc807fbd8000fc7902809f1ec017e047b0817c0f21010c963de43e07efa02c07f27b1c8bfac37eaf63017c1fe18f7d0017e50ff3d8431e0be04f9ec023ea2fe91ec2017c3c8023f215f53d880bf50ff1ec017e28790805f03fdec3202be07efa102cbc8023e915f53d8447c93c5fd2a7d00c787bc07ef2f624d857c4f631643fc7b182fc81f409007e7b00284f9ec49007e7b01201f9ec02c8791047cb23e84040a2fe9b1fc02c8790a93615f7b02c31e357b08bfa5627d08549e4205f857b100bf21ec0017e47b0814f600c780fde4f612c6a7b088f9223d8414790817e29ec202fc81fef61000fdec201ec2a03c84a04580a13fb63d885fca13f63e86447c15f53d887bd42fc1fe3e802fd40f2100be1e4031e01fbc9ec2b0d4f6111f4847b0850f2102fca3d8405f90f60⟩
private def b168 : Box := ⟨(75,⟨[37,1151,3967,6143,8191,8647],[],18891014080713258303683,75,8648⟩), unpack 122 0xd29dac60f786dac42e4d620953c85457c1efb94580256c20ab2148569094934845b18f96d0018f9b3d842be1ef90ff6b08284fb48562be1ef509f7b0a43fc93c63c7bc0fdfc2284f8c7d9f432057ed5ec43dea24f0ff93f8047d449e42020083de31ed63047bc63cd621bf0c63ecf6202b48ac07f23de18f7b0a42beb67b0483fc63cad6000f81f8e31eba1095b102ac893655b00c7cacad612a463edac20b2d602c7be57c009278c78f79ec20ec57dac40afa43fdac40a13ed22487f807ed62013eb62befa200ff81fbd8000fc13efa0243fc63c0fdbc031f20ff00fdec4504f8c7d9ec4007f27b0a8027de424857b105027de4458a45800ad211256d0851a401404fc48405790895abe8404201e41200fc63edec249ea61e15fb97f02d413e3d86c31ea09f1ef7f00284fb485415f487fbd8008d2191ef21f0d8afbd8027c23de5b00f79e7b95799bc447e10f78c7b58c2fe3b358c07e24f11f18f35d1005f2c8c912e880b200a59082ac8018f05f95b00f7831e0bf2d611226b0829a42056b0815a4160bf18f15b0a40be34883dea31ef2d631226d100d200534840ad2002b48823f25358405f25a420be06908027dac2003f69083fe401fbd804a9a4205f94d6100be34856905f358031eb356b097226b0895348418f4ab68406901463de4d6117f2dc9b40a17f59ac01df1d8c79ec402691817c63c6fc2fc93c43fdac207f90df88f92788afbd8149fc77d631e7b001f8bf9c6fd6c3207e2fe1bf5b0063c616b093f863cc3cc4fa0⟩
private def b169 : Box := ⟨(73,⟨[1151,7933,8191,28411,34591],[],18890022039952107984721,75,34592⟩), unpack 93 0x8b231c27c63d6c41fe31e14b58c2bea13e358447c17e07e35840690027ec6fc57b1807e0f232c8df8bf87f9ec417e017c7b1831e288fbd800be07b1280f60010a831e93e84cb0f62081e440a97b0a80ff4bd8431f249e2bf801488b0040f2104922c120be07b0940f21903f017f7b0050ff09f3d84027c0fcf61003f1ec091bf50ff1fc217e02f87b116953d82417c0f61281e43207eb0f604d90fa8af9ec22fe288f84f9ec405f03d8805f24fa0501e42a03c8403d8404202005f80be3d8805f07b0807904817c1ec213ea07b028c784fd8df8f62057d427c7b088f817e07e3d8403c809287f9e4400fd27b00bf8a23e13e7b082fc01f9ec202f83d8542cfa001f81e421427c7908bf8a13e3e800ad2191ef0ff18f2b58004fdad8401fcac86431e03fb6b0087ec47bd7c22be29db58813e0ff2b58c01f8d2105f0348540d21503481404f8f2105f01ec4021051ec209b7b092783deb97f0280f21501e4001f8690800fda420be06b0287f84bd88a1fe25ec3218f0ff0dfabd84a09f07f9ec2001fbc8417c07b05a8af897b01622be49ed60⟩
private def b170 : Box := ⟨(75,⟨[23,47,1151,7103,7933,8191],[],147587758122745562603,68,8192⟩), unpack 97 0x97e47bd53c63d5b4427f530f1ef379003f4ad8643fc2b58940d2001a4007bc63c5ac8127ae5bc005b0a8490a82c84043722ae800c7c9ac202bc84031e2f62015ec56003f7b001f85b78016af61010ac831e6b010f818f93d8546fcb96b0c86fcb57b09457d727d0893ec27c31eafa1063c0fd27d000d23013e5b1001fac8540d6150348000fcd2190ff007e7b000ff18f96b090f809fb57b0a8df8487fc588a1fe0f7a63c3201f84488a0ff251610bf18f0511f8d01522be5c58447c29316102f811610100c783fc2cc58409f058909207e5a2c2240fc7f000ff0c7cbd8005644059087f809f358007f85ac0d255ac601f393f9b7a9b440927d9ac612788f7db68805644059048b16d00af83b57b103fc18f957b100fc91e4207f8a7d0580fc922c404f80be4580a0ff02fd161003f1160915f07bc6d161287f831e98b0c81fe0c7ac584a09f2d161003f262c201fe2c5842fcb00bf1e0025b087f83358404403486d228f7bd8447d405f9e4205f097b080af61902be81413e59ec00493ecf600457d6d62021feb611bf093c43fdbc00457c93edec0394d6107bccabc63db422c56c2162d60⟩
private def b171 : Box := ⟨(78,⟨[37,23,47,1151,3967],[1],140805403082679,48,3968⟩), unpack 135 0x67da63e2aa700f881a4603f31f124f0f7dcbe880be0f7863e55ec20be18f5c8ffbd88495ac2146b080d6124f0bf96de002fa5ad6053b0cfad80cabd3bc7bc57c410b2203f824885258809f2486d413e31eb2004b082484256c0a925814cabc3df6d6102c8c592d86415fb5b084f94e6d03564abd743271bf18f5b1d863c657457215ac64a8d604aacd602a469002ad85522d842cad80027d5a47613e00fcf64281e42013d8803c85641ac001e42a06b0240fd619f7d000fd26bd81207eb1ec2027ca7d003fc09f56b0a827c358801fc9ac1201fd9ac250690829ac203482c57c3de13eada04857ed6c2525642a03fe5ac2013ead61003f358406902b64b6025f08cfa7fa99957c7fd27cc4ca70cf89d4c63de7530f5d0862be49eba10231eb6115f07bcedb4205691027cb56b00c7827cb57d0807e49ec1a57ee35309815108dc7fc4c601ffd71a987467cc4a613e895f98c267d153081640a3ff2b19f6b10abd764da22c57c7bd74226d6c207e48d6006fc31e2d63031ea6b186ad809fc3de18f531f7d083fc31e56b0c857cb67b1141a44020003f3580a079082fc29ec202f897b080800fc5ad8031e0ff2e800df8c9ec05d92d80b2b5b01656b60b518f127cb58157f433e27bec631434800b2012f9854c0034804da8612892005590008004005902df9847fd57d8cc23fe633e5715ca8c797400b54c208a2103f0590144b480a164050b202834819fcc23feabeca0370a2800b20⟩
private def b172 : Box := ⟨(75,⟨[37,31,4603,6143,8191,8647],[],590364747266428698607,70,8648⟩), unpack 87 0x14d2305358463c09ac2905791684faac7b100fc91e4207fc8af61005f1e4607f817cd60122bd8404000be4c5807bdc0fc922c4918f21f1ef162c60be1631e17f162093c9b05f8b0031e00bf160009f522c6482fe58b0812f6100f21049624002bc845047cf6101fe96d0808000fd28b08031f316200f610108044800958b080959b008f9457e41df8b1017c09f1ec6482feaf60017ec3bf2fa0017c63c13e7d0009f5047e2c200fd631e17f161031e017e2c0327f127a916100b1220bf80fd61ef8d082f925a2c325858b1014f2212a3d8009f5a916029223f7d048bf9679e58d058afc87bc58b0345358463c25b58c08d6200f2001080d201bfb692f62d0ff518f63384fa87b1807e0f20181f87bc7b058c0fc55e1ef8b08c78093d62c00ff518f61504f822c4504f84584901fd9161009f522c2007e4c58402242a6de0c7931e09507f87bc8f04e87f8245853a1fe61e247801ff215ec40ff90af61907fa98783df1a1007e1e4402159018f7b0003f49fc1615f90b1605b68d619518f0d6005f0cfa4d60⟩
private def b173 : Box := ⟨(78,⟨[37,23,31,47,4603],[1],4400322071091,43,4604⟩), unpack 114 0xafdd3fcf7c54d462e4130925b0b853586c40dfb5892e0afb58827c007ef6201f84bd8540d2195b07bdbc003f097b1281a420be06908084915a422449eafa007f82bd8447c0cf95f402813ed221409f6b0a8027df4202bc8540d209140ff7b025c0afbd8546fec24f15f7d0084908164402b6302d88042a069000d21509f03d800b6109f0358002d6038ab61185d0822d8418d6150ff06b015f98b9548ae16c2b0b611ef01feba028960952d6c04be2329840b2004900080040602f8d223df3017c63edf4401f018f957b102935805fc5b2af3e814d65b03817e2ba15702fc63dac21ff14ad8892ad88056c605d0016c403485427c063dec0a0b6015f30f2af05bc00ab61015b1016c207e24d2000b58033f255b0927b4aba10c2b620c784ba109f026b100fd23481427d61ec2a09f0790807e918f3d8403f48c79fc043e185b401ff119f31f31a43fe62532a545b05ca92c172a18f5b006253087fc4ca6101007fcc4a6028590140bfb690140bf590142c80a0d2028590140bf348217df4c4ca301000d2004ca60719f1ff14309449000800b20049000800b20⟩
private def b174 : Box := ⟨(79,⟨[37,23,31,47,1151],[1],1100319509847,41,1152⟩), unpack 99 0xaff45d55c01f25756c40961049087f895b0062be9a001fb80be5920315b200fc2d8d4e95b0024800b200491024840b2150ff245fdac048c796c0127896c41278f7e9ac41bf0c7bad88046152420be1242152c001f924000fcb210c780fe574031e37eb35b0a89348890ff2b484509fb358400fe5ac2013ead6005f487f9642b509f18f5b0d807f2b612827cb214807eb61145908a95b080880440200100088040034814b2d800fc248640fc760055e249ed6103f0dfb56c3207e15f4b00ea5b1d87bc9e007bcd3444aa58012421fe257406096461496c431e497420921548b6006fca6b0d90f8a6d0017c6b13580274b018f9863ed5ac407f689d6c009f05f837c1ffa1743199633eba0309603768a988a164051240e05f88c7b5855c0f219570c78ffb580056433a08f8b581da9fe7be2c66d70ff8a9852a2c800b202834800b2002c800690685d0c0020⟩
private def b175 : Box := ⟨(74,⟨[47,1471,2663,6143,8191,126943],[],302232399625711908238153,79,126944⟩), unpack 87 0x32b358cabc93ca91df7b12e463c17c7b1829a42614d6101a4411f24d6051df0c7adb402827cd620903f6b1808014d2005348440d6101a4226cd610b269096593d80284f9b412524fb15f3f88a0c7cb589615ac248ad600c796ad612d2ada02921fe7d08481f9ec40a3d8004090c782fd8ffbd8c14d213146b080d2208f8a6b005b358423e49ac20a69080bf29ec0283fe5ac22407ed62010051a42248d6101a422d4d610a3488929ac2143d80928f605121ffaf622863d2d615856b0922b5801427ddec21607e6f61005ec2258c782fdec20348804602001000802be2cb58413e0d6200fc348801f8d6100f20007e1ec001f8690803f0f600f7964d622431e2d6005969100864017dac02c8d23125b0052d840b205126b0829ac20a6908a5b58028d21558c78df9b58428d2190a1fed60⟩
private def b176 : Box := ⟨(73,⟨[47,1471,2663,3967,6143,8191,131071,524287],[],649038059172275805924874796229289,110,524288⟩), unpack 175 0x2af09f0c781fac8fe2c80dfa41feb16201fe18f1bf03f8b181427d163031ee61e7f001ef542f127c7854063e6e2c6003f3c80013eb69b0014f615009fb7b04800fd16111f092c584007f609f9b0003f487fa2c60954586c18f28bfe3c12057b0a80f6104dbd84287b0829a40603dea1ff1a19018f24f03f8d0a858f7a344a02242512274001121016d320003f04fa2c4a03c8654063df402004fc5864003f8b0a808b1481716228262c2029361000fd33602811211413360285a3400af9413e8b080ff18f1bf03f7d0801f84f9ec4035840420b57b00007ef6100f6101007bccfe42fea8d182827c7fe2c2a094588487b0850f210511207243d840442927b0003f49ec01457c13e57f163904bf60bef6111f00bf3d8817e0d6009f11f06b0082bf09fb1ff8f111f872af19fc7882d5316105112148a18f7d02802fd123285f815f7b007fa85f83d8640be0f60288f80bf0dfcd801a07ef6191ff033e07ef601ef1457c13e8f00bfa6c0be458c2c57c0fdf44003f3d82c284f9ec00bf283fcf61017c15f09f7b1007908549ec20b5468001fe07ef61001f9e40a23e4857d1621ef511f2487df42b02fa457dec448a1fef6000f2002fca0ff458405f0c78df84fa2c200ff03f4584007e448067e90bfa9bfc5881413e4bf1622c285fc58c28efa2303688044092d60044bd800420897b0006fa1005e420062c0e287b08458bfbe809005f8b0851dec20358404202021f0c7897c07ef620bfb017c7b0c82f963e80b0cf95ec2016b1805ac40210100084040016b0808404000bd805fcb02fc92fc58c1ef58af81fbe88480fcf60b0a13e7b002fc07fabd8405f057c27dec200ff03f7b0800fcf20511f242be3ff1611ef511f2487df401ef03f05fe51619590f817c63c97e2c60be013e78b2808540c78fa0905f03e80009f18b158abc01f8bfc680c005f8b0807910951ec009f2c7b080fc91ec201fae48d00013e3162b001f8bfc58414790a859fc06002fc5843fc40c78f7bf84127b0000fcf61010940f612963d84247b0828f2148162c0143fc13efe1009f01fbe82d5237e15f1ff8b08f7daa457cfe0⟩
private def b177 : Box := ⟨(75,⟨[47,1471,2663,3967,6143,8191],[],9444836889904911180457,74,8192⟩), unpack 75 0x347bc87e56d6300f8a13e1e4803f07f9427c63cdfdf4401f863c6f6101fe957d1001fa5f4000fd27b1015b4002000fed27b180ff29ec20be03fc17ef6018f087e54fa111f5247b102fd435840424acd611526b0800fcf20511f127b0817e29f42053c8540790037f253d842fc50f23001fb4842fc0d6101a42a06908a1b4005f069080be04fb585600fdac0a23e48f6007f9427daf61504f8c78ef6202be09f17b10c3c09f01fbe802fc10f87f8be82c03f18f1bf37d080ff509f3d88027ec0fdec601e40053d8803790806f6100f2202c8c7c5800fc027dac0a03c842fc07b082fc0af87fbe80007e7b080790a80f6001fea13e7f058afa84f97f8f79f40152d2258afa92fcb585521fe18f3d8849e509fb3d88017908549f4402bd800a7b00165e44053d8063c4a9f4018f284f9dec22c0fc6f61004f8bd82562be25f57b0a562be4beafe0⟩
private def b178 : Box := ⟨(70,⟨[1471,10651,16381,126943,131071,524287,770047],[1],1329228176725979446711561685758364307,121,770048⟩), unpack 139 0x1c621cca2d731ccc05a33ee6403fc0be3d8403c800cee63010804480e08dcc4002fbc842844874b207fbd84e2827dec21803f7f08125f4207e03c807047060002fdec05167b00168cfb980311ff3b9840867cdcc201e401cc75cc801ec024be18ffbb98c127b01a38b98c70ce6200f6000f6000f6000f600ff8233e6e60029ec0053c82401f8f60710cf98e61051e4001e403d10e63385a7319ef8621ff731801f8f60003f1e40007e2241605f855efe228348850d60141ec09017c23ef61240be127c68005790008e231b433e2e62141ec0482feaf601319f68e61501ec001e400b98e61101c42503c80c75c3991c311ccc64be15f85cc818ec22009f56b0004fab4804ed318400fcd2049f0cf8afc7fc30631bf8c33ee83280cf85ccaa03d80040020010008016a8b00013eb12000f2000b12070c3884007e79000448023fe31f25f3730e85c33ec600262bf75081c5cc201ec0b216f60370457eea218f0a3d88a07b08081228f6201a409504584504480b2b1ec201ec4905f07f863dec001e42951ef07f863e2c3a5027d71613803f4c58430c7d962c207e1ac8b09815ec4021010040fe0051e400a3c802731cc7200fc7d01811c440a3c8014790028f20900fc3d834c5c4be7500cf98ff8b8e63688cfb99cc6062711a825ec201ec202031a2730a429ec0053c825601f9ec0e7bfa23fe693eee00eb98e629007e3d81c233e6398000fc7901c7fcc4c7cea0⟩
private def b179 : Box := ⟨(68,⟨[47,10651,16381,126943,1048573,4194271,12050431],[1],42535302656495001304559005167945837033,126,12050432⟩), unpack 105 0xe182e66180b99467c20dcc83d7115fba8818bb18418bb28050d20180b88403c835c7fc4be1731ae463c7bcaf60098cf87fd8c001e401ff119f25f1ba800173180800171080d20315f9bf8c7c5cc25069002184430b98c264be2ed651851a40152d6224368c0400348814d60051ec003484147b000d6201100800400210100a1a407a118c01817309823b984040e106e6101012f982773207fc11b98c02711b86257e73148b63de7b09449ec2053d8403d840420a224032bf0e9cc248ad200e62730280f2030ff9c2e62687fc46ea20da2c61916ad6092d47b028c7ac97b00185c42a09790067cc1d7311867c4fae6208e67312a4b3d800a790280f201ef98cfe89dc1a57e67be277509c5a3730a825e40304ee60060b98c04c623816308b43fe6c614946908b2b58804402001000d220534801479018cf897c4ca0013b988cd125f3a8406900081c10dcc202019f7125f332843058c2609d84203480e185cc2e30867dcc202019f7182e60⟩
private def b180 : Box := ⟨(70,⟨[47,1471,10651,16381,126943,131071,1048573],[1],162259354887223958391315402534153,108,1048574⟩), unpack 134 0x57e633ee2abeea5d188c633d0b98c8e319f1d63100d2001068c7fdc58c809b58c6e1ff08cfb18820c202bf30cf875cc2a916f600b96f0815a420957d002db580a0d2105358404026d19f25f63196563ded6102b5880ad2001a4010dd8c62cadac025f11bb28011bb180b21a40056900c7fdc467d8c4a48d60308ff95f8cfb1842719fd6308a1a40007e690011843a3098c219f11ff331845ae33e630941a40d1898c2d31f313281c33e60ba987a27630051a4049e17e31ea0efbd90655ea08fbe8c042034800f7805f8b1018f5262c2a24d2000b12209f0a3d804803f8d0ac0dec121b1b4250690808160af2051ef592fa24aac7b10ae1ec47609ac2283c88b525ec0a9063edfc001ec201e4033e5d5b584e25ac218ad6100f2116d27b05ca8c7843ef632867e4da2053585207e0f600df9e4da258af9a9b4201e4002b2100b580abe5467c15f7d11d826b08a0f222543d81520fa00027dec4002fbc80b007ef61000bf1210a1ec03ff2a33e31e6b09c93588329ac201e422c87b00653484194f60582fc8d6105348003e308eea23087730840dcc2610ee600c2630189cd7308c4e19f7501ae62c62027ed4d62480fc6b0a543581463c13f66f0922b4855233e18f6b1019ac2034856e436802adac2b12de00e62ca003fd4cd61903fc2d612813e6b0a804fb585200fdac20200dfa8c798f6190df863c4f612857ec17ef61b2857e4f60⟩
private def b181 : Box := ⟨(71,⟨[47,1471,10651,16381,126943,131071,524287],[1],81129754815123017160567340994307,107,524288⟩), unpack 126 0x33ed31ff139a403e0afac48b1809f18f522ca31e02c5852018b09401ff1e1101ec4103d84042a022c01022c0122c585412787162029ec2011200013f161101ec2190458063c01fda62c45018f38b0808827d40fa028133200494fac68001fd931629051df7b00147160003f93d8405790aa40c7be842879000ff9017e2c400fc4c58803c801ef120bf1605013e5c585649e01f82fe34258647800ff1ef9017e2c2a04f8c7971a10282fe24405978b15802fd62c69057b08a08b001fc81ec203f022c2084c5854098b02c017eb3607018f97d05863c505fc6803fc2be916b10f787f857e45bc204f87fa9ac200fc27cd624803f6b1008140d20003f35840690a893584a49bc009f14d21907f8af8f7ab58007eb21f91efd17b10efa5463dcf6205fad47b2028f22049f40123e84147b000be0f625903d8004002fc87b14851ec00a3c8240beb1ec25127b0da453d8245fc58bd88a23e49ec4288fa4f61900be3d88a07b10a0f20141e40503d8403c8063ca23e4be80a23e49ec231e511f0f7cbe81237ea31ee7b0d946fc31e6f61482bf62f61141ff27b0c807fabd84a027cf612401fbd8403c80e30b08c03fb18f36b082bf362d610bf0a691017d366b100d21903680165ac005f48d610534865653680e3fe7a2c61d18b98c22e69b1882e1b18742e36500cf8bb4d8c033e73d1630345c67cd8c201fde9b58007e31e55e33f27b015feb88cf99cc2188c20⟩
private def b182 : Box := ⟨(75,⟨[47,1471,3967,8191,10651],[1],18448217907742038369,65,10652⟩), unpack 105 0x1a2753208afcea650559102ac8964490a929210a960b95d2d80084fdb58936d03f6b0819a42914da05b40fe5ac32b01fad800d4c833e63e87e6fe57e2ce401f8c78cfc9ac207fc8ad8803f16400be496c001f31d1ff19f7630807f63dfa6f6007f9278467e5ec036d35d0a819f36b0a54e6908c7a547bddac005b004ad80c7c9fe4be87e6ca3003f348941fe1ff09fd7b0ac0fc7bf4b7cdfc203fe44f63009f53d90042a0b7f0001f863dfc12007e7b1140f60010001f8f6100f20013ea3d8801f87b0807902809f1ec29007e7b080af60013ea3d85404f8f614803f3d84057b0287f867c27f5ac00ff027cd600df857d2d60303fcb6002c82422d892119f5d087f83358813e1dac401f869000d2100fc1bc842cb9e4417e027b1817c91ec801e40053c800a790890c7abd80147908282fdec401e4201fea49ef61010944b5800224200ff524f8b080790944dbd800be07b100be0f60501ec201e4005f03c85424f61029e4224a3defa104dbe88044020010014f2101662c031e0dfacbbd8004d21907f8f792f8ebe8087e4237e4beda00c31eb6104590ac218f6b00bf9d4b60⟩
private def b183 : Box := ⟨(77,⟨[47,1471,2663,3967],[1],563116529487867,50,3968⟩), unpack 73 0x338a190642d8c3fca9590d84f8f78afd5ac2903f18f1ef358454bb586418f576b094b36b0007c516c023208dcc97c2a63d11ff3aa8c17c1644366dac40b2d23b04f8ad63481f86900c7c80fc23e7b0003f1a42007e69003fc596b0a827c1ec400fc3c8404fa8f60007e1e420a3c84003f7b10a0f60010940f212c831e7b08a59ec2053c880a7b0800be89000a8b05857cabcb2fa00af9d65ac363de2be32df57f0940f2216c27c7b0a831f613e7d0800fcf20928c787f8f60905f0c78f7ad810fccc7f42ca3721f08c792fb680069008ed63100d2001a40e118f2d80216420bf121f18f1ef6b00c47fdac61043481a2e8a25092204b08080a0ff2d834343085f84b0024807fc4633ea6301f8ff98754c56516c007e0b6001004c67d0c2020⟩
private def b184 : Box := ⟨(79,⟨[37,31,47,1471],[2,1],550263664521,40,1472⟩), unpack 80 0xafcdd0d0050424be68a988098fa99010c2059080d6004b0025ac005b01c43008cc44210423fe23a984e1a8840d4c206a6011ff7343084e860125fd3432807cc5ccc46526840b22165b002fb87bcafd7c0267430b44d0c2e0a1841240ea1642ae02fdac21ff31b782fb6840ad2202d8463ec2d842fd42c8542fc1ffd6b0ac47bf4dac22fe5b3358645fcb16b09447d26b0c823e56b09417e31e6b0831e05fb6b0802fcb58017c25ac021ff319f531a5492008ff98cfaa845164050b2028e41a71412184beea61086a213dfd112f9b284e4be1ff16308619f16310465502af8c33e2ca03086108821045108c5aa601ff25f7143088cf8ff998fa9882643018b867d4c07a4bee2a6108820768a08dc2fc18f5b0385f89603725fd153082483467c4cc266a181c3d530386860⟩
private def b185 : Box := ⟨(74,⟨[2161,2663,6143,7933,8191],[],590355960175131143579,70,8192⟩), unpack 70 0x2813eb2319f709f18f2e8820d210bf0b6d61916ad624856f08084a2dac0524d610c7aa574001fc9644703f92d85461a40ad49ac336d53584a3b358037e49e31e07ebe22827cb20165b0c831f6b6105f8a691d84f82f87bc63cf620af92a1fef60481f962befa100f2004f8a6b003fc2fc3deada03807eb621863cb6206cb6290efedad8817e05f1a49607e18f64287f809f7b0027c00fde402ff207e03fdec2053d8122be107fbd8450790a88f8f7c82bef6004f817c6b080d21013e03f6b003fc2fc0be6d0813e0b58c03f0d20007e34800690a85f83582457c47c0be43eda0292b222847e56c2a11f05f9ac4b017cd6101a42003f6b0063c17e05f6b0805ac20348242fe11f56b0940bf3584b017dac2016b082f81ac00ef8d9ac1611bf18f5b0aca7c46fc63dac018b6102590ac3de231ed60⟩
private def b186 : Box := ⟨(79,⟨[37,31,2161],[2,1],17199470313,35,2162⟩), unpack 75 0x3fee26653723099ccc07ae66208c466524882248803e092105f487fa5814c63c1feb6102c88481fad8463c52d882fc0ff2d880be1642a0bf0ff9ac005f027cd2107f82f87fc27cf6104fbb40fcf6100fecc7b0a8bf86feccf610bf08f9431ef62017c4bd8c003f7910007ef600007f160017e31e57b00f782fc93c57b02817e0c7bd89602f8f6250915f7d0d8027df44001fbd80003f79092007f160005f915f7b00f78c7817cb7b0a4b2bd847bca90afbd8520da214358050d210a1ec0059126c5b087f82fd433ed62928779088f848bd8817e14f6202fc53d85407b11520afbd825561bf3f82c17e15f400bfb14f61b05f8c78afa001fc863ddac09b057dac00be19fb09f5b038999845cdfcd1421ff314308cf84d0c21524026743082686104d0c0f22580467dccc4e3a430388cc1a33e266170bf12c00820⟩
private def b187 : Box := ⟨(80,⟨[37,23,31,47],[2,1],8603714673,34,48⟩), unpack 125 0x27f88cfba2c13fcc7c4d0c601f062206240622091840400e40273328248463c77e54b61488f95642017cb6101000854248067dc7fcd1460ff918f2d801ff24b005f87f896004900390027c4b0027c7606999804be2686328e401ffd143107fcccc019f3330031000fc0be07f04f99f50ca1188410440ff9a18404fa585c03f4b08df892b62b15f12585492c84509f2c880b201ef901fdae8404faac8401f964214b21914b61095b1016422869002ac840ad20905690dc8df95795bc007e1240a1246092028ec2212421596c0a0c785fad843feb05f5b08575b10084124401f924202050e4016b610490816c011a08b44afcd0c27bee93e3fe2a6209bfeba98c27ca2d8407e258412c20921185b00233e860049002ac8063e24be6a6118f892f9a9802fcb4b00f4cc00bf06f87a8623699841c8241490dc82ba007f92f847fd0c431982c67ca9614b92c251243231eae5b00cf8ffb998067cafdcd0c9a6e6621b9985d24b06bc92c03ffa33e6862d58d6c202b21b6c85ac063fa33e68a0399884124033f617f35b012f8ff999843fe6660331fd14308cf89c7fd4c063e6ffa6860⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok0 : good b0 [] := by decide +kernel
private def t0 := give b0 [] ok0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok1 : good b1 [] := by decide +kernel
private def t1 := give b1 [] ok1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok2 : good b2 [b1] := by decide +kernel
private def t2 := give b2 [t1] ok2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok3 : good b3 [b2] := by decide +kernel
private def t3 := give b3 [t2] ok3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok4 : good b4 [b3] := by decide +kernel
private def t4 := give b4 [t3] ok4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok5 : good b5 [] := by decide +kernel
private def t5 := give b5 [] ok5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok6 : good b6 [] := by decide +kernel
private def t6 := give b6 [] ok6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok7 : good b7 [b4,b5,b6] := by decide +kernel
private def t7 := give b7 [t4,t5,t6] ok7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok8 : good b8 [b0,b7] := by decide +kernel
private def t8 := give b8 [t0,t7] ok8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok9 : good b9 [] := by decide +kernel
private def t9 := give b9 [] ok9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok10 : good b10 [b9] := by decide +kernel
private def t10 := give b10 [t9] ok10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok11 : good b11 [b10] := by decide +kernel
private def t11 := give b11 [t10] ok11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok12 : good b12 [b11] := by decide +kernel
private def t12 := give b12 [t11] ok12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok13 : good b13 [] := by decide +kernel
private def t13 := give b13 [] ok13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok14 : good b14 [b13] := by decide +kernel
private def t14 := give b14 [t13] ok14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok15 : good b15 [b14] := by decide +kernel
private def t15 := give b15 [t14] ok15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok16 : good b16 [b15] := by decide +kernel
private def t16 := give b16 [t15] ok16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok17 : good b17 [] := by decide +kernel
private def t17 := give b17 [] ok17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok18 : good b18 [b17] := by decide +kernel
private def t18 := give b18 [t17] ok18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok19 : good b19 [b18] := by decide +kernel
private def t19 := give b19 [t18] ok19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok20 : good b20 [b12,b16,b19] := by decide +kernel
private def t20 := give b20 [t12,t16,t19] ok20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok21 : good b21 [] := by decide +kernel
private def t21 := give b21 [] ok21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok22 : good b22 [] := by decide +kernel
private def t22 := give b22 [] ok22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok23 : good b23 [b21,b22] := by decide +kernel
private def t23 := give b23 [t21,t22] ok23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok24 : good b24 [] := by decide +kernel
private def t24 := give b24 [] ok24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok25 : good b25 [] := by decide +kernel
private def t25 := give b25 [] ok25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok26 : good b26 [b25] := by decide +kernel
private def t26 := give b26 [t25] ok26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok27 : good b27 [] := by decide +kernel
private def t27 := give b27 [] ok27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok28 : good b28 [] := by decide +kernel
private def t28 := give b28 [] ok28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok29 : good b29 [b26,b27,b28] := by decide +kernel
private def t29 := give b29 [t26,t27,t28] ok29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok30 : good b30 [] := by decide +kernel
private def t30 := give b30 [] ok30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok31 : good b31 [] := by decide +kernel
private def t31 := give b31 [] ok31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok32 : good b32 [b31] := by decide +kernel
private def t32 := give b32 [t31] ok32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok33 : good b33 [] := by decide +kernel
private def t33 := give b33 [] ok33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok34 : good b34 [b30,b32,b33] := by decide +kernel
private def t34 := give b34 [t30,t32,t33] ok34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok35 : good b35 [] := by decide +kernel
private def t35 := give b35 [] ok35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok36 : good b36 [] := by decide +kernel
private def t36 := give b36 [] ok36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok37 : good b37 [] := by decide +kernel
private def t37 := give b37 [] ok37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok38 : good b38 [b37] := by decide +kernel
private def t38 := give b38 [t37] ok38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok39 : good b39 [] := by decide +kernel
private def t39 := give b39 [] ok39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok40 : good b40 [b36,b38,b39] := by decide +kernel
private def t40 := give b40 [t36,t38,t39] ok40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok41 : good b41 [] := by decide +kernel
private def t41 := give b41 [] ok41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok42 : good b42 [] := by decide +kernel
private def t42 := give b42 [] ok42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok43 : good b43 [] := by decide +kernel
private def t43 := give b43 [] ok43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok44 : good b44 [b41,b42,b43] := by decide +kernel
private def t44 := give b44 [t41,t42,t43] ok44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok45 : good b45 [b44] := by decide +kernel
private def t45 := give b45 [t44] ok45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok46 : good b46 [b34,b35,b40,b45] := by decide +kernel
private def t46 := give b46 [t34,t35,t40,t45] ok46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok47 : good b47 [b20,b23,b24,b29,b46] := by decide +kernel
private def t47 := give b47 [t20,t23,t24,t29,t46] ok47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok48 : good b48 [] := by decide +kernel
private def t48 := give b48 [] ok48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok49 : good b49 [] := by decide +kernel
private def t49 := give b49 [] ok49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok50 : good b50 [b49] := by decide +kernel
private def t50 := give b50 [t49] ok50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok51 : good b51 [b50] := by decide +kernel
private def t51 := give b51 [t50] ok51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok52 : good b52 [] := by decide +kernel
private def t52 := give b52 [] ok52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok53 : good b53 [] := by decide +kernel
private def t53 := give b53 [] ok53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok54 : good b54 [] := by decide +kernel
private def t54 := give b54 [] ok54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok55 : good b55 [b53,b54] := by decide +kernel
private def t55 := give b55 [t53,t54] ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok56 : good b56 [b52,b55] := by decide +kernel
private def t56 := give b56 [t52,t55] ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok57 : good b57 [b48,b51,b56] := by decide +kernel
private def t57 := give b57 [t48,t51,t56] ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok58 : good b58 [] := by decide +kernel
private def t58 := give b58 [] ok58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok59 : good b59 [] := by decide +kernel
private def t59 := give b59 [] ok59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok60 : good b60 [b57,b58,b59] := by decide +kernel
private def t60 := give b60 [t57,t58,t59] ok60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok61 : good b61 [] := by decide +kernel
private def t61 := give b61 [] ok61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok62 : good b62 [] := by decide +kernel
private def t62 := give b62 [] ok62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok63 : good b63 [] := by decide +kernel
private def t63 := give b63 [] ok63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok64 : good b64 [] := by decide +kernel
private def t64 := give b64 [] ok64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok65 : good b65 [b64] := by decide +kernel
private def t65 := give b65 [t64] ok65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok66 : good b66 [b63,b65] := by decide +kernel
private def t66 := give b66 [t63,t65] ok66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok67 : good b67 [b66] := by decide +kernel
private def t67 := give b67 [t66] ok67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok68 : good b68 [] := by decide +kernel
private def t68 := give b68 [] ok68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok69 : good b69 [] := by decide +kernel
private def t69 := give b69 [] ok69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok70 : good b70 [b69] := by decide +kernel
private def t70 := give b70 [t69] ok70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok71 : good b71 [b67,b68,b70] := by decide +kernel
private def t71 := give b71 [t67,t68,t70] ok71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok72 : good b72 [b71] := by decide +kernel
private def t72 := give b72 [t71] ok72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok73 : good b73 [] := by decide +kernel
private def t73 := give b73 [] ok73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok74 : good b74 [] := by decide +kernel
private def t74 := give b74 [] ok74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok75 : good b75 [] := by decide +kernel
private def t75 := give b75 [] ok75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok76 : good b76 [b74,b75] := by decide +kernel
private def t76 := give b76 [t74,t75] ok76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok77 : good b77 [b73,b76] := by decide +kernel
private def t77 := give b77 [t73,t76] ok77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok78 : good b78 [] := by decide +kernel
private def t78 := give b78 [] ok78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok79 : good b79 [b61,b62,b72,b77,b78] := by decide +kernel
private def t79 := give b79 [t61,t62,t72,t77,t78] ok79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok80 : good b80 [] := by decide +kernel
private def t80 := give b80 [] ok80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok81 : good b81 [] := by decide +kernel
private def t81 := give b81 [] ok81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok82 : good b82 [b80,b81] := by decide +kernel
private def t82 := give b82 [t80,t81] ok82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok83 : good b83 [] := by decide +kernel
private def t83 := give b83 [] ok83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok84 : good b84 [b83] := by decide +kernel
private def t84 := give b84 [t83] ok84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok85 : good b85 [b82,b84] := by decide +kernel
private def t85 := give b85 [t82,t84] ok85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok86 : good b86 [] := by decide +kernel
private def t86 := give b86 [] ok86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok87 : good b87 [b86] := by decide +kernel
private def t87 := give b87 [t86] ok87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok88 : good b88 [b85,b87] := by decide +kernel
private def t88 := give b88 [t85,t87] ok88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok89 : good b89 [] := by decide +kernel
private def t89 := give b89 [] ok89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok90 : good b90 [] := by decide +kernel
private def t90 := give b90 [] ok90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok91 : good b91 [b90] := by decide +kernel
private def t91 := give b91 [t90] ok91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok92 : good b92 [] := by decide +kernel
private def t92 := give b92 [] ok92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok93 : good b93 [b92] := by decide +kernel
private def t93 := give b93 [t92] ok93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok94 : good b94 [b89,b91,b93] := by decide +kernel
private def t94 := give b94 [t89,t91,t93] ok94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok95 : good b95 [b94] := by decide +kernel
private def t95 := give b95 [t94] ok95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok96 : good b96 [] := by decide +kernel
private def t96 := give b96 [] ok96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok97 : good b97 [b96] := by decide +kernel
private def t97 := give b97 [t96] ok97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok98 : good b98 [b97] := by decide +kernel
private def t98 := give b98 [t97] ok98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok99 : good b99 [] := by decide +kernel
private def t99 := give b99 [] ok99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok100 : good b100 [b99] := by decide +kernel
private def t100 := give b100 [t99] ok100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok101 : good b101 [] := by decide +kernel
private def t101 := give b101 [] ok101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok102 : good b102 [b101] := by decide +kernel
private def t102 := give b102 [t101] ok102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok103 : good b103 [b100,b102] := by decide +kernel
private def t103 := give b103 [t100,t102] ok103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok104 : good b104 [] := by decide +kernel
private def t104 := give b104 [] ok104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok105 : good b105 [b103,b104] := by decide +kernel
private def t105 := give b105 [t103,t104] ok105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok106 : good b106 [] := by decide +kernel
private def t106 := give b106 [] ok106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok107 : good b107 [b88,b95,b98,b105,b106] := by decide +kernel
private def t107 := give b107 [t88,t95,t98,t105,t106] ok107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok108 : good b108 [] := by decide +kernel
private def t108 := give b108 [] ok108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok109 : good b109 [b108] := by decide +kernel
private def t109 := give b109 [t108] ok109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok110 : good b110 [b109] := by decide +kernel
private def t110 := give b110 [t109] ok110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok111 : good b111 [] := by decide +kernel
private def t111 := give b111 [] ok111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok112 : good b112 [b111] := by decide +kernel
private def t112 := give b112 [t111] ok112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok113 : good b113 [] := by decide +kernel
private def t113 := give b113 [] ok113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok114 : good b114 [] := by decide +kernel
private def t114 := give b114 [] ok114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok115 : good b115 [] := by decide +kernel
private def t115 := give b115 [] ok115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok116 : good b116 [b115] := by decide +kernel
private def t116 := give b116 [t115] ok116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok117 : good b117 [b116] := by decide +kernel
private def t117 := give b117 [t116] ok117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok118 : good b118 [] := by decide +kernel
private def t118 := give b118 [] ok118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok119 : good b119 [] := by decide +kernel
private def t119 := give b119 [] ok119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok120 : good b120 [] := by decide +kernel
private def t120 := give b120 [] ok120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok121 : good b121 [b120] := by decide +kernel
private def t121 := give b121 [t120] ok121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok122 : good b122 [b119,b121] := by decide +kernel
private def t122 := give b122 [t119,t121] ok122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok123 : good b123 [] := by decide +kernel
private def t123 := give b123 [] ok123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok124 : good b124 [b118,b122,b123] := by decide +kernel
private def t124 := give b124 [t118,t122,t123] ok124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok125 : good b125 [] := by decide +kernel
private def t125 := give b125 [] ok125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok126 : good b126 [] := by decide +kernel
private def t126 := give b126 [] ok126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok127 : good b127 [] := by decide +kernel
private def t127 := give b127 [] ok127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok128 : good b128 [b125,b126,b127] := by decide +kernel
private def t128 := give b128 [t125,t126,t127] ok128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok129 : good b129 [] := by decide +kernel
private def t129 := give b129 [] ok129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok130 : good b130 [] := by decide +kernel
private def t130 := give b130 [] ok130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok131 : good b131 [] := by decide +kernel
private def t131 := give b131 [] ok131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok132 : good b132 [b130,b131] := by decide +kernel
private def t132 := give b132 [t130,t131] ok132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok133 : good b133 [] := by decide +kernel
private def t133 := give b133 [] ok133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok134 : good b134 [] := by decide +kernel
private def t134 := give b134 [] ok134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok135 : good b135 [] := by decide +kernel
private def t135 := give b135 [] ok135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok136 : good b136 [b135] := by decide +kernel
private def t136 := give b136 [t135] ok136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok137 : good b137 [b129,b132,b133,b134,b136] := by decide +kernel
private def t137 := give b137 [t129,t132,t133,t134,t136] ok137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok138 : good b138 [b137] := by decide +kernel
private def t138 := give b138 [t137] ok138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok139 : good b139 [b128,b138] := by decide +kernel
private def t139 := give b139 [t128,t138] ok139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok140 : good b140 [] := by decide +kernel
private def t140 := give b140 [] ok140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok141 : good b141 [] := by decide +kernel
private def t141 := give b141 [] ok141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok142 : good b142 [b139,b140,b141] := by decide +kernel
private def t142 := give b142 [t139,t140,t141] ok142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok143 : good b143 [] := by decide +kernel
private def t143 := give b143 [] ok143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok144 : good b144 [] := by decide +kernel
private def t144 := give b144 [] ok144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok145 : good b145 [] := by decide +kernel
private def t145 := give b145 [] ok145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok146 : good b146 [b143,b144,b145] := by decide +kernel
private def t146 := give b146 [t143,t144,t145] ok146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok147 : good b147 [b146] := by decide +kernel
private def t147 := give b147 [t146] ok147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok148 : good b148 [] := by decide +kernel
private def t148 := give b148 [] ok148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok149 : good b149 [] := by decide +kernel
private def t149 := give b149 [] ok149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok150 : good b150 [b149] := by decide +kernel
private def t150 := give b150 [t149] ok150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok151 : good b151 [b148,b150] := by decide +kernel
private def t151 := give b151 [t148,t150] ok151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok152 : good b152 [] := by decide +kernel
private def t152 := give b152 [] ok152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok153 : good b153 [b151,b152] := by decide +kernel
private def t153 := give b153 [t151,t152] ok153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok154 : good b154 [] := by decide +kernel
private def t154 := give b154 [] ok154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok155 : good b155 [b153,b154] := by decide +kernel
private def t155 := give b155 [t153,t154] ok155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok156 : good b156 [] := by decide +kernel
private def t156 := give b156 [] ok156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok157 : good b157 [b156] := by decide +kernel
private def t157 := give b157 [t156] ok157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok158 : good b158 [] := by decide +kernel
private def t158 := give b158 [] ok158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok159 : good b159 [b158] := by decide +kernel
private def t159 := give b159 [t158] ok159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok160 : good b160 [] := by decide +kernel
private def t160 := give b160 [] ok160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok161 : good b161 [b147,b155,b157,b159,b160] := by decide +kernel
private def t161 := give b161 [t147,t155,t157,t159,t160] ok161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok162 : good b162 [] := by decide +kernel
private def t162 := give b162 [] ok162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok163 : good b163 [] := by decide +kernel
private def t163 := give b163 [] ok163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok164 : good b164 [b163] := by decide +kernel
private def t164 := give b164 [t163] ok164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok165 : good b165 [] := by decide +kernel
private def t165 := give b165 [] ok165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok166 : good b166 [] := by decide +kernel
private def t166 := give b166 [] ok166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok167 : good b167 [b166] := by decide +kernel
private def t167 := give b167 [t166] ok167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok168 : good b168 [b162,b164,b165,b167] := by decide +kernel
private def t168 := give b168 [t162,t164,t165,t167] ok168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok169 : good b169 [] := by decide +kernel
private def t169 := give b169 [] ok169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok170 : good b170 [b169] := by decide +kernel
private def t170 := give b170 [t169] ok170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok171 : good b171 [b142,b161,b168,b170] := by decide +kernel
private def t171 := give b171 [t142,t161,t168,t170] ok171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok172 : good b172 [] := by decide +kernel
private def t172 := give b172 [] ok172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok173 : good b173 [b172] := by decide +kernel
private def t173 := give b173 [t172] ok173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok174 : good b174 [b110,b112,b113,b114,b117,b124,b171,b173] := by decide +kernel
private def t174 := give b174 [t110,t112,t113,t114,t117,t124,t171,t173] ok174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok175 : good b175 [] := by decide +kernel
private def t175 := give b175 [] ok175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok176 : good b176 [] := by decide +kernel
private def t176 := give b176 [] ok176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok177 : good b177 [b175,b176] := by decide +kernel
private def t177 := give b177 [t175,t176] ok177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok178 : good b178 [] := by decide +kernel
private def t178 := give b178 [] ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok179 : good b179 [] := by decide +kernel
private def t179 := give b179 [] ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok180 : good b180 [b179] := by decide +kernel
private def t180 := give b180 [t179] ok180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok181 : good b181 [b178,b180] := by decide +kernel
private def t181 := give b181 [t178,t180] ok181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok182 : good b182 [b181] := by decide +kernel
private def t182 := give b182 [t181] ok182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok183 : good b183 [b177,b182] := by decide +kernel
private def t183 := give b183 [t177,t182] ok183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok184 : good b184 [b183] := by decide +kernel
private def t184 := give b184 [t183] ok184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok185 : good b185 [] := by decide +kernel
private def t185 := give b185 [] ok185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok186 : good b186 [b185] := by decide +kernel
private def t186 := give b186 [t185] ok186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok187 : good b187 [b8,b47,b60,b79,b107,b174,b184,b186] := by decide +kernel
private def t187 := give b187 [t8,t47,t60,t79,t107,t174,t184,t186] ok187
theorem certified : Closed (80,⟨[37,23,31,47],[2,1],8603714673,34,48⟩) := t187.property
end CensusFirst47

/-! Attach the checked minimum-prime exclusions to the registered residual equation. -/
namespace ResidualSelection
open Finset
open OMA ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenPair2331
open OMA.ElevenGuidedChunks

private theorem counts211 {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    (small : ∀ r ∈ R, cost r ≤ 2) (two : count R 2 = 1) (j : ℕ) (hj : 0 < j) :
    ([2,1,1] : List ℕ).count j = count R j := by
  have absent (k : ℕ) (hk : 2 < k) : count R k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, e⟩ := Finset.mem_filter.mp hr
    exact (not_lt_of_ge (small r mem)) (e ▸ hk)
  have v := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at v
  rw [two,absent 3 (by decide),absent 4 (by decide),absent 5 (by decide)] at v
  by_cases j1 : j = 1
  · subst j
    rw [show count R 1 = 2 by omega]
    decide
  by_cases j2 : j = 2
  · subst j; rw [two]; decide
  rw [absent j (by omega)]
  simp [Ne.symm j1, Ne.symm j2]

theorem selection
    (tail : Closed (80,⟨[37,23,31],[2,1,1],549173277,30,74⟩))
    (small47 : Closed (80,⟨[37,23,31,47],[2,1],8603714673,34,48⟩))
    (a : ℕ) (R : Finset ℕ) (ha : 262 ≤ a)
    (pr : ∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r))
    (blocked : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (total : ∑ r ∈ R,(r+1).factorization 3 = 4)
    (small : ∀ r ∈ R, (r+1).factorization 3 ≤ 2)
    (two : (R.filter (fun r => (r+1).factorization 3 = 2)).card = 1) :
    ∃ p ∈ ([61,71,73] : List ℕ), p ∈ R ∧ ∀ r ∈ R, p ≤ r := by
  have real : Realizes true a (root [2,1,1]) R := by
    let O := ([37,23,31] : List ℕ).toFinset
    have den : denominator 4 O = 3^4*257*37*23*31 := by decide
    have state : State a 30 4 O R := by
      refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,
        fun r hr => (blocked r hr).2.2,total,?_⟩
      · intro r hr
        simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
        rcases hr with rfl|rfl|rfl <;> decide
      · apply disjoint_left.mpr
        intro r hr hR
        have lo := (pr r hR).1
        have exc := (pr r hR).2.2.2
        simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
        rcases hr with rfl|rfl|rfl
        · exact exc (by decide)
        · omega
        · omega
      · simpa only [den] using bal
    refine ⟨state,(by decide),(by decide),(by decide),counts211 total small two,(by decide),
      fun r hr => (pr r hr).1,?_,(by decide)⟩
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (ElevenCensusReplay.excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)

  obtain ⟨p, pc, pm, least, short⟩ := next_live real ha (by decide) (by decide) (by decide +kernel)
  by_cases gt : 73 < p
  · have rtail : Realizes true a ⟨[37,23,31],[2,1,1],549173277,30,74⟩ R :=
      { real with lower := fun t ht => (show 74 ≤ p from gt).trans (least t ht), first_two := by decide }
    obtain ⟨tr, ok⟩ := tail
    exact (ElevenRapid.Guided.run_sound ha 80 _ tr R rtail ok).elim
  have possibles : p ∈ ([47,61,71,73] : List ℕ) := by
    have subset : ∀ x ∈ choices true (root [2,1,1]) (floor (root [2,1,1])) (ceiling (root [2,1,1])),
        x ≤ 73 → x ∈ ([47,61,71,73] : List ℕ) := by
      decide +kernel
    exact subset p pc (by omega)
  rcases List.mem_cons.mp possibles with h | h
  · subst p
    have rr := after_realizes real pm least short
    obtain ⟨tr, ok⟩ := small47
    exact (ElevenRapid.Guided.run_sound ha 80 _ tr _ rr ok).elim
  · exact ⟨p,h,pm,least⟩
end ResidualSelection

namespace ResidualSelection
open Finset

theorem minimum
    (a : ℕ) (R : Finset ℕ) (ha : 262 ≤ a)
    (pr : ∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r))
    (blocked : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (total : ∑ r ∈ R,(r+1).factorization 3 = 4)
    (small : ∀ r ∈ R, (r+1).factorization 3 ≤ 2)
    (two : (R.filter (fun r => (r+1).factorization 3 = 2)).card = 1) :
    ∃ p ∈ ([61,71,73] : List ℕ), p ∈ R ∧ ∀ r ∈ R, p ≤ r :=
  selection CensusTail211.certified CensusFirst47.certified a R ha pr bal blocked total small two

end ResidualSelection
