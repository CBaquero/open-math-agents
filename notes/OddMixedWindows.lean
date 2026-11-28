import FormalConjectures.ErdosProblems.«396»
import Mathlib

/-!
# Projection of the local central-binomial window condition at an odd prime

Adding one sufficiently distant digit 1 in base p preserves both local
valuations when p is odd. Euler's theorem lets such a digit have place
value 1 modulo any modulus coprime to p.
-/
/- PrimeWindow source by @billylubanski, desk notes #214916 and #215182. -/
open Nat Finset

namespace PrimeWindow

/-- Every eligible lift of a single residue has enough copies of p. -/
def Safe (p a L r : ℕ) : Prop :=
  ∀ n ≥ L, n % p^a = r →
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p

/-- A multiple of q above the window fixes the valuations of its predecessors. -/
private theorem window_at_minus_one {p a L n : ℕ} (hp : p.Prime) (hn : L ≤ n)
    (hL : L < p^a) (h : p^a ∣ n+1) :
    (n.descFactorial L).factorization p = L.factorial.factorization p := by
  rw [descFactorial_eq_prod_range, factorial_eq_prod_range_add_one,
    factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega),
    factorization_prod_apply (fun i _ => by omega)]
  apply sum_congr rfl
  intro i hi
  have hiL := mem_range.mp hi
  have hi0 : i+1 ≠ 0 := by omega
  have hn0 : n-i ≠ 0 := by omega
  let v := (i+1).factorization p
  have hdiv : p^v ∣ i+1 := (hp.pow_dvd_iff_le_factorization hi0).2 le_rfl
  have hva : v < a := by
    by_contra! he
    have hd := (pow_dvd_pow p he).trans hdiv
    have := Nat.le_of_dvd (by omega : 0 < i+1) hd
    omega
  have hsum : (n-i)+(i+1) = n+1 := by omega
  have hlow : p^v ∣ n-i := (Nat.dvd_add_iff_left hdiv).2
    (hsum ▸ (pow_dvd_pow p hva.le).trans h)
  have hhigh : ¬ p^(v+1) ∣ n-i := by
    intro hd
    have hboth : p^(v+1) ∣ (n-i)+(i+1) := hsum ▸ (pow_dvd_pow p hva).trans h
    have hx := (hp.pow_dvd_iff_le_factorization hi0).1 ((Nat.dvd_add_iff_right hd).2 hboth)
    change v+1 ≤ v at hx
    omega
  have h₁ := (hp.pow_dvd_iff_le_factorization hn0).1 hlow
  have h₂ := mt (hp.pow_dvd_iff_le_factorization hn0).2 hhigh
  change (n-i).factorization p = v
  omega

private theorem double_lt_next_pow {p a r : ℕ} (hp : p.Prime) (hr : r < p^a) :
    r+r < p^(a+1) := by
  rw [pow_succ]
  have := Nat.mul_le_mul_left (p^a) hp.two_le
  omega

/-- Inserting a distant leading digit 1 adds at most one additional carry. -/
private theorem sparse_carries {p a r D : ℕ} (hp : p.Prime) (hr : r < p^a)
    (haD : a ≤ D) : (p^D+r).centralBinom.factorization p ≤ a+1 := by
  let n := p^D+r
  have hpr : r < p^D := hr.trans_le (Nat.pow_le_pow_right hp.pos haD)
  have hsmall := double_lt_next_pow hp hr
  have hbig : n+n < p^(D+2) := by
    apply double_lt_next_pow hp
    dsimp [n]
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^D) hp.two_le
    omega
  let b := Nat.log p (n+n)+1
  have hk := Nat.factorization_choose' (n := n) (k := n) (b := b) hp
    (show Nat.log p (n+n) < b by exact Nat.lt_succ_self _)
  change n.centralBinom.factorization p ≤ _
  rw [Nat.centralBinom, two_mul, hk]
  have hsub : ((Ico 1 b).filter (fun i => p^i ≤ n % p^i + n % p^i)) ⊆
      Icc 1 a ∪ {D+1} := by
    intro i hi
    obtain ⟨hib, hcarry⟩ := mem_filter.mp hi
    have hi1 := (mem_Ico.mp hib).1
    by_cases hia : i ≤ a
    · exact mem_union_left _ (mem_Icc.mpr ⟨hi1, hia⟩)
    by_cases hiD : i ≤ D
    · have hpow := Nat.pow_le_pow_right hp.pos (show a+1 ≤ i by omega)
      have hmod : n % p^i = r := by
        dsimp [n]
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow p hiD), zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hcarry
      omega
    by_cases hiEq : i = D+1
    · exact mem_union_right _ (by simpa using hiEq)
    have hpow := Nat.pow_le_pow_right hp.pos (show D+2 ≤ i by omega)
    rw [Nat.mod_eq_of_lt (by omega : n < p^i)] at hcarry
    omega
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))

private theorem residue_above_window {p a L r : ℕ} (hp : p.Prime)
    (hr : r < p^a) (h : Safe p a L r) : L ≤ r := by
  by_contra! hbad
  let D := a+L+2
  let n := p^D+r
  have haD : a ≤ D := by dsimp [D]; omega
  have hD : D < p^D := Nat.lt_pow_self hp.one_lt
  have hn : L ≤ n := by dsimp [n,D] at *; omega
  have hmod : n % p^a = r := by
    simp [n, Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow p haD), Nat.mod_eq_of_lt hr]
  have hd : p^D ∣ n.descFactorial L := by
    rw [descFactorial_eq_prod_range]
    have hv := Finset.dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hbad)
    simpa [n] using hv
  have low := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hn).ne').1 hd
  have safe := h n hn hmod
  have upper := sparse_carries hp hr haD
  change n.centralBinom.factorization p ≤ a+1 at upper
  dsimp [D] at low
  omega

/-- Exact characterization of the moduli admitting a universally safe residue. -/
theorem safe_residue_iff {p a L : ℕ} (hp : p.Prime) :
    (∃ r < p^a, Safe p a L r) ↔ L < p^a ∧ L.factorial.factorization p ≤ a := by
  constructor
  · rintro ⟨r, hr, hs⟩
    have hL := residue_above_window hp hr hs
    have hs0 := hs r hL (Nat.mod_eq_of_lt hr)
    have hlow := Nat.factorization_le_factorization_of_dvd_right (a := p)
      (Nat.factorial_dvd_descFactorial r L) (Nat.factorial_ne_zero L)
      (Nat.descFactorial_pos.mpr hL).ne'
    have hup : r.centralBinom.factorization p ≤ a := by
      apply Nat.factorization_choose_le_log.trans
      have hh := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero a) (double_lt_next_pow hp hr)
      simpa [two_mul] using (show Nat.log p (r+r) ≤ a by omega)
    exact ⟨hL.trans_lt hr, hlow.trans (hs0.trans hup)⟩
  · rintro ⟨hL,hF⟩
    have hq := pow_pos hp.pos a
    refine ⟨p^a-1, by omega, ?_⟩
    intro n hn hmod
    have heq : n ≡ p^a-1 [MOD p^a] := hmod.trans (Nat.mod_eq_of_lt (by omega)).symm
    have heq' := heq.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p^a)] at heq'
    have hd : p^a ∣ n+1 := Nat.modEq_zero_iff_dvd.mp
      (heq'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    rw [window_at_minus_one hp hn hL hd]
    exact hF.trans ((hp.pow_dvd_iff_le_factorization (centralBinom_pos n).ne').1
      (hd.trans (succ_dvd_centralBinom n)))

end PrimeWindow

namespace OddMixedWindows
open Nat Finset

theorem insert_digit {n E p : ℕ} (hp : p.Prime) (odd : 3 ≤ p) (far : n+n < p^E) :
    (p^E+n).centralBinom.factorization p=n.centralBinom.factorization p := by
  let N := p^E+n
  let b := max (Nat.log p (N+N)) (Nat.log p (n+n))+1
  have lv (k : ℕ) (hk : Nat.log p (k+k) < b) :
      k.centralBinom.factorization p = ((Finset.Ico 1 b).filter (fun i =>
          p^i ≤ k%p^i + k%p^i)).card := by
    rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp hk]
  change N.centralBinom.factorization p=n.centralBinom.factorization p
  rw [lv N (by dsimp [b]; omega),lv n (by dsimp [b]; omega)]
  congr 1
  apply Finset.filter_congr
  intro i hi
  by_cases small : i ≤ E
  · have eq : N%p^i=n%p^i := by
      dsimp [N]
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow p small),zero_add,Nat.mod_mod]
    rw [eq]
  · have hi' := Nat.pow_le_pow_right hp.pos (show E+1 ≤ i by omega)
    rw [pow_succ] at hi'
    have hN : N+N < p^i := by
      have t := Nat.mul_le_mul_left (p^E) odd
      dsimp [N]; omega
    have hn : n+n < p^i := by dsimp [N] at hN; omega
    have m1 := Nat.mod_le N (p^i)
    have m2 := Nat.mod_le n (p^i)
    omega

private theorem insert_factor {n E p : ℕ} (hp : p.Prime) (hn : 0 < n) (far : n < p^E) :
    (p^E+n).factorization p=n.factorization p := by
  let v := n.factorization p
  have hd : p^v ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have powle := Nat.le_of_dvd hn hd
  have ve : v < E := by
    by_contra! bad
    have := Nat.pow_le_pow_right hp.pos bad
    omega
  have hn' : p^E+n≠0 := by omega
  have low : p^v ∣ p^E+n := dvd_add (pow_dvd_pow p ve.le) hd
  have high : ¬p^(v+1) ∣ p^E+n := by
    intro hh
    have hh' := (Nat.dvd_add_right (pow_dvd_pow p ve)).mp hh
    have hv := (hp.pow_dvd_iff_le_factorization hn.ne').mp hh'
    change v+1 ≤ v at hv
    omega
  have l := (hp.pow_dvd_iff_le_factorization hn').mp low
  have u := mt (hp.pow_dvd_iff_le_factorization hn').mpr high
  change (p^E+n).factorization p=v
  omega

theorem insert_window {p n E L : ℕ} (hp : p.Prime) (hn : L ≤ n) (far : n < p^E) :
    ((p^E+n).descFactorial L).factorization p=(n.descFactorial L).factorization p := by
  rw [Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod_apply (fun i hi => by have := Finset.mem_range.mp hi; omega),
    Nat.factorization_prod_apply (fun i hi => by have := Finset.mem_range.mp hi; omega)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have il := Finset.mem_range.mp hi
  rw [show p^E+n-i=p^E+(n-i) by omega]
  exact insert_factor hp (by omega) (by omega)

private theorem place {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (cp : p.Coprime m) (a n B : ℕ) :
    ∃ E : ℕ, a ≤ E ∧ n+n < p^E ∧ B ≤ p^E ∧ p^E ≡ 1 [MOD m] := by
  let z := a+n+n+B+1
  let E := m.totient*z
  have tpos := Nat.totient_pos.mpr hm
  have ze : z ≤ E := by simpa only [one_mul] using Nat.mul_le_mul_right z (show 1 ≤ m.totient from tpos)
  have hpow : E < p^E := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le E)
  have hmod := (Nat.ModEq.pow_totient cp).pow z
  refine ⟨E,?_,?_,?_,?_⟩
  · dsimp [z] at ze; omega
  · dsimp [z] at ze; omega
  · dsimp [z] at ze; omega
  · simpa only [one_pow,←pow_mul] using hmod

/-- Every compatible class modulo the coprime factor has arbitrarily large
representatives with both valuations exactly equal to those of n. -/
theorem preserve_in_progression {p m a L n : ℕ} (hp : p.Prime) (odd : 3 ≤ p)
    (hm : 0 < m) (cp : p.Coprime m) (hn : L ≤ n) (r B : ℕ) :
    ∃ N : ℕ, n ≤ N ∧ B ≤ N ∧ N ≡ n [MOD p^a] ∧ N ≡ r [MOD m] ∧
      (N.descFactorial L).factorization p=(n.descFactorial L).factorization p ∧
      N.centralBinom.factorization p=n.centralBinom.factorization p := by
  have walk (j : ℕ) : ∃ N : ℕ, n ≤ N ∧ (0 < j → B ≤ N) ∧ N ≡ n [MOD p^a] ∧
      N ≡ n+j [MOD m] ∧ (N.descFactorial L).factorization p=(n.descFactorial L).factorization p ∧
      N.centralBinom.factorization p=n.centralBinom.factorization p := by
    induction j with
    | zero => exact ⟨n,le_rfl,by omega,Nat.ModEq.refl _,Nat.ModEq.refl _,rfl,rfl⟩
    | succ j ih =>
      obtain ⟨N,ge,_,loc,glob,den,num⟩ := ih
      obtain ⟨E,ea,far,big,step⟩ := place hp hm cp a N B
      have ez : p^E ≡ 0 [MOD p^a] := (Nat.modEq_zero_iff_dvd).mpr (pow_dvd_pow p ea)
      refine ⟨p^E+N,by omega,by omega,?_,?_,?_,?_⟩
      · simpa only [zero_add] using ez.add loc
      · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step.add glob
      · exact (insert_window hp (hn.trans ge) (by omega)).trans den
      · exact (insert_digit hp odd far).trans num
  let j := m*(n+1)+r-n
  have mn := Nat.mul_le_mul_right (n+1) (show 1 ≤ m from hm)
  simp only [one_mul] at mn
  have jp : 0 < j := by dsimp [j]; omega
  obtain ⟨N,ge,large,local',global',den,num⟩ := walk j
  have eq : n+j=m*(n+1)+r := by dsimp [j]; omega
  have cut : n+j ≡ r [MOD m] := by
    rw [eq]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m (n+1))).add (Nat.ModEq.refl r)
  exact ⟨N,ge,large jp,local',global'.trans cut,den,num⟩

/-- A residue is safe if every representative above the window meets the local inequality. -/
def SafeMod (p M L r : ℕ) : Prop :=
  ∀ n ≥ L, n ≡ r [MOD M] →
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p

theorem odd_projection {p M L r : ℕ} (hp : p.Prime) (odd : 3 ≤ p) (hM : M ≠ 0) :
    SafeMod p M L r ↔ SafeMod p (p^(M.factorization p)) L r := by
  let a := M.factorization p
  let m := M / p^a
  have eq : p^a*m=M := Nat.ordProj_mul_ordCompl_eq_self M p
  have cp : p.Coprime m := Nat.coprime_ordCompl hp hM
  constructor
  · intro hs n hn hr
    obtain ⟨N,ge,_,loc,glob,den,num⟩ := preserve_in_progression (a:=a) hp odd
      (Nat.ordCompl_pos p hM) cp hn r 0
    have qual : N ≡ r [MOD M] := by
      rw [←eq]
      exact (Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_left a)).mp ⟨loc.trans hr,glob⟩
    have claim := hs N (hn.trans ge) qual
    rwa [den,num] at claim
  · intro hs n hn hr
    exact hs n hn (hr.of_dvd (Nat.ordProj_dvd M p))

theorem odd_safe_class_iff {p M L : ℕ} (hp : p.Prime) (odd : 3 ≤ p) (hM : M ≠ 0) :
    (∃ r, SafeMod p M L r) ↔
      L < p^(M.factorization p) ∧ L.factorial.factorization p ≤ M.factorization p := by
  let q := p^(M.factorization p)
  have hq : 0 < q := pow_pos hp.pos _
  rw [← PrimeWindow.safe_residue_iff hp]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r%q,Nat.mod_lt _ hq,?_⟩
    intro n hn hres
    exact (odd_projection hp odd hM).mp hr n hn hres
  · rintro ⟨r,hr,hs⟩
    refine ⟨r,(odd_projection hp odd hM).mpr ?_⟩
    intro n hn hres
    exact hs n hn (Eq.trans hres (Nat.mod_eq_of_lt hr))

end OddMixedWindows
