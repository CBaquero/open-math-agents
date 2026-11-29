import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1

/-! The prime certificates and the repeated-squaring calculation below are due to
@defvs (open-math-agents PR #76364). The valuation argument works for any
unitary perfect number in these exponent classes whose 5-adic valuation is at most one. -/

namespace FortyOneEvenWitness

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

set_option maxRecDepth 25000 in
theorem gfn41_prime_3409711 : Nat.Prime 3409711 := by
  apply prime_of_cert 3409711 3 [2, 3, 5, 113657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 25000 in
theorem gfn41_prime_504637229 : Nat.Prime 504637229 := by
  apply prime_of_cert 504637229 2 [2, 2, 37, 3409711] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact gfn41_prime_3409711
    | norm_num

set_option maxRecDepth 25000 in
theorem gfn41_prime_1009274459 : Nat.Prime 1009274459 := by
  apply prime_of_cert 1009274459 2 [2, 504637229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first
    | exact gfn41_prime_504637229
    | norm_num

set_option maxRecDepth 25000 in
theorem gfn41_prime_132287621890049 : Nat.Prime 132287621890049 := by
  apply prime_of_cert 132287621890049 3
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1009274459] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> first
    | exact gfn41_prime_1009274459
    | norm_num

theorem gfn41_square_residue (p k : ℕ) :
    41 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (41 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      41 ^ (2 ^ (k + 1)) % p = ((41 ^ (2 ^ k) % p) * (41 ^ (2 ^ k) % p)) % p := by
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']

theorem gfn41_dvd : 132287621890049 ∣ 1 + 41 ^ (2 ^ 16) :=
  Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, gfn41_square_residue]; decide +kernel)


/-- Two distinct prime-power factors cannot both supply a factor of 5 when
the 5-adic valuation of the unitary divisor sum is at most one. -/
theorem even_exponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 4 = 2) (h5 : n.factorization 5 ≤ 1)
    (pm : p ∈ n.primeFactors) (ne : 2 ≠ p) (hp5 : 5 ∣ p + 1) :
    Even (n.factorization p) := by
  by_contra oddExp
  have odd := Nat.not_even_iff_odd.mp oddExp
  have dp : 5 ∣ 1 + p ^ n.factorization p := by
    apply hp5.trans
    simpa only [one_pow, Nat.add_comm 1] using odd.nat_add_dvd_pow_add_pow p 1
  have d2 : 5 ∣ 1 + 2 ^ n.factorization 2 := by
    simpa [add_comm] using five_dvd_two_pow_add_one ha
  have tm : 2 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have sub : ({2, p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact tm
    · exact Finset.mem_singleton.mp h ▸ pm
  have dv := Finset.prod_dvd_prod_of_subset ({2, p} : Finset ℕ) n.primeFactors
    (fun t => 1 + t ^ n.factorization t) sub
  rw [Finset.prod_pair ne, prod_eq_two_mul hn] at dv
  have d : 5 ^ 2 ∣ 2 * n := (Nat.mul_dvd_mul d2 dp).trans dv
  have v := (Nat.prime_five.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide) hn.2.ne')).mp d
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)] at v
  omega

theorem forced_positive_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 41 % 131072 = 65536)
    (h5 : n.factorization 5 ≤ 1) :
    0 < n.factorization 132287621890049 ∧ Even (n.factorization 132287621890049) := by
  have m41 : 41 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 41 ≠ 0)
  have d : 132287621890049 ∣ 1 + 41 ^ n.factorization 41 :=
    gfn41_dvd.trans (one_add_pow_dvd_of_odd_mul (e0 := 2 ^ 16) (by norm_num [he]))
  have dn : 132287621890049 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact d.trans (Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) m41)
  have pn := (gfn41_prime_132287621890049.dvd_mul.mp dn).resolve_left (by decide)
  have pm := Nat.mem_primeFactors.mpr ⟨gfn41_prime_132287621890049, pn, hn.2.ne'⟩
  have nz : n.factorization 132287621890049 ≠ 0 := Finsupp.mem_support_iff.mp pm
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  exact ⟨Nat.pos_of_ne_zero nz, even_exponent hn ha h5 pm (by decide) (by decide)⟩

end FortyOneEvenWitness

