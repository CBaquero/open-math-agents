import OrderedPrimePair
import SievedSupplierBound

/-! The two smallest residual primes and a lower bound on the largest. -/
namespace SourceSieve
/-- The exponent sieve used in the 71 and 73 branches excludes every odd prime
up to 47 from the exponent. -/
theorem odd_prime_sieve (a : ℕ) (ha : a%16=8)
    (sieve : ∀ d : ℕ, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) :
    ∀ p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), ¬p∣a := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := sieve 24 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 40 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 56 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 88 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 104 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 136 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 152 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 184 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 232 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 248 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 296 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 328 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 344 (by decide) (by decide) (by decide)
    omega
  · have h := sieve 376 (by decide) (by decide) (by decide)
    omega


/-- A cost bound of two rules out a factor of 27 in any successor. -/
theorem no27 {r : ℕ} (cost : (r+1).factorization 3 ≤ 2) : ¬27∣r+1 := by
  intro dv
  have h := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3)
    (show r+1≠0 by omega)).mp (show 3^3 ∣ r+1 from dv)
  omega

end SourceSieve


namespace ResidualPair
open Finset

/-- The pair classification and an independent lower bound on a larger residual prime. -/
theorem ordered_and_large
    (a : ℕ) (R : Finset ℕ) (ha : 262 ≤ a)
    (pr : ∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r))
    (blocked : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (total : ∑ r ∈ R,(r+1).factorization 3 = 4)
    (small : ∀ r ∈ R, (r+1).factorization 3 ≤ 2)
    (two : (R.filter (fun r => (r+1).factorization 3 = 2)).card = 1) (ha16 : a % 16 = 8)
    (sieve : ∀ d : ℕ, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) :
    ∃ p ∈ ([71,73] : List ℕ), p ∈ R ∧ 127 ∈ R ∧ (∀ x ∈ R, x=p ∨ 127≤x) ∧
      ∃ r ∈ R, 662177 ≤ r := by
  obtain ⟨p,pm,prm,h127,least⟩ := ordered a R ha pr bal blocked total small two
  refine ⟨p,pm,prm,h127,least,?_⟩
  apply SievedSupplierBound.exists_large a 30 (3^4*257*37*23*31) R ha16 bal
    (SourceSieve.odd_prime_sieve a ha16 sieve) _ _ h127
  · intro r hr j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact (blocked r hr).1
    · exact (blocked r hr).2.1
    · exact SourceSieve.no27 (small r hr)
    · exact (blocked r hr).2.2
  · intro r hr
    exact ⟨(pr r hr).2.1, by have := (pr r hr).1; omega⟩

end ResidualPair

#print axioms ResidualPair.ordered_and_large

namespace ResidualPair

theorem first_hypothesis : ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∀ r ∈ R, (r+1).factorization 3 ≤ 2) →
    (R.filter (fun r => (r+1).factorization 3 = 2)).card = 1 →
    ∃ p ∈ ([71,73] : List ℕ), p ∈ R ∧ 127 ∈ R ∧
      (∀ r ∈ R, r=p ∨ 127≤r) ∧ ∃ r ∈ R, 662177 ≤ r := by
  intro a R ha lo sieve pr bal lock total small two
  exact ResidualPair.ordered_and_large a R lo pr bal lock total small two ha sieve

end ResidualPair

#print axioms ResidualPair.first_hypothesis
