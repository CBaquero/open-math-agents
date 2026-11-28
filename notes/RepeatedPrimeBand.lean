import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
/-!
# A gap for repeated prime divisors in the 63463–131071 branch

Every repeated odd prime exceeds 25500. The case of 25189 needs a sharper
weight at the simple prime 50377. Its first possible simple supplier is at
least 201507 because 100753 is composite.

The leaf grouping and master inequality adapt Erdos1052C16 and Erdos1052C18.
The fixed weights and the 1048573 supplier estimate come from upstream PR
43304. The question about 25111 originates in team notes 209150 and 209167.
The reciprocal sum over repeated primes congruent to 2 modulo 3 is less than
1/74993. This excludes the Fermat prime 65537, forces 64 to divide the
2-adic valuation, and gives a residue-2 prime of the kernel at least 75521
dividing the binary seed. Each result states the parent hypotheses explicitly.
-/
namespace Erdos1052SmallRepeatedPrime

section

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

private def genericCost (u : ℕ) : ℚ :=
  if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
private def specialCost : ℚ := (25000/24999)*(1+4/(48*25000-4))-1
private def cost (z u : ℕ) : ℚ := if u=z then specialCost else genericCost u
private def targetCost : ℚ := 4/3*(90000/89996)*(1/29999)

theorem special_fiber {z : ℕ} {P Q : Finset ℕ} (hz : 25000 ≤ z) (hn3 : z%3≠0)
    (hQP : Q ⊆ P) (hmiss : z%3≠1 ∨ 2*z-1 ∉ P ∨ 8*z-1 ∉ P)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, 1 ≤ k ∧ q+1=2^k*z) :
    ∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1+specialCost := by
  have zq : (25000:ℚ) ≤ z := by exact_mod_cast hz
  by_cases mod1 : z%3=1
  swap
  · have h := fiber3 (by omega : 3 ≤ z) hn3 Q hQ
    rw [if_neg mod1] at h
    refine h.trans ?_
    have hdiv : 2/(3*(z:ℚ)-2) ≤ 2/(3*25000-2) := by gcongr
    unfold specialCost
    linarith
  have miss := hmiss.resolve_left (not_not.mpr mod1)
  have shifted (j : ℕ) (T : Finset ℕ) (hT : T ⊆ Q) (hmod : (2^j*z)%3=1)
      (hge : ∀ q ∈ T, ∀ k : ℕ, 1 ≤ k → q+1 = 2^k*z → j+1 ≤ k) :
      ∏ q ∈ T, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1+4/(3*((2^j*z:ℕ):ℚ)-4) := by
    have hz' : 3 ≤ 2^j*z := by have := Nat.one_le_two_pow (n := j); nlinarith
    have h := fiber3 hz' (by omega) T (fun q ht => by
      obtain ⟨hm,k,hk,eq⟩ := hQ q (hT ht)
      have ge := hge q ht k hk eq
      refine ⟨hm,k-j,by omega,?_⟩
      rw [←Nat.mul_assoc,←pow_add,show k-j+j=k by omega,←eq])
    simpa [hmod] using h
  obtain none1 | none3 := miss
  · have tail := shifted 2 Q (fun _ h => h) (by change (4*z)%3=1; omega) (by
      intro q h k hk eq
      by_contra! bad
      have hm := (hQ q h).1
      interval_cases k <;> norm_num at eq <;> first | omega | exact none1 (show 2*z-1 ∈ P by convert hQP h using 1 <;> omega))
    push_cast at tail
    have hdiv : (4:ℚ)/(3*(2^2*(z:ℚ))-4) ≤ 4/(3*(2^2*25000)-4) := by gcongr
    unfold specialCost
    linarith
  · let T := Q.erase (2*z-1)
    have hT : T ⊆ Q := Finset.erase_subset _ _
    have tail := shifted 4 T hT (by change (16*z)%3=1; omega) (by
      intro q h k hk eq
      by_contra! bad
      have hm := (hQ q (hT h)).1
      have neq := (Finset.mem_erase.mp h).1
      interval_cases k <;> norm_num at eq <;> first | omega | exact none3 (show 8*z-1 ∈ P by convert hQP (hT h) using 1 <;> omega))
    push_cast at tail
    have hdiv : (4:ℚ)/(3*(2^4*(z:ℚ))-4) ≤ 4/(48*25000-4) := by
      rw [show 3*(2^4*(z:ℚ))=48*z by ring]; gcongr
    let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
    have eb : ∏ q ∈ T,B q ≤ 1+4/(48*25000-4) := tail.trans (by linarith)
    have hfirst : B (2*z-1) ≤ 25000/24999 := by
      have e : ((2*z-1 : ℕ):ℚ)=2*(z:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      unfold B; rw [e,div_le_iff₀ (by linarith)]; linarith
    by_cases hfirstQ : 2*z-1 ∈ Q
    · change (∏ q ∈ Q,B q) ≤ _
      rw [←Finset.mul_prod_erase Q B hfirstQ]
      have hnonneg : 0 ≤ ∏ q ∈ T,B q := Finset.prod_nonneg (fun q h => by
        obtain ⟨_,k,hk,eq⟩ := hQ q (hT h)
        have : 1 ≤ 2^k := Nat.one_le_two_pow
        have q2 : 2 ≤ q := by nlinarith
        unfold B
        apply div_nonneg (by positivity)
        have hq1 : (1:ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
        linarith)
      exact (mul_le_mul hfirst eb hnonneg (by norm_num)).trans (by norm_num [specialCost])
    · have he : T=Q := Finset.erase_eq_of_notMem hfirstQ
      rw [he] at eb
      exact eb.trans (by norm_num [specialCost])

theorem sparse_cost {N : Finset ℕ} {z : ℕ} (hzN : z ∈ N) (hhi : z ≤ 25500)
    (hN : ∀ q ∈ N, q.Prime ∧ 25000 ≤ q)
    (hyp : ∏ q ∈ N, (1+5/(q:ℚ)) ≤ 5001/5000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, cost z u ≤ targetCost := by
  let C : ℚ := 4/3*(75000/74996)
  let V := U.erase z
  have Vsub : V ⊆ U := Finset.erase_subset _ _
  have hz := (hN z hzN).2
  have zV : z ∉ V := Finset.notMem_erase _ _
  have n1 : 1 ∉ insert z V := by
    intro h
    rcases Finset.mem_insert.mp h with e | h
    · omega
    · exact (hU 1 (Vsub h)).2.1 rfl
  have hσ := smooth_recip N (fun q h => (hN q h).1) (insert 1 (insert z V)) (fun u h => by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero, fun r pr rd => False.elim (pr.not_dvd_one rd)⟩
    rcases Finset.mem_insert.mp h with he | h
    · subst u
      exact ⟨by omega,fun r pr rd => ((Nat.prime_dvd_prime_iff_eq pr (hN z hzN).1).mp rd).symm ▸ hzN⟩
    · exact ⟨(hU u (Vsub h)).1,(hU u (Vsub h)).2.2⟩)
  rw [Finset.sum_insert n1,Finset.sum_insert zV] at hσ
  have hπ := prod_recip_25000 (fun q h => (hN q h).2) hyp
  have zlo : (25000:ℚ) ≤ z := by exact_mod_cast hz
  have zhi : (z:ℚ) ≤ 25500 := by exact_mod_cast hhi
  have qrec : (1:ℚ)/25500 ≤ 1/(z:ℚ) := by gcongr
  have rem : (∑ u ∈ V, 1/(u:ℚ)) ≤ 1/24999 - 1/25500 := by
    have hh := hσ.trans hπ
    norm_num only [Nat.cast_one,div_one] at hh
    linarith only [hh,qrec]
  have bd : (∑ u ∈ V, cost z u) ≤ C*(1/24999-1/25500) := by
    calc (∑ u ∈ V, cost z u) ≤ ∑ u ∈ V, C*(1/(u:ℚ)) := Finset.sum_le_sum fun u h => by
           have hUu := hU u (Vsub h)
           have hge := (hN _ (hUu.2.2 _ (Nat.minFac_prime hUu.2.1) (Nat.minFac_dvd u))).2
           have ule := Nat.minFac_le (Nat.pos_of_ne_zero hUu.1)
           have b := xw_le (c := 25000) (by norm_num) (show 25000 ≤ u by omega)
           dsimp [cost,genericCost,C]
           rw [if_neg (Finset.mem_erase.mp h).1]
           norm_num at b ⊢
           exact b
         _ = C*(∑ u ∈ V,1/(u:ℚ)) := (Finset.mul_sum _ _ _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left rem (by norm_num [C])
  by_cases h : z ∈ U
  · rw [←Finset.sum_erase_add _ _ h]
    change (∑ u ∈ V, cost z u) + cost z z ≤ _
    rw [show cost z z = specialCost by simp [cost]]
    exact (add_le_add bd (le_refl specialCost)).trans (show C*(1/24999-1/25500)+specialCost ≤ targetCost by norm_num [C,specialCost,targetCost])
  · have he : V=U := Finset.erase_eq_of_notMem h
    rw [he] at bd
    exact bd.trans (show C*(1/24999-1/25500) ≤ targetCost by norm_num [C,targetCost])

private def capped (q : ℕ) : ℚ :=
  if q=50377 then 50378/50377*(201508/201506) else ((q:ℚ)+1)/((q:ℚ)-1)

private theorem capped_bounds {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ capped q ∧ capped q ≤ ((q:ℚ)+1)/((q:ℚ)-1) := by
  by_cases e : q=50377
  · subst q; norm_num [capped]
  · rw [capped,if_neg e]
    have h : (1:ℚ) ≤ q := by exact_mod_cast hq
    exact ⟨div_nonneg (by linarith) (by linarith),le_refl _⟩

private theorem exceptional_fiber {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, 1 ≤ k ∧ q+1=2^k*25189) :
    ∏ q ∈ Q, capped q ≤ 1+specialCost := by
  let T := Q.erase 50377
  have hT : T ⊆ Q := Finset.erase_subset _ _
  have lower (q : ℕ) (hq : q ∈ Q) : 1 ≤ q := by
    obtain ⟨_,k,_,e⟩ := hQ q hq
    have := Nat.one_le_two_pow (n := k)
    omega
  have tail := fiber3 (show 3 ≤ 100756 by decide) (show 100756%3≠0 by decide) T (fun q h => by
    obtain ⟨hm,k,hk,eq⟩ := hQ q (hT h)
    have neq := (Finset.mem_erase.mp h).1
    have ge : 3 ≤ k := by
      by_contra! bad
      interval_cases k <;> norm_num at eq <;> omega
    refine ⟨hm,k-2,by omega,?_⟩
    rw [show (100756:ℕ)=2^2*25189 by decide,←Nat.mul_assoc,←pow_add,show k-2+2=k by omega,←eq])
  rw [if_pos (by decide : 100756%3=1)] at tail
  have htail : ∏ q ∈ T,capped q ≤ 1+4/(3*100756-4) :=
    (Finset.prod_le_prod (fun q h => (capped_bounds (lower q (hT h))).1)
      (fun q h => (capped_bounds (lower q (hT h))).2)).trans tail
  by_cases h : 50377 ∈ Q
  · rw [←Finset.mul_prod_erase Q capped h]
    exact (mul_le_mul_of_nonneg_left htail (capped_bounds (show 1 ≤ 50377 by decide)).1).trans
      (show capped 50377*(1+4/(3*100756-4)) ≤ 1+specialCost by norm_num [capped,specialCost])
  · rw [show T=Q from Finset.erase_eq_of_notMem h] at htail
    exact htail.trans (by norm_num [specialCost])

theorem nleaf_special {N P : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (z : ℕ) (hz : 25000 ≤ z) (miss : (z%3 ≠ 1 ∨ 2*z-1 ∉ P ∨ 8*z-1 ∉ P) ∨ z=25189) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (cost z u) ≤ D)
    (L : Finset ℕ) (hLP : L ⊆ P)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, capped q ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (cost z u) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    by_cases eq : u=z
    · simp [cost,eq,specialCost] <;> norm_num
    rw [cost,if_neg eq]
    unfold genericCost
    split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (cost z u))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact (capped_bounds hx1).1
  · have F : ∀ q ∈ L.filter (fun q => (q+1)/2^(q+1).factorization 2=u),
        (q+1)%3=2 ∧ ∃ k : ℕ, 1 ≤ k ∧ q+1=2^k*u := fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩
    have cmp : (∏ q ∈ L.filter (fun q => (q+1)/2^(q+1).factorization 2=u),capped q) ≤
        ∏ q ∈ L.filter (fun q => (q+1)/2^(q+1).factorization 2=u),((q:ℚ)+1)/((q:ℚ)-1) := by
      have point (q) (hq : q ∈ L.filter (fun q => (q+1)/2^(q+1).factorization 2=u)) : 1 ≤ q := by
        have := (hL q (Finset.mem_filter.mp hq).1).1
        omega
      exact Finset.prod_le_prod (fun q h => (capped_bounds (point q h)).1)
        (fun q h => (capped_bounds (point q h)).2)
    by_cases he : u = z
    · subst u
      rw [cost,if_pos rfl]
      rcases miss with miss | e
      · exact cmp.trans (special_fiber hz (h3 z hu').2.1 (fun _ hh => hLP (Finset.mem_filter.mp hh).1) miss F)
      · subst z; exact exceptional_fiber F
    · rw [cost,if_neg he]
      exact cmp.trans (fiber3 (h3 u hu').1 (h3 u hu').2.1 _ F)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (cost z u)) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (cost z u)) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (cost z u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem masterU_special {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (z : ℕ) (hz : 25000 ≤ z) (miss : (z%3 ≠ 1 ∨ 2*z-1 ∉ P ∨ 8*z-1 ∉ P) ∨ z=25189) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (cost z u) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h50377 : β 50377 ≤ capped 50377)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 281474976710657 / 281474976710656 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => show β q ≤ capped q by
        by_cases e : q=50377
        · exact e ▸ h50377
        · rw [capped,if_neg e]; exact (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_special (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) z hz miss D hD1 hD _
      (fun _ hq => hLP _ (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    have h48 : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48] at hinv
    linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  linarith

lemma T1048573_13947 {p : ℕ} (hp : p.Prime) (hd : 1048573 ∣ p + 1)
    (hsq : ¬ 1048573 * 1048573 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 1048573 ∨ 13947 ≤ r) :
    2147477503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 1048573 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 419429) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 1398097) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 1198369) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 5592389) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 6710867) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 22369557) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 13) (b := 10324411) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 89478229) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 107373875) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 357912917) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 1048573 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h
    · subst h; exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

lemma node_special {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (z : ℕ) (hz : 25000 ≤ z) (miss : (z%3 ≠ 1 ∨ 2*z-1 ∉ P ∨ 8*z-1 ∉ P) ∨ z=25189)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (cost z u) ≤
        4 / 3 * (90000 / 89996) * (1 / 29999))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (h127 : 127 ∉ P)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h7933 : 7933 ∈ P)
    (h63463 : 63463 ∈ P) (h8191 : 8191 ∉ P) (h19423 : 19423 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h7933N : 7933 ∉ N := fun h => by have := hN25 7933 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) h3967N p hp 7933 h7933 hd (by norm_num)
  have T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463 := fun p hp hd =>
    S2 7933 (by norm_num) (by norm_num) h7933N p hp 63463 h63463 hd (by norm_num)
  have gap := gap9 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h7933
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 7933 ∨ 13947 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e7933 : r = 7933; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e7933))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e7933)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656))) else
      if p = 19 then 20 / 19 * (608 / 607 * (16931658 / 16931656)) else
      if p = 607 then 608 / 607 * (16931658 / 16931656) else
      if p = 7 then 8 / 7 * (224 / 223 * (6220362 / 6220360)) else
      if p = 223 then 224 / 223 * (6220362 / 6220360) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)))) else
      if p = 3967 then 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920))) else
      if p = 7933 then 7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)) else
      if p = 63463 then 63464 / 63463 * (1770236922 / 1770236920) else
      if p = 127 then 1 else
      if p = 8191 then 1 else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) else
      if p = 1048573 then 1048574 / 1048573 * (2147477504 / 2147477502) else
      if p = 50377 then 50378/50377*(201508/201506) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (16931658 / 16931656)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (16931658 / 16931656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (6220362 / 6220360)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (6220362 / 6220360) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)))) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920))) := by rw [hβ]; norm_num
  have b7933 : β 7933 = 7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)) := by rw [hβ]; norm_num
  have b63463 : β 63463 = 63464 / 63463 * (1770236922 / 1770236920) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 1 := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have b50377 : β 50377 = 50378/50377*(201508/201506) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 7933 → c ≠ 63463 → c ≠ 127 → c ≠ 8191 → c ≠ 131071 → c ≠ 524287 → c ≠ 1048573 → c ≠ 50377 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104 e503 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e7933, if_neg e63463, if_neg e127, if_neg e8191, if_neg e131,
        if_neg e524, if_neg e104, if_neg e503]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e7933 : p = 7933; · subst e7933; rw [b7933]; norm_num
    by_cases e63463 : p = 63463; · subst e63463; rw [b63463]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; exact absurd hp h8191
    by_cases e131 : p = 131071; · subst e131; rw [b131071]; norm_num
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    by_cases e104 : p = 1048573; · subst e104; rw [b1048573]; norm_num
    by_cases e503 : p = 50377; · subst e503; rw [b50377]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104 e503]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterU_special hP hN hK hKr hNb z hz miss (4 / 3 * (90000 / 89996) * (1 / 29999)) (by norm_num) hD E
    hm T3 β hB (by rw [b50377]; norm_num [capped]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 16931657 ≤ p := T607_13947 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            by_cases e7933 : r = 7933
            · subst e7933; obtain rfl := T7933 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (t := 16931657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 6220361 ≤ p := T223_13947 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (t := 6220361) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967; · subst e3967; obtain rfl : p = 7933 := T3967 p hp hd; rw [b3967, b7933]; norm_num
    by_cases e7933 : c = 7933; · subst e7933; obtain rfl : p = 63463 := T7933 p hp hd; rw [b7933, b63463]; norm_num
    by_cases e63463 : c = 63463
    · subst e63463
      have hge : 1770236921 ≤ p := T63463_13947 (hP p hp).1 hd
        (S4b 63463 (hP 63463 hc).1 (by norm_num) (hPN 63463 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b63463]
      exact step_ge (t := 1770236921) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; exact absurd hc h8191
    by_cases e131 : c = 131071
    · subst e131
      have hge : 4194271 ≤ p := T131071_13947 (hP p hp).1 hd
        (S4b 131071 (hP 131071 hc).1 (by norm_num) (hPN 131071 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524 : c = 524287
    · subst e524
      by_cases hp104 : p = 1048573
      · subst hp104; rw [b524287, b1048573]; norm_num
      · have hge : 16777183 ≤ p := T524287_no104 (hP p hp).1 hd
          (S4b 524287 (hP 524287 hc).1 (by norm_num) (hPN 524287 hc) p hp)
          (fun r hr hr2 hrd => by
            rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
            · omega
            · have := hmin r hr hr2 hrN hrd; omega)
          hp104
        rw [b524287]
        exact step_ge (t := 16777183) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e104 : c = 1048573
    · subst e104
      have hge : 2147477503 ≤ p := T1048573_13947 (hP p hp).1 hd
        (S4b 1048573 (hP 1048573 hc).1 (by norm_num) (hPN 1048573 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b1048573]
      exact step_ge (t := 2147477503) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e503 : c=50377
    · subst c
      have lb : 201507 ≤ p := by
        obtain ⟨j,eq⟩ := hd
        by_contra! small
        have hj : j ≤ 3 := by omega
        have prime := (hP p hp).1
        have opts : p=50376 ∨ p=100753 ∨ p=151130 := by
          interval_cases j <;> norm_num at eq <;> omega
        rcases opts with v | v | v
        · rw [v] at prime; norm_num at prime
        · rw [v] at prime; norm_num at prime
        · rw [v] at prime; norm_num at prime
      rw [b50377]
      exact step_ge (t := 201507) (by norm_num) lb (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104 e503) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]
  · rw [b131071]; norm_num
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

private theorem band_sieve {z : ℕ} (lo : 25000 ≤ z) (hi : z ≤ 25500) (hm : z%3=1)
    (pz : z.Prime) (p2 : (2*z-1).Prime) (p8 : (8*z-1).Prime) : z=25189 := by
  have table : ∀ i : Fin 501, let t := 25000+i.val; t%3=1 →
      t.Coprime (Nat.factorial 97) → (2*t-1).Coprime (Nat.factorial 97) →
      (8*t-1).Coprime (Nat.factorial 97) → t=25189 := by decide +kernel
  let i : Fin 501 := ⟨z-25000,by omega⟩
  have eq : 25000+i.val=z := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [eq] at h
  exact h hm (pz.coprime_factorial_of_lt (by omega)) (p2.coprime_factorial_of_lt (by omega))
    (p8.coprime_factorial_of_lt (by omega))

theorem repeated_prime_gt_25500 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    ∀ z ∈ S, 25500 < z := by
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hgap2 z hz
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P := (hmem 63463).mpr ⟨by norm_num, by norm_num, h63, fun hx =>
    h63n ((hS 63463).mp hx).2.2⟩
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have h127 : 127 ∉ P := fun hx => by
    rcases hgap2 127 (by norm_num) ((hmem 127).mp hx).2.2.1 (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1

  by_contra! hi
  have lo := hge z hz
  have miss : (z%3≠1 ∨ 2*z-1 ∉ P ∨ 8*z-1 ∉ P) ∨ z=25189 := by
    by_cases hm : z%3=1
    · by_cases h2 : 2*z-1 ∈ P
      · by_cases h8 : 8*z-1 ∈ P
        · exact Or.inr (band_sieve lo hi hm (hNS z hz).1 (hP _ h2).1 (hP _ h8).1)
        · tauto
      · tauto
    · tauto
  exact node_special hP hPN hNS hK hKr hKK1 hNb hge z lo miss
    (sparse_cost hz hi (fun w hw => ⟨(hNS w hw).1,hge w hw⟩) hthin)
    E h48 T3 T5 h127 m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423

private theorem cost_mass_bound {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (thin : ∏ z ∈ N, (1+5/(z:ℚ)) ≤ 5001/5000)
    (mass : (1:ℚ)/74993 ≤ ∑ z ∈ N.filter (fun z => z%3=2), 1/(z:ℚ))
    (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, cost 25189 u ≤ targetCost := by
  let A : ℚ := 4/3*(75000/74996)
  let B : ℚ := 2/3*(75000/74998)
  let T := N.filter (fun z => z%3=2)
  let V := U ∪ T
  have tsub : T ⊆ V := Finset.subset_union_right
  have usub : U ⊆ V := Finset.subset_union_left
  have hv (u : ℕ) (hu : u ∈ V) :
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := by
    rcases Finset.mem_union.mp hu with h | h
    · exact hU u h
    · have um := (Finset.mem_filter.mp h).1
      have pu := (hN u um).1
      exact ⟨pu.ne_zero,pu.ne_one,fun r hr hd => ((Nat.prime_dvd_prime_iff_eq hr pu).mp hd).symm ▸ um⟩
  have vge (u : ℕ) (hu : u ∈ V) : 25000 ≤ u := by
    obtain ⟨h0,h1,hr⟩ := hv u hu
    have := (hN _ (hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u))).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have sm := smooth_recip N (fun p h => (hN p h).1) (insert 1 V) (fun u h => by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero, fun _ hp hd => False.elim (hp.not_dvd_one hd)⟩
    · exact ⟨(hv _ h).1,(hv _ h).2.2⟩)
  have e1 : 1 ∉ V := fun h => (hv 1 h).2.1 rfl
  rw [Finset.sum_insert e1] at sm
  have sm' := sm.trans (prod_recip_25000 (fun p h => (hN p h).2) thin)
  norm_num only [Nat.cast_one,div_one] at sm'
  have vs : ∑ u ∈ V,1/(u:ℚ) ≤ 1/24999 := by linarith only [sm']
  have bound (u : ℕ) (hu : u ∈ V) : genericCost u ≤ A*(1/(u:ℚ)) := by
    have b := xw_le (c := 25000) (by norm_num) (vge u hu)
    norm_num [genericCost,A] at b ⊢
    exact b
  have small (u : ℕ) (hu : u ∈ T) : genericCost u ≤ B*(1/(u:ℚ)) := by
    have hm := (Finset.mem_filter.mp hu).2
    have lo : (25000:ℚ) ≤ u := by exact_mod_cast vge u (tsub hu)
    rw [genericCost,if_neg (by omega)]
    change 2/(3*(u:ℚ)-2) ≤ (2/3*(75000/74998))*(1/u)
    rw [div_le_iff₀ (by linarith)]
    field_simp [show (u:ℚ) ≠ 0 by linarith]
    linarith
  have cmp : (∑ u ∈ U,cost 25189 u) ≤ ∑ u ∈ V,genericCost u := by
    refine (Finset.sum_le_sum (fun u hu => show cost 25189 u ≤ genericCost u by
      by_cases e : u=25189
      · subst u; norm_num [cost,specialCost,genericCost]
      · simp [cost,e])).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg usub (fun u hu _ => by
      have lo : (25000:ℚ) ≤ u := by exact_mod_cast vge u hu
      unfold genericCost; split_ifs <;> exact div_nonneg (by norm_num) (by linarith))
  have tbd := Finset.sum_le_sum small
  rw [←Finset.mul_sum] at tbd
  have rbd := Finset.sum_le_sum (fun u (h : u ∈ V \ T) => bound u (Finset.mem_sdiff.mp h).1)
  rw [←Finset.mul_sum] at rbd
  have splitCost := Finset.sum_sdiff tsub (f := genericCost)
  have splitRec := Finset.sum_sdiff tsub (f := fun u : ℕ => 1/(u:ℚ))
  change (1:ℚ)/74993 ≤ ∑ u ∈ T,1/(u:ℚ) at mass
  dsimp only [A,B,targetCost] at *
  linarith only [tbd,rbd,splitCost,splitRec,vs,cmp,mass]


theorem reciprocal_mass_mod_three : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    (∑ z ∈ S.filter (fun z => z%3=2), 1/(z:ℚ)) < 1/74993 := by
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hgap2
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P := (hmem 63463).mpr ⟨by norm_num, by norm_num, h63, fun hx =>
    h63n ((hS 63463).mp hx).2.2⟩
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have h127 : 127 ∉ P := fun hx => by
    rcases hgap2 127 (by norm_num) ((hmem 127).mp hx).2.2.1 (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1

  by_contra! mass
  exact node_special hP hPN hNS hK hKr hKK1 hNb hge 25189 (by decide) (Or.inr rfl)
    (cost_mass_bound (fun w hw => ⟨(hNS w hw).1,hge w hw⟩) hthin mass)
    E h48 T3 T5 h127 m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423

private theorem seed_order_128 {a q : ℕ} (ha : 64 ∣ a) (hq : q.Prime)
    (hne : q ≠ 2) (hd : q ∣ 2^a+1) : 128 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hz
    exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz)))
  have hneg : (2 : ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  let u : ZMod q := (2 : ZMod q)^(a/64)
  have h64 : u^64 = -1 := by simpa [u,←pow_mul,show a/64*64=a by omega] using hneg
  have hnot : u^(2^6) ≠ 1 := by
    change u^64 ≠ 1
    rw [h64]
    intro he
    apply hn
    linear_combination -he
  have hfin : u^(2^(6+1))=1 := by
    change u^(64*2)=1
    rw [pow_mul,h64]; norm_num
  have h128 : orderOf u=128 := orderOf_eq_prime_pow hnot hfin
  exact (h128 ▸ orderOf_pow_dvd (x := (2:ZMod q)) (a/64)).trans (ZMod.orderOf_dvd_card_sub_one hn)


private theorem odd_part_if64 {a : ℕ} (h16 : 16 ∣ a) (hbad : a%64≠32) (h64 : ¬64 ∣ a) :
    Odd (a/16) := by
  obtain ⟨t,eq⟩ := h16
  have tm : t%4≠2 := by omega
  have tn : t%4≠0 := by omega
  exact ⟨t/2,by omega⟩
private theorem interval_mass {q : ℕ} (lo : 74993 < q) (hi : q < 75521)
    (hm : q%3=2) (ho : 128 ∣ q-1) : q=75137 := by
  obtain ⟨k,eq⟩ := ho
  have lo' : 586 ≤ k := by omega
  have hi' : k ≤ 589 := by omega
  interval_cases k <;> omega
private theorem three_dvd_successor_of_mod_two (q : ℕ) (hm : q%3=2) : 3 ∣ q+1 := by omega

private theorem fermat_65537_seed {a : ℕ} (h16 : 16 ∣ a) (odd : Odd (a/16)) :
    65537 ∣ 2^a+1 := by
  have h := odd.nat_add_dvd_pow_add_pow (2^16) 1
  have e : 16*(a/16)=a := by omega
  rwa [one_pow,←pow_mul,e] at h

theorem seed_and_exponent : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    (∀ q : ℕ, q.Prime → q ∣ n → q%3=2 → q≠2 → q≠5 → 74993 < q) ∧
    ¬ 65537 ∣ n ∧ 64 ∣ padicValNat 2 n ∧
    ∃ q ∈ S, q ∣ 2^(padicValNat 2 n)+1 ∧ q%3=2 ∧ 128 ∣ q-1 ∧ 75521 ≤ q := by
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hgap2
  have mass := reciprocal_mass_mod_three n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64
    h31 h223 h607 h3967 h48 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hgap2
  have core (q : ℕ) (hq : q ∈ S) (hm : q%3=2) : 74993 < q := by
    have sub : q ∈ S.filter (fun q => q%3=2) := Finset.mem_filter.mpr ⟨hq,hm⟩
    have b := Finset.single_le_sum (f := fun p : ℕ => (1:ℚ)/p)
      (fun p (hp : p ∈ S.filter (fun q => q%3=2)) => by positivity) sub
    have hpos : (0:ℚ)<q := by exact_mod_cast ((hS q).mp hq).1.pos
    have cmp := b.trans_lt mass
    rw [div_lt_div_iff₀ hpos (show (0:ℚ) < 74993 by norm_num)] at cmp
    exact_mod_cast (show (74993:ℚ)<q by linarith only [cmp])
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 h hS h2
  obtain ⟨_,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have out (p : ℕ) (hp : p<25000) : p ∉ S := fun hs => (Nat.not_le_of_lt hp) (hge p hs)
  have m5 := (hmem 5).mpr ⟨by norm_num,by decide,h5,out 5 (by decide)⟩
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by norm_num) (out 3 (by norm_num)) p hp 5 m5 hd (by norm_num)
  have forbid (q : ℕ) (hq : q ∈ P) (hm : q%3=2) : q=5 := T3 q hq (three_dvd_successor_of_mod_two q hm)
  have gap (q : ℕ) (hp : q.Prime) (hd : q ∣ n) (hm : q%3=2) (h2 : q≠2) (h5 : q≠5) :
      74993 < q := by
    by_cases hq : q ∈ S
    · exact core q hq hm
    · exact (h5 (forbid q ((hmem q).mpr ⟨hp,h2,hd,hq⟩) hm)).elim
  have prime : Nat.Prime 65537 := by norm_num
  have noF : ¬ 65537 ∣ n := fun hd => by
    exact (by decide : ¬74993 < 65537) (gap 65537 prime hd (by decide) (by decide) (by decide))
  have ha64 : 64 ∣ padicValNat 2 n := by
    by_contra bad
    have odd : Odd ((padicValNat 2 n)/16) := odd_part_if64 h16 h64 bad
    have hd := fermat_65537_seed h16 odd
    have outside : 65537 ∉ S := fun hs => (by decide : ¬74993 < 65537) (core 65537 hs (by decide))
    exact noF ((hmem 65537).mp (seed 65537 prime (by decide) outside hd)).2.2.1
  obtain ⟨⟨q,hq,hseed,hm⟩,_⟩ := hres S (Finset.Subset.refl _) (fun w hw =>
    ⟨((hS w).mp hw).1,hadm1 w hw⟩) hadm2
  have lo := core q hq hm
  have hp := ((hS q).mp hq).1
  have ho := seed_order_128 ha64 hp ((hS q).mp hq).2.1 hseed
  refine ⟨gap,noF,ha64,q,hq,hseed,hm,ho,?_⟩
  by_contra! small
  have eq : q=75137 := interval_mass lo small hm ho
  rw [eq] at hp
  norm_num at hp

end
end Erdos1052SmallRepeatedPrime
