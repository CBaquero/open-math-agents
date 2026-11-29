import OMAReductions.R_Erdos101_erdos_101_R3

/-! In the Erdős 101 anchor reduction, write n for the total number of points
and b for the number of anchors. The exact incidence identity gives a finite bound
below anchor density two. When b² ≤ 2n, deleting at most one fifth of the anchors
eliminates all collinear triples in the retained anchors, while their two-secant
closure still contains at least 7n/25 of the original points. -/

namespace AnchorSecantBudget
open EuclideanGeometry
open scoped Classical

abbrev PlaneLine := AffineSubspace ℝ ℝ²

noncomputable def chords (B : Finset ℝ²) : Finset PlaneLine :=
  B.offDiag.image (fun u => line[ℝ, u.1, u.2])

noncomputable def points (X : Finset ℝ²) (L : PlaneLine) := X.filter (fun p => p ∈ L)

noncomputable def degree (B : Finset ℝ²) (p : ℝ²) := ((chords B).filter (fun L => p ∈ L)).card

lemma chord_mem {B : Finset ℝ²} {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (ne : a ≠ b) :
    line[ℝ, a, b] ∈ chords B :=
  Finset.mem_image.mpr ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩, rfl⟩

lemma pair_count (B : Finset ℝ²) :
    (∑ L ∈ chords B, ((points B L).card * (points B L).card - (points B L).card)) =
      B.card * B.card - B.card := by
  let f (u : ℝ² × ℝ²) := line[ℝ, u.1, u.2]
  have maps : Set.MapsTo f (B.offDiag : Set (ℝ² × ℝ²)) (chords B) :=
    fun u hu => Finset.mem_image_of_mem _ hu
  have fiber (L : PlaneLine) (hl : L ∈ chords B) :
      B.offDiag.filter (fun u => f u = L) = (points B L).offDiag := by
    obtain ⟨⟨a,b⟩, _, rfl⟩ := Finset.mem_image.mp hl
    ext ⟨p,q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, points, f]
    constructor
    · rintro ⟨⟨hp,hq,ne⟩, eq⟩
      rw [← eq]
      exact ⟨⟨hp, left_mem_affineSpan_pair ..⟩, ⟨hq, right_mem_affineSpan_pair ..⟩, ne⟩
    · rintro ⟨⟨hp,hpL⟩, ⟨hq,hqL⟩, ne⟩
      exact ⟨⟨hp,hq,ne⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL ne⟩
  have total := (Finset.card_eq_sum_card_fiberwise maps).symm
  rw [Finset.offDiag_card] at total
  refine Eq.trans (Finset.sum_congr rfl (fun L hl => ?_)) total
  rw [fiber L hl, Finset.offDiag_card]

lemma capacity {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²))
    {L : PlaneLine} (hl : L ∈ chords B) :
    2 ≤ (points B L).card ∧ (points T L).card ≤ 4 := by
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp hab
  constructor
  · exact Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩,
      b, Finset.mem_filter.mpr ⟨hb,right_mem_affineSpan_pair ..⟩, ne⟩
  · by_contra! high
    obtain ⟨U, inc, sz⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from high)
    apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (inc.trans (Finset.filter_subset ..)))
      U.finite_toSet (by simpa using sz)
    apply Collinear.subset (fun p hp => (Finset.mem_filter.mp (inc hp)).2)
    rw [collinear_iff_rank_le_one, ← direction_affineSpan,
      AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact collinear_pair ℝ a b

lemma valence {T B : Finset ℝ²}
    (cover : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
    {p : ℝ²} (hp : p ∈ T \ B) : 2 ≤ degree B p := by
  have ⟨pt,pb⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ne₁,ne₂,distinct,on₁,on₂⟩ := (cover p pt).resolve_left pb
  exact Finset.one_lt_card.mpr ⟨_,Finset.mem_filter.mpr ⟨chord_mem ha hb ne₁,on₁⟩,
    _,Finset.mem_filter.mpr ⟨chord_mem hc hd ne₂,on₂⟩,distinct⟩

/-- Surplus from ordered anchor pairs on a chord with three or four anchors. -/
def penalty (k : ℕ) := (if k = 3 then 5 else 0) + (if k = 4 then 12 else 0)

noncomputable def cost (T B : Finset ℝ²) :=
  (∑ L ∈ chords B, (penalty (points B L).card + (4 - (points T L).card))) +
  ∑ p ∈ T \ B, (degree B p - 2)

private lemma line_arithmetic {b u t : ℕ} (h2 : 2 ≤ b) (h4 : t ≤ 4) (split : u + b = t) :
    b * b - b = penalty b + (4 - t) + u := by
  have hb : b ≤ 4 := by omega
  interval_cases b <;> (simp [penalty]; try omega)

theorem identity {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²)) (sub : B ⊆ T)
    (cover : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) :
    2 * T.card + cost T B = B.card * (B.card + 1) := by
  have localCount (L : PlaneLine) (hl : L ∈ chords B) :
      (points B L).card * (points B L).card - (points B L).card =
      penalty (points B L).card + (4 - (points T L).card) + (points (T \ B) L).card := by
    obtain ⟨lo, hi⟩ := capacity cap hl
    apply line_arithmetic lo hi
    have filterDiff : points (T \ B) L = points T L \ points B L := by
      ext p
      simp only [points, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [filterDiff]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ sub)
  have count := (Finset.sum_congr rfl localCount).symm.trans (pair_count B)
  rw [Finset.sum_add_distrib] at count
  have doubleCount : (∑ L ∈ chords B, (points (T \ B) L).card) =
      ∑ p ∈ T \ B, degree B p :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have excess : (∑ p ∈ T \ B, degree B p) =
      (∑ p ∈ T \ B, (degree B p - 2)) + (T \ B).card * 2 := by
    calc
      _ = ∑ p ∈ T \ B, ((degree B p - 2) + 2) :=
        Finset.sum_congr rfl (fun p hp => (Nat.sub_add_cancel (valence cover hp)).symm)
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [doubleCount, excess] at count
  have totalCard := Finset.card_sdiff_add_card_eq_card sub
  have bound : B.card ≤ B.card * B.card := Nat.le_mul_self _
  unfold cost
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem stability {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²)) (sub : B ⊆ T)
    (cover : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
    (near : B.card ^ 2 ≤ 2 * T.card) : cost T B ≤ B.card := by
  have h := identity cap sub cover
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [pow_two] at near
  omega


private lemma deletion_price {b t : ℕ} (lo : 2 ≤ b) (hi : t ≤ 4) (inc : b ≤ t) :
    5 * (b - 2) ≤ penalty b + (4 - t) := by
  have h : b ≤ 4 := by omega
  interval_cases b <;> (simp [penalty]; try omega)

theorem clean {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²)) (sub : B ⊆ T) :
    ∃ G ⊆ B, NonCollinearFor 3 (G : Set ℝ²) ∧ 5 * (B.card - G.card) ≤ cost T B := by
  have pick (L : PlaneLine) (hl : L ∈ chords B) :
      ∃ K ⊆ points B L, K.card = 2 :=
    Finset.exists_subset_card_eq (capacity cap hl).1
  choose keep inside size using pick
  let removed (L : PlaneLine) := if h : L ∈ chords B then points B L \ keep L h else ∅
  let D := (chords B).biUnion removed
  let G := B \ D
  have remSub : D ⊆ B := by
    intro p hp
    obtain ⟨L,hL,hp⟩ := Finset.mem_biUnion.mp hp
    have : p ∈ points B L \ keep L hL := by simpa only [removed, dif_pos hL] using hp
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp this).1).1
  have price (L : PlaneLine) (hL : L ∈ chords B) :
      5 * (removed L).card ≤ penalty (points B L).card + (4 - (points T L).card) := by
    rw [show removed L = points B L \ keep L hL from dif_pos hL,
      Finset.card_sdiff_of_subset (inside L hL), size L hL]
    have ⟨lo,hi⟩ := capacity cap hL
    exact deletion_price lo hi (Finset.card_le_card (Finset.filter_subset_filter _ sub))
  have remBound : 5 * D.card ≤ cost T B := by
    calc
      _ ≤ 5 * ∑ L ∈ chords B, (removed L).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = _ := Finset.mul_sum ..
      _ ≤ ∑ L ∈ chords B, (penalty (points B L).card + (4 - (points T L).card)) :=
        Finset.sum_le_sum price
      _ ≤ _ := Nat.le_add_right _ _
  have gsub : G ⊆ B := Finset.sdiff_subset
  have capG (L : PlaneLine) (hL : L ∈ chords B) : (points G L).card ≤ 2 := by
    refine (Finset.card_le_card (t := keep L hL) ?_).trans (size L hL).le
    intro p hp
    obtain ⟨pg,pl⟩ := Finset.mem_filter.mp hp
    have pb := gsub pg
    by_contra bad
    apply (Finset.mem_sdiff.mp pg).2
    apply Finset.mem_biUnion.mpr
    refine ⟨L,hL,?_⟩
    simp only [removed, dif_pos hL]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨pb,pl⟩,bad⟩
  refine ⟨G,gsub,?_,?_⟩
  · intro U ug finite three col
    have sz : finite.toFinset.card = 3 := (Set.ncard_eq_toFinset_card U finite).symm.trans three
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < finite.toFinset.card by omega)
    have ua := finite.mem_toFinset.mp ha
    have ub := finite.mem_toFinset.mp hb
    have hL := chord_mem (gsub (ug ua)) (gsub (ug ub)) ne
    have on : finite.toFinset ⊆ points G line[ℝ,a,b] := by
      intro p hp
      have up := finite.mem_toFinset.mp hp
      exact Finset.mem_filter.mpr ⟨ug up,col.mem_affineSpan_of_mem_of_ne ua ub up ne⟩
    have h := (Finset.card_le_card on).trans (capG _ hL)
    omega
  · have gcard : G.card + D.card = B.card := Finset.card_sdiff_add_card_eq_card remSub
    rw [show B.card - G.card = D.card by omega]
    exact remBound


def Generated (G : Finset ℝ²) (p : ℝ²) : Prop :=
  p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

/-- Point loss on deletion of anchors, using the unordered-pair count from the earlier anchor-coordinate certificate. -/
theorem off_pair {B T P : Finset ℝ²} (hB : B⊆T) (hP : P∈B.powersetCard 2)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) :
    ((T.filter (fun p => p∈affineSpan ℝ (P : Set ℝ²))) \ B).card ≤ 2 := by
  classical
  obtain ⟨hPB,hP2⟩ := Finset.mem_powersetCard.mp hP
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hP2
  let L := line[ℝ,a,b]
  let F := T.filter (fun p => p∈L)
  have hF4 : F.card ≤ 4 := by
    by_contra! h
    obtain ⟨A,hA,hA5⟩ := Finset.exists_subset_card_eq (show 5 ≤ F.card by omega)
    apply hc (A : Set ℝ²) (Finset.coe_subset.mpr (hA.trans (Finset.filter_subset ..))) A.finite_toSet (by simpa using hA5)
    apply Collinear.subset (s₂ := (L : Set ℝ²)) (fun p hp => (Finset.mem_filter.mp (hA hp)).2)
    rw [collinear_iff_rank_le_one,←direction_affineSpan,AffineSubspace.affineSpan_coe]
    change Module.rank ℝ (line[ℝ,a,b]).direction ≤ 1
    rw [direction_affineSpan]
    exact (collinear_iff_rank_le_one ℝ _).mp (collinear_pair ℝ a b)
  have hAB : ({a,b} : Finset ℝ²) ⊆ F := by
    intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨hB (hPB hp),?_⟩
    apply subset_affineSpan ℝ
    simpa using hp
  have hs : F \ B ⊆ F \ ({a,b} : Finset ℝ²) := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,fun h => (Finset.mem_sdiff.mp hp).2 (hPB h)⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hAB,Finset.card_pair hab] at hh
  simpa [F,L] using (show (F\B).card≤2 by omega)

theorem deletion {B T G : Finset ℝ²} (hB : B⊆T) (hG : G⊆B)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hgen : ∀p∈T, Generated B p) :
    (T.filter (fun p => ¬Generated G p)).card ≤ (B.card-G.card) +
      2*(B.card.choose 2-G.card.choose 2) := by
  classical
  let K := B.powersetCard 2 \ G.powersetCard 2
  let H := fun P : Finset ℝ² => (T.filter (fun p => p ∈ affineSpan ℝ (P : Set ℝ²))) \ B
  have lost {p a b : ℝ²} (hw : a∈B) (hz : b∈B) (hd : a≠b) (hbad : ¬(a∈G ∧ b∈G))
      (hT : p∈T) (hnot : p∉B) (hL : p∈line[ℝ,a,b]) : p∈K.biUnion H := by
    have pair (X : Finset ℝ²) : ({a,b} : Finset ℝ²)∈X.powersetCard 2 ↔ a∈X ∧ b∈X := by simp [Finset.mem_powersetCard,Finset.insert_subset_iff, Finset.singleton_subset_iff,hd]
    apply Finset.mem_biUnion.mpr
    refine ⟨{a,b},Finset.mem_sdiff.mpr ⟨(pair B).mpr ⟨hw,hz⟩,fun h => hbad ((pair G).mp h)⟩,?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hT,by simpa using hL⟩,hnot⟩
  have hsub : T.filter (fun p => ¬Generated G p) ⊆ (B\G) ∪ K.biUnion H := by
    intro p hp
    obtain ⟨hT,hng⟩ := Finset.mem_filter.mp hp
    by_cases hm : p∈B
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm,fun hg => hng (Or.inl hg)⟩)
    apply Finset.mem_union_right
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hl,h1,h2⟩ := (hgen p hT).resolve_left hm
    by_cases hx : a∈G ∧ b∈G
    · apply lost hc hd hcd _ hT hm h2
      exact fun hy => hng (Or.inr ⟨a,hx.1,b,hx.2,c,hy.1,d,hy.2,hab,hcd,hl,h1,h2⟩)
    · exact lost ha hb hab hx hT hm h1
  have small : ∀ P∈K, (H P).card ≤ 2 := fun P h => off_pair hB (Finset.mem_sdiff.mp h).1 hc
  have hs : (K.biUnion H).card ≤ 2*K.card := by
    calc (K.biUnion H).card ≤ ∑ P ∈ K, (H P).card := Finset.card_biUnion_le
         _ ≤ ∑ _P ∈ K, 2 := Finset.sum_le_sum small
         _ = _ := by simp [Nat.mul_comm]
  have hKG : G.powersetCard 2 ⊆ B.powersetCard 2 := fun P h => by
    obtain ⟨hP,h2⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_powersetCard.mpr ⟨hP.trans hG,h2⟩
  have hk : K.card = B.card.choose 2 - G.card.choose 2 := by simp [K,Finset.card_sdiff_of_subset hKG]
  rw [hk] at hs
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [Finset.card_sdiff_of_subset hG] at hu
  omega

theorem twice_choose_add (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem deletion_square {B T G : Finset ℝ²} (hB : B⊆T) (hG : G⊆B)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hgen : ∀p∈T, Generated B p) :
    (T.filter (fun p => ¬Generated G p)).card ≤ B.card^2-G.card^2 := by
  have h := deletion hB hG hc hgen
  have hn := Finset.card_le_card hG
  have hm := Nat.choose_le_choose 2 hn
  have h1 := twice_choose_add B.card
  have h2 := twice_choose_add G.card
  omega

theorem retained {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²))
    (sub : B ⊆ T) (cover : ∀ p ∈ T, Generated B p) (near : B.card ^ 2 ≤ 2 * T.card) :
    ∃ G ⊆ B, NonCollinearFor 3 (G : Set ℝ²) ∧ 5 * (B.card - G.card) ≤ B.card ∧
      7 * T.card ≤ 25 * (T.filter (Generated G)).card := by
  obtain ⟨G,gsub,nothree,price⟩ := clean cap sub
  have deleted := price.trans (stability cap sub cover near)
  refine ⟨G,gsub,nothree,deleted,?_⟩
  have gb := Finset.card_le_card gsub
  have four : 4 * B.card ≤ 5 * G.card := by omega
  have squares := Nat.mul_le_mul four four
  have lost := deletion_square sub gsub cap cover
  have g2 : G.card ^ 2 ≤ B.card ^ 2 := Nat.pow_le_pow_left gb 2
  have full := Finset.card_filter_add_card_filter_not (s := T) (p := Generated G)
  have budget : (T.filter (fun p => ¬ Generated G p)).card + G.card ^ 2 ≤ B.card ^ 2 := by omega
  nlinarith only [squares, Nat.mul_le_mul_left 25 budget, Nat.mul_le_mul_left 9 near, full]

/-- For a positive gap p/q below density two, n is at most q(2q-p)/p². -/
theorem below_two {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²))
    (sub : B ⊆ T) (cover : ∀ x ∈ T, Generated B x) {p q : ℕ} (pos : 0 < T.card)
    (gap : q * B.card ^ 2 + p * T.card ≤ 2 * q * T.card) :
    p ^ 2 * T.card + p * q ≤ 2 * q ^ 2 := by
  have balance := identity cap sub cover
  have capacity : 2 * T.card ≤ B.card ^ 2 + B.card := by
    nlinarith only [balance]
  have small : p * T.card ≤ q * B.card := by
    nlinarith only [Nat.mul_le_mul_left q capacity, gap]
  have sq := Nat.mul_le_mul small small
  have scaled : T.card * (p ^ 2 * T.card + p * q) ≤ T.card * (2 * q ^ 2) := by
    nlinarith only [sq, Nat.mul_le_mul_left q gap]
  exact Nat.le_of_mul_le_mul_left scaled pos

end AnchorSecantBudget
