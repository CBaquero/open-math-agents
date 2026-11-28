import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2
import Mathlib

/-!
# Algebraic dependence among generating anchors in Erdős 101

Fix the point set T and its anchors B under the clean-subfamily gap of
open-math-agents PR 40278. If I is any algebraically independent subfamily
of their real coordinates over the rationals, the final theorem proves

    |B|² ≤ 576 s C² (2|B| − |I|)².

The proof packs disjoint blocks of at most twelve anchors. Every block generates
a collinear triple without spanning its containing line. In a minimal block
with more than six anchors, a single-use anchor lies on a line constructed from
the others and contributes at most one independent coordinate. For six or
fewer anchors the kernel checks the incidences of all 51 generic points obtained
from six explicit integer anchors. Polynomial specialization converts this
finite computation to dependence over the rationals.

The AnchorDeletion section below is the verified deletion argument by
GitHub user AlfredMelson, credited in desk notes 222210 and 222222. The other
sections prove the disjoint packing, recovery, numerical certificate,
specialization and independent-coordinate count.
-/

/- How many points in the first generation may be lost on deleting anchors. -/
namespace AnchorDeletion
open EuclideanGeometry
open scoped Classical

def Generated (G : Finset ℝ²) (p : ℝ²) : Prop := p∈G ∨
  ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G, a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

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

theorem deficiency {B T G : Finset ℝ²} {s C k : ℕ} (hB : B⊆T) (hG : G⊆B)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hgen : ∀p∈T, Generated B p)
    (hbudget : B.card^2 ≤ C*T.card) (hk : B.card-G.card ≤ k)
    (hgap : T.card^2 ≤ s*(T.filter (fun p => ¬Generated G p)).card^2) :
    B.card^2 ≤ 4*s*C^2*k^2 := by
  have h := deletion_square hB hG hc hgen
  have hn := Finset.card_le_card hG
  have h1 : B.card^2 - G.card^2 = (B.card - G.card)*(B.card + G.card) := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hn
    rw [hu]
    have H : (G.card+u)^2 = G.card^2 + u*(G.card+u+G.card) := by ring
    rw [Nat.add_sub_cancel_left, H, Nat.add_sub_cancel_left]
  rw [h1] at h
  have ht : (T.filter (fun p => ¬Generated G p)).card ≤ k*(2*B.card) :=
    h.trans (Nat.mul_le_mul hk (by omega))
  have hsq := (Nat.pow_le_pow_left hbudget 2).trans (show (C*T.card)^2 ≤ C^2*(s*(k*(2*B.card))^2) by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (hgap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))))
  by_cases h0 : B.card = 0
  · simp [h0]
  have hb : 0 < B.card^2 := by positivity
  apply Nat.le_of_mul_le_mul_right (c := B.card^2) _ hb
  calc B.card^2 * B.card^2 = (B.card^2)^2 := by ring
       _ ≤ _ := hsq
       _ = 4*s*C^2*k^2*B.card^2 := by ring

end AnchorDeletion

/- A matching of locally anomalous triples in the generating anchors. -/
open EuclideanGeometry Finset
open AnchorDeletion (Generated)
open scoped Classical
namespace AnchorObstructions

def spanned (G : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ a ∈ G, ∃ b ∈ G, a≠b ∧ line[ℝ,a,b] = L

noncomputable def triplePoints (T G : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
  (T.filter fun p => p∈L).filter (Generated G)

def clean (T G : Finset ℝ²) : Prop :=
  ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), 3 ≤ (triplePoints T G L).card → spanned G L

def obstruction (T W : Finset ℝ²) : Prop :=
  W.Nonempty ∧ W.card ≤ 12 ∧ ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
    3 ≤ (triplePoints T W L).card ∧ ¬ spanned W L

theorem gen_mono {G H : Finset ℝ²} (sub : G⊆H) {p : ℝ²} (h : Generated G p) : Generated H p := by
  rcases h with h|⟨a,ha,b,hb,c,hc,d,hd,rest⟩
  · exact Or.inl (sub h)
  · exact Or.inr ⟨a,sub ha,b,sub hb,c,sub hc,d,sub hd,rest⟩

theorem one_support {G : Finset ℝ²} {p : ℝ²} (hp : Generated G p) :
    ∃ W ⊆ G, W.card ≤ 4 ∧ Generated W p := by
  rcases hp with hp|⟨a,ha,b,hb,c,hc,d,hd,rest⟩
  · exact ⟨{p},by simpa using hp,by simp,Or.inl (by simp)⟩
  · let W : Finset ℝ² := {a,b,c,d}
    refine ⟨W,?_,?_,Or.inr ⟨a,by simp [W],b,by simp [W],c,by simp [W],d,by simp [W],rest⟩⟩
    · simpa [W,insert_subset_iff,singleton_subset_iff] using And.intro ha ⟨hb,hc,hd⟩
    · have l1 := card_insert_le a ({b,c,d} : Finset ℝ²)
      have l2 := card_insert_le b ({c,d} : Finset ℝ²)
      have l3 := card_insert_le c ({d} : Finset ℝ²)
      simp only [card_singleton] at l3
      dsimp [W]
      omega

theorem supports {G : Finset ℝ²} (P : Finset ℝ²) (ok : ∀ p ∈ P, Generated G p) :
    ∃ W ⊆ G, W.card ≤ 4*P.card ∧ ∀ p ∈ P, Generated W p := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | @insert p P outside ih =>
    obtain ⟨U,ug,ub,up⟩ := ih (fun x hx => ok x (mem_insert_of_mem hx))
    obtain ⟨V,vg,vb,vp⟩ := one_support (ok p (mem_insert_self ..))
    refine ⟨U∪V,union_subset ug vg,?_,?_⟩
    · have := card_union_le U V
      rw [card_insert_of_notMem outside]
      omega
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact gen_mono subset_union_right vp
      · exact gen_mono subset_union_left (up _ hm)

theorem localize {T G : Finset ℝ²} (ng : ¬clean T G) :
    ∃ W ⊆ G, obstruction T W := by
  change ¬ ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), 3 ≤ (triplePoints T G L).card → spanned G L at ng
  push Not at ng
  obtain ⟨L,rich,many,ns⟩ := ng
  obtain ⟨P,sub,num⟩ := Finset.exists_subset_card_eq many
  have eligible p (hp : p ∈ P) := mem_filter.mp (sub hp : p∈triplePoints T G L)
  obtain ⟨W,wg,size,cover⟩ := supports P (fun p hp => (eligible p hp).2)
  have pw : P ⊆ triplePoints T W L := fun p hp => mem_filter.mpr ⟨(eligible p hp).1,cover p hp⟩
  have ne : W.Nonempty := by
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<P.card)
    rcases cover p hp with h|⟨a,ha,_⟩
    · exact ⟨_,h⟩
    · exact ⟨_,ha⟩
  refine ⟨W,wg,ne,by omega,L,rich,by simpa [num] using card_le_card pw,?_⟩
  rintro ⟨a,ha,b,hb,rest⟩
  exact ns ⟨a,wg ha,b,wg hb,rest⟩

theorem matching (T B : Finset ℝ²) :
    ∃ F : Finset (Finset ℝ²), (∀ W ∈ F, W ⊆ B ∧ obstruction T W) ∧
      (F : Set (Finset ℝ²)).Pairwise Disjoint ∧ clean T (B \ F.biUnion id) := by
  let allowed := B.powerset.powerset.filter fun (F : Finset (Finset ℝ²)) =>
    (∀ W ∈ F, obstruction T W) ∧ (F : Set (Finset ℝ²)).Pairwise Disjoint
  have empty : (∅ : Finset (Finset ℝ²)) ∈ allowed := by simp [allowed]
  obtain ⟨F,mem,best⟩ := Finset.exists_max_image allowed Finset.card ⟨_,empty⟩
  obtain ⟨fb,good,disj⟩ := mem_filter.mp mem
  have sub : ∀ W ∈ F, W⊆B := fun W hw => mem_powerset.mp (mem_powerset.mp fb hw)
  refine ⟨F,fun W h => ⟨sub W h,good W h⟩,disj,?_⟩
  by_contra ng
  obtain ⟨V,vs,bad⟩ := localize ng
  have away (W) (hw : W∈F) : Disjoint V W := by
    apply Finset.disjoint_left.mpr
    intro p hv hp
    exact (mem_sdiff.mp (vs hv)).2 (mem_biUnion.mpr ⟨W,hw,hp⟩)
  have fresh : V∉F := by
    intro hv
    obtain ⟨x,hx⟩ := bad.1
    exact Finset.disjoint_left.mp (away V hv) hx hx
  have enlarged : insert V F ∈ allowed := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr (vs.trans sdiff_subset)) (mem_powerset.mp fb)),?_,?_⟩
    · exact (forall_mem_insert _ _ _).mpr ⟨bad,good⟩
    · intro W hW U hU ne
      rcases mem_insert.mp hW with rfl|w <;> rcases mem_insert.mp hU with rfl|u
      · contradiction
      · exact away _ u
      · exact (away _ w).symm
      · exact disj w u ne
  have more := best _ enlarged
  rw [card_insert_of_notMem fresh] at more
  omega

theorem quantitative {T B : Finset ℝ²} {s C : ℕ} (hB : B⊆T)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hgen : ∀ p∈T, Generated B p)
    (budget : B.card^2 ≤ C*T.card)
    (gap : ∀ G ⊆ B, clean T G → T.card^2 ≤ s*(T.filter fun p => ¬Generated G p).card^2) :
    ∃ F : Finset (Finset ℝ²), (∀ W ∈ F, W ⊆ B ∧ obstruction T W) ∧
      (F : Set (Finset ℝ²)).Pairwise Disjoint ∧ B.card^2 ≤ 576*s*C^2*F.card^2 := by
  obtain ⟨F,good,disj,cl⟩ := matching T B
  let G := B \ F.biUnion id
  have uB : F.biUnion id ⊆ B := fun x h => by
    obtain ⟨W,hw,xw⟩ := mem_biUnion.mp h
    exact (good W hw).1 xw
  have hi : (F.biUnion id).card ≤ F.card*12 :=
    card_biUnion_le_card_mul F id 12 (fun W hw => (good W hw).2.2.1)
  have loss : B.card-G.card ≤ F.card*12 := by
    have ub := card_le_card uB
    dsimp [G]
    rw [card_sdiff_of_subset uB]
    omega
  have d := AnchorDeletion.deficiency hB (Finset.sdiff_subset (t:=F.biUnion id)) hc hgen budget loss
    (gap G sdiff_subset cl)
  refine ⟨F,good,disj,?_⟩
  convert d using 1
  ring
end AnchorObstructions

/- An anchor essential to just one point of a collinear triple is constrained to a constructible line. -/
open EuclideanGeometry Finset
open AnchorDeletion (Generated)
open scoped Classical
namespace AnchorObstructions

def stage (G : Finset ℝ²) : ℕ → Set ℝ²
  | 0 => G
  | n+1 => {p | p ∈ stage G n ∨
    ∃ a ∈ stage G n, ∃ b ∈ stage G n, ∃ c ∈ stage G n, ∃ d ∈ stage G n,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]}

def pinned (W : Finset ℝ²) (e : ℝ²) : Prop :=
  ∃ u ∈ stage (W.erase e) 2, ∃ v ∈ stage (W.erase e) 2, u ≠ v ∧ e ∈ line[ℝ,u,v]

theorem recover {W : Finset ℝ²} {e p x y : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : line[ℝ,x,y]=L) (xy : x≠y) (pl : p ∈ L) (notJoin : ¬spanned W L)
    (gx : Generated (W.erase e) x) (gy : Generated (W.erase e) y)
    (gp : Generated W p) (lost : ¬Generated (W.erase e) p) : pinned W e := by
  let G := W.erase e
  have sx : x ∈ stage G 1 := gx
  have sy : y ∈ stage G 1 := gy
  have onLine {a b : ℝ²} (am : a∈G) (bm : b∈G) (ne : a≠b) (onAB : p∈line[ℝ,a,b]) :
      p∈stage G 2 := by
    right
    refine ⟨x,sx,y,sy,a,Or.inl am,b,Or.inl bm,xy,ne,?_,hL ▸ pl,onAB⟩
    intro eq
    exact notJoin ⟨a,mem_of_mem_erase am,b,mem_of_mem_erase bm,ne,eq.symm.trans hL⟩
  by_cases pw : p ∈ W
  · have pe : p=e := by
      by_contra ne
      exact lost (Or.inl (mem_erase.mpr ⟨ne,pw⟩))
    exact ⟨x,Or.inl sx,y,Or.inl sy,xy,pe ▸ hL ▸ pl⟩
  obtain ⟨a,am,b,bm,c,cm,d,dm,ab,cd,diff,pab,pcd⟩ := gp.resolve_left pw
  have edge {u v : ℝ²} (um : u∈W) (vm : v∈W) (uv : u≠v) (puv : p∈line[ℝ,u,v])
      (essential : u=e ∨ v=e) (p2 : p∈stage G 2) : pinned W e := by
    have use {w : ℝ²} (wm : w∈G) (we : e ∈ line[ℝ,u,v]) (wl : w∈line[ℝ,u,v]) : pinned W e := by
      have wp : w≠p := fun eq => pw (eq ▸ mem_of_mem_erase wm)
      refine ⟨w,Or.inl (Or.inl wm),p,p2,wp,?_⟩
      rwa [affineSpan_pair_eq_of_mem_of_mem_of_ne wl puv wp]
    rcases essential with rfl|rfl
    · exact use (mem_erase.mpr ⟨uv.symm,vm⟩) (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)
    · exact use (mem_erase.mpr ⟨uv,um⟩) (right_mem_affineSpan_pair ..) (left_mem_affineSpan_pair ..)
  by_cases ae : a=e ∨ b=e
  · by_cases ce : c=e ∨ d=e
    · have ea : e∈line[ℝ,a,b] := ae.elim (fun h => h ▸ left_mem_affineSpan_pair ..)
        (fun h => h ▸ right_mem_affineSpan_pair ..)
      have ec : e∈line[ℝ,c,d] := ce.elim (fun h => h ▸ left_mem_affineSpan_pair ..)
        (fun h => h ▸ right_mem_affineSpan_pair ..)
      have ew : e∈W := ae.elim (fun h => h ▸ am) (fun h => h ▸ bm)
      have ep : e≠p := fun eq => pw (eq ▸ ew)
      exact (diff ((affineSpan_pair_eq_of_mem_of_mem_of_ne ea pab ep).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne ec pcd ep))).elim
    · push Not at ce
      exact edge am bm ab pab ae (onLine (mem_erase.mpr ⟨ce.1,cm⟩) (mem_erase.mpr ⟨ce.2,dm⟩) cd pcd)
  · push Not at ae
    have ag := mem_erase.mpr ⟨ae.1,am⟩
    have bg := mem_erase.mpr ⟨ae.2,bm⟩
    by_cases ce : c=e ∨ d=e
    · exact edge cm dm cd pcd ce (onLine ag bg ab pab)
    · push Not at ce
      exact (lost (Or.inr ⟨a,ag,b,bg,c,mem_erase.mpr ⟨ce.1,cm⟩,d,mem_erase.mpr ⟨ce.2,dm⟩,
        ab,cd,diff,pab,pcd⟩)).elim

end AnchorObstructions

/- Refining minimal obstructions separates six-anchor patterns from recoverable anchors. -/
open EuclideanGeometry Finset
open AnchorDeletion (Generated)
open scoped Classical
namespace AnchorObstructions

theorem refine_obstruction {T V : Finset ℝ²} (bad : obstruction T V) :
    ∃ W ⊆ V, obstruction T W ∧ 2*W.card ≤ 12+(W.filter (pinned W)).card := by
  obtain ⟨_,vsz,L,rich,count,ns⟩ := bad
  obtain ⟨P,pv,sz⟩ := exists_subset_card_eq count
  have onL {p : ℝ²} (pm : p ∈ P) : p∈L := (mem_filter.mp (mem_filter.mp (pv pm)).1).2
  let candidates := V.powerset.filter fun (W : Finset ℝ²) => ∀ p ∈ P, Generated W p
  have init : V∈candidates := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),fun p pm => (mem_filter.mp (pv pm)).2⟩
  obtain ⟨W,wc,minimal⟩ := exists_min_image candidates Finset.card ⟨_,init⟩
  obtain ⟨sub,cover⟩ := mem_filter.mp wc
  have wv := mem_powerset.mp sub
  have nb : ¬spanned W L := fun ⟨a,am,b,bm,rest⟩ => ns ⟨a,wv am,b,wv bm,rest⟩
  have Psub : P⊆triplePoints T W L := fun p h => mem_filter.mpr ⟨(mem_filter.mp (pv h)).1,cover p h⟩
  have nonempty : W.Nonempty := by
    obtain ⟨p,pm⟩ := card_pos.mp (by omega : 0<P.card)
    rcases cover p pm with h|⟨a,am,_⟩
    · exact ⟨p,h⟩
    · exact ⟨a,am⟩
  refine ⟨W,wv,⟨nonempty,(card_le_card wv).trans vsz,L,rich,by simpa [sz] using card_le_card Psub,nb⟩,?_⟩
  have lost (e) (ew : e ∈ W) : ∃ p ∈ P, ¬Generated (W.erase e) p := by
    by_contra! all
    have small := minimal (W.erase e) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e W).trans wv),all⟩)
    exact (card_erase_lt_of_mem ew).not_ge small
  choose! f fw fsize produces using fun p (pm : p∈P) => one_support (cover p pm)
  let D (e : ℝ²) := (P.filter fun p => e∈f p).card
  have misses {e p : ℝ²} (pm : p∈P) (ef : e ∉ f p) : Generated (W.erase e) p := by
    apply gen_mono _ (produces p pm)
    intro u um
    exact mem_erase.mpr ⟨fun eq => ef (eq ▸ um),fw p pm um⟩
  have cost (e : ℝ²) (ew : e ∈ W) : 2 ≤ D e + (if pinned W e then 1 else 0) := by
    obtain ⟨p,pm,lp⟩ := lost e ew
    have inF : e∈f p := by by_contra h; exact lp (misses pm h)
    have mem : p ∈ P.filter (fun q => e∈f q) := mem_filter.mpr ⟨pm,inF⟩
    have h1 : 0<D e := card_pos.mpr ⟨_,mem⟩
    by_cases h2 : 2 ≤ D e
    · omega
    have single : (P.filter (fun q => e∈f q)).card ≤ 1 := by change D e≤1; omega
    have rem : 1 < (P.erase p).card := by rw [card_erase_of_mem pm,sz]; decide
    obtain ⟨x,xm,y,ym,xy⟩ := one_lt_card.mp rem
    have other {x : ℝ²} (hx : x∈P.erase p) : Generated (W.erase e) x := by
      obtain ⟨xp,xp'⟩ := mem_erase.mp hx
      apply misses xp'
      exact fun hd => xp (card_le_one_iff.mp single (mem_filter.mpr ⟨xp',hd⟩) mem)
    have lineEq : line[ℝ,x,y]=L := by
      obtain ⟨⟨r,_,s,_,_,eq⟩,_⟩ := rich
      rw [←eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (eq ▸ onL (mem_of_mem_erase xm)) (eq ▸ onL (mem_of_mem_erase ym)) xy
    have pin := recover lineEq xy (onL pm) nb (other xm) (other ym) (cover p pm) lp
    rw [if_pos pin]
    omega
  have tot : (∑ e ∈ W, D e) ≤ 12 := by
    have rearr : (∑ e ∈ W, D e) = ∑ p ∈ P, (W.filter fun e => e∈f p).card := by
      simp only [D,card_filter]
      rw [sum_comm]
    rw [rearr]
    calc (∑ p ∈ P, (W.filter fun e => e∈f p).card) ≤ ∑ _p ∈ P, 4 := by
           apply sum_le_sum
           intro p pm
           exact (card_le_card (fun q h => (mem_filter.mp h).2 : W.filter (fun e => e∈f p) ⊆ f p)).trans (fsize p pm)
         _ = 12 := by simp [sz]
  have agg := sum_le_sum cost
  rw [sum_add_distrib] at agg
  simp only [sum_const,smul_eq_mul] at agg
  rw [card_filter]
  omega

theorem refined_matching {T B : Finset ℝ²} {s C : ℕ} (hB : B⊆T)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hgen : ∀ p∈T, Generated B p)
    (budget : B.card^2 ≤ C*T.card)
    (gap : ∀ G ⊆ B, clean T G → T.card^2 ≤ s*(T.filter fun p => ¬Generated G p).card^2) :
    ∃ F : Finset (Finset ℝ²), (F : Set (Finset ℝ²)).Pairwise Disjoint ∧
      B.card^2 ≤ 576*s*C^2*F.card^2 ∧ ∀ V∈F, V⊆B ∧ ∃ W⊆V, obstruction T W ∧
        2*W.card ≤ 12+(W.filter (pinned W)).card := by
  obtain ⟨F,ok,disj,many⟩ := quantitative hB hc hgen budget gap
  exact ⟨F,disj,many,fun V hv => ⟨(ok V hv).1,refine_obstruction (ok V hv).2⟩⟩

end AnchorObstructions

/- Each pinned anchor costs at most one independent real coordinate. -/
open EuclideanGeometry Finset
open scoped Classical
namespace AnchorObstructions

def DefinedOver (K : Subfield ℝ) (p : ℝ²) : Prop := ∀ i : Fin 2, p i ∈ K

theorem line_param {u v w : ℝ²} (h : w∈line[ℝ,u,v]) :
    ∃ t : ℝ, ∀ i : Fin 2, w i=t*(v i-u i)+u i := by
  obtain ⟨t,te⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  refine ⟨t,fun i => ?_⟩
  rw [←te,AffineMap.lineMap_apply]
  rfl

theorem direction_ne {u v : ℝ²} (ne : u≠v) : ∃ i : Fin 2, v i-u i ≠ 0 := by
  by_contra! both
  exact ne (by ext i; have := both i; linarith)

theorem det_mem {u v w : ℝ²} (ne : u≠v)
    (h : (w 0-u 0)*(v 1-u 1)-(w 1-u 1)*(v 0-u 0)=0) : w∈line[ℝ,u,v] := by
  obtain ⟨i,di⟩ := direction_ne ne
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(w i-u i)/(v i-u i),?_⟩
  ext j
  rw [AffineMap.lineMap_apply]
  change (w i-u i)/(v i-u i)*(v j-u j)+u j=w j
  field_simp
  fin_cases i <;> fin_cases j <;> simp only [show (⟨0,by decide⟩ : Fin 2)=0 by rfl,show (⟨1,by decide⟩ : Fin 2)=1 by rfl]
  · ring
  · linear_combination h
  · linear_combination -h
  · ring

theorem meet_over {K : Subfield ℝ} {a b c d p : ℝ²} (ha : DefinedOver K a) (hb : DefinedOver K b)
    (hc : DefinedOver K c) (hd : DefinedOver K d) (ab : a≠b) (cd : c≠d)
    (diff : line[ℝ,a,b]≠line[ℝ,c,d]) (pa : p∈line[ℝ,a,b]) (pc : p∈line[ℝ,c,d]) : DefinedOver K p := by
  obtain ⟨t,h⟩ := line_param pa
  obtain ⟨s,g⟩ := line_param pc
  let A := (a 0-c 0)*(d 1-c 1)-(a 1-c 1)*(d 0-c 0)
  let D := (b 0-a 0)*(d 1-c 1)-(b 1-a 1)*(d 0-c 0)
  have AA : A∈K := K.sub_mem (K.mul_mem (K.sub_mem (ha 0) (hc 0)) (K.sub_mem (hd 1) (hc 1)))
    (K.mul_mem (K.sub_mem (ha 1) (hc 1)) (K.sub_mem (hd 0) (hc 0)))
  have DD : D∈K := K.sub_mem (K.mul_mem (K.sub_mem (hb 0) (ha 0)) (K.sub_mem (hd 1) (hc 1)))
    (K.mul_mem (K.sub_mem (hb 1) (ha 1)) (K.sub_mem (hd 0) (hc 0)))
  have rel : A+t*D=0 := by
    dsimp [A,D]
    linear_combination (d 1-c 1)*(g 0-h 0) - (d 0-c 0)*(g 1-h 1)
  have nonzero : D≠0 := by
    intro dz
    rw [dz,mul_zero,add_zero] at rel
    have ca : a∈line[ℝ,c,d] := det_mem cd rel
    have cb : b∈line[ℝ,c,d] := by
      apply det_mem cd
      dsimp [A] at rel
      dsimp [D] at dz
      linear_combination rel+dz
    exact diff (affineSpan_pair_eq_of_mem_of_mem_of_ne ca cb ab)
  have teq : t = -A/D := (eq_div_iff nonzero).mpr (by linarith)
  have tk : t∈K := teq ▸ K.div_mem (K.neg_mem AA) DD
  intro i
  rw [h i]
  exact K.add_mem (K.mul_mem tk (K.sub_mem (hb i) (ha i))) (ha i)

theorem stage_over {K : Subfield ℝ} {G : Finset ℝ²} (base : ∀ p ∈ G, DefinedOver K p)
    (n : ℕ) : ∀ p ∈ stage G n, DefinedOver K p := by
  induction n with
  | zero => exact base
  | succ n ih =>
    intro p h
    rcases h with old|⟨a,am,b,bm,c,cm,d,dm,ab,cd,diff,pa,pc⟩
    · exact ih p old
    · exact meet_over (ih a am) (ih b bm) (ih c cm) (ih d dm) ab cd diff pa pc

theorem one_coordinate {W : Finset ℝ²} {e : ℝ²} (pin : pinned W e) :
    ∃ i : Fin 2, ∀ K : Subfield ℝ, (∀ p ∈ W.erase e, DefinedOver K p) → e i ∈ K → DefinedOver K e := by
  obtain ⟨u,um,v,vm,ne,onL⟩ := pin
  obtain ⟨i,nz⟩ := direction_ne ne
  obtain ⟨t,te⟩ := line_param onL
  refine ⟨i,?_⟩
  intro K base keep j
  have uk := stage_over base 2 u um
  have vk := stage_over base 2 v vm
  have eq : t=(e i-u i)/(v i-u i) := (eq_div_iff nz).mpr (by linarith [te i])
  have tk : t∈K := eq ▸ K.div_mem (K.sub_mem keep (uk i)) (K.sub_mem (vk i) (uk i))
  rw [te j]
  exact K.add_mem (K.mul_mem tk (K.sub_mem (vk j) (uk j))) (uk j)
end AnchorObstructions

/- Incidences of the first generation of six generic anchors. -/
namespace SixCertificate
abbrev Label := Fin 6
abbrev Edge := Fin 15
abbrev Slot := Fin 51
abbrev Recipe := Label ⊕ (Edge × Edge)

def edge : Edge → Label × Label := ![(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

def recipe : Slot → Recipe := ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (0,9), .inr (0,10), .inr (0,11), .inr (0,12), .inr (0,13), .inr (0,14), .inr (1,6), .inr (1,7), .inr (1,8), .inr (1,12), .inr (1,13), .inr (1,14), .inr (2,5), .inr (2,7), .inr (2,8), .inr (2,10), .inr (2,11), .inr (2,14), .inr (3,5), .inr (3,6), .inr (3,8), .inr (3,9), .inr (3,11), .inr (3,13), .inr (4,5), .inr (4,6), .inr (4,7), .inr (4,9), .inr (4,10), .inr (4,12), .inr (5,12), .inr (5,13), .inr (5,14), .inr (6,10), .inr (6,11), .inr (6,14), .inr (7,9), .inr (7,11), .inr (7,13), .inr (8,9), .inr (8,10), .inr (8,12), .inr (9,14), .inr (10,13), .inr (11,12)]

def witness : Label → ℤ × ℤ := ![(81,74), (72,39), (9,15), (4,38), (48,16), (83,57)]

def onEdge (s : Slot) (l : Edge) : Bool :=
  match recipe s with
  | .inl i => i == (edge l).1 || i == (edge l).2
  | .inr (m,n) => m == l || n == l

structure H (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq

def cross {R} [CommRing R] (u v : H R) : H R :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩

def det {R} [CommRing R] (u v w : H R) : R :=
  let l := cross u v
  l.x*w.x+l.y*w.y+l.z*w.z

def anchor {R} [CommRing R] (A : Label → R × R) (i : Label) : H R :=
  ⟨(A i).1,(A i).2,1⟩

def chord {R} [CommRing R] (A : Label → R × R) (e : Edge) : H R :=
  cross (anchor A (edge e).1) (anchor A (edge e).2)

def point {R} [CommRing R] (A : Label → R × R) (s : Slot) : H R :=
  match recipe s with
  | .inl i => anchor A i
  | .inr (e,f) => cross (chord A e) (chord A f)

theorem distinctEnds : ∀ e : Edge, (edge e).1≠(edge e).2 := by decide +kernel
theorem indexAnchor : ∀ i : Label, ∃ s : Slot, recipe s = .inl i := by decide +kernel
theorem indexEdge : ∀ i j : Label, i≠j → ∃ e, edge e=(i,j) ∨ edge e=(j,i) := by decide +kernel
set_option maxRecDepth 10000 in
theorem indexPair : ∀ e f : Edge,
    (edge e).1≠(edge f).1 → (edge e).1≠(edge f).2 → (edge e).2≠(edge f).1 → (edge e).2≠(edge f).2 →
    ∃ s : Slot, recipe s=.inr (e,f) ∨ recipe s=.inr (f,e) := by decide +kernel


end SixCertificate

/- Numerical check of all possible first-generation triples. -/
namespace SixCertificate
private def values : Slot → H ℤ := ![⟨81,74,1⟩, ⟨72,39,1⟩, ⟨9,15,1⟩, ⟨4,38,1⟩, ⟨48,16,1⟩, ⟨83,57,1⟩, ⟨-13383,40017,-382⟩, ⟨89775,22329,1356⟩, ⟨167094,116718,2212⟩, ⟨111276,13882,1738⟩, ⟨197685,143621,2594⟩, ⟨63243,39649,856⟩, ⟨-148428,-151671,-3940⟩, ⟨65016,55107,240⟩, ⟨-68463,-61035,-647⟩, ⟨102564,115918,4180⟩, ⟨167301,162203,3293⟩, ⟨-120591,-105581,-887⟩, ⟨119133,40524,-420⟩, ⟨122208,89906,907⟩, ⟨-97361,-81288,-990⟩, ⟨-64146,17954,1327⟩, ⟨-149504,-90492,-570⟩, ⟨-205786,-164750,-1897⟩, ⟨-166185,-96426,-2862⟩, ⟨-238548,-151896,-3911⟩, ⟨-3795,-9678,44⟩, ⟨-20586,35532,-1049⟩, ⟨191100,137208,2906⟩, ⟨274782,212572,3955⟩, ⟨-94617,-48993,-1119⟩, ⟨-98540,-45385,-1158⟩, ⟨-38040,-22835,-454⟩, ⟨-7061,30281,-39⟩, ⟨58323,11317,665⟩, ⟨63580,-3630,704⟩, ⟨78804,58278,2442⟩, ⟨126747,56373,699⟩, ⟨-114219,-63681,-1743⟩, ⟨-61452,-2004,-29⟩, ⟨-141144,-107628,-2782⟩, ⟨-186044,-107188,-2753⟩, ⟨-10368,10074,-667⟩, ⟨70848,47076,694⟩, ⟨127104,80978,1361⟩, ⟨7437,-14865,343⟩, ⟨-40149,-11235,-691⟩, ⟨-57508,-12606,-1034⟩, ⟨-16910,20822,-1010⟩, ⟨-68610,8018,662⟩, ⟨-98032,-90024,-3476⟩]

set_option maxRecDepth 20000 in
private theorem values_eq : ∀ s, point witness s = values s := by decide +kernel

private def test (a b c : Slot) : Bool :=
  a==b || a==c || b==c || det (values a) (values b) (values c) != 0 ||
    (List.finRange 15).any (fun e => onEdge a e && onEdge b e && onEdge c e)

private def row (a : Slot) : Bool := (List.finRange 51).all (fun b => (List.finRange 51).all (test a b))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem all_rows : ∀ a : Slot, row a = true := by decide +kernel

theorem certificate {a b c : Slot} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (col : det (point witness a) (point witness b) (point witness c)=0) :
    ∃ e : Edge, onEdge a e = true ∧ onEdge b e = true ∧ onEdge c e = true := by
  have rows := all_rows a
  have allb := List.all_eq_true.mp rows b (List.mem_finRange _)
  have allc := List.all_eq_true.mp allb c (List.mem_finRange _)
  rw [values_eq,values_eq,values_eq] at col
  simpa [test,ab,ac,bc,col,Bool.and_assoc] using allc

end SixCertificate

/- Encoding actual points and chords in the six-anchor catalogue. -/
open EuclideanGeometry Finset
open AnchorDeletion (Generated)
open scoped Classical
namespace SixCertificate
noncomputable def lineAt (A : Label → ℝ²) (e : Edge) := line[ℝ,A (edge e).1,A (edge e).2]
def present (W : Finset ℝ²) (A : Label → ℝ²) (e : Edge) : Prop :=
  A (edge e).1 ∈ W ∧ A (edge e).2 ∈ W ∧ A (edge e).1 ≠ A (edge e).2

def realizes (W : Finset ℝ²) (A : Label → ℝ²) (s : Slot) (p : ℝ²) : Prop :=
  match recipe s with
  | .inl i => p=A i ∧ p∈W
  | .inr (e,f) => present W A e ∧ present W A f ∧ lineAt A e≠lineAt A f ∧ p∈lineAt A e ∧ p∈lineAt A f

theorem unique_point {W A s p q} (hp : realizes W A s p) (hq : realizes W A s q) : p=q := by
  unfold realizes at hp hq
  cases eq : recipe s with
  | inl i => rw [eq] at hp hq; exact hp.1.trans hq.1.symm
  | inr ef =>
    obtain ⟨e,f⟩ := ef
    rw [eq] at hp hq
    by_contra ne
    exact hp.2.2.1 ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp.2.2.2.1 hq.2.2.2.1 ne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp.2.2.2.2 hq.2.2.2.2 ne))

theorem incidence {W A s p e} (h : realizes W A s p) (on : onEdge s e=true) :
    p∈lineAt A e ∧ (present W A e ∨ p∈W) := by
  unfold realizes at h
  unfold onEdge at on
  cases eq : recipe s with
  | inl i =>
    rw [eq] at h on
    obtain ⟨rfl,pm⟩ := h
    refine ⟨?_,Or.inr pm⟩
    rcases (by simpa using on : i=(edge e).1 ∨ i=(edge e).2) with rfl|rfl
    · exact left_mem_affineSpan_pair ..
    · exact right_mem_affineSpan_pair ..
  | inr pair =>
    obtain ⟨l,m⟩ := pair
    rw [eq] at h on
    rcases (by simpa using on : l=e ∨ m=e) with rfl|rfl
    · exact ⟨h.2.2.2.1,Or.inl h.1⟩
    · exact ⟨h.2.2.2.2,Or.inl h.2.1⟩

theorem edge_for {W : Finset ℝ²} {A : Label → ℝ²} (labels : ∀ p ∈ W, ∃ i, A i=p)
    {a b : ℝ²} (am : a∈W) (bm : b∈W) (ab : a≠b) :
    ∃ e, present W A e ∧ lineAt A e=line[ℝ,a,b] := by
  obtain ⟨i,hi⟩ := labels a am
  obtain ⟨j,hj⟩ := labels b bm
  obtain ⟨e,order⟩ := indexEdge i j (fun ij => ab (hi.symm.trans ((congrArg A ij).trans hj)))
  rcases order with h|h
  · exact ⟨e,by simpa [present,h,hi,hj] using And.intro am ⟨bm,ab⟩,by simp [lineAt,h,hi,hj]⟩
  · exact ⟨e,by simpa [present,h,hi,hj] using And.intro bm ⟨am,ab.symm⟩,by simp [lineAt,h,hi,hj,Set.pair_comm]⟩

theorem encode {W : Finset ℝ²} {A : Label → ℝ²} (labels : ∀ p∈W, ∃ i, A i=p)
    {p : ℝ²} (gp : Generated W p) : ∃ s, realizes W A s p := by
  by_cases pw : p∈W
  · obtain ⟨i,ai⟩ := labels p pw
    obtain ⟨s,eq⟩ := indexAnchor i
    exact ⟨s,by simpa [realizes,eq] using And.intro ai.symm pw⟩
  obtain ⟨a,am,b,bm,c,cm,d,dm,ab,cd,diff,pa,pc⟩ := gp.resolve_left pw
  obtain ⟨e,ef,el⟩ := edge_for labels am bm ab
  obtain ⟨f,ff,fl⟩ := edge_for labels cm dm cd
  rw [←el,←fl] at diff
  rw [←el] at pa
  rw [←fl] at pc
  have no {i j : Label} (hi : A i ∈W) (ie : A i ∈lineAt A e) (jf : A j ∈lineAt A f) : i≠j := by
    rintro rfl
    have ne : A i≠p := fun eq => pw (eq ▸ hi)
    exact diff ((affineSpan_pair_eq_of_mem_of_mem_of_ne ie pa ne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne jf pc ne))
  have ee : A (edge e).1∈lineAt A e := left_mem_affineSpan_pair ..
  have er : A (edge e).2∈lineAt A e := right_mem_affineSpan_pair ..
  have fe : A (edge f).1∈lineAt A f := left_mem_affineSpan_pair ..
  have fr : A (edge f).2∈lineAt A f := right_mem_affineSpan_pair ..
  obtain ⟨s,eq|eq⟩ := indexPair e f (no ef.1 ee fe) (no ef.1 ee fr) (no ef.2.1 er fe) (no ef.2.1 er fr)
  · exact ⟨s,by simpa [realizes,eq] using And.intro ef ⟨ff,diff,pa,pc⟩⟩
  · exact ⟨s,by simpa [realizes,eq] using And.intro ff ⟨ef,diff.symm,pc,pa⟩⟩
end SixCertificate

/- Determinants of collinear generated points and their polynomial specializations. -/
open EuclideanGeometry Finset
open AnchorDeletion (Generated)
open scoped Classical
namespace SixCertificate

def xy (A : Label → ℝ²) (i : Label) : ℝ × ℝ := (A i 0,A i 1)

theorem line_equation {A : Label → ℝ²} {e : Edge} {p : ℝ²} (on : p∈lineAt A e) :
    (chord (xy A) e).x*p 0+(chord (xy A) e).y*p 1+(chord (xy A) e).z=0 := by
  obtain ⟨t,ht⟩ := AnchorObstructions.line_param on
  rw [ht 0,ht 1]
  simp only [chord,anchor,cross,xy]
  ring

theorem components {W A s p} (rep : realizes W A s p) :
    let u := point (xy A) s
    u.x=u.z*p 0 ∧ u.y=u.z*p 1 := by
  intro u
  unfold realizes at rep
  cases eq : recipe s with
  | inl i =>
    rw [eq] at rep
    obtain ⟨rfl,_⟩ := rep
    simp [u,point,eq,anchor,xy]
  | inr ef =>
    obtain ⟨l,m⟩ := ef
    rw [eq] at rep
    let v := chord (xy A) l
    let w := chord (xy A) m
    have h := line_equation rep.2.2.2.1
    have g := line_equation rep.2.2.2.2
    change v.x*p 0+v.y*p 1+v.z=0 at h
    change w.x*p 0+w.y*p 1+w.z=0 at g
    simp only [u,point,eq,cross]
    change v.y*w.z-v.z*w.y=(v.x*w.y-v.y*w.x)*p 0 ∧ v.z*w.x-v.x*w.z=(v.x*w.y-v.y*w.x)*p 1
    constructor
    · linear_combination v.y*g-w.y*h
    · linear_combination w.x*h-v.x*g

theorem realizes_det {W A r s t p q z} (rp : realizes W A r p) (sq : realizes W A s q)
    (tz : realizes W A t z) (on : z∈line[ℝ,p,q]) :
    det (point (xy A) r) (point (xy A) s) (point (xy A) t)=0 := by
  obtain ⟨rx,ry⟩ := components rp
  obtain ⟨sx,sy⟩ := components sq
  obtain ⟨tx,ty⟩ := components tz
  obtain ⟨scale,h⟩ := AnchorObstructions.line_param on
  simp only [det,cross,rx,ry,sx,sy,tx,ty,h 0,h 1]
  ring

private def fmap {R S} [CommRing R] [CommRing S] (f : R →+* S) (u : H R) : H S := ⟨f u.x,f u.y,f u.z⟩

private theorem map_cross {R S} [CommRing R] [CommRing S] (f : R →+* S) (u v : H R) :
    fmap f (cross u v)=cross (fmap f u) (fmap f v) := by simp [cross,fmap]

private theorem map_point {R S} [CommRing R] [CommRing S] (f : R →+* S) (A : Label → R × R) (s : Slot) :
    fmap f (point A s) = point (fun i => (f (A i).1,f (A i).2)) s := by
  unfold point
  cases recipe s with
  | inl i => simp [anchor,fmap]
  | inr ef => obtain ⟨e,g⟩ := ef; simp [chord,cross,anchor,fmap]

theorem transport {R S} [CommRing R] [CommRing S] (f : R →+* S) (A : Label → R × R) (r s t : Slot) :
    f (det (point A r) (point A s) (point A t)) =
    det (point (fun i => (f (A i).1,f (A i).2)) r) (point (fun i => (f (A i).1,f (A i).2)) s)
      (point (fun i => (f (A i).1,f (A i).2)) t) := by
  have h (u v w : H R) : f (det u v w)=det (fmap f u) (fmap f v) (fmap f w) := by simp [det,cross,fmap]
  rw [h,map_point,map_point,map_point]

end SixCertificate

/- Algebraically independent coordinates preclude a local obstruction on six or fewer anchors. -/
open EuclideanGeometry Finset
open AnchorObstructions (obstruction spanned triplePoints)
open scoped Classical
namespace SixCertificate

def coords (W : Finset ℝ²) (j : W × Fin 2) : ℝ := (j.1 : ℝ²) j.2

theorem no_small_independent {T W : Finset ℝ²} (bound : W.card≤6) (bad : obstruction T W) :
    ¬AlgebraicIndependent ℚ (coords W) := by
  intro alg
  have az : AlgebraicIndependent ℤ (coords W) := alg.restrictScalars (Int.cast_injective (α:=ℚ))
  have he : Nonempty (W ↪ Label) := Function.Embedding.nonempty_of_card_le (by simpa [Label] using bound)
  let emb := he.some
  let Z (i : Label) (j : Fin 2) : ℤ := if j=0 then (witness i).1 else (witness i).2
  let vals (k : W × Fin 2) : ℤ := Z (emb k.1) k.2
  let polys (i : Label) (j : Fin 2) : MvPolynomial (W × Fin 2) ℤ :=
    if h : ∃ w : W, emb w=i then MvPolynomial.X (h.choose,j) else MvPolynomial.C (Z i j)
  have eval_int (i j) : MvPolynomial.eval vals (polys i j)=Z i j := by
    dsimp only [polys]
    split
    · rename_i h
      simp [vals,h.choose_spec]
    · simp
  let A (i : Label) : ℝ² := WithLp.toLp 2 (fun j => MvPolynomial.aeval (coords W) (polys i j))
  have labels (p) (pm : p∈W) : ∃ i, A i=p := by
    let w : W := ⟨p,pm⟩
    refine ⟨emb w,?_⟩
    ext j
    change MvPolynomial.aeval (coords W) (polys (emb w) j)=p j
    have ex : ∃ v : W, emb v=emb w := ⟨w,rfl⟩
    dsimp only [polys]
    rw [dif_pos ex, MvPolynomial.aeval_X,emb.injective ex.choose_spec]
    rfl
  obtain ⟨_,_,L,rich,many,ns⟩ := bad
  obtain ⟨P,sub,number⟩ := exists_subset_card_eq many
  obtain ⟨p,q,z,pq,pz,qz,seq⟩ := card_eq_three.mp number
  have pm : p∈P := by simp [seq]
  have qm : q∈P := by simp [seq]
  have zm : z∈P := by simp [seq]
  have pl (w) (mem : w∈P) : w∈L := (mem_filter.mp (mem_filter.mp (sub mem)).1).2
  obtain ⟨a,ap⟩ := encode labels (mem_filter.mp (sub pm)).2
  obtain ⟨b,bq⟩ := encode labels (mem_filter.mp (sub qm)).2
  obtain ⟨c,cz⟩ := encode labels (mem_filter.mp (sub zm)).2
  have eqL : line[ℝ,p,q]=L := by
    obtain ⟨⟨u,_,v,_,_,h⟩,_⟩ := rich
    rw [←h]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (h ▸ pl p pm) (h ▸ pl q qm) pq
  have realZero := realizes_det ap bq cz (eqL ▸ pl z zm)
  let V (i : Label) := (polys i 0,polys i 1)
  let F := det (point V a) (point V b) (point V c)
  have value : MvPolynomial.aeval (coords W) F=0 := by
    have e := transport (MvPolynomial.aeval (coords W)).toRingHom V a b c
    exact e.trans realZero
  have zero := az.eq_zero_of_aeval_eq_zero F value
  have spec (i : Label) : (MvPolynomial.eval vals (V i).1,MvPolynomial.eval vals (V i).2)=witness i := by
    dsimp only [V]
    rw [eval_int,eval_int]
    simp [Z]
  have intZero : det (point witness a) (point witness b) (point witness c)=0 := by
    have e := transport (MvPolynomial.eval vals) V a b c
    have h : (fun i => (MvPolynomial.eval vals (V i).1,MvPolynomial.eval vals (V i).2))=witness := funext spec
    rw [h] at e
    change MvPolynomial.eval vals F = _ at e
    rwa [zero,map_zero,eq_comm] at e
  obtain ⟨l,al,bl,_⟩ := certificate (fun e => pq (unique_point (e ▸ ap) bq))
    (fun e => pz (unique_point (e ▸ ap) cz)) (fun e => qz (unique_point (e ▸ bq) cz)) intZero
  obtain ⟨pL,ps⟩ := incidence ap al
  obtain ⟨qL,qs⟩ := incidence bq bl
  have lL : lineAt A l=L := (affineSpan_pair_eq_of_mem_of_mem_of_ne pL qL pq).symm.trans eqL
  have finish : present W A l → spanned W L := fun h =>
    ⟨_,h.1,_,h.2.1,h.2.2,lL⟩
  exact ns (ps.elim finish (fun pw => qs.elim finish (fun qw => ⟨p,pw,q,qw,pq,eqL⟩)))
end SixCertificate

/- Every block in the geometric packing has an algebraic dependence of its coordinates. -/
open EuclideanGeometry Finset
open AnchorDeletion (Generated)
open scoped Classical
namespace AnchorObstructions
open SixCertificate (coords)

theorem algebraic_fraction {ι : Type} (f : ι → ℝ) (S : Set ι) {x : ℝ}
    (mem : x ∈ IntermediateField.adjoin ℚ (f '' S)) :
    IsAlgebraic (Algebra.adjoin ℚ (f '' S)) x := by
  let R := Algebra.adjoin ℚ (f '' S)
  obtain ⟨r,rm,s,sm,eq⟩ := IntermediateField.mem_adjoin_iff_div.mp mem
  by_cases zero : s=0
  · have hx : x=0 := by simp [zero] at eq; exact eq
    rw [hx]
    exact isAlgebraic_zero
  let rr : R := ⟨r,rm⟩
  let ss : R := ⟨s,sm⟩
  refine ⟨Polynomial.C ss*Polynomial.X-Polynomial.C rr,?_,?_⟩
  · intro h
    have val := congrArg (fun p : Polynomial R => p.coeff 1) h
    simp at val
    exact zero (congrArg Subtype.val val)
  · simp only [map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
    change s*x-r=0
    have ex := (eq_div_iff zero).mp eq
    linarith [mul_comm x s]

theorem pinned_dependent {W : Finset ℝ²} {e : ℝ²} (em : e∈W) (pin : pinned W e) :
    ¬AlgebraicIndependent ℚ (coords W) := by
  intro alg
  obtain ⟨i,field⟩ := one_coordinate pin
  let j : Fin 2 := if i=0 then 1 else 0
  have ij : i≠j := by fin_cases i <;> decide
  let key : W × Fin 2 := (⟨e,em⟩,j)
  let S : Set (W × Fin 2) := {key}ᶜ
  let K := IntermediateField.adjoin ℚ ((coords W) '' S)
  have available (z : W × Fin 2) (ne : z≠key) : coords W z ∈ K :=
    IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem _ (by simpa [S] using ne : z∈S))
  have old (p : ℝ²) (pm : p∈W.erase e) : DefinedOver K.toSubfield p := by
    intro n
    obtain ⟨ne,pw⟩ := mem_erase.mp pm
    exact available (⟨p,pw⟩,n) (fun h => ne (congrArg (fun v : W × Fin 2 => (v.1 : ℝ²)) h))
  have keep : e i∈K := available (⟨e,em⟩,i) (fun h => ij (congrArg Prod.snd h))
  have here : coords W key ∈ K := field K.toSubfield old keep j
  exact (alg.transcendental_adjoin (s:=S) (i:=key) (by simp [S])) (algebraic_fraction (coords W) S here)

theorem dependent_blocks {T B : Finset ℝ²} {s C : ℕ} (hB : B⊆T)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hgen : ∀ p∈T, Generated B p)
    (budget : B.card^2 ≤ C*T.card)
    (gap : ∀ G ⊆ B, clean T G → T.card^2 ≤ s*(T.filter fun p => ¬Generated G p).card^2) :
    ∃ F : Finset (Finset ℝ²), (F : Set (Finset ℝ²)).Pairwise Disjoint ∧
      B.card^2 ≤ 576*s*C^2*F.card^2 ∧ ∀ V∈F, V⊆B ∧ ∃ W⊆V, obstruction T W ∧
        ¬ AlgebraicIndependent ℚ (coords W) := by
  obtain ⟨F,apart,count,blocks⟩ := refined_matching hB hc hgen budget gap
  refine ⟨F,apart,count,?_⟩
  intro V hv
  obtain ⟨vb,W,wv,bad,limit⟩ := blocks V hv
  refine ⟨vb,W,wv,bad,?_⟩
  by_cases six : W.card≤6
  · exact SixCertificate.no_small_independent six bad
  · obtain ⟨e,em⟩ := card_pos.mp (by omega : 0<(W.filter (pinned W)).card)
    exact pinned_dependent (mem_filter.mp em).1 (mem_filter.mp em).2
end AnchorObstructions

/- Explicit loss in the maximum number of algebraically independent anchor coordinates. -/
open EuclideanGeometry Finset
open AnchorDeletion (Generated)
open SixCertificate (coords)
open scoped Classical
namespace AnchorObstructions

theorem coordinate_deficit {T B : Finset ℝ²} {s C : ℕ} (hB : B⊆T)
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hgen : ∀ p∈T, Generated B p)
    (budget : B.card^2 ≤ C*T.card)
    (gap : ∀ G ⊆ B, clean T G → T.card^2 ≤ s*(T.filter fun p => ¬Generated G p).card^2)
    (I : Finset (B × Fin 2)) (indep : AlgebraicIndependent ℚ (fun i : I => coords B i.val)) :
    B.card^2 ≤ 576*s*C^2*(2*B.card-I.card)^2 := by
  obtain ⟨F,apart,many,blocks⟩ := dependent_blocks hB hc hgen budget gap
  have missing (V : F) : ∃ z : B × Fin 2, z∉I ∧ (z.1 : ℝ²) ∈ V.val := by
    obtain ⟨vb,W,wv,_,dep⟩ := blocks V.val V.property
    by_contra! all
    let f (z : W × Fin 2) : I :=
      ⟨(⟨z.1.val,vb (wv z.1.property)⟩,z.2),by by_contra out; exact all _ out (wv z.1.property)⟩
    have inj : Function.Injective f := by
      intro a b h
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun u : I => (u.val.1 : ℝ²)) h
      · exact congrArg (fun u : I => u.val.2) h
    exact dep (indep.comp f inj)
  choose mark outside belongs using missing
  let f (V : F) : (Iᶜ : Finset (B × Fin 2)) := ⟨mark V,mem_compl.mpr (outside V)⟩
  have inj : Function.Injective f := by
    intro U V eq
    by_contra ne
    have distinct : U.val≠V.val := fun h => ne (Subtype.ext h)
    have dis := apart U.property V.property distinct
    have same := congrArg (fun z : (Iᶜ : Finset (B × Fin 2)) => (z.val.1 : ℝ²)) eq
    exact disjoint_left.mp dis (belongs U) (same ▸ belongs V)
  have small := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,card_compl,Fintype.card_prod,Fintype.card_fin] at small
  rw [Nat.mul_comm B.card 2] at small
  exact many.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2))

/-- The same estimate using the uncovered set and guard exactly as in PR 40278. -/
theorem branch_coordinate_deficit {T B : Finset ℝ²} {s C : ℕ}
    (hc : NonCollinearFor 5 (T : Set ℝ²)) (hB : B⊆T) (budget : B.card^2≤C*T.card)
    (hgen : ∀ p∈T, Generated B p)
    (gap : ∀ G ⊆ B,
      let U := T.filter fun p => ¬Generated G p
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p∈L).filter (fun p => p∉U)).card →
        ∃ a∈G, ∃ b∈G, a≠b ∧ line[ℝ,a,b]=L) → T.card^2 ≤ s*U.card^2)
    (I : Finset (B × Fin 2)) (indep : AlgebraicIndependent ℚ (fun i : I => coords B i.val)) :
    B.card^2 ≤ 576*s*C^2*(2*B.card-I.card)^2 := by
  apply coordinate_deficit hB hc hgen budget _ I indep
  intro G gb cl
  apply gap G gb
  intro L rich many
  apply cl L rich
  have eq : (T.filter fun p => p∈L).filter (fun p => p∉T.filter (fun q => ¬Generated G q)) =
      triplePoints T G L := by
    ext p
    simp only [triplePoints,mem_filter]
    by_cases ht : p∈T <;> simp [ht]
  rwa [eq] at many
end AnchorObstructions
