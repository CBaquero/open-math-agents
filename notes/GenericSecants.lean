import FormalConjectures.ErdosProblems.«101»
import Mathlib

/-!
# Incidences of generic anchor secants

The rational certificate uses twelve integer anchors. A constructed point
is either an anchor, or the intersection of two chords with disjoint
endpoints. Twelve slots suffice for any triple of such points.
-/
namespace GenericSecants

abbrev Edge := ℕ × ℕ

inductive Shape where
  | anchor (i : ℕ)
  | meet (e f : Edge)
  deriving DecidableEq, Repr

def shapes (n : ℕ) : List Shape :=
  let ids := List.range n
  ids.map Shape.anchor ++ ids.flatMap fun a => ids.flatMap fun b =>
    if a < b then ids.flatMap fun c =>
      if b < c then ids.flatMap fun d =>
        if c < d then [.meet (a,b) (c,d), .meet (a,c) (b,d), .meet (a,d) (b,c)]
        else []
      else []
    else []

@[ext] structure H (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq

def cross {R : Type} [CommRing R] (u v : H R) : H R :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

def det {R : Type} [CommRing R] (u v w : H R) : R :=
  let l := cross u v
  l.x*w.x+l.y*w.y+l.z*w.z

def pt {R : Type} [CommRing R] (A : ℕ → H R) : Shape → H R
  | .anchor i => A i
  | .meet e f => cross (cross (A e.1) (A e.2)) (cross (A f.1) (A f.2))

def witness : ℕ → H ℤ
  | 0 => ⟨1072959006,418706469,1⟩
  | 1 => ⟨138359790,1429711915,1⟩
  | 2 => ⟨1199328334,491198168,1⟩
  | 3 => ⟨34241599,1842521944,1⟩
  | 4 => ⟨1595658900,1705672346,1⟩
  | 5 => ⟨1789192652,1462636201,1⟩
  | 6 => ⟨1040568867,1130307703,1⟩
  | 7 => ⟨286591212,1090769831,1⟩
  | 8 => ⟨1177815094,1149275338,1⟩
  | 9 => ⟨2032146068,594678464,1⟩
  | 10 => ⟨344411836,248438526,1⟩
  | 11 => ⟨484136117,1684152534,1⟩
  | _ => ⟨0,0,1⟩

def root (isCross : Bool) : Shape :=
  if isCross then .meet (0,1) (2,3) else .anchor 0

def onChord (e : Edge) : Shape → Bool
  | .anchor i => i == e.1 || i == e.2
  | .meet f g => f == e || g == e

def tag (c : Bool) (p : Shape) : Edge ⊕ Shape :=
  if c then
    if onChord (0,1) p then .inl (0,1)
    else if onChord (2,3) p then .inl (2,3)
    else .inr p
  else match p with
    | .anchor i => .inl (0,i)
    | .meet e f => if e.1 == 0 then .inl e else if f.1 == 0 then .inl f else .inr p

def key (l : H ℤ) : ℕ :=
  let s := Rat.divInt l.x l.y
  ((s.num + 123 * (s.den : ℤ)) % 2147483647).toNat

abbrev Mark := ℕ × (Edge ⊕ Shape)

def marks (c : Bool) : List Mark :=
  ((shapes 12).filter (fun p => p != root c)).map fun p =>
    (key (cross (pt witness (root c)) (pt witness p)), tag c p)

def consistent (a b : Mark) : Prop := a.1 < b.1 ∨ a = b

instance : DecidableRel consistent := fun a b => inferInstanceAs (Decidable (a.1 < b.1 ∨ a = b))
instance : IsTrans Mark consistent where
  trans a b c h k := by
    rcases h with h|rfl
    · rcases k with k|rfl
      · exact Or.inl (h.trans k)
      · exact Or.inl h
    · exact k

def radix : ℕ → List Mark → List Mark
  | 0, l => l
  | k+1, l => match l with
    | [] => []
    | [x] => [x]
    | x::y::t =>
      let xs := x::y::t
      let bit := fun v : Mark => v.1.testBit k
      radix k (xs.filter (fun v => !bit v)) ++ radix k (xs.filter bit)

private theorem mem_radix {v : Mark} (k : ℕ) (l : List Mark) :
    v ∈ radix k l ↔ v ∈ l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rcases l with _|⟨x, _|⟨y,t⟩⟩
    · rfl
    · rfl
    · simp only [radix, List.mem_append, ih, List.mem_filter, Bool.not_eq_true']
      cases v.1.testBit k <;> simp

def sorted (c : Bool) := radix 31 (marks c)

private theorem same_tag {l : List Mark} (h : l.Pairwise consistent)
    {u v : Mark} (hu : u ∈ l) (hv : v ∈ l) (e : u.1 = v.1) : u.2=v.2 := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with eu|tu
    · rcases List.mem_cons.mp hv with ev|tv
      · rw [eu,ev]
      · subst u
        rcases h1 v tv with hl|he
        · omega
        · rw [he]
    · rcases List.mem_cons.mp hv with ev|tv
      · subst v
        rcases h1 u tu with hl|he
        · omega
        · rw [he]
      · exact ih h2 tu tv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem check_anchor : (sorted false).IsChain consistent := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem check_intersection : (sorted true).IsChain consistent := by decide +kernel

private def hasDirections (c : Bool) : Bool :=
  (shapes 12).all fun p =>
    p == root c || (cross (pt witness (root c)) (pt witness p)).y != 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem directions (c : Bool) : hasDirections c = true := by
  cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem finite_points : (shapes 12).all (fun p => (pt witness p).z != 0) = true := by
  decide +kernel

private theorem finite_point {p : Shape} (hp : p ∈ shapes 12) : (pt witness p).z ≠ 0 := by
  simpa using List.all_eq_true.mp finite_points p hp

private theorem y_ne {c : Bool} {p : Shape} (hp : p ∈ shapes 12) (h : p ≠ root c) :
    (cross (pt witness (root c)) (pt witness p)).y ≠ 0 := by
  have ht := List.all_eq_true.mp (directions c) p hp
  simpa [h] using ht

private theorem key_eq (a b d : H ℤ) (hb : (cross a b).y ≠ 0)
    (hd : (cross a d).y ≠ 0) (hz : det a b d=0) :
    key (cross a b) = key (cross a d) := by
  have t : (cross a b).x*(cross a d).y-(cross a d).x*(cross a b).y =
      a.z*det a b d := by dsimp [det,cross]; ring
  rw [hz,mul_zero,sub_eq_zero] at t
  unfold key
  rw [(Rat.divInt_eq_divInt_iff hb hd).mpr t]

/-- In the twelve-anchor integer certificate, all directions at either
normalized root distinguish unrelated points. A shared tag is an
incident anchor chord, or the two shapes coincide. -/
theorem at_root {c : Bool} {p q : Shape} (hp : p ∈ shapes 12) (hq : q ∈ shapes 12)
    (np : p ≠ root c) (nq : q ≠ root c)
    (col : det (pt witness (root c)) (pt witness p) (pt witness q)=0) :
    tag c p = tag c q := by
  let mark := fun v => (key (cross (pt witness (root c)) (pt witness v)),tag c v)
  have mem (v : Shape) (hv : v ∈ shapes 12) (nv : v ≠ root c) : mark v ∈ sorted c := by
    apply (mem_radix 31 _).mpr
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,by simpa using nv⟩,rfl⟩
  have chain : (sorted c).IsChain consistent := by
    cases c with
    | false => exact check_anchor
    | true => exact check_intersection
  exact same_tag (List.isChain_iff_pairwise.mp chain) (mem p hp np) (mem q hq nq)
    (key_eq _ _ _ (y_ne hp np) (y_ne hq nq) col)

private theorem simultaneous {σ ι : Type} [Finite ι] (P : ι → MvPolynomial σ ℤ)
    (h : ∀ i, ∃ x, MvPolynomial.eval x (P i) ≠ 0) :
    ∃ x, ∀ i, MvPolynomial.eval x (P i) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra! hbad
  have he : (∏ i, P i) = 0 := by
    apply MvPolynomial.funext
    intro x
    obtain ⟨i,hi⟩ := hbad x
    simp only [map_prod,map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp he
  obtain ⟨x,hx⟩ := h i
  exact hx (by rw [hi,map_zero])

def assignment {R : Type} [CommRing R] {n : ℕ} (v : Fin n × Bool → R)
    (e : Fin 12 ↪ Fin n) (i : ℕ) : H R :=
  let j := e (Fin.ofNat 12 i)
  ⟨v (j,false),v (j,true),1⟩

private def hmap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : H R) : H S :=
  ⟨f v.x,f v.y,f v.z⟩

private theorem map_cross {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u v : H R) :
    hmap f (cross u v) = cross (hmap f u) (hmap f v) := by
  simp [hmap,cross]

private theorem map_det {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u v w : H R) :
    f (det u v w) = det (hmap f u) (hmap f v) (hmap f w) := by
  simp [det,hmap,cross]

private theorem map_pt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : ℕ → H R) (p : Shape) : hmap f (pt A p) = pt (fun i => hmap f (A i)) p := by
  cases p <;> simp [pt,map_cross]

private def sample (i : ℕ) := witness (Fin.ofNat 12 i).val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check_sample : (shapes 12).all (fun p => pt sample p == pt witness p) = true := by
  decide +kernel

private theorem sample_match {p : Shape} (h : p ∈ shapes 12) : pt sample p = pt witness p := by
  simpa using List.all_eq_true.mp check_sample p h

private theorem root_mem (c : Bool) : root c ∈ shapes 12 := by cases c <;> decide +kernel

/-- This product rules out a point at infinity, a coincident or vertical pair,
and a collinear triple. -/
def obstruction {R : Type} [CommRing R] (A : ℕ → H R) (c : Bool) (p q : Shape) : R :=
  let u := pt A (root c)
  let v := pt A p
  u.z * v.z * (pt A q).z * (cross u v).y * det u v (pt A q)

private theorem map_obstruction {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : ℕ → H R) (c : Bool) (p q : Shape) :
    f (obstruction A c p q) = obstruction (fun i => hmap f (A i)) c p q := by
  unfold obstruction
  simp only [map_mul,map_det,←map_pt]
  simp [cross,hmap]

/-- Every relabelling of the twelve-slot template can be enforced at once
on a single collection of n integer anchors. The two types of rooted
incidence are anchor and disjoint-chord intersection. -/
theorem generic_anchors (n : ℕ) : ∃ v : Fin n × Bool → ℤ,
    ∀ (e : Fin 12 ↪ Fin n) (c : Bool) (p q : Shape), p ∈ shapes 12 → q ∈ shapes 12 →
      p ≠ root c → q ≠ root c → tag c p ≠ tag c q →
      obstruction (assignment v e) c p q ≠ 0 := by
  classical
  let S := {p : Shape // p ∈ (shapes 12).toFinset}
  let I := {t : (Fin 12 ↪ Fin n) × Bool × S × S //
    t.2.2.1.val ≠ root t.2.1 ∧ t.2.2.2.val ≠ root t.2.1 ∧
      tag t.2.1 t.2.2.1.val ≠ tag t.2.1 t.2.2.2.val}
  let P (t : I) : MvPolynomial (Fin n × Bool) ℤ :=
    let A := assignment MvPolynomial.X t.val.1
    obstruction A t.val.2.1 t.val.2.2.1.val t.val.2.2.2.val
  have ev (v : Fin n × Bool → ℤ) (t : I) :
      MvPolynomial.eval v (P t) = obstruction (assignment v t.val.1) t.val.2.1
        t.val.2.2.1.val t.val.2.2.2.val := by
    have he (i : ℕ) : hmap (MvPolynomial.eval v) (assignment MvPolynomial.X t.val.1 i) =
        assignment v t.val.1 i := by
      simp [assignment,hmap]
    exact (map_obstruction _ _ _ _ _).trans (by simp_rw [he])
  have test (t : I) : ∃ x, MvPolynomial.eval x (P t) ≠ 0 := by
    let e := t.val.1
    let x := fun u : Fin n × Bool =>
      let a := witness ((Function.invFun e u.1).val)
      if u.2 then a.y else a.x
    have hx : assignment x e = sample := by
      funext i
      have hi := Function.leftInverse_invFun e.injective (Fin.ofNat 12 i)
      have hz : (sample i).z=1 := by
        change (witness (Fin.ofNat 12 i).val).z=1
        generalize (Fin.ofNat 12 i) = k
        fin_cases k <;> rfl
      change H.mk (witness (Function.invFun e (e (Fin.ofNat 12 i))).val).x
        (witness (Function.invFun e (e (Fin.ofNat 12 i))).val).y 1 = sample i
      rw [hi]
      exact H.ext_iff.mpr ⟨rfl,rfl,hz.symm⟩
    refine ⟨x,?_⟩
    rw [ev,show assignment x t.val.1=sample from hx,obstruction,sample_match (root_mem _),
      sample_match (List.mem_toFinset.mp t.val.2.2.1.property),
      sample_match (List.mem_toFinset.mp t.val.2.2.2.property)]
    have hz : (pt witness (root t.val.2.1)).z ≠ 0 := by generalize t.val.2.1 = c; cases c <;> decide +kernel
    have pp := finite_point (List.mem_toFinset.mp t.val.2.2.1.property)
    have qq := finite_point (List.mem_toFinset.mp t.val.2.2.2.property)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz pp) qq) (y_ne (List.mem_toFinset.mp t.val.2.2.1.property) t.property.1))
    exact fun hd => t.property.2.2 (at_root (List.mem_toFinset.mp t.val.2.2.1.property)
      (List.mem_toFinset.mp t.val.2.2.2.property) t.property.1 t.property.2.1 hd)
  obtain ⟨v,hv⟩ := simultaneous P test
  refine ⟨v,?_⟩
  intro e c p q hp hq np nq nt
  let t : I := ⟨(e,c,⟨p,List.mem_toFinset.mpr hp⟩,⟨q,List.mem_toFinset.mpr hq⟩),np,nq,nt⟩
  exact (ev v t) ▸ hv t

/-- Affine coordinates of an integer homogeneous point. -/
noncomputable def affine (u : H ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(u.x:ℝ)/u.z,(u.y:ℝ)/u.z]

private theorem affine_not_collinear (u v w : H ℤ) (uz : u.z ≠ 0) (vz : v.z ≠ 0)
    (wz : w.z ≠ 0) (hd : det u v w ≠ 0) :
    ¬Collinear ℝ ({affine u, affine v, affine w} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  obtain ⟨d,Hd⟩ := (collinear_iff_of_mem (Set.mem_insert _ _)).mp h
  obtain ⟨r,hr⟩ := Hd (affine v) (by simp)
  obtain ⟨s,hs⟩ := Hd (affine w) (by simp)
  have hx : (v.x:ℝ)/v.z = r * d 0 + (u.x:ℝ)/u.z := congrArg (fun t : EuclideanSpace ℝ (Fin 2) => t 0) hr
  have hy : (v.y:ℝ)/v.z = r * d 1 + (u.y:ℝ)/u.z := congrArg (fun t : EuclideanSpace ℝ (Fin 2) => t 1) hr
  have kx : (w.x:ℝ)/w.z = s * d 0 + (u.x:ℝ)/u.z := congrArg (fun t : EuclideanSpace ℝ (Fin 2) => t 0) hs
  have ky : (w.y:ℝ)/w.z = s * d 1 + (u.y:ℝ)/u.z := congrArg (fun t : EuclideanSpace ℝ (Fin 2) => t 1) hs
  have hz : ((v.x:ℝ)/v.z-(u.x:ℝ)/u.z)*((w.y:ℝ)/w.z-(u.y:ℝ)/u.z) -
      ((v.y:ℝ)/v.z-(u.y:ℝ)/u.z)*((w.x:ℝ)/w.z-(u.x:ℝ)/u.z) = 0 := by
    rw [hx,hy,kx,ky]
    ring
  have hu : (u.z:ℝ) ≠ 0 := by exact_mod_cast uz
  have hv : (v.z:ℝ) ≠ 0 := by exact_mod_cast vz
  have hw : (w.z:ℝ) ≠ 0 := by exact_mod_cast wz
  field_simp [hu,hv,hw] at hz
  apply hd
  have hdet : ((det u v w : ℤ) : ℝ)*u.z=0 := by
    simp only [det,cross,Int.cast_add,Int.cast_sub,Int.cast_mul]
    linear_combination hz
  exact_mod_cast (mul_eq_zero.mp hdet).resolve_right hu

/-- A single set of integer anchors realizes all unrelated rooted triples as
noncollinear points in the real plane, for every embedding of their labels. -/
theorem generic_affine_anchors (n : ℕ) : ∃ v : Fin n × Bool → ℤ,
    ∀ (e : Fin 12 ↪ Fin n) (c : Bool) (p q : Shape), p ∈ shapes 12 → q ∈ shapes 12 →
      p ≠ root c → q ≠ root c → tag c p ≠ tag c q →
      let A := assignment v e
      ¬Collinear ℝ ({affine (pt A (root c)),affine (pt A p),affine (pt A q)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨v,hv⟩ := generic_anchors n
  refine ⟨v,?_⟩
  intro e c p q hp hq np nq nt
  have h := hv e c p q hp hq np nq nt
  simp only [obstruction,mul_ne_zero_iff] at h
  exact affine_not_collinear _ _ _ h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.2

private theorem tag_spec (c : Bool) (p : Shape) :
    match tag c p with
    | .inl e => onChord e (root c) = true ∧ onChord e p = true
    | .inr q => q = p := by
  cases c <;> cases p <;> simp only [tag,root,Bool.false_eq_true,if_false,if_true]
  all_goals (try split_ifs) <;> simp_all [onChord]

/-- Every collinear triple of distinct constructed points in a relabelled
template shares an anchor chord. -/
theorem common_chord (n : ℕ) : ∃ v : Fin n × Bool → ℤ,
    ∀ (e : Fin 12 ↪ Fin n) (c : Bool) (p q : Shape), p ∈ shapes 12 → q ∈ shapes 12 →
      p ≠ root c → q ≠ root c → p ≠ q →
      let A := assignment v e
      Collinear ℝ ({affine (pt A (root c)),affine (pt A p),affine (pt A q)} :
        Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ chord, onChord chord (root c) = true ∧ onChord chord p = true ∧ onChord chord q = true := by
  obtain ⟨v,hv⟩ := generic_affine_anchors n
  refine ⟨v,?_⟩
  intro e c p q hp hq np nq ne A hc
  have eq : tag c p = tag c q := by
    by_contra ht
    exact hv e c p q hp hq np nq ht hc
  have h1 := tag_spec c p
  have h2 := tag_spec c q
  rw [←eq] at h2
  cases ht : tag c p with
  | inl edge =>
    rw [ht] at h1 h2
    exact ⟨edge,h1.1,h1.2,h2.2⟩
  | inr shape =>
    rw [ht] at h1 h2
    exact (ne (h1.symm.trans h2)).elim

/-- In a selected subset of the two-stage construction, each four-point
chord uses at least two intersection points. An intersection can be used
by at most two chords. -/
theorem four_chord_count {P L : Type} [DecidableEq P] [DecidableEq L]
    (extra : Finset P) (lines : Finset L) (incident : L → P → Bool)
    (on_each : ∀ l ∈ lines, 2 ≤ (extra.filter (fun p => incident l p)).card)
    (through_each : ∀ p ∈ extra, (lines.filter (fun l => incident l p)).card ≤ 2) :
    lines.card ≤ extra.card := by
  classical
  have h₁ : ∑ l ∈ lines, 2 ≤ ∑ l ∈ lines, (extra.filter (fun p => incident l p)).card :=
    Finset.sum_le_sum on_each
  have h₂ : ∑ p ∈ extra, (lines.filter (fun l => incident l p)).card ≤ ∑ p ∈ extra, 2 :=
    Finset.sum_le_sum through_each
  have he : ∑ l ∈ lines, (extra.filter (fun p => incident l p)).card =
      ∑ p ∈ extra, (lines.filter (fun l => incident l p)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [he] at h₁
  have hh := h₁.trans h₂
  simp at hh
  omega

end GenericSecants
