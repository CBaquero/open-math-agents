import OMAStatements.S_mo_377377

/-!
# Detecting prime powers by geometric point counting

Fix a positive integer n that is not a prime power. Take n ordered distinct
coordinates in the affine line, the first equal to 1. In any finite field
their set cannot be closed under addition, since it would then be a
nontrivial additive subgroup and have prime-power cardinality.

Allow one further coordinate y outside the row. In lexicographic order of
pairs, exclude from the choices for y the first sum outside the row. The
recursive test in PointCountConditions expresses the remaining choices by
unions and intersections of basic opens over the integers.

Over a field of size q there are (q-1)⋯(q-n+1) rows, with q-n-1 choices of
y whenever a row exists. The counting polynomial at n is therefore
-(n-1)!, including the empty-product case n=1.
-/

/- A finite subset containing one and closed under addition in a finite field has prime-power size. -/
namespace PointCountEscape

theorem has_outside_sum {n : ℕ} (hn : ¬IsPrimePow n)
    {K : Type*} [Field K] [Finite K] (a : Fin n ↪ K) (h1 : 1 ∈ Set.range a) :
    ∃ i j : Fin n, a i + a j ∉ Set.range a := by
  classical
  by_contra! no
  let S := Set.range a
  have plus {x y : K} (hx : x ∈ S) (hy : y ∈ S) : x+y ∈ S := by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact no i j
  have back (x y : S) : ∃ z : S, z.val + x.val = y.val := by
    let f : S → S := fun z => ⟨z.val+x.val,plus z.property x.property⟩
    have inj : Function.Injective f := fun b c h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))
    obtain ⟨z,h⟩ := (Finite.surjective_of_injective inj) y
    exact ⟨z,congrArg Subtype.val h⟩
  have zero : (0 : K) ∈ S := by
    obtain ⟨z,h⟩ := back ⟨1,h1⟩ ⟨1,h1⟩
    have e : z.val=0 := by simpa using h
    exact e ▸ z.property
  let H : AddSubgroup K := {
    carrier := S
    zero_mem' := zero
    add_mem' := plus
    neg_mem' := by
      intro x hx
      obtain ⟨z,h⟩ := back ⟨x,hx⟩ ⟨0,zero⟩
      exact (eq_neg_of_add_eq_zero_left h) ▸ z.property }
  have size : Nat.card H = n := by
    change Nat.card (Set.range a) = n
    rw [← Nat.card_congr (Equiv.ofInjective a a.injective)]
    simp
  let : Nontrivial H := ⟨⟨0,⟨1,h1⟩,fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  let := Fintype.ofFinite K
  let := Fintype.ofFinite H
  have two : Nat.card H ≠ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact ne_of_gt Fintype.one_lt_card
  have pp : IsPrimePow (Nat.card K) := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card _
  exact hn (size ▸ pp.dvd H.card_addSubgroup_dvd_card two)

end PointCountEscape

/- Counting the remaining coordinates after removing the first additive collision outside a row. -/
namespace PointCountRows
open Polynomial

def sums {K : Type*} [Add K] (xs : List K) : List K :=
  xs.flatMap (fun a => xs.map (fun b => a+b))

def keep {K : Type*} (xs : List K) (y : K) : List K → Prop
  | [] => True
  | a::rest => y ≠ a ∧ (a ∉ xs ∨ keep xs y rest)

theorem firstOutside {K : Type*} (xs candidates : List K)
    (h : ∃ a ∈ candidates, a ∉ xs) :
    ∃ z, z ∉ xs ∧ ∀ y, y ∉ xs → (keep xs y candidates ↔ y ≠ z) := by
  induction candidates with
  | nil => simp at h
  | cons a rest ih =>
    by_cases ha : a ∈ xs
    · obtain ⟨b,hb,hb'⟩ := h
      have mem : b ∈ rest := (List.mem_cons.mp hb).resolve_left (fun e => hb' (e ▸ ha))
      obtain ⟨z,hz,eq⟩ := ih ⟨b,mem,hb'⟩
      refine ⟨z,hz,fun y hy => ?_⟩
      have ne : y ≠ a := fun hya => hy (hya ▸ ha)
      simp [keep,ha,ne,eq y hy]
    · exact ⟨a,ha,fun y _ => by simp [keep,ha]⟩

abbrev Row (k : ℕ) (K : Type*) [One K] := Fin k ↪ {z : K // z ≠ 1}

def values {k : ℕ} {K : Type*} [One K] (r : Row k K) : List K :=
  1 :: List.ofFn (fun i => (r i).val)

theorem mem_values {k : ℕ} {K : Type*} [One K] (r : Row k K) (z : K) :
    z ∈ values r ↔ z = 1 ∨ ∃ i, (r i).val = z := by simp [values,List.mem_ofFn]

theorem values_nodup {k : ℕ} {K : Type*} [One K] (r : Row k K) :
    (values r).Nodup := by
  rw [values,List.nodup_cons]
  constructor
  · simp only [List.mem_ofFn,not_exists]
    exact fun i => (r i).property
  · exact List.nodup_ofFn.mpr (fun i j h => r.injective (Subtype.ext h))

theorem escape {k : ℕ} {K : Type*} [Field K] [Finite K] (r : Row k K)
    (hn : ¬ IsPrimePow (k+1)) :
    ∃ z, z ∉ values r ∧ ∀ y, y ∉ values r → (keep (values r) y (sums (values r)) ↔ y ≠ z) := by
  let e : Fin (k+1) ↪ K := ⟨Fin.cons 1 (fun i => (r i).val),
    Fin.cons_injective_of_injective (fun ⟨i,h⟩ => (r i).property h)
      (fun i j h => r.injective (Subtype.ext h))⟩
  have ee : ∀ z, z ∈ values r ↔ z ∈ Set.range e := by
    intro z
    rw [mem_values]
    constructor
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,rfl⟩
  obtain ⟨i,j,miss⟩ := PointCountEscape.has_outside_sum hn e ⟨0,rfl⟩
  apply firstOutside
  refine ⟨e i+e j,List.mem_flatMap.mpr ⟨e i,(ee _).mpr ⟨i,rfl⟩,?_⟩,
    fun h => miss ((ee _).mp h)⟩
  exact List.mem_map.mpr ⟨e j,(ee _).mpr ⟨j,rfl⟩,rfl⟩

end PointCountRows

/- Open conditions on integer polynomial coordinates and their finite-field points. -/
namespace PointCountLocus
open AlgebraicGeometry CategoryTheory
open IsLocalRing

abbrev Ring (ι : Type) := MvPolynomial ι ℤ
noncomputable abbrev affine (ι : Type) := Spec (CommRingCat.of (Ring ι))

inductive Test (ι : Type)
  | yes
  | no
  | nz (p : Ring ι)
  | both (a b : Test ι)
  | either (a b : Test ι)

def Test.holds {ι K : Type} [Field K] (x : ι → K) : Test ι → Prop
  | .yes => True
  | .no => False
  | .nz p => MvPolynomial.eval₂Hom (Int.castRingHom K) x p ≠ 0
  | .both a b => a.holds x ∧ b.holds x
  | .either a b => a.holds x ∨ b.holds x

noncomputable def Test.locus {ι : Type} : Test ι → (affine ι).Opens
  | .yes => ⊤
  | .no => ⊥
  | .nz p => PrimeSpectrum.basicOpen p
  | .both a b => a.locus ⊓ b.locus
  | .either a b => a.locus ⊔ b.locus

noncomputable def pt {ι K : Type} [Field K] (x : ι → K) :
    Spec (CommRingCat.of K) ⟶ affine ι :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom K) x))

noncomputable def allPoints (ι K : Type) [Field K] :
    (Spec (CommRingCat.of K) ⟶ affine ι) ≃ (ι → K) where
  toFun f i := (Spec.preimage f).hom (MvPolynomial.X i)
  invFun := pt
  left_inv f := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective f
    simp only [pt,Spec.preimage_map]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i; simp
  right_inv x := by funext i; simp [pt]

theorem mem_locus {ι K : Type} [Field K] (x : ι → K) (t : Test ι) :
    pt x (closedPoint K) ∈ t.locus ↔ t.holds x := by
  induction t with
  | yes => rfl
  | no => rfl
  | nz p =>
    change (MvPolynomial.eval₂Hom (Int.castRingHom K) x p ∉ maximalIdeal K) ↔ _
    simp [IsLocalRing.maximalIdeal_eq_bot,Test.holds]
  | both a b ha hb => exact and_congr ha hb
  | either a b ha hb => exact or_congr ha hb

noncomputable def openPoints {X : Scheme.{0}} (U : X.Opens) (K : Type) [Field K] :
    (Spec (CommRingCat.of K) ⟶ U.toScheme) ≃
      {f : Spec (CommRingCat.of K) ⟶ X // f (closedPoint K) ∈ U} where
  toFun g := ⟨g ≫ U.ι,by
    rw [← SetLike.mem_coe,← U.range_ι]
    exact ⟨g (closedPoint K),rfl⟩⟩
  invFun f := IsOpenImmersion.lift U.ι f.val (by
    rw [U.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (closedPoint K)]
    exact f.property)
  left_inv g := by
    apply (cancel_mono U.ι).mp
    exact IsOpenImmersion.lift_fac _ _ _
  right_inv g := Subtype.ext (IsOpenImmersion.lift_fac _ _ _)

noncomputable def points {ι : Type} (t : Test ι) (K : Type) [Field K] :
    (Spec (CommRingCat.of K) ⟶ t.locus.toScheme) ≃ {x : ι → K // t.holds x} :=
  (openPoints t.locus K).trans ((allPoints ι K).subtypeEquiv (by
    intro f
    have eq := (allPoints ι K).symm_apply_apply f
    change pt (allPoints ι K f) = f at eq
    rw [← mem_locus,eq]))

theorem finiteType {ι : Type} [Fintype ι] (t : Test ι) :
    IsSeparated (specZIsTerminal.from t.locus.toScheme) ∧
    LocallyOfFiniteType (specZIsTerminal.from t.locus.toScheme) ∧
    QuasiCompact (specZIsTerminal.from t.locus.toScheme) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Ring ι)))
  have fin : LocallyOfFiniteType f := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  rw [show specZIsTerminal.from t.locus.toScheme = t.locus.ι ≫ f from specZIsTerminal.hom_ext _ _]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end PointCountLocus

/- The graph removed from the configuration space is closed inside the larger configuration. -/
noncomputable section

namespace PointCountConditions
open PointCountLocus
open MvPolynomial

def away {I : Type} (x : PointCountLocus.Ring I) : List (PointCountLocus.Ring I) → Test I
  | [] => .yes
  | p::ps => .both (.nz (x-p)) (away x ps)

def distinct {I : Type} : List (PointCountLocus.Ring I) → Test I
  | [] => .yes
  | p::ps => .both (away p ps) (distinct ps)

def leave {I : Type} (xs : List (PointCountLocus.Ring I)) (y : PointCountLocus.Ring I) :
    List (PointCountLocus.Ring I) → Test I
  | [] => .yes
  | a::rest => .both (.nz (y-a)) (.either (away a xs) (leave xs y rest))

def coords (k : ℕ) : List (PointCountLocus.Ring (Option (Fin k))) :=
  1 :: List.ofFn (fun i => X (some i))

def target (k : ℕ) : Test (Option (Fin k)) :=
  let xs := coords k
  let y := X none
  .both (distinct xs) (.both (away y xs) (leave xs y (PointCountRows.sums xs)))

variable {I K : Type} [Field K]
private noncomputable abbrev ev (v : I → K) := eval₂Hom (Int.castRingHom K) v

theorem away_iff (v : I→K) (x : PointCountLocus.Ring I) (xs) :
    (away x xs).holds v ↔ ev v x ∉ xs.map (ev v) := by
  induction xs with
  | nil => simp [away,Test.holds]
  | cons a xs ih => simp [away,Test.holds,sub_ne_zero,not_or,ih,ev]

theorem distinct_iff (v : I→K) (xs) : (distinct xs).holds v ↔ (xs.map (ev v)).Nodup := by
  induction xs with
  | nil => simp [distinct,Test.holds]
  | cons a xs ih => simp only [distinct,Test.holds,away_iff,ih,List.map_cons,List.nodup_cons]

theorem leave_iff (v : I→K) (xs y ss) : (leave xs y ss).holds v ↔
    PointCountRows.keep (xs.map (ev v)) (ev v y) (ss.map (ev v)) := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp [leave,Test.holds,PointCountRows.keep,away_iff,ih,ev,sub_ne_zero]

theorem map_sums (v : I→K) (xs : List (PointCountLocus.Ring I)) :
    (PointCountRows.sums xs).map (ev v) = PointCountRows.sums (xs.map (ev v)) := by
  simp [PointCountRows.sums,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

def row {k : ℕ} (v : Option (Fin k) → K) : List K :=
  1 :: List.ofFn (fun i => v (some i))

theorem target_iff {k : ℕ} (v : Option (Fin k) → K) :
    (target k).holds v ↔ (row v).Nodup ∧ v none ∉ row v ∧
      PointCountRows.keep (row v) (v none) (PointCountRows.sums (row v)) := by
  have hc : (coords k).map (ev v) = row v := by
    simp [coords,row,List.map_ofFn,Function.comp_def,ev]
  simp only [target,Test.holds,distinct_iff,away_iff,leave_iff,map_sums,hc]
  simp [ev]

end PointCountConditions

end

/- Cardinalities of the base configurations and of the allowed extra coordinates. -/
namespace PointCountCard
open PointCountRows Polynomial

abbrev Fiber {k : ℕ} {K : Type} [Field K] (r : Row k K) :=
  {y : K // y ∉ values r ∧ keep (values r) y (sums (values r))}

noncomputable def polynomial (k : ℕ) : Polynomial ℤ :=
  (descPochhammer ℤ k).comp (X-1) * (X - C ((k:ℤ)+2))

theorem negative (k : ℕ) : (polynomial k).eval (k+1 : ℤ) < 0 := by
  simp [polynomial,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_self]
  positivity

theorem baseCard (k : ℕ) (K : Type) [Field K] [Fintype K] :
    Nat.card (Row k K) = (Fintype.card K-1).descFactorial k := by
  classical
  simp only [Row,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]
  congr 1
  simp

theorem fiberCard {k : ℕ} {K : Type} [Field K] [Fintype K]
    (r : Row k K) (hn : ¬IsPrimePow (k+1)) :
    Nat.card (Fiber r) = Fintype.card K - (k+2) := by
  classical
  obtain ⟨z,hz,property⟩ := escape r hn
  let bad : Finset K := insert z (values r).toFinset
  have card : bad.card=k+2 := by
    change (insert z (values r).toFinset).card = k+2
    rw [Finset.card_insert_of_notMem (by simpa only [List.mem_toFinset] using hz),
      List.toFinset_card_of_nodup (values_nodup r)]
    simp [values]
  have eq : Fiber r ≃ {y : K // y ∉ bad} := Equiv.subtypeEquivRight fun y => by
    simp only [bad,Finset.mem_insert,List.mem_toFinset,not_or]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨(property y h).mp h',h⟩
    · rintro ⟨h',h⟩
      exact ⟨h,(property y h).mpr h'⟩
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  simp only [Fintype.card_coe,card]

theorem total (k : ℕ) (K : Type) [Field K] [Finite K] (hn : ¬IsPrimePow (k+1)) :
    (Nat.card (Σ r : Row k K, Fiber r) : ℤ) = (polynomial k).eval (Nat.card K : ℤ) := by
  classical
  let := Fintype.ofFinite K
  let (r : Row k K) : Fintype (Fiber r) := Fintype.ofFinite _
  let q := Fintype.card K
  have pos : 1 ≤ q := Fintype.card_pos
  have ne : q ≠ k+1 := fun eq => hn (eq ▸ FiniteField.isPrimePow_card K)
  have sizes : ∀ r : Row k K, Fintype.card (Fiber r) = q-(k+2) := by
    intro r
    simpa only [Nat.card_eq_fintype_card] using fiberCard r hn
  have base : Fintype.card (Row k K) = (q-1).descFactorial k := by
    simpa only [Nat.card_eq_fintype_card] using baseCard k K
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,sizes,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,base,polynomial,eval_mul,eval_comp,eval_sub,eval_X,eval_one,eval_C]
  change (((q-1).descFactorial k * (q-(k+2)) : ℕ) : ℤ) =
    (descPochhammer ℤ k).eval ((q : ℤ)-1) * ((q : ℤ)-((k : ℤ)+2))
  rw [← show ((q-1 : ℕ) : ℤ) = (q : ℤ)-1 by rw [Nat.cast_sub pos]; rfl,descPochhammer_eval_eq_descFactorial,Nat.cast_mul]
  by_cases h : k+2 ≤ q
  · rw [Nat.cast_sub h]; push_cast; rfl
  · have small : q-1 < k := by omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr small]

end PointCountCard

namespace PointCountSolution
open PointCountConditions PointCountRows PointCountCard

private def asRow {k : ℕ} {K : Type} [Field K] (v : Option (Fin k) → K)
    (h : (row v).Nodup) : Row k K := by
  let properties := List.nodup_cons.mp h
  exact ⟨fun i => ⟨v (some i),fun eq => properties.1 (List.mem_ofFn.mpr ⟨i,eq⟩)⟩,
    fun i j eq => List.nodup_ofFn.mp properties.2 (congrArg Subtype.val eq)⟩

noncomputable def configurations (k : ℕ) (K : Type) [Field K] :
    {v : Option (Fin k) → K // (target k).holds v} ≃ Σ r : Row k K, Fiber r where
  toFun v := by
    let h := (target_iff v.val).mp v.property
    exact ⟨asRow v.val h.1,⟨v.val none,h.2⟩⟩
  invFun p := by
    let v : Option (Fin k) → K := fun i => i.elim p.2.val (fun j => (p.1 j).val)
    exact ⟨v,(target_iff v).mpr ⟨values_nodup p.1,p.2.property⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i <;> rfl
  right_inv p := by
    rcases p with ⟨r,y⟩
    rfl

theorem solve (n : ℕ) (positive : 0 < n) (hn : ¬IsPrimePow n) :
    ∃ P : Polynomial ℤ, OMA.S_mo_377377.Realizable P ∧ P.eval (n : ℤ) < 0 := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨sep,fin,qc⟩ := PointCountLocus.finiteType (target k)
    refine ⟨polynomial k,⟨(target k).locus.toScheme,sep,fin,qc,?_⟩,?_⟩
    · intro K _ _
      let eq := (PointCountLocus.points (target k) K).trans (configurations k K)
      exact ⟨Finite.of_injective _ eq.injective,by rw [Nat.card_congr eq]; exact total k K hn⟩
    · simpa only [Nat.cast_succ] using negative k

end PointCountSolution

theorem OMA.solution : type_of% @OMA.S_mo_377377.main := PointCountSolution.solve
