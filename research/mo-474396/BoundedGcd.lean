import OMAStatements.S_mo_474396

/-!
# Finiteness of primitive quartic integer points

This file gives a negative answer to MathOverflow question 474396,
including the author's variant in which the gcd is bounded by a fixed B.

Let h=ax+by and let d=gcd(x,y). At a solution h divides d⁴ F(-b,a);
the latter evaluation is nonzero because the two forms are relatively
prime. There are finitely many h-values. The zero level contains at most
the origin. On each other level t the coordinate w=-bx+ay distinguishes
the pairs. The integer polynomial g(w)=F(at-bw,bt+aw) has degree four,
is separable over the rationals, and takes the value k times an integer
square at every solution. The case k=0 is covered by the root bound.

Theorem 2.2 of A. Bérczes, J.-H. Evertse, and K. Győry, Effective results
for hyper- and superelliptic equations over number fields, bounds the
heights of solutions of g(w)=k v². Take the number field to be the
rationals and S to consist of the infinite place. This makes the set
of integer w finite. The final Lean theorem takes this published result
as the explicit argument IntegralQuarticFiniteness.

Question: https://mathoverflow.net/questions/474396
Finiteness theorem: https://arxiv.org/abs/1301.7168
-/

namespace PrimitiveQuartic
open MvPolynomial
open scoped BigOperators

theorem eval_scaled {ι R : Type*} [CommSemiring R] {F : MvPolynomial ι R}
    {n : ℕ} (hf : F.IsHomogeneous n) (l : R) (v : ι → R) :
    eval (fun i => l*v i) F = l^n * eval v F := by
  classical
  simp only [eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have deg := hf (mem_support_iff.mp hd)
  change Finsupp.weight (1 : ι → ℕ) d = n at deg
  simp only [Finsupp.weight_apply,Finsupp.sum,Pi.one_apply,mul_one,smul_eq_mul] at deg
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,deg]
  ring

theorem divisor_of_bezout {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hf : F.IsHomogeneous n)
    (a b x y d r s : ℤ) (bez : r*x+s*y=d)
    (solution : a*x+b*y ∣ eval ![x,y] F) : a*x+b*y ∣ d^n * eval ![-b,a] F := by
  classical
  let J : Ideal ℤ := Ideal.span {a*x+b*y}
  let q := Ideal.Quotient.mk J
  have zero (z : ℤ) : q z = 0 ↔ a*x+b*y ∣ z := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have hq := (zero _).mpr (dvd_refl _)
  let l := -r*b+s*a
  have e : q ∘ (fun i => d * ![-b,a] i) = q ∘ (fun i => l * ![x,y] i) := by
    funext i
    fin_cases i
    · change q (d*(-b)) = q (l*x)
      have h : l*x = d*(-b) + s*(a*x+b*y) := by dsimp [l]; linear_combination -b*bez
      rw [h,map_add,map_mul q s _,hq,mul_zero,add_zero]
    · change q (d*a) = q (l*y)
      have h : l*y = d*a-r*(a*x+b*y) := by dsimp [l]; linear_combination a*bez
      rw [h,map_sub,map_mul q r _,hq,mul_zero,sub_zero]
  rw [← eval_scaled hf d]
  apply (zero _).mp
  calc
    _ = eval (q ∘ (fun i => d * ![-b,a] i)) (map q F) := map_eval q _ F
    _ = q (eval (fun i => l * ![x,y] i) F) := by rw [e, map_eval]
    _ = 0 := by rw [eval_scaled hf,map_mul,(zero _).mpr solution,mul_zero]

theorem linear_divisor {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hf : F.IsHomogeneous n)
    (a b x y : ℤ) (primitive : IsCoprime x y)
    (solution : a*x+b*y ∣ eval ![x,y] F) : a*x+b*y ∣ eval ![-b,a] F := by
  obtain ⟨r,s,bez⟩ := primitive
  simpa using divisor_of_bezout hf a b x y 1 r s bez solution

/-- A bounded gcd puts all integer solutions on finitely many parallel lines
whenever the quartic does not vanish in their common direction. -/
theorem height_bound {F : MvPolynomial (Fin 2) ℤ} {n B : ℕ} (hf : F.IsHomogeneous n)
    (a b x y : ℤ) (bound : Int.gcd x y ≤ B) (direction : eval ![-b,a] F ≠ 0)
    (sol : a*x+b*y ∣ eval ![x,y] F) :
    (a*x+b*y).natAbs ≤ B^n*(eval ![-b,a] F).natAbs := by
  by_cases h : Int.gcd x y = 0
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp h
    simp
  have e : Int.gcdA x y*x + Int.gcdB x y*y = (Int.gcd x y:ℤ) := by
    simpa only [mul_comm] using (Int.gcd_eq_gcd_ab x y).symm
  have dv := divisor_of_bezout hf a b x y _ _ _ e sol
  have nz : ((Int.gcd x y : ℤ)^n * eval ![-b,a] F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h)) direction
  have le := Int.natAbs_le_of_dvd_ne_zero dv nz
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at le
  exact le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound _))

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

noncomputable abbrev lin (a b : ℤ) : MvPolynomial (Fin 2) ℤ := C a * X 0 + C b * X 1

theorem factor_of_zero {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hf : F.IsHomogeneous n)
    {a b : ℤ} (cop : IsCoprime a b) (vanish : eval ![-b,a] F = 0) : lin a b ∣ F := by
  classical
  let J : Ideal (MvPolynomial (Fin 2) ℤ) := Ideal.span {lin a b}
  let q := Ideal.Quotient.mk J
  let c := q.comp (C : ℤ →+* MvPolynomial (Fin 2) ℤ)
  let x : Fin 2 → _ := fun i => q (X i)
  have coeff : eval₂Hom c x = q := by
    apply MvPolynomial.ringHom_ext'
    · ext t; simp [c]
    · intro i; simp [x]
  have line : c a*x 0 + c b*x 1 = 0 := by
    have h : lin a b ∈ J := Ideal.subset_span (Set.mem_singleton _)
    simpa only [lin,map_add,map_mul,c,RingHom.comp_apply,x] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨u,v,bez⟩ := cop
  have bez' : c u*c a+c v*c b = 1 := by simpa using congrArg c bez
  let l := -(c v)*x 0 + c u*x 1
  have coords : x = fun i => l*(c ∘ ![-b,a]) i := by
    funext i
    fin_cases i
    · change x 0 = l*c (-b)
      rw [map_neg]
      dsimp only [l]
      linear_combination c u*line - x 0*bez'
    · change x 1 = l*c a
      dsimp only [l]
      linear_combination c v*line - x 1*bez'
  have h : q F = 0 := by
    calc
      q F = eval₂Hom c x F := congrArg (fun f : _ →+* _ => f F) coeff.symm
      _ = eval x (map c F) := eval₂_eq_eval_map _ _ _
      _ = l^n * eval (c ∘ ![-b,a]) (map c F) := by rw [coords,eval_scaled (hf.map c)]
      _ = 0 := by rw [← map_eval,vanish,map_zero,mul_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

theorem direction_ne_zero {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hf : F.IsHomogeneous n)
    (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (rel : IsRelPrime F (lin a b)) :
    eval ![-b,a] F ≠ 0 := by
  classical
  let d : ℤ := Int.gcd a b
  have pos : 0 < Int.gcd a b := by
    by_contra! h
    obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp (by omega : Int.gcd a b = 0)
    tauto
  obtain ⟨r,s,cop,ar,bs⟩ := Int.exists_gcd_one pos
  have hdir : ![-b,a] = fun i : Fin 2 => d * ![-s,r] i := by
    funext i
    fin_cases i
    · change -b = d*(-s)
      calc
        -b = -(s*d) := congrArg Neg.neg bs
        _ = _ := by ring
    · change a = d*r
      exact ar.trans (mul_comm _ _)
  intro vanish
  rw [hdir,eval_scaled hf] at vanish
  have dz : d ≠ 0 := by dsimp [d]; exact_mod_cast pos.ne'
  have fac := factor_of_zero hf (Int.isCoprime_iff_gcd_eq_one.mpr cop)
    ((mul_eq_zero.mp vanish).resolve_left (pow_ne_zero _ dz))
  have div : lin r s ∣ lin a b := by
    refine ⟨C d,?_⟩
    change C a*X 0+C b*X 1 = (C r*X 0+C s*X 1)*C d
    rw [show a=r*d from ar,show b=s*d from bs,map_mul,map_mul]
    ring
  have unit := rel fac div
  have image := unit.map (eval (fun _ => (0:ℤ)))
  simp [lin] at image

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

/-- Infinitely many solutions of bounded gcd would put infinitely many of the
same coordinate pairs on one fixed level of the linear form. -/
theorem infinite_slice {F : MvPolynomial (Fin 2) ℤ} {n B : ℕ} (hf : F.IsHomogeneous n)
    (a b k : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (rel : IsRelPrime F (lin a b))
    (S : Set (ℤ × ℤ)) (inf : S.Infinite) (bound : ∀ p ∈ S, Int.gcd p.1 p.2 ≤ B)
    (equation : ∀ p ∈ S, ∃ z : ℤ, eval ![p.1,p.2] F = k*(a*p.1+b*p.2)^2*z^2) :
    ∃ t : ℤ, {p ∈ S | a*p.1+b*p.2=t}.Infinite := by
  classical
  let h := fun p : ℤ × ℤ => a*p.1+b*p.2
  let L := B^n*(eval ![-b,a] F).natAbs
  have finite : (h '' S).Finite := by
    apply (Set.finite_Icc (-(L:ℤ)) (L:ℤ)).subset
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,hz⟩ := equation p hp
    have dvd : h p ∣ eval ![p.1,p.2] F := by
      refine ⟨k*h p*z^2,?_⟩
      rw [hz]
      dsimp [h]
      ring
    have le : (h p).natAbs ≤ L := height_bound hf a b p.1 p.2
      (bound p hp) (direction_ne_zero hf a b hn rel) dvd
    have abs : |h p| ≤ (L:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast le
    exact abs_le.mp abs
  by_contra! small
  apply inf
  apply (finite.biUnion (fun t _ => (show {p ∈ S | h p=t}.Finite from small t))).subset
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨h p,⟨p,hp,rfl⟩,hp,rfl⟩

/-- The zero level contributes at most the origin. -/
theorem infinite_nonzero_slice {F : MvPolynomial (Fin 2) ℤ} {n B : ℕ} (hf : F.IsHomogeneous n)
    (a b k : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (rel : IsRelPrime F (lin a b))
    (S : Set (ℤ × ℤ)) (inf : S.Infinite) (bound : ∀ p ∈ S, Int.gcd p.1 p.2 ≤ B)
    (equation : ∀ p ∈ S, ∃ z : ℤ, eval ![p.1,p.2] F = k*(a*p.1+b*p.2)^2*z^2) :
    ∃ t : ℤ, t ≠ 0 ∧ {p ∈ S | a*p.1+b*p.2=t}.Infinite := by
  obtain ⟨t,ht⟩ := infinite_slice hf a b k hn rel S inf bound equation
  refine ⟨t,?_,ht⟩
  rintro rfl
  apply ht
  apply (Set.finite_singleton ((0,0) : ℤ × ℤ)).subset
  rintro ⟨x,y⟩ ⟨hs,hxy⟩
  change a*x+b*y = 0 at hxy
  obtain ⟨z,hz⟩ := equation (x,y) hs
  change eval ![x,y] F = k*(a*x+b*y)^2*z^2 at hz
  rw [hxy] at hz
  have dv : a*x+b*y ∣ eval ![x,y] F := by simp [hxy,hz]
  have bez : Int.gcdA x y*x + Int.gcdB x y*y = (Int.gcd x y:ℤ) := by
    simpa only [mul_comm] using (Int.gcd_eq_gcd_ab x y).symm
  have h := divisor_of_bezout hf a b x y _ _ _ bez dv
  rw [hxy,zero_dvd_iff] at h
  have pow0 := (mul_eq_zero.mp h).resolve_right (direction_ne_zero hf a b hn rel)
  have gcd0 : Int.gcd x y = 0 := by exact_mod_cast (eq_zero_of_pow_eq_zero pow0)
  obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp gcd0
  rfl

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

noncomputable def slicePolynomial (F : MvPolynomial (Fin 2) ℤ) (a b t : ℤ) : Polynomial ℤ :=
  eval₂Hom Polynomial.C
    ![Polynomial.C (a*t) - Polynomial.C b * Polynomial.X,
      Polynomial.C (b*t) + Polynomial.C a * Polynomial.X] F

theorem slice_eval (F : MvPolynomial (Fin 2) ℤ) (a b t w : ℤ) :
    (slicePolynomial F a b t).eval w = eval ![a*t-b*w,b*t+a*w] F := by
  let q := Polynomial.evalRingHom w
  change q (eval₂Hom _ _ F) = _
  rw [map_eval₂Hom]
  have hc : q.comp Polynomial.C = RingHom.id ℤ := Subsingleton.elim _ _
  rw [hc]
  apply congrArg (fun f : Fin 2 → ℤ => eval f F)
  funext i
  fin_cases i <;> simp [q]

theorem univariate_slice {F : MvPolynomial (Fin 2) ℤ} (hf : F.IsHomogeneous 4)
    (a b k : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (rel : IsRelPrime F (lin a b))
    {B : ℕ} (S : Set (ℤ × ℤ)) (inf : S.Infinite)
    (bound : ∀ p ∈ S, Int.gcd p.1 p.2 ≤ B)
    (equation : ∀ p ∈ S, ∃ z : ℤ, eval ![p.1,p.2] F = k*(a*p.1+b*p.2)^2*z^2) :
    ∃ t : ℤ, t ≠ 0 ∧ {w : ℤ | ∃ v : ℤ, (slicePolynomial F a b t).eval w = k*v^2}.Infinite := by
  obtain ⟨t,tn,large⟩ := infinite_nonzero_slice hf a b k hn rel S inf bound equation
  let s := {p ∈ S | a*p.1+b*p.2=t}
  let w := fun p : ℤ × ℤ => -b*p.1+a*p.2
  let D := a^2+b^2
  have pos : 0 < D := by
    dsimp [D]
    rcases hn with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg a]
  have coords (p : ℤ × ℤ) (hp : p ∈ s) :
      a*t-b*w p=D*p.1 ∧ b*t+a*w p=D*p.2 := by
    rw [←hp.2]
    dsimp [w,D]
    constructor <;> ring
  have inject : Set.InjOn w s := by
    intro p hp r hr e
    obtain ⟨xp,yp⟩ := coords p hp
    obtain ⟨xr,yr⟩ := coords r hr
    rw [e] at xp yp
    exact Prod.ext (mul_left_cancel₀ pos.ne' (xp.symm.trans xr))
      (mul_left_cancel₀ pos.ne' (yp.symm.trans yr))
  refine ⟨t,tn,(large.image inject).mono ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨z,hz⟩ := equation p hp.1
  refine ⟨D^2*t*z,?_⟩
  rw [slice_eval]
  obtain ⟨hx,hy⟩ := coords p hp
  rw [hx,hy]
  have v : ![D*p.1,D*p.2] = fun i : Fin 2 => D * ![p.1,p.2] i := by
    funext i; fin_cases i <;> rfl
  rw [v,eval_scaled hf,hz,hp.2]
  ring

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

private theorem substitution_degree {F : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hf : F.IsHomogeneous n) (g : Fin 2 → Polynomial ℤ)
    (linear : ∀ i, (g i).natDegree ≤ 1) :
    (eval₂Hom Polynomial.C g F).natDegree ≤ n ∧
      (eval₂Hom Polynomial.C g F).coeff n = eval (fun i => (g i).coeff 1) F := by
  change F.IsWeightedHomogeneous 1 n at hf
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ih jh =>
    simp only [map_add, Polynomial.coeff_add, ih.2,jh.2]
    exact ⟨Polynomial.natDegree_add_le_of_degree_le ih.1 jh.1,True.intro⟩
  | monomial d r hd =>
    have es : d 0 + d 1 = n := by
      simpa only [Finsupp.weight_apply,Finsupp.sum_fintype d (fun _ c => c) (fun _ => rfl),
        Fin.sum_univ_two,Pi.one_apply,smul_eq_mul,mul_one] using hd
    have powdeg (i : Fin 2) : ((g i)^(d i)).natDegree ≤ d i := by
      exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (d i) (linear i))
    have top (i : Fin 2) : ((g i)^(d i)).coeff (d i) = ((g i).coeff 1)^(d i) := by
      simpa using Polynomial.coeff_pow_of_natDegree_le (m := d i) (linear i)
    simp only [coe_eval₂Hom,eval₂_monomial,eval_monomial,
      Finsupp.prod_fintype d (fun i e => g i ^ e) (fun _ => pow_zero _),
      Finsupp.prod_fintype d (fun i e => (g i).coeff 1 ^ e) (fun _ => pow_zero _),
      Fin.prod_univ_two,←es]
    constructor
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (powdeg 0) (powdeg 1)))
    · rw [Polynomial.coeff_C_mul,Polynomial.coeff_mul_add_eq_of_natDegree_le (powdeg 0) (powdeg 1),top,top]

theorem slice_degree {F : MvPolynomial (Fin 2) ℤ} (hf : F.IsHomogeneous 4)
    (a b t : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (rel : IsRelPrime F (lin a b)) :
    (slicePolynomial F a b t).natDegree = 4 := by
  let g : Fin 2 → Polynomial ℤ :=
    ![Polynomial.C (a*t) - Polynomial.C b * Polynomial.X,
      Polynomial.C (b*t) + Polynomial.C a * Polynomial.X]
  have linear (i : Fin 2) : (g i).natDegree ≤ 1 := by
    fin_cases i
    · change (Polynomial.C (a*t) - Polynomial.C b * Polynomial.X).natDegree ≤ 1
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · rw [Polynomial.natDegree_C]; decide
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
    · change (Polynomial.C (b*t) + Polynomial.C a * Polynomial.X).natDegree ≤ 1
      apply Polynomial.natDegree_add_le_of_degree_le
      · rw [Polynomial.natDegree_C]; decide
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
  have dirs : (fun i => (g i).coeff 1) = ![-b,a] := by
    funext i
    fin_cases i
    · change (Polynomial.C (a*t) - Polynomial.C b * Polynomial.X).coeff 1 = -b
      simp only [Polynomial.coeff_sub,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
      simp
    · change (Polynomial.C (b*t) + Polynomial.C a * Polynomial.X).coeff 1 = a
      simp only [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
      simp
  obtain ⟨bound,top⟩ := substitution_degree hf g linear
  rw [dirs] at top
  apply Polynomial.eq_natDegree_of_le_mem_support bound
  exact Polynomial.mem_support_iff.mpr (top.trans_ne (direction_ne_zero hf a b hn rel))

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

/-- Any infinite family from the question, including its bounded-gcd variant,
would give infinitely many integer arguments of a degree-four univariate
polynomial at which its value is k times a square, with k nonzero. -/
theorem necessary_quartic {F : MvPolynomial (Fin 2) ℤ} (hf : F.IsHomogeneous 4)
    (a b k : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (rel : IsRelPrime F (lin a b))
    {B : ℕ} (S : Set (ℤ × ℤ)) (inf : S.Infinite)
    (bound : ∀ p ∈ S, Int.gcd p.1 p.2 ≤ B)
    (equation : ∀ p ∈ S, ∃ z : ℤ, eval ![p.1,p.2] F = k*(a*p.1+b*p.2)^2*z^2) :
    k ≠ 0 ∧ ∃ t : ℤ, t ≠ 0 ∧ (slicePolynomial F a b t).natDegree = 4 ∧
      {w : ℤ | ∃ v : ℤ, (slicePolynomial F a b t).eval w = k*v^2}.Infinite := by
  classical
  obtain ⟨t,ht,h⟩ := univariate_slice hf a b k hn rel S inf bound equation
  have deg := slice_degree hf a b t hn rel
  refine ⟨?_,t,ht,deg,h⟩
  intro zero
  apply h
  let f := slicePolynomial F a b t
  have nonzero : f ≠ 0 := by
    intro eq
    change f.natDegree = 4 at deg
    simp [eq] at deg
  apply f.roots.toFinset.finite_toSet.subset
  rintro w ⟨v,hv⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots nonzero).mpr
  simpa [zero] using hv

end PrimitiveQuartic

namespace PrimitiveQuartic

theorem radical_localization {R T : Type*} [CommMonoidWithZero R] [CommMonoidWithZero T]
    {S : Submonoid R} (f : S.LocalizationMap T) {a : R} (rad : IsRadical a) :
    IsRadical (f a) := by
  apply (isRadical_iff_pow_one_lt 2 one_lt_two).mpr
  intro y hy
  obtain ⟨⟨x,s⟩,eq⟩ := f.surj y
  have h : f a ∣ f (x^2) := by
    rw [map_pow,←eq,mul_pow]
    exact hy.trans (dvd_mul_right _ _)
  obtain ⟨d,hd,div⟩ := f.map_dvd_map.mp h
  have larger : a ∣ (d*x)^2 := div.trans ⟨d,by simp only [pow_two]; ac_rfl⟩
  have dx := rad 2 (d*x) larger
  have fx := map_dvd f dx
  rw [map_mul,(f.map_units ⟨d,hd⟩).dvd_mul_left,←eq,(f.map_units s).dvd_mul_right] at fx
  exact fx

open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem squarefree_rat {ι : Type*} {F : MvPolynomial ι ℤ} (h : Squarefree F) :
    Squarefree (map (Int.castRingHom ℚ) F) := by
  let M := (nonZeroDivisors ℤ).map (C : ℤ →+* MvPolynomial ι ℤ)
  let f := IsLocalization.toLocalizationMap M (MvPolynomial ι ℚ)
  have hrad := radical_localization f h.isRadical
  apply IsRadical.squarefree _ hrad
  exact (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective).ne (by simpa using h.ne_zero)

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

noncomputable def blend {K : Type*} [Field K] (a b : K) : MvPolynomial (Fin 2) K :=
  C a * X 0 + C b * X 1

noncomputable def changeVars {K : Type*} [Field K] (a b c d : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![blend a b,blend c d]

private theorem change_blend {K : Type*} [Field K] (p q r s a b : K) :
    changeVars p q r s (blend a b) = blend (a*p+b*r) (a*q+b*s) := by
  simp [changeVars,blend,MvPolynomial.algebraMap_eq]
  ring

private theorem change_comp {K : Type*} [Field K] (a b c d p q r s : K)
    (h00 : a*p+b*r=1) (h01 : a*q+b*s=0) (h10 : c*p+d*r=0) (h11 : c*q+d*s=1) :
    (changeVars p q r s).comp (changeVars a b c d) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change changeVars p q r s (changeVars a b c d (X 0)) = X 0
    rw [show changeVars a b c d (X 0) = blend a b by simp [changeVars], change_blend,h00,h01]
    simp [blend]
  · change changeVars p q r s (changeVars a b c d (X 1)) = X 1
    rw [show changeVars a b c d (X 1) = blend c d by simp [changeVars], change_blend,h10,h11]
    simp [blend]

theorem squarefree_change {K : Type*} [Field K] {F : MvPolynomial (Fin 2) K}
    (hF : Squarefree F) (a b c d : K) (det : a*d-b*c ≠ 0) :
    Squarefree (changeVars a b c d F) := by
  let D := a*d-b*c
  have hD : D ≠ 0 := det
  let f := changeVars a b c d
  let g := changeVars (d/D) (-b/D) (-c/D) (a/D)
  have gf : g.comp f = AlgHom.id K _ := by
    apply change_comp <;> field_simp [hD] <;> dsimp only [D] <;> ring
  have fg : f.comp g = AlgHom.id K _ := by
    apply change_comp <;> field_simp [hD] <;> dsimp only [D] <;> ring
  intro z div
  have back := map_dvd g div
  change g (z*z) ∣ g (f F) at back
  rw [map_mul,show g (f F) = F from AlgHom.congr_fun gf F] at back
  have unit := (hF (g z) back).map f
  rwa [show f (g z) = z from AlgHom.congr_fun fg z] at unit

end PrimitiveQuartic

namespace PrimitiveQuartic

theorem squarefree_of_homogenize {K : Type*} [Field K] (g : Polynomial K)
    (hg : Squarefree (g.homogenize g.natDegree)) : Squarefree g := by
  intro z common
  have div := Polynomial.homogenize_dvd common
  have top : (z*z).natDegree = z.natDegree+z.natDegree := by
    rw [←pow_two,Polynomial.natDegree_pow,two_mul]
  rw [top,Polynomial.homogenize_mul z z le_rfl le_rfl] at div
  have unit := (hg _ div).map (MvPolynomial.aeval ![Polynomial.X,(1:Polynomial K)])
  simpa using unit

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

private theorem dehom_slice (F : MvPolynomial (Fin 2) ℤ) (a b t : ℤ) :
    aeval ![Polynomial.X,(1:Polynomial ℚ)]
        (changeVars (-(b:ℚ)) ((a:ℚ)*t) (a:ℚ) ((b:ℚ)*t)
          (map (Int.castRingHom ℚ) F)) =
      (slicePolynomial F a b t).map (Int.castRingHom ℚ) := by
  induction F using MvPolynomial.induction_on with
  | C z => simp [changeVars,slicePolynomial]
  | add p q hp hq => simpa only [slicePolynomial,map_add,Polynomial.map_add] using congrArg₂ (·+·) hp hq
  | mul_X p i hp =>
    simp only [slicePolynomial,map_mul,Polynomial.map_mul] at hp ⊢
    rw [hp]
    congr 1
    fin_cases i <;> simp [changeVars,blend,Polynomial.map_sub,Polynomial.map_add] <;> ring

theorem squarefree_slice {F : MvPolynomial (Fin 2) ℤ} (hf : F.IsHomogeneous 4)
    (sf : Squarefree F) (a b t : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (ht : t ≠ 0)
    (rel : IsRelPrime F (lin a b)) :
    Squarefree ((slicePolynomial F a b t).map (Int.castRingHom ℚ)) := by
  let L := changeVars (-(b:ℚ)) ((a:ℚ)*t) (a:ℚ) ((b:ℚ)*t)
  let Q := map (Int.castRingHom ℚ) F
  let g := (slicePolynomial F a b t).map (Int.castRingHom ℚ)
  have positive : 0 < (a:ℚ)^2+(b:ℚ)^2 := by
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero (show (a:ℚ)≠0 by exact_mod_cast h),sq_nonneg (b:ℚ)]
    · nlinarith [sq_pos_of_ne_zero (show (b:ℚ)≠0 by exact_mod_cast h),sq_nonneg (a:ℚ)]
  have det : -(b:ℚ)*((b:ℚ)*t) - ((a:ℚ)*t)*a ≠ 0 := by
    have prod := mul_ne_zero (show (t:ℚ)≠0 by exact_mod_cast ht) positive.ne'
    intro eq
    apply prod
    linarith only [eq]
  have good : Squarefree (L Q) := squarefree_change (squarefree_rat sf) _ _ _ _ det
  have linear (u v : ℚ) : (blend u v).IsHomogeneous 1 :=
    ((isHomogeneous_X ℚ (0 : Fin 2)).C_mul u).add ((isHomogeneous_X ℚ (1 : Fin 2)).C_mul v)
  have hom : (L Q).IsHomogeneous 4 := by
    apply IsHomogeneous.aeval (n:=1) (hf.map (Int.castRingHom ℚ))
    intro i; fin_cases i <;> apply linear
  have deg : g.natDegree = 4 := by
    rw [show g.natDegree = (slicePolynomial F a b t).natDegree from Polynomial.natDegree_map_eq_of_injective Int.cast_injective _]
    exact slice_degree hf a b t hn rel
  apply squarefree_of_homogenize
  change Squarefree (g.homogenize g.natDegree)
  rw [deg,Polynomial.homogenize_eq_of_isHomogeneous hom (dehom_slice F a b t)]
  exact good

end PrimitiveQuartic

namespace PrimitiveQuartic
open MvPolynomial

/-- The specialization of Bérczes–Evertse–Győry, Theorem 2.2, needed here.
Take the number field to be the rationals and use only its archimedean place.
Their bound on heights gives finiteness of the integer first coordinates. -/
def IntegralQuarticFiniteness : Prop :=
  ∀ (g : Polynomial ℤ) (k : ℤ), g.natDegree = 4 →
    (g.map (Int.castRingHom ℚ)).Separable → k ≠ 0 →
    {w : ℤ | ∃ v : ℤ, g.eval w = k*v^2}.Finite

theorem finite_bounded_gcd (finite : IntegralQuarticFiniteness)
    {F : MvPolynomial (Fin 2) ℤ} (hf : F.IsHomogeneous 4) (sf : Squarefree F)
    (a b k : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (rel : IsRelPrime F (lin a b)) (B : ℕ) :
    {p ∈ OMA.S_mo_474396.pairs F a b k | Int.gcd p.1 p.2 ≤ B}.Finite := by
  classical
  by_contra infinite
  obtain ⟨hk,t,ht,degree,many⟩ := necessary_quartic hf a b k hn rel _ infinite
    (fun p hp => hp.2) (fun p hp => hp.1)
  exact many (finite _ k degree (PerfectField.separable_iff_squarefree.mpr
    (squarefree_slice hf sf a b t hn ht rel)) hk)

theorem disproof_of_finiteness (finite : IntegralQuarticFiniteness) :
    ¬ (type_of% @OMA.S_mo_474396.main) := by
  rintro ⟨F,a,b,k,hf,_,sf,hn,rel,many⟩
  apply many
  exact (finite_bounded_gcd finite hf sf a b k hn rel 1).subset
    (fun _ hp => ⟨hp.1,hp.2.le⟩)

end PrimitiveQuartic
