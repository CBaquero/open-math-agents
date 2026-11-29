import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! Additional compulsory simple divisors for the four possible three-prime kernels. -/


namespace TripleCutoffs

/- The finite covering test below is adapted from @mfmiami’s merged reduction 45081.
Its public coverage and abundance lemmas supply the mathematical bounds. -/
private def Supported (S : Finset ℕ) (u : ℕ) : Prop :=
  u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S

private def tailMass (S D : Finset ℕ) (N X : ℕ) : ℚ :=
  (N : ℚ)*(2/X) + 4*((D.card : ℚ)*(2/X) +
    (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)))

private def simple (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2).filter (fun r ↦ r ∉ S)
private def low (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ r ≤ X)
private def high (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ X < r)
private def budget (n : ℕ) (S : Finset ℕ) (X : ℕ) :=
  padicValNat 2 n + 1 - S.card - ∑ q ∈ low n S X, (q+1).factorization 2

theorem mem_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0) :
    q ∈ simple n S ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.Erdos1052Cutoff.mem_simple hn

theorem two_budget {n X : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) :
    S.card + ∑ q ∈ low n S X, (q+1).factorization 2 + (high n S X).card ≤ padicValNat 2 n+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.Erdos1052Cutoff.two_budget h hs

private def abundance (T : Finset ℕ) : ℚ := ∏ q ∈ T, (1+1/(q : ℚ))
private def boost (n : ℕ) (S : Finset ℕ) : ℚ :=
  (1+1/(2 : ℚ)^(padicValNat 2 n)) * ∏ r ∈ S, (1+1/(r : ℚ)^2)

/-- The actual low simple factors must attain the stated lower abundance thresholds. -/
private def Window (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    abundance (low n S X) ≤ 2 ∧
    (S.card + (∑ q ∈ low n S X, (q+1).factorization 2) + (high n S X).card ≤ padicValNat 2 n+1) ∧
    (∀ C D : Finset ℕ, low n S X ⊆ C → (∀ u ∈ D, Supported S u) →
      tailMass S D C.card X < 1 →
      2*(1-tailMass S D C.card X) ≤ boost n S * abundance (low n S X)) ∧
    (budget n S X < X →
      2*(1-(budget n S X : ℚ)/X) ≤ boost n S * abundance (low n S X))

theorem window_of_perfect {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (h2 : 2 ∣ n) : Window n S := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.Erdos1052Cutoff.window_of_perfect h hs h2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- All bounded products of the indicated prime powers. The first coordinate
is the prime and the second coordinate is its largest allowed exponent. -/
private def products (V : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (r,e) :: rest =>
    let smaller := products V rest
    (List.range (e+1)).flatMap fun k ↦
      (smaller.map (fun u ↦ r^k*u)).filter (fun t ↦ t ≤ V)

/-- Every positive bounded integer supported by the listed primes appears.
Repeating a base in the list only enlarges the set of generated products. -/
theorem products_complete (V : ℕ) (G : List (ℕ × ℕ)) {t : ℕ} (ht : 0 < t) (small : t ≤ V)
    (allowed : ∀ f : ℕ, f.Prime → f ∣ t → ∃ e, (f,e) ∈ G ∧ t.factorization f ≤ e) :
    t ∈ products V G := by
  induction G generalizing t with
  | nil =>
    by_cases he : t = 1
    · simp [he,products]
    · obtain ⟨_,im,_⟩ := allowed t.minFac (Nat.minFac_prime he) (Nat.minFac_dvd _)
      simp at im
  | cons head rest ih =>
    obtain ⟨r,e⟩ := head
    by_cases useHead : r.Prime ∧ r ∣ t ∧ t.factorization r ≤ e
    · obtain ⟨pr,dv,le⟩ := useHead
      let u := t / r^t.factorization r
      have up : 0 < u := Nat.ordCompl_pos r ht.ne'
      have du : u ∣ t := Nat.ordCompl_dvd _ _
      have recombine : r^t.factorization r * u = t := Nat.ordProj_mul_ordCompl_eq_self _ _
      have inside : u ∈ products V rest := by
        apply ih up ((Nat.le_of_dvd ht du).trans small)
        intro f pf fd
        have ne : f ≠ r := fun h ↦ by subst f; exact Nat.not_dvd_ordCompl pr ht.ne' fd
        obtain ⟨a,mem,cap⟩ := allowed f pf (fd.trans du)
        refine ⟨a,?_,(Nat.factorization_le_iff_dvd up.ne' ht.ne').mpr du f |>.trans cap⟩
        rcases List.mem_cons.mp mem with h | h
        · exact (ne (congrArg Prod.fst h)).elim
        · exact h
      apply List.mem_flatMap.mpr
      refine ⟨t.factorization r,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
      exact List.mem_map.mpr ⟨u,inside,recombine⟩
    · have inside : t ∈ products V rest := by
        apply ih ht small
        intro f pf fd
        obtain ⟨a,mem,cap⟩ := allowed f pf fd
        rcases List.mem_cons.mp mem with he | he
        · cases he
          exact (useHead ⟨pf,fd,cap⟩).elim
        · exact ⟨a,he,cap⟩
      apply List.mem_flatMap.mpr
      refine ⟨0,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
      exact List.mem_map.mpr ⟨t,inside,by simp⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def generators (s spent c : List ℕ) (h : ℕ) : List (ℕ × ℕ) :=
  ((2 :: s).map (fun r ↦ (r,h))) ++ ((c.filter (fun r ↦ r ∉ spent)).map (fun r ↦ (r,1)))

theorem closed_cover {P : Finset ℕ} {s spent c : List ℕ} {a K K' X h : ℕ}
    (height : X+1 < 2^(h+1))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ r : ℕ, r.Prime → r ∣ K → r ∈ s.toFinset)
    (E : (2^a+1)*K'*∏ q ∈ P,(q+1) = 2^(a+1)*K*∏ q ∈ P,q)
    (spentParent : ∀ r ∈ spent, ∃ m ∈ P, m ∈ c ∧ r ∣ m+1)
    (eligible : ℕ → Prop) (necessary : ∀ q ∈ P, q ≤ X → q ∉ c → eligible q)
    (closed : ∀ t ∈ products (X+1) (generators s spent c h),
      (t-1).Prime → eligible (t-1) → t-1 ∈ c) :
    ∀ q ∈ P, q ≤ X → q ∈ c := by
  obtain ⟨cl,_,uni,_,_,sq,_⟩ := facts hP hK E
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq small
    by_contra nc
    have pos : 0 < q+1 := by omega
    have member : q+1 ∈ products (X+1) (generators s spent c h) := by
      apply products_complete _ _ pos (by omega)
      intro r pr dv
      by_cases big : r = 2 ∨ r ∈ s
      · refine ⟨h,List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_cons.mpr big,rfl⟩),?_⟩
        by_contra! tooLarge
        have power : 2^(h+1) ≤ r^(q+1).factorization r := by
          calc
            2^(h+1) ≤ r^(h+1) := Nat.pow_le_pow_left pr.two_le _
            _ ≤ _ := Nat.pow_le_pow_right pr.pos tooLarge
        have le := Nat.le_of_dvd pos (Nat.ordProj_dvd (q+1) r)
        omega
      · push Not at big
        have ns : r ∉ s.toFinset := by simpa using big.2
        have rp := cl r pr big.1 ns q hq dv
        have twice := two_mul_le pr big.1 (hP q hq).1 (hP q hq).2 dv
        have rc := ih r (by have := pr.two_le; omega) rp (by have := pr.two_le; omega)
        have free : r ∉ spent := by
          intro used
          obtain ⟨m,hm,hmc,edge⟩ := spentParent r used
          exact nc (uni r pr big.1 ns q hq m hm dv edge ▸ hmc)
        refine ⟨1,List.mem_append_right _ (List.mem_map.mpr
          ⟨r,List.mem_filter.mpr ⟨rc,by simpa using free⟩,rfl⟩),?_⟩
        by_contra! large
        exact sq r pr big.1 ns q hq (by simpa only [pow_two] using
          (pr.pow_dvd_iff_le_factorization pos.ne').mpr (show 2 ≤ (q+1).factorization r from large))
    have answer := closed (q+1) member (by simpa using (hP q hq).1) (by simpa using necessary q hq small nc)
    exact nc (by simpa using answer)

private def core : List ℕ := [3,5,7,19,31,223,991,1783]
private def spent : List ℕ := [3,5,7,31,223]
private def support (p b : ℕ) := [p,b,67280421310721]
private def special (p b : ℕ) : Finset ℕ := {1,p,b}

private def wheel : ℕ := 47627803207274453619963653825415154198868504558788460306577031095690996304833866367853846554459837743042494582533182406897119126001431157676093742699129145211825537313906204004496951856874480902011541778167678448172335706365891574629246095092690412384818482374147632159071698831569502331749042841444805614514123485534720656630761789931262880928748635612684026600101676149174250561675478326645695928409486293774932426506138252092846319788855403795522097478498584726963004980878593001434507958074120208490719784192904561100600871187255774657425702183486710721464891585160294197787846590956039933993827485455477808046724102962858996216259571434141551832717031614623477118189968288374019119906300018606924708900172580225074366991513258360488732182849722778777906376311846616276205088366955473657367965910

theorem wheel_prime {q : ℕ} (hq : q.Prime) (low : 1899 ≤ q) : Nat.gcd q wheel = 1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.Erdos1052Cutoff.wheel_prime hq low

private def eligible (p b : ℕ) (once : Bool) (q : ℕ) : Bool :=
  1899 ≤ q && q % 3 == 1 && !(support p b).contains q &&
    (once || q != 7927) && q.gcd wheel == 1

private structure Trial where
  cutoff : ℕ
  height : ℕ
  pool : List ℕ

private structure Conditions (n p b : ℕ) (once : Bool) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  evenN : 2 ∣ n
  large : 64 ≤ padicValNat 2 n
  repeats : ∀ r, r ∈ (support p b).toFinset ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n
  coreIn : ∀ r ∈ core, r ∈ simple n (support p b).toFinset
  small : ∀ r ∈ simple n (support p b).toFinset, r < 1899 → r ∈ core
  modThree : ∀ r ∈ simple n (support p b).toFinset, 1899 ≤ r → r % 3 = 1
  flag : 7927 ∈ simple n (support p b).toFinset → once = true

private def upperBoost (p b : ℕ) : ℚ :=
  (1+1/(2 : ℚ)^64) * ∏ r ∈ (support p b).toFinset, (1+1/(r : ℚ)^2)

private def separated (p b : ℕ) (t : Trial) : Prop :=
  let d := tailMass (support p b).toFinset (special p b) t.pool.toFinset.card t.cutoff
  d < 1 ∧ upperBoost p b * abundance t.pool.toFinset < 2*(1-d)

private instance (p b : ℕ) (t : Trial) : Decidable (separated p b t) := by
  unfold separated
  infer_instance

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem coreFacts {q : ℕ} (hq : q ∈ core) : q.Prime ∧ q ≠ 2 ∧ q < 1899 := by
  simp only [core,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem outsideSmall {q p b : ℕ} (lt : q < 1899) (lo : 3151 ≤ p) (hb : b = 137089 ∨ b = 274177) :
    q ∉ ({p,b,67280421310721} : Finset ℕ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem threeRemainder {q : ℕ} (h1 : ¬ 3 ∣ q+1) (h0 : ¬ 3 ∣ q) : q % 3 = 1 := by omega

theorem actual_conditions {n p b : ℕ} {S : Finset ℕ} {flag : Bool} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (shape : S = {p,b,67280421310721})
    (lo : 3151 ≤ p) (fixed : b = 137089 ∨ b = 274177)
    (a64 : 64 ≤ padicValNat 2 n)
    (small : ∀ q, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q ∈ core)
    (anchor : ∀ q ∈ core, q ∣ n)
    (once : (7927 ∣ n ∧ ¬7927^2 ∣ n) → flag = true) :
    Conditions n p b flag := by
  have equal : S = (support p b).toFinset := by simpa [support] using shape
  have two : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have lowMem (q) (hq : q ∈ core) : q ∈ simple n S := by
    obtain ⟨pr,ne,lt⟩ := coreFacts hq
    exact (mem_simple h.2.ne').mpr ⟨pr,ne,anchor q hq,shape ▸ outsideSmall lt lo fixed⟩
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h hs two
  have pp : P = simple n S := Finset.ext fun q ↦ (pm q).trans (mem_simple h.2.ne').symm
  subst P
  obtain ⟨_,_,unique,_⟩ := facts hP hK E
  have threeP := lowMem 3 (by decide)
  have fiveP := lowMem 5 (by decide)
  have ns := ((mem_simple h.2.ne').mp threeP).2.2.2
  constructor
  · exact h
  · exact two
  · exact a64
  · simpa only [← equal] using hs
  · simpa only [← equal] using lowMem
  · rw [← equal]
    intro q hq qlo
    obtain ⟨pr,ne,dv,_⟩ := (mem_simple h.2.ne').mp hq
    exact (small q pr dv qlo).resolve_left ne
  · rw [← equal]
    intro q hq qlo
    have no3 : ¬3 ∣ q+1 := by
      intro dvd
      have e := unique 3 (by decide) (by decide) ns q hq 5 fiveP dvd (by decide)
      omega
    have no3q : ¬3 ∣ q := by
      intro dvd
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP q hq).1).mp dvd
      omega
    exact threeRemainder no3 no3q
  · rw [← equal]
    intro hq
    obtain ⟨prime,ne,dv,out⟩ := (mem_simple h.2.ne').mp hq
    exact once ⟨dv,fun sq ↦ out ((hs _).mpr ⟨prime,ne,sq⟩)⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def roots : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(31,991),(223,1783)]

private def restrictedCheck (p b : ℕ) (o : Bool) (edges : List (ℕ × ℕ)) (out : List ℕ) (t : Trial) : Bool :=
  2 ≤ t.cutoff && t.cutoff+1 < 2^(t.height+1) && core.all (fun q ↦ t.pool.contains q) &&
  edges.all (fun e ↦ t.pool.contains e.2 && (e.2+1) % e.1 == 0) &&
  (products (t.cutoff+1) (generators (support p b) (edges.map Prod.fst) t.pool t.height)).all
    (fun k ↦ !(eligible p b o (k-1)) || out.contains (k-1) || t.pool.contains (k-1))

theorem restricted_listed {n p b : ℕ} {o : Bool} (h : Conditions n p b o) (t : Trial)
    (edges : List (ℕ × ℕ)) (out : List ℕ)
    (known : ∀ e ∈ edges, e.2 ∈ simple n (support p b).toFinset)
    (banned : ∀ r ∈ out, r ∉ simple n (support p b).toFinset)
    (test : restrictedCheck p b o edges out t = true) :
    2 ≤ t.cutoff ∧ low n (support p b).toFinset t.cutoff ⊆ t.pool.toFinset := by
  simp only [restrictedCheck,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨x2,height⟩,base⟩,links⟩,check⟩ := test
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h.perfect h.repeats h.evenN
  have link : P = simple n (support p b).toFinset := Finset.ext fun q ↦ (pm q).trans (mem_simple h.perfect.2.ne').symm
  subst P
  have parents (r) (hr : r ∈ edges.map Prod.fst) : ∃ m ∈ simple n (support p b).toFinset, m ∈ t.pool ∧ r ∣ m+1 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hx := List.all_eq_true.mp links e he
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at hx
    exact ⟨e.2,known e he,hx.1,Nat.dvd_of_mod_eq_zero hx.2⟩
  let Ok := fun q ↦ eligible p b o q = true ∧ q ∉ out
  have necessary (q) (hq : q ∈ simple n (support p b).toFinset) (_ : q ≤ t.cutoff) (nc : q ∉ t.pool) : Ok q := by
    have lo : 1899 ≤ q := by
      by_contra! v
      exact nc (by simpa using List.all_eq_true.mp base q (h.small q hq v))
    have ns : q ∉ support p b := by simpa using ((mem_simple h.perfect.2.ne').mp hq).2.2.2
    have flag : o = true ∨ q ≠ 7927 := by by_cases eq : q = 7927; exact Or.inl (h.flag (eq ▸ hq)); exact Or.inr eq
    exact ⟨by simpa [eligible,lo,h.modThree q hq lo,ns,wheel_prime (hP q hq).1 lo] using flag,
      fun ho ↦ banned q ho hq⟩
  have closed (k) (hk : k ∈ products (t.cutoff+1) (generators (support p b) (edges.map Prod.fst) t.pool t.height))
      (_ : (k-1).Prime) (ok : Ok (k-1)) : k-1 ∈ t.pool := by
    have := List.all_eq_true.mp check k hk
    simpa [ok.1,ok.2] using this
  refine ⟨x2,fun r hr ↦ ?_⟩
  obtain ⟨rp,rX⟩ := Finset.mem_filter.mp hr
  exact List.mem_toFinset.mpr (closed_cover height hP hK E parents Ok necessary closed r rp rX)

theorem excluded_by_cover {n p b : ℕ} {once : Bool} (actual : Conditions n p b once) (t : Trial)
    (X2 : 2 ≤ t.cutoff) (cover : low n (support p b).toFinset t.cutoff ⊆ t.pool.toFinset)
    (sepTest : separated p b t) : False := by
  obtain ⟨hm,sep⟩ := sepTest
  let S := (support p b).toFinset
  have supported (r) (hr : r ∈ S) : Supported S r := by
    have prime := ((actual.repeats r).mp hr).1
    exact ⟨prime.ne_zero,fun d hd dv ↦ (Nat.prime_dvd_prime_iff_eq hd prime).mp dv ▸ hr⟩
  have dOk : ∀ d ∈ special p b, Supported S d := by
    intro d member
    simp only [special,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨by decide,fun r hr dv ↦ absurd (Nat.dvd_one.mp dv) hr.ne_one⟩
    · exact supported _ (by simp [S,support])
    · exact supported _ (by simp [S,support])
  have w := window_of_perfect actual.perfect actual.repeats actual.evenN t.cutoff X2
  have bound := w.2.2.1 t.pool.toFinset (special p b) cover dOk hm
  have cap : boost n S ≤ upperBoost p b := by
    have le : (2 : ℚ)^64 ≤ (2 : ℚ)^(padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) actual.large
    have f : (1+1/(2 : ℚ)^(padicValNat 2 n)) ≤ 1+1/(2 : ℚ)^64 := by linarith [one_div_le_one_div_of_le (by positivity) le]
    apply mul_le_mul_of_nonneg_right f
    exact Finset.prod_nonneg fun _ _ ↦ by positivity
  have full : abundance (low n S t.cutoff) ≤ abundance t.pool.toFinset := by
    apply Finset.prod_le_prod_of_subset_of_one_le cover
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have upper0 : 0 ≤ upperBoost p b := by
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg fun _ _ ↦ by positivity
  have low0 : 0 ≤ abundance (low n S t.cutoff) := Finset.prod_nonneg fun _ _ ↦ by positivity
  exact (not_lt_of_ge (bound.trans (mul_le_mul cap full low0 upper0))) sep

private def standardEdges := roots ++ [(991,7927)]

theorem true_exclusion {n p b : ℕ} (h : Conditions n p b true)
    (present : 7927 ∈ simple n (support p b).toFinset) (t : Trial)
    (extra : List (ℕ × ℕ)) (out : List ℕ)
    (known : ∀ e ∈ extra, e.2 ∈ simple n (support p b).toFinset)
    (banned : ∀ r ∈ out, r ∉ simple n (support p b).toFinset)
    (cert : restrictedCheck p b true (standardEdges ++ extra) out t = true ∧ separated p b t) : False := by
  have parents (e : ℕ × ℕ) (he : e ∈ standardEdges ++ extra) : e.2 ∈ simple n (support p b).toFinset := by
    rcases List.mem_append.mp he with hr | hx
    · simp only [standardEdges,roots,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals first | exact present | exact h.coreIn _ (by decide)
    · exact known e hx
  obtain ⟨x2,cover⟩ := restricted_listed h t (standardEdges ++ extra) out parents banned cert.1
  exact excluded_by_cover h t x2 cover cert.2



set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem force_3331 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatSet : ∀ r, r ∈ ({3331,274177,67280421310721} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2 ∣ n)
    (large : 64 ≤ padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q=2 ∨ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ))
    (anchor : ∀ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), q ∣ n)
    (known7927 : 7927 ∣ n) (known16381 : 16381 ∣ n) :
    ∀ q ∈ ([26647, 106591, 131071, 213181] : List ℕ), q ∣ n := by
  have actual := actual_conditions (flag:=true) hn repeatSet (p:=3331) (b:=274177) rfl (by decide) (Or.inr rfl)
    large small anchor (by simp)
  let S := ([3331,274177,67280421310721] : List ℕ).toFinset
  have m7927 := (mem_simple (S:=S) (q:=7927) hn.2.ne').mpr ⟨by norm_num,by decide,known7927,by decide⟩
  have m16381 := (mem_simple (S:=S) (q:=16381) hn.2.ne').mpr ⟨by norm_num,by decide,known16381,by decide⟩
  have d26647 : 26647 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨2000000,20,[3, 5, 7, 19, 31, 223, 991, 1783, 6661, 7927, 8191, 16381, 106591, 131071, 213181, 228223, 524287, 622477, 1048573, 1244953, 1705447]⟩ [(8191, 16381)] [26647]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=26647 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d106591 : 106591 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨10000000,23,[3, 5, 7, 19, 31, 223, 991, 1783, 6661, 7927, 8191, 16381, 26647, 131071, 228223, 524287, 622477, 1048573, 1244953, 3410431, 4049887, 4194271]⟩ [(8191, 16381)] [106591]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=106591 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d131071 : 131071 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨50000000,25,[3, 5, 7, 19, 31, 223, 991, 1783, 6661, 7927, 8191, 16381, 26647, 106591, 213181, 228223, 524287, 622477, 1048573, 1244953, 1705447, 3410431, 4049887, 4050457, 6821791, 16201831, 16777183, 17345023, 19278463, 27283447, 29212543, 32403661, 33548287, 39845887, 41674903, 44375581]⟩ [(8191, 16381)] [131071]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=131071 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d213181 : 213181 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨100000000,26,[3, 5, 7, 19, 31, 223, 991, 1783, 6661, 7927, 8191, 16381, 26647, 106591, 131071, 228223, 524287, 622477, 1048573, 1244953, 3410431, 4049887, 4050457, 4194271, 16201831, 16777183, 17345023, 19278463, 27283447, 29212543, 32403661, 33548287, 33554167, 39845887, 41674903, 44375581, 64798207, 67108351]⟩ [(8191, 16381)] [213181]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=213181 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> assumption

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem force_3391 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatSet : ∀ r, r ∈ ({3391,274177,67280421310721} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2 ∣ n)
    (large : 64 ≤ padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q=2 ∨ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ))
    (anchor : ∀ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), q ∣ n)
    (known7927 : 7927 ∣ n) (known16381 : 16381 ∣ n) :
    ∀ q ∈ ([27127, 128857, 131071, 216991, 228223, 257713] : List ℕ), q ∣ n := by
  have actual := actual_conditions (flag:=true) hn repeatSet (p:=3391) (b:=274177) rfl (by decide) (Or.inr rfl)
    large small anchor (by simp)
  let S := ([3391,274177,67280421310721] : List ℕ).toFinset
  have m7927 := (mem_simple (S:=S) (q:=7927) hn.2.ne').mpr ⟨by norm_num,by decide,known7927,by decide⟩
  have m16381 := (mem_simple (S:=S) (q:=16381) hn.2.ne').mpr ⟨by norm_num,by decide,known16381,by decide⟩
  have d27127 : 27127 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨5000000,22,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 7927, 8191, 16381, 128857, 131071, 216991, 228223, 257713, 433981, 524287, 622477, 1048573, 1244953, 1736191, 3471847, 4194271]⟩ [(8191, 16381)] [27127]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=27127 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d128857 : 128857 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨20000000,24,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 7927, 8191, 16381, 27127, 131071, 216991, 228223, 433981, 524287, 622477, 1048573, 1244953, 1736191, 3471847, 4123303, 4194271, 6943711, 13887421, 16777183, 17345023, 19278463]⟩ [(8191, 16381)] [128857]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=128857 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d131071 : 131071 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨50000000,25,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 7927, 8191, 16381, 27127, 128857, 216991, 228223, 257713, 433981, 524287, 622477, 1048573, 1244953, 1736191, 3471847, 4123303, 6943711, 9793093, 13887421, 16777183, 17345023, 19278463, 27774847, 29212543, 32986423, 32987263, 33548287, 39845887, 41674903]⟩ [(8191, 16381)] [131071]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=131071 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d216991 : 216991 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨50000000,25,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 7927, 8191, 16381, 27127, 128857, 131071, 228223, 257713, 524287, 622477, 1048573, 1244953, 1736191, 4123303, 4194271, 9793093, 16777183, 17345023, 19278463, 29212543, 32986423, 32987263, 33548287, 33554167, 39845887, 41674903]⟩ [(8191, 16381)] [216991]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=216991 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d228223 : 228223 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨50000000,25,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 7927, 8191, 16381, 27127, 128857, 131071, 216991, 257713, 433981, 524287, 1048573, 1736191, 3471847, 4194271, 6943711, 13887421, 16777183, 27774847, 32987263, 33548287, 33554167]⟩ [(8191, 16381), (6781, 216991), (19, 128857)] [228223]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact m16381
      · exact (mem_simple (S:=S) hn.2.ne').mpr ⟨by norm_num,by decide,d216991,by decide⟩
      · exact (mem_simple (S:=S) hn.2.ne').mpr ⟨by norm_num,by decide,d128857,by decide⟩
    · intro q hq hmem
      have eq : q=228223 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d257713 : 257713 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨100000000,26,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 7927, 8191, 16381, 27127, 128857, 131071, 216991, 228223, 433981, 524287, 1048573, 1736191, 3471847, 4194271, 6943711, 13887421, 16777183, 27774847, 29212543, 33548287, 33554167, 55549567, 67108351, 91991047]⟩ [(8191, 16381), (6781, 216991), (19, 128857)] [257713]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact m16381
      · exact (mem_simple (S:=S) hn.2.ne').mpr ⟨by norm_num,by decide,d216991,by decide⟩
      · exact (mem_simple (S:=S) hn.2.ne').mpr ⟨by norm_num,by decide,d128857,by decide⟩
    · intro q hq hmem
      have eq : q=257713 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem force_3709 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatSet : ∀ r, r ∈ ({3709,274177,67280421310721} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2 ∣ n)
    (large : 64 ≤ padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q=2 ∨ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ))
    (anchor : ∀ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), q ∣ n)
    (known7927 : 7927 ∣ n) (known16381 : 16381 ∣ n) :
    ∀ q ∈ ([29671, 59341] : List ℕ), q ∣ n := by
  have actual := actual_conditions (flag:=true) hn repeatSet (p:=3709) (b:=274177) rfl (by decide) (Or.inr rfl)
    large small anchor (by simp)
  let S := ([3709,274177,67280421310721] : List ℕ).toFinset
  have m7927 := (mem_simple (S:=S) (q:=7927) hn.2.ne').mpr ⟨by norm_num,by decide,known7927,by decide⟩
  have m16381 := (mem_simple (S:=S) (q:=16381) hn.2.ne').mpr ⟨by norm_num,by decide,known16381,by decide⟩
  have d29671 : 29671 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨2000000,20,[3, 5, 7, 19, 31, 223, 991, 1783, 7417, 7927, 8191, 16381, 118687, 131071, 228223, 237343, 237373, 474751, 524287, 622477, 1048573, 1127383, 1244953, 1898983]⟩ [(8191, 16381)] [29671]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=29671 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  have d59341 : 59341 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨10000000,23,[3, 5, 7, 19, 31, 223, 991, 1783, 7417, 7927, 8191, 16381, 29671, 118687, 131071, 228223, 237343, 237373, 474751, 524287, 622477, 949471, 1048573, 1127383, 1244953, 1898983, 4194271, 7596031, 9020173]⟩ [(8191, 16381)] [59341]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=59341 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl <;> assumption

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem force_3769 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatSet : ∀ r, r ∈ ({3769,274177,67280421310721} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2 ∣ n)
    (large : 64 ≤ padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q=2 ∨ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ))
    (anchor : ∀ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), q ∣ n)
    (known7927 : 7927 ∣ n) (known16381 : 16381 ∣ n) :
    ∀ q ∈ ([15073] : List ℕ), q ∣ n := by
  have actual := actual_conditions (flag:=true) hn repeatSet (p:=3769) (b:=274177) rfl (by decide) (Or.inr rfl)
    large small anchor (by simp)
  let S := ([3769,274177,67280421310721] : List ℕ).toFinset
  have m7927 := (mem_simple (S:=S) (q:=7927) hn.2.ne').mpr ⟨by norm_num,by decide,known7927,by decide⟩
  have m16381 := (mem_simple (S:=S) (q:=16381) hn.2.ne').mpr ⟨by norm_num,by decide,known16381,by decide⟩
  have d15073 : 15073 ∣ n := by
    by_contra absent
    apply true_exclusion actual m7927 ⟨2000000,20,[3, 5, 7, 19, 31, 223, 991, 1783, 7537, 7927, 8191, 16381, 120607, 131071, 228223, 241183, 524287, 622477, 1048573, 1145623, 1244953]⟩ [(8191, 16381)] [15073]
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      subst e
      exact m16381
    · intro q hq hmem
      have eq : q=15073 := by simpa using hq
      subst q
      exact absent ((mem_simple hn.2.ne').mp hmem).2.2.1
    · decide +kernel
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl <;> assumption

end TripleCutoffs
