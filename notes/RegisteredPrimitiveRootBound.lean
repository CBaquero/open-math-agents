import Mathlib
/-! For m registered primitive seed divisors, m(m+1) plus the binary valuation of the fixed prime-power product is at most the binary exponent a. -/
namespace LeafBudget
open Finset

def cost (p : ℕ) := (1+p).factorization 2

lemma leaf_pow {q : ℕ} (h : ordCompl[2] (1+q)=1) : 2^cost q=1+q := by
  have e := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  rw [h,mul_one] at e
  exact e

lemma leaf_prime {q : ℕ} (pq : q.Prime) (h : ordCompl[2] (1+q)=1) : (cost q).Prime := by
  apply Nat.Prime.of_mersenne
  have eq : mersenne (cost q)=q := by unfold mersenne; rw [leaf_pow h]; omega
  simpa only [eq] using pq

lemma root_not_leaf {a q : ℕ} (a5 : 5≤a) (pr : q.Prime) (ord : orderOf (2 : ZMod q)=2*a)
    (leaf : ordCompl[2] (1+q)=1) : False := by
  let k := cost q
  have kp : k.Prime := leaf_prime pr leaf
  have h := congrArg (fun x : ℕ => (x : ZMod q)) (leaf_pow leaf)
  push_cast at h
  simp only [ZMod.natCast_self,add_zero] at h
  have dvd : 2*a ∣ k := ord ▸ orderOf_dvd_of_pow_eq_one h
  have two : 2∣k := (dvd_mul_right 2 a).trans dvd
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two kp).mp two
  have := Nat.le_of_dvd kp.pos dvd
  omega

lemma sum_odds {T : Finset ℕ} {l : ℕ} (lo : Odd l)
    (hp : ∀ p ∈ T, Odd p ∧ l≤p) :
    T.card*(l+T.card) ≤ (∑ p ∈ T,p)+T.card := by
  induction T using Finset.induction_on_min generalizing l with
  | empty => simp
  | insert p T lt ih =>
    obtain ⟨op,le⟩ := hp p (Finset.mem_insert_self ..)
    have ll : Odd (l+2) := by obtain ⟨u,hu⟩ := lo; exact ⟨u+1,by omega⟩
    have tail := ih ll (fun q hq => by
      obtain ⟨oq,lq⟩ := hp q (Finset.mem_insert_of_mem hq)
      refine ⟨oq,?_⟩
      have := lt q hq
      obtain ⟨u,hu⟩ := op
      obtain ⟨v,hv⟩ := oq
      omega)
    have np : p∉T := fun h => (lt_irrefl p) (lt p h)
    rw [Finset.card_insert_of_notMem np,Finset.sum_insert np]
    nlinarith only [tail,le]

lemma sum_primes {T : Finset ℕ} (ne : T.Nonempty) (hp : ∀ p ∈ T,p.Prime) :
    T.card^2+1 ≤ ∑ p ∈ T,p := by
  have n := Finset.card_pos.mpr ne
  by_cases two : 2∈T
  · let U := T.erase 2
    have odds := sum_odds (T:=U) (by decide : Odd 3) (fun p m => by
      have pp := hp p (Finset.mem_of_mem_erase m)
      have hne := Finset.ne_of_mem_erase m
      exact ⟨pp.odd_of_ne_two hne,by have := pp.two_le; omega⟩)
    have count : U.card+1=T.card := Finset.card_erase_add_one two
    rw [←Finset.add_sum_erase T (fun k => k) two]
    change T.card^2+1 ≤ 2+∑ p ∈ U,p
    rw [←count]
    nlinarith only [odds]
  · have odds := sum_odds (T:=T) (by decide : Odd 3) (fun p m => by
      have pp := hp p m
      have hne : p≠2 := fun e => two (e ▸ m)
      exact ⟨pp.odd_of_ne_two hne,by have := pp.two_le; omega⟩)
    nlinarith only [odds,n]

lemma ledger {u a c : ℕ} {S : Finset ℕ} (co : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p≠2)
    (E : u*(∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    u.factorization 2 + ∑ p ∈ S,cost p = a+1 := by
  have sp := Finset.prod_pos (s:=S) (f:=id) (fun p m => (hp p m).1.pos)
  have s0 : 0<∏ p ∈ S,p := sp
  have u0 : u≠0 := by
    intro z
    have pos : 0<(2*(2^a*c))*(∏ p ∈ S,p) := by have hh := co.pos; positivity
    rw [←E,z,zero_mul] at pos
    omega
  have cc : c.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro d; exact (Nat.not_even_iff_odd.mpr co) (even_iff_two_dvd.mpr d))
  have ps : (∏ p ∈ S,p).factorization 2=0 := by
    rw [Nat.factorization_prod_apply (fun p m => (hp p m).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p m
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => (hp p m).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p m).1).mp d).symm)
  have plus : 0<∏ p ∈ S,(1+p) := Finset.prod_pos fun p _ => by omega
  have f := congrArg (fun x : ℕ => x.factorization 2) E
  change (u*(∏ p ∈ S,(1+p))).factorization 2=((2*(2^a*c))*(∏ p ∈ S,p)).factorization 2 at f
  have cop := co.pos
  rw [Nat.factorization_mul u0 plus.ne',Finsupp.add_apply,Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (by positivity) s0.ne',Finsupp.add_apply,ps,
    Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) cop.ne',Finsupp.add_apply,cc,
    Nat.factorization_pow_self Nat.prime_two, Nat.Prime.factorization_self Nat.prime_two] at f
  simpa [cost,Nat.add_comm] using f


lemma registered {u a c : ℕ} {S R : Finset ℕ} {edge : ℕ → ℕ → Prop}
    (co : Odd c) (a5 : 5≤a) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (E : u*(∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p))
    (sub : R⊆S) (each : ∀ r ∈ R,orderOf (2:ZMod r)=2*a ∧
      ∃ q ∈ S,ordCompl[2] (1+q)=1 ∧ edge r q ∧ ∀ t ∈ S,edge t q → t≤r)
    (ne : R.Nonempty) :
    R.card*(R.card+1) + u.factorization 2 ≤ a := by
  classical
  let L := S.filter (fun p => ordCompl[2] (1+p)=1)
  have pick (r : ℕ) (h : r∈R) := (each r h).2
  choose f m lf acts largest using pick
  let get := fun r => if h : r∈R then f r h else 0
  have fn {r : ℕ} (h : r∈R) : get r=f r h := dif_pos h
  have incl : Set.MapsTo get (R:Set ℕ) L := by
    intro r h; rw [fn h]; exact Finset.mem_filter.mpr ⟨m r h,lf r h⟩
  have inj : Set.InjOn get (R:Set ℕ) := by
    intro r hr t ht he
    rw [fn hr,fn ht] at he
    exact le_antisymm (largest t ht r (sub hr) (he ▸ acts r hr))
      (largest r hr t (sub ht) (he.symm ▸ acts t ht))
  have cnt : R.card≤L.card := Finset.card_le_card_of_injOn get incl inj
  have dis : Disjoint R L := Finset.disjoint_left.mpr (by
    intro r mr ml
    exact root_not_leaf a5 (hp r (sub mr)).1 (each r mr).1 (Finset.mem_filter.mp ml).2)
  let K := L.image cost
  have ci : Set.InjOn cost (L:Set ℕ) := by
    intro p hp q hq eq
    have w := leaf_pow (Finset.mem_filter.mp hp).2
    rw [eq, leaf_pow (Finset.mem_filter.mp hq).2] at w
    omega
  have kcard : K.card=L.card := Finset.card_image_of_injOn ci
  have non : K.Nonempty := Finset.card_pos.mp (by have pos := Finset.card_pos.mpr ne; omega)
  have bill := sum_primes (T:=K) non (by
    intro k mk
    obtain ⟨p,mp,rfl⟩ := Finset.mem_image.mp mk
    exact leaf_prime (hp _ (Finset.mem_filter.mp mp).1).1 (Finset.mem_filter.mp mp).2)
  change K.card^2+1≤∑ x ∈ L.image cost,x at bill
  rw [Finset.sum_image ci, kcard] at bill
  have charge : R.card ≤ ∑ r ∈ R,cost r := by
    calc
      _ = ∑ r ∈ R,1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun r h => by
        apply Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega)
        rw [←even_iff_two_dvd,add_comm]
        exact ((hp r (sub h)).1.odd_of_ne_two (hp r (sub h)).2).add_one
  have inside : R∪L⊆S := Finset.union_subset sub (Finset.filter_subset _ _)
  have tot := Finset.sum_le_sum_of_subset_of_nonneg (f:=cost) inside (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union dis] at tot
  have eq := ledger co hp E
  have sq := Nat.pow_le_pow_left cnt 2
  nlinarith only [eq,bill,charge,tot,sq]

open scoped Classical


lemma quantitative :  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      let R := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
      R.Nonempty → R.card*(R.card+1)+u.factorization 2 ≤ a := by
  intro c hc _ a S
  dsimp only
  intro ha _ hi prime bal
  intro nonempty
  exact registered hc ha (fun p m => ⟨(prime p m).1,by have := (Finset.mem_Icc.mp (hi m)).1; omega⟩)
    bal (Finset.filter_subset _ _) (fun r h => ⟨(Finset.mem_filter.mp h).2.2.2.2.1,
      (Finset.mem_filter.mp h).2.2.2.2.2.2.2⟩) nonempty

end LeafBudget
