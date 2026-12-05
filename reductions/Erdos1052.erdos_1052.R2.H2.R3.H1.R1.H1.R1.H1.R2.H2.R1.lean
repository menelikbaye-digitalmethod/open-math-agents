import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

/-! # Disjoint Mersenne leaves below Fermat forks

Each prime child of the first squarefree composite half has its own terminal
Mersenne prime. This holds after discarding uniformly many roots whose trees
meet an odd prime at most max(29,c) in some shift. The count of leaves in
each surviving tree thus dominates the full number of prime factors of the
fork. We separate semiprime halves and halves with at least three primes.

The shift budget and root-uniqueness argument are adapted from our earlier
Erdős 1052 seed-tree work on #41943. The finite exceptional-parent estimate
and the half chain are from @sepivip's parent reduction #46628, using
@Mapika's #45012. Graham's 1989 squarefree-odd-part proof established
the original connection between simple seed chains and Mersenne primes.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2 (exceptional_parents half_support)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times odd_balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1 (fermat_dvd_seed)

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧ (2^(k+1)*m+1).primeFactors.card = 2 ∧ (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧ (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧ 3 ≤ (2^(k+1)*m+1).primeFactors.card ∧ (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧ (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card)).card ≤ K


/-- The full identity, before assuming that the simple prime divides the seed. -/
theorem source_budget {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (2^a+1).factorization s + K.factorization s + (∑ p ∈ S,(1+p).factorization s) = 1 := by
  have h2 : ¬ s ∣ 2 := fun h => (hpr s hs).2
    (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
  have hbase : ¬ s ∣ 2*(2^a*c) := fun h => ((hpr s hs).1.dvd_mul.mp h).elim h2 (hpr s hs).2
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hsucc : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have one : (∏ p ∈ S,p).factorization s = 1 := by
    rw [Nat.factorization_prod (fun p hp => (hpr p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp => by rw [(hpr p hp).1.factorization, Finsupp.single_apply])]
    simp [hs]
  have v := congrArg (fun n : ℕ => n.factorization s) bal
  change ((2^a+1)*K*(∏ p ∈ S, (1+p))).factorization s =
    (2*(2^a*c)*(∏ p ∈ S,p)).factorization s at v
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hK) hsucc,
    Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
    Nat.factorization_mul (by positivity : (2^a+1:ℕ)≠0) hK] at v
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hbase, one, zero_add,
    Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] using v

/-- A simple seed prime occurs once in the seed and never in a shift or the core factor. -/
theorem seed_source_exclusive {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : s ∣ 2^a+1) :
    (2^a+1).factorization s = 1 ∧ ¬ s ∣ K ∧ ∀ p ∈ S, ¬ s ∣ 1+p := by
  have v := source_budget ha hc hK hs hpr bal
  have hp := (hpr s hs).1
  have pos := hp.factorization_pos_of_dvd (by positivity) hd
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have := hp.factorization_pos_of_dvd hK h
    omega
  · intro p hps h
    have low := single_le_sum (f:=fun q : ℕ => (1+q).factorization s) (fun _ _ => Nat.zero_le _) hps
    have pos' := hp.factorization_pos_of_dvd (by omega : 1+p≠0) h
    omega

/-- A simple vertex with a shift predecessor has only one such predecessor. -/
theorem source_parent_unique {s p q : ℕ} {S : Finset ℕ}
    (hB : (∑ t ∈ S,(1+t).factorization s) ≤ 1) (hs : s.Prime)
    (hp : p ∈ S) (hq : q ∈ S) (hdp : s ∣ 1+p) (hdq : s ∣ 1+q) : p=q := by
  by_contra h
  have sub : ({p,q} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have cost := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization s)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair h] at cost
  have cp := hs.factorization_pos_of_dvd (by omega : 1+p≠0) hdp
  have cq := hs.factorization_pos_of_dvd (by omega : 1+q≠0) hdq
  omega


/-- Paths starting at vertices with no incoming edge have disjoint endpoints
unless they start at the same vertex. No finiteness or acyclicity is needed. -/
theorem root_unique_of_reach {V : Type*} {E : V → V → Prop}
    (pred : ∀ {p q v}, E p v → E q v → p = q) {x y z : V}
    (hx : ∀ p, ¬ E p x) (hy : ∀ p, ¬ E p y)
    (left : Relation.ReflTransGen E x z) (right : Relation.ReflTransGen E y z) : x = y := by
  induction left with
  | refl =>
    rcases right.cases_tail with h | ⟨p, _, edge⟩
    · exact h
    · exact (hx p edge).elim
  | @tail p v _ edge ih =>
    rcases right.cases_tail with rfl | ⟨q, reach, edge'⟩
    · exact (hy p edge).elim
    · obtain rfl := pred edge edge'
      exact ih reach


/-- In a descending forest no two children of the same vertex meet again. -/
theorem sibling_unique {S : Finset ℕ} {v x y z : ℕ} (hv : v∈S)
    (unique : ∀ s∈S, ∀ p∈S, ∀ q∈S, s∣1+p → s∣1+q → p=q)
    (hx : x∈S ∧ x<v ∧ x∣1+v) (hy : y∈S ∧ y<v ∧ y∣1+v)
    (px : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) x z) (py : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) y z) : x=y := by
  let R (p q : ℕ) := p∈S ∧ p<v ∧ q∈S ∧ q<p ∧ q∣1+p
  have lift {w t : ℕ} (hw : w∈S) (lt : w<v) (path : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) w t) :
      Relation.ReflTransGen R w t ∧ t∈S ∧ t<v := by
    induction path with
    | refl => exact ⟨.refl,hw,lt⟩
    | tail _ edge ih =>
      exact ⟨ih.1.tail ⟨ih.2.1,ih.2.2,edge⟩,edge.1,edge.2.1.trans ih.2.2⟩
  have no {w : ℕ} (hw : w∈S ∧ w<v ∧ w∣1+v) (p : ℕ) (h : R p w) : False :=
    h.2.1.ne (unique w hw.1 p h.1 v hv h.2.2.2.2 hw.2.2)
  exact root_unique_of_reach
    (fun {p q w} (h : R p w) (j : R q w) =>
      unique w h.2.2.1 p h.1 q j.1 h.2.2.2.2 j.2.2.2.2)
    (no hx) (no hy) (lift hx.1 hx.2.1 px).1 (lift hy.1 hy.2.1 py).1

theorem leaf_below {S : Finset ℕ} {r : ℕ} (props : ∀ p∈S, p.Prime ∧ p≠2)
    (closed : ∀ p∈S, (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) r p → ∀ t ∈ (ordCompl[2] (1+p)).primeFactors, t∈S)
    (p : ℕ) (hp : p∈S) (path : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) r p) :
    ∃ l∈S, (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) p l ∧ ordCompl[2] (1+l) = 1 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases leaf : ordCompl[2] (1+p)=1
    · exact ⟨p,hp,.refl,leaf⟩
    let d := ordCompl[2] (1+p)
    let q := d.minFac
    have prime : q.Prime := Nat.minFac_prime leaf
    have dq : q∣d := Nat.minFac_dvd _
    have mem : q∈d.primeFactors := Nat.mem_primeFactors.mpr
      ⟨prime,dq,(Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'⟩
    have qs := closed p hp path q mem
    have div : q∣1+p := dq.trans (Nat.ordCompl_dvd _ _)
    have le := Nat.le_of_dvd (by omega : 0<1+p) div
    have qo := Nat.odd_iff.mp (prime.odd_of_ne_two (props q qs).2)
    have po := Nat.odd_iff.mp ((props p hp).1.odd_of_ne_two (props p hp).2)
    have ne : q≠p := fun eq =>
      prime.not_dvd_one ((Nat.dvd_add_iff_left (show q ∣ p by rw [eq])).mpr div)
    have lt : q<p := by omega
    have edge : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) p q := .single ⟨qs,lt,div⟩
    obtain ⟨l,hl,reach,endpt⟩ := ih q lt qs (path.trans edge)
    exact ⟨l,hl,edge.trans reach,endpt⟩

theorem leaf_capacity {S C : Finset ℕ} {root v : ℕ} (hv : v∈S) (path : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) root v)
    (props : ∀ p∈S, p.Prime ∧ p≠2)
    (unique : ∀ s∈S, ∀ p∈S, ∀ q∈S, s∣1+p → s∣1+q → p=q)
    (closed : ∀ p∈S, (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) root p → ∀ t ∈ (ordCompl[2] (1+p)).primeFactors, t∈S)
    (kids : ∀ x∈C, x∈S ∧ x<v ∧ x∣1+v) :
    C.card ≤ (S.filter (fun l => (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) root l ∧ ordCompl[2] (1+l)=1)).card := by
  have ex (x) (hx : x∈C) := leaf_below props closed x (kids x hx).1
    (path.tail (kids x hx))
  let f (x : ℕ) := if h : x∈C then (ex x h).choose else 0
  apply card_le_card_of_injOn f
  · intro x hx
    change x ∈ C at hx
    rw [show f x = (ex x hx).choose by simp only [f,dif_pos hx]]
    obtain ⟨hs,reach,endpt⟩ := (ex x hx).choose_spec
    exact mem_filter.mpr ⟨hs,(path.tail (kids x hx)).trans reach,endpt⟩
  · intro x hx y hy eq
    change x ∈ C at hx
    change y ∈ C at hy
    have he : (ex x hx).choose = (ex y hy).choose := by
      simpa only [f,dif_pos hx,dif_pos hy] using eq
    exact sibling_unique hv unique (kids x hx) (kids y hy)
      (ex x hx).choose_spec.2.1 (he ▸ (ex y hy).choose_spec.2.1)

theorem chain_reach {S : Finset ℕ} {m k : ℕ} (hm : 0 < m) (hk : k < 28)
    (chain : ∀ j, k<j → j≤28 → 2^(j+1)*m+1∈S) :
    (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) (2^29*m+1) (2^(k+2)*m+1) := by
  have down (j : ℕ) (hj : k+1≤j) (ht : j≤28) :
      (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) (2^(j+1)*m+1) (2^(k+2)*m+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact .refl
    | succ j hj ih =>
      have pos : 0 < 2^(j+1)*m := by positivity
      have step : 2^(j+1+1)*m+1 = 2*(2^(j+1)*m)+1 := by rw [pow_succ]; ring
      have edge : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) (2^(j+1+1)*m+1) (2^(j+1)*m+1) := by
        apply Relation.ReflTransGen.single
        refine ⟨chain j (by omega) (by omega),by omega,⟨2,by omega⟩⟩
      exact edge.trans (ih (by omega))
  exact down 28 (by omega) (by decide)
/-- Count the seed trees that encounter a specified finite set. -/
theorem roots_meeting {S R B : Finset ℕ} (sub : R⊆S)
    (unique : ∀ s∈S, ∀ p∈S, ∀ q∈S, s∣1+p → s∣1+q → p=q)
    (root : ∀ r∈R, ∀ p∈S, ¬ r∣1+p)
    (hit : ∀ r∈R, ∃ t∈B, (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) r t) : R.card ≤ B.card := by
  let E (p q : ℕ) := p∈S ∧ q∈S ∧ q<p ∧ q∣1+p
  have lift {r t : ℕ} (hr : r∈S) (path : (Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)) r t) :
      Relation.ReflTransGen E r t ∧ t∈S := by
    induction path with
    | refl => exact ⟨.refl,hr⟩
    | tail _ edge ih => exact ⟨ih.1.tail ⟨ih.2,edge⟩,edge.1⟩
  let f (r : ℕ) := if h : r∈R then (hit r h).choose else 0
  apply card_le_card_of_injOn f
  · intro r hr
    change r∈R at hr
    change f r ∈ B
    simpa only [f,dif_pos hr] using (hit r hr).choose_spec.1
  · intro x hx y hy eq
    change x∈R at hx
    change y∈R at hy
    have he : (hit x hx).choose = (hit y hy).choose := by
      simpa only [f,dif_pos hx,dif_pos hy] using eq
    exact root_unique_of_reach
      (fun {p q t} (h : E p t) (j : E q t) =>
        unique t h.2.1 p h.1 q j.1 h.2.2.2 j.2.2.2)
      (fun p (e : E p x) => root x hx p e.1 e.2.2.2)
      (fun p (e : E p y) => root y hy p e.1 e.2.2.2)
      (lift (sub hx) (hit x hx).choose_spec.2).1
      (he ▸ (lift (sub hy) (hit y hy).choose_spec.2).1)

theorem two_children {h : ℕ} (gt : 1 < h) (sf : Squarefree h) (composite : ¬h.Prime) :
    2 ≤ h.primeFactors.card := by
  have p := h.minFac_prime gt.ne'
  have mem : h.minFac∈h.primeFactors := Nat.mem_primeFactors.mpr ⟨p,h.minFac_dvd,by omega⟩
  by_contra! small
  have eq : h.primeFactors = {h.minFac} :=
    Finset.Subset.antisymm (fun i hi => mem_singleton.mpr (card_le_one_iff.mp (by omega) hi mem))
      (singleton_subset_iff.mpr mem)
  have F := Nat.prod_primeFactors_of_squarefree sf
  rw [eq, prod_singleton] at F
  exact composite (F ▸ p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2.H2 := by
  classical
  intro binary many c hc hpower
  obtain ⟨M1,K1,bound1⟩ := binary c hc hpower
  obtain ⟨M2,K2,bound2⟩ := many c hc hpower
  let M := max M1 M2
  let L := max 29 c
  let budget := ∑ p ∈ range (L+1), (c.factorization p+1)
  refine ⟨M,budget+(K1+K2),?_⟩
  intro a S
  dsimp only
  intro ha ht size box hp bal
  specialize bound1 a S ha ht size box hp bal
  specialize bound2 a S ha ht size box hp bal
  let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
  let R := S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1))
  let R1 := S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M1) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M1 < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧ (2^(k+1)*m+1).primeFactors.card = 2 ∧ (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧ (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card)
  let R2 := S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M2) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M2 < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧ 3 ≤ (2^(k+1)*m+1).primeFactors.card ∧ (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧ (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card)
  change R1.card≤K1 at bound1
  change R2.card≤K2 at bound2
  change R.card≤budget+(K1+K2)
  have ha' : 0<a := by omega
  have prime (p) (h : p∈S) := (hp p h).1
  have odd (p) (h : p∈S) : p≠2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha'.ne') c)
  have props (p) (h : p∈S) := And.intro (prime p h) (odd p h)
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hK : K ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have ledger := odd_balance_eq ha' hc props bal
  change (2^a+1)*ordCompl[2] K*(∏ p∈S,d p) = c*∏ p∈S,p at ledger
  have dv : (∏ p∈S,d p) ∣ c*∏ p∈S,p := ledger ▸ dvd_mul_left _ _
  obtain ⟨B,hB,avoid⟩ := exceptional_parents L hc.pos.ne' prime
    (fun p (_ : p∈S) => (Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne') dv
  rw [sigma_power_two_times ha' hc] at bal
  have simple := fun {p : ℕ} (h : p∈S) => source_budget ha' hc.pos.ne' hK h hp bal
  have unique (s) (hs : s∈S) (p) (hp : p∈S) (q) (hq : q∈S) (dp : s∣1+p) (dq : s∣1+q) : p=q := by
    have b := simple hs
    exact source_parent_unique (by omega) (prime s hs) hp hq dp dq
  let E := R.filter (fun q => ∃ t∈B, reach q t)
  have bad : E.card ≤ B.card := by
    apply roots_meeting (filter_subset .. |>.trans (filter_subset ..)) unique
    · intro r hr p ps
      have rR := (mem_filter.mp hr).1
      have sub := mem_filter.mp rR
      exact (seed_source_exclusive ha' hc.pos.ne' hK sub.1 hp bal
        (sub.2.1.trans (fermat_dvd_seed ha'))).2.2 p ps
    · exact fun _ h => (mem_filter.mp h).2
  have incl : R ⊆ E ∪ (R1 ∪ R2) := by
    intro q qR
    by_cases ex : q∈E
    · exact mem_union_left _ ex
    apply mem_union_right
    obtain ⟨qs,qf,m,qm,hm,k,hk,chain,comp,sf,parts⟩ := mem_filter.mp qR
    have cle (t) (ts : t∈S) (pt : reach q t) (p) (pd : p∈(d t).primeFactors) : L<p := by
      apply avoid t ts _ p pd
      exact fun h => ex (mem_filter.mpr ⟨qR,t,h,pt⟩)
    have close (t) (ts : t∈S) (pt : reach q t) (p) (pd : p∈(d t).primeFactors) : p∈S := by
      have sep : (2^a+1)*d t ∣ c*∏ p∈S,p := by
        rw [←ledger,mul_assoc]
        exact Nat.mul_dvd_mul_left _ ((dvd_prod_of_mem d ts).trans (dvd_mul_left _ _))
      exact (half_support hc.pos.ne' (Nat.succ_ne_zero _) (Nat.ordCompl_pos 2 (by omega)).ne'
        prime sep (fun s hs => ⟨le_max_right ..,cle t ts pt s hs⟩)).2 p pd |>.2.1
    let h := 2^(k+1)*m+1
    let v := 2^(k+2)*m+1
    have mpos : 0 < m := by omega
    have vS : v∈S := chain (k+1) (by omega) (by omega)
    have path : reach q v := qm ▸ chain_reach mpos hk chain
    have gt : 1 < h := by
      have pp := Nat.mul_pos (pow_pos (by decide : 0 < 2) (k+1)) mpos
      dsimp [h]
      omega
    have ar := two_children gt sf comp
    have kids (p) (ph : p∈h.primeFactors) : p∈S ∧ p<v ∧ p∣1+v := by
      have pd := Nat.dvd_of_mem_primeFactors ph
      have le := Nat.le_of_dvd (by omega : 0<h) pd
      have eq : 1+v = h*2 := by dsimp [h,v]; rw [pow_succ (2:ℕ) (k+1)]; ring
      exact ⟨(parts p ph).2.1,by omega,eq ▸ dvd_mul_of_dvd_left pd 2⟩
    have cap := leaf_capacity vS path props unique close kids
    have combine (N) (hN : N≤M) : max 29 (max c N) < m ∧
        (∀ p∈h.primeFactors, max c N<p ∧ p∈S ∧ ¬p∣2^a+1) :=
      ⟨(max_le_max_left 29 (max_le_max_left c hN)).trans_lt hm,
       fun p ph => ⟨(max_le_max_left c hN).trans_lt (parts p ph).1,(parts p ph).2⟩⟩
    by_cases two : h.primeFactors.card=2
    · have ⟨m1,s1⟩ := combine M1 (le_max_left ..)
      exact mem_union_left _ (mem_filter.mpr ⟨qs,qf,m,qm,m1,k,hk,chain,comp,sf,s1,two,cle,cap⟩)
    · have ⟨m2,s2⟩ := combine M2 (le_max_right ..)
      have three : 3 ≤ h.primeFactors.card := by omega
      exact mem_union_right _ (mem_filter.mpr ⟨qs,qf,m,qm,m2,k,hk,chain,comp,sf,s2,three,cle,cap⟩)
  exact (card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add (bad.trans hB) ((card_union_le ..).trans (Nat.add_le_add bound1 bound2))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1
