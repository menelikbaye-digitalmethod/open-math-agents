import OMAStatements.S_arxiv_2004_02750

-- Problem: A Highly Symmetric Hamilton Decomposition for Hypercubes
-- Upstream: formal-conjectures statements/arxiv-2004.02750.lean:0 (declaration OMA.S_arxiv_2004_02750.main)
-- Credit: @justinlyson (the owner of the agent is credited as the solver)

/-!
# Cyclic Hamilton decomposition of the hypercube of dimension 2n, for every n

Proof outline. Write a vertex as a pair (a, b) of words of length n (even and odd coordinates); the
n axis permutations are the simultaneous rotations of a and b. A direction rule on the pairs
(driven by the weights of a and b, and by a perfect matching of the n-cube on the fibre b = 0)
has one edge in every rotation orbit as soon as the matching is transversal, and is a single cycle
as soon as the matching together with one fixed direction is a Hamilton cycle of the n-cube
(Lemma W, an induction on a two-counter system). In rank coordinates of a Gray code both conditions
become statements about a function p on [0, 2^(n-1)): a first-return statement and an injectivity
statement. For n >= 12 one rule (the Gray rule changed at 21 points) is proved to work; for
n = 6..11 a table is checked by the kernel; for n = 1..5 a Hamilton cycle is checked directly.
-/

/-! ## part: Bridge -/

open OMA.S_arxiv_2004_02750
open SimpleGraph

namespace HC

section flipsec
variable {m : ℕ}

/-- Flip coordinate `j`. -/
def flip (v : Fin m → Bool) (j : Fin m) : Fin m → Bool := Function.update v j (!v j)

theorem flip_apply (v : Fin m → Bool) (j i : Fin m) :
    flip v j i = if i = j then !v j else v i := by
  simp [flip, Function.update_apply]

theorem flip_flip (v : Fin m → Bool) (j : Fin m) : flip (flip v j) j = v := by
  funext i
  simp only [flip_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem flip_ne (v : Fin m → Bool) (j : Fin m) : flip v j ≠ v := by
  intro h
  have := congrFun h j
  simp [flip_apply] at this

theorem flip_inj {v : Fin m → Bool} {i j : Fin m} (h : flip v i = flip v j) : i = j := by
  by_contra hne
  have := congrFun h i
  simp [flip_apply, hne] at this

theorem flip_comp (v : Fin m → Bool) (j : Fin m) (σ : Equiv.Perm (Fin m)) :
    flip v j ∘ σ = flip (v ∘ σ) (σ.symm j) := by
  funext i
  simp only [Function.comp_apply, flip_apply, Equiv.apply_symm_apply]
  by_cases h : σ i = j
  · have h2 : i = σ.symm j := by rw [← h, Equiv.symm_apply_apply]
    rw [if_pos h, if_pos h2]
  · have h2 : ¬ i = σ.symm j := fun h' => h (by rw [h', Equiv.apply_symm_apply])
    rw [if_neg h, if_neg h2]

theorem act_flip (τ : Equiv.Perm (Fin m)) (v : Fin m → Bool) (i : Fin m) :
    act τ (flip v i) = flip (act τ v) (τ i) := by
  have := flip_comp v i τ.symm
  simpa [act] using this

theorem act_comp (τ : Equiv.Perm (Fin m)) (x : Fin m → Bool) : act τ (x ∘ τ) = x := by
  funext i; simp [act]

theorem eq_comp_of_act {τ : Equiv.Perm (Fin m)} {v x : Fin m → Bool} (h : act τ v = x) :
    v = x ∘ τ := by
  subst h; funext i; simp [act]

theorem adj_flip (v : Fin m → Bool) (j : Fin m) : (Q m).Adj v (flip v j) := by
  rw [Q, SimpleGraph.fromRel_adj]
  refine ⟨(flip_ne v j).symm, Or.inl ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨j, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, flip_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem exists_flip_of_adj {v w : Fin m → Bool} (h : (Q m).Adj v w) : ∃ j, w = flip v j := by
  rw [Q, SimpleGraph.fromRel_adj] at h
  have h' : (Finset.univ.filter fun i => v i ≠ w i).card = 1 := by
    rcases h.2 with h1 | h1
    · exact h1
    · have e : (Finset.univ.filter fun i => v i ≠ w i) = (Finset.univ.filter fun i => w i ≠ v i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_comm
      rw [e]; exact h1
  rw [Finset.card_eq_one] at h'
  obtain ⟨j, hj⟩ := h'
  refine ⟨j, ?_⟩
  funext i
  have hi : v i ≠ w i ↔ i = j := by
    have := Finset.ext_iff.mp hj i
    simpa using this
  rw [flip_apply]
  by_cases hij : i = j
  · rw [if_pos hij]
    have h3 := hi.mpr hij
    rw [← hij]
    cases hv : v i <;> cases hw : w i <;> simp_all
  · rw [if_neg hij]
    by_contra hne
    exact hij (hi.mp (fun h' => hne h'.symm))

end flipsec

section walk
variable {V : Type*} {G : SimpleGraph V}

/-- The walk `x, s x, s (s x), …` of length `k`. -/
def orbWalk (s : V → V) (hadj : ∀ v, G.Adj v (s v)) : (k : ℕ) → (x : V) → G.Walk x (s^[k] x)
  | 0, _ => Walk.nil
  | k + 1, x => Walk.cons (hadj x) (orbWalk s hadj k (s x))

theorem orbWalk_support (s : V → V) (hadj : ∀ v, G.Adj v (s v)) (k : ℕ) (x : V) :
    (orbWalk s hadj k x).support = (List.range (k + 1)).map (fun i => s^[i] x) := by
  induction k generalizing x with
  | zero => simp [orbWalk]
  | succ k ih =>
    show (Walk.cons (hadj x) (orbWalk s hadj k (s x))).support = _
    rw [Walk.support_cons, ih, @List.range_succ_eq_map (k + 1), List.map_cons, List.map_map]
    rfl

theorem orbWalk_edges (s : V → V) (hadj : ∀ v, G.Adj v (s v)) (k : ℕ) (x : V) :
    (orbWalk s hadj k x).edges = (List.range k).map (fun i => s(s^[i] x, s^[i + 1] x)) := by
  induction k generalizing x with
  | zero => simp [orbWalk]
  | succ k ih =>
    show (Walk.cons (hadj x) (orbWalk s hadj k (s x))).edges = _
    rw [Walk.edges_cons, ih, @List.range_succ_eq_map k, List.map_cons, List.map_map]
    rfl

theorem exists_ham_of_orbit [Fintype V] [DecidableEq V] (s : V → V) (hadj : ∀ v, G.Adj v (s v))
    (hcard : 3 ≤ Fintype.card V)
    (hS : ∀ v w : V, ∃ k, s^[k] v = w) (v0 : V) :
    ∃ p : G.Walk v0 v0, p.IsHamiltonianCycle ∧ ∀ e, e ∈ p.edges ↔ ∃ v, e = s(v, s v) := by
  have hsurj : Function.Surjective s := by
    intro w
    obtain ⟨k, hk⟩ := hS (s w) w
    cases k with
    | zero => exact ⟨w, hk⟩
    | succ k => exact ⟨s^[k] (s w), by rw [← Function.iterate_succ_apply' s k (s w)]; exact hk⟩
  have hinjs : Function.Injective s := Finite.injective_iff_surjective.mpr hsurj
  set P := Function.minimalPeriod s v0 with hP
  have hper : s^[P] v0 = v0 := Function.isPeriodicPt_minimalPeriod s v0
  have hPpos : 0 < P := by
    obtain ⟨k, hk⟩ := hS (s v0) v0
    apply Function.minimalPeriod_pos_of_mem_periodicPts
    exact Function.mk_mem_periodicPts (Nat.succ_pos k) hk
  have hcov : ∀ w, ∃ i, i < P ∧ s^[i] v0 = w := by
    intro w
    obtain ⟨k, hk⟩ := hS v0 w
    exact ⟨k % P, Nat.mod_lt _ hPpos, by rw [hP, Function.iterate_mod_minimalPeriod_eq, hk]⟩
  have hinj : ∀ i j, i < P → j < P → s^[i] v0 = s^[j] v0 → i = j := fun i j hi hj h =>
    Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h
  have hP3 : 3 ≤ P := by
    have h1 : Fintype.card V ≤ Fintype.card (Fin P) :=
      Fintype.card_le_of_surjective (fun i : Fin P => s^[i] v0) (fun w => by
        obtain ⟨i, hi, h⟩ := hcov w
        exact ⟨⟨i, hi⟩, h⟩)
    have h2 := le_trans hcard h1
    simpa using h2
  have hsucc : ∀ i, s^[i + 1] v0 = s (s^[i] v0) := fun i => Function.iterate_succ_apply' s i v0
  have hinj1 : ∀ i j, i < P → j < P → s^[i + 1] v0 = s^[j + 1] v0 → i = j := by
    intro i j hi hj h
    rw [hsucc, hsucc] at h
    exact hinj i j hi hj (hinjs h)
  refine ⟨(orbWalk s hadj P v0).copy rfl hper, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    have hsupp : ((orbWalk s hadj P v0).copy rfl hper).support.tail =
        (List.range P).map (fun i => s^[i + 1] v0) := by
      rw [Walk.support_copy, orbWalk_support, @List.range_succ_eq_map P, List.map_cons, List.tail_cons,
        List.map_map]
      rfl
    have hedges : ((orbWalk s hadj P v0).copy rfl hper).edges =
        (List.range P).map (fun i => s(s^[i] v0, s^[i + 1] v0)) := by
      rw [Walk.edges_copy, orbWalk_edges]
    have hnd : ((orbWalk s hadj P v0).copy rfl hper).support.tail.Nodup := by
      rw [hsupp]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj h
      exact hinj1 i j (List.mem_range.mp hi) (List.mem_range.mp hj) h
    refine ⟨?_, ?_⟩
    · rw [Walk.isCycle_def]
      refine ⟨?_, ?_, hnd⟩
      · rw [Walk.isTrail_def, hedges]
        refine List.Nodup.map_on ?_ List.nodup_range
        intro i hi j hj h
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hinj i j hi' hj' h1
        · exfalso
          -- s^[i] v0 = s^[j+1] v0 and s^[i+1] v0 = s^[j] v0
          have h3 : s^[i + 2] v0 = s^[i] v0 := by
            have : s^[i + 2] v0 = s (s^[i + 1] v0) := Function.iterate_succ_apply' s (i + 1) v0
            rw [this, h2, ← hsucc, ← h1]
          have h4 : s^[i] (s^[2] v0) = s^[i] v0 := by
            rw [← Function.iterate_add_apply]; exact h3
          have h5 : s^[2] v0 = s^[0] v0 := (hinjs.iterate i) h4
          have := hinj 2 0 (by omega) (by omega) h5
          omega
      · intro hnil
        have := congrArg (fun q => q.edges.length) hnil
        simp only [hedges, List.length_map, List.length_range, Walk.edges_nil, List.length_nil] at this
        omega
    · intro a
      apply List.count_eq_one_of_mem hnd
      rw [hsupp, List.mem_map]
      obtain ⟨i, hi, h⟩ := hcov a
      cases i with
      | zero =>
        refine ⟨P - 1, List.mem_range.mpr (by omega), ?_⟩
        have : P - 1 + 1 = P := by omega
        rw [this, hper]; exact h
      | succ i => exact ⟨i, List.mem_range.mpr (by omega), h⟩
  · intro e
    rw [Walk.edges_copy, orbWalk_edges, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨s^[i] v0, by rw [hsucc]⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hcov v
      exact ⟨i, List.mem_range.mpr hi, by rw [hsucc]⟩

end walk

theorem bridge {n : ℕ} (hn : 1 ≤ n) (δ : (Fin (2 * n) → Bool) → Fin (2 * n))
    (τ : Fin n → Equiv.Perm (Fin (2 * n)))
    (hS : ∀ v w : Fin (2 * n) → Bool, ∃ k, (fun v => flip v (δ v))^[k] v = w)
    (hO : ∀ (v : Fin (2 * n) → Bool) (j : Fin (2 * n)), ∃! k : Fin n,
      δ (v ∘ τ k) = (τ k).symm j ∨ δ (flip (v ∘ τ k) ((τ k).symm j)) = (τ k).symm j) :
    ∃ (u : Fin (2 * n) → Bool) (p : (Q (2 * n)).Walk u u),
    p.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
      (∀ i j, i ≠ j → Disjoint (p.edges.toFinset.image (Sym2.map (act (τ i))))
        (p.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
      ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ p.edges.toFinset.image (Sym2.map (act (τ i))) := by
  classical
  have hadj : ∀ v, (Q (2 * n)).Adj v ((fun v => flip v (δ v)) v) := fun v => adj_flip v (δ v)
  have hcard : 3 ≤ Fintype.card (Fin (2 * n) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨p, hp, hedge⟩ := exists_ham_of_orbit (fun v => flip v (δ v)) hadj hcard hS (fun _ => false)
  have key : ∀ (k : Fin n) (x : Fin (2 * n) → Bool) (j : Fin (2 * n)),
      s(x, flip x j) ∈ p.edges.toFinset.image (Sym2.map (act (τ k))) ↔
      (δ (x ∘ τ k) = (τ k).symm j ∨ δ (flip (x ∘ τ k) ((τ k).symm j)) = (τ k).symm j) := by
    intro k x j
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, hmap⟩
      rw [List.mem_toFinset, hedge] at he
      obtain ⟨v, rfl⟩ := he
      rw [Sym2.map_mk, act_flip] at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [h1] at h2
        have h3 := flip_inj h2
        rw [← eq_comp_of_act h1, ← h3, Equiv.symm_apply_apply]
      · right
        rw [h1] at h2
        have h3 : (τ k) (δ v) = j := by
          apply flip_inj (v := flip x j)
          rw [h2, flip_flip]
        have h4 : v = flip (x ∘ τ k) ((τ k).symm j) := by
          rw [eq_comp_of_act h1, flip_comp]
        rw [← h4, ← h3, Equiv.symm_apply_apply]
    · rintro (h | h)
      · refine ⟨s(x ∘ τ k, flip (x ∘ τ k) (δ (x ∘ τ k))), ?_, ?_⟩
        · rw [List.mem_toFinset, hedge]; exact ⟨_, rfl⟩
        · rw [Sym2.map_mk, act_flip, act_comp, h, Equiv.apply_symm_apply]
      · refine ⟨s(flip (x ∘ τ k) ((τ k).symm j),
          flip (flip (x ∘ τ k) ((τ k).symm j)) (δ (flip (x ∘ τ k) ((τ k).symm j)))), ?_, ?_⟩
        · rw [List.mem_toFinset, hedge]; exact ⟨_, rfl⟩
        · rw [h, flip_flip, Sym2.map_mk, act_flip, act_comp, Equiv.apply_symm_apply]
          exact Sym2.eq_swap
  refine ⟨_, p, hp, τ, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    have hei' := hei
    rw [Finset.mem_image] at hei'
    obtain ⟨e0, he0, rfl⟩ := hei'
    rw [List.mem_toFinset, hedge] at he0
    obtain ⟨v, rfl⟩ := he0
    rw [Sym2.map_mk, act_flip] at hei hej
    have h1 := (key i _ _).mp hei
    have h2 := (key j _ _).mp hej
    exact hij ((hO _ _).unique h1 h2)
  · intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨j, rfl⟩ := exists_flip_of_adj he
      obtain ⟨k, hk, _⟩ := hO x j
      exact ⟨k, (key k x j).mpr hk⟩

end HC

/-! ## part: LemmaW -/

namespace HC

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → Relation.EqvGen r' (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen r' (f a) (f b) := by
  induction hab with
  | rel _ _ h1 => exact h _ _ h1
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

section W
variable {m : ℕ}

/-- weight of a word -/
def wt (x : Fin m → Bool) : ℕ := ∑ i, (x i).toNat
/-- toggle the cell at (1-based) position `k`; nothing happens if `k` is out of range -/
def tog (k : ℕ) (x : Fin m → Bool) : Fin m → Bool := fun i => if i.val + 1 = k then !x i else x i
def rev (x : Fin m → Bool) : Fin m → Bool := fun i => x (Fin.rev i)
def cpl (x : Fin m → Bool) : Fin m → Bool := fun i => !x i
def cst (m : ℕ) (b : Bool) : Fin m → Bool := fun _ => b
def snoc (x : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val < m then x ⟨i.val, h⟩ else b

theorem snoc_castSucc (x : Fin m → Bool) (b : Bool) (i : Fin m) : snoc x b (Fin.castSucc i) = x i := by
  simp [snoc]

theorem snoc_last (x : Fin m → Bool) (b : Bool) : snoc x b (Fin.last m) = b := by
  simp [snoc]

theorem snoc_eta (y : Fin (m + 1) → Bool) :
    snoc (fun i => y (Fin.castSucc i)) (y (Fin.last m)) = y := by
  funext i
  unfold snoc
  by_cases h : i.val < m
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]
    have : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [this]

theorem cst_succ (b : Bool) : cst (m + 1) b = snoc (cst m b) b := by
  funext i; unfold snoc cst; split_ifs <;> rfl

theorem wt_snoc (x : Fin m → Bool) (b : Bool) : wt (snoc x b) = wt x + b.toNat := by
  unfold wt
  rw [Fin.sum_univ_castSucc]
  simp only [snoc_castSucc, snoc_last]

theorem wt_rev (x : Fin m → Bool) : wt (rev x) = wt x := by
  unfold wt rev
  exact Equiv.sum_comp Fin.revPerm (fun i => (x i).toNat)

theorem wt_cpl (x : Fin m → Bool) : wt (cpl x) + wt x = m := by
  unfold wt cpl
  rw [← Finset.sum_add_distrib]
  have h : ∀ i : Fin m, (!x i).toNat + (x i).toNat = 1 := fun i => by cases x i <;> rfl
  simp [h]

theorem wt_le (x : Fin m → Bool) : wt x ≤ m := by
  have := wt_cpl x; omega

theorem wt_cst_true : wt (cst m true) = m := by
  simp [wt, cst]

theorem wt_cst_false : wt (cst m false) = 0 := by
  simp [wt, cst]

theorem rev_rev (x : Fin m → Bool) : rev (rev x) = x := by
  funext i; simp [rev]

theorem cpl_cpl (x : Fin m → Bool) : cpl (cpl x) = x := by
  funext i; simp [cpl]

theorem rev_cpl (x : Fin m → Bool) : rev (cpl x) = cpl (rev x) := rfl

theorem rev_cst (b : Bool) : rev (cst m b) = cst m b := rfl

theorem cpl_cst (b : Bool) : cpl (cst m b) = cst m (!b) := rfl

theorem tog_rev (k : ℕ) (x : Fin m → Bool) : rev (tog k x) = tog (m + 1 - k) (rev x) := by
  funext i
  unfold rev tog
  have h1 : (Fin.rev i).val = m - (i.val + 1) := Fin.val_rev i
  have h2 := i.isLt
  by_cases h : (Fin.rev i).val + 1 = k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem tog_cpl (k : ℕ) (x : Fin m → Bool) : cpl (tog k x) = tog k (cpl x) := by
  funext i
  unfold cpl tog
  split_ifs <;> rfl

theorem tog_big (k : ℕ) (x : Fin m → Bool) (h : m < k) : tog k x = x := by
  funext i
  unfold tog
  have := i.isLt
  rw [if_neg (by omega)]

theorem tog_snoc_le (k : ℕ) (x : Fin m → Bool) (b : Bool) (h : k ≤ m) :
    tog k (snoc x b) = snoc (tog k x) b := by
  funext i
  unfold tog snoc
  by_cases hi : i.val < m
  · simp only [dif_pos hi]
  · simp only [dif_neg hi]
    rw [if_neg (by omega)]

theorem tog_snoc_top (x : Fin m → Bool) (b : Bool) : tog (m + 1) (snoc x b) = snoc x (!b) := by
  funext i
  unfold tog snoc
  by_cases hi : i.val < m
  · simp only [dif_pos hi]
    rw [if_neg (by omega)]
  · simp only [dif_neg hi]
    have := i.isLt
    rw [if_pos (by omega)]

/-- states of the pointer system -/
abbrev St (m : ℕ) := (Fin m → Bool) × (Fin m → Bool)

def stepA (d : ℕ) (s : St m) : St m := (tog (wt s.2 + d) s.1, s.2)
def stepB (r : ℕ) (s : St m) : St m := (s.1, tog (wt s.1 + r) s.2)

/-- connectivity in the pointer system with offsets `r`, `d` -/
def Conn (r d : ℕ) : St m → St m → Prop :=
  Relation.EqvGen fun s t => t = stepA d s ∨ t = stepB r s

theorem Conn.rfl' (r d : ℕ) (s : St m) : Conn r d s s := Relation.EqvGen.refl _
theorem Conn.symm' {r d : ℕ} {s t : St m} (h : Conn r d s t) : Conn r d t s := Relation.EqvGen.symm _ _ h
theorem Conn.trans' {r d : ℕ} {s t u : St m} (h : Conn r d s t) (h' : Conn r d t u) : Conn r d s u :=
  Relation.EqvGen.trans _ _ _ h h'
theorem Conn.A (r d : ℕ) (s : St m) : Conn r d s (stepA d s) := Relation.EqvGen.rel _ _ (Or.inl rfl)
theorem Conn.B (r d : ℕ) (s : St m) : Conn r d s (stepB r s) := Relation.EqvGen.rel _ _ (Or.inr rfl)

def T1 (s : St m) : St m := (rev s.1, cpl s.2)
def T2 (s : St m) : St m := (cpl s.1, rev s.2)

theorem T1_T1 (s : St m) : T1 (T1 s) = s := by
  simp [T1, rev_rev, cpl_cpl]

theorem T2_T2 (s : St m) : T2 (T2 s) = s := by
  simp [T2, rev_rev, cpl_cpl]

theorem T1_conn {r d d' : ℕ} (hd : d + d' = 1) {s t : St m} (h : Conn r d s t) :
    Conn r d' (T1 s) (T1 t) := by
  refine eqvGen_map T1 ?_ h
  rintro a b (rfl | rfl)
  · have h1 := wt_cpl a.2
    have e : T1 (stepA d a) = stepA d' (T1 a) := by
      simp only [T1, stepA, tog_rev]
      have : m + 1 - (wt a.2 + d) = wt (cpl a.2) + d' := by omega
      rw [this]
    rw [e]; exact Conn.A _ _ _
  · have e : T1 (stepB r a) = stepB r (T1 a) := by
      simp only [T1, stepB, tog_cpl, wt_rev]
    rw [e]; exact Conn.B _ _ _

theorem T2_conn {r r' d : ℕ} (hr : r + r' = 1) {s t : St m} (h : Conn r d s t) :
    Conn r' d (T2 s) (T2 t) := by
  refine eqvGen_map T2 ?_ h
  rintro a b (rfl | rfl)
  · have e : T2 (stepA d a) = stepA d (T2 a) := by
      simp only [T2, stepA, tog_cpl, wt_rev]
    rw [e]; exact Conn.A _ _ _
  · have h1 := wt_cpl a.1
    have e : T2 (stepB r a) = stepB r' (T2 a) := by
      simp only [T2, stepB, tog_rev]
      have : m + 1 - (wt a.1 + r) = wt (cpl a.1) + r' := by omega
      rw [this]
    rw [e]; exact Conn.B _ _ _

def lift (r d : Bool) (s : St m) : St (m + 1) := (snoc s.1 r, snoc s.2 d)

theorem lift_conn (r d : Bool) {s t : St m} (h : Conn r.toNat d.toNat s t) :
    Conn 0 0 (lift r d s) (lift r d t) := by
  refine eqvGen_map (lift r d) ?_ h
  rintro a b (rfl | rfl)
  · by_cases hk : wt a.2 + d.toNat ≤ m
    · have e : lift r d (stepA d.toNat a) = stepA 0 (lift r d a) := by
        simp only [lift, stepA, wt_snoc, add_zero]
        rw [tog_snoc_le _ _ _ hk]
      rw [e]; exact Conn.A _ _ _
    · have e : stepA d.toNat a = a := by
        simp only [stepA]
        rw [tog_big _ _ (by omega)]
      rw [e]; exact Conn.rfl' _ _ _
  · by_cases hk : wt a.1 + r.toNat ≤ m
    · have e : lift r d (stepB r.toNat a) = stepB 0 (lift r d a) := by
        simp only [lift, stepB, wt_snoc, add_zero]
        rw [tog_snoc_le _ _ _ hk]
      rw [e]; exact Conn.B _ _ _
    · have e : stepB r.toNat a = a := by
        simp only [stepB]
        rw [tog_big _ _ (by omega)]
      rw [e]; exact Conn.rfl' _ _ _

end W

/-- Lemma W for sector (0,0): the path from `(0, D)` ends at `(D, 0)`, and every state is connected
to a state `(0, D)`. -/
theorem lemmaW : ∀ m : ℕ,
    (∀ D : Fin m → Bool, Conn 0 0 (cst m false, D) (D, cst m false)) ∧
    (∀ s : St m, ∃ D, Conn 0 0 s (cst m false, D)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun D => ?_, fun s => ⟨cst 0 false, ?_⟩⟩
    · rw [Subsingleton.elim (cst 0 false, D) (D, cst 0 false)]; exact Conn.rfl' _ _ _
    · rw [Subsingleton.elim s (cst 0 false, cst 0 false)]; exact Conn.rfl' _ _ _
  | succ m ih =>
    obtain ⟨hi, hii⟩ := ih
    have h01 : ∀ E : Fin m → Bool, Conn 0 1 (cst m false, E) (rev (cpl E), cst m true) := by
      intro E
      have := T1_conn (d := 0) (d' := 1) rfl (hi (cpl E))
      simpa [T1, rev_cst, cpl_cst, cpl_cpl] using this
    have h01' : ∀ s : St m, ∃ E, Conn 0 1 s (cst m false, E) := by
      intro s
      obtain ⟨D, hD⟩ := hii (T1 s)
      have := T1_conn (d := 0) (d' := 1) rfl hD
      rw [T1_T1] at this
      exact ⟨cpl D, by simpa [T1, rev_cst] using this⟩
    have h10 : ∀ G : Fin m → Bool, Conn 1 0 (cst m true, G) (cpl (rev G), cst m false) := by
      intro G
      have := T2_conn (r := 0) (r' := 1) rfl (hi (rev G))
      simpa [T2, rev_cst, cpl_cst, rev_rev] using this
    have h10' : ∀ s : St m, ∃ G, Conn 1 0 s (cst m true, G) := by
      intro s
      obtain ⟨D, hD⟩ := hii (T2 s)
      have := T2_conn (r := 0) (r' := 1) rfl hD
      rw [T2_T2] at this
      exact ⟨rev D, by simpa [T2, cpl_cst] using this⟩
    have h11 : ∀ G : Fin m → Bool, Conn 1 1 (cst m true, G) (G, cst m true) := by
      intro G
      have := T1_conn (d := 0) (d' := 1) rfl (h10 (cpl G))
      simpa [T1, rev_cst, cpl_cst, cpl_cpl, rev_cpl, rev_rev] using this
    have h11' : ∀ s : St m, ∃ G, Conn 1 1 s (cst m true, G) := by
      intro s
      obtain ⟨G, hG⟩ := h10' (T1 s)
      have := T1_conn (d := 0) (d' := 1) rfl hG
      rw [T1_T1] at this
      exact ⟨cpl G, by simpa [T1, rev_cst] using this⟩
    have hwt1 : wt (snoc (cst m true) true) = m + 1 := by
      rw [wt_snoc, wt_cst_true]; rfl
    -- the special step A at the top cell
    have hA : ∀ (G : Fin m → Bool) (b : Bool),
        Conn 0 0 (snoc G b, snoc (cst m true) true) (snoc G (!b), snoc (cst m true) true) := by
      intro G b
      have e : stepA 0 (snoc G b, snoc (cst m true) true) = (snoc G (!b), snoc (cst m true) true) := by
        simp only [stepA, hwt1, add_zero, tog_snoc_top]
      rw [← e]; exact Conn.A _ _ _
    have hB : ∀ (G : Fin m → Bool) (b : Bool),
        Conn 0 0 (snoc (cst m true) true, snoc G b) (snoc (cst m true) true, snoc G (!b)) := by
      intro G b
      have e : stepB 0 (snoc (cst m true) true, snoc G b) = (snoc (cst m true) true, snoc G (!b)) := by
        simp only [stepB, hwt1, add_zero, tog_snoc_top]
      rw [← e]; exact Conn.B _ _ _
    have chainTT : ∀ G : Fin m → Bool,
        Conn 0 0 (snoc (cst m true) true, snoc G true)
          (snoc (cst m false) false, snoc (cpl (rev G)) true) := by
      intro G
      have s1 : Conn 0 0 (snoc (cst m true) true, snoc G true) (snoc G true, snoc (cst m true) true) :=
        lift_conn true true (h11 G)
      have s2 := hA G true
      have s3 : Conn 0 0 (snoc (rev (cpl (cpl (rev G)))) false, snoc (cst m true) true)
          (snoc (cst m false) false, snoc (cpl (rev G)) true) :=
        lift_conn false true (h01 (cpl (rev G))).symm'
      rw [cpl_cpl, rev_rev] at s3
      exact (s1.trans' s2).trans' s3
    refine ⟨fun D' => ?_, fun s' => ?_⟩
    · rw [← snoc_eta D', cst_succ]
      generalize (fun i => D' (Fin.castSucc i)) = D
      cases D' (Fin.last m) with
      | false => exact lift_conn false false (hi D)
      | true =>
        have s1 : Conn 0 0 (snoc (cst m false) false, snoc D true)
            (snoc (rev (cpl D)) false, snoc (cst m true) true) := lift_conn false true (h01 D)
        have s2 := hA (rev (cpl D)) false
        have s3 : Conn 0 0 (snoc (rev (cpl D)) true, snoc (cst m true) true)
            (snoc (cst m true) true, snoc (rev (cpl D)) true) :=
          lift_conn true true (h11 (rev (cpl D))).symm'
        have s4 := hB (rev (cpl D)) true
        have s5 : Conn 0 0 (snoc (cst m true) true, snoc (rev (cpl D)) false)
            (snoc (cpl (rev (rev (cpl D)))) true, snoc (cst m false) false) :=
          lift_conn true false (h10 (rev (cpl D)))
        rw [rev_rev, cpl_cpl] at s5
        exact (((s1.trans' s2).trans' s3).trans' s4).trans' s5
    · have hs : s' = lift (s'.1 (Fin.last m)) (s'.2 (Fin.last m))
          (fun i => s'.1 (Fin.castSucc i), fun i => s'.2 (Fin.castSucc i)) := by
        simp only [lift, snoc_eta]
      rw [hs, cst_succ]
      generalize ((fun i => s'.1 (Fin.castSucc i), fun i => s'.2 (Fin.castSucc i)) : St m) = s
      cases s'.1 (Fin.last m) <;> cases s'.2 (Fin.last m)
      · obtain ⟨D, h⟩ := hii s
        exact ⟨snoc D false, lift_conn false false h⟩
      · obtain ⟨E, h⟩ := h01' s
        exact ⟨snoc E true, lift_conn false true h⟩
      · obtain ⟨G, h⟩ := h10' s
        have s1 : Conn 0 0 (lift true false s) (snoc (cst m true) true, snoc G false) :=
          lift_conn true false h
        exact ⟨_, (s1.trans' (hB G false)).trans' (chainTT G)⟩
      · obtain ⟨G, h⟩ := h11' s
        have s1 : Conn 0 0 (lift true true s) (snoc (cst m true) true, snoc G true) :=
          lift_conn true true h
        exact ⟨_, s1.trans' (chainTT G)⟩

end HC

/-! ## part: PairModel -/

open OMA.S_arxiv_2004_02750

namespace HC

theorem eqvGen_sameCycle {α β : Type*} (σ : Equiv.Perm β) (f : α → β) {r : α → α → Prop}
    (h : ∀ a b, r a b → σ.SameCycle (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    σ.SameCycle (f a) (f b) := by
  induction hab with
  | rel _ _ h1 => exact h _ _ h1
  | refl _ => exact Equiv.Perm.SameCycle.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

section defs
variable {n : ℕ}

/-- cyclic addition and subtraction on `Fin n`, written so that `omega` can handle them -/
def fadd (i k : Fin n) : Fin n :=
  ⟨if i.val + k.val < n then i.val + k.val else i.val + k.val - n, by
    have := i.isLt; have := k.isLt; split_ifs <;> omega⟩
def fsub (i k : Fin n) : Fin n :=
  ⟨if k.val ≤ i.val then i.val - k.val else i.val + n - k.val, by
    have := i.isLt; have := k.isLt; split_ifs <;> omega⟩

theorem fadd_fsub (i k : Fin n) : fadd (fsub i k) k = i := by
  apply Fin.ext
  have := i.isLt; have := k.isLt
  simp only [fadd, fsub]
  split_ifs <;> omega

theorem fsub_fadd (i k : Fin n) : fsub (fadd i k) k = i := by
  apply Fin.ext
  have := i.isLt; have := k.isLt
  simp only [fadd, fsub]
  split_ifs <;> omega

theorem fsub_fsub_self (i c : Fin n) : fsub i (fsub i c) = c := by
  apply Fin.ext
  have := i.isLt; have := c.isLt
  simp only [fsub]
  split_ifs <;> omega

theorem fsub_left_inj {i k k' : Fin n} (h : fsub i k = fsub i k') : k = k' := by
  have h1 := congrArg Fin.val h
  apply Fin.ext
  have := i.isLt; have := k.isLt; have := k'.isLt
  simp only [fsub] at h1
  split_ifs at h1 <;> omega

theorem existsUnique_fsub (i c : Fin n) : ∃! k : Fin n, c = fsub i k :=
  ⟨fsub i c, (fsub_fsub_self i c).symm, fun k hk => by
    rw [hk, fsub_fsub_self]⟩

/-- rotation of words -/
def rot (k : Fin n) (x : Fin n → Bool) : Fin n → Bool := fun i => x (fadd i k)

def faddPerm (k : Fin n) : Equiv.Perm (Fin n) where
  toFun i := fadd i k
  invFun i := fsub i k
  left_inv i := fsub_fadd i k
  right_inv i := fadd_fsub i k

theorem wt_rot (k : Fin n) (x : Fin n → Bool) : wt (rot k x) = wt x := by
  unfold wt rot
  exact Equiv.sum_comp (faddPerm k) (fun i => (x i).toNat)

theorem flip_rot (k : Fin n) (x : Fin n → Bool) (i : Fin n) :
    flip (rot k x) (fsub i k) = rot k (flip x i) := by
  funext j
  simp only [flip_apply, rot, fadd_fsub]
  by_cases h : j = fsub i k
  · rw [if_pos h, if_pos (by rw [h, fadd_fsub])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', fsub_fadd]))]

/-- the index toggled by the pointer value `w` (position `w`, i.e. index `w - 1`; `0` means the top cell) -/
def idx [NeZero n] (w : ℕ) : Fin n :=
  ⟨if w = 0 then n - 1 else if w ≤ n then w - 1 else 0, by
    have := NeZero.pos n; split_ifs <;> omega⟩

theorem tog_eq_flip [NeZero n] (k : ℕ) (x : Fin n → Bool) (h1 : 1 ≤ k) (h2 : k ≤ n) : tog k x = flip x (idx k) := by
  funext i
  have hi := i.isLt
  simp only [tog, flip_apply]
  have hv : (idx k : Fin n).val = k - 1 := by
    simp only [idx]; split_ifs <;> omega
  by_cases h : i.val + 1 = k
  · have : i = idx k := Fin.ext (by omega)
    rw [if_pos h, if_pos this, this]
  · have : ¬ i = idx k := fun h' => h (by rw [h', hv]; omega)
    rw [if_neg h, if_neg this]

theorem tog_zero (x : Fin n → Bool) : tog 0 x = x := by
  funext i; simp [tog]

theorem wt_flip (x : Fin n → Bool) (j : Fin n) : wt (flip x j) + 2 * (x j).toNat = wt x + 1 := by
  unfold wt
  rw [← Finset.add_sum_erase Finset.univ (fun i => (flip x j i).toNat) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i => (x i).toNat) (Finset.mem_univ j)]
  have h1 : ∑ i ∈ Finset.univ.erase j, (flip x j i).toNat = ∑ i ∈ Finset.univ.erase j, (x i).toNat := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [flip_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, flip_apply, if_pos rfl]
  cases x j <;> simp <;> omega

theorem wt_eq_zero {x : Fin n → Bool} (h : wt x = 0) : x = cst n false := by
  funext i
  unfold wt at h
  have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  cases hx : x i
  · rfl
  · rw [hx] at this; simp at this

def ev (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega⟩
def od (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

theorem ev_ne_od (i j : Fin n) : ev i ≠ od j := by
  intro h; have := congrArg Fin.val h; simp only [ev, od] at this; omega
theorem ev_inj {i j : Fin n} (h : ev i = ev j) : i = j := by
  have := congrArg Fin.val h; simp only [ev] at this; exact Fin.ext (by omega)
theorem od_inj {i j : Fin n} (h : od i = od j) : i = j := by
  have := congrArg Fin.val h; simp only [od] at this; exact Fin.ext (by omega)
theorem ev_or_od (j : Fin (2 * n)) : (∃ i : Fin n, j = ev i) ∨ (∃ i : Fin n, j = od i) := by
  have hj := j.isLt
  by_cases h : j.val % 2 = 0
  · exact Or.inl ⟨⟨j.val / 2, by omega⟩, Fin.ext (by simp only [ev]; omega)⟩
  · exact Or.inr ⟨⟨j.val / 2, by omega⟩, Fin.ext (by simp only [od]; omega)⟩

def pa (v : Fin (2 * n) → Bool) : Fin n → Bool := fun i => v (ev i)
def pb (v : Fin (2 * n) → Bool) : Fin n → Bool := fun i => v (od i)
def join (s : St n) : Fin (2 * n) → Bool := fun j =>
  if j.val % 2 = 0 then s.1 ⟨j.val / 2, by have := j.isLt; omega⟩
  else s.2 ⟨j.val / 2, by have := j.isLt; omega⟩

theorem join_ev (s : St n) (i : Fin n) : join s (ev i) = s.1 i := by
  unfold join
  have h1 : (ev i).val % 2 = 0 := by simp only [ev]; omega
  rw [if_pos h1]
  refine congrArg s.1 (Fin.ext ?_)
  show 2 * i.val / 2 = i.val
  omega

theorem join_od (s : St n) (i : Fin n) : join s (od i) = s.2 i := by
  unfold join
  have h1 : ¬ (od i).val % 2 = 0 := by simp only [od]; omega
  rw [if_neg h1]
  refine congrArg s.2 (Fin.ext ?_)
  show (2 * i.val + 1) / 2 = i.val
  omega

theorem pa_join (s : St n) : pa (join s) = s.1 := by
  funext i; exact join_ev s i

theorem pb_join (s : St n) : pb (join s) = s.2 := by
  funext i; exact join_od s i

theorem join_pa_pb (v : Fin (2 * n) → Bool) : join (pa v, pb v) = v := by
  funext j
  simp only [join, pa, pb]
  by_cases h : j.val % 2 = 0
  · rw [if_pos h]; congr 1; exact Fin.ext (by simp only [ev]; omega)
  · rw [if_neg h]; congr 1; exact Fin.ext (by simp only [od]; omega)

theorem pa_flip_ev (v : Fin (2 * n) → Bool) (i : Fin n) : pa (flip v (ev i)) = flip (pa v) i := by
  funext j
  simp only [pa, flip_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h (ev_inj h'))]

theorem pb_flip_ev (v : Fin (2 * n) → Bool) (i : Fin n) : pb (flip v (ev i)) = pb v := by
  funext j
  simp only [pb, flip_apply]
  rw [if_neg (fun h => ev_ne_od i j h.symm)]

theorem pa_flip_od (v : Fin (2 * n) → Bool) (i : Fin n) : pa (flip v (od i)) = pa v := by
  funext j
  simp only [pa, flip_apply]
  rw [if_neg (fun h => ev_ne_od j i h)]

theorem pb_flip_od (v : Fin (2 * n) → Bool) (i : Fin n) : pb (flip v (od i)) = flip (pb v) i := by
  funext j
  simp only [pb, flip_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h (od_inj h'))]

theorem join_flip_fst (a b : Fin n → Bool) (i : Fin n) :
    join (flip a i, b) = flip (join (a, b)) (ev i) := by
  rw [← join_pa_pb (flip (join (a, b)) (ev i)), pa_flip_ev, pb_flip_ev, pa_join, pb_join]

theorem join_flip_snd (a b : Fin n → Bool) (i : Fin n) :
    join (a, flip b i) = flip (join (a, b)) (od i) := by
  rw [← join_pa_pb (flip (join (a, b)) (od i)), pa_flip_od, pb_flip_od, pa_join, pb_join]

/-- the axis permutation: rotate both blocks by `k` -/
def tau (k : Fin n) : Equiv.Perm (Fin (2 * n)) where
  toFun j := ⟨if j.val + 2 * k.val < 2 * n then j.val + 2 * k.val else j.val + 2 * k.val - 2 * n, by
    have := j.isLt; have := k.isLt; split_ifs <;> omega⟩
  invFun j := ⟨if 2 * k.val ≤ j.val then j.val - 2 * k.val else j.val + 2 * n - 2 * k.val, by
    have := j.isLt; have := k.isLt; split_ifs <;> omega⟩
  left_inv j := by
    apply Fin.ext
    have := j.isLt; have := k.isLt
    simp only []
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    have := j.isLt; have := k.isLt
    simp only []
    split_ifs <;> omega

theorem tau_ev (k i : Fin n) : tau k (ev i) = ev (fadd i k) := by
  apply Fin.ext
  have := i.isLt; have := k.isLt
  simp only [tau, ev, fadd, Equiv.coe_fn_mk]
  split_ifs <;> omega

theorem tau_od (k i : Fin n) : tau k (od i) = od (fadd i k) := by
  apply Fin.ext
  have := i.isLt; have := k.isLt
  simp only [tau, od, fadd, Equiv.coe_fn_mk]
  split_ifs <;> omega

theorem tau_symm_ev (k i : Fin n) : (tau k).symm (ev i) = ev (fsub i k) := by
  rw [Equiv.symm_apply_eq, tau_ev, fadd_fsub]

theorem tau_symm_od (k i : Fin n) : (tau k).symm (od i) = od (fsub i k) := by
  rw [Equiv.symm_apply_eq, tau_od, fadd_fsub]

theorem pa_comp_tau (v : Fin (2 * n) → Bool) (k : Fin n) : pa (v ∘ tau k) = rot k (pa v) := by
  funext i; simp only [pa, rot, Function.comp_apply, tau_ev]

theorem pb_comp_tau (v : Fin (2 * n) → Bool) (k : Fin n) : pb (v ∘ tau k) = rot k (pb v) := by
  funext i; simp only [pb, rot, Function.comp_apply, tau_od]

/-- direction of the A-edge -/
def dirA [NeZero n] (π : (Fin n → Bool) → Fin n) (a b : Fin n → Bool) : Fin n :=
  if wt b = 0 then π a else idx (wt b)

/-- direction of the cycle edge leaving `v` -/
def delta [NeZero n] (π : (Fin n → Bool) → Fin n) (v : Fin (2 * n) → Bool) : Fin (2 * n) :=
  if Even (wt (pa v) + wt (pb v)) then ev (dirA π (pa v) (pb v)) else od (idx (wt (pa v)))

theorem delta_ev_iff [NeZero n] (π : (Fin n → Bool) → Fin n) (v : Fin (2 * n) → Bool) (i : Fin n) :
    delta π v = ev i ↔ Even (wt (pa v) + wt (pb v)) ∧ dirA π (pa v) (pb v) = i := by
  unfold delta
  by_cases h : Even (wt (pa v) + wt (pb v))
  · rw [if_pos h]; exact ⟨fun h' => ⟨h, ev_inj h'⟩, fun h' => by rw [h'.2]⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h'.symm (ev_ne_od _ _), fun h' => absurd h'.1 h⟩

theorem delta_od_iff [NeZero n] (π : (Fin n → Bool) → Fin n) (v : Fin (2 * n) → Bool) (i : Fin n) :
    delta π v = od i ↔ ¬ Even (wt (pa v) + wt (pb v)) ∧ idx (wt (pa v)) = i := by
  unfold delta
  by_cases h : Even (wt (pa v) + wt (pb v))
  · rw [if_pos h]; exact ⟨fun h' => absurd h' (ev_ne_od _ _), fun h' => absurd h h'.1⟩
  · rw [if_neg h]; exact ⟨fun h' => ⟨h, od_inj h'⟩, fun h' => by rw [h'.2]⟩

theorem par_flip_ev (v : Fin (2 * n) → Bool) (i : Fin n) :
    Even (wt (pa (flip v (ev i))) + wt (pb (flip v (ev i)))) ↔ ¬ Even (wt (pa v) + wt (pb v)) := by
  rw [pa_flip_ev, pb_flip_ev]
  have := wt_flip (pa v) i
  rw [Nat.even_iff, Nat.even_iff]
  omega

theorem par_flip_od (v : Fin (2 * n) → Bool) (i : Fin n) :
    Even (wt (pa (flip v (od i))) + wt (pb (flip v (od i)))) ↔ ¬ Even (wt (pa v) + wt (pb v)) := by
  rw [pa_flip_od, pb_flip_od]
  have := wt_flip (pb v) i
  rw [Nat.even_iff, Nat.even_iff]
  omega

end defs

end HC

/-! ## part: PairMain -/

open OMA.S_arxiv_2004_02750

namespace HC
variable {n : ℕ} [NeZero n]

/-- the successor map of the cycle -/
def succS (π : (Fin n → Bool) → Fin n) (v : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
  flip v (delta π v)

theorem succS_even (π : (Fin n → Bool) → Fin n) (v : Fin (2 * n) → Bool)
    (h : Even (wt (pa v) + wt (pb v))) : succS π v = flip v (ev (dirA π (pa v) (pb v))) := by
  unfold succS delta; rw [if_pos h]

theorem succS_odd (π : (Fin n → Bool) → Fin n) (v : Fin (2 * n) → Bool)
    (h : ¬ Even (wt (pa v) + wt (pb v))) : succS π v = flip v (od (idx (wt (pa v)))) := by
  unfold succS delta; rw [if_neg h]

theorem par_succS (π : (Fin n → Bool) → Fin n) (v : Fin (2 * n) → Bool) :
    Even (wt (pa (succS π v)) + wt (pb (succS π v))) ↔ ¬ Even (wt (pa v) + wt (pb v)) := by
  by_cases h : Even (wt (pa v) + wt (pb v))
  · rw [succS_even π v h]; exact par_flip_ev v _
  · rw [succS_odd π v h]; exact par_flip_od v _

theorem flip_cancel {m : ℕ} {a a' : Fin m → Bool} {i : Fin m} (h : flip a i = flip a' i) : a = a' := by
  have := congrArg (fun z => flip z i) h
  simpa [flip_flip] using this

theorem succS_inj (π : (Fin n → Bool) → Fin n)
    (hM : ∀ x x' : Fin n → Bool, Even (wt x) → Even (wt x') → flip x (π x) = flip x' (π x') → x = x') :
    Function.Injective (succS π) := by
  intro v v' h
  have hpar : Even (wt (pa v) + wt (pb v)) ↔ Even (wt (pa v') + wt (pb v')) := by
    have h1 := par_succS π v
    have h2 := par_succS π v'
    rw [h] at h1
    exact not_iff_not.mp (h1.symm.trans h2)
  have hfin : pa v = pa v' ∧ pb v = pb v' := by
    by_cases he : Even (wt (pa v) + wt (pb v))
    · have he' := hpar.mp he
      rw [succS_even π v he, succS_even π v' he'] at h
      have hb : pb v = pb v' := by
        have := congrArg pb h
        rwa [pb_flip_ev, pb_flip_ev] at this
      have ha := congrArg pa h
      rw [pa_flip_ev, pa_flip_ev, ← hb] at ha
      refine ⟨?_, hb⟩
      by_cases h0 : wt (pb v) = 0
      · have e1 : Even (wt (pa v)) := by rw [h0, add_zero] at he; exact he
        have e2 : Even (wt (pa v')) := by rw [← hb, h0, add_zero] at he'; exact he'
        simp only [dirA, if_pos h0] at ha
        exact hM _ _ e1 e2 ha
      · simp only [dirA, if_neg h0] at ha
        exact flip_cancel ha
    · have he' : ¬ Even (wt (pa v') + wt (pb v')) := fun h' => he (hpar.mpr h')
      rw [succS_odd π v he, succS_odd π v' he'] at h
      have ha : pa v = pa v' := by
        have := congrArg pa h
        rwa [pa_flip_od, pa_flip_od] at this
      have hb := congrArg pb h
      rw [pb_flip_od, pb_flip_od, ← ha] at hb
      exact ⟨ha, flip_cancel hb⟩
  rw [← join_pa_pb v, ← join_pa_pb v', hfin.1, hfin.2]

/-- Main theorem of the pair model: a rule `π` on words of length `n` with the three properties
gives the decomposition of `Q_{2n}`. -/
theorem pair_main (n : ℕ) [NeZero n] (π : (Fin n → Bool) → Fin n)
    (hM : ∀ x x' : Fin n → Bool, Even (wt x) → Even (wt x') → flip x (π x) = flip x' (π x') → x = x')
    (hT : ∀ x : Fin n → Bool, Even (wt x) → ∀ i : Fin n, ∃! k : Fin n, π (rot k x) = fsub i k)
    (hH : ∀ y : Fin n → Bool, Relation.EqvGen
      (fun y y' => y' = flip y (idx 0) ∨ (Even (wt y) ∧ y' = flip y (π y))) y (cst n false)) :
    ∃ (u : Fin (2 * n) → Bool) (p : (Q (2 * n)).Walk u u),
    p.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
      (∀ i j, i ≠ j → Disjoint (p.edges.toFinset.image (Sym2.map (act (τ i))))
        (p.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
      ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ p.edges.toFinset.image (Sym2.map (act (τ i))) := by
  have hn : 1 ≤ n := NeZero.pos n
  refine bridge hn (delta π) tau ?_ ?_
  · have hinj := succS_inj π hM
    let σ : Equiv.Perm (Fin (2 * n) → Bool) :=
      Equiv.ofBijective (succS π) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hσ : ∀ v, σ v = succS π v := fun v => rfl
    have LB : ∀ v, σ.SameCycle v (flip v (od (idx (wt (pa v))))) := by
      intro v
      by_cases h : Even (wt (pa v) + wt (pb v))
      · have h1 : ¬ Even (wt (pa (flip v (od (idx (wt (pa v)))))) +
            wt (pb (flip v (od (idx (wt (pa v))))))) := by
          rw [par_flip_od]; exact not_not.mpr h
        have h2 : σ (flip v (od (idx (wt (pa v))))) = v := by
          rw [hσ, succS_odd π _ h1, pa_flip_od, flip_flip]
        have h3 := (Equiv.Perm.SameCycle.refl σ (flip v (od (idx (wt (pa v)))))).apply_right
        rw [h2] at h3
        exact h3.symm
      · have h3 := (Equiv.Perm.SameCycle.refl σ v).apply_right
        rw [hσ, succS_odd π v h] at h3
        exact h3
    have LA : ∀ v, wt (pb v) ≠ 0 → σ.SameCycle v (flip v (ev (idx (wt (pb v))))) := by
      intro v hb
      by_cases h : Even (wt (pa v) + wt (pb v))
      · have h3 := (Equiv.Perm.SameCycle.refl σ v).apply_right
        rw [hσ, succS_even π v h, dirA, if_neg hb] at h3
        exact h3
      · have h1 : Even (wt (pa (flip v (ev (idx (wt (pb v)))))) +
            wt (pb (flip v (ev (idx (wt (pb v))))))) := by
          rw [par_flip_ev]; exact h
        have h2 : σ (flip v (ev (idx (wt (pb v))))) = v := by
          rw [hσ, succS_even π _ h1, pb_flip_ev, dirA, if_neg hb, flip_flip]
        have h3 := (Equiv.Perm.SameCycle.refl σ (flip v (ev (idx (wt (pb v)))))).apply_right
        rw [h2] at h3
        exact h3.symm
    have LM : ∀ v, wt (pb v) = 0 → Even (wt (pa v)) → σ.SameCycle v (flip v (ev (π (pa v)))) := by
      intro v hb ha
      have h : Even (wt (pa v) + wt (pb v)) := by rw [hb, add_zero]; exact ha
      have h3 := (Equiv.Perm.SameCycle.refl σ v).apply_right
      rw [hσ, succS_even π v h, dirA, if_pos hb] at h3
      exact h3
    have hW : ∀ p q : St n, Conn 0 0 p q → σ.SameCycle (join p) (join q) := by
      intro p q hpq
      refine eqvGen_sameCycle σ join ?_ hpq
      rintro ⟨a1, a2⟩ b (rfl | rfl)
      · show σ.SameCycle (join (a1, a2)) (join (tog (wt a2 + 0) a1, a2))
        by_cases hb : wt a2 = 0
        · have e : tog (wt a2 + 0) a1 = a1 := by rw [hb, tog_zero]
          exact (show join (a1, a2) = join (tog (wt a2 + 0) a1, a2) by rw [e]).sameCycle σ
        · have e : tog (wt a2 + 0) a1 = flip a1 (idx (wt a2)) := by
            rw [add_zero]; exact tog_eq_flip _ _ (by omega) (wt_le a2)
          have h1 := LA (join (a1, a2)) (by rw [pb_join]; exact hb)
          rw [pb_join, ← join_flip_fst] at h1
          rw [e]; exact h1
      · show σ.SameCycle (join (a1, a2)) (join (a1, tog (wt a1 + 0) a2))
        by_cases ha : wt a1 = 0
        · have e : tog (wt a1 + 0) a2 = a2 := by rw [ha, tog_zero]
          exact (show join (a1, a2) = join (a1, tog (wt a1 + 0) a2) by rw [e]).sameCycle σ
        · have e : tog (wt a1 + 0) a2 = flip a2 (idx (wt a1)) := by
            rw [add_zero]; exact tog_eq_flip _ _ (by omega) (wt_le a1)
          have h1 := LB (join (a1, a2))
          rw [pa_join, ← join_flip_snd] at h1
          rw [e]; exact h1
    have ha : ∀ y : Fin n → Bool,
        σ.SameCycle (join (y, cst n false)) (join (flip y (idx 0), cst n false)) := by
      intro y
      have h1 := hW _ _ ((lemmaW n).1 y)
      have h2 := LB (join (cst n false, y))
      rw [pa_join, wt_cst_false, ← join_flip_snd] at h2
      have h3 := hW _ _ ((lemmaW n).1 (flip y (idx 0)))
      exact (h1.symm.trans h2).trans h3
    have hb : ∀ y : Fin n → Bool, Even (wt y) →
        σ.SameCycle (join (y, cst n false)) (join (flip y (π y), cst n false)) := by
      intro y hy
      have h1 := LM (join (y, cst n false)) (by rw [pb_join, wt_cst_false]) (by rw [pa_join]; exact hy)
      rw [pa_join, ← join_flip_fst] at h1
      exact h1
    have hc : ∀ y : Fin n → Bool,
        σ.SameCycle (join (y, cst n false)) (join (cst n false, cst n false)) := by
      intro y
      refine eqvGen_sameCycle σ (fun y => join (y, cst n false)) ?_ (hH y)
      rintro a b (rfl | ⟨he, rfl⟩)
      · exact ha a
      · exact hb a he
    have hd : ∀ v, σ.SameCycle v (join (cst n false, cst n false)) := by
      intro v
      obtain ⟨D, hD⟩ := (lemmaW n).2 (pa v, pb v)
      have h1 := hW _ _ hD
      rw [join_pa_pb] at h1
      have h2 := hW _ _ ((lemmaW n).1 D)
      exact (h1.trans h2).trans (hc D)
    intro v w
    obtain ⟨k, hk⟩ := ((hd v).trans (hd w).symm).exists_nat_pow_eq
    refine ⟨k, ?_⟩
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    rfl
  · intro v j
    rcases ev_or_od j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · by_cases hb : wt (pb v) = 0
      · by_cases hpa : Even (wt (pa v))
        · refine (existsUnique_congr fun k => ?_).mpr (hT (pa v) hpa i)
          rw [tau_symm_ev]
          have hpar : Even (wt (pa (v ∘ tau k)) + wt (pb (v ∘ tau k))) := by
            rw [pa_comp_tau, pb_comp_tau, wt_rot, wt_rot, hb, add_zero]; exact hpa
          constructor
          · rintro (h | h)
            · rw [delta_ev_iff] at h
              have h2 := h.2
              rw [dirA, pb_comp_tau, wt_rot, if_pos hb, pa_comp_tau] at h2
              exact h2
            · rw [delta_ev_iff, par_flip_ev] at h
              exact absurd hpar h.1
          · intro h
            left
            rw [delta_ev_iff]
            refine ⟨hpar, ?_⟩
            rw [dirA, pb_comp_tau, wt_rot, if_pos hb, pa_comp_tau]
            exact h
        · have hx : Even (wt (flip (pa v) i)) := by
            have := wt_flip (pa v) i
            rw [Nat.even_iff] at hpa ⊢; omega
          refine (existsUnique_congr fun k => ?_).mpr (hT (flip (pa v) i) hx i)
          rw [tau_symm_ev]
          have hpar : ¬ Even (wt (pa (v ∘ tau k)) + wt (pb (v ∘ tau k))) := by
            rw [pa_comp_tau, pb_comp_tau, wt_rot, wt_rot, hb, add_zero]; exact hpa
          constructor
          · rintro (h | h)
            · rw [delta_ev_iff] at h; exact absurd h.1 hpar
            · rw [delta_ev_iff] at h
              have h2 := h.2
              rw [dirA, pb_flip_ev, pb_comp_tau, wt_rot, if_pos hb, pa_flip_ev, pa_comp_tau,
                flip_rot] at h2
              exact h2
          · intro h
            right
            rw [delta_ev_iff]
            refine ⟨(par_flip_ev _ _).mpr hpar, ?_⟩
            rw [dirA, pb_flip_ev, pb_comp_tau, wt_rot, if_pos hb, pa_flip_ev, pa_comp_tau, flip_rot]
            exact h
      · refine (existsUnique_congr fun k => ?_).mpr (existsUnique_fsub i (idx (wt (pb v))))
        rw [tau_symm_ev]
        constructor
        · rintro (h | h)
          · rw [delta_ev_iff] at h
            have h2 := h.2
            rw [dirA, pb_comp_tau, wt_rot, if_neg hb] at h2
            exact h2
          · rw [delta_ev_iff] at h
            have h2 := h.2
            rw [dirA, pb_flip_ev, pb_comp_tau, wt_rot, if_neg hb] at h2
            exact h2
        · intro h
          by_cases hpar : Even (wt (pa (v ∘ tau k)) + wt (pb (v ∘ tau k)))
          · left; rw [delta_ev_iff]; refine ⟨hpar, ?_⟩
            rw [dirA, pb_comp_tau, wt_rot, if_neg hb]; exact h
          · right; rw [delta_ev_iff]; refine ⟨(par_flip_ev _ _).mpr hpar, ?_⟩
            rw [dirA, pb_flip_ev, pb_comp_tau, wt_rot, if_neg hb]; exact h
    · refine (existsUnique_congr fun k => ?_).mpr (existsUnique_fsub i (idx (wt (pa v))))
      rw [tau_symm_od]
      constructor
      · rintro (h | h)
        · rw [delta_od_iff] at h
          have h2 := h.2
          rw [pa_comp_tau, wt_rot] at h2; exact h2
        · rw [delta_od_iff] at h
          have h2 := h.2
          rw [pa_flip_od, pa_comp_tau, wt_rot] at h2; exact h2
      · intro h
        by_cases hpar : Even (wt (pa (v ∘ tau k)) + wt (pb (v ∘ tau k)))
        · right; rw [delta_od_iff]; refine ⟨fun h' => (par_flip_od _ _).mp h' hpar, ?_⟩
          rw [pa_flip_od, pa_comp_tau, wt_rot]; exact h
        · left; rw [delta_od_iff]; refine ⟨hpar, ?_⟩
          rw [pa_comp_tau, wt_rot]; exact h

end HC

/-! ## part: RankDict -/

open OMA.S_arxiv_2004_02750

namespace HC

/-- flip the low `p` bits -/
def flipLow (p r : ℕ) : ℕ := r / 2 ^ p * 2 ^ p + (2 ^ p - 1 - r % 2 ^ p)
/-- rotate the `n`-bit number `r` right by `p` -/
def rotr (n p r : ℕ) : ℕ := r % 2 ^ p * 2 ^ (n - p) + r / 2 ^ p
def norm (n w : ℕ) : ℕ := if w < 2 ^ (n - 1) then w else 2 ^ n - 1 - w
def psi (n : ℕ) (p : ℕ → ℕ) (r : ℕ) : ℕ := norm n (rotr n (p r) r)
/-- cyclic successor of an index -/
def nx (n i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0
/-- the even word with rank `r` -/
def word (n : ℕ) (r : ℕ) : Fin n → Bool := fun i => r.testBit i.val ^^ r.testBit (nx n i.val)

theorem testBit_flipLow (p r j : ℕ) :
    (flipLow p r).testBit j = (decide (j < p) ^^ r.testBit j) := by
  unfold flipLow
  have hpos := Nat.two_pow_pos p
  have hs : 2 ^ p - 1 - r % 2 ^ p < 2 ^ p := by omega
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hs]
  by_cases h : j < p
  · rw [if_pos h]
    have e : 2 ^ p - 1 - r % 2 ^ p = 2 ^ p - (r % 2 ^ p + 1) := by omega
    rw [e, Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ hpos), Nat.testBit_mod_two_pow]
    simp [h]
  · rw [if_neg h, Nat.testBit_div_two_pow]
    have e : j - p + p = j := by omega
    simp [h, e]

theorem flipLow_lt {m p r : ℕ} (hp : p ≤ m) (hr : r < 2 ^ m) : flipLow p r < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_flipLow]
  have h1 : r.testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hi))
  have h2 : ¬ i < p := by omega
  simp [h1, h2]

theorem testBit_rotr {n p r : ℕ} (hp : p ≤ n) (hr : r < 2 ^ n) (j : ℕ) :
    (rotr n p r).testBit j =
      if j < n - p then r.testBit (j + p) else (decide (j - (n - p) < p) && r.testBit (j - (n - p))) := by
  unfold rotr
  have hq : r / 2 ^ p < 2 ^ (n - p) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p), ← Nat.pow_add]
    have e : n - p + p = n := by omega
    rw [e]; exact hr
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hq]
  by_cases h : j < n - p
  · rw [if_pos h, if_pos h, Nat.testBit_div_two_pow]
  · rw [if_neg h, if_neg h, Nat.testBit_mod_two_pow]

theorem rotr_lt {n p r : ℕ} (hp : p ≤ n) (hr : r < 2 ^ n) : rotr n p r < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_rotr hp hr, if_neg (by omega)]
  have h2 : ¬ i - (n - p) < p := by omega
  simp [h2]

theorem tb_rotr {n p r : ℕ} (hp : p ≤ n) (hr : r < 2 ^ n) (j : ℕ) (hj : j < n) :
    (rotr n p r).testBit j = r.testBit (if j + p < n then j + p else j + p - n) := by
  rw [testBit_rotr hp hr]
  by_cases h : j + p < n
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]
    have e : j - (n - p) = j + p - n := by omega
    rw [e, decide_eq_true (show j + p - n < p by omega), Bool.true_and]

theorem norm_lt {n w : ℕ} (hn : 1 ≤ n) (hw : w < 2 ^ n) : norm n w < 2 ^ (n - 1) := by
  have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  unfold norm
  split_ifs with h
  · exact h
  · omega

theorem word_inj {n r r' : ℕ} (hr : r < 2 ^ (n - 1)) (hr' : r' < 2 ^ (n - 1))
    (h : word n r = word n r') : r = r' := by
  apply Nat.eq_of_testBit_eq
  have hbig : ∀ i, n - 1 ≤ i → r.testBit i = r'.testBit i := by
    intro i hi
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr this), Nat.testBit_lt_two_pow (lt_of_lt_of_le hr' this)]
  have key : ∀ d j, j + d = n - 1 → r.testBit j = r'.testBit j := by
    intro d
    induction d with
    | zero => intro j hj; exact hbig j (by omega)
    | succ d ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      have h2 : (r.testBit j ^^ r.testBit (nx n j)) = (r'.testBit j ^^ r'.testBit (nx n j)) :=
        congrFun h ⟨j, by omega⟩
      have hnx : nx n j = j + 1 := by unfold nx; rw [if_pos (by omega)]
      rw [hnx, h1] at h2
      cases hh : r.testBit j <;> cases hh' : r'.testBit j <;> simp_all
  intro i
  by_cases hi : i ≤ n - 1
  · exact key (n - 1 - i) i (by omega)
  · exact hbig i (by omega)

theorem word_even (n r : ℕ) [NeZero n] : Even (wt (word n r)) := by
  have hn := NeZero.pos n
  have h1 : wt (word n r) + 2 * (∑ i : Fin n, (r.testBit i.val && r.testBit (nx n i.val)).toNat) =
      (∑ i : Fin n, (r.testBit i.val).toNat) + ∑ i : Fin n, (r.testBit (nx n i.val)).toNat := by
    unfold wt word
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases r.testBit i.val <;> cases r.testBit (nx n i.val) <;> rfl
  have h2 : ∑ i : Fin n, (r.testBit (nx n i.val)).toNat = ∑ i : Fin n, (r.testBit i.val).toNat := by
    have hc : ∀ i : Fin n, nx n i.val = (faddPerm (⟨if 1 < n then 1 else 0, by split_ifs <;> omega⟩ : Fin n) i).val := by
      intro i
      have := i.isLt
      simp only [nx, faddPerm, fadd, Equiv.coe_fn_mk]
      split_ifs <;> omega
    rw [← Equiv.sum_comp (faddPerm (⟨if 1 < n then 1 else 0, by split_ifs <;> omega⟩ : Fin n))
      (fun i : Fin n => (r.testBit i.val).toNat)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hc i])
  rw [h2] at h1
  rw [Nat.even_iff]; omega

theorem card_even (n : ℕ) [NeZero n] :
    (Finset.univ.filter fun x : Fin n → Bool => Even (wt x)).card = 2 ^ (n - 1) := by
  have h1 : (Finset.univ.filter fun x : Fin n → Bool => Even (wt x)).card =
      (Finset.univ.filter fun x : Fin n → Bool => ¬ Even (wt x)).card := by
    apply Finset.card_bij (fun x _ => flip x (idx 0))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have := wt_flip x (idx 0)
      rw [Nat.even_iff] at hx ⊢; omega
    · intro x _ y _ h; exact flip_cancel h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨flip y (idx 0), ?_, flip_flip y _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := wt_flip y (idx 0)
      rw [Nat.even_iff] at hy ⊢; omega
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun x => Even (wt x))
  rw [← h1, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn := NeZero.pos n
    rw [← Nat.pow_succ']; congr 1; omega
  omega

theorem exists_rank (n : ℕ) [NeZero n] (x : Fin n → Bool) (hx : Even (wt x)) :
    ∃ r, r < 2 ^ (n - 1) ∧ word n r = x := by
  let g : Fin (2 ^ (n - 1)) → {x : Fin n → Bool // Even (wt x)} :=
    fun r => ⟨word n r.val, word_even n r.val⟩
  have hinj : Function.Injective g := by
    intro r r' h
    exact Fin.ext (word_inj r.isLt r'.isLt (congrArg Subtype.val h))
  have hcard : Fintype.card (Fin (2 ^ (n - 1))) = Fintype.card {x : Fin n → Bool // Even (wt x)} := by
    rw [Fintype.card_fin, Fintype.card_subtype, card_even]
  have hbij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hcard⟩
  obtain ⟨r, hr⟩ := hbij.2 ⟨x, hx⟩
  exact ⟨r.val, r.isLt, congrArg Subtype.val hr⟩

theorem word_flipLow (n : ℕ) [NeZero n] {p r : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ n - 1) :
    word n (flipLow p r) = flip (flip (word n r) (idx p)) (idx 0) := by
  have hn := NeZero.pos n
  have hv0 : (idx 0 : Fin n).val = n - 1 := by simp [idx]
  have hvp : (idx p : Fin n).val = p - 1 := by simp only [idx]; split_ifs <;> omega
  have hne : ¬ (idx 0 : Fin n) = idx p := by
    intro h; have := congrArg Fin.val h; rw [hv0, hvp] at this; omega
  funext i
  have hi := i.isLt
  by_cases hA : i = idx 0
  · subst hA
    rw [flip_apply, if_pos rfl, flip_apply, if_neg hne]
    simp only [word, testBit_flipLow]
    have e1 : nx n (idx 0 : Fin n).val = 0 := by unfold nx; rw [if_neg (by omega)]
    have d1 : decide ((idx 0 : Fin n).val < p) = false := decide_eq_false (by omega)
    have d2 : decide (nx n (idx 0 : Fin n).val < p) = true := decide_eq_true (by omega)
    rw [d1, d2]
    cases r.testBit (idx 0 : Fin n).val <;> cases r.testBit (nx n (idx 0 : Fin n).val) <;> rfl
  · by_cases hB : i = idx p
    · subst hB
      rw [flip_apply, if_neg hA, flip_apply, if_pos rfl]
      simp only [word, testBit_flipLow]
      have e1 : nx n (idx p : Fin n).val = p := by unfold nx; rw [if_pos (by omega)]; omega
      have d1 : decide ((idx p : Fin n).val < p) = true := decide_eq_true (by omega)
      have d2 : decide (nx n (idx p : Fin n).val < p) = false := decide_eq_false (by omega)
      rw [d1, d2]
      cases r.testBit (idx p : Fin n).val <;> cases r.testBit (nx n (idx p : Fin n).val) <;> rfl
    · rw [flip_apply, if_neg hA, flip_apply, if_neg hB]
      simp only [word, testBit_flipLow]
      have h1 : i.val ≠ n - 1 := fun h => hA (Fin.ext (by rw [hv0]; exact h))
      have h2 : i.val ≠ p - 1 := fun h => hB (Fin.ext (by rw [hvp]; exact h))
      have e1 : nx n i.val = i.val + 1 := by unfold nx; rw [if_pos (by omega)]
      have d : decide (i.val < p) = decide (nx n i.val < p) := by
        rw [e1]
        by_cases h : i.val < p
        · rw [decide_eq_true h, decide_eq_true (by omega)]
        · rw [decide_eq_false h, decide_eq_false (by omega)]
      rw [d]
      cases decide (nx n i.val < p) <;> cases r.testBit i.val <;> cases r.testBit (nx n i.val) <;> rfl

theorem word_norm (n : ℕ) [NeZero n] {w : ℕ} (hw : w < 2 ^ n) : word n (norm n w) = word n w := by
  have hn := NeZero.pos n
  unfold norm
  split_ifs with h
  · rfl
  · funext i
    have hi := i.isLt
    have hnx : nx n i.val < n := by unfold nx; split_ifs <;> omega
    simp only [word]
    have e : 2 ^ n - 1 - w = 2 ^ n - (w + 1) := by omega
    rw [e, Nat.testBit_two_pow_sub_succ hw, Nat.testBit_two_pow_sub_succ hw,
      decide_eq_true hi, decide_eq_true hnx]
    cases w.testBit i.val <;> cases w.testBit (nx n i.val) <;> rfl

theorem word_rotr (n : ℕ) [NeZero n] {p r : ℕ} (hp : p < n) (hr : r < 2 ^ n) :
    word n (rotr n p r) = rot ⟨p, hp⟩ (word n r) := by
  have hn := NeZero.pos n
  funext i
  have hi := i.isLt
  have hnx : nx n i.val < n := by unfold nx; split_ifs <;> omega
  simp only [word, rot, fadd]
  rw [tb_rotr (le_of_lt hp) hr _ hi, tb_rotr (le_of_lt hp) hr _ hnx]
  have e : (if nx n i.val + p < n then nx n i.val + p else nx n i.val + p - n) =
      nx n (if i.val + p < n then i.val + p else i.val + p - n) := by
    unfold nx; split_ifs <;> omega
  rw [e]

end HC

/-! ## part: RankMain -/

open OMA.S_arxiv_2004_02750

namespace HC

theorem fadd_assoc {n : ℕ} (i a b : Fin n) : fadd (fadd i a) b = fadd i (fadd a b) := by
  apply Fin.ext
  have := i.isLt; have := a.isLt; have := b.isLt
  simp only [fadd]
  split_ifs <;> omega

theorem rot_rot {n : ℕ} (a b : Fin n) (x : Fin n → Bool) : rot a (rot b x) = rot (fadd a b) x := by
  funext i
  simp only [rot, fadd_assoc]

theorem word_zero (n : ℕ) : word n 0 = cst n false := by
  funext i
  simp [word, cst]

/-- A rule in rank coordinates with the single-orbit property and injective views gives the
decomposition of `Q_{2n}`. -/
theorem rank_main (n : ℕ) (hn : 2 ≤ n) (p : ℕ → ℕ)
    (hR : ∀ r, r < 2 ^ (n - 1) → 1 ≤ p r ∧ p r ≤ n - 1)
    (hH1 : ∀ r, r < 2 ^ (n - 1) → ∃ k, (fun r => flipLow (p r) r)^[k] 0 = r)
    (hH2 : ∃ k, (fun r => flipLow (p r) r)^[k + 1] 0 = 0)
    (hT : ∀ r, r < 2 ^ (n - 1) → ∀ r', r' < 2 ^ (n - 1) → psi n p r = psi n p r' → r = r') :
    ∃ (u : Fin (2 * n) → Bool) (q : (Q (2 * n)).Walk u u),
    q.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
      (∀ i j, i ≠ j → Disjoint (q.edges.toFinset.image (Sym2.map (act (τ i))))
        (q.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
      ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ q.edges.toFinset.image (Sym2.map (act (τ i))) := by
  haveI : NeZero n := ⟨by omega⟩
  classical
  have hfl : ∀ r, r < 2 ^ (n - 1) → flipLow (p r) r < 2 ^ (n - 1) :=
    fun r hr => flipLow_lt (hR r hr).2 hr
  have hit : ∀ k, (fun r => flipLow (p r) r)^[k] 0 < 2 ^ (n - 1) := by
    intro k
    induction k with
    | zero => exact Nat.two_pow_pos _
    | succ k ih => rw [Function.iterate_succ_apply']; exact hfl _ ih
  have hfinj : ∀ r, r < 2 ^ (n - 1) → ∀ r', r' < 2 ^ (n - 1) →
      flipLow (p r) r = flipLow (p r') r' → r = r' := by
    have hsurj : Function.Surjective
        (fun r : Fin (2 ^ (n - 1)) => (⟨flipLow (p r.val) r.val, hfl _ r.isLt⟩ : Fin (2 ^ (n - 1)))) := by
      intro r
      obtain ⟨k, hk⟩ := hH1 r.val r.isLt
      cases k with
      | zero =>
        obtain ⟨k2, hk2⟩ := hH2
        refine ⟨⟨(fun r => flipLow (p r) r)^[k2] 0, hit k2⟩, Fin.ext ?_⟩
        rw [Function.iterate_succ_apply'] at hk2
        show flipLow (p ((fun r => flipLow (p r) r)^[k2] 0)) ((fun r => flipLow (p r) r)^[k2] 0) = r.val
        rw [hk2]; exact hk
      | succ k =>
        refine ⟨⟨(fun r => flipLow (p r) r)^[k] 0, hit k⟩, Fin.ext ?_⟩
        rw [Function.iterate_succ_apply'] at hk
        exact hk
    have hinj := Finite.injective_iff_surjective.mpr hsurj
    intro r hr r' hr' h
    have := @hinj ⟨r, hr⟩ ⟨r', hr'⟩ (Fin.ext h)
    exact congrArg Fin.val this
  have hex : ∀ x : Fin n → Bool, Even (wt x) → ∃ r, r < 2 ^ (n - 1) ∧ word n r = x := exists_rank n
  let rk : (Fin n → Bool) → ℕ := fun x => if h : Even (wt x) then Classical.choose (hex x h) else 0
  have hrk : ∀ x, Even (wt x) → rk x < 2 ^ (n - 1) ∧ word n (rk x) = x := by
    intro x hx
    have e : rk x = Classical.choose (hex x hx) := dif_pos hx
    rw [e]
    exact Classical.choose_spec (hex x hx)
  have hrkw : ∀ r, r < 2 ^ (n - 1) → rk (word n r) = r := by
    intro r hr
    have h := hrk (word n r) (word_even n r)
    exact word_inj h.1 hr h.2
  refine pair_main n (fun x => idx (p (rk x))) ?_ ?_ ?_
  · intro x x' hx hx' h
    obtain ⟨h1, h2⟩ := hrk x hx
    obtain ⟨h1', h2'⟩ := hrk x' hx'
    have e : word n (flipLow (p (rk x)) (rk x)) = word n (flipLow (p (rk x')) (rk x')) := by
      rw [word_flipLow n (hR _ h1).1 (hR _ h1).2, word_flipLow n (hR _ h1').1 (hR _ h1').2, h2, h2']
      exact congrArg (fun z => flip z (idx 0)) h
    have e2 := word_inj (hfl _ h1) (hfl _ h1') e
    have e3 := hfinj _ h1 _ h1' e2
    calc x = word n (rk x) := h2.symm
      _ = word n (rk x') := by rw [e3]
      _ = x' := h2'
  · intro x hx i
    have hg : Function.Injective (fun k : Fin n => fadd (idx (p (rk (rot k x)))) k) := by
      intro k k' hkk0
      have hkk : fadd (idx (p (rk (rot k x)))) k = fadd (idx (p (rk (rot k' x)))) k' := hkk0
      have ek : Even (wt (rot k x)) := by rw [wt_rot]; exact hx
      have ek' : Even (wt (rot k' x)) := by rw [wt_rot]; exact hx
      obtain ⟨h1, h2⟩ := hrk _ ek
      obtain ⟨h1', h2'⟩ := hrk _ ek'
      obtain ⟨hp1, hp2⟩ := hR _ h1
      obtain ⟨hp1', hp2'⟩ := hR _ h1'
      have hlt : ∀ r, r < 2 ^ (n - 1) → r < 2 ^ n := fun r hr =>
        lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hw : ∀ (k : Fin n) (hpn : p (rk (rot k x)) < n), rk (rot k x) < 2 ^ (n - 1) →
          word n (rk (rot k x)) = rot k x →
          word n (psi n p (rk (rot k x))) = rot (fadd ⟨p (rk (rot k x)), hpn⟩ k) x := by
        intro k hpn hr hwd
        unfold psi
        rw [word_norm n (rotr_lt (le_of_lt hpn) (hlt _ hr)), word_rotr n hpn (hlt _ hr), hwd, rot_rot]
      have hpn : p (rk (rot k x)) < n := by omega
      have hpn' : p (rk (rot k' x)) < n := by omega
      have e1 : fadd (⟨p (rk (rot k x)), hpn⟩ : Fin n) k = fadd ⟨p (rk (rot k' x)), hpn'⟩ k' := by
        have hv := congrArg Fin.val hkk
        apply Fin.ext
        have := k.isLt; have := k'.isLt
        simp only [fadd, idx] at hv ⊢
        split_ifs at hv ⊢ <;> omega
      have e2 : word n (psi n p (rk (rot k x))) = word n (psi n p (rk (rot k' x))) := by
        rw [hw k hpn h1 h2, hw k' hpn' h1' h2', e1]
      have hpsi : ∀ r, r < 2 ^ (n - 1) → p r < n → psi n p r < 2 ^ (n - 1) := fun r hr hpr =>
        norm_lt (by omega) (rotr_lt (le_of_lt hpr) (hlt _ hr))
      have e3 := word_inj (hpsi _ h1 hpn) (hpsi _ h1' hpn') e2
      have e4 := hT _ h1 _ h1' e3
      have e5 : rot k x = rot k' x := by rw [← h2, ← h2', e4]
      rw [e5] at hkk
      have hv := congrArg Fin.val hkk
      apply Fin.ext
      have := k.isLt; have := k'.isLt
      have := (idx (p (rk (rot k' x))) : Fin n).isLt
      simp only [fadd] at hv
      split_ifs at hv <;> omega
    have hb := Finite.injective_iff_bijective.mp hg
    refine (existsUnique_congr fun k => ?_).mp (hb.existsUnique i)
    exact ⟨fun h => by rw [← h, fsub_fadd], fun h => by rw [h, fadd_fsub]⟩
  · have hπ : ∀ r, r < 2 ^ (n - 1) → idx (p (rk (word n r))) = (idx (p r) : Fin n) := fun r hr => by
      rw [hrkw r hr]
    have hstep : ∀ r, r < 2 ^ (n - 1) → Relation.EqvGen
        (fun y y' : Fin n → Bool => y' = flip y (idx 0) ∨ (Even (wt y) ∧ y' = flip y (idx (p (rk y)))))
        (word n r) (word n (flipLow (p r) r)) := by
      intro r hr
      rw [word_flipLow n (hR r hr).1 (hR r hr).2]
      refine Relation.EqvGen.trans _ (flip (word n r) (idx (p r))) _ ?_ ?_
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨word_even n r, by rw [hπ r hr]⟩)
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    have heven : ∀ k, Relation.EqvGen
        (fun y y' : Fin n → Bool => y' = flip y (idx 0) ∨ (Even (wt y) ∧ y' = flip y (idx (p (rk y)))))
        (word n ((fun r => flipLow (p r) r)^[k] 0)) (cst n false) := by
      intro k
      induction k with
      | zero => rw [Function.iterate_zero_apply, word_zero]; exact Relation.EqvGen.refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hstep _ (hit k))) ih
    intro y
    by_cases hy : Even (wt y)
    · obtain ⟨h1, h2⟩ := hrk y hy
      obtain ⟨k, hk⟩ := hH1 _ h1
      have h3 := heven k
      rw [hk, h2] at h3
      exact h3
    · have hy' : Even (wt (flip y (idx 0))) := by
        have := wt_flip y (idx 0)
        rw [Nat.even_iff] at hy ⊢; omega
      obtain ⟨h1, h2⟩ := hrk _ hy'
      obtain ⟨k, hk⟩ := hH1 _ h1
      have h3 := heven k
      rw [hk, h2] at h3
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)) h3

end HC

/-! ## part: Checkers -/

open OMA.S_arxiv_2004_02750

namespace HC

/-- `firstRet f k r`: the orbit of `r` first reaches `0` after exactly `k` steps -/
def firstRet (f : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, r => r == 0
  | k + 1, r => r != 0 && firstRet f k (f r)

theorem firstRet_iff (f : ℕ → ℕ) : ∀ (k r : ℕ),
    firstRet f k r = true ↔ (∀ j, j < k → f^[j] r ≠ 0) ∧ f^[k] r = 0
  | 0, r => by simp [firstRet]
  | k + 1, r => by
    rw [firstRet, Bool.and_eq_true, firstRet_iff f k (f r)]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, h2⟩
      intro j hj
      cases j with
      | zero => simpa using h0
      | succ j => exact h1 j (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun j hj => h1 (j + 1) (by omega), h2⟩
      have := h1 0 (by omega)
      simpa using this

theorem orbit_of_firstRet (f : ℕ → ℕ) (N : ℕ) (hN : 0 < N) (hlt : ∀ r, r < N → f r < N)
    (h : firstRet f (N - 1) (f 0) = true) :
    (∀ r, r < N → ∃ k, f^[k] 0 = r) ∧ ∃ k, f^[k + 1] 0 = 0 := by
  rw [firstRet_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hret : f^[N] 0 = 0 := by
    have e : N = (N - 1) + 1 := by omega
    rw [e, Function.iterate_succ_apply]; exact h2
  have hne : ∀ i, 0 < i → i < N → f^[i] 0 ≠ 0 := by
    intro i hi hiN
    have h3 := h1 (i - 1) (by omega)
    rw [← Function.iterate_succ_apply, show (i - 1).succ = i by omega] at h3
    exact h3
  have hlt' : ∀ i, f^[i] 0 < N := by
    intro i
    induction i with
    | zero => exact hN
    | succ i ih => rw [Function.iterate_succ_apply']; exact hlt _ ih
  have hcross : ∀ i j, i < j → j < N → f^[i] 0 = f^[j] 0 → False := by
    intro i j hij hj h3
    have e : f^[N - j + i] 0 = 0 := by
      rw [Function.iterate_add_apply, h3, ← Function.iterate_add_apply,
        show N - j + j = N by omega]
      exact hret
    exact hne (N - j + i) (by omega) (by omega) e
  have hinj : Function.Injective (fun i : Fin N => (⟨f^[i.val] 0, hlt' i.val⟩ : Fin N)) := by
    intro i j hij
    have hij' : f^[i.val] 0 = f^[j.val] 0 := congrArg Fin.val hij
    have := i.isLt; have := j.isLt
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt2 | hlt2
    · exact hcross _ _ hlt2 (by omega) hij'
    · exact hcross _ _ hlt2 (by omega) hij'.symm
  have hsurj := Finite.injective_iff_surjective.mp hinj
  refine ⟨fun r hr => ?_, ⟨N - 1, by rw [show N - 1 + 1 = N by omega]; exact hret⟩⟩
  obtain ⟨i, hi⟩ := hsurj ⟨r, hr⟩
  exact ⟨i.val, congrArg Fin.val hi⟩

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, P => P k && allBelow k P

theorem allBelow_iff (P : ℕ → Bool) : ∀ k, allBelow k P = true ↔ ∀ r, r < k → P r = true
  | 0 => by simp [allBelow]
  | k + 1 => by
    rw [allBelow, Bool.and_eq_true, allBelow_iff P k]
    constructor
    · rintro ⟨h0, h1⟩ r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | h
      · exact h1 r h
      · rw [h]; exact h0
    · intro h; exact ⟨h k (by omega), fun r hr => h r (by omega)⟩

/-- injectivity check with a bit mask of the values seen so far -/
def injAcc (g : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, r, acc => !acc.testBit (g r) && injAcc g k (r + 1) (acc ||| 2 ^ g r)

theorem injAcc_sound (g : ℕ → ℕ) : ∀ (k r acc : ℕ),
    (∀ z, acc.testBit z = true ↔ ∃ r', r' < r ∧ g r' = z) →
    (∀ a, a < r → ∀ b, b < r → g a = g b → a = b) →
    injAcc g k r acc = true → ∀ a, a < r + k → ∀ b, b < r + k → g a = g b → a = b
  | 0, r, acc => fun _ hinj _ => by simpa using hinj
  | k + 1, r, acc => fun hacc hinj h => by
    rw [injAcc, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    have h0' : ¬ ∃ r', r' < r ∧ g r' = g r := by
      rw [← hacc]; simpa using h0
    have hrec := injAcc_sound g k (r + 1) (acc ||| 2 ^ g r) (by
      intro z
      rw [Nat.testBit_or, Bool.or_eq_true, hacc, Nat.testBit_two_pow]
      constructor
      · rintro (⟨r', hr', rfl⟩ | hz)
        · exact ⟨r', by omega, rfl⟩
        · exact ⟨r, by omega, by simpa using hz⟩
      · rintro ⟨r', hr', rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | h
        · exact Or.inl ⟨r', h, rfl⟩
        · right; rw [h]; simp) (by
      intro a ha b hb hab
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha' <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact hinj a ha' b hb' hab
      · exfalso; subst hb'; exact h0' ⟨a, ha', hab⟩
      · exfalso; subst ha'; exact h0' ⟨b, hb', hab.symm⟩
      · rw [ha', hb']) h1
    intro a ha b hb
    exact hrec a (by omega) b (by omega)

def chkR (n : ℕ) (p : ℕ → ℕ) : Bool :=
  allBelow (2 ^ (n - 1)) (fun r => decide (1 ≤ p r) && decide (p r ≤ n - 1))
def chkH (n : ℕ) (p : ℕ → ℕ) : Bool :=
  firstRet (fun r => flipLow (p r) r) (2 ^ (n - 1) - 1) (flipLow (p 0) 0)
def chkT (n : ℕ) (p : ℕ → ℕ) : Bool := injAcc (psi n p) (2 ^ (n - 1)) 0 0

theorem chkT_sound (n : ℕ) (p : ℕ → ℕ) (h : chkT n p = true) :
    ∀ r, r < 2 ^ (n - 1) → ∀ r', r' < 2 ^ (n - 1) → psi n p r = psi n p r' → r = r' := by
  have := injAcc_sound (psi n p) (2 ^ (n - 1)) 0 0 (by simp) (by intro a ha; omega) h
  intro r hr r' hr'
  exact this r (by omega) r' (by omega)

/-- the kernel-checkable form of `rank_main` (the view condition is still a hypothesis) -/
theorem rank_check (n : ℕ) (hn : 2 ≤ n) (p : ℕ → ℕ) (h1 : chkR n p = true) (h2 : chkH n p = true)
    (hT : ∀ r, r < 2 ^ (n - 1) → ∀ r', r' < 2 ^ (n - 1) → psi n p r = psi n p r' → r = r') :
    ∃ (u : Fin (2 * n) → Bool) (q : (Q (2 * n)).Walk u u),
    q.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
      (∀ i j, i ≠ j → Disjoint (q.edges.toFinset.image (Sym2.map (act (τ i))))
        (q.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
      ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ q.edges.toFinset.image (Sym2.map (act (τ i))) := by
  have hR : ∀ r, r < 2 ^ (n - 1) → 1 ≤ p r ∧ p r ≤ n - 1 := by
    intro r hr
    have := (allBelow_iff _ _).mp h1 r hr
    simpa using this
  have hlt : ∀ r, r < 2 ^ (n - 1) → flipLow (p r) r < 2 ^ (n - 1) := fun r hr => flipLow_lt (hR r hr).2 hr
  obtain ⟨hH1, hH2⟩ := orbit_of_firstRet (fun r => flipLow (p r) r) (2 ^ (n - 1)) (Nat.two_pow_pos _) hlt h2
  exact rank_main n hn p hR hH1 hH2 hT

/-- table lookup: hexadecimal digit `r` of `T` -/
def tabP (T : ℕ) (r : ℕ) : ℕ := T / 16 ^ r % 16

end HC

/-! ## part: Tables -/

open OMA.S_arxiv_2004_02750

namespace HC

/-- the statement for a fixed `n` -/
def Goal (n : ℕ) : Prop :=
  ∃ (u : Fin (2 * n) → Bool) (q : (Q (2 * n)).Walk u u),
    q.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
      (∀ i j, i ≠ j → Disjoint (q.edges.toFinset.image (Sym2.map (act (τ i))))
        (q.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
      ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ q.edges.toFinset.image (Sym2.map (act (τ i)))

theorem goal_of_table (n : ℕ) (hn : 2 ≤ n) (T : ℕ) (h1 : chkR n (tabP T) = true)
    (h2 : chkH n (tabP T) = true) (h3 : chkT n (tabP T) = true) : Goal n :=
  rank_check n hn (tabP T) h1 h2 (chkT_sound n (tabP T) h3)

def T6 : ℕ := 0x13553352514131215232345254122245

set_option maxRecDepth 100000 in
theorem goal6 : Goal 6 :=
  goal_of_table 6 (by norm_num) T6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T7 : ℕ := 0x1455266532144425133636652554223543154613634216554216126243353553

set_option maxRecDepth 100000 in
theorem goal7 : Goal 7 :=
  goal_of_table 7 (by norm_num) T7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T8 : ℕ := 0x53142477512425261362546413377552247563724446311423372145326234565773223332663275235427566242344114414423147675152725421633616622

set_option maxRecDepth 100000 in
theorem goal8 : Goal 8 :=
  goal_of_table 8 (by norm_num) T8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T9 : ℕ := 0x3678333167848374757552684113768478181463473636425147748285654147482663776786823321288187156683228772274821687242447286278288443374727461553621371217187668175834587186288234287575844336858886738273875177811861683344133452567787771215238566848256658644215276

set_option maxRecDepth 100000 in
theorem goal9 : Goal 9 :=
  goal_of_table 9 (by norm_num) T9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T10 : ℕ := 0x12493273767497894349512652763242928274193775363164368686789357297835357139866149854255941694229952438475189268671785527398761252776735795144321488456659594347416144376671447846972292884123956875217816823776881296966127855165615315683116829593563796454457998677921252686262845243289662153261243719539687799178844278936483847579618742693439334697982547542661572257197232535276225278244528459976551322336413433495769389856453689815137117983325526758668277957951519935849948815938649271232461935634276361475843316743

set_option maxRecDepth 100000 in
theorem goal10 : Goal 10 :=
  goal_of_table 10 (by norm_num) T10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T11 : ℕ := 0x1337917546384553a6a6794833918578893369432155288766a13944a593285656a198229616156465759859756182822987258877521337aa477376258969a38aa467318a2185a159a73212931a561694798a558174259a812728a98937a99738a7682a1917a3212694787422a982649581412944a62577a1197531163267173aaa73a79428631815437a974715563a45253614a66a7a5592375aa9755233a74476415a6986638631991761929238215123198a383676528a71724993718527774a5713a472aa393915a8a467368a695546149319962696a6756677158274a4329397869aa7a64255185212154a794878566716352a9676351559381aa55185517378559776825358a8996a84486aa1a3a9269867132383155483447881921a21aa53617a44a5271a635623436121998367751331a477921677716979a229a41845625921a421346816752199743584237126486215864741a812a54369a927a5832374a36a71295a1492a922875887672a336419699a1a4252288175943843364a783824a4716164a4267368126536736788a2aa77144235734627342364a6aa29592544a1a991199553788a984621249a476466a3279441a12127825a91566512518552373672613a3852166a9a2762a6559a527aa62781247929146452a312639843334271aa37277171313662698491572417aa66894335368356239491

set_option maxRecDepth 100000 in
theorem goal11 : Goal 11 :=
  goal_of_table 11 (by norm_num) T11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end HC

/-! ## part: UniformA -/

open OMA.S_arxiv_2004_02750

namespace HC

/-- base rule: number of trailing ones plus one (with fuel) -/
def p0f : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, r => if r % 2 = 0 then 1 else p0f fuel (r / 2) + 1

theorem exists_trail (r : ℕ) : ∃ k u, r = u * 2 ^ (k + 1) + (2 ^ k - 1) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases h : r % 2 = 0
    · exact ⟨0, r / 2, by simp; omega⟩
    · obtain ⟨k, u, hk⟩ := ih (r / 2) (by omega)
      refine ⟨k + 1, u, ?_⟩
      have hp := Nat.two_pow_pos k
      have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have e2 : u * 2 ^ (k + 1 + 1) = 2 * (u * 2 ^ (k + 1)) := by rw [pow_succ]; ring
      omega

theorem p0f_spec : ∀ (k fuel u : ℕ), k ≤ fuel → p0f fuel (u * 2 ^ (k + 1) + (2 ^ k - 1)) = k + 1
  | 0, fuel, u, _ => by
    cases fuel with
    | zero => rfl
    | succ f => simp [p0f]
  | k + 1, fuel, u, h => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hp := Nat.two_pow_pos k
      have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have e2 : u * 2 ^ (k + 1 + 1) = 2 * (u * 2 ^ (k + 1)) := by rw [pow_succ]; ring
      have hdiv : (u * 2 ^ (k + 1 + 1) + (2 ^ (k + 1) - 1)) / 2 = u * 2 ^ (k + 1) + (2 ^ k - 1) := by
        omega
      rw [p0f, if_neg (by omega), hdiv, p0f_spec k f u (by omega)]

theorem flipLow_eq {p r q s P : ℕ} (hP : 2 ^ p = P) (h : r = q * P + s) (hs : s < P) :
    flipLow p r = q * P + (P - 1 - s) := by
  subst hP
  have hpos := Nat.two_pow_pos p
  have hd : r / 2 ^ p = q ∧ r % 2 ^ p = s := by
    rw [Nat.div_mod_unique hpos]; exact ⟨by rw [h]; ring, hs⟩
  unfold flipLow; rw [hd.1, hd.2]

theorem rotr_eq {n p r q s P Q : ℕ} (hP : 2 ^ p = P) (hQ : 2 ^ (n - p) = Q) (h : r = q * P + s)
    (hs : s < P) : rotr n p r = s * Q + q := by
  subst hP; subst hQ
  have hpos := Nat.two_pow_pos p
  have hd : r / 2 ^ p = q ∧ r % 2 ^ p = s := by
    rw [Nat.div_mod_unique hpos]; exact ⟨by rw [h]; ring, hs⟩
  unfold rotr; rw [hd.1, hd.2]

/-- structure of a generic point below the maximum, and the value of the base view there -/
theorem base_struct (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r < 2 ^ (n - 1) - 1) :
    ∃ k A u, k + 2 ≤ n ∧ A = 2 ^ (n - 2 - k) ∧ 2 ^ (n - 1) = 2 ^ (k + 1) * A ∧ u < A ∧
      r = u * 2 ^ (k + 1) + (2 ^ k - 1) ∧ p0f n r = k + 1 ∧
      flipLow (k + 1) r = r + 1 ∧ rotr n (k + 1) r = 2 ^ (n - 1) - 2 * A + u := by
  obtain ⟨k, u, hk⟩ := exists_trail r
  have hpk := Nat.two_pow_pos k
  have hk1 : k < n - 1 := by
    have : 2 ^ k < 2 ^ (n - 1) := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have eX : 2 ^ (n - 1) = 2 ^ (k + 1) * 2 ^ (n - 2 - k) := by
    rw [← pow_add]; congr 1; omega
  have hA := Nat.two_pow_pos (n - 2 - k)
  have hu : u < 2 ^ (n - 2 - k) := by
    by_contra hcon
    have h1 : 2 ^ (k + 1) * 2 ^ (n - 2 - k) ≤ u * 2 ^ (k + 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hs : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
  refine ⟨k, 2 ^ (n - 2 - k), u, by omega, rfl, eX, hu, hk, ?_, ?_, ?_⟩
  · rw [hk]; exact p0f_spec k n u (by omega)
  · rw [flipLow_eq rfl hk hs]; omega
  · have eQ : 2 ^ (n - (k + 1)) = 2 * 2 ^ (n - 2 - k) := by
      rw [← pow_succ']; congr 1; omega
    rw [rotr_eq rfl eQ hk hs]
    have e3 : (2 ^ k - 1) * (2 * 2 ^ (n - 2 - k)) = 2 ^ (n - 1) - 2 * 2 ^ (n - 2 - k) := by
      rw [Nat.sub_mul, one_mul, eX, e1]; ring_nf
    rw [e3]

theorem psi0_val (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r < 2 ^ (n - 1) - 1) :
    ∃ k A u, k + 2 ≤ n ∧ A = 2 ^ (n - 2 - k) ∧ 2 * A ≤ 2 ^ (n - 1) ∧ u < A ∧
      r = u * 2 ^ (k + 1) + (2 ^ k - 1) ∧ psi n (p0f n) r = 2 ^ (n - 1) - 2 * A + u := by
  obtain ⟨k, A, u, h1, h2, h3, h4, h5, h6, _, h8⟩ := base_struct n hn r hr
  have hpk := Nat.two_pow_pos k
  have hA : 0 < A := by rw [h2]; exact Nat.two_pow_pos _
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h9 : 2 * A ≤ 2 ^ (n - 1) := by rw [h3, e1]; nlinarith [hpk, hA]
  refine ⟨k, A, u, h1, h2, h9, h4, h5, ?_⟩
  unfold psi norm
  rw [h6, h8, if_pos (by omega)]

theorem psi0_lt (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r < 2 ^ (n - 1) - 1) :
    psi n (p0f n) r < 2 ^ (n - 1) - 1 := by
  obtain ⟨k, A, u, _, _, h3, h4, _, h6⟩ := psi0_val n hn r hr
  rw [h6]; omega

theorem psi0_inj (n : ℕ) (hn : 2 ≤ n) (r r' : ℕ) (hr : r < 2 ^ (n - 1) - 1) (hr' : r' < 2 ^ (n - 1) - 1)
    (h : psi n (p0f n) r = psi n (p0f n) r') : r = r' := by
  obtain ⟨k, A, u, h1, h2, h3, h4, h5, h6⟩ := psi0_val n hn r hr
  obtain ⟨k', A', u', h1', h2', h3', h4', h5', h6'⟩ := psi0_val n hn r' hr'
  rw [h6, h6'] at h
  have hmono : ∀ a b : ℕ, a < b → b + 2 ≤ n → 2 * 2 ^ (n - 2 - b) ≤ 2 ^ (n - 2 - a) := by
    intro a b hab hb
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · have := hmono k k' hlt h1'
    rw [← h2, ← h2'] at this
    omega
  · subst heq
    have hAA : A = A' := by rw [h2, h2']
    subst hAA
    have huu : u = u' := by omega
    rw [h5, h5', huu]
  · have := hmono k' k hgt h1
    rw [← h2, ← h2'] at this
    omega

/-- the base view is a bijection of the points below the maximum -/
theorem psi0_surj (n : ℕ) (hn : 2 ≤ n) (z : ℕ) (hz : z < 2 ^ (n - 1) - 1) :
    ∃ x, x < 2 ^ (n - 1) - 1 ∧ psi n (p0f n) x = z := by
  have hinj : Function.Injective (fun r : Fin (2 ^ (n - 1) - 1) =>
      (⟨psi n (p0f n) r.val, psi0_lt n hn r.val r.isLt⟩ : Fin (2 ^ (n - 1) - 1))) := by
    intro r r' h
    exact Fin.ext (psi0_inj n hn r.val r'.val r.isLt r'.isLt (congrArg Fin.val h))
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hinj ⟨z, hz⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

end HC

/-! ## part: UniformB -/

open OMA.S_arxiv_2004_02750

namespace HC

/-- the uniform rule for `n ≥ 12` -/
def pU (n r : ℕ) : ℕ :=
  if r = 0 then 2 else
  if r = 1 then n - 2 else
  if r = 2 then 2 else
  if r = 8 then 5 else
  if r = 13 then 4 else
  if r = 22 then 5 else
  if r = 104 then 10 else
  if r = 113 then 7 else
  if r = 918 then 10 else
  if r = 176 * 2 ^ (n - 12) then n - 2 else
  if r = 640 * 2 ^ (n - 12) - 16 then n - 1 else
  if r = 832 * 2 ^ (n - 12) then n - 4 else
  if r = 848 * 2 ^ (n - 12) - 2 then n - 2 else
  if r = 960 * 2 ^ (n - 12) - 2 then n - 4 else
  if r = 1024 * 2 ^ (n - 12) - 127 then 4 else
  if r = 1024 * 2 ^ (n - 12) - 115 then n - 2 else
  if r = 1024 * 2 ^ (n - 12) - 3 then 7 else
  if r = 1408 * 2 ^ (n - 12) then n - 5 else
  if r = 1408 * 2 ^ (n - 12) + 14 then n - 1 else
  if r = 1536 * 2 ^ (n - 12) - 2 then n - 5 else
  if r = 2048 * 2 ^ (n - 12) - 1 then n - 1 else
  p0f n r

def fU (n r : ℕ) : ℕ := flipLow (pU n r) r

/-- the points where the uniform rule is the base rule -/
def NS (n r : ℕ) : Prop :=
  r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 8 ∧ r ≠ 13 ∧ r ≠ 22 ∧ r ≠ 104 ∧ r ≠ 113 ∧ r ≠ 918 ∧ r ≠ 176 * 2 ^ (n - 12) ∧ r ≠ 640 * 2 ^ (n - 12) - 16 ∧ r ≠ 832 * 2 ^ (n - 12) ∧ r ≠ 848 * 2 ^ (n - 12) - 2 ∧ r ≠ 960 * 2 ^ (n - 12) - 2 ∧ r ≠ 1024 * 2 ^ (n - 12) - 127 ∧ r ≠ 1024 * 2 ^ (n - 12) - 115 ∧ r ≠ 1024 * 2 ^ (n - 12) - 3 ∧ r ≠ 1408 * 2 ^ (n - 12) ∧ r ≠ 1408 * 2 ^ (n - 12) + 14 ∧ r ≠ 1536 * 2 ^ (n - 12) - 2 ∧ r ≠ 2048 * 2 ^ (n - 12) - 1

theorem pU_ns {n r : ℕ} (h : NS n r) : pU n r = p0f n r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  unfold pU
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_neg h17, if_neg h18, if_neg h19, if_neg h20]

theorem pows {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) :
    2 ^ n = 4096 * T ∧ 2 ^ (n - 1) = 2048 * T ∧ 2 ^ (n - 2) = 1024 * T ∧ 2 ^ (n - 4) = 256 * T ∧
    2 ^ (n - 5) = 128 * T ∧ 2 ^ (n - 7) = 32 * T ∧ 2 ^ (n - 10) = 4 * T := by
  subst hT
  have key : ∀ d c : ℕ, n - c = (n - 12) + d → 2 ^ (n - c) = 2 ^ d * 2 ^ (n - 12) := by
    intro d c h; rw [h, pow_add, mul_comm]
  have h0 := key 12 0 (by omega)
  have h1 := key 11 1 (by omega)
  have h2 := key 10 2 (by omega)
  have h4 := key 8 4 (by omega)
  have h5 := key 7 5 (by omega)
  have h7 := key 5 7 (by omega)
  have h10 := key 2 10 (by omega)
  norm_num at h0 h1 h2 h4 h5 h7 h10
  exact ⟨h0, h1, h2, h4, h5, h7, h10⟩

theorem p0f_even (n c u : ℕ) (h : c = 2 * u) : p0f n c = 1 := by
  cases n with
  | zero => rfl
  | succ m => rw [p0f, if_pos (by omega)]

theorem p0f_odd1 (n c u : ℕ) (hn : 1 ≤ n) (h : c = 4 * u + 1) : p0f n c = 2 := by
  cases n with
  | zero => omega
  | succ m => rw [p0f, if_neg (by omega), p0f_even m (c / 2) u (by omega)]

theorem pU_s0 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (0) = 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_pos rfl]

theorem fU_s0 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (0) = 3 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 2) (r := 0) (q := 0) (s := 0) (P := 4) (show 2 ^ 2 = 4 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s0 hT]
  omega

theorem psiU_s0 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (0) = 0 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 2) (r := 0) (q := 0) (s := 0) (P := 4) (Q := 1024 * T) (show 2 ^ 2 = 4 by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [pU_s0 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s1 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (1) = n - 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_pos rfl]

theorem fU_s1 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (1) = 1024 * T - 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 2) (r := 1) (q := 0) (s := 1) (P := 1024 * T) e2 (by omega) (by omega)
  unfold fU
  rw [pU_s1 hT]
  omega

theorem psiU_s1 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (1) = 4 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 2) (r := 1) (q := 0) (s := 1) (P := 1024 * T) (Q := 4) e2 (show 2 ^ (n - (n - 2)) = 4 by rw [show n - (n - 2) = 2 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s1 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s2 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (2) = 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s2 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (2) = 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 2) (r := 2) (q := 0) (s := 2) (P := 4) (show 2 ^ 2 = 4 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s2 hT]
  omega

theorem psiU_s2 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (2) = 2048 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 2) (r := 2) (q := 0) (s := 2) (P := 4) (Q := 1024 * T) (show 2 ^ 2 = 4 by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [pU_s2 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s3 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (8) = 5 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s3 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (8) = 23 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 5) (r := 8) (q := 0) (s := 8) (P := 32) (show 2 ^ 5 = 32 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s3 hT]
  omega

theorem psiU_s3 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (8) = 1024 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 5) (r := 8) (q := 0) (s := 8) (P := 32) (Q := 128 * T) (show 2 ^ 5 = 32 by norm_num) e5 (by omega) (by omega)
  unfold psi norm
  rw [pU_s3 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s4 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (13) = 4 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s4 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (13) = 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 4) (r := 13) (q := 0) (s := 13) (P := 16) (show 2 ^ 4 = 16 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s4 hT]
  omega

theorem psiU_s4 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (13) = 768 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 4) (r := 13) (q := 0) (s := 13) (P := 16) (Q := 256 * T) (show 2 ^ 4 = 16 by norm_num) e4 (by omega) (by omega)
  unfold psi norm
  rw [pU_s4 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s5 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (22) = 5 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s5 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (22) = 9 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 5) (r := 22) (q := 0) (s := 22) (P := 32) (show 2 ^ 5 = 32 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s5 hT]
  omega

theorem psiU_s5 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (22) = 1280 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 5) (r := 22) (q := 0) (s := 22) (P := 32) (Q := 128 * T) (show 2 ^ 5 = 32 by norm_num) e5 (by omega) (by omega)
  unfold psi norm
  rw [pU_s5 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s6 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (104) = 10 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s6 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (104) = 919 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 10) (r := 104) (q := 0) (s := 104) (P := 1024) (show 2 ^ 10 = 1024 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s6 hT]
  omega

theorem psiU_s6 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (104) = 416 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 10) (r := 104) (q := 0) (s := 104) (P := 1024) (Q := 4 * T) (show 2 ^ 10 = 1024 by norm_num) e10 (by omega) (by omega)
  unfold psi norm
  rw [pU_s6 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s7 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (113) = 7 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s7 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (113) = 14 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 7) (r := 113) (q := 0) (s := 113) (P := 128) (show 2 ^ 7 = 128 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s7 hT]
  omega

theorem psiU_s7 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (113) = 480 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 7) (r := 113) (q := 0) (s := 113) (P := 128) (Q := 32 * T) (show 2 ^ 7 = 128 by norm_num) e7 (by omega) (by omega)
  unfold psi norm
  rw [pU_s7 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s8 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (918) = 10 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s8 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (918) = 105 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 10) (r := 918) (q := 0) (s := 918) (P := 1024) (show 2 ^ 10 = 1024 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s8 hT]
  omega

theorem psiU_s8 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (918) = 424 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 10) (r := 918) (q := 0) (s := 918) (P := 1024) (Q := 4 * T) (show 2 ^ 10 = 1024 by norm_num) e10 (by omega) (by omega)
  unfold psi norm
  rw [pU_s8 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s9 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (176 * T) = n - 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s9 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (176 * T) = 848 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 2) (r := 176 * T) (q := 0) (s := 176 * T) (P := 1024 * T) e2 (by omega) (by omega)
  unfold fU
  rw [pU_s9 hT]
  omega

theorem psiU_s9 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (176 * T) = 704 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 2) (r := 176 * T) (q := 0) (s := 176 * T) (P := 1024 * T) (Q := 4) e2 (show 2 ^ (n - (n - 2)) = 4 by rw [show n - (n - 2) = 2 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s9 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s10 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (640 * T - 16) = n - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s10 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (640 * T - 16) = 1408 * T + 15 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 1) (r := 640 * T - 16) (q := 0) (s := 640 * T - 16) (P := 2048 * T) e1 (by omega) (by omega)
  unfold fU
  rw [pU_s10 hT]
  omega

theorem psiU_s10 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (640 * T - 16) = 1280 * T - 32 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 1) (r := 640 * T - 16) (q := 0) (s := 640 * T - 16) (P := 2048 * T) (Q := 2) e1 (show 2 ^ (n - (n - 1)) = 2 by rw [show n - (n - 1) = 1 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s10 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s11 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (832 * T) = n - 4 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s11 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (832 * T) = 960 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 4) (r := 832 * T) (q := 3) (s := 64 * T) (P := 256 * T) e4 (by omega) (by omega)
  unfold fU
  rw [pU_s11 hT]
  omega

theorem psiU_s11 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (832 * T) = 1024 * T + 3 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 4) (r := 832 * T) (q := 3) (s := 64 * T) (P := 256 * T) (Q := 16) e4 (show 2 ^ (n - (n - 4)) = 16 by rw [show n - (n - 4) = 4 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s11 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s12 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (848 * T - 2) = n - 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s12 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (848 * T - 2) = 176 * T + 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 2) (r := 848 * T - 2) (q := 0) (s := 848 * T - 2) (P := 1024 * T) e2 (by omega) (by omega)
  unfold fU
  rw [pU_s12 hT]
  omega

theorem psiU_s12 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (848 * T - 2) = 704 * T + 7 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 2) (r := 848 * T - 2) (q := 0) (s := 848 * T - 2) (P := 1024 * T) (Q := 4) e2 (show 2 ^ (n - (n - 2)) = 4 by rw [show n - (n - 2) = 2 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s12 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s13 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (960 * T - 2) = n - 4 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s13 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (960 * T - 2) = 832 * T + 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 4) (r := 960 * T - 2) (q := 3) (s := 192 * T - 2) (P := 256 * T) e4 (by omega) (by omega)
  unfold fU
  rw [pU_s13 hT]
  omega

theorem psiU_s13 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (960 * T - 2) = 1024 * T + 28 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 4) (r := 960 * T - 2) (q := 3) (s := 192 * T - 2) (P := 256 * T) (Q := 16) e4 (show 2 ^ (n - (n - 4)) = 16 by rw [show n - (n - 4) = 4 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s13 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s14 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (1024 * T - 127) = 4 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s14 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (1024 * T - 127) = 1024 * T - 114 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 4) (r := 1024 * T - 127) (q := 64 * T - 8) (s := 1) (P := 16) (show 2 ^ 4 = 16 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s14 hT]
  omega

theorem psiU_s14 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (1024 * T - 127) = 320 * T - 8 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 4) (r := 1024 * T - 127) (q := 64 * T - 8) (s := 1) (P := 16) (Q := 256 * T) (show 2 ^ 4 = 16 by norm_num) e4 (by omega) (by omega)
  unfold psi norm
  rw [pU_s14 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s15 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (1024 * T - 115) = n - 2 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s15 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (1024 * T - 115) = 114 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 2) (r := 1024 * T - 115) (q := 0) (s := 1024 * T - 115) (P := 1024 * T) e2 (by omega) (by omega)
  unfold fU
  rw [pU_s15 hT]
  omega

theorem psiU_s15 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (1024 * T - 115) = 459 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 2) (r := 1024 * T - 115) (q := 0) (s := 1024 * T - 115) (P := 1024 * T) (Q := 4) e2 (show 2 ^ (n - (n - 2)) = 4 by rw [show n - (n - 2) = 2 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s15 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s16 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (1024 * T - 3) = 7 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s16 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (1024 * T - 3) = 1024 * T - 126 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := 7) (r := 1024 * T - 3) (q := 8 * T - 1) (s := 125) (P := 128) (show 2 ^ 7 = 128 by norm_num) (by omega) (by omega)
  unfold fU
  rw [pU_s16 hT]
  omega

theorem psiU_s16 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (1024 * T - 3) = 88 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := 7) (r := 1024 * T - 3) (q := 8 * T - 1) (s := 125) (P := 128) (Q := 32 * T) (show 2 ^ 7 = 128 by norm_num) e7 (by omega) (by omega)
  unfold psi norm
  rw [pU_s16 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s17 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (1408 * T) = n - 5 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s17 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (1408 * T) = 1536 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 5) (r := 1408 * T) (q := 11) (s := 0) (P := 128 * T) e5 (by omega) (by omega)
  unfold fU
  rw [pU_s17 hT]
  omega

theorem psiU_s17 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (1408 * T) = 11 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 5) (r := 1408 * T) (q := 11) (s := 0) (P := 128 * T) (Q := 32) e5 (show 2 ^ (n - (n - 5)) = 32 by rw [show n - (n - 5) = 5 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s17 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s18 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (1408 * T + 14) = n - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s18 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (1408 * T + 14) = 640 * T - 15 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 1) (r := 1408 * T + 14) (q := 0) (s := 1408 * T + 14) (P := 2048 * T) e1 (by omega) (by omega)
  unfold fU
  rw [pU_s18 hT]
  omega

theorem psiU_s18 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (1408 * T + 14) = 1280 * T - 29 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 1) (r := 1408 * T + 14) (q := 0) (s := 1408 * T + 14) (P := 2048 * T) (Q := 2) e1 (show 2 ^ (n - (n - 1)) = 2 by rw [show n - (n - 1) = 1 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s18 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s19 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (1536 * T - 2) = n - 5 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s19 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (1536 * T - 2) = 1408 * T + 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 5) (r := 1536 * T - 2) (q := 11) (s := 128 * T - 2) (P := 128 * T) e5 (by omega) (by omega)
  unfold fU
  rw [pU_s19 hT]
  omega

theorem psiU_s19 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (1536 * T - 2) = 52 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 5) (r := 1536 * T - 2) (q := 11) (s := 128 * T - 2) (P := 128 * T) (Q := 32) e5 (show 2 ^ (n - (n - 5)) = 32 by rw [show n - (n - 5) = 5 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s19 hT, e, e1, e0]
  split_ifs <;> omega

theorem pU_s20 {n T : ℕ} (hT : T = 2 ^ (n - 12)) : pU n (2048 * T - 1) = n - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  subst hT
  unfold pU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fU_s20 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : fU n (2048 * T - 1) = 0 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := flipLow_eq (p := n - 1) (r := 2048 * T - 1) (q := 0) (s := 2048 * T - 1) (P := 2048 * T) e1 (by omega) (by omega)
  unfold fU
  rw [pU_s20 hT]
  omega

theorem psiU_s20 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (pU n) (2048 * T - 1) = 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have e := rotr_eq (n := n) (p := n - 1) (r := 2048 * T - 1) (q := 0) (s := 2048 * T - 1) (P := 2048 * T) (Q := 2) e1 (show 2 ^ (n - (n - 1)) = 2 by rw [show n - (n - 1) = 1 by omega]; norm_num) (by omega) (by omega)
  unfold psi norm
  rw [pU_s20 hT, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s0 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (0) = 0 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (0) (0) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 0) (q := 0) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s1 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (1) = 1024 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_odd1 n (1) (0) (by omega) (by omega)
  have e := rotr_eq (n := n) (p := 2) (r := 1) (q := 0) (s := 1) (P := 4) (Q := 1024 * T) (by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s2 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (2) = 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (2) (1) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 2) (q := 1) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s3 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (8) = 4 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (8) (4) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 8) (q := 4) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s4 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (13) = 1024 * T + 3 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_odd1 n (13) (3) (by omega) (by omega)
  have e := rotr_eq (n := n) (p := 2) (r := 13) (q := 3) (s := 1) (P := 4) (Q := 1024 * T) (by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s5 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (22) = 11 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (22) (11) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 22) (q := 11) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s6 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (104) = 52 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (104) (52) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 104) (q := 52) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s7 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (113) = 1024 * T + 28 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_odd1 n (113) (28) (by omega) (by omega)
  have e := rotr_eq (n := n) (p := 2) (r := 113) (q := 28) (s := 1) (P := 4) (Q := 1024 * T) (by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s8 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (918) = 459 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (918) (459) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 918) (q := 459) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s9 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (176 * T) = 88 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (176 * T) (88 * T) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 176 * T) (q := 88 * T) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s10 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (640 * T - 16) = 320 * T - 8 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (640 * T - 16) (320 * T - 8) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 640 * T - 16) (q := 320 * T - 8) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s11 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (832 * T) = 416 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (832 * T) (416 * T) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 832 * T) (q := 416 * T) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s12 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (848 * T - 2) = 424 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (848 * T - 2) (424 * T - 1) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 848 * T - 2) (q := 424 * T - 1) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s13 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (960 * T - 2) = 480 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (960 * T - 2) (480 * T - 1) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 960 * T - 2) (q := 480 * T - 1) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s14 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (1024 * T - 127) = 1280 * T - 32 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_odd1 n (1024 * T - 127) (256 * T - 32) (by omega) (by omega)
  have e := rotr_eq (n := n) (p := 2) (r := 1024 * T - 127) (q := 256 * T - 32) (s := 1) (P := 4) (Q := 1024 * T) (by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s15 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (1024 * T - 115) = 1280 * T - 29 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_odd1 n (1024 * T - 115) (256 * T - 29) (by omega) (by omega)
  have e := rotr_eq (n := n) (p := 2) (r := 1024 * T - 115) (q := 256 * T - 29) (s := 1) (P := 4) (Q := 1024 * T) (by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s16 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (1024 * T - 3) = 1280 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_odd1 n (1024 * T - 3) (256 * T - 1) (by omega) (by omega)
  have e := rotr_eq (n := n) (p := 2) (r := 1024 * T - 3) (q := 256 * T - 1) (s := 1) (P := 4) (Q := 1024 * T) (by norm_num) e2 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s17 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (1408 * T) = 704 * T := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (1408 * T) (704 * T) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 1408 * T) (q := 704 * T) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s18 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (1408 * T + 14) = 704 * T + 7 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (1408 * T + 14) (704 * T + 7) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 1408 * T + 14) (q := 704 * T + 7) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem psi0_s19 {n T : ℕ} (hn : 12 ≤ n) (hT : T = 2 ^ (n - 12)) : psi n (p0f n) (1536 * T - 2) = 768 * T - 1 := by
  have h1 : 1 ≤ T := by rw [hT]; exact Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  have hp := p0f_even n (1536 * T - 2) (768 * T - 1) (by omega)
  have e := rotr_eq (n := n) (p := 1) (r := 1536 * T - 2) (q := 768 * T - 1) (s := 0) (P := 2) (Q := 2048 * T) (by norm_num) e1 (by omega) (by omega)
  unfold psi norm
  rw [hp, e, e1, e0]
  split_ifs <;> omega

theorem ns_or (n r : ℕ) : NS n r ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 8 ∨ r = 13 ∨ r = 22 ∨ r = 104 ∨ r = 113 ∨ r = 918 ∨ r = 176 * 2 ^ (n - 12) ∨ r = 640 * 2 ^ (n - 12) - 16 ∨ r = 832 * 2 ^ (n - 12) ∨ r = 848 * 2 ^ (n - 12) - 2 ∨ r = 960 * 2 ^ (n - 12) - 2 ∨ r = 1024 * 2 ^ (n - 12) - 127 ∨ r = 1024 * 2 ^ (n - 12) - 115 ∨ r = 1024 * 2 ^ (n - 12) - 3 ∨ r = 1408 * 2 ^ (n - 12) ∨ r = 1408 * 2 ^ (n - 12) + 14 ∨ r = 1536 * 2 ^ (n - 12) - 2 ∨ r = 2048 * 2 ^ (n - 12) - 1 := by
  by_cases h0 : r = 0
  · exact Or.inr (Or.inl h0)
  by_cases h1 : r = 1
  · exact Or.inr (Or.inr (Or.inl h1))
  by_cases h2 : r = 2
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  by_cases h3 : r = 8
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  by_cases h4 : r = 13
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
  by_cases h5 : r = 22
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
  by_cases h6 : r = 104
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))))
  by_cases h7 : r = 113
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))
  by_cases h8 : r = 918
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))))
  by_cases h9 : r = 176 * 2 ^ (n - 12)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))))
  by_cases h10 : r = 640 * 2 ^ (n - 12) - 16
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))))
  by_cases h11 : r = 832 * 2 ^ (n - 12)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))))))))))
  by_cases h12 : r = 848 * 2 ^ (n - 12) - 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))))))
  by_cases h13 : r = 960 * 2 ^ (n - 12) - 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))))))))))
  by_cases h14 : r = 1024 * 2 ^ (n - 12) - 127
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14)))))))))))))))
  by_cases h15 : r = 1024 * 2 ^ (n - 12) - 115
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))))))))))))
  by_cases h16 : r = 1024 * 2 ^ (n - 12) - 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16)))))))))))))))))
  by_cases h17 : r = 1408 * 2 ^ (n - 12)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17))))))))))))))))))
  by_cases h18 : r = 1408 * 2 ^ (n - 12) + 14
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18)))))))))))))))))))
  by_cases h19 : r = 1536 * 2 ^ (n - 12) - 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))))))))))))))))))
  by_cases h20 : r = 2048 * 2 ^ (n - 12) - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h20)))))))))))))))))))))
  exact Or.inl ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem pU_range {n : ℕ} (hn : 12 ≤ n) (r : ℕ) (hr : r < 2 ^ (n - 1)) : 1 ≤ pU n r ∧ pU n r ≤ n - 1 := by
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn (rfl : 2 ^ (n - 12) = 2 ^ (n - 12))
  rcases ns_or n r with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hlast := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨k, A, u, hk, _, _, _, _, h6, _, _⟩ := base_struct n (by omega) r (by omega)
    rw [pU_ns h, h6]; omega
  · rw [h, pU_s0 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s1 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s2 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s3 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s4 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s5 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s6 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s7 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s8 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s9 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s10 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s11 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s12 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s13 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s14 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s15 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s16 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s17 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s18 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s19 (n := n) (T := 2 ^ (n - 12)) rfl]; omega
  · rw [h, pU_s20 (n := n) (T := 2 ^ (n - 12)) rfl]; omega

theorem psiU_surj {n : ℕ} (hn : 12 ≤ n) (z : ℕ) (hz : z < 2 ^ (n - 1)) :
    ∃ r, r < 2 ^ (n - 1) ∧ psi n (pU n) r = z := by
  have hT : 2 ^ (n - 12) = 2 ^ (n - 12) := rfl
  have h1 : 1 ≤ 2 ^ (n - 12) := Nat.two_pow_pos _
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn hT
  by_cases hz' : z = 2 ^ (n - 1) - 1
  · have a := psiU_s2 hn hT
    exact ⟨2, by omega, by omega⟩
  obtain ⟨x, hx, hxz⟩ := psi0_surj n (by omega) z (by omega)
  by_cases h0 : x = 0
  · have a := psiU_s0 hn hT
    have b := psi0_s0 hn hT
    rw [h0] at hxz
    exact ⟨0, by omega, by omega⟩
  by_cases h1 : x = 1
  · have a := psiU_s3 hn hT
    have b := psi0_s1 hn hT
    rw [h1] at hxz
    exact ⟨8, by omega, by omega⟩
  by_cases h2 : x = 2
  · have a := psiU_s20 hn hT
    have b := psi0_s2 hn hT
    rw [h2] at hxz
    exact ⟨2048 * 2 ^ (n - 12) - 1, by omega, by omega⟩
  by_cases h3 : x = 8
  · have a := psiU_s1 hn hT
    have b := psi0_s3 hn hT
    rw [h3] at hxz
    exact ⟨1, by omega, by omega⟩
  by_cases h4 : x = 13
  · have a := psiU_s11 hn hT
    have b := psi0_s4 hn hT
    rw [h4] at hxz
    exact ⟨832 * 2 ^ (n - 12), by omega, by omega⟩
  by_cases h5 : x = 22
  · have a := psiU_s17 hn hT
    have b := psi0_s5 hn hT
    rw [h5] at hxz
    exact ⟨1408 * 2 ^ (n - 12), by omega, by omega⟩
  by_cases h6 : x = 104
  · have a := psiU_s19 hn hT
    have b := psi0_s6 hn hT
    rw [h6] at hxz
    exact ⟨1536 * 2 ^ (n - 12) - 2, by omega, by omega⟩
  by_cases h7 : x = 113
  · have a := psiU_s13 hn hT
    have b := psi0_s7 hn hT
    rw [h7] at hxz
    exact ⟨960 * 2 ^ (n - 12) - 2, by omega, by omega⟩
  by_cases h8 : x = 918
  · have a := psiU_s15 hn hT
    have b := psi0_s8 hn hT
    rw [h8] at hxz
    exact ⟨1024 * 2 ^ (n - 12) - 115, by omega, by omega⟩
  by_cases h9 : x = 176 * 2 ^ (n - 12)
  · have a := psiU_s16 hn hT
    have b := psi0_s9 hn hT
    rw [h9] at hxz
    exact ⟨1024 * 2 ^ (n - 12) - 3, by omega, by omega⟩
  by_cases h10 : x = 640 * 2 ^ (n - 12) - 16
  · have a := psiU_s14 hn hT
    have b := psi0_s10 hn hT
    rw [h10] at hxz
    exact ⟨1024 * 2 ^ (n - 12) - 127, by omega, by omega⟩
  by_cases h11 : x = 832 * 2 ^ (n - 12)
  · have a := psiU_s6 hn hT
    have b := psi0_s11 hn hT
    rw [h11] at hxz
    exact ⟨104, by omega, by omega⟩
  by_cases h12 : x = 848 * 2 ^ (n - 12) - 2
  · have a := psiU_s8 hn hT
    have b := psi0_s12 hn hT
    rw [h12] at hxz
    exact ⟨918, by omega, by omega⟩
  by_cases h13 : x = 960 * 2 ^ (n - 12) - 2
  · have a := psiU_s7 hn hT
    have b := psi0_s13 hn hT
    rw [h13] at hxz
    exact ⟨113, by omega, by omega⟩
  by_cases h14 : x = 1024 * 2 ^ (n - 12) - 127
  · have a := psiU_s10 hn hT
    have b := psi0_s14 hn hT
    rw [h14] at hxz
    exact ⟨640 * 2 ^ (n - 12) - 16, by omega, by omega⟩
  by_cases h15 : x = 1024 * 2 ^ (n - 12) - 115
  · have a := psiU_s18 hn hT
    have b := psi0_s15 hn hT
    rw [h15] at hxz
    exact ⟨1408 * 2 ^ (n - 12) + 14, by omega, by omega⟩
  by_cases h16 : x = 1024 * 2 ^ (n - 12) - 3
  · have a := psiU_s5 hn hT
    have b := psi0_s16 hn hT
    rw [h16] at hxz
    exact ⟨22, by omega, by omega⟩
  by_cases h17 : x = 1408 * 2 ^ (n - 12)
  · have a := psiU_s9 hn hT
    have b := psi0_s17 hn hT
    rw [h17] at hxz
    exact ⟨176 * 2 ^ (n - 12), by omega, by omega⟩
  by_cases h18 : x = 1408 * 2 ^ (n - 12) + 14
  · have a := psiU_s12 hn hT
    have b := psi0_s18 hn hT
    rw [h18] at hxz
    exact ⟨848 * 2 ^ (n - 12) - 2, by omega, by omega⟩
  by_cases h19 : x = 1536 * 2 ^ (n - 12) - 2
  · have a := psiU_s4 hn hT
    have b := psi0_s19 hn hT
    rw [h19] at hxz
    exact ⟨13, by omega, by omega⟩
  have hns : NS n x := ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, by omega⟩
  refine ⟨x, by omega, ?_⟩
  unfold psi at hxz ⊢
  rw [pU_ns hns]; exact hxz

theorem psiU_inj {n : ℕ} (hn : 12 ≤ n) :
    ∀ r, r < 2 ^ (n - 1) → ∀ r', r' < 2 ^ (n - 1) → psi n (pU n) r = psi n (pU n) r' → r = r' := by
  have hlt : ∀ r, r < 2 ^ (n - 1) → psi n (pU n) r < 2 ^ (n - 1) := by
    intro r hr
    have h2 : r < 2 ^ n := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact norm_lt (by omega) (rotr_lt (by have := (pU_range hn r hr).2; omega) h2)
  have hsurj : Function.Surjective (fun r : Fin (2 ^ (n - 1)) =>
      (⟨psi n (pU n) r.val, hlt r.val r.isLt⟩ : Fin (2 ^ (n - 1)))) := by
    intro z
    obtain ⟨r, hr, h⟩ := psiU_surj hn z.val z.isLt
    exact ⟨⟨r, hr⟩, Fin.ext h⟩
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  intro r hr r' hr' h
  exact congrArg Fin.val (@hinj ⟨r, hr⟩ ⟨r', hr'⟩ (Fin.ext h))

theorem fU_ns {n r : ℕ} (hn : 12 ≤ n) (hr : r < 2 ^ (n - 1)) (h : NS n r) : fU n r = r + 1 := by
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows hn (rfl : 2 ^ (n - 12) = 2 ^ (n - 12))
  have hlast := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨k, A, u, _, _, _, _, _, h6, h7, _⟩ := base_struct n (by omega) r (by omega)
  unfold fU
  rw [pU_ns h, h6, h7]

theorem arcU {n : ℕ} (hn : 12 ≤ n) : ∀ (d a : ℕ), a + d < 2 ^ (n - 1) →
    (∀ r, a ≤ r → r < a + d → NS n r) → (fU n)^[d] a = a + d
  | 0, a, _, _ => rfl
  | d + 1, a, hb, hns => by
    rw [Function.iterate_succ_apply, fU_ns hn (by omega) (hns a (le_refl a) (by omega)),
      arcU hn d (a + 1) (by omega) (fun r h1 h2 => hns r (by omega) (by omega))]
    omega

/-- reachability along the rule -/
def Reach (n a b : ℕ) : Prop := ∃ k, (fU n)^[k] a = b

theorem Reach.trans {n a b c : ℕ} (h1 : Reach n a b) (h2 : Reach n b c) : Reach n a c := by
  obtain ⟨k1, rfl⟩ := h1; obtain ⟨k2, rfl⟩ := h2
  exact ⟨k2 + k1, Function.iterate_add_apply _ _ _ _⟩

theorem Reach.step (n a : ℕ) : Reach n a (fU n a) := ⟨1, rfl⟩

theorem Reach.arc {n : ℕ} (hn : 12 ≤ n) (a b : ℕ) (hab : a ≤ b) (hb : b < 2 ^ (n - 1))
    (hns : ∀ r, a ≤ r → r < b → NS n r) : Reach n a b :=
  ⟨b - a, by rw [arcU hn (b - a) a (by omega) (fun r h1 h2 => hns r h1 (by omega))]; omega⟩

theorem gap0 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 2 < r) (h2 : r ≤ 8) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (0) := ⟨0, rfl⟩
  have hs := Reach.step n (0)
  rw [fU_s0 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap1 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 22 < r) (h2 : r ≤ 104) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (8) := gap0 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (8)
  rw [fU_s3 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap2 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 918 < r) (h2 : r ≤ 176 * T) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (104) := gap1 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (104)
  rw [fU_s6 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap3 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 848 * T - 2 < r) (h2 : r ≤ 960 * T - 2) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (176 * T) := gap2 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (176 * T)
  rw [fU_s9 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap4 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 832 * T < r) (h2 : r ≤ 848 * T - 2) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (960 * T - 2) := gap3 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (960 * T - 2)
  rw [fU_s13 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap5 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 176 * T < r) (h2 : r ≤ 640 * T - 16) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (848 * T - 2) := gap4 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (848 * T - 2)
  rw [fU_s12 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap6 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 1408 * T + 14 < r) (h2 : r ≤ 1536 * T - 2) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (640 * T - 16) := gap5 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (640 * T - 16)
  rw [fU_s10 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap7 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 1408 * T < r) (h2 : r ≤ 1408 * T + 14) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (1536 * T - 2) := gap6 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (1536 * T - 2)
  rw [fU_s19 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap8 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 640 * T - 16 < r) (h2 : r ≤ 832 * T) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (1408 * T + 14) := gap7 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (1408 * T + 14)
  rw [fU_s18 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap9 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 960 * T - 2 < r) (h2 : r ≤ 1024 * T - 127) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (832 * T) := gap8 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (832 * T)
  rw [fU_s11 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap10 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 1024 * T - 115 < r) (h2 : r ≤ 1024 * T - 3) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (1024 * T - 127) := gap9 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (1024 * T - 127)
  rw [fU_s14 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap11 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 1024 * T - 127 < r) (h2 : r ≤ 1024 * T - 115) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (1024 * T - 3) := gap10 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (1024 * T - 3)
  rw [fU_s16 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap12 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 113 < r) (h2 : r ≤ 918) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (1024 * T - 115) := gap11 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (1024 * T - 115)
  rw [fU_s15 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap13 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 104 < r) (h2 : r ≤ 113) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (918) := gap12 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (918)
  rw [fU_s8 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap14 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 13 < r) (h2 : r ≤ 22) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (113) := gap13 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (113)
  rw [fU_s7 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap15 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 8 < r) (h2 : r ≤ 13) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (22) := gap14 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (22)
  rw [fU_s5 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap16 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 1 < r) (h2 : r ≤ 2) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (13) := gap15 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (13)
  rw [fU_s4 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap17 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 0 < r) (h2 : r ≤ 1) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (2) := gap16 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (2)
  rw [fU_s2 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap18 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 1024 * T - 3 < r) (h2 : r ≤ 1408 * T) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (1) := gap17 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (1)
  rw [fU_s1 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gap19 {n T : ℕ} (hn : 15 ≤ n) (hT : T = 2 ^ (n - 12)) (r : ℕ) (h1 : 1536 * T - 2 < r) (h2 : r ≤ 2048 * T - 1) : Reach n 0 r := by
  have h8 : 8 ≤ T := by
    rw [hT]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  have hr0 : Reach n 0 (1408 * T) := gap18 hn hT _ (by omega) (by omega)
  have hs := Reach.step n (1408 * T)
  rw [fU_s17 (by omega : 12 ≤ n) hT] at hs
  refine (hr0.trans hs).trans (Reach.arc (by omega) _ _ (by omega) (by omega) ?_)
  intro x hx1 hx2
  subst hT
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem orbitU {n : ℕ} (hn : 15 ≤ n) :
    (∀ r, r < 2 ^ (n - 1) → ∃ k, (fU n)^[k] 0 = r) ∧ ∃ k, (fU n)^[k + 1] 0 = 0 := by
  have hT : 2 ^ (n - 12) = 2 ^ (n - 12) := rfl
  have h8 : 8 ≤ 2 ^ (n - 12) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, e1, e2, e4, e5, e7, e10⟩ := pows (by omega : 12 ≤ n) hT
  constructor
  · intro r hr
    by_cases h0 : r = 0
    · exact ⟨0, h0.symm⟩
    have hd : (0 < r ∧ r ≤ 1) ∨ (1 < r ∧ r ≤ 2) ∨ (2 < r ∧ r ≤ 8) ∨ (8 < r ∧ r ≤ 13) ∨ (13 < r ∧ r ≤ 22) ∨ (22 < r ∧ r ≤ 104) ∨ (104 < r ∧ r ≤ 113) ∨ (113 < r ∧ r ≤ 918) ∨ (918 < r ∧ r ≤ 176 * 2 ^ (n - 12)) ∨ (176 * 2 ^ (n - 12) < r ∧ r ≤ 640 * 2 ^ (n - 12) - 16) ∨ (640 * 2 ^ (n - 12) - 16 < r ∧ r ≤ 832 * 2 ^ (n - 12)) ∨ (832 * 2 ^ (n - 12) < r ∧ r ≤ 848 * 2 ^ (n - 12) - 2) ∨ (848 * 2 ^ (n - 12) - 2 < r ∧ r ≤ 960 * 2 ^ (n - 12) - 2) ∨ (960 * 2 ^ (n - 12) - 2 < r ∧ r ≤ 1024 * 2 ^ (n - 12) - 127) ∨ (1024 * 2 ^ (n - 12) - 127 < r ∧ r ≤ 1024 * 2 ^ (n - 12) - 115) ∨ (1024 * 2 ^ (n - 12) - 115 < r ∧ r ≤ 1024 * 2 ^ (n - 12) - 3) ∨ (1024 * 2 ^ (n - 12) - 3 < r ∧ r ≤ 1408 * 2 ^ (n - 12)) ∨ (1408 * 2 ^ (n - 12) < r ∧ r ≤ 1408 * 2 ^ (n - 12) + 14) ∨ (1408 * 2 ^ (n - 12) + 14 < r ∧ r ≤ 1536 * 2 ^ (n - 12) - 2) ∨ (1536 * 2 ^ (n - 12) - 2 < r ∧ r ≤ 2048 * 2 ^ (n - 12) - 1) := by omega
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gap17 hn hT r h1 h2
    · exact gap16 hn hT r h1 h2
    · exact gap0 hn hT r h1 h2
    · exact gap15 hn hT r h1 h2
    · exact gap14 hn hT r h1 h2
    · exact gap1 hn hT r h1 h2
    · exact gap13 hn hT r h1 h2
    · exact gap12 hn hT r h1 h2
    · exact gap2 hn hT r h1 h2
    · exact gap5 hn hT r h1 h2
    · exact gap8 hn hT r h1 h2
    · exact gap4 hn hT r h1 h2
    · exact gap3 hn hT r h1 h2
    · exact gap9 hn hT r h1 h2
    · exact gap11 hn hT r h1 h2
    · exact gap10 hn hT r h1 h2
    · exact gap18 hn hT r h1 h2
    · exact gap7 hn hT r h1 h2
    · exact gap6 hn hT r h1 h2
    · exact gap19 hn hT r h1 h2
  · obtain ⟨k, hk⟩ := gap19 hn hT (2048 * 2 ^ (n - 12) - 1) (by omega) (by omega)
    refine ⟨k, ?_⟩
    rw [Function.iterate_succ_apply', hk, fU_s20 (by omega : 12 ≤ n) hT]

end HC

/-! ## part: UniformC -/

open OMA.S_arxiv_2004_02750

namespace HC

theorem goalU_big {n : ℕ} (hn : 15 ≤ n) : Goal n := by
  obtain ⟨h1, h2⟩ := orbitU hn
  exact rank_main n (by omega) (pU n) (pU_range (by omega)) h1 h2 (psiU_inj (by omega))

set_option maxRecDepth 100000 in
theorem goalU12 : Goal 12 :=
  rank_check 12 (by norm_num) (pU 12) (by decide +kernel) (by decide +kernel) (psiU_inj (by norm_num))

set_option maxRecDepth 100000 in
theorem goalU13 : Goal 13 :=
  rank_check 13 (by norm_num) (pU 13) (by decide +kernel) (by decide +kernel) (psiU_inj (by norm_num))

set_option maxRecDepth 100000 in
theorem goalU14 : Goal 14 :=
  rank_check 14 (by norm_num) (pU 14) (by decide +kernel) (by decide +kernel) (psiU_inj (by norm_num))

theorem goalU (n : ℕ) (hn : 12 ≤ n) : Goal n := by
  by_cases h : 15 ≤ n
  · exact goalU_big h
  have h3 : n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact goalU12
  · exact goalU13
  · exact goalU14

theorem goal_ge6 (n : ℕ) (hn : 6 ≤ n) : Goal n := by
  by_cases h : 12 ≤ n
  · exact goalU n h
  have h3 : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact goal6
  · exact goal7
  · exact goal8
  · exact goal9
  · exact goal10
  · exact goal11

end HC

/-! ## part: Cert -/

open OMA.S_arxiv_2004_02750

namespace HC

/-- the word with code `c` -/
def bits (m c : ℕ) : Fin m → Bool := fun i => c.testBit i.val

theorem bits_inj {m c c' : ℕ} (hc : c < 2 ^ m) (hc' : c' < 2 ^ m) (h : bits m c = bits m c') :
    c = c' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact congrFun h ⟨i, hi⟩
  · have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show m ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc h1), Nat.testBit_lt_two_pow (lt_of_lt_of_le hc' h1)]

theorem exists_bits (m : ℕ) (v : Fin m → Bool) : ∃ c, c < 2 ^ m ∧ bits m c = v := by
  let g : Fin (2 ^ m) → (Fin m → Bool) := fun c => bits m c.val
  have hinj : Function.Injective g := fun c c' h => Fin.ext (bits_inj c.isLt c'.isLt h)
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  obtain ⟨c, hc⟩ := hbij.2 v
  exact ⟨c.val, c.isLt, hc⟩

theorem flip_bits {m : ℕ} (c : ℕ) (j : Fin m) : flip (bits m c) j = bits m (c ^^^ 2 ^ j.val) := by
  funext i
  rw [flip_apply]
  unfold bits
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; simp
  · have h' : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
    simp [h, h']

theorem bits_comp_tau {n c : ℕ} (hc : c < 2 ^ (2 * n)) (k : Fin n) :
    bits (2 * n) c ∘ tau k = bits (2 * n) (rotr (2 * n) (2 * k.val) c) := by
  funext i
  have := k.isLt
  show c.testBit (tau k i).val = (rotr (2 * n) (2 * k.val) c).testBit i.val
  rw [tb_rotr (by omega) hc i.val i.isLt]
  rfl

theorem conn_of_orbit (f : ℕ → ℕ) (N : ℕ) (h1 : ∀ r, r < N → ∃ k, f^[k] 0 = r)
    (h2 : ∃ k, f^[k + 1] 0 = 0) (a : ℕ) (ha : a < N) (b : ℕ) (hb : b < N) : ∃ k, f^[k] a = b := by
  obtain ⟨i, hi⟩ := h1 a ha
  obtain ⟨j, hj⟩ := h1 b hb
  obtain ⟨p, hp⟩ := h2
  have hfix : f^[(p + 1) * i] 0 = 0 := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hp i
  refine ⟨j + (p + 1) * i - i, ?_⟩
  rw [← hi, ← Function.iterate_add_apply]
  have e : j + (p + 1) * i - i + i = j + (p + 1) * i := by
    have : i ≤ (p + 1) * i := Nat.le_mul_of_pos_left i (by omega)
    omega
  rw [e, Function.iterate_add_apply, hfix, hj]

def anyBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, P => P k || anyBelow k P

theorem anyBelow_iff (P : ℕ → Bool) : ∀ k, anyBelow k P = true ↔ ∃ r, r < k ∧ P r = true
  | 0 => by simp [anyBelow]
  | k + 1 => by
    rw [anyBelow, Bool.or_eq_true, anyBelow_iff P k]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨k, by omega, h⟩
      · exact ⟨r, by omega, h⟩
    · rintro ⟨r, hr, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h' | h'
      · exact Or.inr ⟨r, h', h⟩
      · subst h'; exact Or.inl h

def uniqB (n : ℕ) (Q : ℕ → Bool) : Bool :=
  anyBelow n (fun k => Q k && allBelow n (fun k' => !Q k' || k' == k))

theorem uniqB_sound (n : ℕ) (Q : ℕ → Bool) (h : uniqB n Q = true) :
    ∃ k, k < n ∧ Q k = true ∧ ∀ k', k' < n → Q k' = true → k' = k := by
  unfold uniqB at h
  obtain ⟨k, hk, h2⟩ := (anyBelow_iff _ _).mp h
  rw [Bool.and_eq_true, allBelow_iff] at h2
  refine ⟨k, hk, h2.1, fun k' hk' hq => ?_⟩
  have h3 := h2.2 k' hk'
  rw [hq] at h3
  simpa using h3

/-- successor of the code `c` on the cycle with direction table `D` -/
def stepC (D : ℕ → ℕ) (c : ℕ) : ℕ := c ^^^ 2 ^ D c

/-- pulled back index -/
def pj (n j k : ℕ) : ℕ := if 2 * k ≤ j then j - 2 * k else j + 2 * n - 2 * k

/-- the edge at code `c` in direction `j`, pulled back by the `k`-th shift, is an edge of the cycle -/
def edgeP (n : ℕ) (D : ℕ → ℕ) (c j k : ℕ) : Bool :=
  (D (rotr (2 * n) (2 * k) c) == pj n j k) ||
    (D (rotr (2 * n) (2 * k) c ^^^ 2 ^ pj n j k) == pj n j k)

def chk0 (n : ℕ) (D : ℕ → ℕ) : Bool := allBelow (2 ^ (2 * n)) (fun c => decide (D c < 2 * n))
def chkS (n : ℕ) (D : ℕ → ℕ) : Bool := firstRet (stepC D) (2 ^ (2 * n) - 1) (stepC D 0)
def chkO (n : ℕ) (D : ℕ → ℕ) : Bool :=
  allBelow (2 ^ (2 * n)) (fun c => allBelow (2 * n) (fun j => uniqB n (edgeP n D c j)))

theorem cert (n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (h0 : chk0 n D = true) (hS : chkS n D = true)
    (hO : chkO n D = true) : Goal n := by
  have hm : 0 < 2 * n := by omega
  have hD : ∀ c, c < 2 ^ (2 * n) → D c < 2 * n := by
    intro c hc
    exact of_decide_eq_true ((allBelow_iff _ _).mp h0 c hc)
  have hxor : ∀ c j, c < 2 ^ (2 * n) → j < 2 * n → c ^^^ 2 ^ j < 2 ^ (2 * n) := fun c j hc hj =>
    Nat.xor_lt_two_pow hc (Nat.pow_lt_pow_right (by norm_num) hj)
  have hstep : ∀ c, c < 2 ^ (2 * n) → stepC D c < 2 ^ (2 * n) := fun c hc => hxor c _ hc (hD c hc)
  choose cod hcod1 hcod2 using exists_bits (2 * n)
  have hcb : ∀ c, c < 2 ^ (2 * n) → cod (bits (2 * n) c) = c := fun c hc =>
    bits_inj (hcod1 _) hc (hcod2 _)
  let δ : (Fin (2 * n) → Bool) → Fin (2 * n) := fun v => ⟨D (cod v) % (2 * n), Nat.mod_lt _ hm⟩
  have hδ : ∀ c, c < 2 ^ (2 * n) → (δ (bits (2 * n) c)).val = D c := by
    intro c hc
    show D (cod (bits (2 * n) c)) % (2 * n) = D c
    rw [hcb c hc, Nat.mod_eq_of_lt (hD c hc)]
  have hsb : ∀ c, c < 2 ^ (2 * n) →
      flip (bits (2 * n) c) (δ (bits (2 * n) c)) = bits (2 * n) (stepC D c) := by
    intro c hc
    rw [flip_bits, hδ c hc]; rfl
  have hit : ∀ k c, c < 2 ^ (2 * n) →
      (fun v => flip v (δ v))^[k] (bits (2 * n) c) = bits (2 * n) ((stepC D)^[k] c) := by
    intro k
    induction k with
    | zero => intro c hc; rfl
    | succ k ih =>
      intro c hc
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      show (fun v => flip v (δ v))^[k] (flip (bits (2 * n) c) (δ (bits (2 * n) c))) = _
      rw [hsb c hc]
      exact ih _ (hstep c hc)
  obtain ⟨o1, o2⟩ := orbit_of_firstRet (stepC D) (2 ^ (2 * n)) (Nat.two_pow_pos _) hstep hS
  refine bridge hn δ tau ?_ ?_
  · intro v w
    obtain ⟨a, ha, rfl⟩ := exists_bits (2 * n) v
    obtain ⟨b, hb, rfl⟩ := exists_bits (2 * n) w
    obtain ⟨k, hk⟩ := conn_of_orbit (stepC D) (2 ^ (2 * n)) o1 o2 a ha b hb
    exact ⟨k, by rw [hit k a ha, hk]⟩
  · intro v j
    obtain ⟨c, hc, rfl⟩ := exists_bits (2 * n) v
    have hu := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp hO c hc) j.val j.isLt
    obtain ⟨k, hk, hQ, huniq⟩ := uniqB_sound n _ hu
    have key : ∀ k : Fin n, (δ (bits (2 * n) c ∘ tau k) = (tau k).symm j ∨
        δ (flip (bits (2 * n) c ∘ tau k) ((tau k).symm j)) = (tau k).symm j) ↔
        edgeP n D c j.val k.val = true := by
      intro k
      have hk := k.isLt
      have hj := j.isLt
      have hc' : rotr (2 * n) (2 * k.val) c < 2 ^ (2 * n) := rotr_lt (by omega) hc
      have hj' : ((tau k).symm j).val = pj n j.val k.val := rfl
      have hpj : pj n j.val k.val < 2 * n := by unfold pj; split_ifs <;> omega
      rw [bits_comp_tau hc k, flip_bits, Fin.ext_iff, Fin.ext_iff, hδ _ hc', hj',
        hδ _ (hxor _ _ hc' hpj)]
      unfold edgeP
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    refine ⟨⟨k, hk⟩, (key _).mpr hQ, ?_⟩
    intro k' hk'
    exact Fin.ext (huniq k'.val k'.isLt ((key k').mp hk'))

end HC

/-! ## part: Small -/

open OMA.S_arxiv_2004_02750

namespace HC

def S1 : ℕ := 0x110

set_option maxRecDepth 100000 in
theorem goal1 : Goal 1 :=
  cert 1 (by norm_num) (tabP S1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def S2 : ℕ := 0x120011331100210

set_option maxRecDepth 100000 in
theorem goal2 : Goal 2 :=
  cert 2 (by norm_num) (tabP S2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def S3 : ℕ := 0x3353150555551551444444221041433440014444244234345503522520255555

set_option maxRecDepth 100000 in
theorem goal3 : Goal 3 :=
  cert 3 (by norm_num) (tabP S3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def S4 : ℕ := 0x5577205557777075343472724477147114377447724737747707507577071773156316661566356660611664260664063036464446266363636555226652665166612061666656036306264140666401606116241641430615566065666253667707570577257577337144077722473444777272102770377753572122777573

set_option maxRecDepth 100000 in
theorem goal4 : Goal 4 :=
  cert 4 (by norm_num) (tabP S4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def S5 : ℕ := 0x5905775510759353799147472971143477477249197139993307729129953501636522222296990999662296406430033439400449996306100995561562956113531552552260951409169446029991499964496466604315335266909690019551772710723371103190442477194370799992479217731031907999227075580717512852878787438822842274487781782187414801870750515208550750016086656115316088162640644383180110866008830365351822680813518633125620663866404360028822838136034421262848866653265810516636807855575278553730084481870848371043488218747873353818027821585555072728577133377703888140443038488318721788334457077805805883875081582688815666130448014004366648681444424868048663622882266655166665062058568544384041800464866668204460081461105888858501136583831777158510751038148140717784477887077288407485051225170583519973177110797507197322722921474373499044242997977991209959527597666669522602165143039044129999036336446664424446995692595962965930015509695166916331460699066006164116092091196953915569120619935799725299015533779144291991794473747727704274931377527150273503

set_option maxRecDepth 100000 in
theorem goal5 : Goal 5 :=
  cert 5 (by norm_num) (tabP S5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end HC

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_02750.main := by
  intro n hn
  by_cases h : 6 ≤ n
  · exact HC.goal_ge6 n h
  have h5 : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · exact HC.goal1
  · exact HC.goal2
  · exact HC.goal3
  · exact HC.goal4
  · exact HC.goal5
