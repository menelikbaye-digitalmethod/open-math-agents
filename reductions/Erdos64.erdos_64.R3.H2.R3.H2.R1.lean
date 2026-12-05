import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
-- Reduction Erdos64.erdos_64.R3.H2.R3.H2.R1 of step Erdos64.erdos_64.R3.H2.R3.H2
-- Credit: @LeonC2009
/-! Split step R3.H2.R3.H2 by diameter, and settle the triangle-covered case inside main.
H1 is the step restricted to graphs of diameter at most 3 (any two vertices joined by a walk of
length at most 3). H2 is the step restricted to graphs of diameter at least 4 that have an edge
avoiding r in no triangle avoiding r. The remaining case, diameter at least 4 with every edge
avoiding r in a triangle avoiding r, is proved in main by Lemma T* applied to G with the edges at r
deleted: take a shortest cycle of length at least 4 (one exists by a longest-path argument, since
only the two neighbours of r can have fewer than three neighbours there). It is chordless, every
outside vertex sees at most two of its vertices, so the third vertices of the triangles on its
edges are distinct private detours, which give cycles of every length from g to 2g. H1 holds:
it is Theorem D3' (one vertex of degree 2, all others of degree at least 3, diameter at most 3
force a cycle of length a power of two), already proved in Lean; its proof will be sent as
proofs/Erdos64.erdos_64.R3.H2.R3.H2.R1.H1.lean once this reduction is merged. -/
namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1

open SimpleGraph

/-- Step `Erdos64.erdos_64.R3.H2.R3.H2` restricted to graphs of diameter at most 3. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ (c₁ c₂ : G.Walk r r), c₁.IsCycle ∧ c₂.IsCycle ∧ c₁.length % 2 ≠ c₂.length % 2) →
    (∀ (S : Finset V) (u v : V), r ∉ S → u ∈ S → v ∈ S → u ≠ v →
      (∀ a ∈ S, ∀ b, b ∉ S → G.Adj a b → a = u ∨ a = v) →
      2 ≤ (S.filter (G.Adj u)).card → 2 ≤ (S.filter (G.Adj v)).card →
      ∃ (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
        (∀ z ∈ q.support, z ∈ S) ∧ p.length % 2 ≠ q.length % 2) →
    (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 3) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Step `Erdos64.erdos_64.R3.H2.R3.H2` restricted to graphs of diameter at least 4 with an
edge avoiding `r` that lies in no triangle avoiding `r`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ (c₁ c₂ : G.Walk r r), c₁.IsCycle ∧ c₂.IsCycle ∧ c₁.length % 2 ≠ c₂.length % 2) →
    (∀ (S : Finset V) (u v : V), r ∉ S → u ∈ S → v ∈ S → u ≠ v →
      (∀ a ∈ S, ∀ b, b ∉ S → G.Adj a b → a = u ∨ a = v) →
      2 ≤ (S.filter (G.Adj u)).card → 2 ≤ (S.filter (G.Adj v)).card →
      ∃ (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
        (∀ z ∈ q.support, z ∈ S) ∧ p.length % 2 ≠ q.length % 2) →
    (∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length) →
    (∃ a b : V, G.Adj a b ∧ a ≠ r ∧ b ≠ r ∧ ∀ z, z ≠ r → G.Adj a z → ¬ G.Adj b z) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/- ### Lemma T (every edge in a triangle forces a power-of-two cycle) -/

section LemmaT

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Part 1: the detour lemma for paths.** -/
theorem path_detour (d : V → V → V) :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath →
    (∀ e ∈ p.darts, G.Adj e.fst (d e.fst e.snd) ∧ G.Adj (d e.fst e.snd) e.snd) →
    (∀ e ∈ p.darts, d e.fst e.snd ∉ p.support) →
    (∀ e ∈ p.darts, ∀ e' ∈ p.darts, d e.fst e.snd = d e'.fst e'.snd → e = e') →
    ∀ s, s ≤ p.length → ∃ q : G.Walk a b, q.IsPath ∧ q.length = p.length + s ∧
      ∀ z ∈ q.support, z ∈ p.support ∨ ∃ e ∈ p.darts, z = d e.fst e.snd
  | _, _, .nil, _, _, _, _, s, hs => by
      simp only [Walk.length_nil, Nat.le_zero] at hs
      subst hs
      exact ⟨.nil, by simp, by simp, fun z hz => Or.inl hz⟩
  | a, b, .cons (v := a') h p, hp, hadj, hoff, hinj, s, hs => by
      rw [Walk.cons_isPath_iff] at hp
      obtain ⟨hp', ha⟩ := hp
      -- the first dart and the hypotheses restricted to `p`
      have hd0 : (⟨(a, a'), h⟩ : G.Dart) ∈ (Walk.cons h p).darts := by
        simp [Walk.darts_cons]
      have hadj' : ∀ e ∈ p.darts, G.Adj e.fst (d e.fst e.snd) ∧ G.Adj (d e.fst e.snd) e.snd :=
        fun e he => hadj e (by simp [Walk.darts_cons, he])
      have hoffc : ∀ e ∈ p.darts, d e.fst e.snd ∉ (Walk.cons h p).support :=
        fun e he => hoff e (by simp [Walk.darts_cons, he])
      have hoff' : ∀ e ∈ p.darts, d e.fst e.snd ∉ p.support := fun e he hm =>
        hoffc e he (by simp [Walk.support_cons, hm])
      have hinj' : ∀ e ∈ p.darts, ∀ e' ∈ p.darts, d e.fst e.snd = d e'.fst e'.snd → e = e' :=
        fun e he e' he' => hinj e (by simp [Walk.darts_cons, he]) e' (by simp [Walk.darts_cons, he'])
      -- `a` is not on any walk built from `p` and its detours
      have ha_out : ∀ q : G.Walk a' b, (∀ z ∈ q.support, z ∈ p.support ∨
          ∃ e ∈ p.darts, z = d e.fst e.snd) → a ∉ q.support := by
        intro q hq hm
        rcases hq a hm with hm | ⟨e, he, rfl⟩
        · exact ha hm
        · exact hoffc e he (by simp [Walk.support_cons])
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · -- keep the first edge
        obtain ⟨q, hq, hql, hqs⟩ := path_detour d p hp' hadj' hoff' hinj' 0 (Nat.zero_le _)
        refine ⟨.cons h q, ?_, ?_, ?_⟩
        · rw [Walk.cons_isPath_iff]; exact ⟨hq, ha_out q hqs⟩
        · simp [Walk.length_cons, hql]
        · intro z hz
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · left; simp [Walk.support_cons]
          · rcases hqs z hz with hz | ⟨e, he, rfl⟩
            · left; simp [Walk.support_cons, hz]
            · right; exact ⟨e, by simp [Walk.darts_cons, he], rfl⟩
      · -- detour the first edge
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        have ht : t ≤ p.length := by simp [Walk.length_cons] at hs; omega
        obtain ⟨q, hq, hql, hqs⟩ := path_detour d p hp' hadj' hoff' hinj' t ht
        obtain ⟨h1, h2⟩ := hadj _ hd0
        set m := d a a' with hm_def
        have hm_off : m ∉ (Walk.cons h p).support := hoff _ hd0
        have ham : a ≠ m := fun e => hm_off (by simp [Walk.support_cons, e])
        have hm_q : m ∉ q.support := by
          intro hmq
          rcases hqs m hmq with hmp | ⟨e, he, he'⟩
          · exact hm_off (by simp [Walk.support_cons, hmp])
          · have := hinj _ hd0 e (by simp [Walk.darts_cons, he]) he'
            subst this
            exact ha (p.dart_fst_mem_support_of_mem_darts he)
        refine ⟨.cons h1 (.cons h2 q), ?_, ?_, ?_⟩
        · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          refine ⟨⟨hq, hm_q⟩, ?_⟩
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨ham, ha_out q hqs⟩
        · simp [Walk.length_cons, hql]; omega
        · intro z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · left; simp [Walk.support_cons]
          · right; exact ⟨_, hd0, rfl⟩
          · rcases hqs z hz with hz | ⟨e, he, rfl⟩
            · left; simp [Walk.support_cons, hz]
            · right; exact ⟨e, by simp [Walk.darts_cons, he], rfl⟩

/-- A path from `a` to `b` of length at least 2 does not use the edge `ab`. -/
theorem not_mem_edges_of_path {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hl : 2 ≤ p.length) :
    s(b, a) ∉ p.edges := by
  cases p with
  | nil => simp at hl
  | cons h q =>
    rename_i a'
    rw [Walk.cons_isPath_iff] at hp
    intro he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · -- `s(b, a) = s(a, a')` forces `b = a'`, so `q` is a closed path, hence nil
      have hba : b = a' := by
        rcases Sym2.eq_iff.mp he with ⟨-, h2⟩ | ⟨h1, -⟩
        · subst h2; exact absurd h G.irrefl
        · exact h1
      subst hba
      have : q.length = 0 := by
        cases q with
        | nil => rfl
        | cons h' q' =>
          exfalso
          have := hp.1
          rw [Walk.cons_isPath_iff] at this
          exact this.2 (Walk.end_mem_support q')
      simp [Walk.length_cons, this] at hl
    · exact hp.2 (q.snd_mem_support_of_mem_edges he)

/-- **Part 2: the detour lemma for cycles.** `p : a ⇝ b` is a path of length ≥ 2 and `ba` is
an edge; together they form a cycle of length `p.length + 1`. If every dart of `p` and the closing
dart `(b, a)` have private detour vertices (adjacent to both ends, off `p`, pairwise distinct),
then there is a cycle of every length from `p.length + 1` to `2 * (p.length + 1)`. -/
theorem cycle_detour (d : V → V → V) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hl : 2 ≤ p.length) (hba : G.Adj b a)
    (hadj : ∀ e ∈ p.darts, G.Adj e.fst (d e.fst e.snd) ∧ G.Adj (d e.fst e.snd) e.snd)
    (hoff : ∀ e ∈ p.darts, d e.fst e.snd ∉ p.support)
    (hinj : ∀ e ∈ p.darts, ∀ e' ∈ p.darts, d e.fst e.snd = d e'.fst e'.snd → e = e')
    (hc1 : G.Adj b (d b a)) (hc2 : G.Adj (d b a) a) (hcoff : d b a ∉ p.support)
    (hcne : ∀ e ∈ p.darts, d e.fst e.snd ≠ d b a)
    (L : ℕ) (hL1 : p.length + 1 ≤ L) (hL2 : L ≤ 2 * (p.length + 1)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = L := by
  by_cases hfull : L ≤ 2 * p.length + 1
  · -- close with the edge `ba`
    obtain ⟨q, hq, hql, hqs⟩ := path_detour d p hp hadj hoff hinj (L - p.length - 1) (by omega)
    refine ⟨b, .cons hba q, ?_, ?_⟩
    · rw [Walk.cons_isCycle_iff]
      exact ⟨hq, not_mem_edges_of_path q hq (by omega)⟩
    · simp [Walk.length_cons, hql]; omega
  · -- `L = 2 * (p.length + 1)`: detour every edge, including the closing one
    obtain ⟨q, hq, hql, hqs⟩ := path_detour d p hp hadj hoff hinj p.length le_rfl
    have hm_q : d b a ∉ q.support := by
      intro hm
      rcases hqs _ hm with hm | ⟨e, he, he'⟩
      · exact hcoff hm
      · exact hcne e he he'.symm
    have hb_q : b ∈ q.support := q.end_mem_support
    have hbm : b ≠ d b a := fun e => hm_q (e ▸ hb_q)
    refine ⟨b, .cons hc1 (.cons hc2 q), ?_, ?_⟩
    · rw [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
      refine ⟨⟨hq, hm_q⟩, ?_⟩
      rw [Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, fun he => hm_q (q.snd_mem_support_of_mem_edges he)⟩
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hbm h1
      · -- `b = a` is impossible for a path of positive length
        subst h1
        have : p.length = 0 := by
          cases p with
          | nil => rfl
          | cons h' p' =>
            rw [Walk.cons_isPath_iff] at hp
            exact absurd (Walk.end_mem_support p') hp.2
        omega
    · simp [Walk.length_cons, hql]; omega


/- ## Part 3: cycles given by index functions

A cycle of length `n` is described by a function `h : ℕ → V` that is injective on `[0, n)`, with
consecutive values adjacent and `h (n - 1)` adjacent to `h 0`. No new definitions are introduced,
so that the file can later be pasted into a Left to Solve submission. -/

/-- The walk `f 0 → f 1 → ⋯ → f k`, with its length, support and darts. -/
theorem exists_seqWalk (f : ℕ → V) (n : ℕ) (hf : ∀ i, i < n → G.Adj (f i) (f (i + 1))) :
    ∀ k, k ≤ n → ∃ p : G.Walk (f 0) (f k), p.length = k ∧
      p.support = (List.range (k + 1)).map f ∧
      ∀ e ∈ p.darts, ∃ i, i < k ∧ e.fst = f i ∧ e.snd = f (i + 1)
  | 0, _ => ⟨Walk.nil, rfl, by simp [List.range_succ], by simp⟩
  | k + 1, hk => by
      obtain ⟨p, hl, hs, hd⟩ := exists_seqWalk f n hf k (by omega)
      refine ⟨p.concat (hf k (by omega)), by simp [hl], ?_, ?_⟩
      · rw [Walk.support_concat, hs]
        simp [List.range_succ]
      · intro e he
        rw [Walk.darts_concat, List.concat_eq_append, List.mem_append] at he
        rcases he with he | he
        · obtain ⟨i, hi, h1, h2⟩ := hd e he
          exact ⟨i, by omega, h1, h2⟩
        · rw [List.mem_singleton] at he
          subst he
          exact ⟨k, by omega, rfl, rfl⟩

theorem isPath_of_support (f : ℕ → V) (k : ℕ) {a b : V} (p : G.Walk a b)
    (hs : p.support = (List.range (k + 1)).map f)
    (hinj : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j) : p.IsPath := by
  rw [Walk.isPath_def, hs]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  exact hinj i j (by omega) (by omega) hij

theorem mem_support_of_seq (f : ℕ → V) (k : ℕ) {a b : V} (p : G.Walk a b)
    (hs : p.support = (List.range (k + 1)).map f) (z : V) :
    z ∈ p.support ↔ ∃ i, i ≤ k ∧ f i = z := by
  rw [hs, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [List.mem_range]; omega, rfl⟩

/-- An index cycle of length `n ≥ 3` gives a Mathlib cycle of length `n`. -/
theorem cycle_of_fun (h : ℕ → V) (n : ℕ) (hn : 3 ≤ n)
    (hinj : ∀ i j, i < n → j < n → h i = h j → i = j)
    (hadj : ∀ i, i + 1 < n → G.Adj (h i) (h (i + 1)))
    (hcl : G.Adj (h (n - 1)) (h 0)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = n := by
  obtain ⟨p, hl, hs, -⟩ :=
    exists_seqWalk (G := G) h (n - 1) (fun i hi => hadj i (by omega)) (n - 1) le_rfl
  have hp : p.IsPath :=
    isPath_of_support h (n - 1) p hs (fun i j hi hj => hinj i j (by omega) (by omega))
  refine ⟨h (n - 1), Walk.cons hcl p, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    exact ⟨hp, not_mem_edges_of_path p hp (by omega)⟩
  · rw [Walk.length_cons, hl]
    omega

/-- **Shortcut, inner part.** `f` lists a cycle of length `g`, and `q 0 = f a, q 1, …, q m = f b`
is a path whose inner vertices are new. Then the arc `f a, …, f b` closed by `q` is a cycle of
length `(b - a) + m`. -/
theorem shortcut_inner (f : ℕ → V) (g : ℕ)
    (hinj : ∀ i j, i < g → j < g → f i = f j → i = j)
    (hadj : ∀ i, i + 1 < g → G.Adj (f i) (f (i + 1)))
    (q : ℕ → V) (m a b : ℕ) (hm : 1 ≤ m) (hab : a < b) (hb : b < g)
    (hq0 : q 0 = f a) (hqm : q m = f b)
    (hqinj : ∀ i j, 0 < i → i < m → 0 < j → j < m → q i = q j → i = j)
    (hqoff : ∀ i, 0 < i → i < m → ∀ j, j < g → q i ≠ f j)
    (hqadj : ∀ i, i < m → G.Adj (q i) (q (i + 1)))
    (hlen : 3 ≤ b - a + m) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = b - a + m := by
  have adj_f : ∀ k l, l = k + 1 → l < g → G.Adj (f k) (f l) := by
    rintro k l rfl hl
    exact hadj k hl
  have adj_q : ∀ k l, l + 1 = k → k ≤ m → G.Adj (q k) (q l) := by
    rintro k l rfl hk
    exact (hqadj l (by omega)).symm
  have adj_fq : ∀ k l, k = b → l + 1 = m → G.Adj (f k) (q l) := by
    rintro k l rfl hl
    rw [← hqm, ← hl]
    exact (hqadj l (by omega)).symm
  refine cycle_of_fun (fun i => if i ≤ b - a then f (a + i) else q (b - a + m - i))
    (b - a + m) hlen ?_ ?_ ?_
  · intro i j hi hj hij
    try dsimp only at hij
    split_ifs at hij with h1 h2 h2
    · have := hinj _ _ (by omega) (by omega) hij
      omega
    · (refine absurd hij.symm (hqoff _ ?_ ?_ _ ?_) <;> omega)
    · (refine absurd hij (hqoff _ ?_ ?_ _ ?_) <;> omega)
    · have := hqinj _ _ (by omega) (by omega) (by omega) (by omega) hij
      omega
  · intro i hi
    try dsimp only
    split_ifs with h1 h2 h2
    · (refine adj_f _ _ ?_ ?_ <;> omega)
    · (refine adj_fq _ _ ?_ ?_ <;> omega)
    · omega
    · (refine adj_q _ _ ?_ ?_ <;> omega)
  · rw [if_pos (Nat.zero_le _), Nat.add_zero, ← hq0]
    split_ifs with h1
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [show a + (b - a + 1 - 1) = b by omega, ← hqm]
      exact (hqadj 0 (by omega)).symm
    · rw [show b - a + m - (b - a + m - 1) = 1 by omega]
      exact (hqadj 0 (by omega)).symm

/-- **Shortcut, outer part.** With the same data, the rest of the cycle, `f 0, …, f a`, then `q`,
then `f b, …, f (g - 1)`, is a cycle of length `g - (b - a) + m`. -/
theorem shortcut_outer (f : ℕ → V) (g : ℕ)
    (hinj : ∀ i j, i < g → j < g → f i = f j → i = j)
    (hadj : ∀ i, i + 1 < g → G.Adj (f i) (f (i + 1)))
    (hcl : G.Adj (f (g - 1)) (f 0))
    (q : ℕ → V) (m a b : ℕ) (hm : 1 ≤ m) (hab : a < b) (hb : b < g)
    (hq0 : q 0 = f a) (hqm : q m = f b)
    (hqinj : ∀ i j, 0 < i → i < m → 0 < j → j < m → q i = q j → i = j)
    (hqoff : ∀ i, 0 < i → i < m → ∀ j, j < g → q i ≠ f j)
    (hqadj : ∀ i, i < m → G.Adj (q i) (q (i + 1)))
    (hlen : 3 ≤ g - (b - a) + m) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = g - (b - a) + m := by
  have adj_f : ∀ k l, l = k + 1 → l < g → G.Adj (f k) (f l) := by
    rintro k l rfl hl
    exact hadj k hl
  have adj_q : ∀ k l, l = k + 1 → k < m → G.Adj (q k) (q l) := by
    rintro k l rfl hk
    exact hqadj k hk
  have adj_fq : ∀ k l, k = a → l = 1 → G.Adj (f k) (q l) := by
    rintro k l rfl rfl
    rw [← hq0]
    exact hqadj 0 (by omega)
  have adj_ff : ∀ k l, k = a → l = b → m = 1 → G.Adj (f k) (f l) := by
    rintro k l rfl rfl hm1
    have := hqadj 0 (by omega)
    rw [hq0, show (0 : ℕ) + 1 = m by omega, hqm] at this
    exact this
  have adj_qf : ∀ k l, k + 1 = m → l = b → G.Adj (q k) (f l) := by
    rintro k l hk rfl
    rw [← hqm, ← hk]
    exact hqadj k (by omega)
  refine cycle_of_fun
    (fun i => if i ≤ a then f i else if i < a + m then q (i - a) else f (i - a - m + b))
    (g - (b - a) + m) hlen ?_ ?_ ?_
  · intro i j hi hj hij
    try dsimp only at hij
    split_ifs at hij <;> first
      | omega
      | (have := hinj _ _ (by omega) (by omega) hij; omega)
      | (have := hqinj _ _ (by omega) (by omega) (by omega) (by omega) hij; omega)
      | (refine absurd hij (hqoff _ ?_ ?_ _ ?_) <;> omega)
      | (refine absurd hij.symm (hqoff _ ?_ ?_ _ ?_) <;> omega)
  · intro i hi
    try dsimp only
    split_ifs <;> first
      | omega
      | (refine adj_f _ _ ?_ ?_ <;> omega)
      | (refine adj_q _ _ ?_ ?_ <;> omega)
      | (refine adj_fq _ _ ?_ ?_ <;> omega)
      | (refine adj_ff _ _ ?_ ?_ ?_ <;> omega)
      | (refine adj_qf _ _ ?_ ?_ <;> omega)
  · rw [if_pos (Nat.zero_le a), if_neg (by omega), if_neg (by omega),
      show g - (b - a) + m - 1 - a - m + b = g - 1 by omega]
    exact hcl

/- ## Part 4: a shortest cycle of length at least 4 can be stretched -/

/-- **Part 4, index form.** Let `f` list a cycle of length `g ≥ 5` such that no cycle has length
in `[4, g - 1]`, and let every edge lie in a triangle. Then there are cycles of every length
from `g` to `2 g`. The cycle is chordless, every off-cycle vertex sees at most two of its
vertices, and so the third vertices of the triangles on its edges are private detours. -/
theorem stretch_minimal (htri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (f : ℕ → V) (g : ℕ) (hg : 5 ≤ g)
    (hinj : ∀ i j, i < g → j < g → f i = f j → i = j)
    (hadj : ∀ i, i + 1 < g → G.Adj (f i) (f (i + 1)))
    (hcl : G.Adj (f (g - 1)) (f 0))
    (hmin : ∀ n, 4 ≤ n → n < g → ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ n)
    (L : ℕ) (hL1 : g ≤ L) (hL2 : L ≤ 2 * g) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = L := by
  classical
  -- the cycle is chordless
  have hchord : ∀ i j, i < j → j < g → G.Adj (f i) (f j) →
      j = i + 1 ∨ (i = 0 ∧ j = g - 1) := by
    intro i j hij hj hfij
    by_contra hne
    set q : ℕ → V := fun t => if t = 0 then f i else f j with hq
    have hq0 : q 0 = f i := by simp [hq]
    have hq1 : q 1 = f j := by simp [hq]
    have hqadj : ∀ t, t < 1 → G.Adj (q t) (q (t + 1)) := by
      intro t ht
      obtain rfl : t = 0 := by omega
      simpa [hq] using hfij
    by_cases h3 : 3 ≤ j - i
    · obtain ⟨w, c, hc, hl⟩ := shortcut_inner f g hinj hadj q 1 i j le_rfl hij hj hq0 hq1
        (by intros; omega) (by intros; omega) hqadj (by omega)
      exact hmin _ (by omega) (by omega) w c hc hl
    · obtain ⟨w, c, hc, hl⟩ := shortcut_outer f g hinj hadj hcl q 1 i j le_rfl hij hj hq0 hq1
        (by intros; omega) (by intros; omega) hqadj (by omega)
      exact hmin _ (by omega) (by omega) w c hc hl
  have hchord' : ∀ i j, i < g → j < g → G.Adj (f i) (f j) →
      j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = g - 1) ∨ (j = 0 ∧ i = g - 1) := by
    intro i j hi hj ha
    rcases lt_trichotomy i j with h | rfl | h
    · rcases hchord i j h hj ha with h' | h' <;> omega
    · exact absurd rfl ha.ne
    · rcases hchord j i h hi ha.symm with h' | h' <;> omega
  -- an off-cycle vertex sees at most two vertices of the cycle
  have hext3 : ∀ z, (∀ j, j < g → z ≠ f j) → ∀ a b c, a < b → b < c → c < g →
      G.Adj z (f a) → G.Adj z (f b) → G.Adj z (f c) → False := by
    intro z hz a b c hab hbc hc ha hb hcc
    have pair : ∀ s t, s < t → t < g → G.Adj z (f s) → G.Adj z (f t) →
        (t - s + 2 < 4 ∨ g ≤ t - s + 2) ∧ (g - (t - s) + 2 < 4 ∨ g ≤ g - (t - s) + 2) := by
      intro s t hst ht hs' ht'
      set q : ℕ → V := fun i => if i = 0 then f s else if i = 1 then z else f t with hq
      have hq0 : q 0 = f s := by simp [hq]
      have hq2 : q 2 = f t := by simp [hq]
      have hqinj : ∀ i j, 0 < i → i < 2 → 0 < j → j < 2 → q i = q j → i = j := by
        intros
        omega
      have hqoff : ∀ i, 0 < i → i < 2 → ∀ j, j < g → q i ≠ f j := by
        intro i hi0 hi2 j hj
        obtain rfl : i = 1 := by omega
        simpa [hq] using hz j hj
      have hqadj : ∀ i, i < 2 → G.Adj (q i) (q (i + 1)) := by
        intro i hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simpa [hq] using hs'.symm
        · simpa [hq] using ht'
      constructor
      · by_contra hne
        obtain ⟨w, c, hc, hl⟩ := shortcut_inner f g hinj hadj q 2 s t (by omega) hst ht
          hq0 hq2 hqinj hqoff hqadj (by omega)
        exact hmin _ (by omega) (by omega) w c hc hl
      · by_contra hne
        obtain ⟨w, c, hc, hl⟩ := shortcut_outer f g hinj hadj hcl q 2 s t (by omega) hst ht
          hq0 hq2 hqinj hqoff hqadj (by omega)
        exact hmin _ (by omega) (by omega) w c hc hl
    have h1 := pair a b hab (by omega) ha hb
    have h2 := pair b c hbc hc hb hcc
    have h3 := pair a c (by omega) hc ha hcc
    omega
  -- the detour vertices
  obtain ⟨d, hd⟩ : ∃ d : V → V → V, ∀ x y, G.Adj x y → G.Adj x (d x y) ∧ G.Adj (d x y) y := by
    refine ⟨fun x y => if h : ∃ z, G.Adj x z ∧ G.Adj y z then h.choose else x,
      fun x y hxy => ?_⟩
    have h := htri x y hxy
    try dsimp only
    rw [dif_pos h]
    exact ⟨h.choose_spec.1, h.choose_spec.2.symm⟩
  have hoff : ∀ i, i + 1 < g → ∀ j, j < g → d (f i) (f (i + 1)) ≠ f j := by
    intro i hi j hj he
    obtain ⟨h1, h2⟩ := hd _ _ (hadj i hi)
    rw [he] at h1 h2
    have c1 := hchord' i j (by omega) hj h1
    have c2 := hchord' j (i + 1) hj hi h2
    have n1 : i ≠ j := fun e => by subst e; exact h1.ne rfl
    have n2 : j ≠ i + 1 := fun e => by subst e; exact h2.ne rfl
    omega
  have hoffc : ∀ j, j < g → d (f (g - 1)) (f 0) ≠ f j := by
    intro j hj he
    obtain ⟨h1, h2⟩ := hd _ _ hcl
    rw [he] at h1 h2
    have c1 := hchord' (g - 1) j (by omega) hj h1
    have c2 := hchord' j 0 hj (by omega) h2
    have n1 : g - 1 ≠ j := fun e => by rw [e] at h1; exact h1.ne rfl
    have n2 : j ≠ 0 := fun e => by rw [e] at h2; exact h2.ne rfl
    omega
  have hdist : ∀ i i', i + 1 < g → i' + 1 < g → i < i' →
      d (f i) (f (i + 1)) ≠ d (f i') (f (i' + 1)) := by
    intro i i' hi hi' hlt he
    obtain ⟨a1, a2⟩ := hd _ _ (hadj i hi)
    obtain ⟨b1, b2⟩ := hd _ _ (hadj i' hi')
    rw [← he] at b1 b2
    exact hext3 _ (hoff i hi) i (i + 1) (i' + 1) (by omega) (by omega) hi' a1.symm a2 b2
  have hdistc : ∀ i, i + 1 < g → d (f i) (f (i + 1)) ≠ d (f (g - 1)) (f 0) := by
    intro i hi he
    obtain ⟨a1, a2⟩ := hd _ _ (hadj i hi)
    obtain ⟨b1, b2⟩ := hd _ _ hcl
    rw [← he] at b1 b2
    by_cases hlt : i + 1 < g - 1
    · exact hext3 _ (hoff i hi) i (i + 1) (g - 1) (by omega) hlt (by omega) a1.symm a2 b1.symm
    · exact hext3 _ (hoff i hi) 0 i (g - 1) (by omega) (by omega) (by omega) b2 a1.symm b1.symm
  -- the path `f 0, …, f (g - 1)` and Part 2
  obtain ⟨p, hpl, hps, hpd⟩ :=
    exists_seqWalk (G := G) f (g - 1) (fun i hi => hadj i (by omega)) (g - 1) le_rfl
  have hp : p.IsPath :=
    isPath_of_support f (g - 1) p hps (fun i j hi hj => hinj i j (by omega) (by omega))
  have hmem := mem_support_of_seq f (g - 1) p hps
  refine cycle_detour d p hp (by rw [hpl]; omega) hcl ?_ ?_ ?_ (hd _ _ hcl).1 (hd _ _ hcl).2
    ?_ ?_ L (by rw [hpl]; omega) (by rw [hpl]; omega)
  · intro e he
    obtain ⟨i, hi, h1, h2⟩ := hpd e he
    rw [h1, h2]
    exact hd _ _ (hadj i (by omega))
  · intro e he hm
    obtain ⟨i, hi, h1, h2⟩ := hpd e he
    rw [h1, h2] at hm
    obtain ⟨j, hj, hje⟩ := (hmem _).mp hm
    exact hoff i (by omega) j (by omega) hje.symm
  · intro e he e' he' hee
    obtain ⟨i, hi, h1, h2⟩ := hpd e he
    obtain ⟨i', hi', h1', h2'⟩ := hpd e' he'
    rw [h1, h2, h1', h2'] at hee
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · exact absurd hee (hdist i i' (by omega) (by omega) hlt)
    · exact Dart.ext _ _ (Prod.ext (h1.trans h1'.symm) (h2.trans h2'.symm))
    · exact absurd hee.symm (hdist i' i (by omega) (by omega) hlt)
  · intro hm
    obtain ⟨j, hj, hje⟩ := (hmem _).mp hm
    exact hoffc j (by omega) hje.symm
  · intro e he hee
    obtain ⟨i, hi, h1, h2⟩ := hpd e he
    rw [h1, h2] at hee
    exact hdistc i (by omega) hee

/-- `[g, 2 g]` contains a power of two `2 ^ k` with `k ≥ 2`, for `g ≥ 2`. -/
theorem exists_pow_two_between (g : ℕ) (hg : 2 ≤ g) :
    ∃ k, 2 ≤ k ∧ g ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * g := by
  refine ⟨Nat.log 2 g + 1, ?_, ?_, ?_⟩
  · have := Nat.log_pos (b := 2) (by omega) hg
    omega
  · exact (Nat.lt_pow_succ_log_self (by omega) g).le
  · rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : g ≠ 0)
    omega

/-- **Lemma T₀.** If every edge lies in a triangle and some cycle has length at least 4, then
some cycle has length `2 ^ k` with `k ≥ 2`. No finiteness is needed. -/
theorem lemmaT0 (htri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hlong : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 4 ≤ c.length) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have hP : ∃ n, 4 ≤ n ∧ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = n := by
    obtain ⟨v, c, hc, hl⟩ := hlong
    exact ⟨c.length, hl, v, c, hc, rfl⟩
  obtain ⟨hg4, v, c, hc, hclen⟩ := Nat.find_spec hP
  have hmin : ∀ n, 4 ≤ n → n < Nat.find hP →
      ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≠ n :=
    fun n h4 hn w c' hc' hl => Nat.find_min hP hn ⟨h4, w, c', hc', hl⟩
  rcases (show Nat.find hP = 4 ∨ 5 ≤ Nat.find hP by omega) with h4 | h5
  · exact ⟨2, v, c, le_rfl, hc, by rw [hclen, h4]; decide⟩
  obtain ⟨k, hk2, hk1, hk⟩ := exists_pow_two_between (Nat.find hP) (by omega)
  have hlen : c.length = Nat.find hP := hclen
  obtain ⟨w, c', hc', hl'⟩ := stretch_minimal htri (fun i => c.getVert i) (Nat.find hP) h5
    (fun i j hi hj hij => hc.getVert_injOn' (show i ≤ c.length - 1 by omega)
      (show j ≤ c.length - 1 by omega) hij)
    (fun i hi => c.adj_getVert_succ (by omega))
    (by
      show G.Adj (c.getVert (Nat.find hP - 1)) (c.getVert 0)
      rw [Walk.getVert_zero]
      have := c.adj_getVert_succ (i := Nat.find hP - 1) (by omega)
      rwa [show Nat.find hP - 1 + 1 = c.length by omega, Walk.getVert_length] at this)
    hmin (2 ^ k) hk1 hk
  exact ⟨k, w, c', hk2, hc', hl'⟩

/- ## Part 5: a cycle of length at least 4, by a longest path -/

/-- In a finite graph in which every edge lies in a triangle, let `u` have a neighbour, and let
every vertex reachable from `u`, except possibly `x` and `y`, have degree at least 3. Then some
cycle has length at least 4. The two ends of a longest path, and the second vertex of the path,
would otherwise be three vertices of degree at most 2. -/
theorem exists_long_cycle [Fintype V] [DecidableRel G.Adj]
    (htri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (u x y : V) (hu : ∃ w, G.Adj u w)
    (hdeg : ∀ v, G.Reachable u v → v ≠ x → v ≠ y → 3 ≤ G.degree v) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 4 ≤ c.length := by
  classical
  by_contra hno
  push Not at hno
  -- index paths of length `N` starting in the component of `u`
  have hbound : ∀ N, (∃ f : ℕ → V, (∀ i j, i ≤ N → j ≤ N → f i = f j → i = j) ∧
      (∀ i, i < N → G.Adj (f i) (f (i + 1))) ∧ G.Reachable u (f 0)) →
      N < Fintype.card V := by
    rintro N ⟨f, hinj, -, -⟩
    have hf : Function.Injective (fun i : Fin (N + 1) => f i) := by
      intro i j hij
      exact Fin.ext (hinj i j (by omega) (by omega) hij)
    have := Fintype.card_le_of_injective _ hf
    simp only [Fintype.card_fin] at this
    omega
  let P : ℕ → Prop := fun N => ∃ f : ℕ → V, (∀ i j, i ≤ N → j ≤ N → f i = f j → i = j) ∧
    (∀ i, i < N → G.Adj (f i) (f (i + 1))) ∧ G.Reachable u (f 0)
  have hP0 : P 0 := ⟨fun _ => u, by intros; omega, by intros; omega, Reachable.refl u⟩
  have hPN : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ n, P n → n ≤ Nat.findGreatest P (Fintype.card V) :=
    fun n hn => Nat.le_findGreatest (hbound n hn).le hn
  set N := Nat.findGreatest P (Fintype.card V) with hN
  -- every neighbour of the start of a longest path lies on it, at position 1 or 2
  have hend : ∀ f : ℕ → V, (∀ i j, i ≤ N → j ≤ N → f i = f j → i = j) →
      (∀ i, i < N → G.Adj (f i) (f (i + 1))) → G.Reachable u (f 0) →
      ∀ w, G.Adj (f 0) w → w = f 1 ∨ (w = f 2 ∧ 2 ≤ N) := by
    intro f hinj hadj hr w hw
    have hon : ∃ i, i ≤ N ∧ w = f i := by
      by_contra hoff
      push Not at hoff
      have hP1 : P (N + 1) := by
        refine ⟨fun t => if t = 0 then w else f (t - 1), ?_, ?_, ?_⟩
        · intro i j hi hj hij
          try dsimp only at hij
          split_ifs at hij <;> first
            | omega
            | (refine absurd hij (hoff _ ?_); omega)
            | (refine absurd hij.symm (hoff _ ?_); omega)
            | (have := hinj _ _ (by omega) (by omega) hij; omega)
        · intro i hi
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · simpa using hw.symm
          · have := hadj (i - 1) (by omega)
            rw [Nat.sub_add_cancel hpos] at this
            simpa [Nat.pos_iff_ne_zero.mp hpos] using this
        · simpa using hr.trans hw.reachable
      have := hmax _ hP1
      omega
    obtain ⟨i, hi, rfl⟩ := hon
    have hi0 : i ≠ 0 := fun h => by subst h; exact hw.ne rfl
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hi⟩
    · exfalso
      obtain ⟨v, c, hc, hl⟩ := cycle_of_fun f (i + 1) (by omega)
        (fun a b ha hb => hinj a b (by omega) (by omega)) (fun a ha => hadj a (by omega))
        (by rw [Nat.add_sub_cancel]; exact hw.symm)
      have := hno v c hc
      omega
  -- the start of a longest path is `x` or `y`
  have hlow : ∀ f : ℕ → V, (∀ i j, i ≤ N → j ≤ N → f i = f j → i = j) →
      (∀ i, i < N → G.Adj (f i) (f (i + 1))) → G.Reachable u (f 0) →
      f 0 = x ∨ f 0 = y := by
    intro f hinj hadj hr
    by_contra hxy
    push Not at hxy
    have h3 := hdeg (f 0) hr hxy.1 hxy.2
    rw [← card_neighborFinset_eq_degree] at h3
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (lt_of_lt_of_le (by omega : 2 < 3) h3)
    rw [mem_neighborFinset] at ha hb hc
    rcases hend f hinj hadj hr a ha with rfl | ⟨rfl, -⟩ <;>
    rcases hend f hinj hadj hr b hb with rfl | ⟨rfl, -⟩ <;>
    rcases hend f hinj hadj hr c hc with rfl | ⟨rfl, -⟩ <;>
    first | exact hab rfl | exact hac rfl | exact hbc rfl
  obtain ⟨f, hinj, hadj, hr⟩ := hPN
  have hN1 : 1 ≤ N := by
    obtain ⟨w, hw⟩ := hu
    refine hmax 1 ⟨fun t => if t = 0 then u else w, ?_, ?_, ?_⟩
    · intro i j hi hj hij
      try dsimp only at hij
      split_ifs at hij <;> first
        | omega
        | exact absurd hij hw.ne
        | exact absurd hij.symm hw.ne
    · intro i hi
      obtain rfl : i = 0 := by omega
      simpa using hw
    · simp
  -- the triangle on the first edge forces `f 0 ~ f 2`
  obtain ⟨z, hz0, hz1⟩ := htri (f 0) (f 1) (hadj 0 (by omega))
  have hN2 : 2 ≤ N ∧ G.Adj (f 0) (f 2) := by
    rcases hend f hinj hadj hr z hz0 with rfl | ⟨rfl, h2⟩
    · exact absurd rfl hz1.ne
    · exact ⟨h2, hz0⟩
  have hreach : ∀ t, t ≤ N → G.Reachable u (f t) := by
    intro t ht
    induction t with
    | zero => exact hr
    | succ t ih => exact (ih (by omega)).trans (hadj t (by omega)).reachable
  -- three ends of longest paths: `f 0`, `f 1` (swap the first two vertices) and `f N`
  have h0 := hlow f hinj hadj hr
  have h1 := hlow (fun t => if t = 0 then f 1 else if t = 1 then f 0 else f t) ?_ ?_ ?_
  rotate_left
  · intro i j hi hj hij
    try dsimp only at hij
    split_ifs at hij <;> first
      | omega
      | (have := hinj _ _ (by omega) (by omega) hij; omega)
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · simpa using (hadj 0 (by omega)).symm
    · simpa using hN2.2
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h0' : i + 1 ≠ 0 := by omega
      have h1' : i + 1 ≠ 1 := by omega
      simpa [h0, h1, h0', h1'] using hadj i hi
  · simpa using hreach 1 (by omega)
  have hNN := hlow (fun t => f (N - t))
    (fun i j hi hj hij => by have := hinj _ _ (by omega) (by omega) hij; omega)
    (fun i hi => by
      have := (hadj (N - (i + 1)) (by omega)).symm
      rwa [show N - (i + 1) + 1 = N - i by omega] at this)
    (by simpa using hreach N le_rfl)
  simp only [↓reduceIte, Nat.sub_zero] at h1 hNN
  have d01 : f 0 ≠ f 1 := fun h => by have := hinj 0 1 (by omega) (by omega) h; omega
  have d0N : f 0 ≠ f N := fun h => by have := hinj 0 N (by omega) le_rfl h; omega
  have d1N : f 1 ≠ f N := fun h => by have := hinj 1 N (by omega) le_rfl h; omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hNN with hN' | hN' <;>
    first
      | exact d01 (h0.trans h1.symm)
      | exact d0N (h0.trans hN'.symm)
      | exact d1N (h1.trans hN'.symm)

/- ## Lemma T and Lemma T* -/

/-- **Lemma T\*.** Let `G` be finite, every edge in a triangle, and `u` a vertex with a
neighbour such that every vertex reachable from `u` other than `x` and `y` has degree at least 3.
Then `G` has a cycle of length `2 ^ k` with `k ≥ 2`. -/
theorem lemmaTstar [Fintype V] [DecidableRel G.Adj]
    (htri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (u x y : V) (hu : ∃ w, G.Adj u w)
    (hdeg : ∀ v, G.Reachable u v → v ≠ x → v ≠ y → 3 ≤ G.degree v) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  lemmaT0 htri (exists_long_cycle htri u x y hu hdeg)

/-- **Lemma T.** A finite nonempty graph with minimum degree at least 3 in which every edge lies
in a triangle has a cycle of length `2 ^ k` with `k ≥ 2`. -/
theorem lemmaT [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (htri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (hdeg : 3 ≤ G.minDegree) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hd : ∀ v, 3 ≤ G.degree v := fun v => hdeg.trans (G.minDegree_le_degree v)
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).mp (by have := hd u; omega)
  exact lemmaTstar htri u u u ⟨w, hw⟩ (fun v _ _ _ => hd v)

/-- **Lemma T, one vertex of degree 2** (Case 1 of D3′). A finite graph in which every edge lies
in a triangle, with one vertex `r` of degree 2 and all other degrees at least 3, has a cycle of
length `2 ^ k` with `k ≥ 2`. -/
theorem lemmaT_one_low [Fintype V] [DecidableRel G.Adj]
    (htri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (r : V) (hr : G.degree r = 2) (hdeg : ∀ v, v ≠ r → 3 ≤ G.degree v) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj r).mp (by omega)
  exact lemmaTstar htri r r r ⟨w, hw⟩ (fun v _ hv _ => hdeg v hv)

/-- **Lemma T for a subgraph.** If a subgraph `G' ≤ G` has every edge in a triangle of `G'` and
a cycle of length at least 4, then `G` has a cycle of length `2 ^ k` with `k ≥ 2`. -/
theorem lemmaT0_le {G' : SimpleGraph V} (hle : G' ≤ G)
    (htri : ∀ x y, G'.Adj x y → ∃ z, G'.Adj x z ∧ G'.Adj y z)
    (hlong : ∃ (v : V) (c : G'.Walk v v), c.IsCycle ∧ 4 ≤ c.length) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨k, v, c, hk, hc, hl⟩ := lemmaT0 (G := G') htri hlong
  exact ⟨k, v, c.mapLe hle, hk, hc.mapLe hle, by rw [Walk.length_mapLe, hl]⟩

/-- **Lemma T, triangle-edge form** (Case R, part 1 of D3′). Let `T` be the graph of the edges of
`G` that lie in a triangle. If `T` has a cycle of length at least 4, then `G` has a cycle of length
`2 ^ k` with `k ≥ 2`. So either Lemma T applies, or every cycle of `G` made of triangle edges is a
single triangle. No finiteness and no degree condition are needed. -/
theorem lemmaT_triangle_edges
    (hlong : ∃ (v : V) (c : (SimpleGraph.fromRel fun x y => G.Adj x y ∧
      ∃ z, G.Adj x z ∧ G.Adj y z).Walk v v), c.IsCycle ∧ 4 ≤ c.length) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  refine lemmaT0_le ?_ ?_ hlong
  · intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h.1
    · exact h.1.symm
  · intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    obtain ⟨-, h⟩ := h
    have hxy : G.Adj x y := h.elim (fun h => h.1) (fun h => h.1.symm)
    obtain ⟨z, hxz, hyz⟩ : ∃ z, G.Adj x z ∧ G.Adj y z :=
      h.elim (fun h => h.2) (fun h => h.2.imp fun _ hz => ⟨hz.2, hz.1⟩)
    refine ⟨z, ?_, ?_⟩
    · rw [SimpleGraph.fromRel_adj]
      exact ⟨hxz.ne, Or.inl ⟨hxz, y, hxy, hyz.symm⟩⟩
    · rw [SimpleGraph.fromRel_adj]
      exact ⟨hyz.ne, Or.inl ⟨hyz, x, hxy.symm, hxz.symm⟩⟩

/-- Three distinct elements cannot lie in a set of two. -/
theorem not_three_in_two {α : Type*} {a b c u v : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) (hc : c = u ∨ c = v) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp_all

/-- Three distinct elements of `{w, x, y}` include `x` and `y`. -/
theorem three_in_three {α : Type*} {a b c w x y : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = w ∨ a = x ∨ a = y) (hb : b = w ∨ b = x ∨ b = y) (hc : c = w ∨ c = x ∨ c = y) :
    (a = x ∨ b = x ∨ c = x) ∧ (a = y ∨ b = y ∨ c = y) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all

/-- A vertex of degree at least 3 has three distinct neighbours. -/
theorem three_nbrs [Fintype V] [DecidableRel G.Adj] {v : V} (h : 3 ≤ G.degree v) :
    ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (lt_of_lt_of_le (by omega : 2 < 3) h)
  rw [mem_neighborFinset] at ha hb hc
  exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩

/-- A vertex of degree at least 3 has a neighbour outside any two given vertices. -/
theorem exists_nbr_ne [Fintype V] [DecidableRel G.Adj] {v : V} (h : 3 ≤ G.degree v) (u w : V) :
    ∃ a, G.Adj v a ∧ a ≠ u ∧ a ≠ w := by
  obtain ⟨n1, n2, n3, h1, h2, h3, h12, h13, h23⟩ := three_nbrs h
  by_contra hne
  push Not at hne
  have key : ∀ n, G.Adj v n → n = u ∨ n = w := fun n hn => by
    by_cases e : n = u
    · exact Or.inl e
    · exact Or.inr (hne n hn e)
  exact not_three_in_two h12 h13 h23 (key _ h1) (key _ h2) (key _ h3)

end LemmaT

/- ### Lemma T* applied to G minus r -/

/-- If every edge avoiding `r` lies in a triangle avoiding `r`, Lemma T* applied to `G` with the
edges at `r` deleted gives a cycle of length `2 ^ k`. Here `r` has degree 2 and every other vertex
has degree at least 3. -/
theorem tri_avoiding {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V)
    (hr : G.degree r = 2) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (ht : ∀ a b, G.Adj a b → a ≠ r → b ≠ r → ∃ z, z ≠ r ∧ G.Adj a z ∧ G.Adj b z) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_two] at hr
  obtain ⟨x, y, -, hN⟩ := hr
  have hrx : G.Adj r x := by
    rw [← mem_neighborFinset, hN]
    simp
  have hNr : ∀ w, G.Adj r w → w = x ∨ w = y := by
    intro w hw
    rw [← mem_neighborFinset, hN] at hw
    simpa using hw
  have hxr : x ≠ r := hrx.ne.symm
  -- `G` with the edges at `r` deleted
  let G' : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ≠ r ∧ b ≠ r
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hle : G' ≤ G := fun _ _ h => h.1
  have : DecidableRel G'.Adj := fun a b =>
    inferInstanceAs (Decidable (G.Adj a b ∧ a ≠ r ∧ b ≠ r))
  have htri : ∀ a b, G'.Adj a b → ∃ z, G'.Adj a z ∧ G'.Adj b z := by
    rintro a b ⟨hab, har, hbr⟩
    obtain ⟨z, hzr, haz, hbz⟩ := ht a b hab har hbr
    exact ⟨z, ⟨haz, har, hzr⟩, ⟨hbz, hbr, hzr⟩⟩
  obtain ⟨w, hxw, hwr, -⟩ := exists_nbr_ne (hdeg x hxr) r r
  have hdeg' : ∀ v, G'.Reachable x v → v ≠ x → v ≠ y → 3 ≤ G'.degree v := by
    intro v hv hvx hvy
    have hvr : v ≠ r := by
      intro e
      rw [e] at hv
      obtain ⟨p⟩ := hv
      have hq : ∀ q : G'.Walk r x, False := fun q => by
        cases q with
        | nil => exact hxr rfl
        | cons h _ => exact h.2.1 rfl
      exact hq p.reverse
    have hnr : ∀ n, G.Adj v n → n ≠ r := fun n hn e => by
      rw [e] at hn
      rcases hNr v hn.symm with e' | e' <;> contradiction
    obtain ⟨n1, n2, n3, h1, h2, h3, h12, h13, h23⟩ := three_nbrs (hdeg v hvr)
    rw [← card_neighborFinset_eq_degree]
    refine Finset.two_lt_card.mpr ⟨n1, ?_, n2, ?_, n3, ?_, h12, h13, h23⟩
    · rw [mem_neighborFinset]
      exact ⟨h1, hvr, hnr n1 h1⟩
    · rw [mem_neighborFinset]
      exact ⟨h2, hvr, hnr n2 h2⟩
    · rw [mem_neighborFinset]
      exact ⟨h3, hvr, hnr n3 h3⟩
  obtain ⟨k, v, c, hk, hc, hl⟩ := lemmaTstar (G := G') htri x x y ⟨w, hxw, hxr, hwr⟩ hdeg'
  exact ⟨k, v, c.mapLe hle, hk, hc.mapLe hle, by rw [Walk.length_mapLe, hl]⟩

/- ### The reduction -/

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3.H2 := by
  intro h1 h2 V G _ _ r hr hdeg hcut hpar hpie
  by_cases hd : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 3
  · exact h1 V G r hr hdeg hcut hpar hpie hd
  · have hd' : ∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length := by
      push Not at hd
      obtain ⟨u, v, huv⟩ := hd
      exact ⟨u, v, fun p => by have := huv p; omega⟩
    by_cases ht : ∃ a b : V, G.Adj a b ∧ a ≠ r ∧ b ≠ r ∧
        ∀ z, z ≠ r → G.Adj a z → ¬ G.Adj b z
    · exact h2 V G r hr hdeg hcut hpar hpie hd' ht
    · push Not at ht
      exact tri_avoiding G r hr hdeg ht

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1
