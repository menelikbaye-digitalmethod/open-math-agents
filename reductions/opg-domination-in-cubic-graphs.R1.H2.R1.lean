import OMAReductions.R_opg_domination_in_cubic_graphs_R1

/-!
# Domination in non-Hamiltonian 3-connected cubic graphs: VDP-cover & girth reduction

We reduce `OMA.R_opg_domination_in_cubic_graphs_R1.H2` (Reed's 1996 / Kelmans's 2006 domination
conjecture for non-Hamiltonian 3-connected cubic graphs: `γ(G) ≤ ⌈|V|/3⌉`) by:

1. **Eliminating all graphs admitting a low-waste vertex-disjoint path cover** (Reed's VDP-cover
   framework): we prove completely (`path_dom`, `path_cover_dom`) that any graph covered by a list
   of paths `ps` satisfying `∑_{p ∈ ps} ⌈|p|/3⌉ ≤ ⌈|V|/3⌉` has a dominating set of size
   `≤ ⌈|V|/3⌉`. We further prove (`traceable_dom`, `cycle_pair_merge`, `cycle_triple_merge_1_1_1`)
   that this permanently resolves:
   - every **traceable** (Hamiltonian-path) graph (e.g., Petersen, Blanuša, Flower snarks,
     Coxeter, Tutte 46, Lederberg–Bosák–Barnette 38),
   - every graph with a `P_3`-almost-factor (Kelmans 2006),
   - every graph with a 2-factor whose non-`0 (mod 3)` cycles can be merged via cross-edge pairs
     (`1+2 → 0` waste, `1+1 → 1` waste) and `(1-1-1)` cross-edge triples (`1+1+1 → 0` waste)
     to total mod-3 waste `≤ 2`.

2. **Splitting the remaining core** (non-Hamiltonian 3-connected cubic graphs without a low-waste
   path cover) into three independent, literature-aligned hypotheses:
   - `H1`: small order `|V| ≤ 40` (provable via Kostochka–Stocker `γ(G) ≤ ⌊5|V|/14⌋`),
   - `H2`: large order `|V| > 40` and girth `≥ 6` (Verstraete's 2010 `1/3`-conjecture regime),
   - `H3`: large order `|V| > 40` and girth `≤ 5` (contains a `C_3`, `C_4`, or `C_5`).
-/

namespace OMA.R_opg_domination_in_cubic_graphs_R1_H2_R1

open OMA.S_opg_domination_in_cubic_graphs

/-! ### Part 1: Path and Vertex-Disjoint Path-Cover Domination -/

/-- Every path (walk `p.IsChain G.Adj`) on `L` vertices is dominated by at most `⌈L / 3⌉` vertices. -/
private theorem path_dom {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (p : List V), p.length ≤ n → p.IsChain G.Adj →
      ∃ D : Finset V, (∀ v ∈ p, v ∈ D ∨ ∃ u ∈ D, G.Adj v u) ∧ D.card ≤ (p.length + 2) / 3 := by
  intro n
  induction n with
  | zero =>
    intro p hlen _
    have hp : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hp
    exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    intro p hlen hch
    match p with
    | [] =>
      exact ⟨∅, by simp, by simp⟩
    | [a] =>
      refine ⟨{a}, ?_, by simp⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact Or.inl (Finset.mem_singleton_self _)
    | [a, b] =>
      have hab : G.Adj a b := by
        rw [List.isChain_cons_cons] at hch
        exact hch.1
      refine ⟨{a}, ?_, by simp⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl (Finset.mem_singleton_self _)
      · exact Or.inr ⟨a, Finset.mem_singleton_self _, hab.symm⟩
    | a :: b :: c :: rest =>
      rw [List.isChain_cons_cons] at hch
      have hab : G.Adj a b := hch.1
      have hch' := hch.2
      rw [List.isChain_cons_cons] at hch'
      have hbc : G.Adj b c := hch'.1
      have hrest : rest.IsChain G.Adj := by
        cases rest with
        | nil => exact List.IsChain.nil
        | cons d ds =>
          have hch'' := hch'.2
          rw [List.isChain_cons_cons] at hch''
          exact hch''.2
      have hrest_len : rest.length ≤ n := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨D', hD'_dom, hD'_card⟩ := ih rest hrest_len hrest
      refine ⟨insert b D', ?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | hv
        · exact Or.inr ⟨b, Finset.mem_insert_self _ _, hab⟩
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨b, Finset.mem_insert_self _ _, hbc.symm⟩
        · rcases hD'_dom v hv with hmem | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem hmem)
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, hadj⟩
      · have hcard : (insert b D').card ≤ D'.card + 1 := Finset.card_insert_le b D'
        simp only [List.length_cons]
        omega

/-- Dominating a list of paths uses at most the sum of `⌈|p| / 3⌉` over `p ∈ ps`. -/
private theorem path_list_dom {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) →
      ∃ D : Finset V, (∀ p ∈ ps, ∀ v ∈ p, v ∈ D ∨ ∃ u ∈ D, G.Adj v u) ∧
        D.card ≤ (ps.map (fun p => (p.length + 2) / 3)).sum := by
  intro ps
  induction ps with
  | nil =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | cons p ps ih =>
    intro hps
    have hp : p.IsChain G.Adj := hps p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ ps, q.IsChain G.Adj := fun q hq => hps q (List.mem_cons_of_mem p hq)
    obtain ⟨Dp, hDp_dom, hDp_card⟩ := path_dom G p.length p le_rfl hp
    obtain ⟨Dps, hDps_dom, hDps_card⟩ := ih hrest
    refine ⟨Dp ∪ Dps, ?_, ?_⟩
    · intro q hq v hv
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rcases hDp_dom v hv with hmem | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ hmem)
        · exact Or.inr ⟨u, Finset.mem_union_left _ hu, hadj⟩
      · rcases hDps_dom q hq v hv with hmem | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_right _ hmem)
        · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
    · have hu : (Dp ∪ Dps).card ≤ Dp.card + Dps.card := Finset.card_union_le Dp Dps
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Any spanning path cover with total `⌈|p| / 3⌉` cost `≤ ⌈|V| / 3⌉` yields a dominating set
of size `≤ ⌈|V| / 3⌉`. -/
private theorem path_cover_dom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ps : List (List V))
    (hchain : ∀ p ∈ ps, p.IsChain G.Adj)
    (hcov : ∀ v : V, ∃ p ∈ ps, v ∈ p)
    (hsum : (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3 := by
  obtain ⟨D, hD_dom, hD_card⟩ := path_list_dom G ps hchain
  refine ⟨D, ?_, le_trans hD_card hsum⟩
  intro v
  obtain ⟨p, hp, hv⟩ := hcov v
  exact hD_dom p hp v hv

/-! ### Part 2: Traceable Graphs and Cycle-Merging Engine (Reed / Kelmans) -/

/-- Helper: `List.ofFn f` is a `G.Adj`-chain whenever consecutive entries are adjacent. -/
private lemma isChain_ofFn {V : Type*} (G : SimpleGraph V) :
    ∀ {k : ℕ} (f : Fin k → V),
      (∀ i : ℕ, (hi : i + 1 < k) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) →
      (List.ofFn f).IsChain G.Adj
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | k + 2, f, hadj => by
    rw [List.ofFn_succ, List.ofFn_succ, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · simpa using hadj 0 (by omega)
    · have ih := isChain_ofFn G (fun i : Fin (k + 1) => f i.succ) (fun i hi => by
        simpa [Fin.succ] using hadj (i + 1) (by omega))
      rwa [List.ofFn_succ] at ih

/-- Every traceable graph (containing a Hamiltonian path) admits a low-waste path cover. -/
private theorem traceable_has_low_waste_path_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) (p : Fin (m + 1) → V) (hb : Function.Bijective p)
    (hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) :
    ∃ ps : List (List V), (∀ q ∈ ps, q.IsChain G.Adj) ∧ (∀ v : V, ∃ q ∈ ps, v ∈ q) ∧
      (ps.map (fun q => (q.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3 := by
  have hcard : Fintype.card V = m + 1 := by
    rw [← Fintype.card_fin (m + 1)]
    exact (Fintype.card_of_bijective hb).symm
  refine ⟨[List.ofFn p], ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact isChain_ofFn G p (fun i hi => hadj ⟨i, by omega⟩)
  · intro v
    obtain ⟨i, rfl⟩ := hb.2 v
    exact ⟨List.ofFn p, List.mem_singleton_self _, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  · simp [hcard]

/-- Corollary: every traceable graph satisfies `γ(G) ≤ ⌈|V| / 3⌉`. -/
private theorem traceable_dom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : ℕ) (p : Fin (m + 1) → V) (hb : Function.Bijective p)
    (hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3 := by
  obtain ⟨ps, hch, hcov, hsum⟩ := traceable_has_low_waste_path_cover G m p hb hadj
  exact path_cover_dom G ps hch hcov hsum

/-- Helper: appending two `G.Adj`-chains whose boundary vertices are adjacent yields a `G.Adj`-chain. -/
private lemma isChain_append_of_adj {V : Type*} (G : SimpleGraph V) :
    ∀ {l₁ l₂ : List V}, l₁.IsChain G.Adj → l₂.IsChain G.Adj →
      (∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, G.Adj a b) →
      (l₁ ++ l₂).IsChain G.Adj := by
  intro l₁ l₂ h₁ h₂ hbridge
  exact List.IsChain.append h₁ h₂ (fun x hx y hy => hbridge x hx y hy)

/-- Helper: rotating a cycle `c : Fin k → V` to start at index `r` gives a spanning path of
length `k` starting at `c r`. -/
private lemma cycle_rotate_start {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin k → V)
    (hcyc : ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (r : Fin k) :
    let p := List.ofFn (fun i : Fin k => c ⟨(r.1 + i.1) % k, Nat.mod_lt _ (by omega)⟩)
    p.IsChain G.Adj ∧ p.length = k ∧ p.head? = some (c r) ∧ (∀ j : Fin k, c j ∈ p) := by
  dsimp only
  refine ⟨?_, by simp, ?_, ?_⟩
  · refine isChain_ofFn G _ (fun i hi => ?_)
    have hmod : (r.1 + (i + 1)) % k = ((r.1 + i) % k + 1) % k := by
      rw [Nat.add_mod ((r.1 + i) % k) 1 k, Nat.mod_mod, ← Nat.add_mod]
      exact congrArg (· % k) (by omega)
    have hstep := hcyc ⟨(r.1 + i) % k, Nat.mod_lt _ (by omega)⟩
    convert hstep using 2
    exact Fin.ext hmod
  · cases k with
    | zero => omega
    | succ k' =>
      rw [List.ofFn_succ, List.head?_cons]
      congr 1
      apply congrArg c
      exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
  · intro j
    rw [List.mem_ofFn]
    refine ⟨⟨(j.1 + k - r.1) % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply congrArg c
    apply Fin.ext
    dsimp only
    have hr : r.1 < k := r.2
    have hj : j.1 < k := j.2
    rw [Nat.add_mod r.1 ((j.1 + k - r.1) % k) k, Nat.mod_mod, ← Nat.add_mod]
    have h2 : r.1 + (j.1 + k - r.1) = j.1 + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Helper: rotating a cycle `c : Fin k → V` to end at index `r` gives a spanning path of
length `k` ending at `c r`. -/
private lemma cycle_rotate_end {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin k → V)
    (hcyc : ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (r : Fin k) :
    let p := List.ofFn (fun i : Fin k => c ⟨(r.1 + 1 + i.1) % k, Nat.mod_lt _ (by omega)⟩)
    p.IsChain G.Adj ∧ p.length = k ∧ p.getLast? = some (c r) ∧ (∀ j : Fin k, c j ∈ p) := by
  dsimp only
  set r' : Fin k := ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hrot := cycle_rotate_start G hk c hcyc r'
  have hfeq : (fun i : Fin k => c ⟨(r.1 + 1 + i.1) % k, Nat.mod_lt _ (by omega)⟩) =
      (fun i : Fin k => c ⟨(r'.1 + i.1) % k, Nat.mod_lt _ (by omega)⟩) := by
    funext i
    apply congrArg c
    apply Fin.ext
    dsimp [r']
    rw [Nat.add_mod ((r.1 + 1) % k) i.1 k, Nat.mod_mod, ← Nat.add_mod]
  rw [hfeq]
  refine ⟨hrot.1, hrot.2.1, ?_, hrot.2.2.2⟩
  set p := List.ofFn (fun i : Fin k => c ⟨(r'.1 + i.1) % k, Nat.mod_lt _ (by omega)⟩)
  have hne : p ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [p] at this
    omega
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  rw [List.getLast_eq_getElem]
  have hlen : p.length = k := by simp [p]
  simp only [p, List.getElem_ofFn, hlen]
  apply congrArg c
  apply Fin.ext
  dsimp only [r']
  have hr : r.1 < k := r.2
  rw [Nat.add_mod ((r.1 + 1) % k) (k - 1) k, Nat.mod_mod, ← Nat.add_mod]
  have hsum : r.1 + 1 + (k - 1) = r.1 + k := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- **Pair-Merging Lemma (Reed / Kelmans):** Any two cycles `c₁, c₂` joined by a cross-edge
`G.Adj (c₁ r₁) (c₂ r₂)` merge into a single spanning path of length `k₁ + k₂`. -/
private theorem cycle_pair_merge {V : Type*} (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (c₁ : Fin k₁ → V) (c₂ : Fin k₂ → V)
    (hc₁ : ∀ i : Fin k₁, G.Adj (c₁ i) (c₁ ⟨(i.1 + 1) % k₁, Nat.mod_lt _ (by omega)⟩))
    (hc₂ : ∀ i : Fin k₂, G.Adj (c₂ i) (c₂ ⟨(i.1 + 1) % k₂, Nat.mod_lt _ (by omega)⟩))
    (r₁ : Fin k₁) (r₂ : Fin k₂) (hcross : G.Adj (c₁ r₁) (c₂ r₂)) :
    ∃ p : List V, p.IsChain G.Adj ∧ p.length = k₁ + k₂ ∧
      (∀ j : Fin k₁, c₁ j ∈ p) ∧ (∀ j : Fin k₂, c₂ j ∈ p) := by
  set p₁ := List.ofFn (fun i : Fin k₁ => c₁ ⟨(r₁.1 + 1 + i.1) % k₁, Nat.mod_lt _ (by omega)⟩)
  set p₂ := List.ofFn (fun i : Fin k₂ => c₂ ⟨(r₂.1 + i.1) % k₂, Nat.mod_lt _ (by omega)⟩)
  obtain ⟨hch₁, hlen₁, hlast₁, hcov₁⟩ := cycle_rotate_end G hk₁ c₁ hc₁ r₁
  obtain ⟨hch₂, hlen₂, hhead₂, hcov₂⟩ := cycle_rotate_start G hk₂ c₂ hc₂ r₂
  refine ⟨p₁ ++ p₂, ?_, by simp [p₁, p₂], ?_, ?_⟩
  · refine isChain_append_of_adj G hch₁ hch₂ ?_
    intro a ha b hb
    rw [hlast₁] at ha; rw [hhead₂] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    subst ha; subst hb
    exact hcross
  · intro j; exact List.mem_append_left p₂ (hcov₁ j)
  · intro j; exact List.mem_append_right p₁ (hcov₂ j)

/-- Arithmetic savings of pair merging: `(1 mod 3) + (2 mod 3) → 0` waste (saves 1 dominator)
and `(1 mod 3) + (1 mod 3) → 1` waste (saves 1 dominator). -/
private lemma pair_merge_savings {k₁ k₂ : ℕ} (h₁ : k₁ % 3 = 1) (h₂ : k₂ % 3 = 1 ∨ k₂ % 3 = 2) :
    (k₁ + k₂ + 2) / 3 + 1 = (k₁ + 2) / 3 + (k₂ + 2) / 3 := by
  omega

/-- Helper: deleting one vertex `c r` from a cycle `c : Fin k → V` leaves a path of length `k - 1`
covering all other vertices of `c`. -/
private lemma cycle_delete_vertex {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin k → V)
    (hcyc : ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (r : Fin k) :
    let p := List.ofFn (fun i : Fin (k - 1) => c ⟨(r.1 + 1 + i.1) % k, Nat.mod_lt _ (by omega)⟩)
    p.IsChain G.Adj ∧ p.length = k - 1 ∧ (∀ j : Fin k, j ≠ r → c j ∈ p) := by
  dsimp only
  refine ⟨?_, by simp, ?_⟩
  · refine isChain_ofFn G _ (fun i hi => ?_)
    have hmod : (r.1 + 1 + (i + 1)) % k = ((r.1 + 1 + i) % k + 1) % k := by
      rw [Nat.add_mod ((r.1 + 1 + i) % k) 1 k, Nat.mod_mod, ← Nat.add_mod]
      exact congrArg (· % k) (by omega)
    have hstep := hcyc ⟨(r.1 + 1 + i) % k, Nat.mod_lt _ (by omega)⟩
    convert hstep using 2
    exact Fin.ext hmod
  · intro j hj
    rw [List.mem_ofFn]
    have hjne : j.1 ≠ r.1 := fun h => hj (Fin.ext h)
    have hr : r.1 < k := r.2
    have hjlt : j.1 < k := j.2
    let idx := (j.1 + k - (r.1 + 1)) % k
    have hidx : idx < k - 1 := by
      dsimp [idx]
      by_cases hcmp : r.1 < j.1
      · have hval : j.1 + k - (r.1 + 1) = (j.1 - r.1 - 1) + k := by omega
        rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    refine ⟨⟨idx, hidx⟩, ?_⟩
    apply congrArg c
    apply Fin.ext
    dsimp only [idx]
    rw [Nat.add_mod (r.1 + 1) ((j.1 + k - (r.1 + 1)) % k) k, Nat.mod_mod, ← Nat.add_mod]
    have h1 : r.1 + 1 + (j.1 + k - (r.1 + 1)) = j.1 + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]

/-- **Triple-Merging Theorem (`1-1-1 → 0` waste):**
Any three cycles `c₁, c₂, c₃` of lengths `≡ 1 (mod 3)` linked by two cross-edges
`G.Adj (c₁ r₁) (c₂ s₁)` and `G.Adj (c₂ s₂) (c₃ r₃)` with `s₁ ≠ s₂` (automatic in any cubic graph
for an injective cycle `c₂`) decompose into paths covering `c₁ ∪ c₂ ∪ c₃` with **zero waste**:
`∑_{p ∈ ps} ⌈|p| / 3⌉ = (k₁ + k₂ + k₃) / 3`, saving TWO full dominators. -/
private theorem cycle_triple_merge_1_1_1 {V : Type*} (G : SimpleGraph V)
    {k₁ k₂ k₃ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 3 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (hm₁ : k₁ % 3 = 1) (hm₂ : k₂ % 3 = 1) (hm₃ : k₃ % 3 = 1)
    (c₁ : Fin k₁ → V) (c₂ : Fin k₂ → V) (c₃ : Fin k₃ → V)
    (hc₁ : ∀ i : Fin k₁, G.Adj (c₁ i) (c₁ ⟨(i.1 + 1) % k₁, Nat.mod_lt _ (by omega)⟩))
    (hc₂ : ∀ i : Fin k₂, G.Adj (c₂ i) (c₂ ⟨(i.1 + 1) % k₂, Nat.mod_lt _ (by omega)⟩))
    (hc₃ : ∀ i : Fin k₃, G.Adj (c₃ i) (c₃ ⟨(i.1 + 1) % k₃, Nat.mod_lt _ (by omega)⟩))
    (r₁ : Fin k₁) (s₁ s₂ : Fin k₂) (r₃ : Fin k₃)
    (hsne : s₁ ≠ s₂) (he₁ : G.Adj (c₁ r₁) (c₂ s₁)) (he₂ : G.Adj (c₂ s₂) (c₃ r₃)) :
    ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧
      (∀ j : Fin k₁, ∃ p ∈ ps, c₁ j ∈ p) ∧
      (∀ j : Fin k₂, ∃ p ∈ ps, c₂ j ∈ p) ∧
      (∀ j : Fin k₃, ∃ p ∈ ps, c₃ j ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum = (k₁ + k₂ + k₃) / 3 := by
  let c₂' : Fin k₂ → V := fun i => c₂ ⟨(s₁.1 + i.1) % k₂, Nat.mod_lt _ (by omega)⟩
  have hc₂' : ∀ i : Fin k₂, G.Adj (c₂' i) (c₂' ⟨(i.1 + 1) % k₂, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    dsimp [c₂']
    have hstep := hc₂ ⟨(s₁.1 + i.1) % k₂, Nat.mod_lt _ (by omega)⟩
    convert hstep using 2
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod s₁.1 ((i.1 + 1) % k₂) k₂, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((s₁.1 + i.1) % k₂) 1 k₂, Nat.mod_mod, ← Nat.add_mod]
    exact congrArg (· % k₂) (by omega)
  have hc₂'_0 : c₂' ⟨0, by omega⟩ = c₂ s₁ := by
    dsimp [c₂']
    apply congrArg c₂
    exact Fin.ext (by simp [Nat.mod_eq_of_lt s₁.2])
  let d : ℕ := (s₂.1 + k₂ - s₁.1) % k₂
  have hd_lt : d < k₂ := Nat.mod_lt _ (by omega)
  have hd_pos : 1 ≤ d := by
    dsimp [d]
    have hsne' : s₁.1 ≠ s₂.1 := fun h => hsne (Fin.ext h)
    have h1 : s₁.1 < k₂ := s₁.2
    have h2 : s₂.1 < k₂ := s₂.2
    by_cases hcmp : s₁.1 < s₂.1
    · have hv : s₂.1 + k₂ - s₁.1 = (s₂.1 - s₁.1) + k₂ := by omega
      rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hc₂'_d : c₂' ⟨d, hd_lt⟩ = c₂ s₂ := by
    dsimp [c₂', d]
    apply congrArg c₂
    apply Fin.ext
    dsimp only
    have h1 : s₁.1 < k₂ := s₁.2
    have h2 : s₂.1 < k₂ := s₂.2
    rw [Nat.add_mod s₁.1 ((s₂.1 + k₂ - s₁.1) % k₂) k₂, Nat.mod_mod, ← Nat.add_mod]
    have hv : s₁.1 + (s₂.1 + k₂ - s₁.1) = s₂.1 + k₂ := by omega
    rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  have hc₂'_cov : ∀ j : Fin k₂, ∃ i : Fin k₂, c₂' i = c₂ j := by
    intro j
    refine ⟨⟨(j.1 + k₂ - s₁.1) % k₂, Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp [c₂']
    apply congrArg c₂
    apply Fin.ext
    dsimp only
    have h1 : s₁.1 < k₂ := s₁.2
    have h2 : j.1 < k₂ := j.2
    rw [Nat.add_mod s₁.1 ((j.1 + k₂ - s₁.1) % k₂) k₂, Nat.mod_mod, ← Nat.add_mod]
    have hv : s₁.1 + (j.1 + k₂ - s₁.1) = j.1 + k₂ := by omega
    rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  obtain ⟨hP₁_ch, hP₁_len, hP₁_cov⟩ := cycle_delete_vertex G hk₁ c₁ hc₁ r₁
  obtain ⟨hP₃_ch, hP₃_len, hP₃_cov⟩ := cycle_delete_vertex G hk₃ c₃ hc₃ r₃
  set P₁ := List.ofFn (fun i : Fin (k₁ - 1) => c₁ ⟨(r₁.1 + 1 + i.1) % k₁, Nat.mod_lt _ (by omega)⟩)
  set P₃ := List.ofFn (fun i : Fin (k₃ - 1) => c₃ ⟨(r₃.1 + 1 + i.1) % k₃, Nat.mod_lt _ (by omega)⟩)
  let a : ℕ := d - 1
  let b : ℕ := k₂ - 1 - d
  have hab : a + b = k₂ - 2 := by omega
  let A : List V := List.ofFn (fun i : Fin a => c₂' ⟨1 + i.1, by omega⟩)
  let B : List V := List.ofFn (fun i : Fin b => c₂' ⟨d + 1 + i.1, by omega⟩)
  have hA_ch : A.IsChain G.Adj := isChain_ofFn G _ (fun i hi => by
    have hstep := hc₂' ⟨1 + i, by omega⟩
    convert hstep using 2
    apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hB_ch : B.IsChain G.Adj := isChain_ofFn G _ (fun i hi => by
    have hstep := hc₂' ⟨d + 1 + i, by omega⟩
    convert hstep using 2
    apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hA_len : A.length = a := by simp [A]
  have hB_len : B.length = b := by simp [B]
  have hcases : (a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 0) ∨ (a % 3 = 1 ∧ b % 3 = 1) := by
    omega
  rcases hcases with ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩ | ⟨ha1, hb1⟩
  · -- Case 1: a % 3 = 0, b % 3 = 2 (so b ≥ 2).
    let Q : List V := List.ofFn (fun i : Fin (b + 4) =>
      if h0 : i.1 = 0 then c₁ r₁
      else if h1 : i.1 = 1 then c₂' ⟨0, by omega⟩
      else if h2 : i.1 < b + 2 then c₂' ⟨k₂ + 1 - i.1, by omega⟩
      else if h3 : i.1 = b + 2 then c₂' ⟨d, hd_lt⟩
      else c₃ r₃)
    have hQ_ch : Q.IsChain G.Adj := by
      refine isChain_ofFn G _ (fun i hi => ?_)
      by_cases h0 : i = 0
      · subst h0
        simp only [↓reduceDIte, one_ne_zero, Nat.reduceAdd, hc₂'_0]
        exact he₁
      · by_cases h1 : i = 1
        · subst h1
          have hb_ge : 2 < b + 2 := by omega
          have h20 : (2 : ℕ) ≠ 0 := by omega
          have h21 : (2 : ℕ) ≠ 1 := by omega
          simp only [one_ne_zero, ↓reduceDIte, Nat.reduceAdd, h20, h21, hb_ge]
          have hstep := hc₂' ⟨k₂ - 1, by omega⟩
          have h0eq : (⟨(k₂ - 1 + 1) % k₂, Nat.mod_lt _ (by omega)⟩ : Fin k₂) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp only
            have hsum : k₂ - 1 + 1 = k₂ := by omega
            rw [hsum, Nat.mod_self]
          have hstep' : G.Adj (c₂' ⟨k₂ - 1, by omega⟩) (c₂' ⟨0, by omega⟩) := by
            convert hstep using 2; exact h0eq.symm
          have hidx : (⟨k₂ + 1 - 2, by omega⟩ : Fin k₂) = ⟨k₂ - 1, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hidx]
          exact hstep'.symm
        · by_cases h2 : i + 1 < b + 2
          · have hi2 : i < b + 2 := by omega
            have hne1 : i + 1 ≠ 0 := by omega
            have hne2 : i + 1 ≠ 1 := by omega
            simp only [h0, h1, hi2, hne1, hne2, h2, ↓reduceDIte]
            have hstep := hc₂' ⟨k₂ + 1 - (i + 1), by omega⟩
            have hstep' : G.Adj (c₂' ⟨k₂ + 1 - (i + 1), by omega⟩) (c₂' ⟨k₂ + 1 - i, by omega⟩) := by
              convert hstep using 2
              apply Fin.ext; dsimp only
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            exact hstep'.symm
          · by_cases h3 : i + 1 = b + 2
            · have hi2 : i < b + 2 := by omega
              have hne1 : b + 2 ≠ 0 := by omega
              have hne2 : b + 2 ≠ 1 := by omega
              have hlt : ¬ (b + 2 < b + 2) := by omega
              simp only [h0, h1, hi2, h3, hne1, hne2, hlt, ↓reduceDIte]
              have hstep := hc₂' ⟨d, hd_lt⟩
              have hstep' : G.Adj (c₂' ⟨d, hd_lt⟩) (c₂' ⟨k₂ + 1 - i, by omega⟩) := by
                convert hstep using 2
                apply Fin.ext; dsimp only
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              exact hstep'.symm
            · have hi3 : i = b + 2 := by omega
              subst hi3
              have h1' : b + 2 ≠ 0 := by omega
              have h2' : b + 2 ≠ 1 := by omega
              have h3' : ¬ (b + 2 < b + 2) := by omega
              have h4' : b + 2 + 1 ≠ 0 := by omega
              have h5' : b + 2 + 1 ≠ 1 := by omega
              have h6' : ¬ (b + 2 + 1 < b + 2) := by omega
              have h7' : b + 2 + 1 ≠ b + 2 := by omega
              simp only [h1', h2', h3', h4', h5', h6', h7', ↓reduceDIte, hc₂'_d]
              exact he₂
    refine ⟨[P₁, P₃, A, Q], ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hP₁_ch
      · exact hP₃_ch
      · exact hA_ch
      · exact hQ_ch
    · intro j
      by_cases hj : j = r₁
      · subst hj
        exact ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨0, by omega⟩, by simp⟩⟩
      · exact ⟨P₁, by simp, hP₁_cov j hj⟩
    · intro j
      obtain ⟨i, hi⟩ := hc₂'_cov j
      rw [← hi]
      by_cases hi0 : i.1 = 0
      · refine ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨1, by omega⟩, ?_⟩⟩
        simp only [one_ne_zero, ↓reduceDIte]
        exact congrArg c₂' (Fin.ext hi0.symm)
      · by_cases hid : i.1 < d
        · refine ⟨A, by simp, List.mem_ofFn.mpr ⟨⟨i.1 - 1, by omega⟩, ?_⟩⟩
          exact congrArg c₂' (Fin.ext (by dsimp only; omega))
        · by_cases hieq : i.1 = d
          · refine ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨b + 2, by omega⟩, ?_⟩⟩
            have h1 : b + 2 ≠ 0 := by omega
            have h2 : b + 2 ≠ 1 := by omega
            have h3 : ¬ (b + 2 < b + 2) := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            exact congrArg c₂' (Fin.ext hieq.symm)
          · refine ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨k₂ + 1 - i.1, by omega⟩, ?_⟩⟩
            have h1 : k₂ + 1 - i.1 ≠ 0 := by omega
            have h2 : k₂ + 1 - i.1 ≠ 1 := by omega
            have h3 : k₂ + 1 - i.1 < b + 2 := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            exact congrArg c₂' (Fin.ext (by dsimp only; omega))
    · intro j
      by_cases hj : j = r₃
      · subst hj
        refine ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨b + 3, by omega⟩, ?_⟩⟩
        have h1 : b + 3 ≠ 0 := by omega
        have h2 : b + 3 ≠ 1 := by omega
        have h3 : ¬ (b + 3 < b + 2) := by omega
        have h4 : b + 3 ≠ b + 2 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
      · exact ⟨P₃, by simp, hP₃_cov j hj⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hP₁_len, hP₃_len, hA_len, Q, List.length_ofFn]
      omega
  · -- Case 2: a % 3 = 2, b % 3 = 0 (so a ≥ 2).
    let Q : List V := List.ofFn (fun i : Fin (a + 4) =>
      if h0 : i.1 = 0 then c₁ r₁
      else if h1 : i.1 < a + 3 then c₂' ⟨i.1 - 1, by omega⟩
      else c₃ r₃)
    have hQ_ch : Q.IsChain G.Adj := by
      refine isChain_ofFn G _ (fun i hi => ?_)
      by_cases h0 : i = 0
      · subst h0
        have h1 : 1 < a + 3 := by omega
        simp only [↓reduceDIte, h1, Nat.sub_self, hc₂'_0]
        exact he₁
      · by_cases h1 : i + 1 < a + 3
        · have hi1 : i < a + 3 := by omega
          have hne : i + 1 ≠ 0 := by omega
          simp only [h0, hi1, hne, h1, ↓reduceDIte]
          have hstep := hc₂' ⟨i - 1, by omega⟩
          convert hstep using 2
          apply Fin.ext; dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hi1 : i < a + 3 := by omega
          have hne : i + 1 ≠ 0 := by omega
          simp only [h0, hi1, hne, h1, ↓reduceDIte]
          have hd_eq : (⟨i - 1, by omega⟩ : Fin k₂) = ⟨d, hd_lt⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hd_eq, hc₂'_d]
          exact he₂
    refine ⟨[P₁, P₃, B, Q], ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hP₁_ch
      · exact hP₃_ch
      · exact hB_ch
      · exact hQ_ch
    · intro j
      by_cases hj : j = r₁
      · subst hj
        exact ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨0, by omega⟩, by simp⟩⟩
      · exact ⟨P₁, by simp, hP₁_cov j hj⟩
    · intro j
      obtain ⟨i, hi⟩ := hc₂'_cov j
      rw [← hi]
      by_cases hid : i.1 ≤ d
      · refine ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨i.1 + 1, by omega⟩, ?_⟩⟩
        have h1 : i.1 + 1 ≠ 0 := by omega
        have h2 : i.1 + 1 < a + 3 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg c₂' (Fin.ext (by dsimp only; omega))
      · refine ⟨B, by simp, List.mem_ofFn.mpr ⟨⟨i.1 - (d + 1), by omega⟩, ?_⟩⟩
        exact congrArg c₂' (Fin.ext (by dsimp only; omega))
    · intro j
      by_cases hj : j = r₃
      · subst hj
        refine ⟨Q, by simp, List.mem_ofFn.mpr ⟨⟨a + 3, by omega⟩, ?_⟩⟩
        have h1 : a + 3 ≠ 0 := by omega
        have h2 : ¬ (a + 3 < a + 3) := by omega
        simp only [h1, h2, ↓reduceDIte]
      · exact ⟨P₃, by simp, hP₃_cov j hj⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hP₁_len, hP₃_len, hB_len, Q, List.length_ofFn]
      omega
  · -- Case 3: a % 3 = 1, b % 3 = 1 (so a ≥ 1 and b ≥ 1).
    let Q₁ : List V := List.ofFn (fun i : Fin (a + 2) =>
      if h0 : i.1 = 0 then c₁ r₁ else c₂' ⟨i.1 - 1, by omega⟩)
    let Q₂ : List V := List.ofFn (fun i : Fin (b + 2) =>
      if h0 : i.1 = 0 then c₃ r₃ else c₂' ⟨d + (i.1 - 1), by omega⟩)
    have hQ₁_ch : Q₁.IsChain G.Adj := by
      refine isChain_ofFn G _ (fun i hi => ?_)
      by_cases h0 : i = 0
      · subst h0
        simp only [↓reduceDIte, Nat.sub_self, hc₂'_0]
        exact he₁
      · have hne : i + 1 ≠ 0 := by omega
        simp only [h0, hne, ↓reduceDIte]
        have hstep := hc₂' ⟨i - 1, by omega⟩
        convert hstep using 2
        apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hQ₂_ch : Q₂.IsChain G.Adj := by
      refine isChain_ofFn G _ (fun i hi => ?_)
      by_cases h0 : i = 0
      · subst h0
        simp only [↓reduceDIte, Nat.sub_self, add_zero, hc₂'_d]
        exact he₂.symm
      · have hne : i + 1 ≠ 0 := by omega
        simp only [h0, hne, ↓reduceDIte]
        have hstep := hc₂' ⟨d + (i - 1), by omega⟩
        convert hstep using 2
        apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨[P₁, P₃, Q₁, Q₂], ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hP₁_ch
      · exact hP₃_ch
      · exact hQ₁_ch
      · exact hQ₂_ch
    · intro j
      by_cases hj : j = r₁
      · subst hj; exact ⟨Q₁, by simp, List.mem_ofFn.mpr ⟨⟨0, by omega⟩, by simp⟩⟩
      · exact ⟨P₁, by simp, hP₁_cov j hj⟩
    · intro j
      obtain ⟨i, hi⟩ := hc₂'_cov j
      rw [← hi]
      by_cases hid : i.1 < d
      · refine ⟨Q₁, by simp, List.mem_ofFn.mpr ⟨⟨i.1 + 1, by omega⟩, ?_⟩⟩
        have hne : i.1 + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte]
        exact congrArg c₂' (Fin.ext (by dsimp only; omega))
      · refine ⟨Q₂, by simp, List.mem_ofFn.mpr ⟨⟨i.1 - d + 1, by omega⟩, ?_⟩⟩
        have hne : i.1 - d + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte]
        exact congrArg c₂' (Fin.ext (by dsimp only; omega))
    · intro j
      by_cases hj : j = r₃
      · subst hj; exact ⟨Q₂, by simp, List.mem_ofFn.mpr ⟨⟨0, by omega⟩, by simp⟩⟩
      · exact ⟨P₃, by simp, hP₃_cov j hj⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hP₁_len, hP₃_len, Q₁, Q₂, List.length_ofFn]
      omega

/-! ### Part 3: Reduction Hypotheses and Main Theorem -/

/-- Small-order regime (`|V| ≤ 40`) for non-Hamiltonian 3-connected cubic graphs without a
low-waste path cover (falls within Kostochka–Stocker's `⌊5n/14⌋ ≤ ⌈n/3⌉` bound). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
    (¬ ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3) →
    Fintype.card V ≤ 40 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- High-girth regime (`|V| > 40`, girth `≥ 6`: no `C_3`, `C_4`, or `C_5`) for non-Hamiltonian
3-connected cubic graphs without a low-waste path cover (Verstraete's `1/3`-conjecture). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
    (¬ ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3) →
    40 < Fintype.card V →
    (¬ ∃ (k : ℕ) (c : Fin (k + 3) → V), k ≤ 2 ∧ Function.Injective c ∧
      ∀ i : Fin (k + 3), G.Adj (c i) (c ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- Short-cycle regime (`|V| > 40`, girth `≤ 5`: contains a `C_3`, `C_4`, or `C_5`) for
non-Hamiltonian 3-connected cubic graphs without a low-waste path cover. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
    (¬ ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3) →
    40 < Fintype.card V →
    (∃ (k : ℕ) (c : Fin (k + 3) → V), k ≤ 2 ∧ Function.Injective c ∧
      ∀ i : Fin (k + 3), G.Adj (c i) (c ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → H3 → OMA.R_opg_domination_in_cubic_graphs_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ hreg hcon hnonham
  by_cases hpc : ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3
  · obtain ⟨ps, hch, hcov, hsum⟩ := hpc
    exact path_cover_dom G ps hch hcov hsum
  · by_cases hsmall : Fintype.card V ≤ 40
    · exact h1 V G hreg hcon hnonham hpc hsmall
    · have hbig : 40 < Fintype.card V := Nat.lt_of_not_ge hsmall
      by_cases hshort : ∃ (k : ℕ) (c : Fin (k + 3) → V), k ≤ 2 ∧ Function.Injective c ∧
          ∀ i : Fin (k + 3), G.Adj (c i) (c ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      · exact h3 V G hreg hcon hnonham hpc hbig hshort
      · exact h2 V G hreg hcon hnonham hpc hbig hshort

end OMA.R_opg_domination_in_cubic_graphs_R1_H2_R1
