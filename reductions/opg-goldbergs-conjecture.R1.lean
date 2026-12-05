import OMAStatements.S_opg_goldbergs_conjecture

-- Reduction opg-goldbergs-conjecture.R1 of Goldberg's conjecture (the Goldberg-Seymour theorem).
-- Source: G. Chen, G. Jing, W. Zang, Proof of the Goldberg-Seymour Conjecture on Edge-Colorings
-- of Multigraphs, arXiv:1901.10316 (https://arxiv.org/abs/1901.10316), together with the
-- standard counting lemma of M. Stiebitz, D. Scheide, B. Toft, L. Favrholdt, Graph Edge
-- Coloring: Vizing's Theorem and Goldberg's Conjecture (Wiley 2012), Theorem 1.4.
--
-- Conventions. A multigraph is (V, E, ends) as in the statement. For a set F of edges, an edge
-- e in F and a colouring psi of F - e with k colours, a colour is PRESENT at a vertex u when
-- some edge of F - e at u has that colour (otherwise it is missing at u). A vertex set U is
--   elementary       when no colour is missing at two distinct vertices of U,
--   closed           when the colour of every boundary edge of U is present at every vertex of U,
--   strongly closed  when moreover distinct boundary edges of U have distinct colours.
--
-- H1 (Chen-Jing-Zang, the step proving their Theorem 2.1 from Theorem 3.10 (i) and
--   Corollary 3.11, arXiv v2 p.19-20): if F is k-critical (not k-edge-colourable, but F - d is
--   for every d in F) with k >= Delta + 1, then for every e in F some k-colouring of F - e has
--   an elementary, strongly closed vertex set U containing the ends of e. In the paper U is the
--   vertex set of a maximal extended Tashkinov tree of the k-triple (G, e, phi); the base case
--   is Tashkinov's theorem (their Theorem 2.7).
-- H2 (Chen-Jing-Zang Theorem 2.2, (iv) implies (i), which is Stiebitz et al. Theorem 1.4, in
--   its counting form): such a set U spans more than k * floor(|U| / 2) edges of F. Each colour
--   class is a matching on U that misses at most one vertex of U or leaves U by exactly one
--   edge, so |U| is odd and every colour has (|U| - 1) / 2 edges inside U; the uncoloured edge
--   e is one more.
-- main, proved here (the reduction to critical multigraphs of their Section 2.2): a minimal
--   set of edges that is not k-edge-colourable is k-critical, so H1 and H2 give a vertex set
--   violating the density hypothesis of the statement.

namespace OMA.R_opg_goldbergs_conjecture_R1

/-- Chen-Jing-Zang: a k-critical edge set with `k ≥ Δ + 1` has, for each of its edges `e`, a
colouring of `F - e` with an elementary, strongly closed vertex set containing the ends of `e`. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ,
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
    ∀ (F : Finset E) (e : E), e ∈ F →
    (¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    (∀ d ∈ F, ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ d → b ≠ d → a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    ∃ (U : Finset V) (ψ : E → Fin k),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → ψ a ≠ ψ b) ∧
      (∀ v ∈ ends e, v ∈ U) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ α : Fin k,
        (∃ a ∈ F, a ≠ e ∧ u ∈ ends a ∧ ψ a = α) ∨ (∃ a ∈ F, a ≠ e ∧ v ∈ ends a ∧ ψ a = α)) ∧
      (∀ a ∈ F, a ≠ e → (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        ∀ u ∈ U, ∃ b ∈ F, b ≠ e ∧ u ∈ ends b ∧ ψ b = ψ a) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        (∃ u ∈ U, u ∈ ends b) → (∃ w, w ∉ U ∧ w ∈ ends b) → ψ a ≠ ψ b)

/-- The counting lemma: an elementary, strongly closed vertex set `U` containing the ends of the
uncoloured edge `e` spans more than `k * ⌊|U| / 2⌋` edges of `F`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ,
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
    ∀ (F : Finset E) (e : E), e ∈ F →
    ∀ (U : Finset V) (ψ : E → Fin k),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → ψ a ≠ ψ b) →
      (∀ v ∈ ends e, v ∈ U) →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ α : Fin k,
        (∃ a ∈ F, a ≠ e ∧ u ∈ ends a ∧ ψ a = α) ∨ (∃ a ∈ F, a ≠ e ∧ v ∈ ends a ∧ ψ a = α)) →
      (∀ a ∈ F, a ≠ e → (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        ∀ u ∈ U, ∃ b ∈ F, b ≠ e ∧ u ∈ ends b ∧ ψ b = ψ a) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        (∃ u ∈ U, u ∈ ends b) → (∃ w, w ∉ U ∧ w ∈ ends b) → ψ a ≠ ψ b) →
      k * (U.card / 2) < (F.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).card

/-- Every edge set that is not `k`-edge-colourable contains a `k`-critical one. -/
lemma exists_critical {V E : Type} (ends : E → Sym2 V) (k : ℕ) (hk : 0 < k)
    (hno : ¬ ∃ c : E → Fin k, ∀ a b : E, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b)
    [Fintype E] :
    ∃ (F : Finset E) (e : E), e ∈ F ∧
      (¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) ∧
      (∀ d ∈ F, ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ d → b ≠ d → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) := by
  classical
  have huniv : ¬ ∃ c : E → Fin k, ∀ a ∈ (Finset.univ : Finset E), ∀ b ∈ (Finset.univ : Finset E),
      a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b := fun ⟨c, hc⟩ =>
    hno ⟨c, fun a b hab h => hc a (Finset.mem_univ _) b (Finset.mem_univ _) hab h⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun F : Finset E => ¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  have hFn := (Finset.mem_filter.mp hF).2
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hFn ⟨fun _ => ⟨0, hk⟩, by simp [h]⟩
  obtain ⟨e, he⟩ := hne
  refine ⟨F, e, he, hFn, ?_⟩
  intro d hd
  by_contra hcon
  have hnot : ¬ ∃ c : E → Fin k, ∀ a ∈ F.erase d, ∀ b ∈ F.erase d, a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b := by
    rintro ⟨c, hc⟩
    exact hcon ⟨c, fun a ha b hb had hbd hab h =>
      hc a (Finset.mem_erase.mpr ⟨had, ha⟩) b (Finset.mem_erase.mpr ⟨hbd, hb⟩) hab h⟩
  have h1 := hmin (F.erase d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  have h2 := Finset.card_erase_lt_of_mem hd
  omega

/-- A vertex set containing both ends of a non-loop edge has at least two vertices. -/
lemma two_le_card {V : Type} (z : Sym2 V) (hz : ¬ z.IsDiag) (U : Finset V)
    (hU : ∀ v ∈ z, v ∈ U) : 2 ≤ U.card := by
  induction z using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => hz (Sym2.mk_isDiag_iff.mpr h)
    exact Finset.one_lt_card.mpr ⟨x, hU x (Sym2.mem_mk_left x y), y, hU y (Sym2.mem_mk_right x y), hxy⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_goldbergs_conjecture.main := by
  intro h1 h2 V E _ _ _ ends hl k hdeg hS
  by_contra hno
  have hE : Nonempty E := by
    by_contra hE
    exact hno ⟨fun e => (hE ⟨e⟩).elim, fun e => (hE ⟨e⟩).elim⟩
  obtain ⟨e0⟩ := hE
  have hk : 0 < k := by
    have := hdeg (ends e0).out.1
    omega
  obtain ⟨F, e, he, hFn, hcrit⟩ := exists_critical ends k hk hno
  obtain ⟨U, ψ, hψ, hU, hel, hcl, hst⟩ := h1 V E ends hl k hdeg F e he hFn hcrit
  have hcount := h2 V E ends hl k hdeg F e he U ψ hψ hU hel hcl hst
  have hle := hS U (two_le_card (ends e) (hl e) U hU)
  have hsub := Finset.card_le_card
    (Finset.filter_subset_filter (fun a => ∀ v : V, v ∈ ends a → v ∈ U) (Finset.subset_univ F))
  omega

end OMA.R_opg_goldbergs_conjecture_R1
