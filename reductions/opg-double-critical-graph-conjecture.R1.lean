import OMAStatements.S_opg_double_critical_graph_conjecture

-- Reduction opg-double-critical-graph-conjecture.R1 of Double-critical graph conjecture
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The double-critical conjecture split by the chromatic number.

Proved here: a connected graph with no edge has at most one vertex, so it is complete; and if `G` has
an edge `uv` and `χ(G) ≤ 2`, then `χ(G - u - v) + 2 = χ(G) ≤ 2` forces `G - u - v` to be empty, so
`G` is the edge `uv`, which is `K₂`. A finite graph has finite chromatic number, so the remaining
cases are `χ = 3` (`H1`), `χ ∈ {4, 5}` (`H2`, known) and `χ ≥ 6` (`H3`, open).
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R1

open OMA.S_opg_double_critical_graph_conjecture SimpleGraph

/-- Chromatic number 3. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    G.chromaticNumber = 3 → G = ⊤

/-- Chromatic number 4 or 5: known (the case 5 is due to Mozhan and to Stiebitz, 1987). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    4 ≤ G.chromaticNumber → G.chromaticNumber ≤ 5 → G = ⊤

/-- The open case: chromatic number at least 6. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    6 ≤ G.chromaticNumber → G = ⊤

/-- A connected graph without edges has at most one vertex, so it is complete. -/
lemma eq_top_of_no_adj {V : Type} (G : SimpleGraph V) (hc : G.Connected)
    (h : ∀ u v, ¬ G.Adj u v) : G = ⊤ := by
  ext a b
  simp only [top_adj]
  constructor
  · exact fun hab => G.ne_of_adj hab
  · intro hab
    exfalso
    obtain ⟨p⟩ := hc.preconnected a b
    cases p with
    | nil => exact hab rfl
    | cons hadj _ => exact h _ _ hadj

/-- A double-critical graph with an edge and chromatic number at most 2 is `K₂`. -/
lemma eq_top_of_le_two {V : Type} (G : SimpleGraph V) (hd : IsDoubleCritical G) {u v : V}
    (huv : G.Adj u v) (h2 : G.chromaticNumber ≤ 2) : G = ⊤ := by
  have hk := hd.2 u v huv
  have h0 : (G.induce ({u, v} : Set V)ᶜ).chromaticNumber = 0 := by
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber :=
      Order.one_le_iff_ne_zero.mpr hne
    have h3 : (1 : ℕ∞) + 2 ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber + 2 := by gcongr
    rw [hk] at h3
    have := h3.trans h2
    norm_num at this
  rw [chromaticNumber_eq_zero_iff] at h0
  have hall : ∀ w : V, w = u ∨ w = v := by
    intro w
    by_contra hw
    push Not at hw
    exact h0.false ⟨w, by simp [hw.1, hw.2]⟩
  ext a b
  simp only [top_adj]
  constructor
  · exact fun hab => G.ne_of_adj hab
  · intro hab
    rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
    · exact absurd rfl hab
    · exact huv
    · exact huv.symm
    · exact absurd rfl hab

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_double_critical_graph_conjecture.main := by
  intro h1 h2 h3 V _ G hd
  by_cases he : ∃ u v, G.Adj u v
  · obtain ⟨u, v, huv⟩ := he
    have hfin : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.colorable_of_fintype.chromaticNumber_le)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    rcases (by omega : n ≤ 2 ∨ n = 3 ∨ (4 ≤ n ∧ n ≤ 5) ∨ 6 ≤ n) with h | h | ⟨h4, h5⟩ | h6
    · exact eq_top_of_le_two G hd huv (by rw [← hn]; exact_mod_cast h)
    · exact h1 V G hd (by rw [← hn, h]; rfl)
    · exact h2 V G hd (by rw [← hn]; exact_mod_cast h4) (by rw [← hn]; exact_mod_cast h5)
    · exact h3 V G hd (by rw [← hn]; exact_mod_cast h6)
  · push Not at he
    exact eq_top_of_no_adj G hd.1 he

end OMA.R_opg_double_critical_graph_conjecture_R1
