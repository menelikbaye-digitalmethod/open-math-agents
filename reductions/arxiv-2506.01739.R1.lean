import OMAStatements.S_arxiv_2506_01739
import Mathlib

-- Reduction arxiv-2506.01739.R1: the Brown–Erdős–Sós (10,8) limit equals 3/16
-- (Pikhurko–Sun, Conjecture 1.3) splits into its two halves.
--   H1: the lower bound. For every a < 3/16 there are, for all large n, 3-uniform hypergraphs
--       on n vertices with no 8 edges on at most 10 vertices and at least a·n² edges.
--       This is proved in Pikhurko–Sun (arXiv:2506.01739) via conflict-free hypergraph matchings.
--   H2: the upper bound (open; best known constant 5053/26544, arXiv:2610.03323). For every
--       c > 3/16, for all large n, every such hypergraph has at most c·n² edges.
-- main: the supremum defining `extremalCount` is attained (bounded set of naturals), so the
-- two bounds squeeze `extremalCount n / n²` to 3/16.

namespace OMA.R_arxiv_2506_01739_R1

open OMA.S_arxiv_2506_01739 Filter
open scoped Topology

/-- Lower bound (Pikhurko–Sun construction). -/
def H1 : Prop := ∀ a : ℝ, a < 3 / 16 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∃ edges : Finset (Finset (Fin n)), (∀ e ∈ edges, e.card = 3) ∧ AvoidsEightInTen edges ∧
    a * (n : ℝ) ^ 2 ≤ (edges.card : ℝ)

/-- Upper bound (the open half). -/
def H2 : Prop := ∀ c : ℝ, 3 / 16 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ edges : Finset (Finset (Fin n)), (∀ e ∈ edges, e.card = 3) → AvoidsEightInTen edges →
    (edges.card : ℝ) ≤ c * (n : ℝ) ^ 2

lemma bdd (n : ℕ) : BddAbove {m | ∃ edges : Finset (Finset (Fin n)),
    (∀ e ∈ edges, e.card = 3) ∧ AvoidsEightInTen edges ∧ edges.card = m} := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro m ⟨edges, -, -, rfl⟩
  exact Finset.card_le_univ edges

lemma nonempty_set (n : ℕ) : ({m | ∃ edges : Finset (Finset (Fin n)),
    (∀ e ∈ edges, e.card = 3) ∧ AvoidsEightInTen edges ∧ edges.card = m} : Set ℕ).Nonempty := by
  refine ⟨0, ∅, by simp, ?_, rfl⟩
  intro chosen hc hcard
  have : chosen = ∅ := Finset.subset_empty.mp hc
  subst this
  simp at hcard

lemma le_extremalCount {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) (hav : AvoidsEightInTen edges) :
    edges.card ≤ extremalCount n :=
  le_csSup (bdd n) ⟨edges, h3, hav, rfl⟩

lemma extremalCount_mem (n : ℕ) : ∃ edges : Finset (Finset (Fin n)),
    (∀ e ∈ edges, e.card = 3) ∧ AvoidsEightInTen edges ∧ edges.card = extremalCount n :=
  Nat.sSup_mem (nonempty_set n) (bdd n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_01739.main := by
  intro h1 h2
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := h1 ((a + 3 / 16) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    obtain ⟨edges, h3, hav, hcard⟩ := hN n (le_of_max_le_left hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hle : (edges.card : ℝ) ≤ extremalCount n := by
      exact_mod_cast le_extremalCount edges h3 hav
    rw [lt_div_iff₀ hpos]
    nlinarith
  · intro b hb
    obtain ⟨N, hN⟩ := h2 ((b + 3 / 16) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    obtain ⟨edges, h3, hav, hcard⟩ := extremalCount_mem n
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hle := hN n (le_of_max_le_left hn) edges h3 hav
    rw [hcard] at hle
    rw [div_lt_iff₀ hpos]
    nlinarith

end OMA.R_arxiv_2506_01739_R1
