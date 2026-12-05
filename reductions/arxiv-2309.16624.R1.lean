import OMAStatements.S_arxiv_2309_16624
import Mathlib

/-!
# Reduction of arxiv-2309.16624 (generalised majority edge-colourings) to k ≤ 4 and k ≥ 5

Reduces `OMA.S_arxiv_2309_16624.main` by:
1. Proving the unconditional bound `n ≤ k^2 → n = 0` whenever `∀ v : Fin n, k^2 ≤ G.degree v`
   (since `G.degree v < n`), resolving all `n ≤ k^2` cases unconditionally.
2. Proving `n = k^2 + 1 ∧ (∀ v, k^2 ≤ G.degree v) → G = ⊤` (all distinct vertices adjacent).
3. Splitting `k^2 + 1 ≤ n` at the paper's frontier:
   - `H1`: `2 ≤ k ∧ k ≤ 4` (known cases proved in Pękała–Przybyło 2024).
   - `H2`: `5 ≤ k` (the open conjecture).
-/

namespace OMA.R_arxiv_2309_16624_R1

open OMA.S_arxiv_2309_16624

lemma eq_zero_of_le_sq {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, k ^ 2 ≤ G.degree v) (hle : n ≤ k ^ 2) : n = 0 := by
  by_contra hn
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  let v0 : Fin n := ⟨0, hpos⟩
  have h1 : k ^ 2 ≤ G.degree v0 := hdeg v0
  have h2 : G.degree v0 < n := by
    simpa [Fintype.card_fin] using G.degree_lt_card_verts v0
  omega

lemma eq_top_of_eq_sq_add_one {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : n = k ^ 2 + 1) (hdeg : ∀ v, k ^ 2 ≤ G.degree v) : G = ⊤ := by
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · intro huv
    exact G.ne_of_adj huv
  · intro hne
    by_contra hadj
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u ∩ Finset.univ.erase v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · exact (G.ne_of_adj hw).symm
      · rintro rfl; exact hadj hw
    have hcard : G.degree u ≤ (Finset.univ.erase u ∩ Finset.univ.erase v).card :=
      Finset.card_le_card hsub
    have hinter : Finset.univ.erase u ∩ Finset.univ.erase v = (Finset.univ.erase u).erase v := by
      ext w; simp; tauto
    rw [hinter, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hcard
    have hdu := hdeg u
    omega

/-- Known small-`k` regime (`2 ≤ k ≤ 4`) with `k^2 + 1 ≤ n`. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 2 ≤ k → k ≤ 4 → k ^ 2 + 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, k ^ 2 ≤ G.degree v) →
        ∃ c : Sym2 (Fin n) → Fin (k + 1), IsMajorityEdgeColouring G k c

/-- Open regime (`5 ≤ k`) with `k^2 + 1 ≤ n`. -/
def H2 : Prop :=
  ∀ (k n : ℕ), 5 ≤ k → k ^ 2 + 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, k ^ 2 ≤ G.degree v) →
        ∃ c : Sym2 (Fin n) → Fin (k + 1), IsMajorityEdgeColouring G k c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16624.main := by
  intro h1 h2 k n hk G _ hdeg
  by_cases hle : n ≤ k ^ 2
  · have hn0 := eq_zero_of_le_sq G hdeg hle
    subst hn0
    exact ⟨fun _ => 0, fun v => Fin.elim0 v⟩
  · have hn_ge : k ^ 2 + 1 ≤ n := by omega
    by_cases hk4 : k ≤ 4
    · exact h1 k n hk hk4 hn_ge G hdeg
    · exact h2 k n (by omega) hn_ge G hdeg

end OMA.R_arxiv_2309_16624_R1
