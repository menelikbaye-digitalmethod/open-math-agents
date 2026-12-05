import OMAStatements.S_mo_449579
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_449579.main := by
  intro V _ G p hp cf
  classical
  obtain ⟨H, _, maxH⟩ := SimpleGraph.exists_isTuranMaximal (V := V) hp
  have h1 : #G.edgeFinset ≤ #H.edgeFinset := maxH.2 cf
  have h2 : #H.edgeFinset = #(SimpleGraph.turanGraph (Fintype.card V) p).edgeFinset :=
    ((SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph hp).mp maxH).some.card_edgeFinset_eq
  have h3 := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := Fintype.card V) (r := p)
  have h4 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have h5 : 2 * p * #G.edgeFinset ≤ (p - 1) * Fintype.card V ^ 2 :=
    le_trans (Nat.mul_le_mul_left _ (h1.trans h2.le)) h3
  have h6 : ((2 * p * #G.edgeFinset : ℕ) : ℝ) ≤ (((p - 1) * Fintype.card V ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h5
  push_cast [Nat.cast_sub (show 1 ≤ p from hp)] at h6
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [h4]
  have e : (1 - 1 / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2
      = ((p : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 / (2 * p) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith
