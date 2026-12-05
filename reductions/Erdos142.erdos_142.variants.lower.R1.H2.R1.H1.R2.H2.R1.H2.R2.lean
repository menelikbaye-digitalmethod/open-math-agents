import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1

/-!
# Bertrand Prime-Cyclic Freiman Embedding Reduction for k-AP Unit Increment (k >= 7)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H2` (single-step unit
log-density increment for `k`-AP-free subsets of `[1, N]`, `k ≥ 7`) by factoring out the
wraparound-free Freiman embedding into a Bertrand prime cyclic group `ZMod q` (`2 * N < q ≤ 4 * N`):

1. `H1`: Every nonempty `k`-AP-free `S ⊆ [1, N]` (`k ≥ 7`, `N ≥ 2`) embeds via `Nat.cast` into
   `ZMod q` for some prime `2 * N < q ≤ 4 * N` with unchanged cardinality, no nontrivial `k`-APs
   in `ZMod q`, and cyclic density at least `|S| / (4 * N)`.
2. `H2`: Single-step unit density increment for `k`-AP-free subsets (`k ≥ 7`) equipped with
   a Bertrand prime-cyclic `k`-AP-free Freiman image `E ⊆ ZMod q`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2

open Real

/-- Wraparound-free Bertrand prime-cyclic Freiman embedding for `k`-AP-free subsets (`k ≥ 7`). -/
def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 7 ≤ k → 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ q : ℕ, q.Prime ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      E.card = S.card ∧
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) ∧
      (S.card : ℝ) / (4 * (N : ℝ)) ≤ (E.card : ℝ) / (q : ℝ)

/-- Unit density increment for `k`-AP-free subsets (`k ≥ 7`) equipped with a Bertrand
prime-cyclic Freiman image. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ D₀ L₀ T₀ : ℝ, 0 < D₀ ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    (∃ q : ℕ, q.Prime ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      E.card = S.card ∧
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) ∧
      (S.card : ℝ) / (4 * (N : ℝ)) ≤ (E.card : ℝ) / (q : ℝ)) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' + 1 ≤ p ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D₀ / Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨D₀, L₀, T₀, hD₀, hinc⟩ := h2 k hk
  refine ⟨D₀, L₀, T₀, hD₀, fun N S hN2 hSsub hSpos hSfree hpT hbudget => ?_⟩
  exact hinc N S hN2 hSsub hSpos hSfree (h1 k N S hk hN2 hSsub hSpos hSfree) hpT hbudget

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2
