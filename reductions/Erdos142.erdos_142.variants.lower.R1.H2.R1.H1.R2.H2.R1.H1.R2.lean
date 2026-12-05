import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1

/-!
# Bertrand Prime-Cyclic Freiman Embedding Reduction for 6-AP Unit Increment

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H1` (single-step unit
log-density increment for 6-AP-free subsets of `[1, N]`) by factoring out the wraparound-free
Freiman embedding into a Bertrand prime cyclic group `ZMod q` (`2 * N < q ≤ 4 * N`):

1. `H1`: Every nonempty 6-AP-free `S ⊆ [1, N]` (`N ≥ 2`) embeds via `Nat.cast` into `ZMod q`
   for some prime `2 * N < q ≤ 4 * N` with unchanged cardinality, no nontrivial 6-APs in `ZMod q`,
   and cyclic density at least `|S| / (4 * N)`.
2. `H2`: Single-step unit density increment for 6-AP-free subsets `S ⊆ [1, N]` equipped with
   a Bertrand prime-cyclic 6-AP-free Freiman image `E ⊆ ZMod q`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R2

open Real

/-- Wraparound-free Bertrand prime-cyclic Freiman embedding for 6-AP-free subsets of `[1, N]`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S) →
    ∃ q : ℕ, q.Prime ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      E.card = S.card ∧
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
      (S.card : ℝ) / (4 * (N : ℝ)) ≤ (E.card : ℝ) / (q : ℝ)

/-- Unit density increment for 6-AP-free subsets equipped with a Bertrand prime-cyclic image. -/
def H2 : Prop :=
  ∃ D₀ L₀ T₀ : ℝ, 0 < D₀ ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S) →
    (∃ q : ℕ, q.Prime ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      E.card = S.card ∧
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
      (S.card : ℝ) / (4 * (N : ℝ)) ≤ (E.card : ℝ) / (q : ℝ)) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' + 1 ≤ p ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D₀ / Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨D₀, L₀, T₀, hD₀, hinc⟩ := h2
  refine ⟨D₀, L₀, T₀, hD₀, fun N S hN2 hSsub hSpos hSfree hpT hbudget => ?_⟩
  exact hinc N S hN2 hSsub hSpos hSfree (h1 N S hN2 hSsub hSpos hSfree) hpT hbudget

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R2
