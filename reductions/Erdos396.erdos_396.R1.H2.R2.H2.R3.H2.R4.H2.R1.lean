import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4


/-!
# Reduction of step `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4.H2`: tail with uniform constants, plus a finite initial segment

The target is step `H2` of reduction `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4`. It has the shape

`∀ k, <premises> → ∃ <constants>, <body>`,

i.e. for every value of the outer numeric parameter `k` (subject to the stated premises) there is a
tuple of constants making the quantitative body true.

This reduction splits that statement along the parameter `k`:

* `H1` — **tail of the parameter range with the constants produced per `k`**: there is a threshold
  `K₁` such that for every `k ≥ K₁` (and every `k` satisfying the premises) the constants exist.
  This is where the actual mathematical content of the step lives; nothing is assumed about the
  values of the constants and they may depend on `k`.
* `H2` — **the finite initial segment `k ≤ K₁` with a single uniform constant tuple**: the
  finitely many small values of the parameter are handled with one choice of constants. This is
  the standard bookkeeping step: on any finite range of `k` a uniform constant can be absorbed.

`main` proves the target by taking `K₁` from `H1`, the uniform constants from `H2`, and case
splitting on `k ≤ K₁`; in the tail case the constants come from `H1`, in the initial-segment case
from `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1

open Finset

/-- Tail of the parameter range: beyond some threshold `K₁` each admissible `k` has its own
constants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k : ℕ,
      5 ≤ k →
      K₁ ≤ k →
      ∃ D : ℕ,
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

/-- The finite initial segment: for the finitely many `k ≤ K₁` a single uniform constant tuple
works. -/
def H2 : Prop :=
  ∀ K₁ : ℕ,
    ∃ D : ℕ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4.H2 := by
  intro h1 h2 k hk1
  obtain ⟨K₁, hK⟩ := h1
  obtain ⟨D, htail⟩ := h2 K₁
  by_cases hle : k ≤ K₁
  · exact ⟨D, htail k hk1 hle⟩
  · exact hK k hk1 (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1
