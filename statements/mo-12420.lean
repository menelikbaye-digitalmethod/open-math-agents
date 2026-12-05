import Mathlib

/-!
# Asymptotic non-distortion of the separable Hilbert space

Source: https://mathoverflow.net/questions/12420
Credit: @xstreck1

We use real ℓ₂ with its standard coordinate basis. Sequences in the question
are indexed from one, so Lean index i corresponds to position i + 1.
-/

namespace OMA.S_mo_12420

abbrev Hilbert := lp (fun _ : ℕ => ℝ) 2

/-- A positive lower comparison bound makes the seminorm definite. The upper
and lower bounds give precisely equivalence with the usual Hilbert norm. -/
def EquivalentNorm (q : Seminorm ℝ Hilbert) : Prop :=
  ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
    ∀ x : Hilbert, lo * ‖x‖ ≤ q x ∧ q x ≤ hi * ‖x‖

/-- The vectors have norms bounded above and away from zero, and their
coordinate supports lie in successive disjoint finite intervals. -/
def SeminormalizedBlocks (v : ℕ → Hilbert) : Prop :=
  (∃ lo hi : ℝ, 0 < lo ∧ ∀ i, lo ≤ ‖v i‖ ∧ ‖v i‖ ≤ hi) ∧
  ∃ cut : ℕ → ℕ, StrictMono cut ∧
    ∀ i j, (v i) j ≠ 0 → cut i ≤ j ∧ j < cut (i + 1)

/-- A test set of k positions must start at position k or later. -/
def AsymptoticallyNondistortable (C : ℝ) : Prop :=
  ∀ q : Seminorm ℝ Hilbert, EquivalentNorm q →
    ∃ v : ℕ → Hilbert, SeminormalizedBlocks v ∧
      ∀ s : Finset ℕ, (∀ i ∈ s, s.card ≤ i + 1) →
        ∀ x ∈ Submodule.span ℝ (v '' (s : Set ℕ)),
        ∀ y ∈ Submodule.span ℝ (v '' (s : Set ℕ)),
          ‖x‖ = 1 → ‖y‖ = 1 → q x / q y ≤ C

/-- The existence of a uniform constant and the proposed sharpening to every 1 + ε. -/
theorem main :
    (∃ C : ℝ, 1 ≤ C ∧ AsymptoticallyNondistortable C) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticallyNondistortable (1 + ε)) := by
  sorry

end OMA.S_mo_12420
