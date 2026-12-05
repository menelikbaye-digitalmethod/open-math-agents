import Mathlib

/-!
# On weight enumerators of codes

Source: https://mathoverflow.net/questions/244369
Credit: @Venkat-RJ

For each pair of exponents, the question asks for a fixed finite field and
a family of linear codes of constant positive dimension-to-length ratio.
The length tends to infinity along the family. We use coordinate-permutation
automorphisms and interpret the displayed bounds as big O and big Omega.
The source writes an upper bound for distance. It gives no strict upper
bound below one for the rate. This statement therefore includes rate one.
The possible requirement of an interior rate changes the answer and is
discussed separately in the linked research note.
-/

open Filter Finset
open scoped Topology

namespace OMA.S_mo_244369

abbrev Word (F : Type) (n : ℕ) := Fin n → F
abbrev Code (F : Type) [Field F] (n : ℕ) := Submodule F (Word F n)

noncomputable def support {F : Type} [Field F] {ι : Type} [Fintype ι] (w : ι → F) : Finset ι := by
  classical
  exact univ.filter fun i => w i ≠ 0

noncomputable def weight {F : Type} [Field F] {ι : Type} [Fintype ι] (w : ι → F) : ℕ := (support w).card

def minimum {F : Type} [Field F] {n : ℕ} (C : Code F n) (d : ℕ) : Prop :=
  (∃ w ∈ C, w ≠ 0 ∧ weight w = d) ∧ ∀ w ∈ C, w ≠ 0 → d ≤ weight w

noncomputable def multiplicity {F : Type} [Field F] {n : ℕ} (C : Code F n) (d : ℕ) : ℕ :=
  {w : Word F n | w ∈ C ∧ weight w = d}.ncard

noncomputable def symmetries {F : Type} [Field F] {n : ℕ} (C : Code F n) : ℕ :=
  {σ : Equiv.Perm (Fin n) | ∀ w : Word F n, w ∈ C ↔ w ∘ σ ∈ C}.ncard

/-- Bounds hold from some length onward, with constants independent of the length. -/
def admissible {F : Type} [Field F] (length : ℕ → ℕ) (C : ∀ t, Code F (length t))
    (d : ℕ → ℕ) (α β : ℝ) : Prop :=
  Tendsto length atTop atTop ∧ ∃ R U V L : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < U ∧ 0 < V ∧ 0 < L ∧
    ∀ᶠ t : ℕ in atTop,
      let n := length t
      (Module.finrank F (C t) : ℝ) = R * n ∧ minimum (C t) (d t) ∧
      (d t : ℝ) ≤ U * (n : ℝ)^α ∧
      (multiplicity (C t) (d t) : ℝ) ≤ V * (2 : ℝ)^((n : ℝ)^β) ∧
      L * ((n - ⌈(n : ℝ)^β⌉₊).factorial : ℝ) ≤ (symmetries (C t) : ℝ)

theorem main : ∀ α β : ℝ, 0 < β → β < α → α < 1 →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (length : ℕ → ℕ)
      (C : ∀ t, Code F (length t)) (d : ℕ → ℕ), admissible length C d α β := by
  sorry

end OMA.S_mo_244369
