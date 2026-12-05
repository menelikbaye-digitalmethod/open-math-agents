import Mathlib
/-! # Tensors of minimal rank in Schur modules
https://mathoverflow.net/questions/390097

Use the Young symmetrizer alternating columns after symmetrizing rows. Slots of the diagram are numbered by `Fin d`. The bound counts permutations preserving the columns. -/
namespace OMA.S_mo_390097
abbrev Tensor (d n : ℕ) := (Fin d → Fin n) → ℂ
abbrev Perm (d : ℕ) := Equiv.Perm (Fin d)
def groupSet {d : ℕ} (label : Fin d → ℕ) := Finset.univ.filter (fun p : Perm d => ∀ i, label (p i) = label i)
noncomputable def young {d n : ℕ} (row col : Fin d → ℕ) (T : Tensor d n) : Tensor d n := fun x =>
  ∑ p ∈ groupSet col, (Equiv.Perm.sign p : ℤ) * ∑ q ∈ groupSet row, T (x ∘ p ∘ q)
def low {d n : ℕ} (r : ℕ) : Set (Tensor d n) := {T | ∃ a : Fin r → Fin d → Fin n → ℂ, ∀ x, T x = ∑ k, ∏ i, a k i (x i)}
theorem main : ∀ (d n : ℕ) (lam : Fin n → ℕ) (row : Fin d → Fin n) (col : Fin d → ℕ),
  0 < d → Antitone lam → Function.Injective (fun i => (row i, col i)) →
  (∀ j k, k < lam j ↔ ∃ i, row i = j ∧ col i = k) →
  let R := (groupSet col).card
  ∃ T : Tensor d n, T ≠ 0 ∧ T ∈ Set.range (young (fun i => (row i).val) col) ∧ T ∈ low R ∧ T ∈ closure (low R) := by sorry
end OMA.S_mo_390097
