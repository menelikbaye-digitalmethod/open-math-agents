import Mathlib

/-!
# Decidability of parquetability in the integer plane

Source: https://mathoverflow.net/questions/435674
Credit: @futurum-dev

Can we decide whether a given nonempty finite subset of the integer plane tiles the
whole plane if each piece may be moved by its own bijective integer linear map
followed by a translation? The answer is yes. The input is encoded by a finite
list of lattice points, with repetitions ignored.
-/

namespace OMA.S_mo_435674

abbrev Point := ℤ × ℤ

def IsPiece (T P : Finset Point) : Prop :=
  ∃ (L : Point ≃ₗ[ℤ] Point) (c : Point), P = T.image (fun x => L x + c)

def Parquettable (T : Finset Point) : Prop :=
  ∃ pieces : Set (Finset Point),
    (∀ P ∈ pieces, IsPiece T P) ∧ ∀ x : Point, ∃! P, P ∈ pieces ∧ x ∈ P

theorem main : ∃ algorithm : ℕ → Bool, Computable algorithm ∧
    ∀ input : List Point, input ≠ [] →
      (algorithm (Encodable.encode input) = true ↔ Parquettable input.toFinset) := by
  sorry

end OMA.S_mo_435674
