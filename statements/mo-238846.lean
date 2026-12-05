import Mathlib

/-!
# Universal path functions for finite trees

Source: https://mathoverflow.net/questions/238846 (real, CC BY-SA 4.0)

Every tree on `n` vertices can be labelled by `Fin n`. Convergence in the
finite discrete label space is written as eventual equality. The iterates
are subject to the stated condition (*), which requires membership in the
image of the labelling and convergence to the target.
-/

open Function

namespace OMA.S_mo_238846

def UniversalPath (n k : ℕ) (f : Fin k → Fin k → Fin k) : Prop :=
  ∀ T : SimpleGraph (Fin n), T.IsTree →
    ∃ h : Fin n ↪ Fin k, ∀ x y : Fin n,
      (∀ m : ℕ, ((fun z => f z (h y))^[m]) (h x) ∈ Set.range h) ∧
      (∃ M : ℕ, ∀ m ≥ M, ((fun z => f z (h y))^[m]) (h x) = h y)

theorem main : ∀ n k : ℕ, (∃ f : Fin k → Fin k → Fin k, UniversalPath n k f) ↔ n ≤ k := by
  sorry

end OMA.S_mo_238846
