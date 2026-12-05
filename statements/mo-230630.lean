import Mathlib

namespace OMA.S_mo_230630

open Matrix

/-- Truncation at level R loses no transitions into levels at most R. -/
noncomputable def transition (w : ℕ → ℝ) (R : ℕ) :
    Matrix (Fin (R+1)) (Fin (R+1)) ℝ :=
  Fin.cases (Pi.single 0 (1 - w 0)) (fun i =>
    Pi.single i.succ (1 - w (i.val+1)) + Pi.single i.castSucc (w i.val))

/-- The zeroth row is prescribed to vanish, including at the origin.
Consequently the matrix power starts at time one with mass 1-w(0). -/
theorem main : ∀ (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ),
    Antitone w → (∀ r, 0 ≤ w r ∧ w r ≤ 1) →
    (∀ r, F 0 r = 0) → (∀ n, F (n+1) 0 = (1-w 0)^(n+1)) →
    (∀ n r, n < r → F n r = 0) →
    (∀ n r, F (n+1) (r+1) = (1-w (r+1))*F n (r+1) + w r*F n r) →
    ∀ n R : ℕ, ∀ j : Fin (R+1),
      F (n+1) j.val = ((transition w R)^n *ᵥ Pi.single 0 (1-w 0)) j := by sorry

end OMA.S_mo_230630
