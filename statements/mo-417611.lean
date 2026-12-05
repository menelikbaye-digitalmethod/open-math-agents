import Mathlib

namespace OMA.S_mo_417611

abbrev Edge (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}
abbrev Incident {d : ℕ} (v : Fin d) :=
  {e : Edge d // e.val.1 = v ∨ e.val.2 = v}

def node (r : ℕ) : ℚ := (2 * (r : ℚ) + 1) / 3
def weight (r : ℕ) : ℚ := (r : ℚ) * (r + 1 : ℚ) / (2 * node r)

theorem main : ∀ d r : ℕ,
    (∑ x : Edge d → Fin r, ∏ v : Fin d, ∑ e : Incident v, ((x e.val).val + 1 : ℚ)) =
    ∑ h : Edge d → Bool,
      (∏ e, if h e then weight r else (r : ℚ) - weight r) *
      ∏ v : Fin d, ∑ e : Incident v, (if h e.val then node r else 0) := by
  sorry

end OMA.S_mo_417611
