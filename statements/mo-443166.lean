import Mathlib

/-! # Is there some kind of construction of a canonical unirational variety like the one for toric varieties?
https://mathoverflow.net/questions/443166

Test the proposed perfect evaluation pairing for the integral sign representation
in rank one. Its orbit space is represented by absolute values. Each functional
on the orbit space must evaluate by the proposed average with its lifted dual
vector, and perfection requires the functionals to separate orbits.
-/
namespace OMA.S_mo_443166

abbrev Orbit := {r : ℝ // 0 ≤ r}
noncomputable def proj (x : ℝ) : Orbit := ⟨|x|, abs_nonneg x⟩

-- The nonidentity element negates both the character and the cocharacter.
noncomputable def averaged (x u : ℝ) : ℝ := (x * u + (-x) * (-u)) / 2

theorem main : ∃ (F : Set (Orbit → ℝ)) (liftDual : F → ℝ),
    (∀ (f : F) (x : ℝ), f.val (proj x) = averaged x (liftDual f)) ∧
    ∀ a b : Orbit, (∀ f : F, f.val a = f.val b) → a = b := by sorry

end OMA.S_mo_443166
