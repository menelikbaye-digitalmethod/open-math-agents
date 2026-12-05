import OMAStatements.S_mo_452591

/-!
The 84-by-84 square from jvvk's MathOverflow answer has nine tiles, each
of width plus height 65. Divide all coordinates by 84.

Source: https://mathoverflow.net/a/515772
-/


open OMA.S_mo_452591

def x₀ : Fin 9 → ℚ :=
  ![0, 15 / 84, 36 / 84, 36 / 84, 74 / 84, 15 / 84, 0, 31 / 84, 31 / 84]

def x₁ : Fin 9 → ℚ :=
  ![15 / 84, 36 / 84, 1, 74 / 84, 1, 74 / 84, 31 / 84, 74 / 84, 1]

def y₀ : Fin 9 → ℚ :=
  ![0, 0, 0, 17 / 84, 17 / 84, 44 / 84, 50 / 84, 50 / 84, 72 / 84]

def y₁ : Fin 9 → ℚ :=
  ![50 / 84, 44 / 84, 17 / 84, 44 / 84, 72 / 84, 50 / 84, 1, 72 / 84, 1]

theorem dissection : IsDissection x₀ x₁ y₀ y₁ := by
  unfold IsDissection
  decide +kernel

theorem add_eq (r : Fin 9) : (x₁ r - x₀ r) + (y₁ r - y₀ r) = 65 / 84 := by
  revert r
  decide +kernel

theorem area_ne : ∀ r s, r ≠ s →
    (x₁ r - x₀ r) * (y₁ r - y₀ r) ≠ (x₁ s - x₀ s) * (y₁ s - y₀ s) := by
  decide +kernel


theorem OMA.disproof : ¬(type_of% @OMA.S_mo_452591.main) := by
  intro h
  exact h ⟨9, by decide, x₀, x₁, y₀, y₁,
    dissection, fun r s => (add_eq r).trans (add_eq s).symm,
    area_ne⟩
