import Mathlib

/-!
# Matching imaginary parts after multiplying principal ideal generators by cubes

Source: https://mathoverflow.net/questions/39801
Credit: @RGerhardt-Pressmind

For negative squarefree D, the condition D ≢ 1 (mod 4) says that
ℤ[√D] is the full ring of integers, as assumed in the question.
The two ideal cubes are principal. Independence of their classes of order
three means that none of the eight nontrivial products I^i J^j with
0 ≤ i,j < 3 is principal. Scaling the actual imaginary part by the fixed
nonzero real number √|D| identifies it with the coefficient of √D.

The displayed question omits a nonzero condition. Its ideal-class
construction multiplies by nonzero principal ideals, and its elliptic curve
requires a nonzero common imaginary coefficient. We state that reading.
-/
namespace OMA.S_mo_39801

/-- Two ideal classes independently generate a group of exponent three when
their cubes are principal and no other relation occurs among these powers. -/
def IndependentModThree {D : ℤ} (I J : Ideal (Zsqrtd D)) : Prop :=
  ∀ i j : Fin 3, (i ≠ 0 ∨ j ≠ 0) →
    ¬ ∃ t : Zsqrtd D, I^i.val * J^j.val = Ideal.span {t}

/-- The shared coefficient is nonzero, so both quadratic-integer multipliers
are nonzero as required for changing ideal representatives. -/
def MatchingCubes {D : ℤ} (u v : Zsqrtd D) : Prop :=
  ∃ α β : Zsqrtd D, (u * α^3).im = (v * β^3).im ∧ (u * α^3).im ≠ 0

theorem main : ∀ (D : ℤ), D < 0 → Squarefree D → D % 4 ≠ 1 →
    ∀ (I J : Ideal (Zsqrtd D)) (u v : Zsqrtd D),
      u ≠ 0 → v ≠ 0 →
      I^3 = Ideal.span {u} → J^3 = Ideal.span {v} →
      IndependentModThree I J → MatchingCubes u v := by
  sorry

end OMA.S_mo_39801
