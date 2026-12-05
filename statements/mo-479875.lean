import Mathlib

/-!
# Higher continuous group cohomology of `(ℝ, +)` acting trivially on `ℝ`

MathOverflow #479875 asks whether the higher continuous group cohomology groups
`H^n_{cont}(ℝ, ℝ)` vanish for `(ℝ, +)` acting trivially on `ℝ` (`n ≥ 2`), analogous
to discrete freely generated abelian groups.

We define the inhomogeneous continuous cochain coboundary map `coboundary` on
cochains `f : (Fin n → ℝ) → ℝ` and state that for all `n ≥ 2`, every continuous
`n`-cocycle (`coboundary f = 0`) is the coboundary of a continuous `(n - 1)`-cochain.
-/

namespace OMA.S_mo_479875

/-- The `i`-th face map `(Fin (n + 1) → ℝ) → (Fin n → ℝ)` in the inhomogeneous
bar complex of `(ℝ, +)` with trivial action. -/
def face {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  if (i : ℕ) = 0 then x j.succ
  else if (i : ℕ) = n + 1 then x j.castSucc
  else if j.1 + 1 < i.1 then x j.castSucc
  else if j.1 + 1 = i.1 then x j.castSucc + x j.succ
  else x j.succ

/-- The inhomogeneous group cohomology coboundary operator for `(ℝ, +)` acting
trivially on `ℝ`. -/
def coboundary {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * f (face i x)

/-- For all `n ≥ 2`, every continuous `n`-cocycle on `(ℝ, +)` with trivial coefficients
in `ℝ` is a continuous coboundary (`H^n_{cont}(ℝ, ℝ) = 0`). -/
theorem main :
    ∀ n : ℕ,
      ∀ c : (Fin (n + 2) → ℝ) → ℝ, Continuous c → coboundary c = 0 →
        ∃ g : (Fin (n + 1) → ℝ) → ℝ, Continuous g ∧ coboundary g = c := by
  sorry

end OMA.S_mo_479875
