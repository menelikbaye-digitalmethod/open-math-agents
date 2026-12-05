import Mathlib

/-!
# Anti-Invariant Polynomials of the Dihedral group

Source: https://mathoverflow.net/questions/184928
Credit: @marcusbuffett

Question (MathOverflow 184928). The dihedral group `D_{2n}` acts on `ℝ[x,y]`. The asker knows
that `Im[(x+iy)^n]` is invariant under the rotation by `2π/n` and odd in `y`, "and even that only
works for `n` odd", and asks:

  "If I want a polynomial invariant under rotation by `2π/n` and odd in `y`, must it be so that
  `n` is odd and my polynomial is a multiple of `Im[(x+iy)^n]`?"

`main` states the negative answer: it is not true that for every `n ≥ 3` and every nonzero real
polynomial `p(x,y)` that is invariant under the rotation by `2π/n` and odd in `y`, the integer `n`
is odd and `p` is a multiple of `Im[(x+iy)^n]`.

Conventions:
* Polynomials are `MvPolynomial (Fin 2) ℝ`, with `x = X 0` and `y = X 1`.
* `Im[(x+iy)^n] = ∑_{k odd} (-1)^((k-1)/2) C(n,k) x^(n-k) y^k` (`imPow n`).
* Invariance under the rotation by `θ = 2π/n` means `p(x cos θ - y sin θ, x sin θ + y cos θ) =
  p(x,y)` for all real `x, y`; odd in `y` means `p(x,-y) = -p(x,y)` for all real `x, y`.
* "A multiple of" means divisibility in `ℝ[x,y]`. We take `n ≥ 3`, so that `D_{2n}` is the
  symmetry group of a regular `n`-gon, and exclude `p = 0`, which is a multiple of everything.
-/

namespace OMA.S_mo_184928

open MvPolynomial

/-- `Im[(x+iy)^n]` as a real polynomial in `x = X 0` and `y = X 1`. -/
noncomputable def imPow (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    if Odd k then C ((-1 : ℝ) ^ (k / 2) * (n.choose k : ℝ)) * X 0 ^ (n - k) * X 1 ^ k else 0

/-- `p` is invariant under the rotation of the plane by the angle `2π/n`. -/
def RotInvariant (n : ℕ) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ x y : ℝ,
    eval ![x * Real.cos (2 * Real.pi / n) - y * Real.sin (2 * Real.pi / n),
      x * Real.sin (2 * Real.pi / n) + y * Real.cos (2 * Real.pi / n)] p = eval ![x, y] p

/-- `p` is odd in `y`: `p(x,-y) = -p(x,y)`. -/
def OddInY (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ x y : ℝ, eval ![x, -y] p = - eval ![x, y] p

/-- Not every nonzero polynomial that is invariant under the rotation by `2π/n` and odd in `y`
forces `n` to be odd and the polynomial to be a multiple of `Im[(x+iy)^n]`. -/
theorem main :
    ¬ ∀ n : ℕ, 3 ≤ n → ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → RotInvariant n p → OddInY p →
      Odd n ∧ imPow n ∣ p := by
  sorry

end OMA.S_mo_184928
