import Mathlib

/-!
# Eigenvalues of Certain Matrices

Source: https://mathoverflow.net/questions/478193
Problem on MathOverflow (CC BY-SA 4.0).

For any `θ : ℝ`, let `R θ` be the `2 × 2` rotation matrix
`[[cos (2πθ), sin (2πθ)], [-sin (2πθ), cos (2πθ)]]`.
For positive integers `d, m, n, r` with `r ^ d ≡ 1 [MOD m]`, define the `2d × 2d`
block matrices:
- `A = diag(R (1/m), R (r/m), ..., R (r^(d-1)/m))`,
- `B` with `I₂` on the superdiagonal blocks `(i, i + 1)` for `i + 1 < d` and
  `R (d/n)` in the bottom-left block `(d - 1, 0)`.

For `0 ≤ a < m` and `0 ≤ b < n`, the characteristic polynomial of `A ^ a * B ^ b`
over `ℂ` factors completely into linear factors with roots `exp (± 2πi · theta)`
where `g = gcd(b, d)`, `L = d / g`, and
`theta(s, k) = k / L + (a / (m * L)) * ∑_{t=0}^{L-1} r ^ ((s + t * b) % d) + b / n`
for `0 ≤ s < g` and `0 ≤ k < L`.
-/

open Polynomial Real

namespace OMA.S_mo_478193

noncomputable def R (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * π * θ), Real.sin (2 * π * θ); -Real.sin (2 * π * θ), Real.cos (2 * π * θ)]

noncomputable def A (d m r : ℕ) : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℝ :=
  fun x y => if x.1 = y.1 then R ((r : ℝ) ^ (x.1 : ℕ) / m) x.2 y.2 else 0

noncomputable def B (d n : ℕ) : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℝ :=
  fun x y =>
    if (x.1 : ℕ) + 1 < d then
      (if (y.1 : ℕ) = (x.1 : ℕ) + 1 then (1 : Matrix (Fin 2) (Fin 2) ℝ) x.2 y.2 else 0)
    else
      (if (y.1 : ℕ) = 0 then R ((d : ℝ) / n) x.2 y.2 else 0)

noncomputable def theta (d m n r a b s k : ℕ) : ℝ :=
  (k : ℝ) / (d / Nat.gcd b d : ℕ) +
    (a : ℝ) / (m * (d / Nat.gcd b d : ℕ)) *
      ∑ t ∈ Finset.range (d / Nat.gcd b d), (r : ℝ) ^ ((s + t * b) % d) +
    (b : ℝ) / n

theorem main :
    ∀ d m n r a b : ℕ, 0 < d → 0 < m → 0 < n → 0 < r → r ^ d ≡ 1 [MOD m] → a < m → b < n →
      ((A d m r ^ a * B d n ^ b).map (fun x : ℝ => (x : ℂ))).charpoly =
        ∏ s : Fin (Nat.gcd b d), ∏ k : Fin (d / Nat.gcd b d),
          (X - C (Complex.exp (2 * π * Complex.I * theta d m n r a b s k))) *
            (X - C (Complex.exp (-(2 * π * Complex.I * theta d m n r a b s k)))) := by
  sorry

end OMA.S_mo_478193
