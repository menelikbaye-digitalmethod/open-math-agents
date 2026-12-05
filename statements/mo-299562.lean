import Mathlib

/-!
# Do the adjoints of the Lefschetz operators always commute?

Source: https://mathoverflow.net/questions/299562
Credit: @t1c1

The asker asks for a projective manifold `M` with Kähler classes `ω₁`, `ω₂` whose dual Lefschetz
operators `Λ₁`, `Λ₂` on `H^*(M, ℝ)` do not commute. `main` says that the blow-up `M` of `ℙ³` at a
point, with one complex structure (`I = J`; each `Λ` depends only on its class `ω`) and the Kähler
classes `2H - E` and `3H - E`, is such an example. Encoding: `H^*(M, ℝ)` has basis
`1, H, E, H^2, E^2, pt` (degrees 0, 2, 2, 4, 4, 6), with `H E = 0` and `H^3 = E^3 = pt`; a linear
map is the matrix whose column `j` is the image of basis vector `j`. `lef a c` is cup product with
`a H + c E` (a Kähler class when `a > -c > 0`), `hdeg` acts on `H^k` as `k - 3`, and `Λ` is dual
to `L` when `[L, Λ] = hdeg` and `[hdeg, Λ] = -2 Λ` (by hard Lefschetz such `Λ` exists and is
unique). `main` states that both dual operators exist and that any two of them do not commute.
-/

namespace OMA.S_mo_299562

/-- Cup product with the pullback `H` of a hyperplane class, in the basis `1, H, E, H^2, E^2, pt`:
`1 ↦ H`, `H ↦ H^2`, `H^2 ↦ pt`, and the other basis vectors go to `0`. -/
def cupH : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0]

/-- Cup product with the exceptional divisor class `E`: `1 ↦ E`, `E ↦ E^2`, `E^2 ↦ pt`, and the
other basis vectors go to `0`. -/
def cupE : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0]

/-- The Lefschetz operator of the class `a H + c E`: cup product with it. -/
def lef (a c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := a • cupH + c • cupE

/-- The grading operator: multiplication by `k - 3` on `H^k`. -/
def hdeg : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![-3, -1, -1, 1, 1, 3]

/-- `Lam` is the dual Lefschetz operator of `L`: `[L, Lam] = hdeg` and `[hdeg, Lam] = -2 Lam`. -/
def IsDual (L Lam : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  L * Lam - Lam * L = hdeg ∧ hdeg * Lam - Lam * hdeg = (-2 : ℝ) • Lam

theorem main : (∃ Lam1, IsDual (lef 2 (-1)) Lam1) ∧ (∃ Lam2, IsDual (lef 3 (-1)) Lam2) ∧
    ∀ Lam1 Lam2, IsDual (lef 2 (-1)) Lam1 → IsDual (lef 3 (-1)) Lam2 →
      Lam1 * Lam2 ≠ Lam2 * Lam1 := by
  sorry

end OMA.S_mo_299562
