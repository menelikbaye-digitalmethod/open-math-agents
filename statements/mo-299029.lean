import Mathlib

namespace OMA.S_mo_299029

/-!
MathOverflow 299029: osculating conics of the normal sections of a surface.

The surface is the graph `z = f (x, y)` with `f 0 = 0` and `D f 0 = 0`, so the point is the
origin and the normal is the `z`-axis. The normal plane at angle `θ` is spanned by
`dir θ = (cos θ, sin θ)` and the normal; in its coordinates `(t, z)` (the point
`t • dir θ + z e₃`) the normal section is the curve `z = f (t • dir θ)`.
The osculating conic of a plane curve is a conic with contact of order at least four
(five-point contact) at the point.

We write `D n f v` for the `n`-th derivative of `f` at `0` applied to `(v, …, v)`; in
coordinates it is `∑ binom(n, i) ∂ⁿf/∂xⁱ∂yⁿ⁻ⁱ (0) vₓⁱ v_yⁿ⁻ⁱ`. So `D 2 f (dir θ)` is the normal
curvature `k(θ) = k₁ cos² θ + k₂ sin² θ` of Euler's formula.

The answer (Euler's formula for osculating conics):
* in a non-asymptotic direction (`k(θ) ≠ 0`) the osculating conic of the normal section is
  unique and is `k/2 t² + D₃/(3k) t z + (3 k D₄ - 4 D₃²)/(18 k³) z² = z`;
* it is a parabola if and only if `5 D₃² = 3 k D₄`; so all of them are parabolas exactly when
  this holds for every `θ`;
* off the asymptotic directions, the surface swept by these conics is the algebraic surface
  `9 II⁴ + 6 z II² C₃ + z² (3 II Q₄ - 4 C₃²) - 18 z II³ = 0`, where `II`, `C₃`, `Q₄` are the
  second, third and fourth derivative forms of `f` at `0` evaluated at `(x, y)`.
-/

/-- The unit vector of angle `θ` in the tangent plane. -/
noncomputable def dir (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The normal section of the graph of `f` in the normal plane containing `dir θ`, as the
height `z` over the plane coordinate `t`. -/
noncomputable def normalSection (f : ℝ × ℝ → ℝ) (θ t : ℝ) : ℝ := f (t • dir θ)

/-- A plane conic `a t² + b t z + c z² + d t + e z + g = 0`, given by its coefficients. -/
structure Conic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  g : ℝ

/-- The left-hand side of the equation of a conic. -/
def Conic.eval (P : Conic) (t z : ℝ) : ℝ :=
  P.a * t ^ 2 + P.b * t * z + P.c * z ^ 2 + P.d * t + P.e * z + P.g

/-- The equation of the conic is not trivial. -/
def Conic.Nontrivial (P : Conic) : Prop := ∃ t z : ℝ, P.eval t z ≠ 0

/-- The conic `P` osculates the normal section at `t = 0`: it has contact of order at least
four with it, that is `P (t, z(t)) = o(t⁴)`. -/
def Osculates (P : Conic) (f : ℝ × ℝ → ℝ) (θ : ℝ) : Prop :=
  Asymptotics.IsLittleO (nhds 0) (fun t => P.eval t (normalSection f θ t)) (fun t => t ^ 4)

/-- The `n`-th derivative of `f` at the origin applied to `(v, …, v)`. -/
noncomputable def D (n : ℕ) (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ n f 0 (fun _ => v)

/-- The set swept by the osculating conics of all normal sections at the origin. -/
def oscSurface (f : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ θ t : ℝ, ∃ P : Conic, Osculates P f θ ∧ P.Nontrivial ∧
    (p.1, p.2.1) = t • dir θ ∧ P.eval t p.2.2 = 0}

/-- Euler's equation for the osculating conics of the normal sections: their explicit
equation, the parabola criterion, and the equation of the surface they sweep. -/
theorem main : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 4 f → f 0 = 0 → fderiv ℝ f 0 = 0 →
    (∀ θ : ℝ, D 2 f (dir θ) ≠ 0 → ∀ P : Conic, Osculates P f θ ↔
      ∃ μ : ℝ, ∀ t z : ℝ, P.eval t z = μ * (D 2 f (dir θ) / 2 * t ^ 2
        + D 3 f (dir θ) / (3 * D 2 f (dir θ)) * t * z
        + (3 * D 2 f (dir θ) * D 4 f (dir θ) - 4 * D 3 f (dir θ) ^ 2)
          / (18 * D 2 f (dir θ) ^ 3) * z ^ 2 - z)) ∧
    (∀ θ : ℝ, D 2 f (dir θ) ≠ 0 → ∀ P : Conic, Osculates P f θ → P.Nontrivial →
      (P.b ^ 2 - 4 * P.a * P.c = 0 ↔
        5 * D 3 f (dir θ) ^ 2 = 3 * D 2 f (dir θ) * D 4 f (dir θ))) ∧
    (∀ x y z : ℝ, D 2 f (x, y) ≠ 0 → ((x, y, z) ∈ oscSurface f ↔
      9 * D 2 f (x, y) ^ 4 + 6 * z * D 2 f (x, y) ^ 2 * D 3 f (x, y)
        + z ^ 2 * (3 * D 2 f (x, y) * D 4 f (x, y) - 4 * D 3 f (x, y) ^ 2)
        - 18 * z * D 2 f (x, y) ^ 3 = 0)) := by
  sorry

end OMA.S_mo_299029
