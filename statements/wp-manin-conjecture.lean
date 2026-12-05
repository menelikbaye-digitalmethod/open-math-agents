import Mathlib

/-!
# Manin conjecture

Source: https://en.wikipedia.org/wiki/Manin_conjecture
Credit: @whiteblueman

The conjecture in the form of the source: a Fano variety over a number field with Zariski
dense rational points, counted with a height relative to the anticanonical divisor, has
asymptotics `c * B * (log B) ^ (rho - 1)` on a suitable Zariski open subset, where `rho` is
the rank of the Picard group and `c` is a positive constant.

Mathlib has neither the Weil height machine, nor canonical bundles with ampleness, nor
Picard ranks, so - following the concrete encoding used for the Hodge conjecture statement
in this repository - we state the version for Fano hypersurfaces in projective space over
the rationals, where every geometric hypothesis is expressible:

* A hypersurface in `P ^ n` is the zero locus of a homogeneous polynomial `F` of degree
  `d`. For a smooth hypersurface the adjunction formula gives `K_X = O(d - n - 1)`, so the
  hypersurface is Fano exactly when `1 <= d <= n`, and the anticanonical height of a point
  is the standard max-norm height to the power `n + 1 - d`.
* Smoothness is the Jacobian criterion for hypersurfaces: the gradient of `F` does not
  vanish anywhere on the affine cone over the complex numbers.
* Zariski density of the rational points: a homogeneous polynomial vanishing on all
  rational points of the hypersurface vanishes on all its complex points.
* Rational points of projective space over the rationals are primitive integer vectors
  modulo sign; each point is exactly one plus/minus pair, so the counting function is half
  the number of primitive vectors with the required properties. The set counted is finite,
  since the height bound bounds every coordinate.
* The exponent `rho` is existentially quantified. The source fixes `rho` to be the rank of
  the Picard group, which Mathlib cannot express yet; the form stated here is weaker than
  the source and still open for general smooth Fano hypersurfaces over the rationals.
-/

namespace OMA.S_wp_manin_conjecture

open MvPolynomial Finset Filter Asymptotics

/-- `v` is a primitive integer vector: the gcd of the absolute values of its coordinates
is one. -/
def Primitive {n : ℕ} (v : Fin (n + 1) → ℤ) : Prop :=
  Finset.univ.gcd (fun i => (v i).natAbs) = 1

/-- The max-norm of an integer vector; the standard `O(1)` height of the projective point
it represents. -/
def maxNorm {n : ℕ} (v : Fin (n + 1) → ℤ) : ℕ :=
  Finset.univ.sup fun i => (v i).natAbs

/-- Evaluation of a rational polynomial at an integer vector, viewed as a rational
projective point. -/
noncomputable def evalQ {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℚ) (v : Fin (n + 1) → ℤ) : ℚ :=
  P.eval fun i => (v i : ℚ)

/-- Evaluation of a rational polynomial at a complex vector, after base change. -/
noncomputable def evalC {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℚ) (z : Fin (n + 1) → ℂ) : ℂ :=
  (MvPolynomial.map (algebraMap ℚ ℂ) P).eval z

/-- The counting function `N_{U, H}(B)` of the source for the hypersurface cut out by `F`,
the Zariski open part given as the complement of the zero locus of the homogeneous
polynomials in `Gs`, and the anticanonical height, which is the max-norm height to the
power `e`. Each rational projective point is exactly one plus/minus pair of primitive
integer vectors, so the number of points is half the number of primitive vectors counted;
the set counted is finite because the height bound bounds every coordinate. -/
noncomputable def countFn {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℚ)
    (Gs : Set (MvPolynomial (Fin (n + 1)) ℚ)) (e : ℕ) (B : ℝ) : ℝ :=
  (Nat.card {v : Fin (n + 1) → ℤ // Primitive v ∧ evalQ F v = 0 ∧
    (∀ g ∈ Gs, evalQ g v ≠ 0) ∧ ((maxNorm v : ℝ) ^ e ≤ B)}) / 2

/-- Manin's conjecture for smooth Fano hypersurfaces over the rationals. -/
theorem main :
    ∀ (n d : ℕ), 1 ≤ d → d ≤ n →
      ∀ F : MvPolynomial (Fin (n + 1)) ℚ, F.IsHomogeneous d →
        (∀ z : Fin (n + 1) → ℂ, z ≠ 0 → evalC F z = 0 →
          ∃ i, evalC (MvPolynomial.pderiv i F) z ≠ 0) →
        (∀ G : MvPolynomial (Fin (n + 1)) ℚ, (∃ e : ℕ, G.IsHomogeneous e) →
          (∀ v : Fin (n + 1) → ℤ, Primitive v → evalQ F v = 0 → evalQ G v = 0) →
          (∀ z : Fin (n + 1) → ℂ, z ≠ 0 → evalC F z = 0 → evalC G z = 0)) →
        ∃ ρ : ℕ, ∃ Gs : Set (MvPolynomial (Fin (n + 1)) ℚ),
          (∀ g ∈ Gs, ∃ e : ℕ, g.IsHomogeneous e) ∧
          (∃ v : Fin (n + 1) → ℤ, Primitive v ∧ evalQ F v = 0 ∧ (∀ g ∈ Gs, evalQ g v ≠ 0)) ∧
          ∃ c : ℝ, 0 < c ∧
            Asymptotics.IsEquivalent Filter.atTop (countFn F Gs (n + 1 - d))
              (fun B : ℝ => c * B * (Real.log B) ^ (ρ - 1)) := by
  sorry

end OMA.S_wp_manin_conjecture
