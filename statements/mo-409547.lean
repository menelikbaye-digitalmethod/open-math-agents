import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# Correspondence between class group of binary quadratic forms and the narrow class group via Dirichlet composition: an elementary approach?

Source: https://mathoverflow.net/questions/409547

The discriminant is the negative field discriminant of an arbitrary quadratic number field.
The inputs are arbitrary fractional ideals with their oriented integral bases and the
primitive integral norm forms from the correspondence in the question. Their norms are
absolute fractional ideal norms.

For every pair of inputs one can choose properly equivalent representatives with coprime
leading coefficients, the usual preparation for Dirichlet's formula. For any such
representatives coming from bases of the inputs, the three congruences determine a
unique middle coefficient in the stated interval. In a suitable oriented basis of
the product ideal its norm form has exactly the Dirichlet coefficients. In every
oriented basis the norm form of the product is properly equivalent to that form.
Since an imaginary quadratic field has no real embeddings, the narrow ideal class
equivalence here is ordinary ideal class equivalence.
-/

namespace OMA.S_mo_409547

open scoped nonZeroDivisors

/-- An integral binary quadratic form, written by its three coefficients. -/
structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

def Form.eval (f : Form) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

def Form.discr (f : Form) : ℤ :=
  f.b ^ 2 - 4 * f.a * f.c

def Form.Primitive (f : Form) : Prop :=
  ∀ d : ℤ, d ∣ f.a → d ∣ f.b → d ∣ f.c → IsUnit d

def ProperEquivalent (f g : Form) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧
    ∀ x y : ℤ, g.eval x y = f.eval (p * x + q * y) (r * x + s * y)

def Middle (D : ℤ) (f g : Form) (B : ℤ) : Prop :=
  0 ≤ B ∧ B < 2 * f.a * g.a ∧
  B ≡ f.b [ZMOD 2 * f.a] ∧ B ≡ g.b [ZMOD 2 * g.a] ∧
  B ^ 2 ≡ D [ZMOD 4 * f.a * g.a]

def composed (D : ℤ) (f g : Form) (B : ℤ) : Form :=
  ⟨f.a * g.a, B, (B ^ 2 - D) / (4 * f.a * g.a)⟩

abbrev FracIdeal (K : Type*) [Field K] [NumberField K] :=
  FractionalIdeal (NumberField.RingOfIntegers K)⁰ K

def area (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

/-- A basis and its normalized norm form in the convention of the source. -/
structure Associated {K : Type*} [Field K] [NumberField K]
    (D : ℤ) (σ : K →+* ℂ) (I : FracIdeal K) (u v : K) (f : Form) : Prop where
  spans : ∀ z : K, z ∈ I ↔ ∃ x y : ℤ, z = (x : K) * u - (y : K) * v
  oriented : 0 < area (σ u) (σ v)
  leading_pos : 0 < f.a
  discriminant : f.discr = D
  primitive : f.Primitive
  norm_eq : ∀ x y : ℤ, Complex.normSq (σ ((x : K) * u - (y : K) * v)) =
    (FractionalIdeal.absNorm I : ℝ) * (f.eval x y : ℝ)

theorem main : ∀ {K : Type*} [Field K] [NumberField K],
    (Module.finrank ℚ K = 2) → ∀ (D : ℤ),
    NumberField.discr K = D → D < 0 →
    ∀ (σ : K →+* ℂ) (I J : FracIdeal K) (u v u' v' : K) (f g : Form),
    Associated D σ I u v f → Associated D σ J u' v' g →
    (∃ (p q : K) (g' : Form), Associated D σ J p q g' ∧
      ProperEquivalent g g' ∧ f.a.natAbs.Coprime g'.a.natAbs) ∧
    (∀ (p q r s : K) (f' g' : Form),
      Associated D σ I p q f' → Associated D σ J r s g' →
      f'.a.natAbs.Coprime g'.a.natAbs →
      ∃! B, Middle D f' g' B ∧
        (∃ U V : K, Associated D σ (I * J) U V (composed D f' g' B)) ∧
        (∀ (U V : K) (h : Form), Associated D σ (I * J) U V h →
          ProperEquivalent (composed D f' g' B) h)) := by sorry

end OMA.S_mo_409547
