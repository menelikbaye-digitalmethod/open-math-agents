import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

/-!
# Is the average associator over a finite subloop of octonions necessarily zero?

Source: https://mathoverflow.net/questions/363248 (2020).

For octonions `a, b, c` the associator is `[a,b,c] = a(bc) - (ab)c`. Let `L` be a finite
non-associative subloop of `𝕆`, let `(x_ℓ)_{ℓ ∈ L}` be arbitrary distinct octonions indexed
by `L`, and let `h ∈ L`. The question asks whether the average associator
`(1/|L|) ∑_{ℓ ∈ L} [h, ℓ⁻¹, x_ℓ]` is necessarily zero.

The octonions are built here by the Cayley–Dickson construction from Mathlib's real
quaternions: `𝕆 = ℍ × ℍ` with `(a, b)(c, d) = (ac - d̄b, da + bc̄)`, unit `(1, 0)`,
conjugate `(ā, -b)`, norm `|a|² + |b|²` and inverse `x⁻¹ = x̄ / |x|²`. Addition and real
scaling are the componentwise ones of the product `ℍ × ℍ`; only `mul` is octonionic.

A finite subloop of `𝕆` is a finite set of nonzero octonions containing `1` and closed under
multiplication and inverses (in the Moufang loop `𝕆 ∖ {0}` the divisions are `a \ b = a⁻¹ b`
and `b / a = b a⁻¹`, so this is the same as closure under the loop operations). The
distinct octonions `x_ℓ` are an injective map `x` on `L`.
-/

namespace OMA.S_mo_363248

/-- Octonions as pairs of real quaternions (Cayley–Dickson). The additive structure and real
scaling are those of the product; multiplication is `mul` below. -/
abbrev Oct : Type := Quaternion ℝ × Quaternion ℝ

/-- Octonion multiplication `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
noncomputable def mul (x y : Oct) : Oct :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- The unit octonion `1 = (1, 0)`. -/
noncomputable def one : Oct := (1, 0)

/-- Octonion conjugation `(a, b) ↦ (ā, -b)`. -/
noncomputable def conj (x : Oct) : Oct := (star x.1, -x.2)

/-- The squared norm `|a|² + |b|²`. -/
noncomputable def normSq (x : Oct) : ℝ := Quaternion.normSq x.1 + Quaternion.normSq x.2

/-- The octonion inverse `x⁻¹ = x̄ / |x|²`. -/
noncomputable def inv (x : Oct) : Oct := (normSq x)⁻¹ • conj x

/-- The associator `[a, b, c] = a(bc) - (ab)c`. -/
noncomputable def assoc (a b c : Oct) : Oct := mul a (mul b c) - mul (mul a b) c

/-- `L` is a finite subloop of `𝕆`: nonzero elements, containing `1`, closed under
multiplication and inverses. -/
def IsSubloop (L : Finset Oct) : Prop :=
  one ∈ L ∧ (∀ a ∈ L, a ≠ 0 ∧ inv a ∈ L) ∧ ∀ a ∈ L, ∀ b ∈ L, mul a b ∈ L

/-- `L` is not associative. -/
def NonAssociative (L : Finset Oct) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, assoc a b c ≠ 0

/-- The question's claim: for every finite non-associative subloop `L` of `𝕆`, every `h ∈ L`
and all distinct octonions `x_ℓ` (`ℓ ∈ L`), the average associator vanishes. -/
theorem main :
    ∀ (L : Finset Oct), IsSubloop L → NonAssociative L →
      ∀ h ∈ L, ∀ x : Oct → Oct, Set.InjOn x L →
        (L.card : ℝ)⁻¹ • ∑ l ∈ L, assoc h (inv l) (x l) = 0 := by
  sorry

end OMA.S_mo_363248
