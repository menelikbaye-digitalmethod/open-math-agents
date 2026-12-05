import Mathlib

/-!
# Characters of the reduced norm-one quaternion group

Source: https://mathoverflow.net/questions/284375/when-is-sl-1-of-a-quaternion-division-algebra-perfect

Over a characteristic-zero field where the first quaternion parameter has a
nonzero square root, the norm-one group is split and every multiplicative
character is trivial. Over the base field, a character compatible with
extension to an algebraic closure is therefore trivial on norm-one points.
-/

namespace OMA.S_mo_284375

abbrev Q (K : Type*) [Field K] (a b : K) := QuaternionAlgebra K a 0 b

def reducedNorm {K : Type*} [Field K] {a b : K} (q : Q K a b) : K :=
  q.re ^ 2 - a * q.imI ^ 2 - b * q.imJ ^ 2 + a * b * q.imK ^ 2

def IsCharacter {K : Type*} [Field K] {a b : K} (χ : Q K a b → Kˣ) : Prop :=
  χ 1 = 1 ∧ ∀ x y, reducedNorm x = 1 → reducedNorm y = 1 → χ (x * y) = χ x * χ y

def extend {K L : Type*} [Field K] [Field L] (f : K →+* L) {a b : K}
    (q : Q K a b) : Q L (f a) (f b) :=
  ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩

theorem main :
    (∀ (K : Type*) [Field K] [CharZero K] (s b : K), s ≠ 0 → b ≠ 0 →
      ∀ χ : Q K (s ^ 2) b → Kˣ, IsCharacter χ →
        ∀ q, reducedNorm q = 1 → χ q = 1) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (a b : K), a ≠ 0 → b ≠ 0 →
      let L := AlgebraicClosure K
      let f : K →+* L := algebraMap K L
      ∀ (χ : Q K a b → Kˣ) (ψ : Q L (f a) (f b) → Lˣ), IsCharacter ψ →
        (∀ q, reducedNorm q = 1 → Units.map f.toMonoidHom (χ q) = ψ (extend f q)) →
        ∀ q, reducedNorm q = 1 → χ q = 1) := by
  sorry

end OMA.S_mo_284375
