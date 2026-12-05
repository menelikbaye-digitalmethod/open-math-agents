import Mathlib

/-!
# Genus-two curves with a prescribed Weil polynomial

Source: https://mathoverflow.net/questions/512692
Credit: @romechenko
-/

namespace OMA.S_mo_512692

abbrev BinaryForm (K : Type*) (degree : ℕ) := Fin (degree + 1) → K

/-- The weighted projective equation is Y² + H(X,Z)Y = F(X,Z). -/
structure Model (K : Type*) where
  h : BinaryForm K 3
  f : BinaryForm K 6

def evalForm {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (f : BinaryForm K d) (x z : L) : L :=
  ∑ j, ι (f j) * x ^ j.val * z ^ (d - j.val)

def derivativeX {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (f : BinaryForm K d) (x z : L) : L :=
  ∑ j, (j.val : L) * ι (f j) * x ^ (j.val - 1) * z ^ (d - j.val)

def derivativeZ {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (f : BinaryForm K d) (x z : L) : L :=
  ∑ j, ((d - j.val : ℕ) : L) * ι (f j) * x ^ j.val * z ^ (d - j.val - 1)

def equation {K L : Type*} [Field K] [Field L] (ι : K →+* L) (M : Model K)
    (x z y : L) : L :=
  y ^ 2 + evalForm ι M.h x z * y - evalForm ι M.f x z

/-- Check geometric smoothness on the two affine charts of the hyperelliptic cover. -/
def IsSmooth {K : Type*} [Field K] (M : Model K) : Prop :=
  let ι := algebraMap K (AlgebraicClosure K)
  (∀ x y : AlgebraicClosure K, equation ι M x 1 y = 0 →
    2 * y + evalForm ι M.h x 1 ≠ 0 ∨
      derivativeX ι M.h x 1 * y - derivativeX ι M.f x 1 ≠ 0) ∧
  (∀ z y : AlgebraicClosure K, equation ι M 1 z y = 0 →
    2 * y + evalForm ι M.h 1 z ≠ 0 ∨
      derivativeZ ι M.h 1 z * y - derivativeZ ι M.f 1 z ≠ 0)

/-- An invertible change of coordinates defined over the base field. The identities
are tested over its algebraic closure so they impose polynomial identities. -/
def Isomorphic {K : Type*} [Field K] (M N : Model K) : Prop :=
  ∃ a b c d u : K, a * d - b * c ≠ 0 ∧ u ≠ 0 ∧
    ∃ r : BinaryForm K 3, ∀ x z : AlgebraicClosure K,
      let ι := algebraMap K (AlgebraicClosure K)
      let x' := ι a * x + ι b * z
      let z' := ι c * x + ι d * z
      let shift := evalForm ι r x z
      evalForm ι N.h x' z' = ι u * evalForm ι M.h x z - 2 * shift ∧
      evalForm ι N.f x' z' =
        (ι u) ^ 2 * evalForm ι M.f x z + shift ^ 2 + evalForm ι N.h x' z' * shift

noncomputable def pointCount {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (M : Model K) : ℕ :=
  (∑ x : L, Nat.card {y : L // equation ι M x 1 y = 0}) +
    Nat.card {y : L // equation ι M 1 0 y = 0}

/-- The coefficients a₁ and a₂ in X⁴ + a₁X³ + a₂X² + q a₁X + q² are determined
by the point counts over the base field and its degree-two extension. -/
def HasWeilCoefficients {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (ι : K →+* L) (a₁ a₂ : ℤ) (M : Model K) : Prop :=
  let q : ℤ := Fintype.card K
  (pointCount (RingHom.id K) M : ℤ) = q + 1 + a₁ ∧
    (pointCount ι M : ℤ) = q ^ 2 + 1 + 2 * a₂ - a₁ ^ 2

def WeilModels {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (ι : K →+* L) (a₁ a₂ : ℤ) :=
  {M : Model K // IsSmooth M ∧ HasWeilCoefficients ι a₁ a₂ M}

noncomputable def classCount {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (ι : K →+* L) (a₁ a₂ : ℤ) : ℕ :=
  Nat.card (Quot fun (M N : WeilModels ι a₁ a₂) => Isomorphic M.val N.val)

noncomputable def quadraticCharacter (K : Type*) [Field K] (a : K) : ℤ := by
  classical
  exact if a = 0 then 0 else if ∃ x : K, x ^ 2 = a then 1 else -1

noncomputable def characterSum {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (f : BinaryForm K 6) : ℤ :=
  (∑ x : L, quadraticCharacter L (evalForm ι f x 1)) +
    quadraticCharacter L (evalForm ι f 1 0)

/-- For (X² − tX + q)(X² + tX + q), the first coefficient is zero and the
second is 2q − t². In odd characteristic the qualifying equations Y² = F(X,Z)
are specified by two character sums. The second part bounds the number of
isomorphism classes with any given degree-four Weil polynomial. -/
theorem main :
    ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
      (ι : ZMod p →+* L), Fintype.card L = p ^ 2 →
    (p ≠ 2 → ∀ (t : ℤ) (M : Model (ZMod p)), IsSmooth M →
      (HasWeilCoefficients ι 0 (2 * (p : ℤ) - t ^ 2) M ↔
        ∃ f : BinaryForm (ZMod p) 6, IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧
          Isomorphic M ⟨0, f⟩ ∧ characterSum (RingHom.id (ZMod p)) f = 0 ∧
          characterSum ι f = 4 * (p : ℤ) - 2 * t ^ 2)) ∧
    (∀ a₁ a₂ : ℤ, Nonempty (WeilModels ι a₁ a₂) →
      classCount ι a₁ a₂ ≤ p ^ 11 ∧
        (p ≠ 2 →
          classCount ι a₁ a₂ * ((p ^ 2 - 1) * (p ^ 2 - p)) ≤ 240 * p ^ 7)) := by
  sorry

end OMA.S_mo_512692
