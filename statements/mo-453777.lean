import Mathlib

/-!
# Rings over which free modules of a certain rank are reflexive (satisfy Specker's theorem)

Source: https://mathoverflow.net/questions/453777
Credit: @pankajarm

What is stated: the third of the specific questions, namely whether there exists a ring that is
prespeckerian but not Speckerian (both for the index set of cardinality aleph_0). The answer is
yes: there is a commutative ring `R` such that (a) every `R`-linear form on `R^ℕ` that vanishes on
all the unit vectors `e_i` is zero (`Prespeckerian R`, condition (2)(a) of the question), while
(b) the canonical biduality map `Φ : R^(ℕ) → Hom_R(R^ℕ, R)` is not surjective, that is `R^(ℕ)` is
not reflexive (`¬ Speckerian R`).
Reading choices: `R^ℕ` is `ℕ → R`, `R^(ℕ)` is `ℕ →₀ R`, the unit vector `e_i` is `Pi.single i 1`.
`Speckerian R` is written out as surjectivity of `Φ`: every linear form `μ` on `ℕ → R` is of the
form `v ↦ ∑ i, v i * x i` for some finitely supported `x`. The question itself notes that `Φ` is
always injective, so that bijectivity (reflexivity of `R^(ℕ)`) is equivalent to surjectivity.
Rings are commutative, as in the question.
Asks left out: the general literature request and the other three specific questions (larger
cardinals for `ℤ`, Speckerian but not aleph_1-Speckerian, kappa-postspeckerian but not
kappa-Speckerian).
How it is settled: proved in the proof file with the product ring `R = ℤ^ℕ`. A form vanishing on
the `e_i` is zero by Specker's 2-adic and 3-adic divisibility argument carried out in `R`; the
diagonal form `v ↦ (n ↦ v n n)` is nonzero on every `e_i`, so it is not in the image of `Φ`.
-/

namespace OMA.S_mo_453777

/-- Condition (2)(a) for `|I| = aleph_0`: a linear form on `R^ℕ` vanishing on all `e_i` is zero. -/
def Prespeckerian (R : Type) [CommRing R] : Prop :=
  ∀ μ : (ℕ → R) →ₗ[R] R, (∀ i : ℕ, μ (Pi.single i 1) = 0) → μ = 0

/-- `R^(ℕ)` is reflexive: the biduality map `Φ : R^(ℕ) → Hom_R(R^ℕ, R)` is surjective. -/
def Speckerian (R : Type) [CommRing R] : Prop :=
  ∀ μ : (ℕ → R) →ₗ[R] R, ∃ x : ℕ →₀ R, ∀ v : ℕ → R, μ v = x.sum (fun i a => v i * a)

theorem main : ∃ (R : Type) (_ : CommRing R), Prespeckerian R ∧ ¬ Speckerian R := by sorry

end OMA.S_mo_453777
