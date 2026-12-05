import Mathlib

/-!
Title: ℤ/2ℤ coefficients in Gysin sequence
Source: https://mathoverflow.net/questions/354136

These are the monodromy-equivariant coefficient sequences of a double cover.
On the fiber of the pushforward coefficient system the nontrivial monodromy
interchanges the two coordinates. Constant coefficients have identity
monodromy, and the rational sign system has monodromy given by negation.
-/
namespace OMA.S_mo_354136

def swap (R : Type*) (v : R × R) : R × R := (v.2, v.1)

def diagonal (R : Type*) [Semiring R] : R →ₗ[R] R × R :=
  LinearMap.id.prod LinearMap.id

def trace (R : Type*) [Semiring R] : (R × R) →ₗ[R] R :=
  LinearMap.fst R R R + LinearMap.snd R R R

def difference (R : Type*) [Ring R] : (R × R) →ₗ[R] R :=
  LinearMap.fst R R R - LinearMap.snd R R R

/-- A short exact sequence with trivial left monodromy and right monodromy `s`. -/
def CoverSequence {R : Type*} [Ring R] (s : R → R)
    (i : R →ₗ[R] R × R) (p : (R × R) →ₗ[R] R) : Prop :=
  Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p ∧
  (∀ x, swap R (i x) = i x) ∧ (∀ v, p (swap R v) = s (p v))

theorem main :
    CoverSequence (id : ZMod 2 → ZMod 2) (diagonal (ZMod 2)) (trace (ZMod 2)) ∧
    (¬ ∃ (i : ℚ →ₗ[ℚ] ℚ × ℚ) (p : (ℚ × ℚ) →ₗ[ℚ] ℚ),
      CoverSequence id i p) ∧
    CoverSequence (fun x : ℚ => -x) (diagonal ℚ) (difference ℚ) := by
  sorry
end OMA.S_mo_354136
