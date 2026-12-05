import Mathlib

/-!
# Exponential degree is unavoidable for modular addition in a binary basis

Source: https://mathoverflow.net/questions/366114.

For every binary basis of a field of size `2^(n+1)`, any polynomial
in the two field variables that represents ordinary integer addition
modulo `2^(n+1)` has degree at least `2^n-1` in its first variable alone.
This rules out logarithmic or constant degree for every choice of bases.
The bit encoding discards bits of index `≥ n+1`, including the overflow
bit of the ordinary sum.
-/
namespace OMA.S_mo_366114
open scoped BigOperators

noncomputable def encode {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (x : ℕ) : K :=
  ∑ i, (if x.testBit i.val then (1 : ZMod 2) else 0) • b i

theorem main : ∀ (n : ℕ) (K : Type) [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (P : Polynomial (Polynomial K)),
    (∀ x y : ℕ, x < 2^(n+1) → y < 2^(n+1) →
      ((P.map (Polynomial.evalRingHom (encode b y))).eval (encode b x)) = encode b (x+y)) →
    2^n - 1 ≤ P.natDegree := by
  sorry

end OMA.S_mo_366114
