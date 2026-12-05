import Mathlib
/-! # Question on the model completeness of the real field expanded by restricted Pfaffian functions
https://mathoverflow.net/questions/412633

The two applications in Claim 8.4, taking Corollary 3.5 as given. `D` represents the definable unary functions on a tail (values off the tail are irrelevant). `P` denotes rational powers in the ordered field; we specify their positive-root equation and exponent addition law on positive bases. -/
namespace OMA.S_mo_412633
open Filter Topology

theorem main : ∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [TopologicalSpace K] [OrderTopology K]
    (P : K → ℚ → K),
    (∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num) →
    (∀ x > 0, ∀ q r, P x (q+r) = P x q * P x r) →
    ∀ (D : (K → K) → Prop),
    (∀ f, D f → ∀ a, D (fun x => f x - a)) →
    (∀ f, D f → ¬ (∀ᶠ x in atTop, f x = 0) → ∃ (s : ℚ) (b : K), b ≠ 0 ∧ Tendsto (fun x => f x * P x s) atTop (𝓝 b)) →
    ∀ ψ, D ψ → (∃ M : K, ∀ᶠ x in atTop, |ψ x| ≤ M) →
    ∃ a : K, Tendsto ψ atTop (𝓝 a) ∧ ∃ θ : ℚ, 0 < θ ∧ ∀ᶠ x in atTop, |ψ x - a| < P x (-θ) := by sorry
end OMA.S_mo_412633
