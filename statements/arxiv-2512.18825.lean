import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.SetTheory.Cardinal.NatCard

open Filter Topology

namespace OMA.S_arxiv_2512_18825

/-- Substitute numerator and denominator into the degree-d homogenization. -/
noncomputable def homogeneousEval {K : Type} [Field K]
    (d : ℕ) (p P Q : Polynomial K) : Polynomial K :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * P ^ i * Q ^ (d - i)

noncomputable def iteratePair {K : Type} [Field K] (p q : Polynomial K) (d : ℕ) :
    ℕ → Polynomial K × Polynomial K
  | 0 => (Polynomial.X, 1)
  | n + 1 =>
    let a := iteratePair p q d n
    (homogeneousEval d p a.1 a.2, homogeneousEval d q a.1 a.2)

noncomputable def fiber {K : Type} [Field K] (p q : Polynomial K) (d : ℕ) (a b : K) (n : ℕ) :
    Polynomial K :=
  let pair := iteratePair p q d n
  Polynomial.C b * pair.1 - Polynomial.C a * pair.2

/-- The finite-level logarithmic count normalized as in Proposition 7. -/
noncomputable def levelRatio {K : Type} [Field K] (d n : ℕ) (f : Polynomial K) : ℝ :=
  ((d : ℝ) - 1) / Real.log (d.factorial : ℝ) *
    (Real.log (Nat.card f.Gal : ℝ) / (d : ℝ) ^ n)

/-- Conjecture 1 on the existence of the Minkowski dimension of an
arboreal Galois image, including postcritical base points. -/
theorem main :
    ∀ (K : Type) [Field K] (p q : Polynomial K) (d : ℕ),
      2 ≤ d → (ringChar K = 0 ∨ d < ringChar K) →
      IsCoprime p q → q ≠ 0 → max p.natDegree q.natDegree = d →
      ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) →
        ∃ ℓ : ℝ, Tendsto (fun n : ℕ => levelRatio d n (fiber p q d a b n)) atTop (𝓝 ℓ) := by
  sorry

end OMA.S_arxiv_2512_18825
