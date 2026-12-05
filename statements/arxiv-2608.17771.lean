import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Basic

namespace OMA.S_arxiv_2608_17771

abbrev Exponents (m d : ℕ) := Fin m → Fin (d + 1)

def lexGreater {m d : ℕ} (a b : Exponents m d) : Prop :=
  ∃ j : Fin m, (∀ i : Fin m, i < j → a i = b i) ∧ b j < a j

noncomputable def exponentBox (m d k : ℕ) : Finset (Exponents m d) := by
  classical
  exact Finset.univ.filter fun a =>
    (∑ j : Fin m, (a j).val) ≤ d ∧ ∀ j : Fin m, j.val < m - k → (a j).val < d

def mixedRadixValue {m d : ℕ} (k q : ℕ) (a : Exponents m d) : ℕ :=
  ∑ j : Fin m, (a j).val *
    (if j.val + 1 < m - k then d ^ (m - k - (j.val + 1)) * q ^ k
      else q ^ (m - (j.val + 1)))

noncomputable def predictedMaximum (d m k r q : ℕ) : ℕ := by
  classical
  let A := exponentBox m d k
  exact if r = m - k then d ^ (m - k) * q ^ k else
    ∑ a ∈ A.filter (fun a => (A.filter fun b => lexGreater b a).card + 1 = r - (m - k)),
      mixedRadixValue k q a

def IsAdmissible {K : Type} [Field K] {m r : ℕ} (d k : ℕ)
    (f : Fin r → MvPolynomial (Fin m) K) : Prop :=
  LinearIndependent K f ∧ (∀ i, (f i).totalDegree ≤ d) ∧
    ringKrullDim (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range f)) ≤
      ((k : ℕ∞) : WithBot ℕ∞)

noncomputable def rationalPointCount {K : Type} [Field K] [Fintype K] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) K) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin m → K => ∀ i, MvPolynomial.eval x (f i) = 0).card

/-- The affine largest-intersection formula, Conjecture 1.4. -/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
      0 < d → 0 < m → k < m → m - k ≤ r → r ≤ Nat.choose (m + d) d →
      d + 1 ≤ Fintype.card K →
      let bound := predictedMaximum d m k r (Fintype.card K)
      (∀ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible d k f →
        rationalPointCount f ≤ bound) ∧
      (∃ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible d k f ∧
        rationalPointCount f = bound) := by
  sorry

end OMA.S_arxiv_2608_17771
