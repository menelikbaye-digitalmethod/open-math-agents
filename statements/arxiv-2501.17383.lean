import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace OMA.S_arxiv_2501_17383

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

abbrev Parameter (n s : ℕ) (d : Fin s → ℕ) :=
  Σ i : Fin s, {a : Exponent n // a.degree = d i}

/-- Variables are indexed from the largest to the smallest. At equal total
degree, a larger exponent at the last differing index gives the smaller monomial. -/
def degRevLexLT {n : ℕ} (a b : Exponent n) : Prop :=
  a.degree < b.degree ∨
    (a.degree = b.degree ∧
      ∃ i : Fin n, b i < a i ∧ ∀ j : Fin n, i < j → a j = b j)

def initialExponents {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Exponent n) :=
  {a | ∃ f ∈ I, ∃ b ∈ f.support,
    (∀ c ∈ f.support, c = b ∨ degRevLexLT c b) ∧ b ≤ a}

def WeaklyReverseLexicographic {n : ℕ} (S : Set (Exponent n)) : Prop :=
  ∀ a ∈ S, (∀ b ∈ S, b ≤ a → b = a) →
    ∀ b, a.degree = b.degree → degRevLexLT a b → b ∈ S

/-- Moreno–Socías conjecture in Tani, Conjecture 1.4.
The nonvanishing of a nonzero polynomial selects a nonempty principal open
subset of the affine space of homogeneous coefficients over an infinite field. -/
theorem main :
    ∀ (K : Type) [Field K] [Infinite K] (n s : ℕ), 0 < n → 0 < s →
      ∀ d : Fin s → ℕ,
        ∃ P : MvPolynomial (Parameter n s d) K, P ≠ 0 ∧
          ∀ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
            MvPolynomial.eval a P ≠ 0 →
            (∀ i, (f i).IsHomogeneous (d i)) →
            (∀ z : Parameter n s d, (f z.1).coeff z.2.val = a z) →
            WeaklyReverseLexicographic
              (initialExponents (Ideal.span (Set.range f))) := by
  sorry

end OMA.S_arxiv_2501_17383
