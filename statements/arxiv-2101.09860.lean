import Mathlib

/-!
# The q-square root of a normalized generating function

Source: https://arxiv.org/abs/2101.09860, Lemma 4.2 and Lemma 4.3 (Paul Terwilliger,
"A conjecture concerning the q-Onsager algebra")

Let F be a field and q a nonzero element of F that is not a root of unity. Let A be a commutative
F-algebra; a generating function over A is a formal power series a(t) = sum a_n t^n with
coefficients in A, and it is normalized when a_0 = 1.

Lemma 4.2: for generating functions a(t), b(t) over A, one has a(t) = b(q t) b(q^(-1) t) if and
only if a_n = sum_{i=0}^{n} b_i b_{n-i} q^(2i-n) for all n.

Lemma 4.3: for every normalized a(t) there is a unique normalized b(t) with
a(t) = b(q t) b(q^(-1) t) (the q-square root of a(t), Definition 4.4), and its coefficients satisfy
b_n = (a_n - sum_{i=1}^{n-1} b_i b_{n-i} q^(2i-n)) / (q^n + q^(-n)) for n at least 1.

Modelling notes. Generating functions are elements of `PowerSeries A`, and b(c t) is
`PowerSeries.rescale c b` with the scalar c of F mapped into A. The power q^(2i-n) is an integer
power in F. Division by the scalar q^n + q^(-n) is written as scalar multiplication by its inverse
in F. `main` is the conjunction of the two lemmas. These are auxiliary results proved in the
paper; the conjecture of the title (on the q-Onsager algebra) is not what is stated here.
-/

namespace OMA.S_arxiv_2101_09860

open Finset

universe u v

/-- The sum of b_i b_(n-i) q^(2i-n) over the indices i in a finite set s. -/
noncomputable def qSum {F A : Type*} [Field F] [CommRing A] [Algebra F A] (q : F)
    (b : PowerSeries A) (s : Finset ℕ) (n : ℕ) : A :=
  ∑ i ∈ s, PowerSeries.coeff i b * PowerSeries.coeff (n - i) b *
    algebraMap F A (q ^ (2 * (i : ℤ) - (n : ℤ)))

/-- The product b(q t) b(q^(-1) t). -/
noncomputable def qProd {F A : Type*} [Field F] [CommRing A] [Algebra F A] (q : F)
    (b : PowerSeries A) : PowerSeries A :=
  PowerSeries.rescale (algebraMap F A q) b * PowerSeries.rescale (algebraMap F A q⁻¹) b

theorem main : ∀ {F : Type u} {A : Type v} [Field F] [CommRing A] [Algebra F A] (q : F),
    q ≠ 0 → (∀ n : ℕ, 0 < n → q ^ n ≠ 1) →
    (∀ a b : PowerSeries A,
      a = qProd q b ↔ ∀ n : ℕ, PowerSeries.coeff n a = qSum q b (range (n + 1)) n) ∧
    (∀ a : PowerSeries A, PowerSeries.constantCoeff a = 1 →
      (∃! b : PowerSeries A, PowerSeries.constantCoeff b = 1 ∧ a = qProd q b) ∧
      ∀ b : PowerSeries A, PowerSeries.constantCoeff b = 1 → a = qProd q b →
        ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n b =
          (q ^ n + (q ^ n)⁻¹)⁻¹ • (PowerSeries.coeff n a - qSum q b (Ico 1 n) n)) := by
  sorry

end OMA.S_arxiv_2101_09860
