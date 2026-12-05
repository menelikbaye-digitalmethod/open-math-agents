import Mathlib

/-!
# Forcing zero subset sums in zero characteristic

Source: https://mathoverflow.net/questions/371218
Credit: @romechenko

A real hyperplane cover by finitely many linear hyperplanes is degenerate.
For the finite-field covering implication, see Lemma 3.2 of
https://cs.bme.hu/~ppp/publications/Hyperplane_covers.pdf.
A cover modulo p can force a zero subset sum over the integers if all
possible coordinate sums lie strictly between −p and p.
-/

namespace OMA.S_mo_371218

/-- The integer coordinate vectors, reduced modulo p, give a cover of the
finite vector space by kernels of their dot products. -/
def CoversMod {m k : ℕ} (p : ℕ) (a : Fin k → Fin m → ℤ) : Prop :=
  ∀ x : Fin m → ZMod p, ∃ i : Fin k, (∑ j, (a i j : ZMod p) * x j) = 0

/-- Bound the largest possible positive and negative sums in every coordinate. -/
def SubsetSumsInRange {m k : ℕ} (p : ℕ) (a : Fin k → Fin m → ℤ) : Prop :=
  ∀ j : Fin m,
    -(p : ℤ) < (∑ i, min (a i j) 0) ∧ (∑ i, max (a i j) 0) < (p : ℤ)

/-- A real vector sequence with bounded integral coordinates whose reductions
give a finite-field cover has a nonempty zero-sum subsequence. Its real
coordinates may be obtained from the integral ones by any real linear map. -/
theorem main :
    ∀ {p m n k : ℕ}, p.Prime →
      ∀ (a : Fin k → Fin m → ℤ) (b : Fin k → Fin n → ℝ)
        (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
        (∀ i, b i = L (fun j => (a i j : ℝ))) →
        CoversMod p a → SubsetSumsInRange p a →
        ∃ S : Finset (Fin k), S.Nonempty ∧
          (∀ j, (∑ i ∈ S, a i j) = 0) ∧ (∑ i ∈ S, b i) = 0 := by
  sorry

end OMA.S_mo_371218
