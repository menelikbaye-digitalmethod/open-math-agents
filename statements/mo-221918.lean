import Mathlib

/-! Lepidopterist, MathOverflow 221918 (2015), asks for the growth in p of the
universal moment constant in Bai–Silverstein, Lemma B.26.
https://mathoverflow.net/questions/221918 . Nick Cook suggests comparing with
Erdős–Yau–Yin, arXiv:1001.3453 Appendix B, and Rudelson–Vershynin,
arXiv:1306.2872 Theorem 1.1 (a sub-Gaussian tail upper bound).
Here we give a necessary lower bound, already for even p and independent
uniform real signs. Any constant valid in the full lemma must in particular
work on this subclass: every coordinate has mean zero, variance one, and all
absolute moments one. The finite sum is the uniform expectation with its
denominator cleared. For p=2k the two terms are (tr(AAᵀ))^k and tr((AAᵀ)^k).
The result excludes growth bounded by a fixed exponential, without claiming
an optimal upper bound. Formalization by AndrewG179. -/
namespace OMA.S_mo_221918

open Matrix

def sign (s : Bool) : ℝ := if s then 1 else -1

def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ i, ∑ j, sign (s i) * A i j * sign (s j)

def Valid (k : ℕ) (C : ℝ) : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
  (∑ s : Fin n → Bool, |quad A s - A.trace| ^ (2*k)) ≤
    2^n * C * ((A * A.transpose).trace ^ k + ((A * A.transpose)^k).trace)

theorem main : ∀ (k : ℕ) (C : ℝ), 1 ≤ k → Valid k C →
    (((2*k : ℕ) : ℝ) - 1) ^ (2*k) ≤ 2 ^ (2*k) * C := by sorry

end OMA.S_mo_221918
