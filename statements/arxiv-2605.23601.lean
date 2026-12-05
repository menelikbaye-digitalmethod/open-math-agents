import Mathlib

/-!
# Twenty-eight families of tame solutions of the Erdős–Straus equation

Source: https://arxiv.org/abs/2605.23601 (Xiaoping Xu, Congruence Classes of Supporting the
Erdös-Straus Conjecture I: Tame Solutions), Theorems 3.1–3.9, 4.1–4.6 and 5.1–5.8.

For n = 24m + 1 the paper calls a solution (n₁, n₂, n₃) of 4/n = 1/n₁ + 1/n₂ + 1/n₃ in positive
integers, normalized by n₁ ≤ n₂, n₃ (so n₁ = 6m + k with 1 ≤ k ≤ 12m), a tame solution if n₂ and
n₃ are factors of n₁ · n = (6m + k)(24m + 1). The abstract announces twenty-eight families of
tame solutions: twenty-eight explicit integral polynomial parametrizations of m (Theorems 3.1–3.9,
4.1–4.6 and 5.1–5.8, where Theorems 3.1, 4.1, 4.2, 4.5 and 4.6 contain two families each), such
that every positive m of each form gives a number 24m + 1 with a tame solution.

`main` states all twenty-eight theorems: one conjunct for each family, with the parameters
(r, s, s₁, t, t₁, d in the paper) ranging over the natural numbers, the side conditions of the
paper's subcases kept as hypotheses, and the paper's hypothesis that m is a positive integer.
The equation is read in the rationals.

Transcription notes. The value of m is taken from the displayed equation named in each
comment. The quotients by 3 in Section 5 are exact (for instance 3 divides 2^(2r+1) + 1), and
`/` there is integer division. The printed paper has misprints that its own derivation
corrects: in (5.12) the power is 2^(r+2), as in (5.8), (5.11) and Table 5.6; in (5.61) the stray
factor d is dropped, as in (5.57), (5.60) and Table 5.6. Families are stated as the existence of a
tame solution rather than through the printed solution formulas, some of which carry similar
misprints (for example (5.77)).
-/

namespace OMA.S_arxiv_2605_23601

/-- `IsTame m`: the Erdős–Straus equation 4/(24m + 1) = 1/n₁ + 1/n₂ + 1/n₃ has a tame solution,
that is, one in positive integers with n₁ ≤ n₂, n₁ ≤ n₃ such that n₂ and n₃ divide
n₁ (24m + 1). -/
def IsTame (m : ℤ) : Prop :=
  ∃ n₁ n₂ n₃ : ℤ, 0 < n₁ ∧ n₁ ≤ n₂ ∧ n₁ ≤ n₃ ∧ n₂ ∣ n₁ * (24 * m + 1) ∧
    n₃ ∣ n₁ * (24 * m + 1) ∧ (4 : ℚ) / (24 * m + 1) = 1 / n₁ + 1 / n₂ + 1 / n₃

theorem main :
    -- Theorem 3.1, m as in (3.15)
    (∀ s t d : ℕ, s % 3 ≠ 2 → 0 < (s:ℤ) - (t:ℤ) + (4*(s:ℤ)+1)*(16*(t:ℤ)+3+(d:ℤ)*(24*(t:ℤ)+5)) → IsTame ((s:ℤ) - (t:ℤ) + (4*(s:ℤ)+1)*(16*(t:ℤ)+3+(d:ℤ)*(24*(t:ℤ)+5)))) ∧
    -- Theorem 3.1, m as in (3.24)
    (∀ s₁ t d : ℕ, 0 < -(s₁:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(4*(s₁:ℤ)+3)*(24*(t:ℤ)+5) → IsTame (-(s₁:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(4*(s₁:ℤ)+3)*(24*(t:ℤ)+5))) ∧
    -- Theorem 3.2, m as in (3.38)
    (∀ s t d : ℕ, 0 < 7*(s:ℤ) - (t:ℤ) + (16*(t:ℤ)+8+(d:ℤ)*(24*(t:ℤ)+13))*(12*(s:ℤ)+1) → IsTame (7*(s:ℤ) - (t:ℤ) + (16*(t:ℤ)+8+(d:ℤ)*(24*(t:ℤ)+13))*(12*(s:ℤ)+1))) ∧
    -- Theorem 3.3, m as in (3.47)
    (∀ s t d : ℕ, 0 < -(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+1)*(8*(t:ℤ)+7) → IsTame (-(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+1)*(8*(t:ℤ)+7))) ∧
    -- Theorem 3.4, m as in (3.56)
    (∀ s t d : ℕ, 0 < -(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(4*(s:ℤ)+1)*(24*(t:ℤ)+17) → IsTame (-(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(4*(s:ℤ)+1)*(24*(t:ℤ)+17))) ∧
    -- Theorem 3.5, m as in (3.65)
    (∀ s t d : ℕ, 0 < -(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+5)*(24*(t:ℤ)+13) → IsTame (-(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+5)*(24*(t:ℤ)+13))) ∧
    -- Theorem 3.6, m as in (3.78)
    (∀ s t d : ℕ, 0 < 7*(s:ℤ) - (t:ℤ) + 4 + (16*(t:ℤ)+(d:ℤ)*(24*(t:ℤ)+1))*(12*(s:ℤ)+7) → IsTame (7*(s:ℤ) - (t:ℤ) + 4 + (16*(t:ℤ)+(d:ℤ)*(24*(t:ℤ)+1))*(12*(s:ℤ)+7))) ∧
    -- Theorem 3.7, m as in (3.90)
    (∀ s t d : ℕ, 0 < d → 0 < -(t:ℤ) - (s:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+7)*(8*(t:ℤ)+3) → IsTame (-(t:ℤ) - (s:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+7)*(8*(t:ℤ)+3))) ∧
    -- Theorem 3.8, m as in (3.103)
    (∀ s t d : ℕ, 0 < 3*(s:ℤ) + 1 - (t:ℤ) + (16*(t:ℤ)+11+(d:ℤ)*(24*(t:ℤ)+17))*(12*(s:ℤ)+7) → IsTame (3*(s:ℤ) + 1 - (t:ℤ) + (16*(t:ℤ)+11+(d:ℤ)*(24*(t:ℤ)+17))*(12*(s:ℤ)+7))) ∧
    -- Theorem 3.9, m as in (3.114)
    (∀ s t d : ℕ, 0 < d → 0 < -(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(24*(t:ℤ)+1)*(12*(s:ℤ)+11) → IsTame (-(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(24*(t:ℤ)+1)*(12*(s:ℤ)+11))) ∧
    -- Theorem 4.1, m as in (4.16)
    (∀ s t d : ℕ, s % 3 ≠ 2 → 0 < 2*((s:ℤ) - (t:ℤ) + (32*(t:ℤ)+7+(d:ℤ)*(48*(t:ℤ)+11))*(4*(s:ℤ)+1)) → IsTame (2*((s:ℤ) - (t:ℤ) + (32*(t:ℤ)+7+(d:ℤ)*(48*(t:ℤ)+11))*(4*(s:ℤ)+1)))) ∧
    -- Theorem 4.1, m as in (4.24)
    (∀ s₁ t d : ℕ, 0 < -2*(s₁:ℤ) - 2*(t:ℤ) - 2 + 2*((d:ℤ)+1)*(4*(s₁:ℤ)+3)*(48*(t:ℤ)+11) → IsTame (-2*(s₁:ℤ) - 2*(t:ℤ) - 2 + 2*((d:ℤ)+1)*(4*(s₁:ℤ)+3)*(48*(t:ℤ)+11))) ∧
    -- Theorem 4.2, m as in (4.39)
    (∀ s t d : ℕ, t % 3 ≠ 0 → 0 < 2*(5*(t:ℤ) - (s:ℤ) + (8*(s:ℤ)+3+(d:ℤ)*(12*(s:ℤ)+5))*(16*(t:ℤ)+3)) + 1 → IsTame (2*(5*(t:ℤ) - (s:ℤ) + (8*(s:ℤ)+3+(d:ℤ)*(12*(s:ℤ)+5))*(16*(t:ℤ)+3)) + 1)) ∧
    -- Theorem 4.2, m as in (4.49)
    (∀ s t₁ d : ℕ, 0 < 2*(-(s:ℤ) - (t₁:ℤ) + ((d:ℤ)+1)*(12*(s:ℤ)+5)*(16*(t₁:ℤ)+1)) - 1 → IsTame (2*(-(s:ℤ) - (t₁:ℤ) + ((d:ℤ)+1)*(12*(s:ℤ)+5)*(16*(t₁:ℤ)+1)) - 1)) ∧
    -- Theorem 4.3, m as in (4.60)
    (∀ s t d : ℕ, 0 < 2*(-(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+7)*(48*(t:ℤ)+19)) → IsTame (2*(-(s:ℤ) - (t:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+7)*(48*(t:ℤ)+19)))) ∧
    -- Theorem 4.4, m as in (4.71)
    (∀ s t d : ℕ, 0 < 2*(-(s:ℤ) - (t:ℤ) + ((d:ℤ)+1)*(12*(s:ℤ)+1)*(48*(t:ℤ)+19)) - 1 → IsTame (2*(-(s:ℤ) - (t:ℤ) + ((d:ℤ)+1)*(12*(s:ℤ)+1)*(48*(t:ℤ)+19)) - 1)) ∧
    -- Theorem 4.5, m as in (4.86)
    (∀ s₁ t d : ℕ, 0 < 2*(-(s₁:ℤ) - (t:ℤ) + ((d:ℤ)+1)*(4*(s₁:ℤ)+1)*(48*(t:ℤ)+11)) - 1 → IsTame (2*(-(s₁:ℤ) - (t:ℤ) + ((d:ℤ)+1)*(4*(s₁:ℤ)+1)*(48*(t:ℤ)+11)) - 1)) ∧
    -- Theorem 4.5, m as in (4.96)
    (∀ s t d : ℕ, s % 3 ≠ 0 → 0 < 2*((s:ℤ) - (t:ℤ) + (32*(t:ℤ)+7+(d:ℤ)*(48*(t:ℤ)+11))*(4*(s:ℤ)+3)) + 1 → IsTame (2*((s:ℤ) - (t:ℤ) + (32*(t:ℤ)+7+(d:ℤ)*(48*(t:ℤ)+11))*(4*(s:ℤ)+3)) + 1)) ∧
    -- Theorem 4.6, m as in (4.110)
    (∀ s t d : ℕ, t % 3 ≠ 0 → 0 < 2*(5*(t:ℤ) - (s:ℤ) + (8*(s:ℤ)+7+(d:ℤ)*(12*(s:ℤ)+11))*(16*(t:ℤ)+3)) → IsTame (2*(5*(t:ℤ) - (s:ℤ) + (8*(s:ℤ)+7+(d:ℤ)*(12*(s:ℤ)+11))*(16*(t:ℤ)+3)))) ∧
    -- Theorem 4.6, m as in (4.119)
    (∀ s t₁ d : ℕ, 0 < 2*(-(s:ℤ) - (t₁:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+11)*(16*(t₁:ℤ)+1)) → IsTame (2*(-(s:ℤ) - (t₁:ℤ) - 1 + ((d:ℤ)+1)*(12*(s:ℤ)+11)*(16*(t₁:ℤ)+1)))) ∧
    -- Theorem 5.1, m as in (5.12)
    (∀ r s t d : ℕ, 0 < ((d:ℤ)+1)*2^(r+2)*(2*(s:ℤ)+1)*(3*2^(r+5)*(t:ℤ)+23) - 2^r*(2*(s:ℤ)+4*(t:ℤ)+1) - 1 → IsTame (((d:ℤ)+1)*2^(r+2)*(2*(s:ℤ)+1)*(3*2^(r+5)*(t:ℤ)+23) - 2^r*(2*(s:ℤ)+4*(t:ℤ)+1) - 1)) ∧
    -- Theorem 5.2, m as in (5.25)
    (∀ r s t d : ℕ, ¬ 3 ∣ 2 * s + 1 → 0 < 2^r*(2*(s:ℤ)+1)*(4*(2^(r+6)*(t:ℤ)+15+(d:ℤ)*(3*2^(r+5)*(t:ℤ)+23))+1) - 2^(r+2)*(t:ℤ) - 1 → IsTame (2^r*(2*(s:ℤ)+1)*(4*(2^(r+6)*(t:ℤ)+15+(d:ℤ)*(3*2^(r+5)*(t:ℤ)+23))+1) - 2^(r+2)*(t:ℤ) - 1)) ∧
    -- Theorem 5.3, m as in (5.36)
    (∀ r s t d : ℕ, 0 < ((d:ℤ)+1)*2^(2*r+3)*(6*(s:ℤ)+1)*(3*2^(2*r+6)*(t:ℤ)+7) - 2^(2*r+2)*((s:ℤ)+2*(t:ℤ)) - (2^(2*r+1)+1)/3 → IsTame (((d:ℤ)+1)*2^(2*r+3)*(6*(s:ℤ)+1)*(3*2^(2*r+6)*(t:ℤ)+7) - 2^(2*r+2)*((s:ℤ)+2*(t:ℤ)) - (2^(2*r+1)+1)/3)) ∧
    -- Theorem 5.4, m as in (5.50)
    (∀ r s t d : ℕ, 0 < 2^(2*r+3)*(6*(s:ℤ)+5)*(2^(2*r+7)*(t:ℤ)+4+(d:ℤ)*(3*2^(2*r+6)*(t:ℤ)+7)) + 2^(2*r+2)*(7*(s:ℤ)-2*(t:ℤ)+6) - (2^(2*r+1)+1)/3 → IsTame (2^(2*r+3)*(6*(s:ℤ)+5)*(2^(2*r+7)*(t:ℤ)+4+(d:ℤ)*(3*2^(2*r+6)*(t:ℤ)+7)) + 2^(2*r+2)*(7*(s:ℤ)-2*(t:ℤ)+6) - (2^(2*r+1)+1)/3)) ∧
    -- Theorem 5.5, m as in (5.61)
    (∀ r s t d : ℕ, 0 < ((d:ℤ)+1)*2^(2*r+3)*(6*(s:ℤ)+5)*(2^(2*r+6)*(t:ℤ)+5) - 2^(2*r+2)*((s:ℤ)+2*(t:ℤ)) - (5*2^(2*r+1)+2)/3 → IsTame (((d:ℤ)+1)*2^(2*r+3)*(6*(s:ℤ)+5)*(2^(2*r+6)*(t:ℤ)+5) - 2^(2*r+2)*((s:ℤ)+2*(t:ℤ)) - (5*2^(2*r+1)+2)/3)) ∧
    -- Theorem 5.6, m as in (5.75)
    (∀ r s t d : ℕ, 0 < 2^(2*r+2)*(6*(s:ℤ)+1)*(2^(2*r+6)*(t:ℤ)+4+(d:ℤ)*(3*2^(2*r+5)*(t:ℤ)+7)) + 2^(2*r+1)*(7*(s:ℤ)-2*(t:ℤ)+1) + (2^(2*r)-1)/3 → IsTame (2^(2*r+2)*(6*(s:ℤ)+1)*(2^(2*r+6)*(t:ℤ)+4+(d:ℤ)*(3*2^(2*r+5)*(t:ℤ)+7)) + 2^(2*r+1)*(7*(s:ℤ)-2*(t:ℤ)+1) + (2^(2*r)-1)/3)) ∧
    -- Theorem 5.7, m as in (5.86)
    (∀ r s t d : ℕ, 0 < ((d:ℤ)+1)*2^(2*r+2)*(6*(s:ℤ)+1)*(2^(2*r+5)*(t:ℤ)+5) - 2^(2*r+1)*((s:ℤ)+2*(t:ℤ)) - (2^(2*r)+2)/3 → IsTame (((d:ℤ)+1)*2^(2*r+2)*(6*(s:ℤ)+1)*(2^(2*r+5)*(t:ℤ)+5) - 2^(2*r+1)*((s:ℤ)+2*(t:ℤ)) - (2^(2*r)+2)/3)) ∧
    -- Theorem 5.8, m as in (5.97)
    (∀ r s t d : ℕ, 0 < ((d:ℤ)+1)*2^(2*r+2)*(6*(s:ℤ)+5)*(3*2^(2*r+5)*(t:ℤ)+7) - 2^(2*r+1)*((s:ℤ)+2*(t:ℤ)) - (5*2^(2*r)+1)/3 → IsTame (((d:ℤ)+1)*2^(2*r+2)*(6*(s:ℤ)+5)*(3*2^(2*r+5)*(t:ℤ)+7) - 2^(2*r+1)*((s:ℤ)+2*(t:ℤ)) - (5*2^(2*r)+1)/3)) := by
  sorry

end OMA.S_arxiv_2605_23601
