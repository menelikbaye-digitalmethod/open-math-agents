import Mathlib

/-!
# Arithmetic of the delta = 2 case of anticanonical models of smoothings of cyclic quotient singularities

Source: https://arxiv.org/abs/2204.04976, Lemma 4.2 (Anticanonical models of smoothings of cyclic
quotient singularities)

Setting of the paper: an extremal P-resolution X⁺ has at most two Wahl singularities
1/m_i'^2 (1, m_i' a_i' - 1) along the curve C⁺, with 1 ≤ a_i' < m_i' and gcd(m_i', a_i') = 1, where
-c is the self-intersection of C⁺ in the minimal resolution; δ = c m₁' m₂' - m₁' a₂' - m₂' a₁'
and F = m₁' + m₂'. The paper assumes m₂' ≥ m₁'.

Lemma 4.2: if δ = 2 then F is even, and (i) if X⁺ is smooth, c = 4; (ii) if X⁺ has one
singularity, then m₂' = 2k+1, a₂' = 2k-1 for some k and c = 2; (iii) if X⁺ has two singularities,
c = 1.

Modelling notes: only the arithmetic lemma is formalized, not any geometry. A smooth point is
encoded as m_i' = a_i' = 1 (as in the paper), a singular point as 1 < m_i' with 1 ≤ a_i' < m_i'.
"Smooth" is therefore m_i' = 1, "one singularity" is m₁' = 1 < m₂' (the paper's m₁' = a₁' = 1,
m₂' ≥ 2) and "two singularities" is 1 < m₁' (with m₁' ≤ m₂'). The integer c is a natural number
with c ≥ 1. The evenness of F is part of the conclusion, as in the paper. The natural number k in
case (ii) satisfies k ≥ 1 because m₂' ≥ 2 and a₂' ≥ 1.
-/

namespace OMA.S_arxiv_2204_04976

theorem main : ∀ c m₁ m₂ a₁ a₂ : ℕ, 1 ≤ c →
    ((m₁ = 1 ∧ a₁ = 1) ∨ (1 < m₁ ∧ 1 ≤ a₁ ∧ a₁ < m₁)) →
    ((m₂ = 1 ∧ a₂ = 1) ∨ (1 < m₂ ∧ 1 ≤ a₂ ∧ a₂ < m₂)) →
    Nat.Coprime m₁ a₁ → Nat.Coprime m₂ a₂ → m₁ ≤ m₂ →
    (c : ℤ) * m₁ * m₂ - m₁ * a₂ - m₂ * a₁ = 2 →
    Even (m₁ + m₂) ∧
    (m₁ = 1 → m₂ = 1 → c = 4) ∧
    (m₁ = 1 → 1 < m₂ → c = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ m₂ = 2 * k + 1 ∧ a₂ = 2 * k - 1) ∧
    (1 < m₁ → c = 1) := by
  sorry

end OMA.S_arxiv_2204_04976
