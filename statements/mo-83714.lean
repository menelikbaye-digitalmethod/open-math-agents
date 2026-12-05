import Mathlib

/-!
# Choosing distinct elements, one from each of the sets {0,...,m_i}

Question: there are k sets {0,1,...,m_1}, ..., {0,1,...,m_k} with m_1 < ... < m_k. How many
ways are there to take one element from each set so that all chosen elements are distinct?
The asker found that the number of such ordered choices is (m_1+1) m_2 (m_3-1) ... (m_k-k+2).

Formalized here: the special case k = 3 of that count. The number of triples (a, b, c) with
a in {0..m_1}, b in {0..m_2}, c in {0..m_3} that are pairwise distinct equals
(m_1+1) m_2 (m_3-1) whenever m_1 < m_2 < m_3. (The unordered count and the probability
questions are not formalized.)

Source: https://mathoverflow.net/questions/83714
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_83714

theorem main : ∀ m₁ m₂ m₃ : ℕ, m₁ < m₂ → m₂ < m₃ →
    ((Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) ×ˢ Finset.range (m₃ + 1)).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card
      = (m₁ + 1) * m₂ * (m₃ - 1) := by sorry

end OMA.S_mo_83714
