import Mathlib

/-!
# MO 343590: Catalan and Narayana numbers, the integer-valued formulas used in the question

Source: https://mathoverflow.net/questions/343590
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question recalls that chi^(n,n)(1^(2n)) = (1/(n+1)) binom(2n,n) is the n-th Catalan number and
asks for a family of characters giving the Narayana numbers (1/n) binom(n,k) binom(n,k-1). The
representation-theoretic part is not formalized. This file formalizes only the two numerical
statements the question uses: (1) (n+1) * Catalan(n) = binom(2n,n) for all n (so the displayed
quotient is the Catalan number), and (2) the Narayana quotients are integers, n divides
binom(n,k) binom(n,k-1) for 1 <= k <= n <= 12 (checked for these n only), and the Narayana numbers
of row n sum to Catalan(n) for 1 <= n <= 12.
-/

namespace OMA.S_mo_343590

theorem main :
    (∀ n : ℕ, (n + 1) * catalan n = (2 * n).choose n) ∧
    (∀ n ∈ Finset.Icc 1 12, ∀ k ∈ Finset.Icc 1 n, n ∣ n.choose k * n.choose (k - 1)) ∧
    (∀ n ∈ Finset.Icc 1 12,
      ∑ k ∈ Finset.Icc 1 n, (n.choose k * n.choose (k - 1)) / n = catalan n) := by sorry

end OMA.S_mo_343590
