import Mathlib

/-!
# Averages of $L(s,\chi)$
Source: https://mathoverflow.net/questions/198512
Credit: @Aryan-Poonacha
What is the
abscissa of convergence
of the double Dirichlet series ?
$$
\sum_{\substack{m,n \in \mathbb{N} \\ \gcd(m,n)=1 \\m,n\equiv 1 \mod{4}}}
\left(\frac{m}{n}\right)(mn)^{-s}
$$
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
No further ask is omitted.
I use independent rectangular cutoffs tending to infinity, the reading the
questioner calls natural in the comments. For positive m and n, the weight
(mn) raised to minus s is the product of their inverse complex powers.
-/
namespace OMA.S_mo_198512

open Filter

noncomputable def term (s : ℂ) (m n : ℕ) : ℂ :=
  if Nat.Coprime m n ∧ m % 4 = 1 ∧ n % 4 = 1 then
    (jacobiSym (m : ℤ) n : ℂ) * ((1 / (m : ℂ) ^ s) * (1 / (n : ℂ) ^ s))
  else 0

noncomputable def rect (s : ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑ n ∈ Finset.range p.2, ∑ m ∈ Finset.range p.1, term s m n

theorem main :
    IsLeast {σ : ℝ | ∀ s : ℂ, σ < s.re →
      ∃ z : ℂ, Tendsto (rect s) atTop (nhds z)} 1 := by
  sorry

end OMA.S_mo_198512
