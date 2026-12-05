import Mathlib

namespace OMA.S_oeis_a389219

/-- Euler's form for a prospective odd perfect number, A228058. -/
def eulerForm (n : ℕ) : Prop :=
  Odd n ∧ ∃ p k r : ℕ, p.Prime ∧ p % 4 = 1 ∧ 1 < r ∧ p.Coprime r ∧
    n = p ^ (1 + 4 * k) * r ^ 2

def unitary (n d : ℕ) : Prop := d.Coprime (n / d)

noncomputable def divisorSum (n : ℕ) (P : ℕ → Prop) : ℕ :=
  by
    classical
    exact ∑ d ∈ n.divisors, if P d then d else 0

def a388986 (n : ℕ) : Prop :=
  divisorSum n (unitary n) + divisorSum n Squarefree < 2 * n

def a386427 (n : ℕ) : Prop :=
  eulerForm n ∧ 2 * n ≤ ∑ d ∈ n.divisors, d

def a389219 (n : ℕ) : Prop :=
  eulerForm n ∧ 2 * n ≤ divisorSum n (fun d => ¬ unitary n d) +
    divisorSum n (fun d => ¬ Squarefree d)

/-- These sequences are in increasing order, so inclusion of their term
sets is equivalent to the subsequence relation. -/
theorem main :
    (∀ n : ℕ, eulerForm n → a388986 n) →
    ∀ n : ℕ, a386427 n → a389219 n := by
  sorry

end OMA.S_oeis_a389219
