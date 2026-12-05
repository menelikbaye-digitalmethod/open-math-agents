import Mathlib

/-!
# Proto-prime subsequences

Stanley Yao Xiao's MathOverflow question (CC BY-SA 4.0):
https://mathoverflow.net/questions/401809
Charles and Konstantinos Gaitanas discuss finite prime obstructions in the comments.
The working report https://erdosproblemaday.com/report/276 gives the least-prime-factor
criterion for a particular recurrence. Here the first assertion applies to every set.

For Xiao's density question, take the squares together with the successors of
squares. The prime terms are exactly the primes of the form n² + 1. Bateman–Horn
predicts their count up to X has order √X / log X. The squares of primes give a
pairwise coprime subsequence with exact count π(⌊√X⌋), of that order by the
prime number theorem. The last assertion proves explicit upper and lower
bounds of this order using Chebyshev's inequalities. The prediction about quadratic primes is conjectural.

Lean formalization by @astrobiopunk with Codex.
-/

namespace OMA.S_mo_401809

open Filter

def ProtoPrime (S : Set ℕ) (f : ℕ → ℕ) : Prop :=
  StrictMono f ∧ (∀ i, f i ∈ S) ∧ Pairwise (fun i j => (f i).Coprime (f j))

def squaresAndSuccessors : Set ℕ := {m | ∃ n : ℕ, m = n ^ 2 ∨ m = n ^ 2 + 1}

noncomputable def primeSquare (i : ℕ) : ℕ := (Nat.nth Nat.Prime i) ^ 2

noncomputable def countUpTo (T : Set ℕ) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range (X + 1)).filter (· ∈ T)).card

theorem main :
    (∀ S : Set ℕ, (∃ f, ProtoPrime S f) ↔
      ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac) ∧
    ProtoPrime squaresAndSuccessors primeSquare ∧
    (∀ p : ℕ, p.Prime → (p ∈ squaresAndSuccessors ↔ ∃ n : ℕ, p = n ^ 2 + 1)) ∧
    (∀ X : ℕ, countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting) ∧
    (∀ᶠ X : ℕ in atTop,
      Real.log 2 * (Real.sqrt X / Real.log X) ≤ (countUpTo (Set.range primeSquare) X : ℝ) ∧
      (countUpTo (Set.range primeSquare) X : ℝ) ≤
        (2 * (Real.log 4 + 1)) * (Real.sqrt X / Real.log X)) := by
  sorry

end OMA.S_mo_401809
