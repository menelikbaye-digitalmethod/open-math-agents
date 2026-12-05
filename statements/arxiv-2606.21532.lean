import Mathlib

/-!
# Permutation X-rays and two-game tournaments

Source: Matthew Davis and Michael W. Schroeder, https://arxiv.org/abs/2606.21532,
Theorem 1.4.

The sorted score and characteristic sequences are represented by their
multisets, which retain all multiplicities and determine the sorted lists.
-/

namespace OMA.S_arxiv_2606_21532

/-- Two games per unordered pair, recorded as wins in each direction. -/
structure TwoTournament (n : ℕ) where
  wins : Fin n → Fin n → ℕ
  no_self_games : ∀ i, wins i i = 0
  two_games : ∀ i j, i ≠ j → wins i j + wins j i = 2

def scores {n : ℕ} (T : TwoTournament n) : Multiset ℕ :=
  (List.ofFn fun i : Fin n => ∑ j : Fin n, T.wins i j)

def characteristic {n : ℕ} (p : Equiv.Perm (Fin n)) : Multiset ℕ :=
  (List.ofFn fun i : Fin n => i.val + (p i).val)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ gamma : Equiv.Perm (Fin n) → TwoTournament n,
      ∀ p, scores (gamma p) = characteristic p := by
  sorry

end OMA.S_arxiv_2606_21532
