import OMAStatements.S_oeis_a103469

-- Reduction oeis-a103469.R1 of A103469: Number of polyominoes consisting of 3 regular unit n-gons.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a(n+3) = #connected components of the Collatz functional graph on {1,...,n}.
-- Let E(n) = n/2 + (((n-1)/3)+1)/2 be the number of edges (m with step m <= n, m <= n).
-- The arithmetic identity a(n+3) = n - E(n) + 1 is proved below (lemma arith) for every n > 3.
-- H1 is the lower bound on the component count: the graph contains the cycle 1 -> 4 -> 2 -> 1,
--   so its cycle rank is at least 1 and components >= vertices - edges + 1.
-- H2 is the upper bound; because every component of a functional graph contains exactly one cycle,
--   H2 says precisely that {1,2,4} is the only Collatz cycle (the open Collatz conjecture).
-- Together with arith they give the target: components = n - E(n) + 1 = a(n+3).

namespace OMA.R_oeis_a103469_R1

open OMA.S_oeis_a103469

lemma arith : ∀ n : ℕ, 3 < n →
    a (n + 3) = n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1 := by
  intro n hn
  unfold a
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 6 ∧ n = 6 * k + r :=
    ⟨n / 6, n % 6, Nat.mod_lt n (by decide), (Nat.div_add_mod n 6).symm⟩
  interval_cases r <;> omega

def H1 : Prop := ∀ n : ℕ, 3 < n →
  n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1 ≤ Nat.card (graph n).ConnectedComponent

def H2 : Prop := ∀ n : ℕ, 3 < n →
  Nat.card (graph n).ConnectedComponent ≤ n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103469.main := by
  intro h1 h2 n hn
  have ha := arith n hn
  have hle : Nat.card (graph n).ConnectedComponent
      = n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1 := le_antisymm (h2 n hn) (h1 n hn)
  exact ha.trans hle.symm

end OMA.R_oeis_a103469_R1
