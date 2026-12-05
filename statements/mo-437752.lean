import Mathlib

/-!
# Twin primes centered at twice a semiprime
In the finite range of prime factors p ≤ q ≤ 20, there are exactly five
pairs for which both 2pq − 1 and 2pq + 1 are prime. This is a finite case
of the distribution problem posed in the question.

Source: https://mathoverflow.net/questions/437752
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_437752

theorem main : ((Finset.range 21).product (Finset.range 21) |>.filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 ≤ pq.2 ∧
      Nat.Prime (2 * pq.1 * pq.2 - 1) ∧ Nat.Prime (2 * pq.1 * pq.2 + 1))).card = 5 := by sorry

end OMA.S_mo_437752