import Mathlib

/-!
# Primes congruent to 1 modulo a prime power

The question asks for a weak form of Linnik's theorem: a bound on the least prime `≡ 1` modulo `d`
when `d` is a power of a fixed prime `p`. Formalized here: the existence that such a bound measures:
for every prime `p`, every `k` and every `n` there is a prime `q > n` with `q ≡ 1 (mod p^k)`.

Source: https://mathoverflow.net/questions/419970
-/

namespace OMA.S_mo_419970

theorem main : ∀ (p k n : ℕ), p.Prime → ∃ q : ℕ, q.Prime ∧ n < q ∧ Nat.ModEq (p ^ k) q 1 := by
  sorry

end OMA.S_mo_419970
