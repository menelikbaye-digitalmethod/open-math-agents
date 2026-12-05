import Mathlib

/-!
The question asks whether group theory makes Giuga's conjecture hard to believe. The conjecture
says that 1 + Σ_{k=1}^{n-1} k^(n-1) ≡ 0 (mod n) forces n to be prime. This file states the
direction that is known: every prime p satisfies 1 + Σ_{k=1}^{p-1} k^(p-1) ≡ 0 (mod p).

Source: https://mathoverflow.net/questions/503764
-/

namespace OMA.S_mo_503764

/-- For a prime p, 1 + Σ_{k=1}^{p-1} k^(p-1) is divisible by p. -/
theorem main : ∀ p : ℕ, p.Prime → (1 + ∑ k ∈ Finset.Ico 1 p, k ^ (p - 1)) % p = 0 := by
  sorry

end OMA.S_mo_503764
