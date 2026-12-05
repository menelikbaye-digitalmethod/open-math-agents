import Mathlib

/-!
# Solving a system of exponential Diophantine equations

Source: https://mathoverflow.net/questions/476199
Credit: @yhay81

The question looks for solutions of `p^x + q = q^y + r = r^z + p` with `p, q, r` prime and
`x, y, z` integers greater than `2`. The asker reports two partial results; the second is that
if `x, y, z` are all odd, then `p, q, r` lie in a single residue class modulo `24`, because
`a^x ≡ a (mod 24)` for `x` odd and `a` coprime to `24`.

Stated here is that second partial result, under the condition the question gives for its
argument: for primes `p, q, r` coprime to `24` and odd `x, y, z > 2` with
`p^x + q = q^y + r = r^z + p`, the residues of `p, q, r` modulo `24` coincide. The first partial
result (at most one of `x, y, z` is even) and the request for solutions or references are not
stated.
-/

namespace OMA.S_mo_476199

theorem main :
    ∀ p q r x y z : ℕ, p.Prime → q.Prime → r.Prime →
      Nat.Coprime p 24 → Nat.Coprime q 24 → Nat.Coprime r 24 →
      2 < x → 2 < y → 2 < z → Odd x → Odd y → Odd z →
      p ^ x + q = q ^ y + r → q ^ y + r = r ^ z + p →
      p % 24 = q % 24 ∧ q % 24 = r % 24 := by
  sorry

end OMA.S_mo_476199
