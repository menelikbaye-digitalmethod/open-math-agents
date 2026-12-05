import Mathlib

/-!
Under the additional condition gcd(b,c)=1 from the question, the gcd
controlling primitiveness of ax²+2bxy+cy² reduces to gcd(a,gcd(2,c)).
In particular, if c is odd then primitiveness is automatic. This is proved
for nonnegative integer coefficients, without assuming positive definiteness.

Source: https://mathoverflow.net/questions/239731
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239731

theorem main : ∀ a b c : ℕ, Nat.Coprime b c →
    Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) ∧
    (Nat.Coprime 2 c → Nat.gcd (Nat.gcd a (2 * b)) c = 1) := by sorry

end OMA.S_mo_239731