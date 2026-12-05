import Mathlib

/-!
# On Class Numbers of Pure Quartic fields

Source: https://arxiv.org/abs/1911.04777
Credit: @faddat

Conjecture of the paper (Li, Xu), stated in the introduction. Let p be a prime, let h_K be
the class number of the pure quartic field K = Q(p^(1/4)) and let h(-2p) be the class number
of the imaginary quadratic field Q(sqrt(-2p)). Then
(1) if p = 15 mod 32, then 4 exactly divides h_K iff 16 divides h(-2p);
(2) if p = 31 mod 32, then 4 exactly divides h_K iff 8 exactly divides h(-2p).
Here m exactly divides h (for m a power of 2) means that m divides h and 2m does not; this
is the meaning of the double bar in the paper (compare its statement that 2 exactly divides
h(-2p) iff p = 3 or 5 mod 8).

Formalisation choices.

* Instead of constructing the fields, the statement quantifies over all number fields K of
  degree 4 over Q containing an element a with a^4 = p, and all number fields F of degree 2
  containing an element b with b^2 = -2p. Since X^4 - p is irreducible over Q (Eisenstein),
  Q(a) has degree 4, so K = Q(a) is isomorphic to Q(p^(1/4)); likewise F is isomorphic to
  Q(sqrt(-2p)). The class number is an isomorphism invariant, so this is equivalent to the
  statement about the two specific fields.
* `NumberField.classNumber` is the class number of the ring of integers.

No numerical check of h_K was possible in this environment (no number field software); the
statement is a direct transcription.
-/

namespace OMA.S_arxiv_1911_04777

/-- `m` exactly divides `h`, for `m` a power of two: `m ∣ h` and `2 m ∤ h`. -/
def ExactlyDivides (m h : ℕ) : Prop := m ∣ h ∧ ¬ (2 * m ∣ h)

/-- Conjectural relation between the class numbers of Q(p^(1/4)) and Q(sqrt(-2p)) for primes
p congruent to 15 or 31 modulo 32. -/
theorem main :
    ∀ (p : ℕ) (hp : p.Prime) (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 4) (a : K) (ha : a ^ 4 = (p : K)) (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2) (b : F) (hb : b ^ 2 = -(2 * (p : F))),
   
    (p % 32 = 15 →
      (ExactlyDivides 4 (NumberField.classNumber K) ↔ 16 ∣ NumberField.classNumber F)) ∧
    (p % 32 = 31 →
      (ExactlyDivides 4 (NumberField.classNumber K) ↔
        ExactlyDivides 8 (NumberField.classNumber F))) := by
  sorry

end OMA.S_arxiv_1911_04777
