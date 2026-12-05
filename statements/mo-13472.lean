import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# On periods of algebraic integers modulo rational primes

Source: https://mathoverflow.net/questions/13472.
Credit: @yhay81

Let `K` be a number field with ring of integers `𝓞`, and for a prime number `p` let
`R_p = 𝓞 / p𝓞`. Fix `λ ∈ 𝓞` which is neither `0` nor a root of unity. For almost all `p` the
image of `λ` is a unit of `R_p`, and its period `π_p` is the smallest positive `d` with
`λ^d = 1` in `R_p`.

The question first notes that it is obvious that, for every fixed integer `n`, only finitely
many primes `p` have `π_p ≤ n`, since `π_p = d` implies `p ∣ λ^d - 1`. That claim is stated
here. `π_p ≤ n` means that `λ^d = 1` in `R_p` for some `1 ≤ d ≤ n`, and this is how the claim
is written (with `a` in place of `λ`, which is a Lean keyword).

Not stated here: the questions about the primes `p` for which the prime factors of `π_p` are
bounded (a smooth analogue of Artin's conjecture), which the comments expect to be open even
for `K = ℚ`.
-/

open NumberField

namespace OMA.S_mo_13472

/-- If `a ∈ 𝓞 K` is neither zero nor a root of unity, then for every `n` only finitely many
primes `p` have `a^d ≡ 1 (mod p𝓞 K)` for some `1 ≤ d ≤ n`. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K] (a : 𝓞 K), a ≠ 0 →
    (∀ m : ℕ, 0 < m → a ^ m ≠ 1) → ∀ n : ℕ,
      {p : ℕ | p.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
        (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) a) ^ d = 1}.Finite := by
  sorry

end OMA.S_mo_13472
