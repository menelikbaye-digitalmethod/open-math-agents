import Mathlib

/-!
# Number of homomorphisms from a group to `GL_n(𝔽_q)`

Source: https://mathoverflow.net/questions/417741 (asked by Dr. Evil)

Fix a group `Γ` and a positive integer `n`, and let `c_n(q) = |Hom(Γ, GL_n(𝔽_q))|`.
Question A: is `c_n(q)` a polynomial in `q`, i.e. is there a polynomial `P = P_Γ` with
`c_n(q) = P(q)` for all prime powers `q`? The question states that this is known to be true when
`Γ` is finite.

Formalization notes:
* `main` is Question A for finite groups `Γ` (the case stated to be known): for every finite group
  `Γ` and every `n ≥ 1` there is a polynomial `P` with rational coefficients such that
  `|Hom(Γ, GL_n(𝔽_q))| = P(q)` for every prime power `q = p^k` (`p` prime, `k ≥ 1`).
* `𝔽_{p^k}` is Mathlib's `GaloisField p k`, and `GL_n` is `GL (Fin n)`.
* The question goes on to ask weaker variants (Question B: is `c_n(q)` essentially a polynomial,
  e.g. a quasi-polynomial or a polynomial after excluding some primes; Question C: what is known
  in general). Only Question A is formalized here.
-/

namespace OMA.S_mo_417741

/-- For every finite group `Γ` and `n ≥ 1`, the number of homomorphisms `Γ → GL_n(𝔽_q)` is a
polynomial function of the prime power `q`. -/
theorem main : ∀ (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ), 0 < n →
    ∃ P : Polynomial ℚ, ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 0 < k →
      (Nat.card (Γ →* GL (Fin n) (GaloisField p k)) : ℚ) = P.eval ((p : ℚ) ^ k) := by
  sorry

end OMA.S_mo_417741
