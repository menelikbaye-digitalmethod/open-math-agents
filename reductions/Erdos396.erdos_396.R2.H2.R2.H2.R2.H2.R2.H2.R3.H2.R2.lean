import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Erdos 396: Unify Medium and Large Prime Carry Clauses onto the Quotient `n / p`

Target step `R2.H2.R2.H2.R2.H2.R2.H2.R3.H2` asks for few exceptional indices `t` such that, with
`n = M (t + 1) - 1`, primes `B < p ≤ 2 k` with `n % p ≤ k` give a base-`p` carry in `n + n`,
and primes `p > 2 k` with `n % p = i ≤ k` give a base-`p` carry in the cofactor `(n - i) / p`.

Since `n % p = i` implies `(n - i) / p = n / p`, and any carry of `n + n` arises either from
an upper-half units digit (`p ≤ 2 (n % p)`) or by lifting a carry of the quotient `(n / p) + (n / p)`
one digit higher:
1. `H1`: Base-`p` carry lifting: if `p ≤ 2 (n % p)` or `n / p` has a base-`p` carry at some
   place `j ≥ 1`, then `n` itself has a base-`p` carry.
2. `H2`: The unified sieve core eliminates the split at `2 k`, removes the residue variable `i`
   and subtraction `(n - i) / p`, and requires a base-`p` carry in `n / p` whenever `p > B`,
   `n % p ≤ k`, and `2 (n % p) < p`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2

/-- Either an upper-half units digit or a base-`p` carry of `n / p` yields a carry of `n`. -/
def H1 : Prop :=
  ∀ p n : ℕ, 1 < p →
    (p ≤ 2 * (n % p) ∨ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((n / p) % p ^ j)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- Unified sieve core asking for a base-`p` carry of `n / p` when `n % p ≤ k` and `2 (n % p) < p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (M * (t + 1) - 1) % p ≤ k → 2 * ((M * (t + 1) - 1) % p) < p →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1) / p) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, hM⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := hM M hkM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  refine ⟨fun _ hmod => ?_, fun hkp i hi hresi => ?_⟩
  · apply h1 p (M * (t + 1) - 1) hp.one_lt
    by_cases h2m : 2 * ((M * (t + 1) - 1) % p) < p
    · exact Or.inr (hgood t ht htE p hp hBp hmod h2m)
    · exact Or.inl (by omega)
  · have hdiv : (M * (t + 1) - 1 - i) / p = (M * (t + 1) - 1) / p := by
      have hdm := Nat.div_add_mod (M * (t + 1) - 1) p
      have hsub : M * (t + 1) - 1 - i = p * ((M * (t + 1) - 1) / p) := by omega
      rw [hsub, Nat.mul_div_cancel_left _ hp.pos]
    rw [hdiv]
    exact hgood t ht htE p hp hBp (by omega) (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2
