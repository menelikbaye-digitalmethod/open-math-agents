import OMAReductions.R_oeis_a129912_R1

open OMA.S_oeis_a129912

/-! Nested reduction: the A129912 near-prime witness core implies the residual
finite sieve of step H1 via the parent's top-level `finite_sieve_iff` bridge. -/

namespace OMA.R_oeis_a129912_R1_H1_R1

open OMA.S_oeis_a129912

/-- Open core: for primes p ≡ 1 mod 6 past the fixed shifts, there is an
A129912 number t at prime-or-unit distance from p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 256 < p → p % 6 = 1 →
    (∀ t ∈ [2,6,12,30], ¬ (p - t).Prime) →
    ∃ t, InA129912 t ∧ (((p : ℤ) - t).natAbs = 1 ∨
      ∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℤ) - t).natAbs = q)

/-- Upstream-proved finite-sieve equivalence. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    ((∃ t, InA129912 t ∧ (((p : ℤ) - t).natAbs = 1 ∨
      ∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℤ) - t).natAbs = q)) ↔
    ∃ s ∈ (Finset.range ((2*p).log2 + 1)).powerset,
      let t := ∏ i ∈ s, S_oeis_a129912.primorial i
      let d := ((p : ℤ) - t).natAbs
      0 < d ∧ d < p ∧ ∀ r : ℕ, r.Prime → Nat.nth Nat.Prime (s.sup id) ≤ r →
        r^2 ≤ d → t % r ≠ p % r)

theorem main : H1 → H2 → OMA.R_oeis_a129912_R1.H1 := by
  intro hcore hbridge
  intro p hp hbig hmod hfixed
  exact (hbridge p hp).mp (hcore p hp hbig hmod hfixed)

end OMA.R_oeis_a129912_R1_H1_R1
