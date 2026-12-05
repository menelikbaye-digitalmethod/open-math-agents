import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4
import Mathlib

/-!
# Kummer Base-p Digit Reduction for Central Binomial Divisibility Runs

This reduction eliminates `Nat.centralBinom` and the prime `p = 2` from the
run correlation problem `OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4.H1`,
translating it into pure base-`p` digit statistics for odd prime divisors of
consecutive positive integers.

1. `H1` (Kummer base-`p` carry criterion): for any positive integer `m` and
   prime `p`, either `p = 2` or the presence of a base-`p` digit `d` of `m`
   satisfying `p ≤ 2 * d` guarantees `p ∣ m.centralBinom`.
2. `H2` (Consecutive odd-prime large-digit runs): isolates the open correlation
   estimate solely in terms of `Nat.digits p m` for odd prime factors `p > 2`
   of integers `m` in consecutive runs `[a, a + w)` of positive integers.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2

open Finset

/-- Kummer base-`p` digit criterion for central binomial divisibility: every
positive integer `m` has `2 ∣ m.centralBinom`, and for any prime `p`, having a
base-`p` digit `d` with `p ≤ 2 * d` forces a base-`p` doubling carry and hence
`p ∣ m.centralBinom`. -/
def H1 : Prop :=
  ∀ m p : ℕ, 0 < m → p.Prime →
    (p = 2 ∨ ∃ d ∈ Nat.digits p m, p ≤ 2 * d) → p ∣ m.centralBinom

/-- Pure base-`p` digit correlation statement for consecutive runs `[a, a + w)`
of positive integers: at arbitrarily large scales `X`, at most a polynomial
power of `Nat.log 2 (X + 2)` is lost in counting starts `a ∈ range X` whose
run members satisfy `∃ d ∈ Nat.digits p m, p ≤ 2 * d` for every odd prime `p ∣ m`. -/
def H2 : Prop :=
  ∀ w : ℕ, ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X + 2)) ^ e) * s.card ∧
    ∀ a ∈ s, 0 < a ∧ ∀ m : ℕ, a ≤ m → m < a + w →
      ∀ p : ℕ, p.Prime → 2 < p → p ∣ m → ∃ d ∈ Nat.digits p m, p ≤ 2 * d

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4.H1 := by
  intro h1 h2 w
  obtain ⟨e, D, hD, hruns⟩ := h2 w
  refine ⟨e, D, hD, fun B => ?_⟩
  obtain ⟨X, hBX, s, hsX, hcard, hdig⟩ := hruns B
  refine ⟨X, hBX, s, hsX, hcard, fun a ha m ham hmaw p hp hdvd => ?_⟩
  obtain ⟨ha0, hodd⟩ := hdig a ha
  have hm0 : 0 < m := lt_of_lt_of_le ha0 ham
  rcases eq_or_lt_of_le hp.two_le with rfl | hp2
  · exact h1 m 2 hm0 hp (Or.inl rfl)
  · exact h1 m p hm0 hp (Or.inr (hodd m ham hmaw p hp hp2 hdvd))

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2
