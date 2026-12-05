import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1
import Mathlib

/-!
# The middle-band test with the square quotient (`R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1`)

The step asks for a set `I` of smooth windows passing the low-prime test and the middle-band
two-digit test: with `n = M (t + 1) - 1`, every prime `p` in the middle band with
`p ^ 2 ≤ n < p ^ 3` dividing a block term has `p ≤ 2 ((n / p) % p)` or `p ≤ 2 (n / p / p)`,
and `I` is a positive fraction of every such set of windows.

`H1` is the quotient identity `n / p / p = n / p ^ 2`: the top base-`p` digit of `n` in the
range `p ^ 2 ≤ n < p ^ 3` is `n / p ^ 2`.

`H2` is the step with the second alternative written as `p ≤ 2 (n / p ^ 2)`. By `H1` the two
alternatives agree, so the set `I` given by `H2` serves for the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1

open Finset

/-- Dividing by `p` twice is dividing by `p ^ 2`. -/
def H1 : Prop :=
  ∀ n p : ℕ, n / p / p = n / p ^ 2

/-- The step with the top digit written as `n / p ^ 2`. -/
def H2 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
      let low (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → p^3 ≤ M*(t+1)-1 → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p)
      ∃ I : Finset ℕ, I ⊆ range (4^m) ∧ (∀ t ∈ I, smooth t) ∧ (∀ t ∈ I, low t) ∧
        (∀ t ∈ I, let n := M*(t+1)-1
          ∀ p : ℕ, p.Prime → B < p → p < 2^(m-m/C) → p^2 ≤ n → n < p^3 →
            ∀ i ≤ k, p ∣ n-i → p ≤ 2*((n/p)%p) ∨ p ≤ 2*(n/p^2)) ∧
        ∀ A : Finset ℕ, A ⊆ range (4^m) → (∀ t ∈ A, smooth t) →
          (∀ t ∈ A, low t) → A.card ≤ L*I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1.H2 := by
  intro h1 h2 k
  have e : ∀ n p : ℕ, n / p / p = n / p ^ 2 := h1
  obtain ⟨L, B₀, hL, h⟩ := h2 k
  refine ⟨L, B₀, hL, fun B hB hB2 hkB M hM hs C hC => ?_⟩
  obtain ⟨H, hH⟩ := h B hB hB2 hkB M hM hs C hC
  refine ⟨H, fun m hm => ?_⟩
  obtain ⟨I, hI, hsm, hlow, hmid, hmax⟩ := hH m hm
  refine ⟨I, hI, hsm, hlow, fun t ht => ?_, hmax⟩
  intro n p hp hBp hpm hsq hcube i hi hd
  rcases hmid t ht p hp hBp hpm hsq hcube i hi hd with h' | h'
  · exact Or.inl h'
  · right
    rw [e]
    exact h'

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1
