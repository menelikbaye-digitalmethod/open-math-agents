import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1
import Mathlib

/-!
# The low-prime test as a carry test (`R2.H2.R1.H2.R2.H3.R2.H2.R1.H1.R1`)

The step asks for a set `J` of smooth windows, a positive fraction of all smooth windows, that
pass the low-prime test: at every prime `p > B` with `p ^ 3 ≤ n = M (t + 1) - 1` dividing a
block term `n - i`, the endpoint `n` has an upper-half base-`p` digit `n / p ^ r % p`.

`H1` finds an upper-half digit below a carry: if `p ^ j ≤ 2 (m % p ^ j)`, then some digit
`m / p ^ r % p` of `m` satisfies `p ≤ 2 (m / p ^ r % p)` (take the top digit below place `j`
at which the carry starts).

`H2` is the step with the low-prime test written as a carry of `n + n` at some place `j ≥ 1`.
By `H1` every window passing the carry test passes the digit test, so the set `J` given by
`H2` serves for the step. (Conversely an upper-half digit gives a carry, so the two tests are in
fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2

open Finset

/-- Below a base-`p` carry of `m + m` there is an upper-half digit of `m`. -/
def H1 : Prop :=
  ∀ p m j : ℕ, p ^ j ≤ 2 * (m % p ^ j) → ∃ r : ℕ, p ≤ 2 * (m / p ^ r % p)

/-- The step with the low-prime test written as a carry of `n + n`. -/
def H2 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
      let low (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → p^3 ≤ M*(t+1)-1 → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M*(t+1)-1) % p ^ j)
      ∃ J : Finset ℕ, J ⊆ range (4^m) ∧ (∀ t ∈ J, smooth t) ∧ (∀ t ∈ J, low t) ∧
        ∀ A : Finset ℕ, A ⊆ range (4^m) → (∀ t ∈ A, smooth t) → A.card ≤ L*J.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1.H1 := by
  intro h1 h2 k
  obtain ⟨L, B₀, hL, h⟩ := h2 k
  refine ⟨L, B₀, hL, fun B hB hB2 hkB M hM hs => ?_⟩
  obtain ⟨H, hH⟩ := h B hB hB2 hkB M hM hs
  refine ⟨H, fun m hm => ?_⟩
  obtain ⟨J, hJ, hsm, hlow, hmax⟩ := hH m hm
  refine ⟨J, hJ, hsm, fun t ht p hp hBp hcube i hi hdvd => ?_, hmax⟩
  obtain ⟨j, _, hc⟩ := hlow t ht p hp hBp hcube i hi hdvd
  exact h1 p _ j hc

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2
