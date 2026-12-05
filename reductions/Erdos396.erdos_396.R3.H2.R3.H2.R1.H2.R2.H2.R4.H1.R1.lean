import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4
import Mathlib

/-!
# A carry gives divisibility of the central binomial coefficient (`R3.H2.R3.H2.R1.H2.R2.H2.R4.H1.R1`)

The step asks for many windows `[a, a + w)` all of whose entries `m` satisfy: every prime `p ∣ m`
divides `C(2m, m)`.

`H1` is the Kummer consequence: a carry at some position `j ≥ 1` (`p ^ j ≤ 2 (m % p ^ j)`) makes
`v_p(C(2m, m))` positive, so `p ∣ C(2m, m)`.

`H2` is the step with `p ∣ C(2m, m)` replaced by the existence of such a carry.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1

open Finset

/-- A carry of `m + m` in base `p` makes `p` divide `C(2m, m)`. -/
def H1 : Prop :=
  ∀ m p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (m % p ^ j) → p ∣ m.centralBinom

/-- The step with the divisibility asked as a carry condition. -/
def H2 : Prop :=
  ∀ w : ℕ, ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X+2))^e) * s.card ∧
    ∀ a ∈ s, ∀ m : ℕ, a ≤ m → m < a+w → ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (m % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4.H1 := by
  intro h1 h2 w
  obtain ⟨e, D, hD, h⟩ := h2 w
  refine ⟨e, D, hD, fun B => ?_⟩
  obtain ⟨X, hX, s, hs, hc, hg⟩ := h B
  refine ⟨X, hX, s, hs, hc, fun a ha m h1m h2m p hp hd => ?_⟩
  obtain ⟨j, hj, hc'⟩ := hg a ha m h1m h2m p hp hd
  exact h1 m p j hp hj hc'

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1
