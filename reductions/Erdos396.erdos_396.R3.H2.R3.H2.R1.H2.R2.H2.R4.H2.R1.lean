import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4
import Mathlib

/-!
# Kummer carries for the central binomial coefficient (`R3.H2.R3.H2.R1.H2.R2.H2.R4.H2.R1`)

The step asks that the `m < Y` with `v_p(C(2m, m)) < v_p(m)` at some prime `p` with `p ^ 2 ∣ m` lie in a
small set `b`.

`H1` is the Kummer lower bound: the number of base-`p` carry positions `r ∈ [1, 2 m]` of `m + m`
(positions with `p ^ r ≤ 2 (m % p ^ r)`) is at most `v_p(C(2m, m))` (Kummer's theorem gives
equality).

`H2` is the step with `v_p(C(2n, n))` replaced by that number of carry positions.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H2_R1

open Finset

/-- Kummer: the carry positions of `m + m` in base `p` are counted by `v_p(C(2m, m))`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      m.centralBinom.factorization p

/-- The step with the central-binomial valuation replaced by the count of carry positions. -/
def H2 : Prop :=
  ∀ e A : ℕ, ∃ B : ℕ, ∀ Y ≥ B, ∃ b : Finset ℕ, (A * (Nat.log 2 (Y+2))^e) * b.card ≤ Y ∧
    ∀ m < Y, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
      ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card < m.factorization p → m ∈ b

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4.H2 := by
  intro h1 h2 e A
  obtain ⟨B, h⟩ := h2 e A
  refine ⟨B, fun Y hY => ?_⟩
  obtain ⟨b, hb, hm⟩ := h Y hY
  exact ⟨b, hb, fun m hm' p hp h2' hlt => hm m hm' p hp h2' (lt_of_le_of_lt (h1 p m hp) hlt)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H2_R1
