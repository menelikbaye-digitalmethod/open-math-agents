import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A carry position is automatically below `log_p (2 n)` (`Erdos396.R1.H2.R1.H2.R1.H2.R1.H2.R2`)

The step asks for `B ≥ 35`, `T` and a large set `G` of parameters `u` such that, with
`n = M (B! (u + 1)) - 1`, every prime `p > B` dividing a residual form `q_i` has a carry
`p ^ a ≤ n % p ^ a + n % p ^ a` at some position `a ∈ [2, log_p (n + n)]`.

`H1`: any carry position is at most `log_p (n + n)`, because `p ^ a ≤ 2 (n % p ^ a) ≤ n + n`.

`H2` is the step without the upper bound on the carry position: some `a ≥ 2` carries.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R2

open Finset

/-- A carry position `a` (with `p ^ a ≤ n % p ^ a + n % p ^ a`) satisfies `a ≤ log_p (n + n)`. -/
def H1 : Prop :=
  ∀ p n a : ℕ, 1 < p → p ^ a ≤ n % p ^ a + n % p ^ a → a ≤ Nat.log p (n + n)

/-- The step with the carry position only bounded below. -/
def H2 : Prop := ∃ B : ℕ, 35 ≤ B ∧
    let M := 2431 * Nat.factorial 18
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) < G.card ∧
      ∀ u ∈ G,
        let n := M * (B.factorial * (u + 1)) - 1
        ∀ i ∈ range 18,
          let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
          ∀ p : ℕ, p.Prime → B < p → p ∣ q →
            ∃ a : ℕ, 2 ≤ a ∧ p ^ a ≤ n % p ^ a + n % p ^ a

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨B, hB, T, G, hG, hc, h⟩ := h2
  refine ⟨B, hB, T, G, hG, hc, fun u hu i hi p hp hBp hpq => ?_⟩
  obtain ⟨a, ha, hpa⟩ := h u hu i hi p hp hBp hpq
  exact ⟨a, Finset.mem_Ico.mpr ⟨ha, Nat.lt_succ_of_le (h1 p _ a hp.one_lt hpa)⟩, hpa⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R2
