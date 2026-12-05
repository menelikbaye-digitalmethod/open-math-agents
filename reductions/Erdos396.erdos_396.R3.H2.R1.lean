import OMAReductions.R_Erdos396_erdos_396_R3
import Mathlib

/-!
# Smooth Prefix All-`(p - 1)` Carry Reduction for Erdős 396 (`R3.H2.R1`)

When `p ^ L ∣ n + 1` with `0 < n`, every residue `n % p ^ j` (`1 ≤ j ≤ L`) equals `p ^ j - 1`,
producing `L` guaranteed Kummer carries in `Finset.Ico 1 (2 * n + 1)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1

open Finset

/-- Prefix all-`(p - 1)` carry theorem: `p ^ L ∣ n + 1` guarantees at least `L` base-`p` carries. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Smooth-prefix plus large-prime Kummer carry existence. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

lemma pos_of_gt {k n : ℕ} (h : k < n) : 0 < n := by omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, n, hkn, L, hsmall, hlarge⟩ := h2 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hpB : p ≤ B
  · obtain ⟨hdvd, hval⟩ := hsmall p hp hpB
    exact hval.trans (h1 p n (L p) hp (pos_of_gt hkn) hdvd)
  · exact hlarge p hp (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R1
