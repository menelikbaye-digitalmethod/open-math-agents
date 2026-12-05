import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Kummer form of the small-prime-power exception (`Erdos396.R1.H2.R1.H2.R2.H2.R2.H2.R1`)

The step bounds the density of `m` for which some `t` near `m` and some prime `17 < p` with
`p ^ k ≤ N` have `t.centralBinom.factorization p < t.factorization p`.

`H1` (Kummer, via `Nat.factorization_choose'`): the number of carry positions
`j ∈ [1, log_p (2 t)]` with `p ^ j ≤ 2 (t % p ^ j)` is at most
`t.centralBinom.factorization p` (in fact equal).

`H2` is the step with `t.centralBinom.factorization p` replaced by that carry count. The
exceptional set of `H2` contains that of the step, so its density bound transfers: the core
stated through the base-`p` digits of `t`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H2_R1

/-- Kummer: the carry count of `t + t` in base `p` is at most the valuation of `centralBinom t`. -/
def H1 : Prop :=
  ∀ p t : ℕ, p.Prime →
    ((Finset.Ico 1 (Nat.log p (2 * t) + 1)).filter fun j => p ^ j ≤ 2 * (t % p ^ j)).card ≤
      t.centralBinom.factorization p

/-- The small-prime-power exception density, stated with the carry count of `t + t`. -/
def H2 : Prop := by
  classical
  exact ∀ D : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ L : ℕ, ∀ N ≥ L,
    D * ((Finset.range N).filter (fun m => 9 ≤ m ∧
      ∃ t ∈ Finset.Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ 17 < p ∧
        p ^ k ≤ N ∧
        ((Finset.Ico 1 (Nat.log p (2 * t) + 1)).filter
          fun j => p ^ j ≤ 2 * (t % p ^ j)).card < t.factorization p)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  intro h1 h2 D
  obtain ⟨k, hk, L, h⟩ := h2 D
  refine ⟨k, hk, L, fun N hN => le_trans (Nat.mul_le_mul_left D (Finset.card_le_card ?_)) (h N hN)⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  obtain ⟨hmN, h9, t, ht, p, hp, h17, hpk, hlt⟩ := hm
  exact ⟨hmN, h9, t, ht, p, hp, h17, hpk, lt_of_le_of_lt (h1 p t hp) hlt⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H2_R1
