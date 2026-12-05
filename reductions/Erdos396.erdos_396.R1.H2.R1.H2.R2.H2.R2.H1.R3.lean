import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Kummer form of the large-prime window density (`Erdos396.R1.H2.R1.H2.R2.H2.R2.H1.R3`)

The step asks for `C` such that for every `k ≥ 1` and arbitrarily large `N`, a proportion
`1 / C` of the `m < N` have `t.factorization p ≤ t.centralBinom.factorization p` for every `t`
in the window `[m - 8, m + 9]` and every prime `17 < p` with `N < p ^ k`.

`H1` (Kummer, via `Nat.factorization_choose'`): the number of carry positions
`j ∈ [1, log_p (2 t)]` with `p ^ j ≤ 2 (t % p ^ j)` is at most
`t.centralBinom.factorization p` (in fact equal).

`H2` is the step with `t.centralBinom.factorization p` replaced by that carry count. Its
counted set is contained in that of the step, so the density bound transfers: the core stated
through the base-`p` digits of `t`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R3

/-- Kummer: the carry count of `t + t` in base `p` is at most the valuation of `centralBinom t`. -/
def H1 : Prop :=
  ∀ p t : ℕ, p.Prime →
    ((Finset.Ico 1 (Nat.log p (2 * t) + 1)).filter fun j => p ^ j ≤ 2 * (t % p ^ j)).card ≤
      t.centralBinom.factorization p

/-- The window density stated with the carry count of `t + t`. -/
def H2 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((Finset.range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Finset.Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ k → t.factorization p ≤
          ((Finset.Ico 1 (Nat.log p (2 * t) + 1)).filter
            fun j => p ^ j ≤ 2 * (t % p ^ j)).card)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  intro h1 h2
  obtain ⟨C, h⟩ := h2
  refine ⟨C, fun k hk L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h k hk L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (Finset.card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  obtain ⟨hmN, h9, hc⟩ := hm
  exact ⟨hmN, h9, fun t ht p hp h17 hNp => (hc t ht p hp h17 hNp).trans (h1 p t hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R3
