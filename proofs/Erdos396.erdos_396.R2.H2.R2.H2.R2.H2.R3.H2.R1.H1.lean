import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R3.H2.R1.H1

Credit: @DPS0340
-/

namespace W22P_Erdos396_R2H2R2H2R2H2R3H2R1H1

open scoped Classical

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1.H1 := by
  intro p d hp
  classical
  induction d with
  | zero =>
    have hsub : (Finset.range (p ^ 0)).filter
        (fun c => ∀ r ∈ Finset.range 0, 2 * ((c / p ^ r) % p) < p) ⊆ Finset.range 1 :=
      Finset.filter_subset _ _
    convert (Finset.card_le_card hsub).trans (by simp : (Finset.range 1).card ≤ ((p + 1) / 2) ^ 0)
  | succ m ih =>
    let S := (Finset.range (p ^ (m + 1))).filter
      (fun c => ∀ r ∈ Finset.range (m + 1), 2 * ((c / p ^ r) % p) < p)
    let T := (Finset.range (p ^ m)).filter
      (fun c => ∀ r ∈ Finset.range m, 2 * ((c / p ^ r) % p) < p)
    have hih : T.card ≤ ((p + 1) / 2) ^ m := by convert ih
    have hinj : S.card ≤ (Finset.range ((p + 1) / 2) ×ˢ T).card := by
      refine Finset.card_le_card_of_injOn (fun c => (c % p, c / p)) ?_ ?_
      · intro c hc
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hc
        obtain ⟨hc_lt, hdig⟩ := hc
        have h0 : 2 * (c % p) < p := by
          have := hdig 0 (Nat.zero_lt_succ m)
          simpa using this
        have hdiv_lt : c / p < p ^ m := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
          rwa [← pow_succ]
        dsimp only
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
        simp only [T, Finset.mem_filter, Finset.mem_range]
        refine ⟨hdiv_lt, fun r hr => ?_⟩
        have hd := hdig (r + 1) (Nat.succ_lt_succ hr)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hd
      · intro c₁ _ c₂ _ heq
        dsimp only at heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        rw [← Nat.div_add_mod c₁ p, ← Nat.div_add_mod c₂ p, h1, h2]
    rw [Finset.card_product, Finset.card_range] at hinj
    have hcard : S.card ≤ ((p + 1) / 2) ^ (m + 1) := by
      calc S.card ≤ ((p + 1) / 2) * T.card := hinj
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ m := Nat.mul_le_mul_left _ hih
        _ = ((p + 1) / 2) ^ (m + 1) := by rw [pow_succ']
    convert hcard

end W22P_Erdos396_R2H2R2H2R2H2R3H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1.H1 :=
  W22P_Erdos396_R2H2R2H2R2H2R3H2R1H1.sol
