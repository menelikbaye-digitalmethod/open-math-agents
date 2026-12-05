import OMAStatements.S_oeis_a269495

open Fin
open PowerSeries (C X coeff_C coeff_C_mul coeff_X_pow coeff_mk coeff_mul_X_pow')

-- Problem: A269495: Number of length-4 0..n arrays with no repeated value differing from the previous repeated value by one.
-- Upstream: formal-conjectures statements/oeis-a269495.lean:0 (declaration OMA.S_oeis_a269495.main)
-- Credit: @minimumnz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
namespace OMA.P269495
open OMA.S_oeis_a269495

theorem inj (n : ℕ) : Function.Injective (prohibited n) := by
  rintro ⟨b1, j1⟩ ⟨b2, j2⟩ h
  cases b1 <;> cases b2 <;>
    simp only [prohibited, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at h
  · obtain ⟨h1, -⟩ := h
    rw [castSucc_inj] at h1
    rw [h1]
  · exfalso
    obtain ⟨h1, -, h3, -⟩ := h
    have e1 := congrArg val h1
    have e3 := congrArg val h3
    simp only [val_castSucc, val_succ] at e1 e3
    omega
  · exfalso
    obtain ⟨h1, -, h3, -⟩ := h
    have e1 := congrArg val h1
    have e3 := congrArg val h3
    simp only [val_castSucc, val_succ] at e1 e3
    omega
  · obtain ⟨h1, -⟩ := h
    rw [succ_inj] at h1
    rw [h1]

theorem count_eq (n : ℕ) : count n = (n + 1) ^ 4 - 2 * n := by
  unfold count
  rw [Finset.card_univ_sdiff, Finset.card_image_of_injective _ (inj n)]
  simp only [Word, Fintype.card_prod, Fintype.card_fin, Finset.card_univ, Fintype.card_bool]
  congr 1
  ring

theorem terms_eq (n : ℕ) : terms (n + 1) = ((n : ℤ) + 2) ^ 4 - 2 * (n + 1) := by
  show ((count (n + 1) : ℕ) : ℤ) = _
  rw [count_eq]
  have h : 2 * (n + 1) ≤ (n + 1 + 1) ^ 4 := by
    have : (n + 1 + 1) ^ 4 = 2 * (n + 1) + (n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 30 * n + 14) := by ring
    omega
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem rec (n : ℕ) : terms (n + 6) = 5 * terms (n + 5) - 10 * terms (n + 4) +
    10 * terms (n + 3) - 5 * terms (n + 2) + terms (n + 1) := by
  rw [terms_eq (n + 5), terms_eq (n + 4), terms_eq (n + 3), terms_eq (n + 2), terms_eq (n + 1),
    terms_eq n]
  push_cast
  ring

end OMA.P269495

theorem OMA.solution : type_of% @OMA.S_oeis_a269495.main := by
  refine ⟨OMA.P269495.terms_eq, OMA.P269495.rec, ?_⟩
  have T0 : OMA.S_oeis_a269495.terms 0 = 0 := rfl
  have T1 : OMA.S_oeis_a269495.terms 1 = 14 := by rw [OMA.P269495.terms_eq 0]; norm_num
  have T2 : OMA.S_oeis_a269495.terms 2 = 77 := by rw [OMA.P269495.terms_eq 1]; norm_num
  have T3 : OMA.S_oeis_a269495.terms 3 = 250 := by rw [OMA.P269495.terms_eq 2]; norm_num
  have T4 : OMA.S_oeis_a269495.terms 4 = 617 := by rw [OMA.P269495.terms_eq 3]; norm_num
  have T5 : OMA.S_oeis_a269495.terms 5 = 1286 := by rw [OMA.P269495.terms_eq 4]; norm_num
  have hD : ((1 - X) ^ 5 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (-5 : ℤ) * X ^ 1 + C (10 : ℤ) * X ^ 2 + C (-10 : ℤ) * X ^ 3 + C (5 : ℤ) * X ^ 4 + C (-1 : ℤ) * X ^ 5 := by
    simp only [map_ofNat, map_neg, map_one, map_zero]; ring
  have hNum : ((X * (14 + 7 * X + 5 * X ^ 2 - 3 * X ^ 3 + X ^ 4)) : PowerSeries ℤ)
      = C (0 : ℤ) * X ^ 0 + C (14 : ℤ) * X ^ 1 + C (7 : ℤ) * X ^ 2 + C (5 : ℤ) * X ^ 3 + C (-3 : ℤ) * X ^ 4 + C (1 : ℤ) * X ^ 5 := by
    simp only [map_ofNat, map_neg, map_one, map_zero]; ring
  have key : ∀ F : PowerSeries ℤ, (C (1 : ℤ) * X ^ 0 + C (-5 : ℤ) * X ^ 1 + C (10 : ℤ) * X ^ 2 + C (-10 : ℤ) * X ^ 3 + C (5 : ℤ) * X ^ 4 + C (-1 : ℤ) * X ^ 5) * F
      = C (1 : ℤ) * (F * X ^ 0) + C (-5 : ℤ) * (F * X ^ 1) + C (10 : ℤ) * (F * X ^ 2) + C (-10 : ℤ) * (F * X ^ 3) + C (5 : ℤ) * (F * X ^ 4) + C (-1 : ℤ) * (F * X ^ 5) := by
    intro F; ring
  rw [hD, hNum, key]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_mk, coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | m
  · norm_num [T0]
  · norm_num [T0, T1]
  · norm_num [T0, T1, T2]
  · norm_num [T0, T1, T2, T3]
  · norm_num [T0, T1, T2, T3, T4]
  · norm_num [T0, T1, T2, T3, T4, T5]
  · rw [show m + 1 + 1 + 1 + 1 + 1 + 1 = m + 6 from rfl]
    have h := OMA.P269495.rec m
    simp
    rw [h]
    ring
