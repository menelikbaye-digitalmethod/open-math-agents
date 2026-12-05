import OMAStatements.S_mo_423958
import Mathlib

open Finset Polynomial
open OMA.S_mo_423958 (M)

private def pc (m i : ℕ) : ℕ := m.choose (2 * i) * catalan i

private lemma coeff_pc (m i : ℕ) : (M (m + 1)).coeff i = (pc m i : ℚ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rcases i with _ | i
    · simp [M, pc]
    · simp [M, pc, coeff_one, Nat.choose_eq_zero_of_lt (show 0 < 2 * (i + 1) by omega)]
  · rw [M, if_neg (by omega), finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, sum_ite_eq]
    by_cases hi : i ∈ range ((m + 1) / 2 + 1)
    · rw [if_pos hi]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      by_cases h2 : 2 * i ≤ m
      · have hd : (m : ℚ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ i by omega))
        have hs : (i : ℚ) + 1 ≠ 0 := by positivity
        have h1 : (m.choose (i + 1) : ℚ) * (i + 1) = m.choose i * (m - i) := by
          rw [← Nat.cast_sub (by omega : i ≤ m)]; exact_mod_cast Nat.choose_succ_right_eq m i
        have hsp' : m.choose (2 * i) * (2 * i).choose i = m.choose i * (m - i).choose i := by
          simpa only [show 2 * i - i = i by omega] using
            Nat.choose_mul (n := m) (k := 2 * i) (s := i) (by omega)
        have hsp : (m.choose (2 * i) : ℚ) * (2 * i).choose i = m.choose i * (m - i).choose i := by
          exact_mod_cast hsp'
        have hc : ((i : ℚ) + 1) * catalan i = (2 * i).choose i := by
          exact_mod_cast succ_mul_catalan_eq_centralBinom i
        calc (1 : ℚ) / (m - i) * (m - i).choose i * m.choose (i + 1)
            = (m.choose i * (m - i).choose i) / (i + 1) := by
              rw [(eq_div_iff hs).mpr h1]; field_simp [hd, hs]
          _ = (pc m i : ℚ) := by rw [← hsp, ← hc, pc, Nat.cast_mul]; field_simp [hs]
      · simp [pc, Nat.choose_eq_zero_of_lt (show m - i < i by omega),
          Nat.choose_eq_zero_of_lt (show m < 2 * i by omega)]
    · rw [if_neg hi]; rw [mem_range] at hi
      simp [pc, Nat.choose_eq_zero_of_lt (show m < 2 * i by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_423958.main := by
  intro n k hk hnk i
  have hcat (a b : ℕ) : catalan a * catalan b ≤ catalan (a + b) := by
    let app (p : {w : DyckWord // w.semilength = a} × {w : DyckWord // w.semilength = b}) :
        {w : DyckWord // w.semilength = a + b} :=
      ⟨p.1.1 + p.2.1, by rw [DyckWord.semilength_add, p.1.2, p.2.2]⟩
    simpa only [Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan] using
      Fintype.card_le_of_injective app fun p q h => by
        obtain ⟨hl, hr⟩ := List.append_inj (congrArg (·.1.toList) h) (by
          rw [← p.1.1.two_mul_semilength_eq_length, ← q.1.1.two_mul_semilength_eq_length, p.1.2, q.1.2])
        exact Prod.ext (Subtype.ext (DyckWord.ext hl)) (Subtype.ext (DyckWord.ext hr))
  have hch (a b m : ℕ) :
      (∑ p ∈ antidiagonal m, a.choose (2 * p.1) * b.choose (2 * p.2)) ≤ (a + b).choose (2 * m) := by
    let dbl : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p => (2 * p.1, 2 * p.2), fun p q h => by
      have h1 : 2 * p.1 = 2 * q.1 := congrArg Prod.fst h
      have h2 : 2 * p.2 = 2 * q.2 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)⟩
    rw [Nat.add_choose_eq, show (∑ p ∈ antidiagonal m, a.choose (2 * p.1) * b.choose (2 * p.2)) =
      ∑ p ∈ (antidiagonal m).map dbl, a.choose p.1 * b.choose p.2 by rw [sum_map]; rfl]
    refine sum_le_sum_of_subset fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    rw [HasAntidiagonal.mem_antidiagonal] at hq ⊢
    change 2 * q.1 + 2 * q.2 = 2 * m; omega
  have hmul (a b : ℕ) : (M (a + 1) * M (b + 1)).coeff i ≤ (M (a + b + 1)).coeff i := by
    rw [coeff_mul, coeff_pc]
    simp only [coeff_pc, ← Nat.cast_mul, ← Nat.cast_sum]
    norm_cast
    calc ∑ p ∈ antidiagonal i, pc a p.1 * pc b p.2
        ≤ ∑ p ∈ antidiagonal i, a.choose (2 * p.1) * b.choose (2 * p.2) * catalan i :=
          sum_le_sum fun p hp => by
            have hc := HasAntidiagonal.mem_antidiagonal.mp hp ▸ hcat p.1 p.2
            calc pc a p.1 * pc b p.2
                = a.choose (2 * p.1) * b.choose (2 * p.2) * (catalan p.1 * catalan p.2) := by
                  dsimp [pc]; ring
              _ ≤ _ := Nat.mul_le_mul_left _ hc
      _ ≤ pc (a + b) i := by rw [← sum_mul, pc]; exact Nat.mul_le_mul_right _ (hch a b i)
  simpa only [show k - 1 + 1 = k by omega, show n - k - 1 + 1 = n - k by omega,
    show k - 1 + (n - k - 1) + 1 = n - 1 by omega] using hmul (k - 1) (n - k - 1)
