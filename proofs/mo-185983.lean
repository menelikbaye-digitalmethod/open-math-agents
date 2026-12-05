import OMAStatements.S_mo_185983

namespace DiscreteSobolevAux

open OMA.S_mo_185983
open scoped ENNReal

private theorem energy_difference_le {d : ℕ} (i : Direction d) (f : Lattice d → ℝ) :
    energy (difference i f) ≤ 4 * energy f := by
  unfold energy
  calc
    _ ≤ ∑' x, (2 * ENNReal.ofReal (f (x + step i) ^ 2) +
        2 * ENNReal.ofReal (f x ^ 2)) := by
      apply ENNReal.tsum_le_tsum
      intro x
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [difference]
      nlinarith [sq_nonneg (f (x + step i) + f x)]
    _ = _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      have hshift : (∑' x, ENNReal.ofReal (f (x + step i) ^ 2)) =
          ∑' x, ENNReal.ofReal (f x ^ 2) :=
        (Equiv.addRight (step i)).tsum_eq (fun x : Lattice d => ENNReal.ofReal (f x ^ 2))
      rw [hshift]
      rw [← add_mul]
      norm_num

private def strip (n x : ℤ) : ℝ := if 0 ≤ x ∧ x < n then 1 else 0

private def square (n : ℤ) (x : Lattice 2) : ℝ := strip n (x 0) * strip n (x 1)

private theorem sum_strip (n : ℕ) :
    ∑' x : ℤ, ENNReal.ofReal (strip n x ^ 2) = n := by
  classical
  rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) n)]
  · calc
      _ = ∑ _x ∈ Finset.Ico (0 : ℤ) (n : ℤ), (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_Ico] at hx
        simp [strip, hx]
      _ = _ := by simp [Int.card_Ico]
  · intro x hx
    rw [Finset.mem_Ico] at hx
    simp [strip, hx]

private theorem sum_strip_difference (n : ℕ) (hn : 0 < n) :
    ∑' x : ℤ, ENNReal.ofReal ((strip n (x + 1) - strip n x) ^ 2) = 2 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hd (x : ℤ) : ENNReal.ofReal ((strip n (x + 1) - strip n x) ^ 2) =
      if x = -1 then 1 else if x = (n : ℤ) - 1 then 1 else 0 := by
    unfold strip
    split_ifs <;> norm_num at * <;> omega
  simp_rw [hd]
  have hne : (-1 : ℤ) ≠ (n : ℤ) - 1 := by omega
  rw [tsum_eq_sum (s := {(-1 : ℤ), (n : ℤ) - 1})]
  · simp [hne, Ne.symm hne]
    norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]

private theorem energy_prod (a b : ℤ → ℝ) :
    energy (fun x : Lattice 2 => a (x 0) * b (x 1)) =
      (∑' x, ENNReal.ofReal (a x ^ 2)) * (∑' y, ENNReal.ofReal (b y ^ 2)) := by
  unfold energy
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  change (∑' p : ℤ × ℤ, ENNReal.ofReal ((a p.1 * b p.2) ^ 2)) = _
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  simp only [ENNReal.tsum_mul_left]

private theorem energy_square (n : ℕ) : energy (square n) = (n : ℝ≥0∞) ^ 2 := by
  unfold square
  rw [energy_prod, sum_strip, pow_two]

private theorem energy_neg_direction {d : ℕ} (i : Fin d) (f : Lattice d → ℝ) :
    energy (difference (i, true) f) = energy (difference (i, false) f) := by
  have hstep : step (i, true) = -step (i, false) := by
    ext j
    by_cases h : j = i <;> simp [step, h]
  unfold energy
  rw [← (Equiv.addRight (step (i, false))).tsum_eq
    (fun x => ENNReal.ofReal (difference (i, true) f x ^ 2))]
  congr 1
  funext x
  change ENNReal.ofReal (difference (i, true) f (x + step (i, false)) ^ 2) = _
  rw [difference, difference, hstep, add_neg_cancel_right, ← neg_sub, neg_sq]

private theorem firstEnergy_square (n : ℕ) (hn : 0 < n) :
    firstEnergy (square n) = 8 * (n : ℝ≥0∞) := by
  have h (i : Fin 2) : energy (difference (i, false) (square n)) = 2 * (n : ℝ≥0∞) := by
    fin_cases i
    · have hf : difference ((0 : Fin 2), false) (square n) =
          fun x => (strip n (x 0 + 1) - strip n (x 0)) * strip n (x 1) := by
        funext x
        simp [difference, square, step, sub_mul]
      change energy (difference ((0 : Fin 2), false) (square n)) = _
      rw [hf, energy_prod (fun x => strip n (x + 1) - strip n x) (strip n),
        sum_strip_difference n hn, sum_strip]
    · have hf : difference ((1 : Fin 2), false) (square n) =
          fun x => strip n (x 0) * (strip n (x 1 + 1) - strip n (x 1)) := by
        funext x
        simp [difference, square, step, mul_sub]
      change energy (difference ((1 : Fin 2), false) (square n)) = _
      rw [hf, energy_prod (strip n) (fun x => strip n (x + 1) - strip n x),
        sum_strip_difference n hn, sum_strip, mul_comm]
  have h' (i : Direction 2) : energy (difference i (square n)) = 2 * (n : ℝ≥0∞) := by
    rcases i with ⟨i, b⟩
    cases b
    · exact h i
    · rw [energy_neg_direction, h]
  unfold firstEnergy
  simp_rw [h']
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem secondEnergy_le (f : Lattice 2 → ℝ) :
    secondEnergy f ≤ 16 * firstEnergy f := by
  unfold secondEnergy firstEnergy
  calc
    _ ≤ ∑ _i : Direction 2, ∑ j : Direction 2, 4 * energy (difference j f) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => energy_difference_le i _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
      norm_num

private theorem square_sup (n : ℕ) (hn : 0 < n) :
    sSup (Set.range fun x : Lattice 2 => |square n x|) = 1 := by
  have upper : ∀ x : Lattice 2, |square n x| ≤ 1 := by
    intro x
    unfold square strip
    split_ifs <;> norm_num
  have attain : (1 : ℝ) ∈ Set.range fun x : Lattice 2 => |square n x| :=
    ⟨0, by simp [square, strip, hn]⟩
  exact le_antisymm (csSup_le ⟨1, attain⟩ (by rintro _ ⟨x, rfl⟩; exact upper x))
    (le_csSup ⟨1, by rintro _ ⟨x, rfl⟩; exact upper x⟩ attain)

theorem result : ¬ (type_of% @OMA.S_mo_185983.main) := by
  intro bound
  obtain ⟨C, hC, hb⟩ := bound 2 (by omega) 1
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 * 128)
  have hn0 : 0 < n := by
    by_contra! h
    have hnz : n = 0 := by omega
    rw [hnz, Nat.cast_zero] at hn
    exact (not_lt_of_ge (by positivity)) hn
  let f := square n
  have h0 : energy f = (n : ℝ≥0∞) ^ 2 := energy_square n
  have h1 : firstEnergy f = 8 * (n : ℝ≥0∞) := firstEnergy_square n hn0
  have h2 : secondEnergy f ≤ 128 * (n : ℝ≥0∞) := by
    have h := secondEnergy_le f
    rw [h1, ← mul_assoc] at h
    convert h using 1
    norm_num
  have hfinite : fullEnergy f < ⊤ := by
    unfold fullEnergy
    rw [h0, h1]
    have : secondEnergy f < ⊤ := h2.trans_lt (by finiteness)
    finiteness
  have hmain := hb f hfinite (square_sup n hn0)
  have hineq : (n : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (C ^ 2) * (128 * (n : ℝ≥0∞)) := by
    rw [← h0]
    exact le_trans (by unfold fullEnergy; exact le_self_add.trans le_self_add)
      (hmain.trans (by gcongr))
  have hreal := ENNReal.toReal_mono (by finiteness) hineq
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg C)] at hreal
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  nlinarith [mul_pos (sub_pos.mpr hn) hnpos]

end DiscreteSobolevAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185983.main) := by
  exact DiscreteSobolevAux.result
