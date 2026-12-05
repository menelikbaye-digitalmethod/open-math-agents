import OMAStatements.S_mo_230725

-- Credit: @Oceanswave

/-!
# Disproof of `OMA.S_mo_230725.main`

We disprove `OMA.S_mo_230725.main` at `n = 3` by a double-counting argument on `a ∈ (M, 2M]`
with `M = m ^ 16` and `m = max a₀ 100000`. If `b ∈ (0, a)` satisfies `InWindow a (b ^ i)` for
`i = 1, 2, 3`, then `m ^ 8 < b, r₂, r₃ < 34 * m ^ 9`, and writing `b ^ 2 = a * q₂ + r₂` and
`b * r₂ = a * q₃ + r₃` gives `b ^ 3 = (b * q₂ + q₃) * a + r₃` with `q₂, q₃ < 1156 * m ^ 2` and
`b * q₂ + q₃ > m ^ 8`. Hence `a = b ^ 3 / (b * q₂ + q₃) - t` for `t = r₃ / (b * q₂ + q₃) < 34 * m`,
so at most `34 * 1156 * 1156 * 34 * m ^ 14 < m ^ 16` values of `a ∈ (M, 2M]` can admit such a `b`.
-/

open OMA.S_mo_230725

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230725.main) := by
  intro hmain
  obtain ⟨a₀, ha₀⟩ := hmain 3
  let m : ℕ := max a₀ 100000
  have hm_ge : 100000 ≤ m := le_max_right a₀ 100000
  have ha₀_le : a₀ ≤ m := le_max_left a₀ 100000
  let M : ℕ := m ^ 16
  have hm16_pos : 0 < m ^ 16 := pow_pos (by omega) 16
  have hM_gt : a₀ < M := by
    have h1 : m < m ^ 2 := by nlinarith
    have h2 : m ^ 2 ≤ m ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
    dsimp only [M]
    omega
  let S : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.range (34 * m ^ 9)) ×ˢ
      ((Finset.range (1156 * m ^ 2)) ×ˢ
        ((Finset.range (1156 * m ^ 2)) ×ˢ (Finset.range (34 * m))))
  let Φ : ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1 ^ 3 / (p.1 * p.2.1 + p.2.2.1) - p.2.2.2
  have hsub : Finset.Ioc M (2 * M) ⊆ S.image Φ := by
    intro a ha
    rw [Finset.mem_Ioc] at ha
    have ha_lo : m ^ 16 < a := ha.1
    have ha_hi : a ≤ 2 * m ^ 16 := ha.2
    have ha_gt : a₀ < a := lt_trans hM_gt ha_lo
    obtain ⟨b, c, _, hbc, hca, hwin⟩ := ha₀ a ha_gt
    have hba : b < a := lt_trans hbc hca
    have h1 : InWindow a (b ^ 1) := (hwin 1 (Finset.mem_Icc.mpr (by omega))).1
    have h2 : InWindow a (b ^ 2) := (hwin 2 (Finset.mem_Icc.mpr (by omega))).1
    have h3 : InWindow a (b ^ 3) := (hwin 3 (Finset.mem_Icc.mpr (by omega))).1
    have hs0 : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
    have hs2 : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
    have hlo_sq : ((m ^ 8 : ℕ) : ℝ) ^ 2 < Real.sqrt (a : ℝ) ^ 2 := by
      rw [hs2]
      have h16 : ((m ^ 16 : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast ha_lo
      have hsq : ((m ^ 8 : ℕ) : ℝ) ^ 2 = ((m ^ 16 : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hs_lo : ((m ^ 8 : ℕ) : ℝ) < Real.sqrt (a : ℝ) := by
      have : (0 : ℝ) ≤ ((m ^ 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hhi_sq : Real.sqrt (a : ℝ) ^ 2 < ((2 * m ^ 8 : ℕ) : ℝ) ^ 2 := by
      rw [hs2]
      have ha_lt : a < 4 * m ^ 16 := by omega
      have h16 : (a : ℝ) < ((4 * m ^ 16 : ℕ) : ℝ) := by exact_mod_cast ha_lt
      have hsq : ((2 * m ^ 8 : ℕ) : ℝ) ^ 2 = ((4 * m ^ 16 : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hs_hi : Real.sqrt (a : ℝ) < ((2 * m ^ 8 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((2 * m ^ 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have ha_le_pow : a ≤ m ^ 17 := by
      calc a ≤ 2 * m ^ 16 := ha_hi
        _ ≤ m * m ^ 16 := Nat.mul_le_mul_right _ (by omega)
        _ = m ^ 17 := by ring
    have hlog_lt : Real.log (a : ℝ) < 17 * (m : ℝ) := by
      have h1' : Real.log (a : ℝ) ≤ Real.log ((m : ℝ) ^ 17) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast ha_le_pow)
      have h2' : Real.log ((m : ℝ) ^ 17) = 17 * Real.log (m : ℝ) := by
        rw [Real.log_pow]
        norm_num
      have h3' : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
      linarith
    have hwin_bounds : ∀ x : ℕ, InWindow a x → m ^ 8 < x % a ∧ x % a < 34 * m ^ 9 := by
      intro x hx
      constructor
      · have : ((m ^ 8 : ℕ) : ℝ) < ((x % a : ℕ) : ℝ) := lt_trans hs_lo hx.1
        exact_mod_cast this
      · have hprod : Real.sqrt (a : ℝ) * Real.log (a : ℝ) < ((34 * m ^ 9 : ℕ) : ℝ) := by
          have ht1 : 0 < (((2 * m ^ 8 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) * (17 * (m : ℝ)) :=
            mul_pos (by linarith) (by linarith)
          have ht2 : 0 ≤ Real.sqrt (a : ℝ) * (17 * (m : ℝ) - Real.log (a : ℝ)) :=
            mul_nonneg hs0 (by linarith)
          have hsum : ((2 * m ^ 8 : ℕ) : ℝ) * (17 * (m : ℝ)) - Real.sqrt (a : ℝ) * Real.log (a : ℝ) =
              (((2 * m ^ 8 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) * (17 * (m : ℝ)) +
                Real.sqrt (a : ℝ) * (17 * (m : ℝ) - Real.log (a : ℝ)) := by ring
          have heq : ((2 * m ^ 8 : ℕ) : ℝ) * (17 * (m : ℝ)) = ((34 * m ^ 9 : ℕ) : ℝ) := by
            push_cast
            ring
          linarith
        have : ((x % a : ℕ) : ℝ) < ((34 * m ^ 9 : ℕ) : ℝ) := lt_trans hx.2 hprod
        exact_mod_cast this
    have hb_mod : b ^ 1 % a = b := by rw [pow_one, Nat.mod_eq_of_lt hba]
    have hb_lo : m ^ 8 < b := by rw [← hb_mod]; exact (hwin_bounds (b ^ 1) h1).1
    have hb_hi : b < 34 * m ^ 9 := by rw [← hb_mod]; exact (hwin_bounds (b ^ 1) h1).2
    have ha_lt_b2 : a < b ^ 2 := by
      have hsb : Real.sqrt (a : ℝ) < (b : ℝ) := by
        have h1' := h1.1
        rw [hb_mod] at h1'
        exact h1'
      have : (a : ℝ) < (b : ℝ) ^ 2 := by nlinarith
      exact_mod_cast this
    let r₂ : ℕ := b ^ 2 % a
    let q₂ : ℕ := b ^ 2 / a
    have hr₂_hi : r₂ < 34 * m ^ 9 := (hwin_bounds (b ^ 2) h2).2
    have hdiv2 : a * q₂ + r₂ = b ^ 2 := Nat.div_add_mod (b ^ 2) a
    have hq₂_pos : 1 ≤ q₂ := by
      have hr₂_lt_a : r₂ < a := Nat.mod_lt (b ^ 2) (by omega)
      by_contra hq0
      have h0 : q₂ = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hq0)
      rw [h0, mul_zero, zero_add] at hdiv2
      omega
    have hq₂_hi : q₂ < 1156 * m ^ 2 := by
      have hm16_lt : q₂ * m ^ 16 < (1156 * m ^ 2) * m ^ 16 := by
        calc q₂ * m ^ 16 ≤ q₂ * a := Nat.mul_le_mul_left q₂ (le_of_lt ha_lo)
          _ = a * q₂ := Nat.mul_comm q₂ a
          _ ≤ b ^ 2 := by omega
          _ < (34 * m ^ 9) ^ 2 := by rw [sq, sq]; exact Nat.mul_lt_mul'' hb_hi hb_hi
          _ = (1156 * m ^ 2) * m ^ 16 := by ring
      exact Nat.lt_of_mul_lt_mul_right hm16_lt
    let r₃ : ℕ := b ^ 3 % a
    let q₃ : ℕ := (b * r₂) / a
    have hr₃_hi : r₃ < 34 * m ^ 9 := (hwin_bounds (b ^ 3) h3).2
    have hmod3 : (b * r₂) % a = r₃ := by
      dsimp only [r₂, r₃]
      rw [show b ^ 3 = b * b ^ 2 by ring, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hdiv3 : a * q₃ + r₃ = b * r₂ := by
      rw [← hmod3]
      exact Nat.div_add_mod (b * r₂) a
    have hq₃_hi : q₃ < 1156 * m ^ 2 := by
      have hm16_lt : q₃ * m ^ 16 < (1156 * m ^ 2) * m ^ 16 := by
        calc q₃ * m ^ 16 ≤ q₃ * a := Nat.mul_le_mul_left q₃ (le_of_lt ha_lo)
          _ = a * q₃ := Nat.mul_comm q₃ a
          _ ≤ b * r₂ := by omega
          _ < (34 * m ^ 9) * (34 * m ^ 9) := Nat.mul_lt_mul'' hb_hi hr₂_hi
          _ = (1156 * m ^ 2) * m ^ 16 := by ring
      exact Nat.lt_of_mul_lt_mul_right hm16_lt
    let D : ℕ := b * q₂ + q₃
    have hD_lo : m ^ 8 < D := by
      have hbq : b ≤ b * q₂ := by
        calc b = b * 1 := (Nat.mul_one b).symm
          _ ≤ b * q₂ := Nat.mul_le_mul_left b hq₂_pos
      exact lt_of_lt_of_le hb_lo (le_trans hbq (Nat.le_add_right _ _))
    have hD_pos : 0 < D := by omega
    have hb3 : b ^ 3 = D * a + r₃ := by
      dsimp only [D]
      calc b ^ 3 = b * b ^ 2 := by ring
        _ = b * (a * q₂ + r₂) := by rw [hdiv2]
        _ = b * q₂ * a + b * r₂ := by ring
        _ = b * q₂ * a + (a * q₃ + r₃) := by rw [hdiv3]
        _ = (b * q₂ + q₃) * a + r₃ := by ring
    let t : ℕ := r₃ / D
    have ht_hi : t < 34 * m := by
      have : r₃ < D * (34 * m) := by
        calc r₃ < 34 * m ^ 9 := hr₃_hi
          _ = m ^ 8 * (34 * m) := by ring
          _ ≤ D * (34 * m) := Nat.mul_le_mul_right _ (le_of_lt hD_lo)
      exact Nat.div_lt_of_lt_mul this
    have hphi : Φ (b, q₂, q₃, t) = a := by
      dsimp only [Φ]
      change b ^ 3 / D - t = a
      have hrt : D * t + r₃ % D = r₃ := Nat.div_add_mod r₃ D
      have hu_lt : r₃ % D < D := Nat.mod_lt r₃ hD_pos
      have hb3' : b ^ 3 = r₃ % D + D * (a + t) := by
        calc b ^ 3 = D * a + r₃ := hb3
          _ = D * a + (D * t + r₃ % D) := by rw [hrt]
          _ = r₃ % D + D * (a + t) := by ring
      rw [hb3', Nat.add_mul_div_left _ _ hD_pos, Nat.div_eq_of_lt hu_lt, zero_add]
      omega
    rw [Finset.mem_image]
    refine ⟨(b, q₂, q₃, t), ?_, hphi⟩
    dsimp only [S]
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hb_hi, hq₂_hi, hq₃_hi, ht_hi⟩
  have hcard1 : (Finset.Ioc M (2 * M)).card = m ^ 16 := by
    rw [Nat.card_Ioc]
    dsimp only [M]
    omega
  have hcard3 : S.card = 1544804416 * m ^ 14 := by
    dsimp only [S]
    simp only [Finset.card_product, Finset.card_range]
    ring
  have hcard_le : m ^ 16 ≤ 1544804416 * m ^ 14 := by
    calc m ^ 16 = (Finset.Ioc M (2 * M)).card := hcard1.symm
      _ ≤ (S.image Φ).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ = 1544804416 * m ^ 14 := hcard3
  have hgt : 1544804416 * m ^ 14 < m ^ 16 := by
    have hm2 : 1544804416 < m ^ 2 := by nlinarith
    have hm14 : 0 < m ^ 14 := pow_pos (by omega) 14
    calc 1544804416 * m ^ 14 < m ^ 2 * m ^ 14 := Nat.mul_lt_mul_of_pos_right hm2 hm14
      _ = m ^ 16 := by ring
  omega
