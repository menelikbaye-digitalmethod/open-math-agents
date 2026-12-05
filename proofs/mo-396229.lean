import OMAStatements.S_mo_396229

open Set MeasureTheory Filter
open scoped ENNReal BigOperators Nat

namespace OMA.S_mo_396229

-- Each nontrivial affine integer relation excludes a single point.
lemma ae_avoid_integer_relations (a : ℝ) :
    ∀ᵐ x : ℝ, ∀ u v z : ℤ, u ≠ 0 → (u : ℝ) * x + (v : ℝ) * a ≠ z := by
  simp only [ae_all_iff]
  intro u v z hu
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  rw [ae_iff]
  refine measure_mono_null (t := {((z : ℝ) - (v : ℝ) * a) / (u : ℝ)}) ?_ Real.volume_singleton
  intro x hx
  have hx' : (u : ℝ) * x + (v : ℝ) * a = z := not_ne_iff.mp hx
  exact Set.mem_singleton_iff.mpr ((eq_div_iff hu').2 (by linarith))

lemma exists_good_coordinates {a : ℝ} (ha : Irrational a) :
    ∃ x : ℝ, Independent (![x, x + a] : Fin 2 → ℝ) ∧
      (∀ i : Fin 2, Irrational ((![x, x + a] : Fin 2 → ℝ) i)) ∧
      (∀ i : Fin 2, ∀ p > (2 : ℝ), ¬LiouvilleWith p ((![x, x + a] : Fin 2 → ℝ) i)) := by
  have hshift : ∀ᵐ x : ℝ, ∀ p > (2 : ℝ), ¬LiouvilleWith p (x + a) :=
    (measurePreserving_add_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae ae_not_liouvilleWith
  obtain ⟨x, hrel, hx, hxa⟩ :=
    ((ae_avoid_integer_relations a).and (ae_not_liouvilleWith.and hshift)).exists
  refine ⟨x, ?_, ?_, ?_⟩
  · intro k z hk
    rw [Fin.sum_univ_two] at hk
    change (k 0 : ℝ) * x + (k 1 : ℝ) * (x + a) = z at hk
    have hs : k 0 + k 1 = 0 := by
      by_contra hs
      apply hrel (k 0 + k 1) (k 1) z hs
      push_cast
      linarith
    have hs' : (k 0 : ℝ) + (k 1 : ℝ) = 0 := by exact_mod_cast hs
    have h1 : k 1 = 0 := by
      by_contra h1
      have h1' : (k 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      apply (irrational_iff_ne_rational a).1 ha z (k 1) h1
      apply (eq_div_iff h1').2
      nlinarith [congrArg (fun y : ℝ => y * x) hs']
    intro i
    fin_cases i
    · change k 0 = 0
      omega
    · exact h1
  · intro i
    fin_cases i
    · change Irrational x
      apply (irrational_iff_ne_rational x).2
      intro z q hq heq
      apply hrel q 0 z hq
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      simpa [mul_comm] using (eq_div_iff hq').1 heq
    · change Irrational (x + a)
      apply (irrational_iff_ne_rational (x + a)).2
      intro z q hq heq
      apply hrel q q z hq
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      linarith [(eq_div_iff hq').1 heq]
  · intro i
    fin_cases i
    · exact hx
    · exact hxa

lemma half_integer_separation (z : ℤ) : (1 / 2 : ℝ) ≤ |(z : ℝ) + 1 / 2| := by
  rcases (show z ≤ -1 ∨ 0 ≤ z by omega) with hz | hz
  · have h : (z : ℝ) ≤ -1 := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]
    linarith

-- Multiplying the difference of the hitting errors by an odd denominator
-- would put a half-integer within less than half a unit of zero.
lemma no_fast_hit {a x C : ℝ} (hC : 0 < C) {p q m : ℕ}
    (hq : 1 < (q : ℝ)) (hodd : Odd q) (hlarge : 4 * C * (8 : ℝ)^9 < q)
    (happrox : |(q : ℝ) * a - p| ≤ 1 / (q : ℝ)^10)
    (hm : (m : ℝ) ≤ C * (8 * (q : ℝ))^9) :
    ¬ Hit (![x, x + a] : Fin 2 → ℝ) ![0, 1 / 2] (1 / (8 * (q : ℝ))) m := by
  intro hh
  obtain ⟨z₀, hz₀⟩ := hh 0
  obtain ⟨z₁, hz₁⟩ := hh 1
  change |(m : ℝ) * x - 0 - z₀| ≤ 1 / (8 * (q : ℝ)) at hz₀
  change |(m : ℝ) * (x + a) - 1 / 2 - z₁| ≤ 1 / (8 * (q : ℝ)) at hz₁
  have horbit : |(m : ℝ) * a - 1 / 2 - ((z₁ - z₀ : ℤ) : ℝ)| ≤ 2 * (1 / (8 * (q : ℝ))) := by
    push_cast
    rw [show (m : ℝ) * a - 1 / 2 - ((z₁ : ℝ) - z₀) =
      ((m : ℝ) * (x + a) - 1 / 2 - z₁) - ((m : ℝ) * x - 0 - z₀) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hscaled :
      |(q : ℝ) * ((m : ℝ) * a - 1 / 2 - ((z₁ - z₀ : ℤ) : ℝ))| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < (q : ℝ))]
    calc
      _ ≤ (q : ℝ) * (2 * (1 / (8 * (q : ℝ)))) := by gcongr
      _ = 1 / 4 := by
        field_simp
        norm_num
  have hnear : |(m : ℝ) * ((q : ℝ) * a - p)| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    calc
      _ ≤ C * (8 * (q : ℝ))^9 * (1 / (q : ℝ)^10) :=
        mul_le_mul hm happrox (abs_nonneg _) (by positivity)
      _ < 1 / 4 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity), mul_pow]
        have h := mul_lt_mul_of_pos_right hlarge (show 0 < (q : ℝ)^9 by positivity)
        rw [show (q : ℝ)^10 = (q : ℝ)^9 * q by ring]
        linarith only [h]
  obtain ⟨t, ht⟩ := hodd
  have ht' : (q : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
  let z : ℤ := (q : ℤ) * (z₁ - z₀) - (m : ℤ) * p + t
  have heq : (z : ℝ) + 1 / 2 =
      (m : ℝ) * ((q : ℝ) * a - p) -
        (q : ℝ) * ((m : ℝ) * a - 1 / 2 - ((z₁ - z₀ : ℤ) : ℝ)) := by
    dsimp [z]
    push_cast
    linear_combination -ht' / 2
  have hupper := abs_sub ((m : ℝ) * ((q : ℝ) * a - p))
    ((q : ℝ) * ((m : ℝ) * a - 1 / 2 - ((z₁ - z₀ : ℤ) : ℝ)))
  rw [← heq] at hupper
  linarith [half_integer_separation z]

lemma odd_approximation (K : ℝ) :
    ∃ p q : ℕ, 1 < (q : ℝ) ∧ K < q ∧ Odd q ∧
      |(q : ℝ) * liouvilleNumber 3 - p| ≤ 1 / (q : ℝ)^10 := by
  obtain ⟨n, hn⟩ := exists_nat_gt K
  let j := n + 11
  let q : ℕ := 3 ^ (Nat.factorial j)
  have hj : 11 ≤ j := by dsimp [j]; omega
  have hqn : n < q := calc
    n ≤ j := by dsimp [j]; omega
    _ ≤ (Nat.factorial j) := Nat.self_le_factorial _
    _ < q := Nat.lt_pow_self (by norm_num)
  have hq : 1 < (q : ℝ) := by
    have : 1 < q := one_lt_pow₀ (by norm_num) (Nat.factorial_ne_zero j)
    exact_mod_cast this
  obtain ⟨p, hp⟩ := LiouvilleNumber.partialSum_eq_rat (m := 3) (by norm_num) j
  change LiouvilleNumber.partialSum 3 j = (p : ℝ) / q at hp
  have hrem : (q : ℝ) * liouvilleNumber 3 - p = q * LiouvilleNumber.remainder 3 j := by
    rw [← LiouvilleNumber.partialSum_add_remainder (by norm_num : (1 : ℝ) < 3) j, hp]
    field_simp
    <;> ring
  refine ⟨p, q, hq, hn.trans (by exact_mod_cast hqn), Odd.pow (by decide : Odd (3 : ℕ)), ?_⟩
  rw [hrem, abs_of_pos (mul_pos (by linarith) (LiouvilleNumber.remainder_pos (by norm_num) j))]
  have hr := LiouvilleNumber.remainder_lt j (by norm_num : (2 : ℝ) ≤ 3)
  have hcast : (q : ℝ) = (3 : ℝ) ^ Nat.factorial j := by simp [q]
  rw [← hcast] at hr
  calc
    _ ≤ (q : ℝ) * (1 / (q : ℝ)^j) := by gcongr
    _ ≤ (q : ℝ) * (1 / (q : ℝ)^11) := by
      gcongr
      exact hq.le
    _ = 1 / (q : ℝ)^10 := by rw [pow_succ (q : ℝ) 10]; field_simp

lemma not_deterministic : ¬ Deterministic := by
  intro h
  let a := liouvilleNumber 3
  have ha : Irrational a := (liouville_liouvilleNumber (m := 3) (by decide)).irrational
  obtain ⟨x, hind, hirr, hexp⟩ := exists_good_coordinates ha
  let α : Fin 2 → ℝ := ![x, x + a]
  let θ : Fin 2 → ℝ := ![0, 1 / 2]
  have hbdd (i : Fin 2) : BddAbove {p : ℝ | LiouvilleWith p (α i)} := by
    refine ⟨2, fun p hp => le_of_not_gt (fun hgt => hexp i p hgt hp)⟩
  have hb (i : Fin 2) : exponent (α i) ≤ 2 :=
    csSup_le ⟨1, liouvilleWith_one _⟩ (fun p hp => le_of_not_gt (fun hgt => hexp i p hgt hp))
  have hl (i : Fin 2) : 1 ≤ exponent (α i) :=
    le_csSup (hbdd i) (liouvilleWith_one _)
  have hp : (∏ i, (1 + exponent (α i))) - 1 + 1 ≤ (9 : ℝ) := by
    rw [sub_add_cancel, Fin.prod_univ_two]
    calc
      _ ≤ (3 : ℝ) * 3 :=
        mul_le_mul (by linarith [hb 0]) (by linarith [hb 1]) (by linarith [hl 1]) (by norm_num)
      _ = 9 := by norm_num
  obtain ⟨C, hC, d, hd, hbound⟩ :=
    h 2 (by omega) α θ hind (fun i => ⟨hirr i, hbdd i⟩) 1 (by norm_num)
  obtain ⟨p, q, hq, hK, hodd, happrox⟩ :=
    odd_approximation (max (1 / (8 * d)) (4 * C * (8 : ℝ)^9))
  have hlarge : 4 * C * (8 : ℝ)^9 < q := (le_max_right _ _).trans_lt hK
  let δ : ℝ := 1 / (8 * (q : ℝ))
  have hqpos : 0 < (q : ℝ) := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδd : δ < d := by
    have hqd : 1 / (8 * d) < (q : ℝ) := (le_max_left _ _).trans_lt hK
    have hh := (div_lt_iff₀ (show 0 < 8 * d by positivity)).mp hqd
    exact (div_lt_iff₀ (show 0 < 8 * (q : ℝ) by positivity)).mpr (by linarith only [hh])
  obtain ⟨m, hhit, hm⟩ := hbound δ hδ hδd
  have hbase : 1 / δ = 8 * (q : ℝ) := by simp [δ, one_div]
  rw [hbase] at hm
  have hpower : (8 * (q : ℝ)) ^ ((∏ i, (1 + exponent (α i))) - 1 + 1) ≤
      (8 * (q : ℝ)) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact_mod_cast hp
  exact no_fast_hit hC hq hodd hlarge happrox
    (hm.trans (mul_le_mul_of_nonneg_left hpower hC.le)) hhit

-- Slow rotations and targets a quarter to half a turn away give a rectangle
-- of surviving pairs whose volume is a constant times the reciprocal of k + 1.
lemma survival_lower (δ : ℝ) (hδ : δ < 1 / 8) (k : ℕ) :
    ENNReal.ofReal (1 / (32 * ((k : ℝ) + 1))) ≤ volume (survival 1 δ k) := by
  let a : unitInterval := ⟨1 / (8 * ((k : ℝ) + 1)), by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < 8 * ((k : ℝ) + 1))).2
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith⟩
  let b : unitInterval := ⟨1 / 4, by norm_num [unitInterval]⟩
  let c : unitInterval := ⟨1 / 2, by norm_num [unitInterval]⟩
  let A : Set (Angles 1) := univ.pi (fun _ => Icc 0 a)
  let B : Set (Angles 1) := univ.pi (fun _ => Icc b c)
  have hsub : A ×ˢ B ⊆ survival 1 δ k := by
    rintro ⟨α, θ⟩ ⟨hα, hθ⟩ m hm hh
    have ha := (hα (0 : Fin 1) (mem_univ _)).2
    have hb := hθ (0 : Fin 1) (mem_univ _)
    change (α 0 : ℝ) ≤ 1 / (8 * ((k : ℝ) + 1)) at ha
    change (1 / 4 : ℝ) ≤ θ 0 ∧ (θ 0 : ℝ) ≤ 1 / 2 at hb
    have hnonneg : 0 ≤ (m : ℝ) * (α 0 : ℝ) := mul_nonneg (Nat.cast_nonneg _) (α 0).2.1
    have hsmall : (m : ℝ) * (α 0 : ℝ) ≤ 1 / 8 := by
      have hm' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_left ha (show 0 ≤ (m : ℝ) by positivity)
      rw [mul_one_div] at hmul
      refine hmul.trans ((div_le_iff₀ (by positivity)).2 ?_)
      linarith
    obtain ⟨z, hz⟩ := hh 0
    rcases (show z ≤ -1 ∨ 0 ≤ z by omega) with hn | hp
    · have hn' : (z : ℝ) ≤ -1 := by exact_mod_cast hn
      linarith [(abs_le.mp hz).2, hb.2]
    · have hp' : 0 ≤ (z : ℝ) := by exact_mod_cast hp
      linarith [(abs_le.mp hz).1, hb.1]
  apply le_trans _ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  change _ ≤ Measure.pi (fun _ : Fin 1 => volume) (univ.pi (fun _ => Icc 0 a)) *
    Measure.pi (fun _ : Fin 1 => volume) (univ.pi (fun _ => Icc b c))
  rw [Measure.pi_pi, Measure.pi_pi]
  simp only [Fin.prod_univ_one, unitInterval.volume_Icc]
  rw [← ENNReal.ofReal_mul (show 0 ≤ (a : ℝ) - (0 : unitInterval) by
    change 0 ≤ 1 / (8 * ((k : ℝ) + 1)) - 0
    rw [sub_zero]
    positivity)]
  apply le_of_eq
  congr 1
  change 1 / (32 * ((k : ℝ) + 1)) = (1 / (8 * ((k : ℝ) + 1)) - 0) * (1 / 2 - 1 / 4)
  field_simp
  <;> ring

lemma expectation_one_top (δ : ℝ) (hδ : δ < 1 / 8) : expectation 1 δ = ⊤ := by
  by_contra hfin
  have hsum : (∑' k : ℕ, ENNReal.ofReal (1 / (32 * ((k : ℝ) + 1)))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum (survival_lower δ hδ))
  have hs := ENNReal.summable_toReal hsum
  have hnonneg (k : ℕ) : 0 ≤ (1 : ℝ) / (32 * ((k : ℝ) + 1)) := by positivity
  simp only [ENNReal.toReal_ofReal (hnonneg _)] at hs
  have hs' := hs.mul_left (32 : ℝ)
  have HH : (fun k : ℕ => (32 : ℝ) * (1 / (32 * ((k : ℝ) + 1)))) =
      fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) := by
    funext k
    push_cast
    have hk : 0 < (k : ℝ) + 1 := by positivity
    field_simp
  rw [HH] at hs'
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 hs')

lemma not_averaged : ¬ Averaged := by
  intro h
  obtain ⟨c, hc, C, hC, d, hd, hb⟩ := h 1 (by omega)
  let δ := min (d / 2) (1 / 16)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδd : δ < d := (min_le_left _ _).trans_lt (by linarith)
  have hδ8 : δ < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hu := (hb δ hδ hδd).2
  rw [expectation_one_top δ hδ8] at hu
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hu)

end OMA.S_mo_396229

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396229.main) := by
  exact fun h => h.elim OMA.S_mo_396229.not_deterministic OMA.S_mo_396229.not_averaged
