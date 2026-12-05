import OMAStatements.S_oeis_a197171

open OMA.S_oeis_a197171

private theorem smallTrace {t : ℤ} {b : ℚ} (hp : 0 < t) (ht : t < 10)
    (h : unitNorm 6 t b) : t = 2 ∧ b = 0 := by
  rcases h with h | h
  · have hs : IsSquare (((t : ℚ)^2 - 4) / 24) := ⟨b, by norm_num at h; nlinarith⟩
    suffices t = 2 ∧ b^2 = 0 by simpa using this
    interval_cases t <;> norm_num at hs
    refine ⟨rfl, ?_⟩
    norm_num at h
    nlinarith
  · have hs : IsSquare (((t : ℚ)^2 + 4) / 24) := ⟨b, by norm_num at h; nlinarith⟩
    interval_cases t <;> norm_num at hs

private theorem fundamentalSix : fundamental 6 10 2 := by
  let v := 5 + 2 * Real.sqrt 6
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hn := Real.sqrt_nonneg 6
  have hv : 9 < v := by dsimp [v]; nlinarith
  have hpoly : v^2 - 10*v + 1 = 0 := by dsimp [v]; nlinarith
  have hval : value 6 10 2 = v := by norm_num [value, v]
  refine ⟨Or.inl (by norm_num), by rw [hval]; linarith, ?_⟩
  intro t b hnorm hu
  rw [hval]
  let u := value 6 t b
  change 1 < u at hu
  change v ≤ u
  by_contra! hlt
  have hcalc : 4*(u^2 - (t : ℝ)*u) = 24*(b : ℝ)^2 - (t : ℝ)^2 := by
    dsimp [u, value]
    linear_combination 4 * (b : ℝ)^2 * hs
  have he : u^2 - (t : ℝ)*u = -1 ∨ u^2 - (t : ℝ)*u = 1 := by
    rcases hnorm with h | h
    · left
      have h' : (t : ℝ)^2 - 4 * 6 * (b : ℝ)^2 = 4 := by exact_mod_cast h
      linarith
    · right
      have h' : (t : ℝ)^2 - 4 * 6 * (b : ℝ)^2 = -4 := by exact_mod_cast h
      linarith
  have htpos : 0 < t := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (show (t : ℝ) ≤ 0 by exact_mod_cast h)
      (show 0 ≤ u by linarith)
    rcases he with h | h <;> nlinarith [sq_pos_of_pos (show 0 < u-1 by linarith)]
  have htlt : t < 10 := by
    by_contra! h
    have hten : (10 : ℝ) ≤ t := by exact_mod_cast h
    have hh := mul_nonneg (sub_nonneg.mpr hten) (show 0 ≤ u by linarith)
    have hprod := mul_pos (sub_pos.mpr hlt) (show 0 < u - (10-v) by linarith)
    rcases he with h | h <;> nlinarith
  obtain ⟨rfl, rfl⟩ := smallTrace htpos htlt hnorm
  norm_num [u, value] at hu

private theorem normScale (s : ℕ) (t : ℤ) (b : ℚ) :
    unitNorm (6*s^2) t b ↔ unitNorm 6 t (b*s) := by
  unfold unitNorm
  push_cast
  ring_nf

private theorem valueScale (s : ℕ) (t : ℤ) (b : ℚ) :
    value (6*s^2) t b = value 6 t (b*s) := by
  unfold value
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ s)]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a197171.main := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let s := 2*n + 1
  have hpos : 0 < s := by dsimp [s]; omega
  have hq : (s : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hcancel : (2 / (s : ℚ)) * s = 2 := div_mul_cancel₀ _ hq
  refine ⟨6*s^2, ⟨by positivity, ?_, 10, 2/(s : ℚ), ?_, ?_⟩, ?_⟩
  · rintro ⟨r, hr⟩
    have hrq : 6 * (s : ℚ)^2 = (r : ℚ)*r := by exact_mod_cast hr
    have hsix : IsSquare (6 : ℚ) := ⟨(r : ℚ)/s, by field_simp; nlinarith⟩
    norm_num at hsix
  · obtain ⟨hunit, hlarge, hleast⟩ := fundamentalSix
    refine ⟨(normScale _ _ _).2 (by rwa [hcancel]), ?_, ?_⟩
    · rwa [valueScale, hcancel]
    · intro t b hb hu
      rw [valueScale, hcancel, valueScale]
      exact hleast _ _ ((normScale _ _ _).1 hb) (by rwa [← valueScale])
  · have hc : Nat.Coprime 2 s := Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [s]; omega)
    have hnum : (2 / (s : ℚ)).num = 2 := by
      simpa using Rat.num_div_eq_of_coprime (a := (2 : ℤ)) (b := (s : ℤ))
        (by exact_mod_cast hpos) (by simpa using hc)
    rw [hnum]
    change (6 * s^2).gcd 2 = 2
    exact Nat.gcd_eq_right (dvd_mul_of_dvd_left (by decide) _)
  · dsimp [s]
    nlinarith
