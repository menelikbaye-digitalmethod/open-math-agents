import FormalConjectures.ErdosProblems.«929»

/-! Shorter proof of `Erdos929.erdos_929.variants.trivial_upper`, combining ideas from the
earlier versions (git authors Vestige, Witek-ops and SulkBash). The set is periodic modulo
`2 * (k + 1)!` and contains `1`, so it has positive density: the counting error
`count p n - n * c` is periodic, hence bounded. -/

open Filter Erdos929 Nat in
theorem OMA.solution : type_of% @Erdos929.erdos_929.variants.trivial_upper := fun k => by
  classical
  apply S_le
  set D := 2 * (k + 1)!
  set p := AllHaveSmallPrimeFactor (k + 1) k
  have hD : 2 ≤ D := by have := factorial_pos (k + 1); omega
  have per (n) : p (D + n) = p n := propext <| forall₂_congr fun i _ => exists_congr fun q =>
    and_congr_right fun hq => and_congr_right fun h => by
      rw [add_assoc, Nat.dvd_add_right ((dvd_factorial hq.pos h).mul_left 2)]
  have h1 : p 1 := fun i hi => by
    have := Finset.mem_Icc.1 hi
    exact ⟨_, minFac_prime (by omega), (minFac_le (by omega)).trans (by omega), minFac_dvd _⟩
  set c := (count p D : ℝ) / D
  have hDc : (D : ℝ) * c = count p D := mul_div_cancel₀ _ (by positivity)
  have hc0 : 0 < c := div_pos (cast_pos.2 <| zero_lt_of_lt <|
    (count_lt_count_succ_iff.2 h1).trans_le (count_monotone p hD)) (by positivity)
  clear_value c
  set e := fun n : ℕ => (count p n : ℝ) - n * c
  have he : Function.Periodic e D := fun n => by
    simp only [e, add_comm n, count_add, per]; push_cast; linear_combination -hDc
  have hb (n) : |e n| ≤ D + D * c := by
    rw [← he.map_mod_nat, abs_le]
    have h2 : (count p (n % D) : ℝ) ≤ (n % D : ℕ) := mod_cast count_le _
    have h3 : ((n % D : ℕ) : ℝ) ≤ D := mod_cast (mod_lt n (by omega)).le
    constructor <;> nlinarith [(count p (n % D)).cast_nonneg (α := ℝ), (n % D).cast_nonneg (α := ℝ)]
  refine ⟨c, hc0, ?_⟩
  rw [Set.HasDensity, ← add_zero c]
  refine (tendsto_const_nhds.add (squeeze_zero_norm (f := fun n : ℕ => e n / n)
    (fun n => by simpa [abs_div] using div_le_div_of_nonneg_right (hb n) n.cast_nonneg)
    (tendsto_const_div_atTop_nhds_zero_nat _))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
    show {m | p m} ∩ Set.Iio n = ↑((Finset.range n).filter p) by ext; simp [and_comm],
    Set.ncard_coe_finset, ← count_eq_card_filter_range]
  field_simp
  simp only [e]; ring
