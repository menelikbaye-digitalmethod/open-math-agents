import OMAStatements.S_oeis_a249861

namespace OMA.S_oeis_a249861

/-- The coefficient of the seed at index n + 1 after scaling by 2^n. -/
private def slope (m : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => m
  | n + 2 => m * (slope m (n + 1) + 2 * slope m n)

private theorem slope_odd {m : ℤ} (hm : Odd m) (n : ℕ) : Odd (slope m n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [slope]
  | one => exact hm
  | more n _ ih =>
    rw [slope.eq_3]
    exact hm.mul (ih.add_even (even_two_mul _))

private theorem term_sub (j m k l : ℤ) (n : ℕ) :
    B j m k (n + 1) - B j m l (n + 1) =
      (slope m n : ℚ) * ((k : ℚ) - (l : ℚ)) / 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [B, slope]
  | one =>
    simp [B, slope]
    ring
  | more n ih₀ ih₁ =>
    rw [B.eq_3 j m k (n + 1), B.eq_3 j m l (n + 1), slope.eq_3]
    calc
      _ = (m : ℚ) *
          ((B j m k (n + 2) - B j m l (n + 2)) +
            (B j m k (n + 1) - B j m l (n + 1))) / 2 := by ring
      _ = _ := by
        rw [ih₁, ih₀]
        push_cast
        simp only [pow_succ]
        field_simp

private theorem integral_of_dvd_shift {j m k l : ℤ} {n : ℕ}
    (hd : (2 : ℤ) ^ n ∣ k - l) (hl : Integral (B j m l (n + 1))) :
    Integral (B j m k (n + 1)) := by
  obtain ⟨q, hq⟩ := hd
  obtain ⟨z, hz⟩ := hl
  have hq' : (k : ℚ) - (l : ℚ) = (2 : ℚ) ^ n * (q : ℚ) := by exact_mod_cast hq
  have hdiff : B j m k (n + 1) - B j m l (n + 1) =
      ((slope m n * q : ℤ) : ℚ) := by
    rw [term_sub, hq']
    push_cast
    field_simp
  refine ⟨z + slope m n * q, ?_⟩
  calc
    B j m k (n + 1) = B j m l (n + 1) + (B j m k (n + 1) - B j m l (n + 1)) := by ring
    _ = _ := by rw [hdiff, hz, Int.cast_add]

private theorem dvd_shift_of_integral {j m k l : ℤ} {n : ℕ} (hm : Odd m)
    (hk : Integral (B j m k (n + 1))) (hl : Integral (B j m l (n + 1))) :
    (2 : ℤ) ^ n ∣ k - l := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hl
  have hcop : IsCoprime ((2 : ℤ) ^ n) (slope m n) :=
    (Int.isCoprime_two_left.mpr (slope_odd hm n)).pow_left
  apply hcop.dvd_of_dvd_mul_left
  refine ⟨a - b, ?_⟩
  have h : (slope m n : ℚ) * ((k : ℚ) - (l : ℚ)) =
      ((a - b : ℤ) : ℚ) * 2 ^ n := by
    apply (div_eq_iff (by positivity : (2 : ℚ) ^ n ≠ 0)).mp
    rw [← term_sub, ha, hb]
    simp only [Int.cast_sub]
  have hint : slope m n * (k - l) = (a - b) * 2 ^ n := by exact_mod_cast h
  exact hint.trans (mul_comm _ _)

private theorem prefix_one (j m k : ℤ) : IntegralPrefix j m k 1 := by
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨j, rfl⟩
  · exact ⟨k, rfl⟩

private theorem prefix_mono {j m k : ℤ} {a b : ℕ}
    (hab : a ≤ b) (hb : IntegralPrefix j m k b) : IntegralPrefix j m k a :=
  fun i hi => hb i (hi.trans hab)

private theorem prefix_succ {j m k : ℤ} {n : ℕ}
    (hp : IntegralPrefix j m k n) (ht : Integral (B j m k (n + 1))) :
    IntegralPrefix j m k (n + 1) := by
  intro i hi
  by_cases h : i ≤ n
  · exact hp i h
  · rwa [show i = n + 1 by omega]

private theorem prefix_shift {j m k : ℤ} {n : ℕ} (hp : IntegralPrefix j m k (n + 1)) :
    IntegralPrefix j m (k + 2 ^ n) (n + 1) := by
  intro i hi
  cases i with
  | zero => exact ⟨j, rfl⟩
  | succ i =>
    apply integral_of_dvd_shift (l := k)
    · rw [add_sub_cancel_left]
      exact pow_dvd_pow (2 : ℤ) (by omega)
    · exact hp (i + 1) hi

/-- At the first failed term the denominator is exactly two. -/
private theorem first_failed_term {j m r : ℤ} {n : ℕ}
    (hp : IntegralPrefix j m r (n + 1)) (hf : ¬ IntegralPrefix j m r (n + 2)) :
    ∃ a : ℤ, B j m r (n + 2) = (a : ℚ) / 2 ∧ Odd a := by
  obtain ⟨x, hx⟩ := hp (n + 1) le_rfl
  obtain ⟨y, hy⟩ := hp n (by omega)
  have h : B j m r (n + 2) = ((m * (x + y) : ℤ) : ℚ) / 2 := by
    rw [B.eq_3, hx, hy]
    simp only [Int.cast_mul, Int.cast_add]
  refine ⟨m * (x + y), h, Int.not_even_iff_odd.mp ?_⟩
  rintro ⟨z, hz⟩
  apply hf (prefix_succ hp ⟨z, ?_⟩)
  rw [h, hz]
  push_cast
  ring

private theorem not_integral_of_odd_numerator {a : ℤ} (ha : Odd a) (d : ℕ) :
    ¬ Integral ((a : ℚ) / 2 ^ (d + 1)) := by
  rintro ⟨z, hz⟩
  have h := (div_eq_iff (by positivity : (2 : ℚ) ^ (d + 1) ≠ 0)).mp hz
  have hint : a = z * 2 ^ (d + 1) := by exact_mod_cast h
  apply (Int.not_even_iff_odd.mpr ha)
  rw [hint, pow_succ, ← mul_assoc]
  exact (even_two : Even (2 : ℤ)).mul_left _

/-- Each step after the first failure doubles the reduced denominator. -/
private theorem later_nonintegral {j m r a : ℤ} {N : ℕ} (hm : Odd m)
    (hN : Integral (B j m r N)) (ha : Odd a)
    (hFirst : B j m r (N + 1) = (a : ℚ) / 2) :
    ∀ i > N, ¬ Integral (B j m r i) := by
  have hlevels (d : ℕ) : ∃ x y : ℤ, B j m r (N + d) = (x : ℚ) / 2 ^ d ∧
      B j m r (N + d + 1) = (y : ℚ) / 2 ^ (d + 1) ∧ Odd y := by
    induction d with
    | zero =>
      obtain ⟨x, hx⟩ := hN
      exact ⟨x, a, by simpa using hx, by simpa using hFirst, ha⟩
    | succ d ih =>
      obtain ⟨x, y, hx, hy, hoy⟩ := ih
      refine ⟨y, m * (y + 2 * x), hy, ?_, hm.mul (hoy.add_even (even_two_mul _))⟩
      change B j m r (N + d + 2) = _
      rw [B.eq_3 j m r (N + d), hy, hx]
      push_cast
      simp only [pow_succ]
      field_simp
  intro i hi
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = N + d + 1 := ⟨i - N - 1, by omega⟩
  obtain ⟨_, y, _, hy, hoy⟩ := hlevels d
  rw [hy]
  exact not_integral_of_odd_numerator hoy d

/-- Shifting by 2^n lifts a first failure at n + 2 to an integral term. -/
private theorem lift_prefix {j m r a : ℤ} {n : ℕ} (hm : Odd m)
    (hp : IntegralPrefix j m r (n + 1))
    (ha : B j m r (n + 2) = (a : ℚ) / 2) (hoa : Odd a) :
    IntegralPrefix j m (r + 2 ^ n) (n + 2) := by
  apply prefix_succ (prefix_shift hp)
  have hseed : ((r + 2 ^ n : ℤ) : ℚ) - (r : ℚ) = 2 ^ n := by
    push_cast
    ring
  have hdiff : B j m (r + 2 ^ n) (n + 2) - B j m r (n + 2) =
      (slope m (n + 1) : ℚ) / 2 := by
    rw [term_sub j m (r + 2 ^ n) r (n + 1), hseed, pow_succ]
    field_simp
  obtain ⟨z, hz⟩ := hoa.add_odd (slope_odd hm (n + 1))
  have hz' : (a : ℚ) + (slope m (n + 1) : ℚ) = (z : ℚ) + (z : ℚ) := by
    exact_mod_cast hz
  exact ⟨z, by linarith only [ha, hdiff, hz']⟩

private theorem rule_two {j m r s : ℤ} (hm : Odd m) (hrs : ConsecutiveRecords j m r s) :
    ∃ N : ℕ, LastIntegralIndex j m r N ∧ s = r + 2 ^ (N - 1) := by
  classical
  obtain ⟨hrs, hr, hs, hgap⟩ := hrs
  obtain ⟨i, hsi, hri⟩ := hs.2 r hr.1 hrs
  have hex : ∃ i, ¬ IntegralPrefix j m r i := ⟨i, hri⟩
  let p := Nat.find hex
  have hfail : ¬ IntegralPrefix j m r p := Nat.find_spec hex
  have hp : 2 ≤ p := by
    by_contra h
    exact hfail (prefix_mono (by omega) (prefix_one j m r))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p = n + 2 := ⟨p - 2, by omega⟩
  have hpass : IntegralPrefix j m r (n + 1) := by
    by_contra h
    exact Nat.find_min hex (show n + 1 < p by omega) h
  have hfail' : ¬ IntegralPrefix j m r (n + 2) := hn ▸ hfail
  obtain ⟨a, ha, hoa⟩ := first_failed_term hpass hfail'
  let t := r + (2 : ℤ) ^ n
  have hrt : r < t := by
    dsimp [t]
    have : 0 < (2 : ℤ) ^ n := by positivity
    omega
  have htPass : IntegralPrefix j m t (n + 2) := lift_prefix hm hpass ha hoa
  have hbelow : ∀ k : ℤ, 0 < k → k < t → ¬ IntegralPrefix j m k (n + 2) := by
    intro k hk hkt hkPass
    by_cases hkr : k < r
    · obtain ⟨u, hru, hku⟩ := hr.2 k hk hkr
      have hu : u < n + 2 := by
        by_contra h
        exact hfail' (prefix_mono (by omega) hru)
      exact hku (prefix_mono (by omega) hkPass)
    · rcases eq_or_lt_of_le (le_of_not_gt hkr) with heq | hrk
      · subst k
        exact hfail' hkPass
      · have hd := dvd_shift_of_integral hm (hkPass (n + 1) (by omega))
          (hpass (n + 1) le_rfl)
        have hle := Int.le_of_dvd (sub_pos.mpr hrk) hd
        dsimp [t] at hkt
        omega
  have ht : RecordSeed j m t :=
    ⟨hr.1.trans hrt, fun k hk hkt => ⟨n + 2, htPass, hbelow k hk hkt⟩⟩
  have hsi' : IntegralPrefix j m s (n + 2) := by
    have hi : n + 2 ≤ i := by
      by_contra h
      exact hri (prefix_mono (by omega) hpass)
    exact prefix_mono hi hsi
  have hst : s = t := le_antisymm
    (le_of_not_gt fun hts => hgap t hrt hts ht)
    (le_of_not_gt fun hst => hbelow s hs.1 hst hsi')
  refine ⟨n + 1, ⟨hpass, later_nonintegral hm (hpass _ le_rfl) hoa ha⟩, ?_⟩
  simpa only [Nat.add_sub_cancel] using hst

end OMA.S_oeis_a249861

open OMA.S_oeis_a249861 in
theorem OMA.solution : type_of% @OMA.S_oeis_a249861.main := by
  intro j m _ _ hm
  constructor
  · intro k n _ hk
    apply integral_of_dvd_shift (l := k) _ hk
    simp only [add_sub_cancel_left, dvd_refl]
  · intro r s hrs
    exact rule_two hm hrs
