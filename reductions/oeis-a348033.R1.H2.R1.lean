import OMAReductions.R_oeis_a348033_R1

/-!
# Divisor-sum bounds for the odd-square case of A348033

Credit: @JensFred

If `d = u²` and `s = v² = σ(d)` satisfy `σ(s σ(s)) = 2ds`, then all divisors
`a ∣ d` and `b ∣ s` satisfy `σ(a) σ(b)² ≤ 2ab²`. This excludes `3 ∣ v`,
`35 ∣ v`, and the simultaneous conditions `3 ∣ u` and `5 ∣ v`. The two
remaining cases have `5 ∣ v` or `5 ∤ v`; both can use the bound for any
other choices of divisors.
-/

namespace OMA.R_oeis_a348033_R1_H2_R1

open ArithmeticFunction OMA.R_oeis_a348033_R1

/-- A pair of divisors of the two squares supplies an upper bound on their divisor sums. -/
lemma divisor_sum_constraint {d s a b : ℕ} (hd : 0 < d) (hs : 1 < s)
    (hds : sigma 1 d = s) (hperfect : sigma 1 (s * sigma 1 s) = 2 * d * s)
    (ha : a ∣ d) (hb : b ∣ s) :
    sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2 := by
  let t := sigma 1 s
  have hspos : 0 < s := by omega
  have ht : 0 < t := by
    change 0 < sigma 1 s
    have h := sigma_gt_self hs
    omega
  have ha_bound : d * sigma 1 a ≤ a * s := by
    simpa only [hds] using sigma_mul_le_of_dvd ha hd
  have hb_bound : s * sigma 1 b ≤ b * t := sigma_mul_le_of_dvd hb hspos
  have ht_bound : t * t ≤ 2 * d * s := by
    have h := sigma_mul_ge_mul_sigma (a := s) (k := t) ht
    change t * t ≤ sigma 1 (s * sigma 1 s) at h
    simpa only [hperfect] using h
  have h :
      (d * s * s) * (sigma 1 a * (sigma 1 b) ^ 2) ≤
        (d * s * s) * (2 * a * b ^ 2) := by
    calc
      _ = (d * sigma 1 a) * ((s * sigma 1 b) * (s * sigma 1 b)) := by ring
      _ ≤ (a * s) * ((b * t) * (b * t)) :=
        Nat.mul_le_mul ha_bound (Nat.mul_le_mul hb_bound hb_bound)
      _ = (a * s * (b * b)) * (t * t) := by ring
      _ ≤ (a * s * (b * b)) * (2 * d * s) := Nat.mul_le_mul_left _ ht_bound
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (Nat.mul_pos hd hspos) hspos)

private lemma one_lt_square {k : ℕ} (hk : 1 < k) : 1 < k ^ 2 :=
  (show 1 < 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_left hk 2)

private lemma three_not_dvd_v {u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (h_uv : sigma 1 (u ^ 2) = v ^ 2)
    (hperfect : sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) = 2 * u ^ 2 * v ^ 2) :
    ¬ 3 ∣ v := by
  intro h
  have h9 : 9 ∣ v ^ 2 := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k ^ 2, by ring⟩
  have hin := divisor_sum_constraint (Nat.pow_pos (show 0 < u by omega))
    (one_lt_square hv) h_uv hperfect (a := 1) (b := 9) (one_dvd _) h9
  have h1 : sigma 1 1 = 1 := by simp
  have h9val : sigma 1 9 = 13 := by decide
  norm_num [h1, h9val] at hin

private lemma excludes_three_and_five {u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (h_uv : sigma 1 (u ^ 2) = v ^ 2)
    (hperfect : sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) = 2 * u ^ 2 * v ^ 2) :
    ¬ (3 ∣ u ∧ 5 ∣ v) := by
  rintro ⟨hu3, hv5⟩
  have h9 : 9 ∣ u ^ 2 := by
    obtain ⟨k, rfl⟩ := hu3
    exact ⟨k ^ 2, by ring⟩
  have h25 : 25 ∣ v ^ 2 := by
    obtain ⟨k, rfl⟩ := hv5
    exact ⟨k ^ 2, by ring⟩
  have hin := divisor_sum_constraint (Nat.pow_pos (show 0 < u by omega))
    (one_lt_square hv) h_uv hperfect h9 h25
  have h9val : sigma 1 9 = 13 := by decide
  have h25val : sigma 1 25 = 31 := by decide
  norm_num [h9val, h25val] at hin

private lemma thirty_five_not_dvd_v {u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (h_uv : sigma 1 (u ^ 2) = v ^ 2)
    (hperfect : sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) = 2 * u ^ 2 * v ^ 2) :
    ¬ 35 ∣ v := by
  intro h
  have h1225 : 1225 ∣ v ^ 2 := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k ^ 2, by ring⟩
  have hin := divisor_sum_constraint (Nat.pow_pos (show 0 < u by omega))
    (one_lt_square hv) h_uv hperfect (a := 1) (b := 1225) (one_dvd _) h1225
  have h1 : sigma 1 1 = 1 := by simp
  have h1225val : sigma 1 1225 = 1767 := by
    change sigma 1 (25 * 49) = 1767
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (by decide : Nat.Coprime 25 49)]
    decide
  norm_num [h1, h1225val] at hin

/-- The case where the second square's root is divisible by five. -/
def H1 : Prop :=
  ∀ u v : ℕ, 1 < u → Odd u → Odd v → Nat.Coprime u v →
    sigma 1 (u ^ 2) = v ^ 2 →
    ¬ Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2)) →
    5 ∣ v → ¬ 3 ∣ u → ¬ 3 ∣ v → ¬ 35 ∣ v →
    (∀ a b : ℕ, a ∣ u ^ 2 → b ∣ v ^ 2 →
      sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2) →
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) ≠ 2 * u ^ 2 * v ^ 2

/-- The case where the second square's root is not divisible by five or three. -/
def H2 : Prop :=
  ∀ u v : ℕ, 1 < u → Odd u → Odd v → Nat.Coprime u v →
    sigma 1 (u ^ 2) = v ^ 2 →
    ¬ Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2)) →
    ¬ 5 ∣ v → ¬ 3 ∣ v →
    (∀ a b : ℕ, a ∣ u ^ 2 → b ∣ v ^ 2 →
      sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2) →
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) ≠ 2 * u ^ 2 * v ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a348033_R1.H2 := by
  intro h1 h2 u v hu huo hvo huv hs hshared hperfect
  have hv : 1 < v := by
    have hu_sq := one_lt_square hu
    have hs_gt := sigma_gt_self hu_sq
    rw [hs] at hs_gt
    by_contra! h
    have hsq_gt : 1 < v ^ 2 := hu_sq.trans_le (by omega)
    exact (not_le_of_gt hsq_gt) (Nat.pow_le_pow_left h 2)
  have h3v := three_not_dvd_v hu hv hs hperfect
  have hconstraint (a b : ℕ) (ha : a ∣ u ^ 2) (hb : b ∣ v ^ 2) :
      sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2 :=
    divisor_sum_constraint (Nat.pow_pos (show 0 < u by omega))
      (one_lt_square hv) hs hperfect ha hb
  by_cases h5v : 5 ∣ v
  · have h3u : ¬ 3 ∣ u := fun hd => excludes_three_and_five hu hv hs hperfect ⟨hd, h5v⟩
    have h35v := thirty_five_not_dvd_v hu hv hs hperfect
    exact (h1 u v hu huo hvo huv hs hshared h5v h3u h3v h35v hconstraint) hperfect
  · exact (h2 u v hu huo hvo huv hs hshared h5v h3v hconstraint) hperfect

end OMA.R_oeis_a348033_R1_H2_R1
