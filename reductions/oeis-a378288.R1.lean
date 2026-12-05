import OMAStatements.S_oeis_a378288
import Mathlib

-- Reduction oeis-a378288.R1 of A378288: Array read by antidiagonals: row k consists of the positive integers j for which the concatenation of 2^k - 1 and 2^j - 1 is prime
-- Credit: @wesleyfei1
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a378288_R1

open Set OMA.S_oeis_a378288

private noncomputable def slope : ℝ := Real.log 2 / Real.log 10

private theorem logTen_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

private theorem slope_pos : 0 < slope :=
  div_pos (Real.log_pos (by norm_num)) logTen_pos

private theorem slope_irrational : Irrational slope := by
  rintro ⟨q, hq⟩
  have hqpos : 0 < q := by exact_mod_cast (hq ▸ slope_pos : 0 < (q : ℝ))
  have hqnum : 0 < q.num := Rat.num_pos.mpr hqpos
  have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hqnum.le]
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have heq : (q.den : ℝ) * Real.log 2 = (q.num.toNat : ℝ) * Real.log 10 := by
    unfold slope at hq
    rw [Rat.cast_def] at hq
    rw [hnum]
    have h := (div_eq_div_iff hden.ne' logTen_pos.ne').mp hq
    simpa [mul_comm] using h.symm
  have hpow : (2 : ℕ) ^ q.den = 10 ^ q.num.toNat := by
    rw [← Real.log_pow, ← Real.log_pow] at heq
    have hx : (2 : ℝ) ^ q.den ∈ Set.Ioi 0 := by
      change 0 < (2 : ℝ) ^ q.den
      positivity
    have hy : (10 : ℝ) ^ q.num.toNat ∈ Set.Ioi 0 := by
      change 0 < (10 : ℝ) ^ q.num.toNat
      positivity
    have hp := Real.strictMonoOn_log.injOn hx hy heq
    exact_mod_cast hp
  have hqnat : q.num.toNat ≠ 0 := by omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hqnat
  have hd : 5 ∣ (2 : ℕ) ^ q.den := by
    rw [hpow, ha, pow_succ]
    exact dvd_mul_of_dvd_right (by decide) _
  exact (by decide : ¬ 5 ∣ (2 : ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)

/-- Any positive integer period for the exponent and any positive integer period for the
number of decimal digits occur simultaneously, arbitrarily far along the row. -/
theorem exists_digit_period (M N B : ℕ) (hM : 0 < M) (hN : 0 < N) :
    ∃ t : ℕ, B ≤ t ∧ N ∣ (Nat.digits 10 (2 ^ (1 + M * t) - 1)).length := by
  let α := (M : ℝ) * slope
  let b := ((1 + M * B : ℕ) : ℝ) * slope
  let I := Set.Ioo (-1 - b) (-b)
  have hI : I.Nonempty := Set.nonempty_Ioo.mpr (by linarith)
  have hIr : Irrational (α / (N : ℝ)) := by
    apply irrational_div_natCast_iff.2 ⟨hN.ne', ?_⟩
    rw [show α = slope * M by dsimp [α]; ring]
    exact irrational_mul_natCast_iff.2 ⟨hM.ne', slope_irrational⟩
  have : Fact (0 < (N : ℝ)) := ⟨by exact_mod_cast hN⟩
  have hd : DenseRange (fun t : ℕ ↦ t • (α : AddCircle (N : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hIr)
  let coeCircle : ℝ → AddCircle (N : ℝ) := fun x ↦ x
  have ho : IsOpen (coeCircle '' I) := QuotientAddGroup.isOpenMap_coe I isOpen_Ioo
  obtain ⟨n, y, hy, eq⟩ := hd.exists_mem_open ho (hI.image coeCircle)
  change (y : AddCircle (N : ℝ)) = n • (α : AddCircle (N : ℝ)) at eq
  have hz0 : (((n : ℝ) * α - y : ℝ) : AddCircle (N : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, ← eq, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (N : ℝ)).mp hz0
  rw [zsmul_eq_mul] at hz
  let j := 1 + M * (B + n)
  have hj : 0 < j := by dsimp [j]; omega
  have hjs : (j : ℝ) * slope = b + n * α := by
    dsimp [j, b, α]
    push_cast
    ring
  change -1 - b < y ∧ y < -b at hy
  have hlow : (z : ℝ) * N - 1 < j * slope := by linarith
  have hhigh : (j : ℝ) * slope < (z : ℝ) * N := by linarith
  have hjpos : 0 < (j : ℝ) * slope := mul_pos (by exact_mod_cast hj) slope_pos
  have hzpos : (0 : ℝ) < z := pos_of_mul_pos_left (hjpos.trans hhigh) (by positivity)
  have hzpos' : 0 < z := by exact_mod_cast hzpos
  let d := z.toNat * N
  have hdpos : 0 < d := by dsimp [d]; exact Nat.mul_pos (by omega) hN
  have hdcast : (d : ℝ) = (z : ℝ) * N := by
    dsimp [d]
    rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hzpos'.le]
  have hdl : ((d - 1 : ℕ) : ℝ) < (j : ℝ) * slope := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, hdcast]
    exact hlow
  have hdu : (j : ℝ) * slope < d := by rwa [hdcast]
  have hlo : (10 : ℕ) ^ (d - 1) < 2 ^ j := by
    rw [slope, ← mul_div_assoc, lt_div_iff₀ logTen_pos] at hdl
    rw [← Real.log_pow, ← Real.log_pow] at hdl
    have hp := (Real.log_lt_log_iff (x := (10 : ℝ) ^ (d - 1)) (y := (2 : ℝ) ^ j)
      (by positivity) (by positivity)).mp hdl
    exact_mod_cast hp
  have hhi : (2 : ℕ) ^ j < 10 ^ d := by
    rw [slope, ← mul_div_assoc, div_lt_iff₀ logTen_pos] at hdu
    rw [← Real.log_pow, ← Real.log_pow] at hdu
    have hp := (Real.log_lt_log_iff (x := (2 : ℝ) ^ j) (y := (10 : ℝ) ^ d)
      (by positivity) (by positivity)).mp hdu
    exact_mod_cast hp
  have hlen : (Nat.digits 10 (2 ^ j - 1)).length = d := by
    have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) (2 ^ j - 1)).mpr
      ((Nat.sub_le ..).trans_lt hhi)
    have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (2 ^ j - 1)).mpr
      (show 10 ^ (d - 1) ≤ 2 ^ j - 1 by omega)
    omega
  refine ⟨B + n, by omega, ?_⟩
  change N ∣ (Nat.digits 10 (2 ^ j - 1)).length
  rw [hlen]
  exact dvd_mul_left _ _

private theorem mersenne_pos {j : ℕ} (hj : 0 < j) : 0 < 2 ^ j - 1 := by
  have := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : j ≠ 0)
  omega

private theorem positive_digits {j : ℕ} (hj : 0 < j) :
    0 < (Nat.digits 10 (2 ^ j - 1)).length := by
  rw [List.length_pos_iff]
  exact Nat.digits_ne_nil_iff_ne_zero.mpr (mersenne_pos hj).ne'

private theorem right_lt_concatenation {k j : ℕ} (hk : 0 < k) :
    2 ^ j - 1 < concatenation k j := by
  unfold concatenation
  exact Nat.lt_add_of_pos_left (Nat.mul_pos (mersenne_pos hk) (by positivity))

/-- Every prime entry in a positive row and column has coprime indices. -/
theorem coprime_of_prime {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    (hp : (concatenation k j).Prime) : k.Coprime j := by
  by_contra h
  let g := k.gcd j
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have hg : 1 < g := by
    change g ≠ 1 at h
    omega
  have hgk : 2 ^ g - 1 ∣ 2 ^ k - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.gcd_dvd_left k j)
  have hgj : 2 ^ g - 1 ∣ 2 ^ j - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.gcd_dvd_right k j)
  have hdiv : 2 ^ g - 1 ∣ concatenation k j :=
    dvd_add (dvd_mul_of_dvd_left hgk _) hgj
  have hsmall : 2 ^ g - 1 < concatenation k j :=
    (Nat.le_of_dvd (mersenne_pos hj) hgj).trans_lt (right_lt_concatenation hk)
  have hlarge : 1 < 2 ^ g - 1 := by
    have h4 : 2 ^ 2 ≤ (2 : ℕ) ^ g := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

/-- Every multiple of four in the column index gives a composite entry. -/
theorem four_not_dvd_of_prime {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    (hp : (concatenation k j).Prime) : ¬ 4 ∣ j := by
  intro hj4
  have hm : 5 ∣ 2 ^ j - 1 := dvd_trans (by decide : 5 ∣ (2 : ℕ) ^ 4 - 1)
    (Nat.pow_sub_one_dvd_pow_sub_one 2 hj4)
  have hd : 5 ∣ (10 : ℕ) ^ (Nat.digits 10 (2 ^ j - 1)).length := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (positive_digits hj).ne'
    rw [hu, pow_succ]
    exact dvd_mul_of_dvd_right (by decide) _
  have hdiv : 5 ∣ concatenation k j := dvd_add (dvd_mul_of_dvd_right hd _) hm
  have hlarge : 5 < concatenation k j :=
    (Nat.le_of_dvd (mersenne_pos hj) hm).trans_lt (right_lt_concatenation hk)
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

private theorem pow_two_mod_ten (w : ℕ) : 2 * (2 : ℕ) ^ (4 * w) ≡ 2 [MOD 10] := by
  induction w with
  | zero => exact Nat.ModEq.refl 2
  | succ w ih =>
    rw [Nat.mul_succ, pow_add, ← Nat.mul_assoc]
    exact (ih.mul_right (2 ^ 4)).trans (by decide)

/-- When the exponent and digit periods are suitably aligned, the whole column is
congruent to a power of two modulo `m` and every entry ends in the digit `1`. -/
theorem column_congruences {m t j : ℕ} (hm : Nat.Coprime 10 m)
    (hj : j = 1 + 4 * m.totient * t)
    (hd : m.totient ∣ (Nat.digits 10 (2 ^ j - 1)).length) (k : ℕ) :
    concatenation k j ≡ 2 ^ k [MOD m] ∧ concatenation k j ≡ 1 [MOD 10] := by
  have hjpos : 0 < j := by omega
  have hjpow : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hkpow : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  have h2m : Nat.Coprime 2 m := hm.of_dvd_left (by decide)
  obtain ⟨d, hd⟩ := hd
  have h10 : (10 : ℕ) ^ (Nat.digits 10 (2 ^ j - 1)).length ≡ 1 [MOD m] := by
    rw [hd, pow_mul]
    simpa using (Nat.ModEq.pow_totient hm).pow d
  have h2 : (2 : ℕ) ^ j ≡ 2 [MOD m] := by
    rw [hj, show 4 * m.totient * t = m.totient * (4 * t) by ring, pow_add, pow_mul]
    simpa using ((Nat.ModEq.pow_totient h2m).pow (4 * t)).mul_left 2
  have hright : (2 : ℕ) ^ j - 1 ≡ 1 [MOD m] :=
    Nat.ModEq.sub hjpow (by decide) h2 (Nat.ModEq.refl 1)
  have hcat : concatenation k j ≡ (2 ^ k - 1) * 1 + 1 [MOD m] :=
    (h10.mul_left (2 ^ k - 1)).add hright
  have h2ten : (2 : ℕ) ^ j ≡ 2 [MOD 10] := by
    rw [hj, Nat.mul_assoc, pow_add, pow_one]
    exact pow_two_mod_ten _
  have hright10 : (2 : ℕ) ^ j - 1 ≡ 1 [MOD 10] :=
    Nat.ModEq.sub hjpow (by decide) h2ten (Nat.ModEq.refl 1)
  have h10ten : (10 : ℕ) ^ (Nat.digits 10 (2 ^ j - 1)).length ≡ 0 [MOD 10] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (positive_digits hjpos).ne'
    rw [ha, pow_succ]
    exact dvd_mul_left 10 _
  have hc10 : concatenation k j ≡ (2 ^ k - 1) * 0 + 1 [MOD 10] :=
    (h10ten.mul_left (2 ^ k - 1)).add hright10
  exact ⟨by simpa [Nat.sub_add_cancel hkpow] using hcat, by simpa using hc10⟩

open scoped BigOperators

/-- Every finite set of test primes misses all entries in arbitrarily late
columns. The choice of column works for every row at once. -/
theorem exists_columns_avoiding (P : Finset ℕ) (B : ℕ) :
    ∃ j : ℕ, B < j ∧ j % 4 = 1 ∧
      ∀ k p : ℕ, p ∈ P → p.Prime → ¬ p ∣ concatenation k j := by
  let S := P.filter fun p ↦ p.Prime ∧ ¬ p ∣ 10
  let m := ∏ p ∈ S, p
  have hm : 0 < m := Finset.prod_pos fun p hp ↦ ((Finset.mem_filter.mp hp).2.1).pos
  have hc : Nat.Coprime 10 m := Nat.coprime_prod_right_iff.mpr fun p hp ↦
    let ⟨hprime, hd⟩ := (Finset.mem_filter.mp hp).2
    (hprime.coprime_iff_not_dvd.mpr hd).symm
  have hφ : 0 < m.totient := Nat.totient_pos.mpr hm
  obtain ⟨t, ht, hdt⟩ := exists_digit_period (4 * m.totient) m.totient (B + 1)
    (by positivity) hφ
  let j := 1 + 4 * m.totient * t
  have hjt : t ≤ j := (Nat.le_mul_of_pos_left t (by positivity : 0 < 4 * m.totient)).trans
    (by dsimp [j]; omega)
  refine ⟨j, by omega, by simp [j, Nat.mul_assoc, Nat.add_mod], ?_⟩
  intro k p hp hprime hdiv
  obtain ⟨hm, hten⟩ := column_congruences hc (show j = 1 + 4 * m.totient * t from rfl) hdt k
  by_cases hd : p ∣ 10
  · exact hprime.not_dvd_one ((hten.dvd_iff hd).mp hdiv)
  · have hpm : p ∣ m := Finset.dvd_prod_of_mem (fun p ↦ p) (Finset.mem_filter.mpr ⟨hp, hprime, hd⟩)
    have hp2 : p ∣ 2 := hprime.dvd_of_dvd_pow ((hm.dvd_iff hpm).mp hdiv)
    exact hd (hp2.trans (by decide))

/-- The even admissible columns can have prime entries only in odd rows. -/
theorem odd_row_of_prime_in_even_column {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    (he : j % 2 = 0) (hp : (concatenation k j).Prime) : k % 2 = 1 := by
  by_contra h
  have hc := coprime_of_prime hk hj hp
  have h2 : 2 ∣ k.gcd j := Nat.dvd_gcd (by omega) (by omega)
  rw [show k.gcd j = 1 from hc] at h2
  omega

/-- Row infinitude after excluding the exact elementary compositeness conditions. -/
def H1 : Prop := ∀ k : ℕ, 0 < k →
  {j : ℕ | 0 < j ∧ ¬ 4 ∣ j ∧ k.Coprime j ∧ (concatenation k j).Prime}.Infinite

/-- Column infinitude for odd columns, testing only coprime row indices. -/
def H2 : Prop := ∀ j : ℕ, 0 < j → j % 2 = 1 →
  {k : ℕ | 0 < k ∧ k.Coprime j ∧ (concatenation k j).Prime}.Infinite

/-- Column infinitude for columns congruent to two modulo four.
Only odd row indices coprime to the column need consideration. -/
def H3 : Prop := ∀ j : ℕ, 0 < j → j % 4 = 2 →
  {k : ℕ | 0 < k ∧ k % 2 = 1 ∧ k.Coprime j ∧ (concatenation k j).Prime}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a378288.main := by
  intro rows oddColumns evenColumns
  constructor
  · intro k hk
    exact (rows k hk).mono (fun _ hj ↦ ⟨hj.1, hj.2.2.2⟩)
  · intro j hj h4
    by_cases ho : j % 2 = 1
    · exact (oddColumns j hj ho).mono (fun _ hk ↦ ⟨hk.1, hk.2.2⟩)
    · have h2 : j % 4 = 2 := by omega
      exact (evenColumns j hj h2).mono (fun _ hk ↦ ⟨hk.1, hk.2.2.2⟩)

/-- The local restrictions discard only composite entries. -/
theorem exact_reduction (h : type_of% @OMA.S_oeis_a378288.main) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact (h.1 k hk).mono (fun _ hj ↦
      ⟨hj.1, four_not_dvd_of_prime hk hj.1 hj.2, coprime_of_prime hk hj.1 hj.2, hj.2⟩)
  · intro j hj ho
    have h4 : ¬ 4 ∣ j := by omega
    exact (h.2 j hj h4).mono (fun _ hk ↦ ⟨hk.1, coprime_of_prime hk.1 hj hk.2, hk.2⟩)
  · intro j hj h2
    have h4 : ¬ 4 ∣ j := by omega
    exact (h.2 j hj h4).mono (fun _ hk ↦
      ⟨hk.1, odd_row_of_prime_in_even_column hk.1 hj (by omega) hk.2,
        coprime_of_prime hk.1 hj hk.2, hk.2⟩)

end OMA.R_oeis_a378288_R1
