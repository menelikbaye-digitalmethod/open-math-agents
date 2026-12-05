import OMAStatements.S_oeis_a181905

-- Problem: A181905: Expansion of (b(q^3)^3 - b(q)^3) / 9 in powers of q where b() is a cubic AGM theta function.
-- Upstream: formal-conjectures statements/oeis-a181905.lean:0 (declaration OMA.S_oeis_a181905.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a181905.Proof

open PowerSeries Complex Real Filter Topology

/-! ### Section 1: Arithmetic functions and `expand 3` -/

/-- The non-principal Dirichlet character modulo 3, valued in `ℚ`. -/
def chi3 (n : ℕ) : ℚ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

lemma chi3_mul (m n : ℕ) : chi3 (m * n) = chi3 m * chi3 n := by
  unfold chi3
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;>
    simp [Nat.mul_mod, hm, hn]

lemma chi3_of_dvd_three {n : ℕ} (h : 3 ∣ n) : chi3 n = 0 := by
  simp [chi3, Nat.dvd_iff_mod_eq_zero.mp h]

lemma chi3_one : chi3 1 = 1 := by simp [chi3]

lemma chi3_pow (a k : ℕ) : chi3 (a ^ k) = (chi3 a) ^ k := by
  induction k with
  | zero => simp [chi3_one]
  | succ k ih => rw [pow_succ, pow_succ, chi3_mul, ih]

lemma abs_chi3_le_one (n : ℕ) : |(chi3 n : ℝ)| ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

/-- The divisor sum `∑_{d ∣ n} χ₃(d) d²`. -/
def divSum (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, chi3 d * (d : ℚ) ^ 2

lemma divSum_one : divSum 1 = 1 := by
  simp [divSum, chi3_one]

lemma divSum_mul_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    divSum (m * n) = divSum m * divSum n := by
  unfold divSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Nat.mem_divisors] at hp1 hp2 ⊢
    exact ⟨mul_dvd_mul hp1.1 hp2.1, mul_ne_zero hp1.2 hp2.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    exact hmn.mul_injOn_divisors hp₁ hp₂ h
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hmn0 : m ≠ 0 ∧ n ≠ 0 := mul_ne_zero_iff.mp hd.2
    refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d m, hmn0.1⟩, ⟨Nat.gcd_dvd_right d n, hmn0.2⟩⟩
    · have h1 : Nat.gcd d (m * n) = d := Nat.gcd_eq_left hd.1
      exact (hmn.gcd_mul d).symm.trans h1
  · intro p _
    rw [chi3_mul]
    push_cast
    ring

lemma divSum_three_mul {m : ℕ} (hm : 1 ≤ m) : divSum (3 * m) = divSum m := by
  unfold divSum
  symm
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨dvd_mul_of_dvd_right hd.1 3, by omega⟩
  · intro d hd hdm
    rw [Nat.mem_divisors] at hd hdm
    have h3d : 3 ∣ d := by
      by_contra h3nd
      have hcop : Nat.Coprime d 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3nd).symm
      exact hdm ⟨hcop.dvd_of_dvd_mul_left hd.1, by omega⟩
    simp [chi3_of_dvd_three h3d]

lemma abs_divSum_le (n : ℕ) : |(divSum n : ℝ)| ≤ (n : ℝ) ^ 3 := by
  unfold divSum
  push_cast
  calc |∑ d ∈ n.divisors, (chi3 d : ℝ) * (d : ℝ) ^ 2|
      ≤ ∑ d ∈ n.divisors, |(chi3 d : ℝ) * (d : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (n : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
        rw [abs_mul, abs_pow, hd_abs]
        have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
          (Nat.mem_divisors.mp hd).1
        calc |(chi3 d : ℝ)| * (d : ℝ) ^ 2
            ≤ 1 * (d : ℝ) ^ 2 := by gcongr; exact abs_chi3_le_one d
          _ = (d : ℝ) ^ 2 := one_mul _
          _ ≤ (n : ℝ) ^ 2 := by gcongr
    _ = (n.divisors.card : ℝ) * (n : ℝ) ^ 2 := by simp
    _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
        gcongr
        exact_mod_cast Nat.card_divisors_le_self n
    _ = (n : ℝ) ^ 3 := by ring

/-- `expand 3` maps `bTrunc N 1` to `bTrunc N 3`. -/
lemma expand_three_bTrunc (N : ℕ) :
    PowerSeries.expand 3 (by norm_num) (bTrunc N 1) = bTrunc N 3 := by
  unfold bTrunc
  rw [map_prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [map_mul, map_pow, map_sub, map_one, map_pow, PowerSeries.expand_X]
  have h1 : (X (R := ℚ) ^ 3) ^ (1 * k) = X ^ (3 * k) := by
    rw [← pow_mul, one_mul]
  rw [h1]
  congr 1
  have hcc1 : constantCoeff (1 - X ^ (3 * 1 * k) : PowerSeries ℚ) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    norm_num
  have hcc3 : constantCoeff (1 - X ^ (3 * 3 * k) : PowerSeries ℚ) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    norm_num
  have hunit3 : IsUnit (1 - X ^ (3 * 3 * k) : PowerSeries ℚ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hcc3)
  have hmul : (1 - X ^ (3 * 3 * k) : PowerSeries ℚ) *
      PowerSeries.expand 3 (by norm_num) (1 - X ^ (3 * 1 * k))⁻¹ = 1 := by
    have harg : (1 - X ^ (3 * 3 * k) : PowerSeries ℚ) =
        PowerSeries.expand 3 (by norm_num) (1 - X ^ (3 * 1 * k)) := by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2; ring
    rw [harg, ← map_mul, PowerSeries.mul_inv_cancel _ hcc1, map_one]
  have hmul' : (1 - X ^ (3 * 3 * k) : PowerSeries ℚ) * (1 - X ^ (3 * 3 * k))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hcc3
  exact hunit3.mul_left_cancel (hmul.trans hmul'.symm)

/-! ### Section 3: Complex Liouville proof of the analytic identity for `b(q)³` -/

/-- The `k`-th factor of `b(q)`. -/
noncomputable def bTerm (q : ℝ) (k : ℕ) : ℝ :=
  (1 - q ^ (k + 1)) ^ 3 / (1 - q ^ (3 * (k + 1)))

/-- The real infinite product `b(q) = ∏_{k ≥ 0} (1 - q^(k+1))³ / (1 - q^(3(k+1)))`. -/
noncomputable def bReal (q : ℝ) : ℝ :=
  ∏' k : ℕ, bTerm q k

/-- Lattice `tℤ + 2πiℤ`. -/
def inLattice (t : ℝ) (w : ℂ) : Prop :=
  ∃ m k : ℤ, w = (m : ℂ) * (t : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * I)

lemma inLattice_iff_re_im (t : ℝ) (w : ℂ) :
    inLattice t w ↔ (∃ m : ℤ, w.re = m * t) ∧ (∃ k : ℤ, w.im = k * (2 * Real.pi)) := by
  constructor
  · rintro ⟨m, k, rfl⟩
    refine ⟨⟨m, ?_⟩, ⟨k, ?_⟩⟩ <;> simp [mul_assoc]
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    refine ⟨m, k, ?_⟩
    apply Complex.ext <;> simp [hm, hk, mul_assoc]

lemma inLattice_zero (t : ℝ) : inLattice t 0 :=
  ⟨0, 0, by simp⟩

lemma inLattice_neg (t : ℝ) (w : ℂ) : inLattice t (-w) ↔ inLattice t w := by
  constructor <;> rintro ⟨m, k, h⟩
  · exact ⟨-m, -k, by push_cast; linear_combination -h⟩
  · exact ⟨-m, -k, by push_cast; linear_combination -h⟩

lemma inLattice_add_t (t : ℝ) (w : ℂ) : inLattice t (w + (t : ℂ)) ↔ inLattice t w := by
  constructor <;> rintro ⟨m, k, h⟩
  · exact ⟨m - 1, k, by push_cast; linear_combination h⟩
  · exact ⟨m + 1, k, by push_cast; linear_combination h⟩

lemma inLattice_add_two_pi_I (t : ℝ) (w : ℂ) :
    inLattice t (w + 2 * (Real.pi : ℂ) * I) ↔ inLattice t w := by
  constructor <;> rintro ⟨m, k, h⟩
  · exact ⟨m, k - 1, by push_cast; linear_combination h⟩
  · exact ⟨m, k + 1, by push_cast; linear_combination h⟩

lemma not_inLattice_of_small {t : ℝ} (ht : 0 < t) {w : ℂ} (hw0 : w ≠ 0)
    (hnorm : ‖w‖ < min t (2 * Real.pi)) : ¬ inLattice t w := by
  intro ⟨m, k, hmk⟩
  have hre : w.re = m * t := by rw [hmk]; simp
  have him : w.im = k * (2 * Real.pi) := by rw [hmk]; simp [mul_assoc]
  have hm0 : m = 0 := by
    by_contra hm
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h2 : t ≤ |w.re| := by
      rw [hre, abs_mul, abs_of_pos ht]
      nlinarith
    have h3 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    linarith [lt_of_lt_of_le hnorm (min_le_left _ _)]
  have hk0 : k = 0 := by
    by_contra hk
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h2 : 2 * Real.pi ≤ |w.im| := by
      rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have h3 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    linarith [lt_of_lt_of_le hnorm (min_le_right _ _)]
  apply hw0
  rw [hmk, hm0, hk0]
  simp

lemma isOpen_not_inLattice {t : ℝ} (ht : 0 < t) : IsOpen {w : ℂ | ¬ inLattice t w} := by
  rw [Metric.isOpen_iff]
  intro w₀ hw₀
  rw [Set.mem_ofPred_eq, inLattice_iff_re_im, not_and_or] at hw₀
  rcases hw₀ with hre | him
  · push Not at hre
    set m : ℤ := ⌊w₀.re / t⌋
    have hm1 : (m : ℝ) * t < w₀.re := by
      have hle : (m : ℝ) ≤ w₀.re / t := Int.floor_le _
      have hle' : (m : ℝ) * t ≤ w₀.re := (le_div_iff₀ ht).mp hle
      exact lt_of_le_of_ne hle' (hre m).symm
    have hm2 : w₀.re < ((m : ℝ) + 1) * t := by
      have hlt : w₀.re / t < (m : ℝ) + 1 := Int.lt_floor_add_one _
      exact (div_lt_iff₀ ht).mp hlt
    set r : ℝ := min (w₀.re - (m : ℝ) * t) (((m : ℝ) + 1) * t - w₀.re)
    refine ⟨r, lt_min (by linarith) (by linarith), fun w hw => ?_⟩
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hre_dist : |w.re - w₀.re| < r := lt_of_le_of_lt (Complex.abs_re_le_norm (w - w₀)) hw
    have hw1 : (m : ℝ) * t < w.re := by
      linarith [(abs_lt.mp hre_dist).1, min_le_left (w₀.re - (m : ℝ) * t) (((m : ℝ) + 1) * t - w₀.re)]
    have hw2 : w.re < ((m : ℝ) + 1) * t := by
      linarith [(abs_lt.mp hre_dist).2, min_le_right (w₀.re - (m : ℝ) * t) (((m : ℝ) + 1) * t - w₀.re)]
    intro hlat
    rcases (inLattice_iff_re_im t w).mp hlat with ⟨⟨m', hm'⟩, _⟩
    have hlt1 : (m : ℝ) < (m' : ℝ) := by nlinarith
    have hlt2 : (m' : ℝ) < (m : ℝ) + 1 := by nlinarith
    have hi1 : m < m' := by exact_mod_cast hlt1
    have hi2 : m' < m + 1 := by exact_mod_cast hlt2
    omega
  · push Not at him
    have h2pi : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌊w₀.im / (2 * Real.pi)⌋
    have hk1 : (k : ℝ) * (2 * Real.pi) < w₀.im := by
      have hle : (k : ℝ) ≤ w₀.im / (2 * Real.pi) := Int.floor_le _
      have hle' : (k : ℝ) * (2 * Real.pi) ≤ w₀.im := (le_div_iff₀ h2pi).mp hle
      exact lt_of_le_of_ne hle' (him k).symm
    have hk2 : w₀.im < ((k : ℝ) + 1) * (2 * Real.pi) := by
      have hlt : w₀.im / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      exact (div_lt_iff₀ h2pi).mp hlt
    set r : ℝ := min (w₀.im - (k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) - w₀.im)
    refine ⟨r, lt_min (by linarith) (by linarith), fun w hw => ?_⟩
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have him_dist : |w.im - w₀.im| < r := lt_of_le_of_lt (Complex.abs_im_le_norm (w - w₀)) hw
    have hw1 : (k : ℝ) * (2 * Real.pi) < w.im := by
      linarith [(abs_lt.mp him_dist).1, min_le_left (w₀.im - (k : ℝ) * (2 * Real.pi))
        (((k : ℝ) + 1) * (2 * Real.pi) - w₀.im)]
    have hw2 : w.im < ((k : ℝ) + 1) * (2 * Real.pi) := by
      linarith [(abs_lt.mp him_dist).2, min_le_right (w₀.im - (k : ℝ) * (2 * Real.pi))
        (((k : ℝ) + 1) * (2 * Real.pi) - w₀.im)]
    intro hlat
    rcases (inLattice_iff_re_im t w).mp hlat with ⟨_, ⟨k', hk'⟩⟩
    have hlt1 : (k : ℝ) < (k' : ℝ) := by nlinarith
    have hlt2 : (k' : ℝ) < (k : ℝ) + 1 := by nlinarith
    have hi1 : k < k' := by exact_mod_cast hlt1
    have hi2 : k' < k + 1 := by exact_mod_cast hlt2
    omega

/-- Half theta infinite product `∏_{n ≥ 0} (1 - exp(w - (n+1)t))`. -/
noncomputable def pPlus (t : ℝ) (w : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - Complex.exp (w - ((n + 1 : ℕ) : ℂ) * (t : ℂ)))

lemma summable_exp_sub_shift {t : ℝ} (ht : 0 < t) (w : ℂ) (k : ℕ) :
    Summable (fun n : ℕ => -Complex.exp (w - ((n + k + 1 : ℕ) : ℂ) * (t : ℂ))) := by
  refine Summable.of_norm_bounded
    (g := fun n : ℕ => Real.exp (w.re - ((k + 1 : ℕ) : ℝ) * t) * (Real.exp (-t)) ^ n) ?_ ?_
  · exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  · intro n
    rw [norm_neg, Complex.norm_exp]
    have hre : (w - ((n + k + 1 : ℕ) : ℂ) * (t : ℂ)).re =
        (w.re - ((k + 1 : ℕ) : ℝ) * t) + (n : ℝ) * (-t) := by
      simp; ring
    rw [hre, Real.exp_add, ← Real.exp_nat_mul]

lemma multipliable_pPlus_shift {t : ℝ} (ht : 0 < t) (w : ℂ) (k : ℕ) :
    Multipliable (fun n : ℕ => 1 - Complex.exp (w - ((n + k + 1 : ℕ) : ℂ) * (t : ℂ))) := by
  have := multipliable_one_add_of_summable (summable_exp_sub_shift ht w k).norm
  simpa [sub_eq_add_neg] using this

lemma differentiable_pPlus {t : ℝ} (ht : 0 < t) : Differentiable ℂ (pPlus t) := by
  have hmlu : MultipliableLocallyUniformlyOn
      (fun (n : ℕ) (w : ℂ) => 1 - Complex.exp (w - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) Set.univ := by
    use pPlus t
    simp_rw [sub_eq_add_neg]
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hcK => ?_
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn] using tendstoUniformlyOn_empty
    · obtain ⟨w₀, _, _, hmax⟩ := hcK.exists_sSup_image_eq_and_ge hne
        (show ContinuousOn (fun w : ℂ => w.re) K by fun_prop)
      have hsum : Summable (fun n : ℕ => Real.exp (w₀.re - t) * (Real.exp (-t)) ^ n) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
      refine hsum.hasProdUniformlyOn_nat_one_add hcK (.of_forall fun n w hw => ?_)
        (fun _ => by fun_prop)
      rw [norm_neg, Complex.norm_exp]
      have hre : (w + -(((n + 1 : ℕ) : ℂ) * (t : ℂ))).re = (w.re - t) + (n : ℝ) * (-t) := by
        simp; ring
      rw [hre, Real.exp_add, ← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hmax w hw])) (by positivity)
  have hdon : DifferentiableOn ℂ (pPlus t) Set.univ :=
    hmlu.hasProdLocallyUniformlyOn.differentiableOn
      (.of_forall fun _ => by
        simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _ => by fun_prop))
      isOpen_univ
  exact differentiableOn_univ.mp hdon

lemma pPlus_ne_zero {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : ¬ inLattice t w) : pPlus t w ≠ 0 := by
  unfold pPlus
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -Complex.exp (w - ((n + 1 : ℕ) : ℂ) * (t : ℂ)))
    ?_ (by simpa using (summable_exp_sub_shift ht w 0).norm)
  intro n h0
  have hexp : Complex.exp (w - ((n + 1 : ℕ) : ℂ) * (t : ℂ)) = 1 := by
    linear_combination -h0
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  apply hw
  refine ⟨(n + 1 : ℕ), k, ?_⟩
  push_cast at hk ⊢
  linear_combination hk

lemma pPlus_zero_ne_zero {t : ℝ} (ht : 0 < t) : pPlus t 0 ≠ 0 := by
  unfold pPlus
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -Complex.exp (0 - ((n + 1 : ℕ) : ℂ) * (t : ℂ)))
    ?_ (by simpa using (summable_exp_sub_shift ht 0 0).norm)
  intro n h0
  have hexp : Complex.exp (0 - ((n + 1 : ℕ) : ℂ) * (t : ℂ)) = 1 := by linear_combination -h0
  have hnorm : ‖Complex.exp (0 - ((n + 1 : ℕ) : ℂ) * (t : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]
    have : (0 - ((n + 1 : ℕ) : ℂ) * (t : ℂ)).re = -((n + 1 : ℕ) : ℝ) * t := by simp; ring
    rw [this, Real.exp_lt_one_iff]
    have : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    nlinarith
  rw [hexp, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

lemma pPlus_add_two_pi_I (t : ℝ) (w : ℂ) :
    pPlus t (w + 2 * (Real.pi : ℂ) * I) = pPlus t w := by
  unfold pPlus
  refine tprod_congr fun n => ?_
  have harg : w + 2 * (Real.pi : ℂ) * I - ((n + 1 : ℕ) : ℂ) * (t : ℂ) =
      (w - ((n + 1 : ℕ) : ℂ) * (t : ℂ)) + 2 * (Real.pi : ℂ) * I := by ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma pPlus_add_t {t : ℝ} (ht : 0 < t) (w : ℂ) :
    pPlus t (w + (t : ℂ)) = (1 - Complex.exp w) * pPlus t w := by
  unfold pPlus
  have harg : (fun n : ℕ => 1 - Complex.exp (w + (t : ℂ) - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) =
      fun n : ℕ => 1 - Complex.exp (w - (n : ℂ) * (t : ℂ)) := by
    ext n; congr 2; push_cast; ring
  rw [harg]
  have hmult : Multipliable (fun n : ℕ => 1 - Complex.exp (w - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) := by
    simpa using multipliable_pPlus_shift ht w 0
  have hsplit := tprod_eq_zero_mul' (f := fun n : ℕ => 1 - Complex.exp (w - (n : ℂ) * (t : ℂ))) hmult
  simpa using hsplit

lemma pPlus_neg_add_t {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (1 - Complex.exp (-w - (t : ℂ))) * pPlus t (-(w + (t : ℂ))) = pPlus t (-w) := by
  unfold pPlus
  have hmult : Multipliable
      (fun n : ℕ => 1 - Complex.exp (-w - (((n + 1 : ℕ) + 1 : ℕ) : ℂ) * (t : ℂ))) :=
    multipliable_pPlus_shift ht (-w) 1
  have hsplit := tprod_eq_zero_mul'
    (f := fun n : ℕ => 1 - Complex.exp (-w - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) hmult
  symm
  rw [hsplit]
  congr 1
  · simp
  · refine tprod_congr fun n => ?_
    congr 2; push_cast; ring

/-- Full even theta product `P(w) = pPlus(w) * pPlus(-w)`. -/
noncomputable def P (t : ℝ) (w : ℂ) : ℂ := pPlus t w * pPlus t (-w)

/-- `s(w) = exp(w/2) - exp(-w/2)`. -/
noncomputable def sFun (w : ℂ) : ℂ := Complex.exp (w / 2) - Complex.exp (-w / 2)

/-- `ψ(w) = s(w) * P(w)`. -/
noncomputable def psi (t : ℝ) (w : ℂ) : ℂ := sFun w * P t w

/-- `C(t) = pPlus t 0`. -/
noncomputable def Cconst (t : ℝ) : ℂ := pPlus t 0

/-- `L(w) = C(t)^6 * ψ(2w) / ψ(w)^4`. -/
noncomputable def Lfun (t : ℝ) (w : ℂ) : ℂ :=
  (Cconst t) ^ 6 * psi t (2 * w) / (psi t w) ^ 4

/-- Elementary rational-exponential kernel `g(u) = -exp(u)(1 + exp(u)) / (1 - exp(u))³`. -/
noncomputable def gFun (u : ℂ) : ℂ :=
  -Complex.exp u * (1 + Complex.exp u) / (1 - Complex.exp u) ^ 3

lemma P_neg (t : ℝ) (w : ℂ) : P t (-w) = P t w := by
  unfold P; rw [neg_neg, mul_comm]

lemma P_zero (t : ℝ) : P t 0 = (Cconst t) ^ 2 := by
  unfold P Cconst; rw [neg_zero, sq]

lemma differentiable_P {t : ℝ} (ht : 0 < t) : Differentiable ℂ (P t) :=
  (differentiable_pPlus ht).mul ((differentiable_pPlus ht).comp differentiable_neg)

lemma differentiable_psi {t : ℝ} (ht : 0 < t) : Differentiable ℂ (psi t) := by
  unfold psi sFun
  exact ((Complex.differentiable_exp.comp (differentiable_id.div_const 2)).sub
    (Complex.differentiable_exp.comp (differentiable_neg.div_const 2))).mul (differentiable_P ht)

lemma psi_add_two_pi_I (t : ℝ) (w : ℂ) :
    psi t (w + 2 * (Real.pi : ℂ) * I) = -psi t w := by
  unfold psi sFun P
  have h1 : (w + 2 * (Real.pi : ℂ) * I) / 2 = w / 2 + (Real.pi : ℂ) * I := by ring
  have h2 : -(w + 2 * (Real.pi : ℂ) * I) / 2 = -w / 2 - (Real.pi : ℂ) * I := by ring
  have hpm : pPlus t (-(w + 2 * (Real.pi : ℂ) * I)) = pPlus t (-w) := by
    have := pPlus_add_two_pi_I t (-(w + 2 * (Real.pi : ℂ) * I))
    have h4 : -(w + 2 * (Real.pi : ℂ) * I) + 2 * (Real.pi : ℂ) * I = -w := by ring
    rw [h4] at this
    exact this.symm
  rw [h1, h2, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I, pPlus_add_two_pi_I, hpm]
  ring

lemma psi_add_t {t : ℝ} (ht : 0 < t) (w : ℂ) :
    psi t (w + (t : ℂ)) = -Complex.exp (w + (t : ℂ) / 2) * psi t w := by
  unfold psi sFun P
  rw [pPlus_add_t ht w]
  have hs : Complex.exp ((w + (t : ℂ)) / 2) - Complex.exp (-(w + (t : ℂ)) / 2) =
      Complex.exp ((w + (t : ℂ)) / 2) * (1 - Complex.exp (-w - (t : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  rw [hs]
  have hrearr :
      Complex.exp ((w + (t : ℂ)) / 2) * (1 - Complex.exp (-w - (t : ℂ))) *
        ((1 - Complex.exp w) * pPlus t w * pPlus t (-(w + (t : ℂ)))) =
      Complex.exp ((w + (t : ℂ)) / 2) * (1 - Complex.exp w) * pPlus t w *
        ((1 - Complex.exp (-w - (t : ℂ))) * pPlus t (-(w + (t : ℂ)))) := by ring
  rw [hrearr, pPlus_neg_add_t ht w]
  have hpre : Complex.exp ((w + (t : ℂ)) / 2) * (1 - Complex.exp w) =
      -Complex.exp (w + (t : ℂ) / 2) * (Complex.exp (w / 2) - Complex.exp (-w / 2)) := by
    rw [mul_sub, mul_one, mul_sub, neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    have ha : (w + (t : ℂ)) / 2 + w = w + (t : ℂ) / 2 + w / 2 := by ring
    have hb : (w + (t : ℂ)) / 2 = w + (t : ℂ) / 2 + (-w / 2) := by ring
    rw [ha, ← hb]; ring
  rw [hpre]; ring

lemma Lfun_add_t {t : ℝ} (ht : 0 < t) (w : ℂ) : Lfun t (w + (t : ℂ)) = Lfun t w := by
  unfold Lfun
  have h2 : 2 * (w + (t : ℂ)) = (2 * w + (t : ℂ)) + (t : ℂ) := by ring
  rw [h2, psi_add_t ht (2 * w + (t : ℂ)), psi_add_t ht (2 * w), psi_add_t ht w]
  have hnum : -Complex.exp (2 * w + (t : ℂ) + (t : ℂ) / 2) * (-Complex.exp (2 * w + (t : ℂ) / 2) * psi t (2 * w)) =
      Complex.exp (4 * w + 2 * (t : ℂ)) * psi t (2 * w) := by
    have hexp : Complex.exp (2 * w + (t : ℂ) + (t : ℂ) / 2) * Complex.exp (2 * w + (t : ℂ) / 2) =
        Complex.exp (4 * w + 2 * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination psi t (2 * w) * hexp
  have hden : (-Complex.exp (w + (t : ℂ) / 2) * psi t w) ^ 4 =
      Complex.exp (4 * w + 2 * (t : ℂ)) * (psi t w) ^ 4 := by
    have h4 : (Complex.exp (w + (t : ℂ) / 2)) ^ 4 = Complex.exp (4 * w + 2 * (t : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    linear_combination (psi t w) ^ 4 * h4
  rw [hnum, hden]
  have he : Complex.exp (4 * w + 2 * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [show (Cconst t) ^ 6 * (Complex.exp (4 * w + 2 * (t : ℂ)) * psi t (2 * w)) =
      Complex.exp (4 * w + 2 * (t : ℂ)) * ((Cconst t) ^ 6 * psi t (2 * w)) by ring]
  rw [mul_div_mul_left _ _ he]

lemma Lfun_add_two_pi_I (t : ℝ) (w : ℂ) :
    Lfun t (w + 2 * (Real.pi : ℂ) * I) = Lfun t w := by
  unfold Lfun
  have h2 : 2 * (w + 2 * (Real.pi : ℂ) * I) =
      (2 * w + 2 * (Real.pi : ℂ) * I) + 2 * (Real.pi : ℂ) * I := by ring
  rw [h2, psi_add_two_pi_I, psi_add_two_pi_I, psi_add_two_pi_I]
  have h4 : (-psi t w) ^ 4 = (psi t w) ^ 4 := by ring
  rw [neg_neg, h4]

lemma sFun_ne_zero {t : ℝ} {w : ℂ} (hw : ¬ inLattice t w) : sFun w ≠ 0 := by
  unfold sFun
  intro h0
  have heq : Complex.exp (w / 2) = Complex.exp (-w / 2) := sub_eq_zero.mp h0
  have h1 : Complex.exp w = 1 := by
    have : Complex.exp (w / 2) * Complex.exp (w / 2) = Complex.exp (-w / 2) * Complex.exp (w / 2) :=
      congrArg (· * Complex.exp (w / 2)) heq
    rw [← Complex.exp_add, ← Complex.exp_add] at this
    have ha : w / 2 + w / 2 = w := by ring
    have hb : -w / 2 + w / 2 = 0 := by ring
    rwa [ha, hb, Complex.exp_zero] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  apply hw
  exact ⟨0, k, by simp [hk]⟩

lemma psi_ne_zero {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : ¬ inLattice t w) : psi t w ≠ 0 := by
  unfold psi P
  refine mul_ne_zero (sFun_ne_zero hw) (mul_ne_zero (pPlus_ne_zero ht hw) ?_)
  exact pPlus_ne_zero ht (fun h => hw ((inLattice_neg t w).mp h))

lemma differentiableAt_Lfun {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : ¬ inLattice t w) :
    DifferentiableAt ℂ (Lfun t) w := by
  unfold Lfun
  refine ((differentiableAt_const _).mul
    (((differentiable_psi ht).comp (differentiable_id.const_mul 2)).differentiableAt)).div
    (((differentiable_psi ht).pow 4).differentiableAt)
    (pow_ne_zero 4 (psi_ne_zero ht hw))

lemma sFun_two_div_pow_four (w : ℂ) : sFun (2 * w) / (sFun w) ^ 4 = gFun w := by
  unfold sFun gFun
  set e : ℂ := Complex.exp (w / 2)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have he2 : Complex.exp w = e ^ 2 := by
    dsimp [e]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hem : Complex.exp (-w / 2) = e⁻¹ := by
    dsimp [e]; rw [← Complex.exp_neg]; congr 1; ring
  have h2w : 2 * w / 2 = w := by ring
  have hm2w : -(2 * w) / 2 = -w := by ring
  have hem2 : Complex.exp (-w) = (e ^ 2)⁻¹ := by
    rw [Complex.exp_neg, he2]
  rw [h2w, hm2w, he2, hem, hem2]
  by_cases h1 : e ^ 2 = 1
  · have hs : e - e⁻¹ = 0 := by
      have : e * (e - e⁻¹) = 0 := by rw [mul_sub, mul_inv_cancel₀ he0, ← sq, h1, sub_self]
      exact (mul_eq_zero.mp this).resolve_left he0
    rw [hs, h1]; simp
  · have h1' : 1 - e ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hs : e - e⁻¹ ≠ 0 := by
      intro h0
      apply h1
      have : e * (e - e⁻¹) = 0 := by rw [h0, mul_zero]
      rw [mul_sub, mul_inv_cancel₀ he0, ← sq] at this
      exact sub_eq_zero.mp this
    field_simp [he0, h1', hs]
    ring

lemma Lfun_eq_gFun_mul (t : ℝ) (w : ℂ) :
    Lfun t w = gFun w * ((Cconst t) ^ 6 * P t (2 * w) / (P t w) ^ 4) := by
  unfold Lfun psi
  rw [mul_pow, ← sFun_two_div_pow_four w]
  ring

/-- Derivative of an even differentiable function at `0` vanishes. -/
lemma deriv_zero_of_even {f : ℂ → ℂ} (hf : Differentiable ℂ f) (heven : ∀ w, f (-w) = f w) :
    deriv f 0 = 0 := by
  have h1 : HasDerivAt (fun w => f (-w)) (-deriv f 0) 0 := by
    have hcomp := (hf.differentiableAt (x := -(0 : ℂ))).hasDerivAt.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt f (deriv f 0) 0 := hf.differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun w => f (-w)) (deriv f 0) 0 := by
    simpa [heven] using h2
  have heq : -deriv f 0 = deriv f 0 := h1.unique h3
  have : 2 * deriv f 0 = 0 := by linear_combination -heq
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

lemma tendsto_pow_three_mul_gFun_zero :
    Tendsto (fun w : ℂ => w ^ 3 * gFun w) (𝓝[≠] 0) (𝓝 2) := by
  have hderiv : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  have hslope : Tendsto (fun w : ℂ => (Complex.exp w - 1) / w) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp [slope_def_field]
  have hden : Tendsto (fun w : ℂ => ((1 - Complex.exp w) / w) ^ 3) (𝓝[≠] 0) (𝓝 ((-1 : ℂ) ^ 3)) := by
    have hneg : Tendsto (fun w : ℂ => (1 - Complex.exp w) / w) (𝓝[≠] 0) (𝓝 (-1)) := by
      refine hslope.neg.congr fun w => ?_
      ring
    exact hneg.pow 3
  have hnum : Tendsto (fun w : ℂ => -Complex.exp w * (1 + Complex.exp w)) (𝓝[≠] 0)
      (𝓝 (-1 * (1 + 1))) := by
    have hc : Continuous (fun w : ℂ => -Complex.exp w * (1 + Complex.exp w)) := by fun_prop
    have ht : Tendsto (fun w : ℂ => -Complex.exp w * (1 + Complex.exp w)) (𝓝[≠] 0)
        (𝓝 (-Complex.exp 0 * (1 + Complex.exp 0))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ht
  have hdiv := hnum.div hden (by norm_num)
  have hlim : (-1 * (1 + 1) : ℂ) / (-1 : ℂ) ^ 3 = 2 := by norm_num
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  dsimp only [Pi.div_apply]
  unfold gFun
  rw [div_pow]
  field_simp [hw]

lemma tendsto_Lfun_sub_gFun_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun w : ℂ => Lfun t w - gFun w) (𝓝[≠] 0) (𝓝 0) := by
  have hPdiff : Differentiable ℂ (P t) := differentiable_P ht
  set c : ℂ := P t 0
  have hc_eq : c = (Cconst t) ^ 2 := P_zero t
  have hc_ne : c ≠ 0 := by rw [hc_eq]; exact pow_ne_zero 2 (pPlus_zero_ne_zero ht)
  -- Three-step dslope expansion of the even entire function P t
  set f₀ : ℂ → ℂ := fun w => P t w - c
  have hf₀_diff : Differentiable ℂ f₀ := hPdiff.sub (differentiable_const c)
  set q₁ : ℂ → ℂ := dslope f₀ 0
  have hq₁_diff : Differentiable ℂ q₁ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf₀_diff.differentiableOn)
  have hq₁_eq : ∀ w : ℂ, P t w - c = w * q₁ w := fun w => by
    have h := sub_smul_dslope f₀ 0 w
    simp [f₀, c, q₁] at h ⊢
    exact h.symm
  have hq₁_zero : q₁ 0 = 0 := by
    dsimp [q₁]
    rw [dslope_same]
    exact deriv_zero_of_even hf₀_diff (fun w => by dsimp [f₀]; rw [P_neg])
  set q₂ : ℂ → ℂ := dslope q₁ 0
  have hq₂_diff : Differentiable ℂ q₂ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hq₁_diff.differentiableOn)
  have hq₂_eq : ∀ w : ℂ, q₁ w = w * q₂ w := fun w => by
    have h := sub_smul_dslope q₁ 0 w
    simp [hq₁_zero, q₂] at h ⊢
    exact h.symm
  have hP_q₂ : ∀ w : ℂ, P t w = c + w ^ 2 * q₂ w := fun w => by
    have h1 := hq₁_eq w
    rw [hq₂_eq w] at h1
    linear_combination h1
  have hq₂_even : ∀ w : ℂ, q₂ (-w) = q₂ w := fun w => by
    by_cases hw : w = 0
    · rw [hw, neg_zero]
    · have h1 := hP_q₂ (-w)
      have h2 := hP_q₂ w
      rw [P_neg] at h1
      have : w ^ 2 * q₂ (-w) = w ^ 2 * q₂ w := by linear_combination h2 - h1
      exact mul_left_cancel₀ (pow_ne_zero 2 hw) this
  set a : ℂ := q₂ 0
  set g₂ : ℂ → ℂ := fun w => q₂ w - a
  have hg₂_diff : Differentiable ℂ g₂ := hq₂_diff.sub (differentiable_const a)
  set q₃ : ℂ → ℂ := dslope g₂ 0
  have hq₃_diff : Differentiable ℂ q₃ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg₂_diff.differentiableOn)
  have hq₃_eq : ∀ w : ℂ, q₂ w = a + w * q₃ w := fun w => by
    have h := sub_smul_dslope g₂ 0 w
    simp [g₂, a, q₃] at h ⊢
    linear_combination -h
  have hq₃_zero : q₃ 0 = 0 := by
    dsimp [q₃]
    rw [dslope_same]
    exact deriv_zero_of_even hg₂_diff (fun w => by dsimp [g₂]; rw [hq₂_even])
  have hP_exp : ∀ w : ℂ, P t w = c + a * w ^ 2 + w ^ 3 * q₃ w := fun w => by
    rw [hP_q₂ w, hq₃_eq w]; ring
  -- Now express ((Cconst t)^6 * P t (2*w) - (P t w)^4) / w^3 as a continuous function vanishing at 0
  set rem : ℂ → ℂ := fun w =>
    8 * c ^ 3 * q₃ (2 * w) - 4 * c ^ 3 * q₃ w -
      w * (6 * c ^ 2 * a ^ 2 + 12 * c ^ 2 * a * w * q₃ w + 6 * c ^ 2 * w ^ 2 * (q₃ w) ^ 2 +
           4 * c * a ^ 3 * w ^ 2 + 12 * c * a ^ 2 * w ^ 3 * q₃ w + 12 * c * a * w ^ 4 * (q₃ w) ^ 2 +
           4 * c * w ^ 5 * (q₃ w) ^ 3 + a ^ 4 * w ^ 4 + 4 * a ^ 3 * w ^ 5 * q₃ w +
           6 * a ^ 2 * w ^ 6 * (q₃ w) ^ 2 + 4 * a * w ^ 7 * (q₃ w) ^ 3 + w ^ 8 * (q₃ w) ^ 4)
  have hrem_eq : ∀ w : ℂ, (Cconst t) ^ 6 * P t (2 * w) - (P t w) ^ 4 = w ^ 3 * rem w := fun w => by
    have hc6 : (Cconst t) ^ 6 = c ^ 3 := by rw [hc_eq]; ring
    rw [hc6, hP_exp (2 * w), hP_exp w]
    dsimp [rem]
    ring
  have hrem_tendsto : Tendsto rem (𝓝[≠] 0) (𝓝 0) := by
    have hc_rem : Continuous rem := by
      have hq3c : Continuous q₃ := hq₃_diff.continuous
      dsimp [rem]
      fun_prop
    have h0 : rem 0 = 0 := by simp [rem, hq₃_zero]
    have ht : Tendsto rem (𝓝[≠] 0) (𝓝 (rem 0)) := (hc_rem.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hP4_tendsto : Tendsto (fun w : ℂ => (P t w) ^ 4) (𝓝[≠] 0) (𝓝 (c ^ 4)) := by
    have hcP4 : Continuous (fun w : ℂ => (P t w) ^ 4) := (hPdiff.continuous).pow 4
    exact (hcP4.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod := (tendsto_pow_three_mul_gFun_zero.mul hrem_tendsto).div hP4_tendsto (pow_ne_zero 4 hc_ne)
  have hlim0 : (2 * 0 : ℂ) / c ^ 4 = 0 := by simp
  rw [hlim0] at hprod
  -- On a small punctured ball around 0, P t w ≠ 0 so Lfun t w - gFun w matches the quotient
  have hP_ne : ∀ᶠ w in 𝓝[≠] 0, P t w ≠ 0 := by
    have hopen : IsOpen {w : ℂ | P t w ≠ 0} := isOpen_ne_fun hPdiff.continuous continuous_const
    exact nhdsWithin_le_nhds (hopen.mem_nhds hc_ne)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hP_ne] with w _ hPw
  dsimp only [Pi.div_apply, Pi.mul_apply]
  rw [Lfun_eq_gFun_mul t w]
  have hdiff : gFun w * ((Cconst t) ^ 6 * P t (2 * w) / (P t w) ^ 4) - gFun w =
      gFun w * (((Cconst t) ^ 6 * P t (2 * w) - (P t w) ^ 4) / (P t w) ^ 4) := by
    field_simp [pow_ne_zero 4 hPw]
  rw [hdiff, hrem_eq w]
  ring

/-! ### Part 4: The doubly periodic sum `R(w) = ∑'_{n : ℤ} g(w - n*t)` -/

noncomputable def Rfun (t : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℤ, gFun (w - (n : ℂ) * (t : ℂ))

lemma gFun_neg (u : ℂ) : gFun (-u) = -gFun u := by
  unfold gFun
  rw [Complex.exp_neg]
  set e : ℂ := Complex.exp u
  have he0 : e ≠ 0 := Complex.exp_ne_zero u
  by_cases h1 : e = 1
  · rw [h1]; simp
  · have h1a : 1 - e ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h1b : 1 - e⁻¹ ≠ 0 := by
      intro h0
      apply h1
      have : e * (1 - e⁻¹) = 0 := by rw [h0, mul_zero]
      rw [mul_sub, mul_one, mul_inv_cancel₀ he0] at this
      exact sub_eq_zero.mp this
    field_simp [he0, h1a, h1b]
    ring

lemma gFun_add_two_pi_I (u : ℂ) : gFun (u + 2 * (Real.pi : ℂ) * I) = gFun u := by
  unfold gFun
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma norm_gFun_le_of_re_le {u : ℂ} (hu : Real.exp u.re ≤ 1 / 2) :
    ‖gFun u‖ ≤ 16 * Real.exp u.re := by
  unfold gFun
  rw [norm_div, norm_mul, norm_neg, Complex.norm_exp, norm_pow]
  have h1 : ‖1 + Complex.exp u‖ ≤ 2 := by
    calc ‖1 + Complex.exp u‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp u‖ := norm_add_le _ _
      _ = 1 + Real.exp u.re := by rw [norm_one, Complex.norm_exp]
      _ ≤ 2 := by linarith
  have h2 : (1 / 2 : ℝ) ≤ ‖1 - Complex.exp u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Complex.exp u)
    rw [norm_one, Complex.norm_exp] at this
    linarith
  have h2pow : (1 / 8 : ℝ) ≤ ‖1 - Complex.exp u‖ ^ 3 := by
    have : (1 / 2 : ℝ) ^ 3 ≤ ‖1 - Complex.exp u‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
  have hden_pos : 0 < ‖1 - Complex.exp u‖ ^ 3 := by linarith
  rw [div_le_iff₀ hden_pos]
  have hexp_pos : 0 < Real.exp u.re := Real.exp_pos _
  calc Real.exp u.re * ‖1 + Complex.exp u‖
      ≤ Real.exp u.re * 2 := by gcongr
    _ = 16 * Real.exp u.re * (1 / 8) := by ring
    _ ≤ 16 * Real.exp u.re * ‖1 - Complex.exp u‖ ^ 3 := by gcongr

lemma norm_gFun_le_of_abs_re {u : ℂ} (hu : Real.exp (-|u.re|) ≤ 1 / 2) :
    ‖gFun u‖ ≤ 16 * Real.exp (-|u.re|) := by
  by_cases hre : u.re ≤ 0
  · have habs : -|u.re| = u.re := by rw [abs_of_nonpos hre, neg_neg]
    rw [habs] at hu ⊢
    exact norm_gFun_le_of_re_le hu
  · push Not at hre
    have habs : -|u.re| = (-u).re := by rw [abs_of_pos hre, Complex.neg_re]
    rw [habs] at hu ⊢
    have hneg : ‖gFun u‖ = ‖gFun (-u)‖ := by rw [gFun_neg, norm_neg]
    rw [hneg]
    exact norm_gFun_le_of_re_le hu

lemma exp_neg_half_lt_half {t : ℝ} (ht : 2 < t) : Real.exp (-t / 2) ≤ 1 / 2 := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
  have h2 : 2 ≤ Real.exp (t / 2) := by linarith
  have h3 : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by
    rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
  rw [h3, one_div]
  exact inv_anti₀ (by norm_num) h2

lemma summable_int_geom {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => (Real.exp (-t)) ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hq : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · simpa using summable_geometric_of_lt_one (Real.exp_pos _).le hq
  · simpa using summable_geometric_of_lt_one (Real.exp_pos _).le hq

lemma norm_gFun_sub_le {t : ℝ} (ht : 2 < t) {M : ℕ} {w : ℂ} (hw : |w.re| ≤ ((M : ℝ) + 1 / 2) * t)
    {n : ℤ} (hn : M < n.natAbs) :
    ‖gFun (w - (n : ℂ) * (t : ℂ))‖ ≤
      (16 * Real.exp (((M : ℝ) + 1 / 2) * t)) * (Real.exp (-t)) ^ n.natAbs := by
  have ht0 : 0 < t := by linarith
  have hre_eq : (w - (n : ℂ) * (t : ℂ)).re = w.re - (n : ℝ) * t := by simp
  have habs_n : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hge : ((n.natAbs : ℝ) - ((M : ℝ) + 1 / 2)) * t ≤ |(w - (n : ℂ) * (t : ℂ)).re| := by
    rw [hre_eq]
    have htri : |(n : ℝ) * t| - |w.re| ≤ |w.re - (n : ℝ) * t| := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) * t) w.re
      rwa [abs_sub_comm] at this
    rw [abs_mul, habs_n, abs_of_pos ht0] at htri
    nlinarith
  have hM1 : (M : ℝ) + 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
  have hge_half : t / 2 ≤ |(w - (n : ℂ) * (t : ℂ)).re| := by nlinarith
  have hexp_half : Real.exp (-|(w - (n : ℂ) * (t : ℂ)).re|) ≤ 1 / 2 := by
    calc Real.exp (-|(w - (n : ℂ) * (t : ℂ)).re|)
        ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := exp_neg_half_lt_half ht
  calc ‖gFun (w - (n : ℂ) * (t : ℂ))‖
      ≤ 16 * Real.exp (-|(w - (n : ℂ) * (t : ℂ)).re|) := norm_gFun_le_of_abs_re hexp_half
    _ ≤ 16 * Real.exp (-(((n.natAbs : ℝ) - ((M : ℝ) + 1 / 2)) * t)) := by
        gcongr
    _ = (16 * Real.exp (((M : ℝ) + 1 / 2) * t)) * (Real.exp (-t)) ^ n.natAbs := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; ring

lemma summable_Rfun_clean {t : ℝ} (ht : 2 < t) (w : ℂ) :
    Summable (fun n : ℤ => gFun (w - (n : ℂ) * (t : ℂ))) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (|w.re| / t)
  have hw : |w.re| ≤ ((M : ℝ) + 1 / 2) * t := by
    have : |w.re| < (M : ℝ) * t := (div_lt_iff₀ ht0).mp hM
    nlinarith
  have hmaj : Summable (fun n : ℤ => (16 * Real.exp (((M : ℝ) + 1 / 2) * t)) * (Real.exp (-t)) ^ n.natAbs) :=
    (summable_int_geom ht0).mul_left _
  refine Summable.of_norm_bounded_eventually hmaj ?_
  rw [Filter.eventually_cofinite]
  refine (Finset.Icc (-(M : ℤ)) (M : ℤ)).finite_toSet.subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hn ⊢
  by_contra hnot
  have hgt : M < n.natAbs := by omega
  exact hn (norm_gFun_sub_le ht hw hgt)

lemma Rfun_add_t {t : ℝ} (w : ℂ) : Rfun t (w + (t : ℂ)) = Rfun t w := by
  unfold Rfun
  have h := (Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ => gFun (w - (n : ℂ) * (t : ℂ)))
  rw [← h]
  refine tsum_congr fun n => ?_
  congr 1; simp; ring

lemma Rfun_add_two_pi_I (t : ℝ) (w : ℂ) :
    Rfun t (w + 2 * (Real.pi : ℂ) * I) = Rfun t w := by
  unfold Rfun
  refine tsum_congr fun n => ?_
  have : w + 2 * (Real.pi : ℂ) * I - (n : ℂ) * (t : ℂ) =
      (w - (n : ℂ) * (t : ℂ)) + 2 * (Real.pi : ℂ) * I := by ring
  rw [this, gFun_add_two_pi_I]

lemma differentiableAt_gFun {u : ℂ} (hu : Complex.exp u ≠ 1) : DifferentiableAt ℂ gFun u := by
  unfold gFun
  refine (((Complex.differentiable_exp.neg).mul
    ((differentiable_const 1).add Complex.differentiable_exp)).differentiableAt).div
    ((((differentiable_const 1).sub Complex.differentiable_exp).pow 3).differentiableAt)
    (pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hu)))

lemma differentiableAt_Rfun {t : ℝ} (ht : 2 < t) {w₀ : ℂ} (hw₀ : ¬ inLattice t w₀) :
    DifferentiableAt ℂ (Rfun t) w₀ := by
  have ht0 : 0 < t := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (|w₀.re| / t)
  have hre0 : |w₀.re| < (M : ℝ) * t := (div_lt_iff₀ ht0).mp hM
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_not_inLattice ht0) w₀ hw₀
  set r : ℝ := min r₁ (t / 2)
  have hr : 0 < r := lt_min hr₁ (by linarith)
  set U : Set ℂ := Metric.ball w₀ r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_mem : U ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hr
  have hU_re : ∀ w ∈ U, |w.re| ≤ ((M : ℝ) + 1 / 2) * t := fun w hw => by
    have hnorm_lt : ‖w - w₀‖ < r := by simpa [U, Metric.mem_ball, Complex.dist_eq] using hw
    have hd : |w.re - w₀.re| < t / 2 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm (w - w₀)) (lt_of_lt_of_le hnorm_lt (min_le_right r₁ (t / 2)))
    have : |w.re| ≤ |w₀.re| + |w.re - w₀.re| := by
      have := abs_add_le w₀.re (w.re - w₀.re); simpa using this
    linarith
  have hU_nlat : ∀ w ∈ U, ¬ inLattice t w := fun w hw =>
    hball₁ (Metric.ball_subset_ball (min_le_left r₁ (t / 2)) hw)
  -- Split Rfun into finite core `|n| ≤ M` and infinite tail `M < n.natAbs`
  set S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsplit : ∀ w ∈ U, Rfun t w =
      (∑ n ∈ S, gFun (w - (n : ℂ) * (t : ℂ))) +
      ∑' n : {n : ℤ // n ∉ (S : Set ℤ)}, gFun (w - (n.1 : ℂ) * (t : ℂ)) := fun w _ => by
    unfold Rfun
    exact (summable_Rfun_clean ht w).sum_add_tsum_compl.symm
  have hcore : DifferentiableOn ℂ (fun w => ∑ n ∈ S, gFun (w - (n : ℂ) * (t : ℂ))) U := by
    refine DifferentiableOn.fun_sum fun n _ => fun w hw => ?_
    refine (DifferentiableAt.comp w (differentiableAt_gFun ?_)
      (differentiableAt_id.sub (differentiableAt_const _))).differentiableWithinAt
    intro hexp
    dsimp only [Pi.sub_apply, id_eq] at hexp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    exact hU_nlat w hw ⟨n, k, by linear_combination hk⟩
  have htail : DifferentiableOn ℂ
      (fun w => ∑' n : {n : ℤ // n ∉ (S : Set ℤ)}, gFun (w - (n.1 : ℂ) * (t : ℂ))) U := by
    have hmaj : Summable (fun n : {n : ℤ // n ∉ (S : Set ℤ)} =>
        (16 * Real.exp (((M : ℝ) + 1 / 2) * t)) * (Real.exp (-t)) ^ n.1.natAbs) :=
      ((summable_int_geom ht0).mul_left _).subtype _
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj ?_ hU_open ?_
    · intro n w hw
      refine (DifferentiableAt.comp w (differentiableAt_gFun ?_)
        (differentiableAt_id.sub (differentiableAt_const _))).differentiableWithinAt
      intro hexp
      dsimp only [Pi.sub_apply, id_eq] at hexp
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      exact hU_nlat w hw ⟨n.1, k, by linear_combination hk⟩
    · intro n w hw
      have hn : M < n.1.natAbs := by
        have hnot : n.1 ∉ S := n.2
        simp only [S, Finset.mem_Icc] at hnot
        omega
      exact norm_gFun_sub_le ht (hU_re w hw) hn
  have hsum_diff : DifferentiableOn ℂ (Rfun t) U :=
    (hcore.add htail).congr (fun w hw => hsplit w hw)
  exact hsum_diff.differentiableAt hU_mem

lemma tendsto_Rfun_sub_gFun_zero {t : ℝ} (ht : 2 < t) :
    Tendsto (fun w : ℂ => Rfun t w - gFun w) (𝓝[≠] 0) (𝓝 0) := by
  have ht0 : 0 < t := by linarith
  set U : Set ℂ := Metric.ball 0 (t / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  set R₀ : ℂ → ℂ := fun w => ∑' n : {n : ℤ // n ≠ 0}, gFun (w - (n.1 : ℂ) * (t : ℂ))
  have hR₀_eq : ∀ w : ℂ, Rfun t w - gFun w = R₀ w := fun w => by
    have h := (summable_Rfun_clean ht w).sum_add_tsum_compl (s := ({0} : Finset ℤ))
    have h0 : ∑ n ∈ ({0} : Finset ℤ), gFun (w - (n : ℂ) * (t : ℂ)) = gFun w := by simp
    rw [h0] at h
    unfold Rfun R₀
    have htail : ∑' n : ↥((({0} : Finset ℤ) : Set ℤ)ᶜ), gFun (w - (n.1 : ℂ) * (t : ℂ)) =
        ∑' n : {n : ℤ // n ≠ 0}, gFun (w - (n.1 : ℂ) * (t : ℂ)) := by
      let e : ↥((({0} : Finset ℤ) : Set ℤ)ᶜ) ≃ {n : ℤ // n ≠ 0} :=
        { toFun := fun n => ⟨n.1, by simpa using n.2⟩
          invFun := fun n => ⟨n.1, by simpa using n.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.tsum_eq (fun n : {n : ℤ // n ≠ 0} => gFun (w - (n.1 : ℂ) * (t : ℂ)))
    rw [← h, htail]
    ring
  have hR₀_diff : DifferentiableOn ℂ R₀ U := by
    have hmaj : Summable (fun n : {n : ℤ // n ≠ 0} =>
        (16 * Real.exp (((0 : ℕ) + 1 / 2) * t)) * (Real.exp (-t)) ^ n.1.natAbs) :=
      ((summable_int_geom ht0).mul_left _).subtype _
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj ?_ hU_open ?_
    · intro n w hw
      refine (DifferentiableAt.comp w (differentiableAt_gFun ?_)
        (differentiableAt_id.sub (differentiableAt_const _))).differentiableWithinAt
      intro hexp
      dsimp only [Pi.sub_apply, id_eq] at hexp
      have hre_ne : (w - (n.1 : ℂ) * (t : ℂ)).re ≠ 0 := by
        have hwre : |w.re| < t / 2 :=
          lt_of_le_of_lt (Complex.abs_re_le_norm w) (by simpa [U, Metric.mem_ball] using hw)
        have hn1 : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs n.2
        have hre : (w - (n.1 : ℂ) * (t : ℂ)).re = w.re - (n.1 : ℝ) * t := by simp
        rw [hre]
        intro h0
        have heq : |w.re| = |(n.1 : ℝ)| * t := by
          have : w.re = (n.1 : ℝ) * t := sub_eq_zero.mp h0
          rw [this, abs_mul, abs_of_pos ht0]
        nlinarith
      have hnorm := congrArg (fun z : ℂ => ‖z‖) hexp
      rw [Complex.norm_exp, norm_one] at hnorm
      exact hre_ne (Real.exp_injective (by rwa [Real.exp_zero]))
    · intro n w hw
      have hwre : |w.re| ≤ (((0 : ℕ) : ℝ) + 1 / 2) * t := by
        have := lt_of_le_of_lt (Complex.abs_re_le_norm w) (by simpa [U, Metric.mem_ball] using hw)
        linarith
      have hn : 0 < n.1.natAbs := Int.natAbs_pos.mpr n.2
      exact norm_gFun_sub_le ht hwre hn
  have hR₀_zero : R₀ 0 = 0 := by
    have hneg : R₀ 0 = -R₀ 0 := by
      dsimp [R₀]
      rw [← tsum_neg]
      let e : {n : ℤ // n ≠ 0} ≃ {n : ℤ // n ≠ 0} :=
        { toFun := fun n => ⟨-n.1, neg_ne_zero.mpr n.2⟩
          invFun := fun n => ⟨-n.1, neg_ne_zero.mpr n.2⟩
          left_inv := fun n => by ext; simp
          right_inv := fun n => by ext; simp }
      rw [← e.tsum_eq]
      refine tsum_congr fun n => ?_
      dsimp only [e, Equiv.coe_fn_mk]
      have h1 : 0 - ((-n.1 : ℤ) : ℂ) * (t : ℂ) = -(0 - (n.1 : ℂ) * (t : ℂ)) := by push_cast; ring
      rw [h1, gFun_neg]
    have : 2 * R₀ 0 = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hcont : ContinuousAt R₀ 0 :=
    (hR₀_diff.differentiableAt (Metric.ball_mem_nhds 0 (by linarith))).continuousAt
  have htend : Tendsto R₀ (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto R₀ (𝓝[≠] 0) (𝓝 (R₀ 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hR₀_zero] at h1
  exact htend.congr (fun w => (hR₀_eq w).symm)

/-! ### Part 5: Liouville's theorem gives `L = R` off the lattice -/

lemma Lfun_eq_Rfun {t : ℝ} (ht : 2 < t) {w : ℂ} (hw : ¬ inLattice t w) :
    Lfun t w = Rfun t w := by
  have ht0 : 0 < t := by linarith
  classical
  set F : ℂ → ℂ := fun z => if inLattice t z then 0 else Lfun t z - Rfun t z
  have hF_t : ∀ z : ℂ, F (z + (t : ℂ)) = F z := fun z => by
    dsimp [F]
    rw [if_congr (inLattice_add_t t z) rfl rfl]
    split_ifs
    · rfl
    · rw [Lfun_add_t ht0, Rfun_add_t]
  have hF_2pi : ∀ z : ℂ, F (z + 2 * (Real.pi : ℂ) * I) = F z := fun z => by
    dsimp [F]
    rw [if_congr (inLattice_add_two_pi_I t z) rfl rfl]
    split_ifs
    · rfl
    · rw [Lfun_add_two_pi_I, Rfun_add_two_pi_I]
  have hF_shift : ∀ (m k : ℤ) (z : ℂ),
      F (z + (m : ℂ) * (t : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * I)) = F z := by
    have hF_mt : ∀ (m : ℤ) (z : ℂ), F (z + (m : ℂ) * (t : ℂ)) = F z := by
      intro m
      induction m using Int.induction_on with
      | zero => intro z; simp
      | succ n ih =>
          intro z
          have h1 : z + (((n : ℤ) + 1 : ℤ) : ℂ) * (t : ℂ) = (z + ((n : ℤ) : ℂ) * (t : ℂ)) + (t : ℂ) := by
            push_cast; ring
          rw [h1, hF_t, ih]
      | pred n ih =>
          intro z
          have h1 := hF_t (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (t : ℂ))
          have h2 : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (t : ℂ) + (t : ℂ) = z + ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ) := by
            push_cast; ring
          rw [h2, ih] at h1
          exact h1.symm
    have hF_kpi : ∀ (k : ℤ) (z : ℂ), F (z + (k : ℂ) * (2 * (Real.pi : ℂ) * I)) = F z := by
      intro k
      induction k using Int.induction_on with
      | zero => intro z; simp
      | succ n ih =>
          intro z
          have h1 : z + (((n : ℤ) + 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) =
              (z + ((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I)) + 2 * (Real.pi : ℂ) * I := by
            push_cast; ring
          rw [h1, hF_2pi, ih]
      | pred n ih =>
          intro z
          have h1 := hF_2pi (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I))
          have h2 : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) + 2 * (Real.pi : ℂ) * I =
              z + ((-(n : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
            push_cast; ring
          rw [h2, ih] at h1
          exact h1.symm
    intro m k z
    rw [hF_kpi, hF_mt]
  have hF_zero : F 0 = 0 := by simp [F, inLattice_zero]
  have hF_diff_off : ∀ z : ℂ, ¬ inLattice t z → DifferentiableAt ℂ F z := fun z hz => by
    have heq : F =ᶠ[𝓝 z] fun u => Lfun t u - Rfun t u := by
      filter_upwards [(isOpen_not_inLattice ht0).mem_nhds hz] with u hu
      simp [F, hu]
    exact ((differentiableAt_Lfun ht0 hz).sub (differentiableAt_Rfun ht hz)).congr_of_eventuallyEq heq
  have hF_cont_zero : ContinuousAt F 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hF_zero]
    have hdiff : Tendsto (fun z : ℂ => (Lfun t z - gFun z) - (Rfun t z - gFun z)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_Lfun_sub_gFun_zero ht0).sub (tendsto_Rfun_sub_gFun_zero ht)
    refine hdiff.congr' ?_
    have hball : Metric.ball (0 : ℂ) (min t (2 * Real.pi)) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (lt_min ht0 (by positivity))
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz hz0
    have hnlat : ¬ inLattice t z := not_inLattice_of_small ht0 hz0 (by simpa [Metric.mem_ball] using hz)
    simp [F, hnlat]
  have hF_diff_zero : DifferentiableAt ℂ F 0 := by
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hF_cont_zero).differentiableAt
    have hball : Metric.ball (0 : ℂ) (min t (2 * Real.pi)) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (lt_min ht0 (by positivity))
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz hz0
    exact hF_diff_off z (not_inLattice_of_small ht0 hz0 (by simpa [Metric.mem_ball] using hz))
  have hF_diff : Differentiable ℂ F := fun z => by
    by_cases hz : inLattice t z
    · rcases hz with ⟨m, k, rfl⟩
      have hcomp : F = fun u => F (u + (-m : ℂ) * (t : ℂ) + (-k : ℂ) * (2 * (Real.pi : ℂ) * I)) := by
        ext u
        have := hF_shift (-m) (-k) u
        simpa using this.symm
      rw [hcomp]
      have harg : (m : ℂ) * (t : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * I) +
          (-m : ℂ) * (t : ℂ) + (-k : ℂ) * (2 * (Real.pi : ℂ) * I) = 0 := by ring
      refine DifferentiableAt.comp (g := F)
        (f := fun u => u + (-m : ℂ) * (t : ℂ) + (-k : ℂ) * (2 * (Real.pi : ℂ) * I)) _
        (by rwa [harg]) ?_
      exact ((differentiable_id.add (differentiable_const _)).add (differentiable_const _)).differentiableAt
    · exact hF_diff_off z hz
  -- Boundedness via compact fundamental rectangle
  set K : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ t ∧ 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi}
  have hK_compact : IsCompact K := by
    have hrect : K = Complex.equivRealProdCLM.symm '' (Set.Icc 0 t ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · intro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [hrect]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hF_bdd : Bornology.IsBounded (Set.range F) := by
    have hK_bdd : Bornology.IsBounded (F '' K) :=
      (hK_compact.image hF_diff.continuous).isBounded
    refine hK_bdd.subset ?_
    rintro _ ⟨z, rfl⟩
    set m : ℤ := ⌊z.re / t⌋
    set k : ℤ := ⌊z.im / (2 * Real.pi)⌋
    set z' : ℂ := z + (-(m : ℤ) : ℂ) * (t : ℂ) + (-(k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I)
    refine ⟨z', ?_, ?_⟩
    · have h2pi : 0 < 2 * Real.pi := by positivity
      have hre : z'.re = z.re - (m : ℝ) * t := by simp [z']; ring
      have him : z'.im = z.im - (k : ℝ) * (2 * Real.pi) := by simp [z']; ring
      have hm1 : (m : ℝ) * t ≤ z.re := (le_div_iff₀ ht0).mp (Int.floor_le _)
      have hm2 : z.re < ((m : ℝ) + 1) * t := (div_lt_iff₀ ht0).mp (Int.lt_floor_add_one _)
      have hk1 : (k : ℝ) * (2 * Real.pi) ≤ z.im := (le_div_iff₀ h2pi).mp (Int.floor_le _)
      have hk2 : z.im < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simpa [z'] using hF_shift (-m) (-k) z
  have hconst := hF_diff.apply_eq_apply_of_bounded hF_bdd w 0
  rw [hF_zero] at hconst
  simp only [F, hw, ↓reduceIte] at hconst
  exact sub_eq_zero.mp hconst

/-! ### Part 6: Evaluating at `w = 2πi / 3` to prove `bReal_cube_eq` -/

/-- Telescoping polynomial identity for `∑_{m=0}^{M-1} (m+1)² x^(m+1)`. -/
lemma one_sub_cube_mul_sum_sq_pow (x : ℂ) (M : ℕ) :
    (1 - x) ^ 3 * (∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1)) =
      x * (1 + x) - x ^ (M + 1) *
        ((((M + 1 : ℕ) : ℂ) ^ 2) - (2 * (M : ℂ) ^ 2 + 2 * (M : ℂ) - 1) * x + (M : ℂ) ^ 2 * x ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma tsum_sq_mul_pow {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1) = x * (1 + x) / (1 - x) ^ 3 := by
  have hsum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1)) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hx
    exact (summable_nat_add_iff 1).mpr h2
  have h1x : 1 - x ≠ 0 := by
    intro h0
    have : x = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hx
    exact lt_irrefl 1 hx
  have htend_partial : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1))
      atTop (𝓝 (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1))) :=
    hsum.hasSum.tendsto_sum_nat
  have hterm0 : ∀ k : ℕ, Tendsto (fun M : ℕ => (M : ℂ) ^ k * x ^ M) atTop (𝓝 0) := fun k => by
    have h := (summable_pow_mul_geometric_of_norm_lt_one (R := ℂ) k hx).tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop] at h
  have hrem0 : Tendsto (fun M : ℕ => x ^ (M + 1) *
      ((((M + 1 : ℕ) : ℂ) ^ 2) - (2 * (M : ℂ) ^ 2 + 2 * (M : ℂ) - 1) * x + (M : ℂ) ^ 2 * x ^ 2))
      atTop (𝓝 0) := by
    have h0 := hterm0 0
    have h1 := hterm0 1
    have h2 := hterm0 2
    have hcomb : Tendsto (fun M : ℕ =>
        (x - 2 * x ^ 2 + x ^ 3) * ((M : ℂ) ^ 2 * x ^ M) +
        (2 * x - 2 * x ^ 2) * ((M : ℂ) ^ 1 * x ^ M) +
        (x + x ^ 2) * ((M : ℂ) ^ 0 * x ^ M)) atTop (𝓝 0) := by
      simpa using (((h2.const_mul _).add (h1.const_mul _)).add (h0.const_mul _))
    refine hcomb.congr fun M => ?_
    push_cast; ring
  have hlim1 : Tendsto (fun M : ℕ => (1 - x) ^ 3 *
      (∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1)))
      atTop (𝓝 ((1 - x) ^ 3 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1))) :=
    htend_partial.const_mul _
  have hlim2 : Tendsto (fun M : ℕ => (1 - x) ^ 3 *
      (∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1)))
      atTop (𝓝 (x * (1 + x))) := by
    have h := tendsto_const_nhds (x := x * (1 + x)).sub hrem0
    rw [sub_zero] at h
    exact h.congr (fun M => (one_sub_cube_mul_sum_sq_pow x M).symm)
  have heq : (1 - x) ^ 3 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * x ^ (m + 1) = x * (1 + x) :=
    tendsto_nhds_unique hlim1 hlim2
  rw [eq_div_iff (pow_ne_zero 3 h1x), mul_comm]
  exact heq

lemma summable_chi3_divisors {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun c : (n : ℕ+) × {x // x ∈ (n : ℕ).divisorsAntidiagonal} =>
      (chi3 c.2.1.2 : ℂ) * ((c.2.1.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (c.2.1.1 * c.2.1.2)) := by
  have hnorm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg hq0] using hq1
  refine Summable.of_norm_bounded (g := fun c : (n : ℕ+) × {x // x ∈ (n : ℕ).divisorsAntidiagonal} =>
      ‖((c.2.1.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (c.2.1.1 * c.2.1.2)‖) ?_ ?_
  · exact (summable_divisorsAntidiagonal_aux_local hq0 hq1)
  · intro c
    rw [mul_assoc, norm_mul]
    have hchi : ‖(chi3 c.2.1.2 : ℂ)‖ ≤ 1 := by
      have : ‖(chi3 c.2.1.2 : ℂ)‖ = |(chi3 c.2.1.2 : ℝ)| := by
        rw [show (chi3 c.2.1.2 : ℂ) = ((chi3 c.2.1.2 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
          Real.norm_eq_abs]
      rw [this]
      exact abs_chi3_le_one _
    calc ‖(chi3 c.2.1.2 : ℂ)‖ * ‖((c.2.1.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (c.2.1.1 * c.2.1.2)‖
        ≤ 1 * ‖((c.2.1.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (c.2.1.1 * c.2.1.2)‖ := by gcongr
      _ = ‖((c.2.1.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (c.2.1.1 * c.2.1.2)‖ := one_mul _
where
  summable_divisorsAntidiagonal_aux_local {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
      Summable (fun c : (n : ℕ+) × {x // x ∈ (n : ℕ).divisorsAntidiagonal} =>
        ‖((c.2.1.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (c.2.1.1 * c.2.1.2)‖) := by
    have hnorm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg hq0] using hq1
    have hprod := (summable_prod_mul_pow (𝕜 := ℂ) 2 hnorm).norm
    exact sigmaAntidiagonalEquivProd.summable_iff.mpr hprod |>.congr fun c => by
      simp [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors]

lemma tsum_chi3_divisors_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ+, ∑' m : ℕ+, (chi3 (m : ℕ) : ℂ) * ((m : ℕ) : ℂ) ^ 2 *
        (q : ℂ) ^ ((k : ℕ) * (m : ℕ)) =
      ∑' N : ℕ+, ((divSum N : ℝ) : ℂ) * (q : ℂ) ^ (N : ℕ) := by
  have hsum_sig := summable_chi3_divisors hq0 hq1
  have hsum_prod : Summable (fun c : ℕ+ × ℕ+ =>
      (chi3 (c.2 : ℕ) : ℂ) * ((c.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ ((c.1 : ℕ) * (c.2 : ℕ))) := by
    rw [← sigmaAntidiagonalEquivProd.summable_iff]
    exact hsum_sig
  rw [← hsum_prod.tsum_prod]
  rw [← sigmaAntidiagonalEquivProd.tsum_eq]
  have hrew : (fun x : (n : ℕ+) × {p // p ∈ (n : ℕ).divisorsAntidiagonal} =>
      (chi3 ((sigmaAntidiagonalEquivProd x).2 : ℕ) : ℂ) *
        (((sigmaAntidiagonalEquivProd x).2 : ℕ) : ℂ) ^ 2 *
        (q : ℂ) ^ (((sigmaAntidiagonalEquivProd x).1 : ℕ) * ((sigmaAntidiagonalEquivProd x).2 : ℕ))) =
      fun c : (n : ℕ+) × {p // p ∈ (n : ℕ).divisorsAntidiagonal} =>
        (chi3 c.2.1.2 : ℂ) * ((c.2.1.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (c.2.1.1 * c.2.1.2) := by
    ext ⟨n, ⟨⟨a, b⟩, hab⟩⟩; rfl
  rw [hrew, hsum_sig.tsum_sigma]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  rw [(n : ℕ).divisorsAntidiagonal.sum_attach
    (fun x : ℕ × ℕ => (chi3 x.2 : ℂ) * ((x.2 : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (x.1 * x.2))]
  rw [Nat.sum_divisorsAntidiagonal
    (fun x y => (chi3 y : ℂ) * ((y : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (x * y))]
  have hsum_d : ∑ d ∈ (n : ℕ).divisors,
      (chi3 ((n : ℕ) / d) : ℂ) * ((((n : ℕ) / d : ℕ) : ℂ) ^ 2) * (q : ℂ) ^ (d * ((n : ℕ) / d)) =
      ∑ d ∈ (n : ℕ).divisors, (chi3 d : ℂ) * ((d : ℕ) : ℂ) ^ 2 * (q : ℂ) ^ (n : ℕ) := by
    refine Finset.sum_bij (fun d _ => (n : ℕ) / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), n.ne_zero⟩
    · intro d₁ hd₁ d₂ hd₂ hdiv
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hpos : 0 < (n : ℕ) / d₁ :=
        Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd₁))
          (Nat.pos_of_mem_divisors hd₁)
      have heq : d₁ * ((n : ℕ) / d₁) = d₂ * ((n : ℕ) / d₁) := by rw [h1, hdiv, h2]
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    · intro d hd
      refine ⟨(n : ℕ) / d,
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), n.ne_zero⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) n.ne_zero⟩
    · intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [hsum_d, ← Finset.sum_mul]
  congr 1
  unfold divSum
  push_cast
  rfl

noncomputable def wThird : ℂ := 2 * (Real.pi : ℂ) * I / 3
noncomputable def omega3 : ℂ := Complex.exp wThird

lemma wThird_not_inLattice (t : ℝ) : ¬ inLattice t wThird := by
  intro hlat
  rcases (inLattice_iff_re_im t wThird).mp hlat with ⟨_, ⟨k, hk⟩⟩
  have him : wThird.im = 2 * Real.pi / 3 := by
    unfold wThird; simp [div_eq_mul_inv]
  rw [him] at hk
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_eq : (k : ℝ) = 1 / 3 := by nlinarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (k : ℝ) < 1 := by linarith
  have hi0 : (0 : ℤ) < k := by exact_mod_cast hk0
  have hi1 : k < 1 := by exact_mod_cast hk1
  omega

lemma omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3 wThird
  rw [← Complex.exp_nat_mul]
  push_cast
  have : (3 : ℂ) * (2 * (Real.pi : ℂ) * I / 3) = 2 * (Real.pi : ℂ) * I := by ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  exact wThird_not_inLattice 1 ⟨0, k, by simp [hk]⟩

lemma omega3_cyc : 1 + omega3 + omega3 ^ 2 = 0 := by
  have : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by linear_combination omega3_cube
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr omega3_ne_one)

lemma omega3_sub_sq_ne_zero : omega3 - omega3 ^ 2 ≠ 0 := by
  intro h0
  have : omega3 * (1 - omega3) = 0 := by linear_combination h0
  have hω0 : omega3 ≠ 0 := Complex.exp_ne_zero _
  exact omega3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hω0)).symm

lemma exp_neg_wThird : Complex.exp (-wThird) = omega3 ^ 2 := by
  unfold omega3; rw [Complex.exp_neg]
  have hω0 : Complex.exp wThird ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hω0
  rw [mul_inv_cancel₀ hω0, show Complex.exp wThird * Complex.exp wThird ^ 2 = omega3 ^ 3 by
    unfold omega3; ring, omega3_cube]

lemma exp_two_wThird : Complex.exp (2 * wThird) = omega3 ^ 2 := by
  unfold omega3; rw [← Complex.exp_nat_mul]; simp

lemma exp_neg_two_wThird : Complex.exp (-(2 * wThird)) = omega3 := by
  rw [Complex.exp_neg, exp_two_wThird]
  have hω0 : omega3 ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero 2 hω0)
  rw [mul_inv_cancel₀ (pow_ne_zero 2 hω0), show omega3 ^ 2 * omega3 = omega3 ^ 3 by ring, omega3_cube]

lemma gFun_wThird : gFun wThird = (omega3 - omega3 ^ 2) / 9 := by
  unfold gFun
  change -omega3 * (1 + omega3) / (1 - omega3) ^ 3 = (omega3 - omega3 ^ 2) / 9
  have h1ω : 1 - omega3 ≠ 0 := sub_ne_zero.mpr (Ne.symm omega3_ne_one)
  rw [div_eq_div_iff (pow_ne_zero 3 h1ω) (by norm_num)]
  have h1 : -omega3 * (1 + omega3) * 9 = 9 := by linear_combination -9 * omega3 * omega3_cyc + 9 * omega3_cube
  have hsub : (1 - omega3) ^ 3 = 3 * (omega3 ^ 2 - omega3) := by linear_combination -omega3_cube
  have h2 : (omega3 - omega3 ^ 2) * (1 - omega3) ^ 3 = 9 := by
    rw [hsub]
    linear_combination -3 * omega3 ^ 2 * omega3_cyc + 9 * omega3_cube
  rw [h1, h2]

lemma omega3_chi3 (d : ℕ) : omega3 ^ (2 * d) - omega3 ^ d = -(omega3 - omega3 ^ 2) * (chi3 d : ℂ) := by
  have hmod : omega3 ^ d = omega3 ^ (d % 3) := by
    conv_lhs => rw [← Nat.div_add_mod d 3]
    rw [pow_add, pow_mul, omega3_cube, one_pow, one_mul]
  have hmod2 : omega3 ^ (2 * d) = (omega3 ^ (d % 3)) ^ 2 := by
    rw [mul_comm, pow_mul, hmod]
  rw [hmod2, hmod]
  unfold chi3
  have hr : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> simp [hr]
  linear_combination omega3 * omega3_cube

lemma Lfun_at_wThird {t : ℝ} (ht0 : 0 < t) :
    Lfun t wThird = ((omega3 - omega3 ^ 2) / 9) * ((bReal (Real.exp (-t)) : ℂ) ^ 3) := by
  have hq0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqnorm : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hq_exp : ∀ n : ℕ, Complex.exp (-((n + 1 : ℕ) : ℂ) * (t : ℂ)) = (Real.exp (-t) : ℂ) ^ (n + 1) := fun n => by
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hexp_shift : ∀ (z : ℂ) (n : ℕ),
      Complex.exp (z - ((n + 1 : ℕ) : ℂ) * (t : ℂ)) = Complex.exp z * (Real.exp (-t) : ℂ) ^ (n + 1) := fun z n => by
    rw [show z - ((n + 1 : ℕ) : ℂ) * (t : ℂ) = z + (-((n + 1 : ℕ) : ℂ) * (t : ℂ)) by ring,
      Complex.exp_add, hq_exp n]
  have hP_w₀_eq : P t (2 * wThird) = P t wThird := by
    unfold P pPlus
    have h1 : (fun n : ℕ => 1 - Complex.exp (2 * wThird - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) =
        fun n : ℕ => 1 - Complex.exp (-wThird - ((n + 1 : ℕ) : ℂ) * (t : ℂ)) := by
      ext n; rw [hexp_shift, hexp_shift, exp_two_wThird, exp_neg_wThird]
    have h2 : (fun n : ℕ => 1 - Complex.exp (-(2 * wThird) - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) =
        fun n : ℕ => 1 - Complex.exp (wThird - ((n + 1 : ℕ) : ℂ) * (t : ℂ)) := by
      ext n; rw [hexp_shift, hexp_shift, exp_neg_two_wThird]; rfl
    rw [h1, h2, mul_comm]
  have hterm_P : ∀ n : ℕ,
      (1 - Complex.exp (wThird - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) *
        (1 - Complex.exp (-wThird - ((n + 1 : ℕ) : ℂ) * (t : ℂ))) =
      (1 - (Real.exp (-t) : ℂ) ^ (3 * (n + 1))) / (1 - (Real.exp (-t) : ℂ) ^ (n + 1)) := fun n => by
    rw [hexp_shift, hexp_shift, exp_neg_wThird]
    have hden : 1 - (Real.exp (-t) : ℂ) ^ (n + 1) ≠ 0 := by
      intro h0
      have hn : ‖(Real.exp (-t) : ℂ) ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqnorm (Nat.succ_ne_zero n)
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hn; exact lt_irrefl 1 hn
    rw [eq_div_iff hden, show (Real.exp (-t) : ℂ) ^ (3 * (n + 1)) = ((Real.exp (-t) : ℂ) ^ (n + 1)) ^ 3 by
      rw [mul_comm, pow_mul]]
    change (1 - omega3 * (Real.exp (-t) : ℂ) ^ (n + 1)) * (1 - omega3 ^ 2 * (Real.exp (-t) : ℂ) ^ (n + 1)) *
      (1 - (Real.exp (-t) : ℂ) ^ (n + 1)) = 1 - ((Real.exp (-t) : ℂ) ^ (n + 1)) ^ 3
    linear_combination (-(Real.exp (-t) : ℂ) ^ (n + 1) * (1 - (Real.exp (-t) : ℂ) ^ (n + 1))) * omega3_cyc +
      (((Real.exp (-t) : ℂ) ^ (n + 1)) ^ 2 * (1 - (Real.exp (-t) : ℂ) ^ (n + 1))) * omega3_cube
  have hP_w₀_val : P t wThird = ∏' n : ℕ, ((1 - (Real.exp (-t) : ℂ) ^ (3 * (n + 1))) / (1 - (Real.exp (-t) : ℂ) ^ (n + 1))) := by
    unfold P pPlus
    have hm1 := multipliable_pPlus_shift ht0 wThird 0
    have hm2 := multipliable_pPlus_shift ht0 (-wThird) 0
    have hmul := (hm1.hasProd.mul hm2.hasProd).tprod_eq
    rw [← hmul]
    exact tprod_congr hterm_P
  have hC_val : Cconst t = ∏' n : ℕ, (1 - (Real.exp (-t) : ℂ) ^ (n + 1)) := by
    unfold Cconst pPlus
    refine tprod_congr fun n => ?_
    rw [hexp_shift 0 n, Complex.exp_zero, one_mul]
  have hb_eq : (Cconst t) ^ 2 / P t wThird = (bReal (Real.exp (-t)) : ℂ) := by
    have hmC : Multipliable (fun n : ℕ => (1 - (Real.exp (-t) : ℂ) ^ (n + 1))) := by
      have := multipliable_pPlus_shift ht0 0 0
      refine this.congr fun n => ?_
      rw [Nat.add_zero, hexp_shift 0 n, Complex.exp_zero, one_mul]
    have hmP : Multipliable (fun n : ℕ => (1 - (Real.exp (-t) : ℂ) ^ (3 * (n + 1))) / (1 - (Real.exp (-t) : ℂ) ^ (n + 1))) := by
      have hm1 := multipliable_pPlus_shift ht0 wThird 0
      have hm2 := multipliable_pPlus_shift ht0 (-wThird) 0
      exact (hm1.hasProd.mul hm2.hasProd).multipliable.congr hterm_P
    have hmbReal : Multipliable (bTerm (Real.exp (-t))) := by
      have hsum : Summable (fun k : ℕ => bTerm (Real.exp (-t)) k - 1) := by
        refine Summable.of_norm_bounded (g := fun k : ℕ => 3 * (Real.exp (-t)) ^ (k + 1)) ?_ ?_
        · exact ((summable_nat_add_iff 1).mpr
            (summable_geometric_of_lt_one hq0.le hq1)).mul_left 3
        · intro k
          dsimp [bTerm]
          have hx0 : 0 < (Real.exp (-t)) ^ (k + 1) := pow_pos hq0 _
          have hx1 : (Real.exp (-t)) ^ (k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
          have hpow3 : (Real.exp (-t)) ^ (3 * (k + 1)) = ((Real.exp (-t)) ^ (k + 1)) ^ 3 := by rw [mul_comm, pow_mul]
          have hden_pos : 0 < 1 - (Real.exp (-t)) ^ (3 * (k + 1)) := by
            rw [hpow3]; linarith [pow_lt_one₀ hx0.le hx1 (by norm_num : 3 ≠ 0)]
          have hle1 : (1 - (Real.exp (-t)) ^ (k + 1)) ^ 3 / (1 - (Real.exp (-t)) ^ (3 * (k + 1))) ≤ 1 := by
            rw [div_le_one hden_pos, hpow3]; nlinarith [sq_nonneg ((Real.exp (-t)) ^ (k + 1))]
          have hge : (1 - (Real.exp (-t)) ^ (k + 1)) ^ 3 ≤
              (1 - (Real.exp (-t)) ^ (k + 1)) ^ 3 / (1 - (Real.exp (-t)) ^ (3 * (k + 1))) := by
            rw [le_div_iff₀ hden_pos]
            have : 0 ≤ (Real.exp (-t)) ^ (3 * (k + 1)) := by positivity
            have : 0 ≤ (1 - (Real.exp (-t)) ^ (k + 1)) ^ 3 := by positivity
            nlinarith
          rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
          nlinarith [sq_nonneg ((Real.exp (-t)) ^ (k + 1))]
      simpa [add_sub_cancel] using multipliable_one_add_of_summable hsum.norm
    have hbC : HasProd (fun n : ℕ => ((bTerm (Real.exp (-t)) n : ℝ) : ℂ)) (bReal (Real.exp (-t)) : ℂ) :=
      hmbReal.hasProd.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
    have hP_ne : P t wThird ≠ 0 := by
      unfold P
      exact mul_ne_zero (pPlus_ne_zero ht0 (wThird_not_inLattice t))
        (pPlus_ne_zero ht0 (fun h => wThird_not_inLattice t ((inLattice_neg t wThird).mp h)))
    rw [div_eq_iff hP_ne]
    have hprod_eq : HasProd (fun n : ℕ => ((bTerm (Real.exp (-t)) n : ℝ) : ℂ) *
        ((1 - (Real.exp (-t) : ℂ) ^ (3 * (n + 1))) / (1 - (Real.exp (-t) : ℂ) ^ (n + 1))))
        ((bReal (Real.exp (-t)) : ℂ) * P t wThird) := by
      have hpP : HasProd (fun n : ℕ => (1 - (Real.exp (-t) : ℂ) ^ (3 * (n + 1))) /
          (1 - (Real.exp (-t) : ℂ) ^ (n + 1))) (P t wThird) := by
        rw [hP_w₀_val]; exact hmP.hasProd
      exact hbC.mul hpP
    have hprod_C2 : HasProd (fun n : ℕ => (1 - (Real.exp (-t) : ℂ) ^ (n + 1)) ^ 2) ((Cconst t) ^ 2) := by
      rw [hC_val]; exact hmC.hasProd.pow 2
    have hfun_eq : (fun n : ℕ => ((bTerm (Real.exp (-t)) n : ℝ) : ℂ) *
        ((1 - (Real.exp (-t) : ℂ) ^ (3 * (n + 1))) / (1 - (Real.exp (-t) : ℂ) ^ (n + 1)))) =
        fun n : ℕ => (1 - (Real.exp (-t) : ℂ) ^ (n + 1)) ^ 2 := by
      ext n
      dsimp [bTerm]
      push_cast
      have hd1 : 1 - (Real.exp (-t) : ℂ) ^ (n + 1) ≠ 0 := by
        intro h0
        have hn : ‖(Real.exp (-t) : ℂ) ^ (n + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqnorm (Nat.succ_ne_zero n)
        rw [(sub_eq_zero.mp h0).symm, norm_one] at hn; exact lt_irrefl 1 hn
      have hd3 : 1 - (Real.exp (-t) : ℂ) ^ (3 * (n + 1)) ≠ 0 := by
        intro h0
        have hn : ‖(Real.exp (-t) : ℂ) ^ (3 * (n + 1))‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqnorm (by omega)
        rw [(sub_eq_zero.mp h0).symm, norm_one] at hn; exact lt_irrefl 1 hn
      push_cast at hd1 hd3
      field_simp [hd1, hd3]
    rw [hfun_eq] at hprod_eq
    exact hprod_C2.unique hprod_eq
  rw [Lfun_eq_gFun_mul t wThird, gFun_wThird, hP_w₀_eq]
  have hP_ne : P t wThird ≠ 0 := by
    unfold P
    exact mul_ne_zero (pPlus_ne_zero ht0 (wThird_not_inLattice t))
      (pPlus_ne_zero ht0 (fun h => wThird_not_inLattice t ((inLattice_neg t wThird).mp h)))
  congr 1
  rw [← hb_eq, div_pow, ← pow_mul]
  field_simp [hP_ne]

lemma norm_omega3 : ‖omega3‖ = 1 := by
  unfold omega3 wThird
  rw [Complex.norm_exp]
  have : (2 * (Real.pi : ℂ) * I / 3).re = 0 := by simp [div_eq_mul_inv]
  rw [this, Real.exp_zero]

lemma Rfun_pair_series {ω q : ℂ} (hω : ‖ω‖ = 1) (hq : ‖q‖ < 1)
    (hω_chi : ∀ d : ℕ, ω ^ (2 * d) - ω ^ d = -(ω - ω ^ 2) * (chi3 d : ℂ)) (k : ℕ+) :
    -(∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (ω * q ^ (k : ℕ)) ^ (m + 1)) +
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (ω ^ 2 * q ^ (k : ℕ)) ^ (m + 1)) =
    -(ω - ω ^ 2) *
      ∑' m : ℕ+, (chi3 (m : ℕ) : ℂ) * ((m : ℕ) : ℂ) ^ 2 * q ^ ((k : ℕ) * (m : ℕ)) := by
  have hnorm_x : ‖ω * q ^ (k : ℕ)‖ < 1 := by
    rw [norm_mul, hω, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq k.ne_zero
  have hnorm_y : ‖ω ^ 2 * q ^ (k : ℕ)‖ < 1 := by
    rw [norm_mul, norm_pow, hω, one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq k.ne_zero
  have hsx : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) ^ 2 * (ω * q ^ (k : ℕ)) ^ (m + 1)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hnorm_x).comp_injective
      (add_left_injective 1)
  have hsy : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) ^ 2 * (ω ^ 2 * q ^ (k : ℕ)) ^ (m + 1)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hnorm_y).comp_injective
      (add_left_injective 1)
  have hpnat : ∑' m : ℕ+, (chi3 (m : ℕ) : ℂ) * ((m : ℕ) : ℂ) ^ 2 * q ^ ((k : ℕ) * (m : ℕ)) =
      ∑' m : ℕ, (chi3 (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * q ^ ((k : ℕ) * (m + 1)) :=
    tsum_pnat_eq_tsum_succ (f := fun m : ℕ => (chi3 m : ℂ) * (m : ℂ) ^ 2 * q ^ ((k : ℕ) * m))
  rw [neg_add_eq_sub, ← hsy.tsum_sub hsx, hpnat, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hchi := hω_chi (m + 1)
  calc ((m + 1 : ℕ) : ℂ) ^ 2 * (ω ^ (2 * (m + 1)) * q ^ ((k : ℕ) * (m + 1))) -
        ((m + 1 : ℕ) : ℂ) ^ 2 * (ω ^ (m + 1) * q ^ ((k : ℕ) * (m + 1)))
      = ((m + 1 : ℕ) : ℂ) ^ 2 * q ^ ((k : ℕ) * (m + 1)) *
          (ω ^ (2 * (m + 1)) - ω ^ (m + 1)) := by ring
    _ = ((m + 1 : ℕ) : ℂ) ^ 2 * q ^ ((k : ℕ) * (m + 1)) *
          (-(ω - ω ^ 2) * (chi3 (m + 1) : ℂ)) := by rw [hchi]
    _ = -(ω - ω ^ 2) *
          ((chi3 (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * q ^ ((k : ℕ) * (m + 1))) := by ring

lemma Rfun_pair_at_wThird {t : ℝ} (ht0 : 0 < t) (k : ℕ+) :
    gFun (wThird - ((k : ℕ) : ℂ) * (t : ℂ)) + gFun (wThird - -((k : ℕ) : ℂ) * (t : ℂ)) =
      -(omega3 - omega3 ^ 2) * ∑' m : ℕ+, (chi3 (m : ℕ) : ℂ) * ((m : ℕ) : ℂ) ^ 2 *
        (Real.exp (-t) : ℂ) ^ ((k : ℕ) * (m : ℕ)) := by
  have hq0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqnorm : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hxk : Complex.exp (wThird - ((k : ℕ) : ℂ) * (t : ℂ)) = omega3 * (Real.exp (-t) : ℂ) ^ (k : ℕ) := by
    rw [sub_eq_add_neg, Complex.exp_add]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hyk : Complex.exp (-wThird - ((k : ℕ) : ℂ) * (t : ℂ)) = omega3 ^ 2 * (Real.exp (-t) : ℂ) ^ (k : ℕ) := by
    rw [sub_eq_add_neg, Complex.exp_add, exp_neg_wThird]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hnorm_x : ‖omega3 * (Real.exp (-t) : ℂ) ^ (k : ℕ)‖ < 1 := by
    rw [norm_mul, norm_omega3, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hqnorm k.ne_zero
  have hnorm_y : ‖omega3 ^ 2 * (Real.exp (-t) : ℂ) ^ (k : ℕ)‖ < 1 := by
    rw [norm_mul, norm_pow, norm_omega3, one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hqnorm k.ne_zero
  have h1 : gFun (wThird - ((k : ℕ) : ℂ) * (t : ℂ)) =
      -∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (omega3 * (Real.exp (-t) : ℂ) ^ (k : ℕ)) ^ (m + 1) := by
    rw [tsum_sq_mul_pow hnorm_x]
    unfold gFun; rw [hxk, neg_mul, neg_div]
  have h2 : gFun (wThird - -((k : ℕ) : ℂ) * (t : ℂ)) =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (omega3 ^ 2 * (Real.exp (-t) : ℂ) ^ (k : ℕ)) ^ (m + 1) := by
    have harg : wThird - -((k : ℕ) : ℂ) * (t : ℂ) = -(-wThird - ((k : ℕ) : ℂ) * (t : ℂ)) := by ring
    rw [harg, gFun_neg, tsum_sq_mul_pow hnorm_y]
    unfold gFun; rw [hyk, neg_mul, neg_div, neg_neg]
  rw [h1, h2]
  exact Rfun_pair_series norm_omega3 hqnorm omega3_chi3 k

lemma Rfun_at_wThird {t : ℝ} (ht : 2 < t) :
    Rfun t wThird =
      ((omega3 - omega3 ^ 2) / 9) *
        (1 - 9 * ∑' N : ℕ+, ((divSum N : ℝ) : ℂ) * (Real.exp (-t) : ℂ) ^ (N : ℕ)) := by
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold Rfun
  rw [tsum_int_eq_zero_add_tsum_pnat (summable_Rfun_clean ht wThird)]
  simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_natCast, Int.cast_neg]
  rw [gFun_wThird]
  have hsum_pos : Summable (fun k : ℕ+ => gFun (wThird - ((k : ℕ) : ℂ) * (t : ℂ))) :=
    ((summable_Rfun_clean ht wThird).comp_injective
      (i := fun k : ℕ+ => ((k : ℕ) : ℤ)) (fun a b hab => by
        dsimp only at hab
        have : (a : ℕ) = (b : ℕ) := by exact_mod_cast hab
        exact PNat.coe_injective this)).congr (fun k => by simp)
  have hsum_neg : Summable (fun k : ℕ+ => gFun (wThird - -((k : ℕ) : ℂ) * (t : ℂ))) :=
    ((summable_Rfun_clean ht wThird).comp_injective
      (i := fun k : ℕ+ => -((k : ℕ) : ℤ)) (fun a b hab => by
        dsimp only at hab
        have : (a : ℕ) = (b : ℕ) := by exact_mod_cast neg_inj.mp hab
        exact PNat.coe_injective this)).congr (fun k => by simp)
  rw [add_assoc, ← hsum_pos.tsum_add hsum_neg]
  simp_rw [Rfun_pair_at_wThird ht0, tsum_mul_left]
  rw [tsum_chi3_divisors_eq hq0.le hq1]
  ring

lemma bReal_cube_eq (t : ℝ) (ht : 2 < t) :
    (bReal (Real.exp (-t))) ^ 3 =
      1 - 9 * ∑' N : ℕ+, (divSum N : ℝ) * (Real.exp (-t)) ^ (N : ℕ) := by
  have heq := Lfun_eq_Rfun ht (wThird_not_inLattice t)
  rw [Lfun_at_wThird (by linarith), Rfun_at_wThird ht] at heq
  have hfac_ne : (omega3 - omega3 ^ 2) / 9 ≠ 0 := div_ne_zero omega3_sub_sq_ne_zero (by norm_num)
  have hcancel := mul_left_cancel₀ hfac_ne heq
  have hreal_rhs : (1 - 9 * ∑' N : ℕ+, ((divSum N : ℝ) : ℂ) * (Real.exp (-t) : ℂ) ^ (N : ℕ)) =
      ((1 - 9 * ∑' N : ℕ+, (divSum N : ℝ) * (Real.exp (-t)) ^ (N : ℕ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal_rhs] at hcancel
  have hreal_lhs : ((bReal (Real.exp (-t)) : ℂ) ^ 3) = (((bReal (Real.exp (-t))) ^ 3 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal_lhs] at hcancel
  exact Complex.ofReal_injective hcancel

/-! ### Section 2: Coefficient extraction from `bReal_cube_eq` -/

def targetCoeff (n : ℕ) : ℚ :=
  if n = 0 then 1 else -9 * divSum n

/-- Elementary Bernoulli inequality for finite products `∏ (1 - x_i) ≥ 1 - ∑ x_i`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
    have hs : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) :=
      ih (fun i hi => hx0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hx1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    calc 1 - (x a + ∑ i ∈ s, x i)
        ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by nlinarith
      _ ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := by gcongr

/-- Polynomial numerator `∏_{k=1..N} (1 - X^k)^9`. -/
noncomputable def polyA (N : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ k) ^ 9

/-- Polynomial denominator `∏_{k=1..N} (1 - X^(3k))^3`. -/
noncomputable def polyD (N : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ (3 * k)) ^ 3

lemma polyD_mul_bTrunc_cube (N : ℕ) :
    (polyD N : PowerSeries ℚ) * (bTrunc N 1) ^ 3 = (polyA N : PowerSeries ℚ) := by
  change Polynomial.coeToPowerSeries.ringHom (polyD N) * (bTrunc N 1) ^ 3 =
    Polynomial.coeToPowerSeries.ringHom (polyA N)
  unfold polyD polyA bTrunc
  rw [map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have h1 : Polynomial.coeToPowerSeries.ringHom ((1 - Polynomial.X ^ (3 * k)) ^ 3) =
      (1 - X ^ (3 * k) : PowerSeries ℚ) ^ 3 := by simp [Polynomial.coeToPowerSeries.ringHom]
  have h2 : Polynomial.coeToPowerSeries.ringHom ((1 - Polynomial.X ^ k) ^ 9) =
      (1 - X ^ k : PowerSeries ℚ) ^ 9 := by simp [Polynomial.coeToPowerSeries.ringHom]
  rw [h1, h2, mul_pow, ← pow_mul, one_mul, mul_one]
  have hcc : constantCoeff (1 - X ^ (3 * k) : PowerSeries ℚ) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    norm_num
  have hcancel : (1 - X ^ (3 * k) : PowerSeries ℚ) ^ 3 * ((1 - X ^ (3 * k))⁻¹) ^ 3 = 1 := by
    rw [← mul_pow, PowerSeries.mul_inv_cancel _ hcc, one_pow]
  calc (1 - X ^ (3 * k) : PowerSeries ℚ) ^ 3 * ((1 - X ^ k) ^ (3 * 3) * (1 - X ^ (3 * k))⁻¹ ^ 3)
      = (1 - X ^ k) ^ 9 * ((1 - X ^ (3 * k)) ^ 3 * (1 - X ^ (3 * k))⁻¹ ^ 3) := by ring
    _ = (1 - X ^ k) ^ 9 := by rw [hcancel, mul_one]

/-- Tail bound for `bReal q ^ 3` vs `polyA N (q) / polyD N (q)`. -/
lemma bReal_cube_sub_poly_bound (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq : q < 1 / 10) :
    |(bReal q) ^ 3 - (Polynomial.aeval q (polyA N)) / (Polynomial.aeval q (polyD N))| ≤
      18 * q ^ (N + 1) := by
  have hq1 : q < 1 := by linarith
  have hf_bounds : ∀ k : ℕ, (1 - q ^ (k + 1)) ^ 3 ≤ bTerm q k ∧ bTerm q k ≤ 1 := by
    intro k
    have hx0 : 0 < q ^ (k + 1) := pow_pos hq0 _
    have hx1 : q ^ (k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
    have hpow3 : q ^ (3 * (k + 1)) = (q ^ (k + 1)) ^ 3 := by rw [mul_comm, pow_mul]
    have hden_pos : 0 < 1 - q ^ (3 * (k + 1)) := by
      rw [hpow3]
      have : (q ^ (k + 1)) ^ 3 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
      linarith
    have hden_le1 : 1 - q ^ (3 * (k + 1)) ≤ 1 := by
      have : 0 ≤ q ^ (3 * (k + 1)) := by positivity
      linarith
    constructor
    · dsimp [bTerm]
      rw [le_div_iff₀ hden_pos]
      have hnum_nn : 0 ≤ (1 - q ^ (k + 1)) ^ 3 := by positivity
      nlinarith
    · dsimp [bTerm]
      rw [div_le_one hden_pos, hpow3]
      nlinarith [sq_nonneg (q ^ (k + 1))]
  have hf_nn : ∀ k : ℕ, 0 ≤ bTerm q k := fun k => le_trans (by
    have : q ^ (k + 1) ≤ 1 := (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)).le
    positivity) (hf_bounds k).1
  have hsum_f : ∀ M : ℕ, Summable (fun k : ℕ => bTerm q (k + M) - 1) := fun M => by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 3 * q ^ (k + M + 1)) ?_ ?_
    · have hgeom := ((summable_nat_add_iff (M + 1)).mpr
        (summable_geometric_of_lt_one hq0.le hq1)).mul_left 3
      refine hgeom.congr fun k => ?_
      rw [Nat.add_assoc]
    · intro k
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hf_bounds (k + M)).2), neg_sub]
      have hx0 : 0 ≤ q ^ (k + M + 1) := by positivity
      have hx1 : q ^ (k + M + 1) ≤ 1 := (pow_lt_one₀ hq0.le hq1 (by omega)).le
      have h1 := (hf_bounds (k + M)).1
      nlinarith [sq_nonneg (q ^ (k + M + 1))]
  have hmult_f : Multipliable (bTerm q) := by
    have := multipliable_one_add_of_summable (hsum_f 0).norm
    simpa [add_sub_cancel] using this
  have hmult_f_shift : Multipliable (fun k : ℕ => bTerm q (k + N)) := by
    have := multipliable_one_add_of_summable (hsum_f N).norm
    simpa [add_sub_cancel] using this
  have hcube : (bReal q) ^ 3 = ∏' k : ℕ, (bTerm q k) ^ 3 :=
    (hmult_f.hasProd.pow 3).tprod_eq.symm
  have hmult_f3_shift : Multipliable (fun k : ℕ => (bTerm q (k + N)) ^ 3) :=
    (hmult_f_shift.hasProd.pow 3).multipliable
  have hsplit_prod : (∏ k ∈ Finset.range N, (bTerm q k) ^ 3) * (∏' k : ℕ, (bTerm q (k + N)) ^ 3) =
      ∏' k : ℕ, (bTerm q k) ^ 3 :=
    Multipliable.prod_mul_tprod_nat_mul' (f := fun k => (bTerm q k) ^ 3) (k := N) hmult_f3_shift
  rw [hcube, ← hsplit_prod]
  set pref := ∏ k ∈ Finset.range N, (bTerm q k) ^ 3
  set tail := ∏' k : ℕ, (bTerm q (k + N)) ^ 3
  have hpref_eq : pref = (Polynomial.aeval q (polyA N)) / (Polynomial.aeval q (polyD N)) := by
    unfold polyA polyD
    rw [map_prod, map_prod, ← Finset.prod_div_distrib]
    have hbij : ∏ k ∈ Finset.range N, (bTerm q k) ^ 3 =
        ∏ k ∈ Finset.Icc 1 N, ((1 - q ^ k) ^ 3 / (1 - q ^ (3 * k))) ^ 3 := by
      refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    dsimp only [pref]
    rw [hbij]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [div_pow, ← pow_mul]
  rw [hpref_eq]
  have hpref_nn : 0 ≤ pref := Finset.prod_nonneg fun k _ => pow_nonneg (hf_nn k) 3
  have hpref_le1 : pref ≤ 1 := Finset.prod_le_one (fun k _ => pow_nonneg (hf_nn k) 3)
    (fun k _ => pow_le_one₀ (hf_nn k) (hf_bounds k).2)
  have htail_le1 : tail ≤ 1 := by
    have hhp : HasProd (fun k : ℕ => (bTerm q (k + N)) ^ 3) tail := hmult_f3_shift.hasProd
    refine le_of_tendsto hhp.tendsto_prod_nat (Eventually.of_forall fun M => ?_)
    exact Finset.prod_le_one (fun k _ => pow_nonneg (hf_nn _) 3)
      (fun k _ => pow_le_one₀ (hf_nn _) (hf_bounds _).2)
  have htail_ge : 1 - 18 * q ^ (N + 1) ≤ tail := by
    have hhp : HasProd (fun k : ℕ => (bTerm q (k + N)) ^ 3) tail := hmult_f3_shift.hasProd
    refine ge_of_tendsto hhp.tendsto_prod_nat (Eventually.of_forall fun M => ?_)
    have hq9 : ∀ k : ℕ, 9 * q ^ (k + N + 1) ≤ 1 := fun k => by
      have hle : q ^ (k + N + 1) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      linarith [show q ^ 1 = q from pow_one q]
    have hstep : ∀ k : ℕ, 1 - 9 * q ^ (k + N + 1) ≤ (bTerm q (k + N)) ^ 3 := by
      intro k
      have h1 : (1 - q ^ (k + N + 1)) ^ 3 ≤ bTerm q (k + N) := (hf_bounds (k + N)).1
      have h2 : (1 - q ^ (k + N + 1)) ^ 9 ≤ (bTerm q (k + N)) ^ 3 := by
        have h9 : (1 - q ^ (k + N + 1)) ^ 9 = ((1 - q ^ (k + N + 1)) ^ 3) ^ 3 := by ring
        rw [h9]
        gcongr
        have : q ^ (k + N + 1) ≤ 1 := (pow_lt_one₀ hq0.le hq1 (by omega)).le
        exact pow_nonneg (by linarith) 3
      have h3 : 1 - 9 * q ^ (k + N + 1) ≤ (1 - q ^ (k + N + 1)) ^ 9 := by
        have hx0 : 0 ≤ q ^ (k + N + 1) := by positivity
        have hx1 : q ^ (k + N + 1) ≤ 1 := (pow_lt_one₀ hq0.le hq1 (by omega)).le
        have := one_sub_sum_le_prod_one_sub (Finset.range 9)
          (x := fun _ => q ^ (k + N + 1)) (fun _ _ => hx0) (fun _ _ => hx1)
        simpa using this
      linarith
    have hprod_ge : ∏ k ∈ Finset.range M, (1 - 9 * q ^ (k + N + 1)) ≤
        ∏ k ∈ Finset.range M, (bTerm q (k + N)) ^ 3 :=
      Finset.prod_le_prod (fun k _ => by linarith [hq9 k]) (fun k _ => hstep k)
    have hbern : 1 - ∑ k ∈ Finset.range M, 9 * q ^ (k + N + 1) ≤
        ∏ k ∈ Finset.range M, (1 - 9 * q ^ (k + N + 1)) :=
      one_sub_sum_le_prod_one_sub (Finset.range M) (fun k _ => by positivity) (fun k _ => hq9 k)
    have hsum_le : ∑ k ∈ Finset.range M, 9 * q ^ (k + N + 1) ≤ 18 * q ^ (N + 1) := by
      have hrew : ∑ k ∈ Finset.range M, 9 * q ^ (k + N + 1) =
          (9 * q ^ (N + 1)) * ∑ k ∈ Finset.range M, q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show k + N + 1 = (N + 1) + k by omega, pow_add]
        ring
      rw [hrew]
      have hgeom : ∑ k ∈ Finset.range M, q ^ k ≤ 2 := by
        rw [geom_sum_eq (ne_of_lt hq1)]
        have hqM : 0 ≤ q ^ M := by positivity
        have hden : 0 < 1 - q := by linarith
        have hnum : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
          have : q - 1 = -(1 - q) := by ring
          have : q ^ M - 1 = -(1 - q ^ M) := by ring
          rw [‹q ^ M - 1 = _›, ‹q - 1 = _›, neg_div_neg_eq]
        rw [hnum, div_le_iff₀ hden]
        linarith
      have h9pos : 0 ≤ 9 * q ^ (N + 1) := by positivity
      nlinarith
    linarith
  rw [← hpref_eq]
  have hdiff : pref * tail - pref = -(pref * (1 - tail)) := by ring
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hpref_nn, abs_of_nonneg (by linarith)]
  nlinarith

/-- If a polynomial `∑_{n=0}^N c_n q^n` is `O(q^{N+1})` on `(0, δ)`, all its coefficients vanish. -/
lemma poly_zero_of_bigO {N : ℕ} {c : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ q : ℝ, 0 < q → q < δ → |∑ n ∈ Finset.range (N + 1), c n * q ^ n| ≤ C * q ^ (N + 1)) :
    ∀ n ≤ N, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    by_contra hcn
    have hpos : 0 < |c n| := abs_pos.mpr hcn
    set M : ℝ := (∑ k ∈ Finset.Ico (n + 1) (N + 1), |c k|) + |C| + 1
    have hM : 0 < M := by
      have : 0 ≤ ∑ k ∈ Finset.Ico (n + 1) (N + 1), |c k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have : 0 ≤ |C| := abs_nonneg C
      linarith
    set q : ℝ := min (δ / 2) (min (1 / 2) (|c n| / (2 * M)))
    have hq0 : 0 < q := by
      refine lt_min (by linarith) (lt_min (by norm_num) (by positivity))
    have hqδ : q < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hq1 : q ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hqM : q ≤ |c n| / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsum_split : ∑ k ∈ Finset.range (N + 1), c k * q ^ k =
        c n * q ^ n + ∑ k ∈ Finset.Ico (n + 1) (N + 1), c k * q ^ k := by
      have h1 : Finset.range (N + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (N + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega)]
      rw [Finset.sum_range_succ]
      have hzero : ∑ k ∈ Finset.range n, c k * q ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih k hk (by omega), zero_mul]
      rw [hzero, zero_add]
    have hbound := h q hq0 hqδ
    rw [hsum_split] at hbound
    have htri : |c n * q ^ n| ≤ |c n * q ^ n + ∑ k ∈ Finset.Ico (n + 1) (N + 1), c k * q ^ k| +
        |∑ k ∈ Finset.Ico (n + 1) (N + 1), c k * q ^ k| := by
      have := abs_sub (c n * q ^ n + ∑ k ∈ Finset.Ico (n + 1) (N + 1), c k * q ^ k)
        (∑ k ∈ Finset.Ico (n + 1) (N + 1), c k * q ^ k)
      simpa using this
    have htail : |∑ k ∈ Finset.Ico (n + 1) (N + 1), c k * q ^ k| ≤
        (∑ k ∈ Finset.Ico (n + 1) (N + 1), |c k|) * q ^ (n + 1) := by
      calc |∑ k ∈ Finset.Ico (n + 1) (N + 1), c k * q ^ k|
          ≤ ∑ k ∈ Finset.Ico (n + 1) (N + 1), |c k * q ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico (n + 1) (N + 1), |c k| * q ^ (n + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow, abs_of_pos hq0]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0.le (by linarith) (Finset.mem_Ico.mp hk).1) (abs_nonneg _)
        _ = (∑ k ∈ Finset.Ico (n + 1) (N + 1), |c k|) * q ^ (n + 1) := by
            rw [Finset.sum_mul]
    have hC : C * q ^ (N + 1) ≤ |C| * q ^ (n + 1) := by
      calc C * q ^ (N + 1) ≤ |C| * q ^ (N + 1) := by gcongr; exact le_abs_self C
        _ ≤ |C| * q ^ (n + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0.le (by linarith) (by omega)) (abs_nonneg _)
    have hqn_pos : 0 < q ^ n := pow_pos hq0 n
    have hcomb : |c n| * q ^ n ≤ M * q * q ^ n := by
      have h1 : |c n * q ^ n| = |c n| * q ^ n := by rw [abs_mul, abs_pow, abs_of_pos hq0]
      have h2 : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
      rw [h2] at htail hC
      have h3 : (∑ k ∈ Finset.Ico (n + 1) (N + 1), |c k|) * (q * q ^ n) + |C| * (q * q ^ n) ≤
          M * q * q ^ n := by
        dsimp [M]
        nlinarith [mul_pos hq0 hqn_pos]
      linarith
    have hle : |c n| ≤ M * q := le_of_mul_le_mul_right hcomb hqn_pos
    have hMq : M * q ≤ |c n| / 2 := by
      calc M * q ≤ M * (|c n| / (2 * M)) := by gcongr
        _ = |c n| / 2 := by field_simp
    linarith

lemma summable_targetCoeff_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => (targetCoeff n : ℝ) * q ^ n) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => 9 * (n : ℝ) ^ 3 * q ^ n) ?_ ?_
  · have h3 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (r := q)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])
    simpa [mul_assoc] using h3.mul_left 9
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq0]
    simp only [targetCoeff, hn0, ↓reduceIte, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat,
      abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
    gcongr
    exact abs_divSum_le n

lemma tsum_targetCoeff_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, (targetCoeff n : ℝ) * q ^ n =
      1 - 9 * ∑' k : ℕ+, (divSum k : ℝ) * q ^ (k : ℕ) := by
  have hsum := summable_targetCoeff_mul_pow hq0 hq1
  rw [hsum.tsum_eq_zero_add]
  have h0 : (targetCoeff 0 : ℝ) * q ^ 0 = 1 := by simp [targetCoeff]
  rw [h0]
  have h1 : ∑' n : ℕ, (targetCoeff (n + 1) : ℝ) * q ^ (n + 1) =
      -9 * ∑' k : ℕ+, (divSum k : ℝ) * q ^ (k : ℕ) := by
    rw [← tsum_mul_left]
    have hrew : (fun n : ℕ => (targetCoeff (n + 1) : ℝ) * q ^ (n + 1)) =
        fun n : ℕ => -9 * ((divSum (n + 1) : ℝ) * q ^ (n + 1)) := by
      ext n; simp [targetCoeff, mul_assoc]
    rw [hrew]
    exact (tsum_pnat_eq_tsum_succ (f := fun k : ℕ => -9 * ((divSum k : ℝ) * q ^ k))).symm
  rw [h1]
  ring

lemma bReal_cube_sub_target_bound (N : ℕ) :
    ∃ C_rhs : ℝ, ∀ q : ℝ, 0 < q → q < min (Real.exp (-2)) (1 / 10) →
      |(bReal q) ^ 3 - ∑ k ∈ Finset.range (N + 1), (targetCoeff k : ℝ) * q ^ k| ≤
        C_rhs * q ^ (N + 1) := by
  have hsum_rhs_maj : Summable (fun k : ℕ => 9 * ((k + N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k) := by
    have h3 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (r := (1 / 2 : ℝ)) (by norm_num)
    have hshift : Summable (fun k : ℕ => ((k + (N + 1) : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (k + (N + 1))) :=
      h3.comp_injective (add_left_injective (N + 1))
    have hmul := (hshift.mul_left 9).mul_right ((1 / 2 : ℝ) ^ (N + 1))⁻¹
    refine hmul.congr fun k => ?_
    have hpow : (1 / 2 : ℝ) ^ (k + (N + 1)) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (N + 1) := pow_add _ _ _
    rw [hpow]
    have hne : (1 / 2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
    field_simp [hne]
    have hidx : k + (N + 1) = k + N + 1 := by omega
    rw [hidx]
  refine ⟨∑' k : ℕ, 9 * ((k + N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k, fun q hq0 hqδ => ?_⟩
  have hq_exp : q < Real.exp (-2) := lt_of_lt_of_le hqδ (min_le_left _ _)
  have hq_10 : q < 1 / 10 := lt_of_lt_of_le hqδ (min_le_right _ _)
  have hq_half : q ≤ 1 / 2 := by linarith
  have hq1 : q < 1 := by linarith
  have ht : 2 < -Real.log q := by
    have hlog : Real.log q < -2 := by
      have := Real.log_lt_log hq0 hq_exp
      rwa [Real.log_exp] at this
    linarith
  have hb := bReal_cube_eq (-Real.log q) ht
  rw [neg_neg, Real.exp_log hq0] at hb
  rw [hb, ← tsum_targetCoeff_eq hq0.le hq1]
  have hsum_all := summable_targetCoeff_mul_pow hq0.le hq1
  have hsplit := hsum_all.sum_add_tsum_nat_add (N + 1)
  have hsub : (∑' n : ℕ, (targetCoeff n : ℝ) * q ^ n) -
      ∑ k ∈ Finset.range (N + 1), (targetCoeff k : ℝ) * q ^ k =
      ∑' k : ℕ, (targetCoeff (k + (N + 1)) : ℝ) * q ^ (k + (N + 1)) := by
    linarith
  rw [hsub]
  have hsum_tail : Summable (fun k : ℕ => (targetCoeff (k + (N + 1)) : ℝ) * q ^ (k + (N + 1))) :=
    hsum_all.comp_injective (add_left_injective (N + 1))
  have hmaj : Summable (fun k : ℕ => (9 * ((k + N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k) * q ^ (N + 1)) :=
    hsum_rhs_maj.mul_right _
  calc |∑' k : ℕ, (targetCoeff (k + (N + 1)) : ℝ) * q ^ (k + (N + 1))|
      = ‖∑' k : ℕ, (targetCoeff (k + (N + 1)) : ℝ) * q ^ (k + (N + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(targetCoeff (k + (N + 1)) : ℝ) * q ^ (k + (N + 1))‖ :=
        norm_tsum_le_tsum_norm hsum_tail.norm
    _ ≤ ∑' k : ℕ, (9 * ((k + N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k) * q ^ (N + 1) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsum_tail.norm hmaj
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq0]
        have hne0 : k + (N + 1) ≠ 0 := by omega
        have htc : |(targetCoeff (k + (N + 1)) : ℝ)| ≤ 9 * ((k + N + 1 : ℕ) : ℝ) ^ 3 := by
          simp only [targetCoeff, hne0, ↓reduceIte, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat,
            abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
          have := abs_divSum_le (k + (N + 1))
          have hidx : k + (N + 1) = k + N + 1 := by omega
          rw [hidx] at this ⊢
          gcongr
        rw [pow_add]
        have hqk : q ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hq0.le hq_half k
        calc |(targetCoeff (k + (N + 1)) : ℝ)| * (q ^ k * q ^ (N + 1))
            ≤ (9 * ((k + N + 1 : ℕ) : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ k * q ^ (N + 1)) := by
                gcongr
          _ = (9 * ((k + N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k) * q ^ (N + 1) := by ring
    _ = (∑' k : ℕ, 9 * ((k + N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k) * q ^ (N + 1) := by
        rw [tsum_mul_right]

lemma coeff_bTrunc_one_cube (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    coeff n (bTrunc N 1 ^ 3) = -9 * divSum n := by
  set P : Polynomial ℚ :=
    ∑ k ∈ Finset.range (N + 1), Polynomial.C (coeff k (bTrunc N 1 ^ 3)) * Polynomial.X ^ k
  set E : Polynomial ℚ := polyA N - polyD N * P
  have hE_zero : ∀ k ≤ N, E.coeff k = 0 := by
    intro k hk
    have hcoeff_coe : ∀ Q : Polynomial ℚ, coeff k (Q : PowerSeries ℚ) = Q.coeff k := fun Q =>
      Polynomial.coeff_coe Q k
    rw [← hcoeff_coe E]
    have hE_ps : (E : PowerSeries ℚ) = (polyD N : PowerSeries ℚ) * (bTrunc N 1 ^ 3 - (P : PowerSeries ℚ)) := by
      dsimp [E]
      rw [Polynomial.coe_sub, Polynomial.coe_mul, ← polyD_mul_bTrunc_cube N]
      ring
    rw [hE_ps, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hab' : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hb_le : ab.2 ≤ N := by omega
    have hP_coeff : coeff ab.2 (P : PowerSeries ℚ) = coeff ab.2 (bTrunc N 1 ^ 3) := by
      rw [Polynomial.coeff_coe]
      dsimp [P]
      rw [Polynomial.finsetSum_coeff]
      simp [Polynomial.coeff_C_mul_X_pow, Finset.mem_range.mpr (by omega : ab.2 < N + 1)]
    rw [map_sub, hP_coeff, sub_self, mul_zero]
  set C_E : ℝ := ∑ k ∈ E.support, |(E.coeff k : ℝ)|
  set C_poly : ℝ := C_E / (1 / 2 : ℝ) ^ (3 * N)
  obtain ⟨C_rhs, hC_rhs⟩ := bReal_cube_sub_target_bound N
  set δ : ℝ := min (Real.exp (-2)) (1 / 10)
  have hδ : 0 < δ := lt_min (Real.exp_pos _) (by norm_num)
  have hbigO : ∀ q : ℝ, 0 < q → q < δ →
      |∑ k ∈ Finset.range (N + 1),
          ((coeff k (bTrunc N 1 ^ 3) - targetCoeff k : ℚ) : ℝ) * q ^ k| ≤
        (18 + C_poly + C_rhs) * q ^ (N + 1) := by
    intro q hq0 hqδ
    have hq_10 : q < 1 / 10 := lt_of_lt_of_le hqδ (min_le_right _ _)
    have hq1 : q < 1 := by linarith
    have h1 := bReal_cube_sub_poly_bound N hq0 hq_10
    have hD_ge : (1 / 2 : ℝ) ^ (3 * N) ≤ Polynomial.aeval q (polyD N) := by
      unfold polyD
      rw [map_prod]
      have hcard : (Finset.Icc 1 N).card = N := by simp
      have hpow : (1 / 2 : ℝ) ^ (3 * N) = ∏ _k ∈ Finset.Icc 1 N, ((1 / 2 : ℝ) ^ 3) := by
        rw [Finset.prod_const, hcard, ← pow_mul]
      rw [hpow]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp only [map_pow, map_sub, map_one, Polynomial.aeval_X]
      gcongr
      have : q ^ (3 * k) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      linarith [show q ^ 1 = q from pow_one q]
    have hD_pos : 0 < Polynomial.aeval q (polyD N) := lt_of_lt_of_le (by positivity) hD_ge
    have hE_bound : |Polynomial.aeval q E| ≤ C_E * q ^ (N + 1) := by
      rw [Polynomial.aeval_eq_sum_range]
      calc |∑ i ∈ Finset.range (E.natDegree + 1), (E.coeff i : ℝ) * q ^ i|
          = |∑ i ∈ E.support, (E.coeff i : ℝ) * q ^ i| := by
              congr 1
              symm
              refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
                (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) ?_
              intro i _ hi
              rw [Polynomial.notMem_support_iff.mp hi]
              simp
        _ ≤ ∑ i ∈ E.support, |(E.coeff i : ℝ) * q ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ E.support, |(E.coeff i : ℝ)| * q ^ (N + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_pow, abs_of_pos hq0]
            have hiN : N + 1 ≤ i := by
              by_contra hlt
              have hle : i ≤ N := by omega
              exact Polynomial.mem_support_iff.mp hi (hE_zero i hle)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hiN) (abs_nonneg _)
        _ = C_E * q ^ (N + 1) := by rw [← Finset.sum_mul]
    have h2 : |Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N) - Polynomial.aeval q P| ≤
        C_poly * q ^ (N + 1) := by
      have hdiff : Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N) - Polynomial.aeval q P =
          Polynomial.aeval q E / Polynomial.aeval q (polyD N) := by
        dsimp [E]
        rw [map_sub, map_mul]
        field_simp [hD_pos.ne']
      rw [hdiff, abs_div, abs_of_pos hD_pos]
      calc |Polynomial.aeval q E| / Polynomial.aeval q (polyD N)
          ≤ (C_E * q ^ (N + 1)) / (1 / 2 : ℝ) ^ (3 * N) := by gcongr
        _ = C_poly * q ^ (N + 1) := by dsimp [C_poly]; ring
    have h3 : |(bReal q) ^ 3 - ∑ k ∈ Finset.range (N + 1), (targetCoeff k : ℝ) * q ^ k| ≤
        C_rhs * q ^ (N + 1) := hC_rhs q hq0 hqδ
    have hP_eval : Polynomial.aeval q P =
        ∑ k ∈ Finset.range (N + 1), ((coeff k (bTrunc N 1 ^ 3) : ℚ) : ℝ) * q ^ k := by
      dsimp [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have hdiff_sum : ∑ k ∈ Finset.range (N + 1),
          ((coeff k (bTrunc N 1 ^ 3) - targetCoeff k : ℚ) : ℝ) * q ^ k =
        (Polynomial.aeval q P - Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N)) +
        (Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N) - (bReal q) ^ 3) +
        ((bReal q) ^ 3 - ∑ k ∈ Finset.range (N + 1), (targetCoeff k : ℝ) * q ^ k) := by
      rw [hP_eval]
      have : ∑ k ∈ Finset.range (N + 1),
          ((coeff k (bTrunc N 1 ^ 3) - targetCoeff k : ℚ) : ℝ) * q ^ k =
          (∑ k ∈ Finset.range (N + 1), ((coeff k (bTrunc N 1 ^ 3) : ℚ) : ℝ) * q ^ k) -
          (∑ k ∈ Finset.range (N + 1), (targetCoeff k : ℝ) * q ^ k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [this]; ring
    rw [hdiff_sum]
    have h1' : |Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N) - (bReal q) ^ 3| ≤
        18 * q ^ (N + 1) := by rwa [abs_sub_comm]
    have h2' : |Polynomial.aeval q P - Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N)| ≤
        C_poly * q ^ (N + 1) := by rwa [abs_sub_comm]
    have htri := abs_add_le
      ((Polynomial.aeval q P - Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N)) +
       (Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N) - (bReal q) ^ 3))
      ((bReal q) ^ 3 - ∑ k ∈ Finset.range (N + 1), (targetCoeff k : ℝ) * q ^ k)
    have htri2 := abs_add_le
      (Polynomial.aeval q P - Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N))
      (Polynomial.aeval q (polyA N) / Polynomial.aeval q (polyD N) - (bReal q) ^ 3)
    linarith
  have hzero := poly_zero_of_bigO hδ hbigO n hnN
  have hq : coeff n (bTrunc N 1 ^ 3) - targetCoeff n = 0 := by exact_mod_cast hzero
  have htc : targetCoeff n = -9 * divSum n := by simp [targetCoeff, show n ≠ 0 by omega]
  linarith

/-! ### Completing Section 1: Explicit formula for `a n` and proof of `main` -/

lemma a_eq (n : ℕ) (hn : 1 ≤ n) :
    a n = if 3 ∣ n then 0 else divSum n := by
  unfold a
  rw [map_sub]
  have h1 : coeff n (bTrunc n 1 ^ 3) = -9 * divSum n :=
    coeff_bTrunc_one_cube n n hn le_rfl
  have h3 : coeff n (bTrunc n 3 ^ 3) =
      if 3 ∣ n then coeff (n / 3) (bTrunc n 1 ^ 3) else 0 := by
    rw [← expand_three_bTrunc n, ← map_pow, PowerSeries.coeff_expand]
  rw [h1, h3]
  split_ifs with h3n
  · rcases h3n with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have hdiv : 3 * m / 3 = m := by omega
    rw [hdiv, coeff_bTrunc_one_cube (3 * m) m hm (by omega), divSum_three_mul hm]
    ring
  · ring

lemma main_proof :
    a 1 = 1 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n) ∧
      (∀ e : ℕ, 1 ≤ e → a (3 ^ e) = 0) ∧
      (∀ p e : ℕ, p.Prime → p % 3 = 1 → 1 ≤ e →
        a (p ^ e) = (((p : ℚ) ^ 2) ^ (e + 1) - 1) / ((p : ℚ) ^ 2 - 1)) ∧
      (∀ p e : ℕ, p.Prime → p % 3 = 2 → 1 ≤ e →
        a (p ^ e) = (1 - (-(p : ℚ) ^ 2) ^ (e + 1)) / ((p : ℚ) ^ 2 + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq 1 le_rfl]
    simp [divSum_one]
  · intro m n hm hn hcop
    rw [a_eq (m * n) (Nat.mul_pos hm hn), a_eq m hm, a_eq n hn]
    have hdvd : 3 ∣ m * n ↔ 3 ∣ m ∨ 3 ∣ n := Nat.prime_three.dvd_mul
    by_cases h3m : 3 ∣ m
    · have h3mn : 3 ∣ m * n := hdvd.mpr (Or.inl h3m)
      simp [h3m, h3mn]
    · by_cases h3n : 3 ∣ n
      · have h3mn : 3 ∣ m * n := hdvd.mpr (Or.inr h3n)
        simp [h3n, h3mn]
      · have h3mn : ¬ 3 ∣ m * n := fun h => (hdvd.mp h).elim h3m h3n
        simp [h3m, h3n, h3mn, divSum_mul_coprime hcop]
  · intro e he
    rw [a_eq (3 ^ e) (Nat.one_le_pow e 3 (by norm_num))]
    have h3 : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
    simp [h3]
  · intro p e hp hp1 he
    have hp3 : ¬ 3 ∣ p := by omega
    have h3pe : ¬ 3 ∣ p ^ e := fun h => hp3 (Nat.prime_three.dvd_of_dvd_pow h)
    rw [a_eq (p ^ e) (Nat.one_le_pow e p hp.pos)]
    simp only [h3pe, ↓reduceIte, divSum, Nat.divisors_prime_pow hp, Finset.sum_map,
      Function.Embedding.coeFn_mk]
    have hchi : chi3 p = 1 := by simp [chi3, hp1]
    have hsum : ∑ k ∈ Finset.range (e + 1), chi3 (p ^ k) * ((p ^ k : ℕ) : ℚ) ^ 2 =
        ∑ k ∈ Finset.range (e + 1), ((p : ℚ) ^ 2) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [chi3_pow, hchi, one_pow, one_mul]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hsum]
    have hp2 : (p : ℚ) ^ 2 ≠ 1 := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    rw [geom_sum_eq hp2]
  · intro p e hp hp2 he
    have hp3 : ¬ 3 ∣ p := by omega
    have h3pe : ¬ 3 ∣ p ^ e := fun h => hp3 (Nat.prime_three.dvd_of_dvd_pow h)
    rw [a_eq (p ^ e) (Nat.one_le_pow e p hp.pos)]
    simp only [h3pe, ↓reduceIte, divSum, Nat.divisors_prime_pow hp, Finset.sum_map,
      Function.Embedding.coeFn_mk]
    have hchi : chi3 p = -1 := by simp [chi3, hp2]
    have hsum : ∑ k ∈ Finset.range (e + 1), chi3 (p ^ k) * ((p ^ k : ℕ) : ℚ) ^ 2 =
        ∑ k ∈ Finset.range (e + 1), (-(p : ℚ) ^ 2) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [chi3_pow, hchi]
      push_cast
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
      congr 1; ring
    rw [hsum]
    have hne : (-(p : ℚ) ^ 2) ≠ 1 := by
      have : (0 : ℚ) ≤ (p : ℚ) ^ 2 := sq_nonneg _
      linarith
    rw [geom_sum_eq hne]
    have hden : (p : ℚ) ^ 2 + 1 ≠ 0 := by positivity
    have hden' : -(p : ℚ) ^ 2 - 1 ≠ 0 := by
      have : (0 : ℚ) ≤ (p : ℚ) ^ 2 := sq_nonneg _
      linarith
    field_simp
    ring

end OMA.S_oeis_a181905.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a181905.main :=
  OMA.S_oeis_a181905.Proof.main_proof
