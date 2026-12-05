import OMAStatements.S_arxiv_2610_33990

namespace OMA.R_arxiv_2610_33990_R1

private abbrev Tuple := Fin 6 → ℤ

private def weight : Fin 6 → ℕ := ![2, 2, 3, 3, 4, 6]

private def supportGcd (x : Tuple) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).gcd weight

/-- Section 2.2 normalizes by the effective weights, then fixes the
sign of the first nonzero coordinate of odd effective weight. -/
private def canonical (x : Tuple) : Prop :=
  let e (i : Fin 6) := weight i / supportGcd x
  (∀ p : ℕ, p.Prime → ∃ i : Fin 6, ¬ (p : ℤ) ^ e i ∣ x i) ∧
    ∀ i : Fin 6, x i ≠ 0 → Odd (e i) →
      (∀ j < i, x j = 0 ∨ Even (e j)) → 0 < x i

private def liesOnModuliSpace (x : Fin 6 → ℚ) : Prop :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  f ^ 2 = a ^ 3 * b ^ 3 / 108 - a ^ 3 * c ^ 2 / 18 - a * b ^ 2 * d ^ 2 / 24 -
    c * d ^ 3 / 6 + a * c * d * e / 2 + b * d ^ 2 * e / 4 - a * b * e ^ 2 / 4 - e ^ 3 / 2 ∧
  b ^ 3 / 8 + a ^ 2 * b / 384 - 3 * c ^ 2 / 4 + 3 * b * e / 16 + d ^ 2 / 256 -
    3 * c * d / 16 - a * e / 64 + f / 8 ≠ 0

/-- A rational point on the conic equivalent to splitting the
quaternion algebra with parameters `a` and `b`. -/
private def splits (a b : ℚ) : Prop :=
  ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u ^ 2 = a * v ^ 2 + b * w ^ 2

/-- Combine Table 1 with the descent criteria of Theorem 3.3 and
Proposition 3.5. All special strata other than the open `L₂` stratum
are fine. Their equations imply `ξ₀ = 0` or `ξ₂ = ξ₃ = 0`. -/
private def isFine (x : Fin 6 → ℚ) : Prop :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  let minor := a ^ 2 * b / 3 + a * e - d ^ 2
  if a = 0 ∨ (c = 0 ∧ d = 0) then True
  else if f = 0 ∧ minor = 0 then splits (-2 * a) (2 * (a * b - 3 * e))
  else minor = 0 ∨ splits (-minor) (-2 * a)

private def boundedPoints (B : ℝ) : Set Tuple :=
  {x | canonical x ∧ liesOnModuliSpace (fun i => (x i : ℚ)) ∧
    ∀ i : Fin 6, |(x i : ℝ)| ≤ B ^ weight i}

private noncomputable def fineProportion (B : ℝ) : ℝ :=
  let points := boundedPoints B
  let fine := points ∩ {x | isFine (fun i => (x i : ℚ))}
  (fine.ncard : ℝ) / (points.ncard : ℝ)

private def finePoints (B : ℝ) : Set Tuple :=
  boundedPoints B ∩ {x | isFine (fun i => (x i : ℚ))}

private noncomputable def totalCount (B : ℝ) : ℝ := (boundedPoints B).ncard

private noncomputable def fineCount (B : ℝ) : ℝ := (finePoints B).ncard

private theorem bounded_finite (B : ℝ) : (boundedPoints B).Finite := by
  choose N hN using fun i : Fin 6 => exists_nat_gt (B ^ weight i)
  apply (Set.finite_Icc (a := fun i => -(N i : ℤ)) (b := fun i => (N i : ℤ))).subset
  intro x hx
  change (∀ i, -(N i : ℤ) ≤ x i) ∧ (∀ i, x i ≤ (N i : ℤ))
  have hx' (i : Fin 6) : |(x i : ℝ)| ≤ (N i : ℝ) := (hx.2.2 i).trans (hN i).le
  constructor
  · intro i
    have h := (abs_le.mp (hx' i)).1
    exact_mod_cast h
  · intro i
    have h := (abs_le.mp (hx' i)).2
    exact_mod_cast h

private theorem fine_finite (B : ℝ) : (finePoints B).Finite :=
  (bounded_finite B).subset Set.inter_subset_left

private theorem bounded_mono {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    boundedPoints A ⊆ boundedPoints B := by
  rintro x ⟨hc, hm, hb⟩
  exact ⟨hc, hm, fun i => (hb i).trans (pow_le_pow_left₀ hA hAB _)⟩

private theorem total_mono {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    totalCount A ≤ totalCount B := by
  unfold totalCount
  exact_mod_cast Set.ncard_le_ncard (bounded_mono hA hAB) (bounded_finite B)

private theorem fine_mono {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    fineCount A ≤ fineCount B := by
  unfold fineCount finePoints
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ (bounded_mono hA hAB)) (fine_finite B)

private theorem fine_nonneg (B : ℝ) : 0 ≤ fineCount B := Nat.cast_nonneg _

private def distinguished : Tuple := ![0, 1, 0, 0, 0, 0]

private theorem distinguished_gcd : supportGcd distinguished = 2 := by decide

private theorem distinguished_canon : canonical distinguished := by
  change (∀ p : ℕ, p.Prime → ∃ i : Fin 6, ¬ (p : ℤ) ^ (weight i / supportGcd distinguished) ∣ distinguished i) ∧ _
  rw [distinguished_gcd]
  constructor
  · intro p hp
    refine ⟨1, ?_⟩
    change ¬ (p : ℤ) ^ 1 ∣ (1 : ℤ)
    rw [pow_one]
    exact fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
  · intro i hi _ _
    fin_cases i <;> first | exact (hi rfl).elim | exact (by norm_num : (0 : ℤ) < 1)

private theorem distinguished_mem {B : ℝ} (hB : 1 ≤ B) : distinguished ∈ boundedPoints B := by
  refine ⟨distinguished_canon, ?_, ?_⟩
  · have h0 : distinguished 0 = 0 := rfl
    have h1 : distinguished 1 = 1 := rfl
    have h2 : distinguished 2 = 0 := rfl
    have h3 : distinguished 3 = 0 := rfl
    have h4 : distinguished 4 = 0 := rfl
    have h5 : distinguished 5 = 0 := rfl
    norm_num [liesOnModuliSpace, h0, h1, h2, h3, h4, h5]
  · intro i
    have h := (pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hB (weight i))
    rw [one_pow] at h
    fin_cases i <;> norm_num [distinguished] <;> first | exact h | exact zero_le_one.trans h

private theorem total_pos {B : ℝ} (hB : 1 ≤ B) : 0 < totalCount B := by
  unfold totalCount
  exact_mod_cast (Set.ncard_pos (bounded_finite B)).2 ⟨distinguished, distinguished_mem hB⟩

private theorem dyadic_bracket {B : ℝ} {N : ℕ} (hB : (2 : ℝ) ^ N ≤ B) :
    ∃ n : ℕ, N ≤ n ∧ (2 : ℝ) ^ n ≤ B ∧ B < (2 : ℝ) ^ (n + 1) := by
  have hs : StrictMono (fun n : ℕ => (2 : ℝ) ^ n) := pow_right_strictMono₀ (by norm_num)
  have hex : ∃ n : ℕ, B < (2 : ℝ) ^ n := pow_unbounded_of_one_lt B (by norm_num)
  let t := Nat.find hex
  have ht : B < (2 : ℝ) ^ t := Nat.find_spec hex
  have hNt : N < t := hs.lt_iff_lt.mp (hB.trans_lt ht)
  refine ⟨t - 1, by omega, ?_, ?_⟩
  · by_contra! h
    have hc := Nat.find_min' hex h
    change t ≤ t - 1 at hc
    omega
  · rwa [show t - 1 + 1 = t by omega]

/-- The fine-point count, tested just at heights that are powers of two. -/
def H1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    c * totalCount ((2 : ℝ) ^ n) ≤ fineCount ((2 : ℝ) ^ n) * Real.sqrt (Real.log ((2 : ℝ) ^ n)) ∧
    fineCount ((2 : ℝ) ^ n) * Real.sqrt (Real.log ((2 : ℝ) ^ n)) ≤ C * totalCount ((2 : ℝ) ^ n)

/-- Only a doubling bound on the total count is needed to extend the
sampled comparison to all real heights. -/
def H2 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    totalCount ((2 : ℝ) ^ (n + 1)) ≤ D * totalCount ((2 : ℝ) ^ n)

/-- The paper's proposed order for the total count is stronger than H2. -/
theorem doubling_of_total_count_bounds (h : ∃ c C B₀ : ℝ, 0 < c ∧ 0 < C ∧
    1 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      c * (B ^ 8 * Real.log B) ≤ totalCount B ∧
      totalCount B ≤ C * (B ^ 8 * Real.log B)) : H2 := by
  obtain ⟨c, C, B₀, hc, hC, hB₀, hg⟩ := h
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt B₀ (show 1 < (2 : ℝ) by norm_num)
  refine ⟨512 * C / c, div_pos (by positivity) hc, max n₀ 1, ?_⟩
  intro n hn
  have hpow : Monotone (fun n : ℕ => (2 : ℝ) ^ n) :=
    (pow_right_strictMono₀ (show 1 < (2 : ℝ) by norm_num)).monotone
  have hL : B₀ ≤ (2 : ℝ) ^ n := hn₀.le.trans (hpow (by omega))
  have hU : B₀ ≤ (2 : ℝ) ^ (n + 1) := hL.trans (hpow (by omega))
  have hnpos : 1 ≤ n := by omega
  have hlog (k : ℕ) : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := Real.log_pow _ _
  have hlogGrow : Real.log ((2 : ℝ) ^ (n + 1)) ≤ 2 * Real.log ((2 : ℝ) ^ n) := by
    have hcN : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    rw [hlog, hlog]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcN (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  calc
    totalCount ((2 : ℝ) ^ (n + 1)) ≤ C * (((2 : ℝ) ^ (n + 1)) ^ 8 * Real.log ((2 : ℝ) ^ (n + 1))) := (hg _ hU).2
    _ ≤ C * (((2 : ℝ) ^ (n + 1)) ^ 8 * (2 * Real.log ((2 : ℝ) ^ n))) := by gcongr
    _ = 512 * C * (((2 : ℝ) ^ n) ^ 8 * Real.log ((2 : ℝ) ^ n)) := by
      rw [show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 from pow_succ _ _]
      ring
    _ = (512 * C / c) * (c * (((2 : ℝ) ^ n) ^ 8 * Real.log ((2 : ℝ) ^ n))) := by
      field_simp [hc.ne']
    _ ≤ (512 * C / c) * totalCount ((2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (hg _ hL).1 (by positivity)

private theorem dyadic_transfer (h1 : H1) (h2 : H2) :
    ∃ c C B₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      c / Real.sqrt (Real.log B) ≤ fineProportion B ∧
      fineProportion B ≤ C / Real.sqrt (Real.log B) := by
  obtain ⟨c, C, hc, hC, n₁, hCount⟩ := h1
  obtain ⟨D, hD, n₂, hGrow⟩ := h2
  let N : ℕ := max 1 (max n₁ n₂)
  have hN : 1 ≤ N := le_max_left _ _
  have hpow : ∀ n : ℕ, 1 ≤ n → 1 < (2 : ℝ) ^ n := by
    intro n hn
    simpa only [pow_zero] using (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num))
      (show 0 < n by omega)
  refine ⟨c / D, C * D, (2 : ℝ) ^ N, div_pos hc hD, mul_pos hC hD, hpow N hN, ?_⟩
  intro B hB
  obtain ⟨n, hn, hlow, hhigh⟩ := dyadic_bracket hB
  have hn₁ : n₁ ≤ n := (le_max_left n₁ n₂).trans ((le_max_right 1 _).trans hn)
  have hn₂ : n₂ ≤ n := (le_max_right n₁ n₂).trans ((le_max_right 1 _).trans hn)
  let L : ℝ := (2 : ℝ) ^ n
  let U : ℝ := (2 : ℝ) ^ (n + 1)
  have hL : 1 < L := hpow n (hN.trans hn)
  have hB1 : 1 < B := hL.trans_le hlow
  have hlogL : Real.sqrt (Real.log L) ≤ Real.sqrt (Real.log B) :=
    Real.sqrt_le_sqrt (Real.strictMonoOn_log.monotoneOn (by exact zero_lt_one.trans hL)
      (by exact zero_lt_one.trans hB1) hlow)
  have hlogU : Real.sqrt (Real.log B) ≤ Real.sqrt (Real.log U) :=
    Real.sqrt_le_sqrt (Real.strictMonoOn_log.monotoneOn (by exact zero_lt_one.trans hB1)
      (by exact zero_lt_one.trans (hB1.trans hhigh)) hhigh.le)
  have sB : 0 < Real.sqrt (Real.log B) := Real.sqrt_pos.2 (Real.log_pos hB1)
  have tb : 0 < totalCount B := total_pos hB1.le
  have tlo : totalCount L ≤ totalCount B := total_mono (by positivity) hlow
  have thi : totalCount B ≤ totalCount U := total_mono (by positivity) hhigh.le
  have flo : fineCount L ≤ fineCount B := fine_mono (by positivity) hlow
  have fhi : fineCount B ≤ fineCount U := fine_mono (by positivity) hhigh.le
  have hdbl : totalCount U ≤ D * totalCount L := hGrow n hn₂
  have hcl : c * totalCount B ≤ D * (fineCount B * Real.sqrt (Real.log B)) := calc
    c * totalCount B ≤ c * totalCount U := mul_le_mul_of_nonneg_left thi hc.le
    _ ≤ c * (D * totalCount L) := mul_le_mul_of_nonneg_left hdbl hc.le
    _ = D * (c * totalCount L) := by ring
    _ ≤ D * (fineCount L * Real.sqrt (Real.log L)) :=
      mul_le_mul_of_nonneg_left (hCount n hn₁).1 hD.le
    _ ≤ D * (fineCount B * Real.sqrt (Real.log B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul flo hlogL (Real.sqrt_nonneg _) (fine_nonneg _)) hD.le
  have hcu : fineCount B * Real.sqrt (Real.log B) ≤ C * D * totalCount B := calc
    _ ≤ fineCount U * Real.sqrt (Real.log U) :=
      mul_le_mul fhi hlogU (Real.sqrt_nonneg _) (fine_nonneg _)
    _ ≤ C * totalCount U := (hCount (n + 1) (by omega)).2
    _ ≤ C * (D * totalCount L) := mul_le_mul_of_nonneg_left hdbl hC.le
    _ = C * D * totalCount L := by ring
    _ ≤ C * D * totalCount B := mul_le_mul_of_nonneg_left tlo (mul_nonneg hC.le hD.le)
  change (c / D) / Real.sqrt (Real.log B) ≤ fineCount B / totalCount B ∧
    fineCount B / totalCount B ≤ (C * D) / Real.sqrt (Real.log B)
  refine ⟨(div_le_div_iff₀ sB tb).2 ?_, (div_le_div_iff₀ tb sB).2 hcu⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hD).mpr (by linarith only [hcl])

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_33990.main := dyadic_transfer

end OMA.R_arxiv_2610_33990_R1
