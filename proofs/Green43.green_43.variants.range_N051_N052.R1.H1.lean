import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1

/-!
# Proof of `Green43.green_43.variants.range_N051_N052.R1.H1`

Second moment bound for residue classes modulo primes in `[N ^ 0.51, N ^ 0.52)`.
-/

namespace OMAGreen43R1H1

open Filter Finset

/-- The residue class `c (mod p)` intersected with `[1, N]`. -/
def cls (N p : ℕ) (c : ℤ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (p : ℤ) ∣ n - c

/-- Prime count in `(a, b]` equals `π(b) - π(a)` for `a ≤ b`. -/
lemma card_Ioc_filter_prime (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hunion : (Finset.Ioc a b).filter Nat.Prime ∪ (Finset.range (a + 1)).filter Nat.Prime =
      (Finset.range (b + 1)).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro (⟨⟨_, hx2⟩, hp⟩ | ⟨hx1, hp⟩) <;> exact ⟨by omega, hp⟩
    · rintro ⟨hx, hp⟩
      by_cases hxa : x ≤ a
      · right; exact ⟨by omega, hp⟩
      · left; exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.Ioc a b).filter Nat.Prime)
      ((Finset.range (a + 1)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hx1 hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Every residue class modulo `p` has at least `⌊N / p⌋` elements in `[1, N]`. -/
lemma card_cls_ge (N p : ℕ) (hp : 0 < p) (c : ℤ) : N / p ≤ (cls N p c).card := by
  set r : ℤ := (c - 1) % (p : ℤ) + 1 with hr
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hr1 : 1 ≤ r := by
    have := Int.emod_nonneg (c - 1) hpZ.ne'
    omega
  have hrp : r ≤ (p : ℤ) := by
    have := Int.emod_lt_of_pos (c - 1) hpZ
    omega
  have hrc : (p : ℤ) ∣ r - c := ⟨-((c - 1) / (p : ℤ)), by rw [hr, Int.emod_def]; ring⟩
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range (N / p)) (t := cls N p c)
    (fun j : ℕ => r + (j : ℤ) * (p : ℤ)) ?_ ?_
  · simpa using hcard
  · intro j hj
    have hj' : j < N / p := Finset.mem_range.mp hj
    have h1 : (j + 1) * p ≤ N := (Nat.mul_le_mul_right p hj').trans (Nat.div_mul_le_self N p)
    rw [Nat.succ_mul] at h1
    have h2 : (j : ℤ) * (p : ℤ) + (p : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ (j : ℤ) * (p : ℤ) := by positivity
    unfold cls
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [show r + (j : ℤ) * (p : ℤ) - c = (r - c) + (j : ℤ) * (p : ℤ) by ring]
    exact dvd_add hrc (dvd_mul_left _ _)
  · intro i _ j _ hij
    have h : (i : ℤ) * (p : ℤ) = (j : ℤ) * (p : ℤ) := by simpa using hij
    exact_mod_cast mul_right_cancel₀ hpZ.ne' h

/-- Every residue class modulo `p` has at most `⌊N / p⌋ + 1` elements in `[1, N]`. -/
lemma card_cls_le (N p : ℕ) (hp : 0 < p) (c : ℤ) : (cls N p c).card ≤ N / p + 1 := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hcard := Finset.card_le_card_of_injOn (s := cls N p c) (t := Finset.range (N / p + 1))
    (fun n : ℤ => ((n - 1) / (p : ℤ)).toNat) ?_ ?_
  · simpa using hcard
  · intro n hn
    unfold cls at hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    have hq_le : (n - 1) / (p : ℤ) ≤ ((N / p : ℕ) : ℤ) := by
      rw [Int.natCast_ediv]
      exact Int.ediv_le_ediv hpZ (by omega)
    exact Int.toNat_le.mpr hq_le
  · intro n hn n' hn' h
    unfold cls at hn hn'
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn hn'
    have hq0 : 0 ≤ (n - 1) / (p : ℤ) := Int.ediv_nonneg (by omega) hpZ.le
    have hq0' : 0 ≤ (n' - 1) / (p : ℤ) := Int.ediv_nonneg (by omega) hpZ.le
    have hq_eq : (n - 1) / (p : ℤ) = (n' - 1) / (p : ℤ) := by
      have h' : (((((n - 1) / (p : ℤ)).toNat) : ℤ)) = ((((n' - 1) / (p : ℤ)).toNat) : ℤ) := by
        exact_mod_cast h
      rwa [Int.toNat_of_nonneg hq0, Int.toNat_of_nonneg hq0'] at h'
    have hd : (p : ℤ) ∣ n - n' := by
      have := dvd_sub hn.2 hn'.2
      rwa [show n - c - (n' - c) = n - n' by ring] at this
    have e1 := Int.emod_def (n - 1) (p : ℤ)
    have e2 := Int.emod_def (n' - 1) (p : ℤ)
    have hr1 := Int.emod_nonneg (n - 1) hpZ.ne'
    have hr1' := Int.emod_lt_of_pos (n - 1) hpZ
    have hr2 := Int.emod_nonneg (n' - 1) hpZ.ne'
    have hr2' := Int.emod_lt_of_pos (n' - 1) hpZ
    have hdiff : n - n' = (n - 1) % (p : ℤ) - (n' - 1) % (p : ℤ) := by
      rw [hq_eq] at e1
      linarith
    have hz : n - n' = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [hdiff, abs_lt]
      constructor <;> linarith)
    linarith

/-- Two residue classes modulo distinct primes `p, q` with `p * q > N` share at most one point
in `[1, N]`. -/
lemma card_inter_le_one (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN : N < p * q) (c d : ℤ) : (cls N p c ∩ cls N q d).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro n₁ h₁ n₂ h₂
  rw [Finset.mem_inter] at h₁ h₂
  unfold cls at h₁ h₂
  simp only [Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
  have hdp : (p : ℤ) ∣ n₁ - n₂ := by
    have := dvd_sub h₁.1.2 h₂.1.2
    rwa [show n₁ - c - (n₂ - c) = n₁ - n₂ by ring] at this
  have hdq : (q : ℤ) ∣ n₁ - n₂ := by
    have := dvd_sub h₁.2.2 h₂.2.2
    rwa [show n₁ - d - (n₂ - d) = n₁ - n₂ by ring] at this
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)
  have hdpq : ((p * q : ℕ) : ℤ) ∣ n₁ - n₂ := by
    push_cast
    exact hcop.mul_dvd hdp hdq
  have hNZ : (N : ℤ) < ((p * q : ℕ) : ℤ) := by exact_mod_cast hN
  have hz : n₁ - n₂ = 0 := Int.eq_zero_of_abs_lt_dvd hdpq (by
    rw [abs_lt]
    constructor <;> omega)
  omega

/-- Cauchy-Schwarz second moment bound for residue classes modulo primes with pairwise product
exceeding `N`. -/
lemma second_moment (N : ℕ) (a : ℕ → ℤ) (P : Finset ℕ)
    (hPprime : ∀ p ∈ P, p.Prime)
    (hPprod : ∀ p ∈ P, ∀ q ∈ P, p < q → N < p * q) :
    ((∑ p ∈ P, (cls N p (a p)).card : ℕ) : ℝ) ^ 2 ≤
      ((P.biUnion fun p => cls N p (a p)).card : ℝ) *
        (((∑ p ∈ P, (cls N p (a p)).card : ℕ) : ℝ) +
          2 * ((((P ×ˢ P).filter fun pq => pq.1 < pq.2 ∧
            (cls N pq.1 (a pq.1) ∩ cls N pq.2 (a pq.2)).Nonempty).card : ℕ) : ℝ)) := by
  classical
  set U : Finset ℤ := P.biUnion fun p => cls N p (a p) with hU
  set r : ℤ → ℕ := fun n => (P.filter fun p => n ∈ cls N p (a p)).card with hr
  set M1 : ℕ := ∑ p ∈ P, (cls N p (a p)).card with hM1_def
  set EP : ℕ := ((P ×ˢ P).filter fun pq => pq.1 < pq.2 ∧
    (cls N pq.1 (a pq.1) ∩ cls N pq.2 (a pq.2)).Nonempty).card with hEP_def
  have hsub : ∀ p ∈ P, cls N p (a p) ⊆ U := fun p hp =>
    Finset.subset_biUnion_of_mem (fun p => cls N p (a p)) hp
  have hsum1 : ∑ n ∈ U, r n = M1 := by
    calc ∑ n ∈ U, r n
        = ∑ n ∈ U, ∑ p ∈ P, if n ∈ cls N p (a p) then 1 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [r, Finset.card_filter]
      _ = ∑ p ∈ P, ∑ n ∈ U, if n ∈ cls N p (a p) then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, (cls N p (a p)).card := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.card_filter]
          congr 1
          ext n
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hn => hsub p hp hn
      _ = M1 := rfl
  have hsum2_eq : ∑ n ∈ U, (r n) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (cls N p (a p) ∩ cls N q (a q)).card := by
    calc ∑ n ∈ U, (r n) ^ 2
        = ∑ n ∈ U, ∑ p ∈ P, ∑ q ∈ P,
            if n ∈ cls N p (a p) ∩ cls N q (a q) then 1 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hr' : r n = ∑ p ∈ P, if n ∈ cls N p (a p) then 1 else 0 := by
            simp only [r, Finset.card_filter]
          rw [sq, hr', Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hp : n ∈ cls N p (a p) <;> by_cases hq : n ∈ cls N q (a q) <;>
            simp [hp, hq]
      _ = ∑ p ∈ P, ∑ n ∈ U, ∑ q ∈ P,
            if n ∈ cls N p (a p) ∩ cls N q (a q) then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ U,
            if n ∈ cls N p (a p) ∩ cls N q (a q) then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p ∈ P, ∑ q ∈ P, (cls N p (a p) ∩ cls N q (a q)).card := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext n
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hn => hsub p hp (Finset.mem_inter.mp hn).1
  set f : ℕ → ℕ → ℕ := fun p q => (cls N p (a p) ∩ cls N q (a q)).card with hf
  have hsplit : ∀ p q, f p q =
      (if p = q then f p q else 0) + (if p < q then f p q else 0) +
        (if q < p then f p q else 0) := by
    intro p q
    split_ifs <;> omega
  have hdiag : ∑ p ∈ P, ∑ q ∈ P, (if p = q then f p q else 0) = M1 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [hp, f]
  have hlt_le : ∑ p ∈ P, ∑ q ∈ P, (if p < q then f p q else 0) ≤ EP := by
    rw [hEP_def, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
    by_cases hpq : p < q
    · by_cases hne : (cls N p (a p) ∩ cls N q (a q)).Nonempty
      · simp only [hpq, hne, and_self, ite_true, f]
        exact card_inter_le_one N p q (hPprime p hp) (hPprime q hq) hpq.ne
          (hPprod p hp q hq hpq) (a p) (a q)
      · have hempty : cls N p (a p) ∩ cls N q (a q) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        simp [hpq, f, hempty]
    · simp [hpq]
  have hgt_eq : ∑ p ∈ P, ∑ q ∈ P, (if q < p then f p q else 0) =
      ∑ p ∈ P, ∑ q ∈ P, (if p < q then f p q else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [f, Finset.inter_comm]
  have hsum2_le : ∑ n ∈ U, (r n) ^ 2 ≤ M1 + 2 * EP := by
    rw [hsum2_eq]
    have hre : ∑ p ∈ P, ∑ q ∈ P, f p q =
        (∑ p ∈ P, ∑ q ∈ P, if p = q then f p q else 0) +
        (∑ p ∈ P, ∑ q ∈ P, if p < q then f p q else 0) +
        (∑ p ∈ P, ∑ q ∈ P, if q < p then f p q else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hsplit p q
    change ∑ p ∈ P, ∑ q ∈ P, f p q ≤ M1 + 2 * EP
    rw [hre, hdiag, hgt_eq]
    omega
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := fun n => (r n : ℝ))
  have h1R : ∑ n ∈ U, (r n : ℝ) = (M1 : ℝ) := by exact_mod_cast hsum1
  have h2R : ∑ n ∈ U, (r n : ℝ) ^ 2 ≤ (M1 : ℝ) + 2 * (EP : ℝ) := by exact_mod_cast hsum2_le
  rw [h1R] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left h2R (Nat.cast_nonneg _))

/-- Chebyshev lower bound on the number of primes in `(⌊X / 10⌋, ⌊X - 1⌋]`. -/
lemma prime_interval_lower :
    ∀ᶠ X : ℝ in atTop,
      (3 / 20 : ℝ) * Real.log 2 * X / Real.log X ≤
        (((Finset.Ioc ⌊X / 10⌋₊ ⌊X - 1⌋₊).filter Nat.Prime).card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv10 : Filter.Tendsto (fun X : ℝ => X / 10) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨10 * b, fun x hx => by linarith⟩
  have hupper : ∀ᶠ X : ℝ in atTop,
      (Nat.primeCounting ⌊X / 10⌋₊ : ℝ) ≤
        (Real.log 4 + Real.log 2) * (X / 10) / Real.log (X / 10) :=
    hdiv10.eventually (Chebyshev.eventually_primeCounting_le hlog2)
  filter_upwards [Filter.eventually_ge_atTop (100 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
      (4 * (2 * Real.log 2 + 2 * Real.sqrt 2) / Real.log 2),
    hupper] with X hX100 hXsqrt hpi_up
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogXm1_pos : 0 < Real.log (X - 1) := Real.log_pos (by linarith)
  have hlogXm1_le : Real.log (X - 1) ≤ Real.log X :=
    Real.log_le_log (by linarith) (by linarith)
  have hfloor_le : ⌊X / 10⌋₊ ≤ ⌊X - 1⌋₊ := Nat.floor_mono (by linarith)
  have hcard_eq : (((Finset.Ioc ⌊X / 10⌋₊ ⌊X - 1⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊X - 1⌋₊ : ℝ) - (Nat.primeCounting ⌊X / 10⌋₊ : ℝ) := by
    have h := card_Ioc_filter_prime ⌊X / 10⌋₊ ⌊X - 1⌋₊ hfloor_le
    have hR : (((Finset.Ioc ⌊X / 10⌋₊ ⌊X - 1⌋₊).filter Nat.Prime).card : ℝ) +
        (Nat.primeCounting ⌊X / 10⌋₊ : ℝ) = (Nat.primeCounting ⌊X - 1⌋₊ : ℝ) := by
      exact_mod_cast h
    linarith
  have hpi_lo : (3 / 4 : ℝ) * Real.log 2 * X / Real.log X ≤ (Nat.primeCounting ⌊X - 1⌋₊ : ℝ) := by
    have hge := Chebyshev.pi_ge' (x := X - 1) (by linarith)
    have hsub1 : (X - 1 - 1) * Real.log 2 - Real.log (X - 1 + 2) =
        (X - 2) * Real.log 2 - Real.log (X + 1) := by ring_nf
    rw [hsub1] at hge
    have hXhalf_pos : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
    have hXhalf_ge1 : (1 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hXsplit : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hXpos]
      norm_num
    have hlogXp1 : Real.log (X + 1) ≤ 2 * Real.sqrt 2 * X ^ (1 / 2 : ℝ) := by
      calc Real.log (X + 1) ≤ Real.log (2 * X) :=
            Real.log_le_log (by linarith) (by linarith)
        _ ≤ (2 * X) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
            Real.log_le_rpow_div (by positivity) (by norm_num)
        _ = 2 * ((2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) hXpos.le]
            ring
        _ = 2 * Real.sqrt 2 * X ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            ring
    have hnum : (3 / 4 : ℝ) * Real.log 2 * X ≤ (X - 2) * Real.log 2 - Real.log (X + 1) := by
      have herr1 : 2 * Real.log 2 ≤ 2 * Real.log 2 * X ^ (1 / 2 : ℝ) := by
        nlinarith
      have herr2 : (2 * Real.log 2 + 2 * Real.sqrt 2) * X ^ (1 / 2 : ℝ) ≤
          (1 / 4 : ℝ) * Real.log 2 * X := by
        have hmul := mul_le_mul_of_nonneg_right hXsqrt hXhalf_pos
        rw [hXsplit] at hmul
        have hmul' := mul_le_mul_of_nonneg_left hmul hlog2.le
        have heq : Real.log 2 * (4 * (2 * Real.log 2 + 2 * Real.sqrt 2) / Real.log 2 *
            X ^ (1 / 2 : ℝ)) = 4 * ((2 * Real.log 2 + 2 * Real.sqrt 2) * X ^ (1 / 2 : ℝ)) := by
          field_simp
        linarith
      linarith
    calc (3 / 4 : ℝ) * Real.log 2 * X / Real.log X
        ≤ (3 / 4 : ℝ) * Real.log 2 * X / Real.log (X - 1) :=
          div_le_div_of_nonneg_left (by positivity) hlogXm1_pos hlogXm1_le
      _ ≤ ((X - 2) * Real.log 2 - Real.log (X + 1)) / Real.log (X - 1) :=
          div_le_div_of_nonneg_right hnum hlogXm1_pos.le
      _ ≤ (Nat.primeCounting ⌊X - 1⌋₊ : ℝ) := hge
  have hpi_hi : (Nat.primeCounting ⌊X / 10⌋₊ : ℝ) ≤ (3 / 5 : ℝ) * Real.log 2 * X / Real.log X := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hlog10 : Real.log 10 ≤ (1 / 2 : ℝ) * Real.log X := by
      have h100 : Real.log (10 ^ 2) ≤ Real.log X :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [Real.log_pow] at h100
      push_cast at h100
      linarith
    have hlog_div : (1 / 2 : ℝ) * Real.log X ≤ Real.log (X / 10) := by
      rw [Real.log_div hXpos.ne' (by norm_num)]
      linarith
    have hnum_eq : (Real.log 4 + Real.log 2) * (X / 10) = (3 / 10 : ℝ) * Real.log 2 * X := by
      rw [hlog4]; ring
    calc (Nat.primeCounting ⌊X / 10⌋₊ : ℝ)
        ≤ (Real.log 4 + Real.log 2) * (X / 10) / Real.log (X / 10) := hpi_up
      _ = (3 / 10 : ℝ) * Real.log 2 * X / Real.log (X / 10) := by rw [hnum_eq]
      _ ≤ (3 / 10 : ℝ) * Real.log 2 * X / ((1 / 2 : ℝ) * Real.log X) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_div
      _ = (3 / 5 : ℝ) * Real.log 2 * X / Real.log X := by ring
  have hsub_coeff : (3 / 20 : ℝ) * Real.log 2 * X / Real.log X =
      (3 / 4 : ℝ) * Real.log 2 * X / Real.log X - (3 / 5 : ℝ) * Real.log 2 * X / Real.log X := by
    ring
  rw [hcard_eq, hsub_coeff]
  linarith

theorem h1 : OMA.R_Green43_green_43_variants_range_N051_N052_R1.H1 := by
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : ∀ r : ℝ, 0 < r → Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ r) atTop atTop :=
    fun r hr => (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hfX : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (0.52 : ℝ)) atTop atTop :=
    hpow 0.52 (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 2,
    hfX.eventually prime_interval_lower,
    hfX.eventually (Filter.eventually_ge_atTop (100 : ℝ)),
    (hpow 0.01 (by norm_num)).eventually_ge_atTop (10 : ℝ),
    (hpow 0.48 (by norm_num)).eventually_ge_atTop (2 : ℝ),
    (hpow (ε / 2) (half_pos hε)).eventually_ge_atTop (320 / (3 * ε * Real.log 2))]
    with N hN2 hP_lo hX100 hN001 hN048 hNeps
  intro a hColl_le
  set X : ℝ := (N : ℝ) ^ (0.52 : ℝ) with hX_def
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have h2X_le_N : 2 * X ≤ (N : ℝ) := by
    have hsplit : (N : ℝ) = X * (N : ℝ) ^ (0.48 : ℝ) := by
      rw [hX_def, ← Real.rpow_add hNpos]
      norm_num
    nlinarith
  have hN51_le_X10 : (N : ℝ) ^ (0.51 : ℝ) ≤ X / 10 := by
    have hsplit : X = (N : ℝ) ^ (0.51 : ℝ) * (N : ℝ) ^ (0.01 : ℝ) := by
      rw [hX_def, ← Real.rpow_add hNpos]
      norm_num
    have h51pos : 0 ≤ (N : ℝ) ^ (0.51 : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hN001 h51pos
    linarith
  set P : Finset ℕ := (Finset.Ioc ⌊X / 10⌋₊ ⌊X - 1⌋₊).filter Nat.Prime with hP_def
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPrange : ∀ p ∈ P, X / 10 < (p : ℝ) ∧ (p : ℝ) < X := by
    intro p hp
    have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    constructor
    · have h1 : X / 10 < (⌊X / 10⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (⌊X / 10⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmem.1
      linarith
    · have h3 : (p : ℝ) ≤ (⌊X - 1⌋₊ : ℝ) := by exact_mod_cast hmem.2
      have h4 : (⌊X - 1⌋₊ : ℝ) ≤ X - 1 := Nat.floor_le (by linarith)
      linarith
  have hPbounds : ∀ p ∈ P, (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < X := by
    intro p hp
    obtain ⟨h1, h2⟩ := hPrange p hp
    exact ⟨by linarith, h2⟩
  have hPprod : ∀ p ∈ P, ∀ q ∈ P, p < q → N < p * q := by
    intro p hp q hq _
    have hp1 := (hPbounds p hp).1
    have hq1 := (hPbounds q hq).1
    have h102 : (N : ℝ) < (N : ℝ) ^ (1.02 : ℝ) := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN2 : (1 : ℝ) < (N : ℝ))
        (by norm_num : (1 : ℝ) < 1.02)
      rwa [Real.rpow_one] at this
    have hmul : (N : ℝ) ^ (1.02 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
      have h51 : (N : ℝ) ^ (1.02 : ℝ) = (N : ℝ) ^ (0.51 : ℝ) * (N : ℝ) ^ (0.51 : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      rw [h51, Nat.cast_mul]
      exact mul_le_mul hp1 hq1 (by positivity) (by positivity)
    exact_mod_cast h102.trans_le hmul
  set U : Finset ℤ := P.biUnion fun p => cls N p (a p) with hU_def
  set M1 : ℕ := ∑ p ∈ P, (cls N p (a p)).card with hM1_def
  set EP_set : Finset (ℕ × ℕ) := (P ×ˢ P).filter fun pq => pq.1 < pq.2 ∧
    (cls N pq.1 (a pq.1) ∩ cls N pq.2 (a pq.2)).Nonempty with hEP_set_def
  set Coll : Set (ℕ × ℕ) := {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
    (N : ℝ) ^ (0.51 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.2 : ℝ) < X ∧
    ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
      (pq.2 : ℤ) ∣ n - a pq.2} with hColl_def
  have hU_le : U.card ≤ Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) X := by
    classical
    unfold Green43.sievedCard
    refine Finset.card_le_card fun n hn => ?_
    obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp hn
    unfold cls at hnp
    rw [Finset.mem_filter] at hnp
    unfold Green43.sievedSet
    rw [Finset.mem_filter]
    exact ⟨hnp.1, p, hPprime p hp, (hPbounds p hp).1, (hPbounds p hp).2, hnp.2⟩
  have hColl_fin : Coll.Finite := by
    set B : ℕ := ⌈X⌉₊ + 1
    refine ((Finset.range B ×ˢ Finset.range B).finite_toSet).subset fun pq hpq => ?_
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have h2 : pq.2 ≤ ⌈X⌉₊ := by
      exact_mod_cast (hpq.2.2.2.2.1.le.trans (Nat.le_ceil X))
    have h1 : pq.1 < pq.2 := hpq.2.2.1
    omega
  have hEP_le_Coll : EP_set.card ≤ Coll.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun pq hpq => ?_) hColl_fin
    rw [Finset.mem_coe] at hpq
    simp only [hEP_set_def, Finset.mem_filter, Finset.mem_product] at hpq
    obtain ⟨⟨hp1, hp2⟩, hlt, ⟨n, hn⟩⟩ := hpq
    rw [Finset.mem_inter] at hn
    unfold cls at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hPprime pq.1 hp1, hPprime pq.2 hp2, hlt, (hPbounds pq.1 hp1).1,
      (hPbounds pq.2 hp2).2, n, hn.1.1.1, hn.1.1.2, hn.1.2, hn.2.2⟩
  have hM1_le : (M1 : ℝ) ≤ 11 * (N : ℝ) := by
    have hPcard_le : (P.card : ℝ) ≤ X := by
      have h1 : P.card ≤ ⌊X - 1⌋₊ := by
        calc P.card ≤ (Finset.Ioc ⌊X / 10⌋₊ ⌊X - 1⌋₊).card := Finset.card_filter_le _ _
          _ = ⌊X - 1⌋₊ - ⌊X / 10⌋₊ := Nat.card_Ioc _ _
          _ ≤ ⌊X - 1⌋₊ := Nat.sub_le _ _
      have h2 : (P.card : ℝ) ≤ (⌊X - 1⌋₊ : ℝ) := by exact_mod_cast h1
      have h3 : (⌊X - 1⌋₊ : ℝ) ≤ X - 1 := Nat.floor_le (by linarith)
      linarith
    have hterm_le : ∀ p ∈ P, ((cls N p (a p)).card : ℝ) ≤ 10 * (N : ℝ) / X + 1 := by
      intro p hp
      have hp_lo := (hPrange p hp).1
      have hcle : ((cls N p (a p)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by
        exact_mod_cast card_cls_le N p (hPprime p hp).pos (a p)
      have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hdiv2 : (N : ℝ) / (p : ℝ) ≤ (N : ℝ) / (X / 10) :=
        div_le_div_of_nonneg_left hNpos.le (by positivity) hp_lo.le
      have hdiv3 : (N : ℝ) / (X / 10) = 10 * (N : ℝ) / X := by ring
      linarith
    calc (M1 : ℝ) = ∑ p ∈ P, ((cls N p (a p)).card : ℝ) := by rw [hM1_def, Nat.cast_sum]
      _ ≤ ∑ _p ∈ P, (10 * (N : ℝ) / X + 1) := Finset.sum_le_sum hterm_le
      _ = (P.card : ℝ) * (10 * (N : ℝ) / X + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (10 * (N : ℝ) / X + 1) :=
          mul_le_mul_of_nonneg_right hPcard_le (by positivity)
      _ = 10 * (N : ℝ) + X := by field_simp
      _ ≤ 11 * (N : ℝ) := by linarith
  have hM1_ge : 4 * (N : ℝ) ^ (1 - ε) ≤ (M1 : ℝ) := by
    have hterm_ge : ∀ p ∈ P, (N : ℝ) / (2 * X) ≤ ((cls N p (a p)).card : ℝ) := by
      intro p hp
      have hp_hi := (hPrange p hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hPprime p hp).pos
      have hcge : ((N / p : ℕ) : ℝ) ≤ ((cls N p (a p)).card : ℝ) := by
        exact_mod_cast card_cls_ge N p (hPprime p hp).pos (a p)
      have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
        have hlt : (N : ℝ) < ((N / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by
          exact_mod_cast Nat.lt_div_mul_add (a := N) (hPprime p hp).pos
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      have hdiv2 : (N : ℝ) / X ≤ (N : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_left hNpos.le hp_pos hp_hi.le
      have hhalf : (N : ℝ) / (2 * X) ≤ (N : ℝ) / X - 1 := by
        rw [le_sub_iff_add_le]
        have h1 : (1 : ℝ) ≤ (N : ℝ) / (2 * X) := by
          rw [one_le_div (by positivity)]
          exact h2X_le_N
        have h2 : (N : ℝ) / (2 * X) + (N : ℝ) / (2 * X) = (N : ℝ) / X := by ring
        linarith
      linarith
    have hM1_1 : (3 / 40 : ℝ) * Real.log 2 * (N : ℝ) / Real.log X ≤ (M1 : ℝ) := by
      calc (3 / 40 : ℝ) * Real.log 2 * (N : ℝ) / Real.log X
          = ((3 / 20 : ℝ) * Real.log 2 * X / Real.log X) * ((N : ℝ) / (2 * X)) := by
            field_simp
            ring
        _ ≤ (P.card : ℝ) * ((N : ℝ) / (2 * X)) :=
            mul_le_mul_of_nonneg_right hP_lo (by positivity)
        _ = ∑ _p ∈ P, ((N : ℝ) / (2 * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P, ((cls N p (a p)).card : ℝ) := Finset.sum_le_sum hterm_ge
        _ = (M1 : ℝ) := by rw [hM1_def, Nat.cast_sum]
    have hlogX_le_logN : Real.log X ≤ Real.log (N : ℝ) :=
      Real.log_le_log hXpos (by linarith)
    have hlogN_le : Real.log (N : ℝ) ≤ (2 / ε) * (N : ℝ) ^ (ε / 2) := by
      have h := Real.log_le_rpow_div hNpos.le (half_pos hε)
      calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (ε / 2) / (ε / 2) := h
        _ = (2 / ε) * (N : ℝ) ^ (ε / 2) := by field_simp
    have hNeps_split : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ ε := by
      rw [← Real.rpow_add hNpos]
      ring_nf
    have hN_split : (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      simp
    have h4logN : 4 * Real.log (N : ℝ) ≤ (3 / 40 : ℝ) * Real.log 2 * (N : ℝ) ^ ε := by
      have hmul := mul_le_mul_of_nonneg_right hNeps (by positivity : 0 ≤ (N : ℝ) ^ (ε / 2))
      rw [hNeps_split] at hmul
      have hmul' := mul_le_mul_of_nonneg_left hmul
        (by positivity : 0 ≤ (3 / 40 : ℝ) * Real.log 2)
      have heq : (3 / 40 : ℝ) * Real.log 2 * (320 / (3 * ε * Real.log 2) * (N : ℝ) ^ (ε / 2)) =
          4 * ((2 / ε) * (N : ℝ) ^ (ε / 2)) := by
        field_simp
        ring
      nlinarith
    have h4_le : 4 * (N : ℝ) ^ (1 - ε) ≤ (3 / 40 : ℝ) * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos]
      calc 4 * (N : ℝ) ^ (1 - ε) * Real.log (N : ℝ)
          = (N : ℝ) ^ (1 - ε) * (4 * Real.log (N : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ (1 - ε) * ((3 / 40 : ℝ) * Real.log 2 * (N : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left h4logN (by positivity)
        _ = (3 / 40 : ℝ) * Real.log 2 * ((N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε) := by ring
        _ = (3 / 40 : ℝ) * Real.log 2 * (N : ℝ) := by rw [hN_split]
    exact h4_le.trans ((div_le_div_of_nonneg_left (by positivity) hlogX_pos hlogX_le_logN).trans hM1_1)
  have hN_le_N1e : (N : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 : ℝ) ≤ 1 + ε)
    rwa [Real.rpow_one] at this
  have hEP_le_N1e : (EP_set.card : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
    have h1 : (EP_set.card : ℝ) ≤ (Coll.ncard : ℝ) := by exact_mod_cast hEP_le_Coll
    exact h1.trans hColl_le
  have hM2_le : (M1 : ℝ) + 2 * (EP_set.card : ℝ) ≤ 16 * (N : ℝ) ^ (1 + ε) := by
    linarith
  have hcs := second_moment N a P hPprime hPprod
  have hU_leR : (U.card : ℝ) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) X : ℝ) := by
    exact_mod_cast hU_le
  have hsq : (4 * (N : ℝ) ^ (1 - ε)) ^ 2 ≤ (M1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hM1_ge 2
  have hcomb : (4 * (N : ℝ) ^ (1 - ε)) ^ 2 ≤
      (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) X : ℝ) * (16 * (N : ℝ) ^ (1 + ε)) := by
    calc (4 * (N : ℝ) ^ (1 - ε)) ^ 2 ≤ (M1 : ℝ) ^ 2 := hsq
      _ ≤ (U.card : ℝ) * ((M1 : ℝ) + 2 * (EP_set.card : ℝ)) := hcs
      _ ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) X : ℝ) * (16 * (N : ℝ) ^ (1 + ε)) :=
          mul_le_mul hU_leR hM2_le
            (add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
            (Nat.cast_nonneg _)
  have hexp : (4 * (N : ℝ) ^ (1 - ε)) ^ 2 =
      (N : ℝ) ^ (1 - 3 * ε) * (16 * (N : ℝ) ^ (1 + ε)) := by
    have h1 : ((N : ℝ) ^ (1 - ε)) ^ 2 = (N : ℝ) ^ (1 - 3 * ε) * (N : ℝ) ^ (1 + ε) := by
      rw [sq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      ring
    calc (4 * (N : ℝ) ^ (1 - ε)) ^ 2 = 16 * ((N : ℝ) ^ (1 - ε)) ^ 2 := by ring
      _ = 16 * ((N : ℝ) ^ (1 - 3 * ε) * (N : ℝ) ^ (1 + ε)) := by rw [h1]
      _ = (N : ℝ) ^ (1 - 3 * ε) * (16 * (N : ℝ) ^ (1 + ε)) := by ring
  rw [hexp] at hcomb
  exact le_of_mul_le_mul_right hcomb (by positivity)

end OMAGreen43R1H1

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R1.H1 :=
  OMAGreen43R1H1.h1
