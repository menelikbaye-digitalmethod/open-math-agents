import OMAStatements.S_mo_392622

open Filter Topology Finset
open OMA.S_mo_392622

/-- The exponent residues and the quotient of `y + k` by `M` determine `y`. -/
private lemma count_values (n m : ℕ) (c : Fin m → ℤ) {M E : ℕ}
    (hE : 0 < E)
    (period : ∀ i : Fin m, base n i ^ E ≡ 1 [ZMOD (M : ℤ)]) (k : ℕ) :
    (Set.Icc (-(k : ℤ)) k ∩ values n m c).ncard ≤ E ^ m * (2 * k / M + 1) := by
  classical
  let S := Set.Icc (-(k : ℤ)) k ∩ values n m c
  have hS : S.Finite := (Set.finite_Icc _ _).subset Set.inter_subset_left
  let : Fintype S := hS.fintype
  let x (y : S) : Fin m → ℕ := Classical.choose y.prop.2
  have hx (y : S) : ∑ i, c i * base n i ^ x y i = y.val := Classical.choose_spec y.prop.2
  let r (y : S) (i : Fin m) : Fin E := ⟨x y i % E, Nat.mod_lt _ hE⟩
  let z (y : S) := (y.val + (k : ℤ)).toNat
  have hz (y : S) : (z y : ℤ) = y.val + (k : ℤ) := by
    apply Int.toNat_of_nonneg
    have := y.prop.1.1
    omega
  have hzle (y : S) : z y ≤ 2 * k := by
    have := y.prop.1.2
    have := hz y
    omega
  let f (y : S) : (Fin m → Fin E) × Fin (2 * k / M + 1) :=
    (r y, ⟨z y / M, Nat.lt_succ_of_le (Nat.div_le_div_right (hzle y))⟩)
  have reduce (i : Fin m) (v : ℕ) :
      base n i ^ v ≡ base n i ^ (v % E) [ZMOD (M : ℤ)] := by
    calc
      base n i ^ v = base n i ^ (v % E) * (base n i ^ E) ^ (v / E) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ base n i ^ (v % E) [ZMOD (M : ℤ)] := by
        simpa using ((period i).pow (v / E)).mul_left (base n i ^ (v % E))
  have hr (y : S) :
      y.val ≡ ∑ i, c i * base n i ^ ((r y i : Fin E) : ℕ) [ZMOD (M : ℤ)] := by
    rw [← hx y]
    exact Int.ModEq.sum fun i _ => (reduce i (x y i)).mul_left (c i)
  have hf : Function.Injective f := by
    intro a b hab
    have h₁ : r a = r b := congrArg Prod.fst hab
    have h₂ : z a / M = z b / M := congrArg (fun p => p.2.val) hab
    have h₃ : z a ≡ z b [MOD M] := Int.natCast_modEq_iff.mp (by
      rw [hz, hz]
      apply Int.ModEq.add_right
      exact (hr a).trans (h₁ ▸ hr b).symm)
    change z a % M = z b % M at h₃
    have h₄ : z a = z b := by
      rw [← Nat.mod_add_div (z a) M, ← Nat.mod_add_div (z b) M, h₂, h₃]
    apply Subtype.ext
    have hh := congrArg (fun t : ℕ => (t : ℤ)) h₄
    rw [hz, hz] at hh
    exact add_right_cancel hh
  have hcard := Fintype.card_le_of_injective f hf
  change S.ncard ≤ _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa using hcard

private noncomputable def progressionPrimes (B X : ℕ) : Finset ℕ :=
  (range X).filter fun p => p.Prime ∧ (p : ZMod B) = 1

private lemma mem_progressionPrimes {B X p : ℕ} :
    p ∈ progressionPrimes B X ↔ p < X ∧ p.Prime ∧ (p : ZMod B) = 1 := by
  simp [progressionPrimes]

private lemma common_period {B X : ℕ} (hB : 3 ≤ B) {a : ℕ}
    (ha : 0 < a) (ha' : a ≤ 3) :
    (a : ℤ) ^ (B * Nat.lcmUpto (X / B)) ≡ 1
      [ZMOD (∏ p ∈ progressionPrimes B X, (p : ℤ))] := by
  rw [← Int.modEq_comm, Int.modEq_iff_dvd]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hp' := (mem_progressionPrimes.mp hp).2.1
    have hq' := (mem_progressionPrimes.mp hq).2.1
    exact (Nat.Prime.coprime_iff_not_dvd hp').mpr
      (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h)) |>.isCoprime
  · intro p hp
    obtain ⟨hpX, hpp, hpB⟩ := mem_progressionPrimes.mp hp
    have hdiv : B ∣ p - 1 :=
      (Nat.modEq_iff_dvd' hpp.one_lt.le).mp
        ((ZMod.natCast_eq_natCast_iff 1 p B).mp (by simpa using hpB.symm))
    have hpB' : B ≤ p - 1 := Nat.le_of_dvd (by have := hpp.one_lt; omega) hdiv
    have hd : p - 1 ∣ B * Nat.lcmUpto (X / B) := by
      have hq : (p - 1) / B ∈ Finset.Icc 1 (X / B) := by
        rw [Finset.mem_Icc]
        exact ⟨(Nat.le_div_iff_mul_le (by omega)).2 (by simpa using hpB'),
          Nat.div_le_div_right (by omega)⟩
      have h := Finset.dvd_lcm (f := id) hq
      simpa only [Nat.lcmUpto, id_eq, Nat.mul_div_cancel' hdiv] using
        Nat.mul_dvd_mul_left B h
    obtain ⟨d, hd⟩ := hd
    have hcop : a.Coprime p := Nat.Coprime.symm <| hpp.coprime_iff_not_dvd.mpr
      fun h => by have := Nat.le_of_dvd ha h; omega
    have hpow := (Nat.ModEq.pow_totient hcop).pow d
    rw [Nat.totient_prime hpp, ← pow_mul, one_pow, ← hd] at hpow
    simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hpow.symm)

/-- The divergence of the prime reciprocal sum makes the totient ratio of
primorials arbitrarily large. -/
private lemma exists_large_totient_ratio (A : ℝ) (hA : 0 < A) :
    ∃ B : ℕ, 3 ≤ B ∧ A * (B.totient : ℝ) < (B : ℝ) := by
  classical
  have hdiv : ∃ N : ℕ, Real.log A <
      ∑ p ∈ (range N).filter Nat.Prime, (p : ℝ)⁻¹ := by
    by_contra! h
    apply not_summable_one_div_on_primes
    refine summable_of_sum_range_le (c := Real.log A) (fun n => Set.indicator_nonneg (fun p _ => by positivity) n)
      (fun N => ?_)
    simpa [sum_filter, Set.indicator_apply, one_div] using h N
  obtain ⟨N, hN⟩ := hdiv
  let L := max N 3
  let B := primorial L
  have hB : 0 < (B : ℝ) := by exact_mod_cast primorial_pos L
  have hsum : Real.log A < ∑ p ∈ Nat.primesLE L, (p : ℝ)⁻¹ := by
    refine hN.trans_le (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    obtain ⟨hpN, hpp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_lt (mem_range.mp hpN)).trans (le_max_left _ _), hpp⟩
  have hprod :
      (∏ p ∈ Nat.primesLE L, (1 - (p : ℝ)⁻¹)) ≤
        Real.exp (-(∑ p ∈ Nat.primesLE L, (p : ℝ)⁻¹)) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
    · simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
  have hsmall : (∏ p ∈ Nat.primesLE L, (1 - (p : ℝ)⁻¹)) < A⁻¹ := by
    refine hprod.trans_lt ?_
    rw [← Real.exp_log hA, ← Real.exp_neg, Real.exp_lt_exp]
    linarith
  have hφ := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors B)
  push_cast at hφ
  change (B.totient : ℝ) = (B : ℝ) * ∏ p ∈ (primorial L).primeFactors, (1 - (p : ℝ)⁻¹)
    at hφ
  rw [primeFactors_primorial] at hφ
  refine ⟨B, ?_, ?_⟩
  · have hb := primorial_mono (le_max_right N (3 : ℕ))
    change 3 ≤ primorial (max N 3)
    norm_num [show primorial 3 = 6 by decide] at hb
    omega
  · rw [hφ, mul_left_comm]
    apply mul_lt_of_lt_one_right hB
    have hh := (lt_div_iff₀ hA).mp (show (∏ p ∈ Nat.primesLE L, (1 - (p : ℝ)⁻¹)) < 1 / A by
      rw [one_div]
      exact hsmall)
    simpa only [mul_comm] using hh

/-- A linear bound on cumulative weights bounds their Dirichlet series by summing
over the intervals `[2^j, 2^(j+1))`. -/
private lemma dirichlet_series_le (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hw₀ : w 0 = 0)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hW : ∀ N : ℕ, ∑ n ∈ range N, w n ≤ K * N + D)
    {x : ℝ} (hx : 1 < x) :
    (∑' n, w n / (n : ℝ) ^ x) ≤ 2 * K / (1 - 2 / (2 : ℝ) ^ x) + 2 * D := by
  let f (n : ℕ) := w n / (n : ℝ) ^ x
  let r := 2 / (2 : ℝ) ^ x
  let s := 1 / (2 : ℝ) ^ x
  let b (j : ℕ) := (2 * K) * r ^ j + D * s ^ j
  have hfx (n : ℕ) : 0 ≤ f n := div_nonneg (hw n) (by positivity)
  have h₂ : (2 : ℝ) < (2 : ℝ) ^ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hx
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := (div_lt_one (by positivity)).2 h₂
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact h₂.le
  have hs₂ : s < 1 := hs₁.trans_lt (by norm_num)
  have hb₀ (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hb₁ := (summable_geometric_of_lt_one hr₀ hr₁).mul_left (2 * K)
  have hb₂ := (summable_geometric_of_lt_one hs₀ hs₂).mul_left D
  have hblock (j : ℕ) :
      ∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), f n ≤ b j := by
    have hpow : (((2 : ℕ) ^ j : ℕ) : ℝ) ^ x = ((2 : ℝ) ^ x) ^ j := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc
      _ ≤ ∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), w n / (((2 : ℕ) ^ j : ℕ) : ℝ) ^ x := by
        refine sum_le_sum fun n hn => div_le_div_of_nonneg_left (hw n) ?_ ?_
        · positivity
        · exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Ico.mp hn).1) (by linarith)
      _ = (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), w n) / (((2 : ℕ) ^ j : ℕ) : ℝ) ^ x :=
        (sum_div ..).symm
      _ ≤ (K * (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ) + D) / (((2 : ℕ) ^ j : ℕ) : ℝ) ^ x := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg
          (fun n hn => mem_range.mpr (mem_Ico.mp hn).2) (fun n _ _ => hw n)).trans (hW _)
      _ = b j := by
        rw [hpow]
        simp only [b, r, s, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow,
          add_div, one_pow]
        ring
  have hpartial (j : ℕ) : ∑ n ∈ range (2 ^ j), f n ≤ ∑ i ∈ range j, b i := by
    induction j with
    | zero => simp [f, hw₀]
    | succ j ih =>
        rw [sum_range_succ, ← sum_range_add_sum_Ico f
          (pow_right_mono₀ (by decide : (1 : ℕ) ≤ 2) j.le_succ)]
        exact add_le_add ih (hblock j)
  calc
    (∑' n, f n) ≤ ∑' j, b j := by
      refine Real.tsum_le_of_sum_range_le hfx fun N => ?_
      exact (sum_le_sum_of_subset_of_nonneg (range_mono N.lt_two_pow_self.le)
        (fun n _ _ => hfx n)).trans ((hpartial N).trans
          ((hb₁.add hb₂).sum_le_tsum (range N) fun j _ => hb₀ j))
    _ = 2 * K / (1 - r) + D / (1 - s) := by
      simp only [b, Summable.tsum_add hb₁ hb₂, tsum_mul_left,
        tsum_geometric_of_lt_one hr₀ hr₁, tsum_geometric_of_lt_one hs₀ hs₂,
        div_eq_mul_inv]
    _ ≤ 2 * K / (1 - r) + 2 * D := by
      gcongr
      apply (div_le_iff₀ (sub_pos.mpr hs₂)).2
      nlinarith [mul_nonneg hD (sub_nonneg.mpr hs₁)]

private lemma geometric_factor_le {x : ℝ} (hx : x ∈ Set.Ioc 1 2) :
    (x - 1) * Real.log 2 / 2 ≤ 1 - 2 / (2 : ℝ) ^ x := by
  let v := (2 : ℝ) ^ (x - 1)
  have hv : 0 < v := by dsimp [v]; positivity
  have hv₁ : 1 ≤ v := by
    simpa only [v, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 0 ≤ x - 1 from sub_nonneg.mpr hx.1.le)
  have hv₂ : v ≤ 2 := by
    simpa only [v, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show x - 1 ≤ 1 by linarith [hx.2])
  have hr : 2 / (2 : ℝ) ^ x = v⁻¹ := by
    dsimp [v]
    rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0), inv_div]
  have hlog := Real.log_le_sub_one_of_pos hv
  change Real.log ((2 : ℝ) ^ (x - 1)) ≤ v - 1 at hlog
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hmul := mul_le_mul_of_nonneg_right hv₂ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv₁))
  rw [mul_sub, mul_one, mul_inv_cancel₀ hv.ne'] at hmul
  rw [hr]
  linarith

open ArithmeticFunction.vonMangoldt in
/-- The pole at one gives a linear lower bound for the sum of logarithms of
primes in the progression along an unbounded sequence of cutoffs. -/
private lemma exists_large_prime_product (B : ℕ) [NeZero B] (L : ℕ) :
    ∃ X ≥ L, Real.log 2 / (8 * (B.totient : ℝ)) * (X : ℝ) <
      ∑ p ∈ progressionPrimes B X, Real.log p := by
  classical
  let a : ZMod B := 1
  let w (n : ℕ) := if n.Prime then residueClass a n else 0
  let u (n : ℕ) := (if n.Prime then 0 else residueClass a n) / n
  let K := Real.log 2 / (8 * (B.totient : ℝ))
  have hw (n : ℕ) : 0 ≤ w n := by
    dsimp [w]
    split_ifs
    · exact residueClass_nonneg a n
    · rfl
  have hw₀ : w 0 = 0 := by simp [w]
  have hφ : (0 : ℝ) < B.totient := by exact_mod_cast B.totient.pos_of_neZero
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hsum (N : ℕ) :
      ∑ n ∈ range N, w n = ∑ n ∈ progressionPrimes B N, Real.log n := by
    rw [progressionPrimes, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime <;> by_cases ha : (n : ZMod B) = 1 <;>
      simp [w, a, hp, ha, Set.indicator_apply, ArithmeticFunction.vonMangoldt_apply_prime]
  by_contra! h
  let D := ∑ n ∈ range L, w n
  have hD : 0 ≤ D := sum_nonneg fun n _ => hw n
  have hW (N : ℕ) : ∑ n ∈ range N, w n ≤ K * N + D := by
    by_cases hNL : L ≤ N
    · rw [hsum]
      exact (h N hNL).trans (le_add_of_nonneg_right hD)
    · apply (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N ≤ L))
          (fun n _ _ => hw n)).trans
      exact le_add_of_nonneg_left (mul_nonneg hK.le (Nat.cast_nonneg N))
  have hu : Summable u := summable_residueClass_non_primes_div a
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (a := a) (show IsUnit a from isUnit_one)
  let R := (B.totient : ℝ)⁻¹ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let H := C + 2 * D + ∑' n, u n
  let t := min 1 (R / (max H 0 + 1))
  have hH : 0 < max H 0 + 1 := by linarith [le_max_right H 0]
  have ht : 0 < t := lt_min zero_lt_one (div_pos hR hH)
  have ht' : t ≤ 1 := min_le_left _ _
  let x := 1 + t
  have hx : x ∈ Set.Ioc 1 2 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx' : x - 1 = t := by dsimp [x]; ring
  have hwhole : Summable (fun n : ℕ => residueClass a n / (n : ℝ) ^ x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx.1))
  have hweights : Summable (fun n : ℕ => w n / (n : ℝ) ^ x) :=
    hwhole.of_nonneg_of_le (fun n => div_nonneg (hw n) (by positivity)) fun n => by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp [w]
      split_ifs
      · rfl
      · exact residueClass_nonneg a n
  have hsplit :
      ∑' n, residueClass a n / (n : ℝ) ^ x ≤ (∑' n, w n / (n : ℝ) ^ x) + (∑' n, u n) := by
    rw [← Summable.tsum_add hweights hu]
    refine hwhole.tsum_le_tsum (fun n => ?_) (hweights.add hu)
    by_cases hp : n.Prime
    · simp [w, u, hp]
    · simp only [w, u, hp, if_false, zero_div, zero_add]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left (residueClass_nonneg a n) (Nat.cast_pos.mpr hn) ?_
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
  have hfac := geometric_factor_le hx
  have hfac₀ : 0 < 1 - 2 / (2 : ℝ) ^ x :=
    (div_pos (mul_pos (sub_pos.mpr hx.1) hlog₂) zero_lt_two).trans_le hfac
  have hgeom : 2 * K / (1 - 2 / (2 : ℝ) ^ x) ≤ R / (x - 1) := by
    apply (div_le_div_iff₀ hfac₀ (sub_pos.mpr hx.1)).2
    calc
      2 * K * (x - 1) = R * ((x - 1) * Real.log 2 / 2) := by
        dsimp [K, R]
        field_simp
        ring
      _ ≤ R * (1 - 2 / (2 : ℝ) ^ x) := mul_le_mul_of_nonneg_left hfac hR.le
  have hlower := hC hx
  have hupper := dirichlet_series_le w hw hw₀ hK.le hD hW hx.1
  have hbound : R / t ≤ H := by
    rw [hx'] at hlower hgeom
    have hcoeff : (B.totient : ℝ)⁻¹ / t = 2 * (R / t) := by dsimp [R]; ring
    rw [hcoeff] at hlower
    dsimp only [H]
    linarith
  have hbound' := (div_le_iff₀ ht).1 hbound
  have hsmall : (max H 0 + 1) * t ≤ R := by
    have hle : t ≤ R / (max H 0 + 1) := min_le_right _ _
    simpa only [mul_comm] using (le_div_iff₀ hH).1 hle
  have hlt : H * t < (max H 0 + 1) * t :=
    mul_lt_mul_of_pos_right (by linarith [le_max_left H 0]) ht
  exact (hbound'.trans_lt (hlt.trans_le hsmall)).false

/-- For sufficiently large `B / φ(B)`, the product of primes congruent to `1`
modulo `B` outgrows the `m`-th power of their common exponent period. -/
private lemma exists_modulus (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M E : ℕ, 0 < M ∧ 0 < E ∧
      (2 : ℤ) ^ E ≡ 1 [ZMOD (M : ℤ)] ∧ (3 : ℤ) ^ E ≡ 1 [ZMOD (M : ℤ)] ∧
      ((E ^ m : ℕ) : ℝ) / (M : ℝ) < δ := by
  classical
  let C := Real.log 4 + 4
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨B, hB, hratio⟩ :=
    exists_large_totient_ratio (8 * ((m : ℝ) * C + 1) / Real.log 2) (by positivity)
  have hBpos : 0 < B := by omega
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hBpos
  let : NeZero B := ⟨hBpos.ne'⟩
  have hφ : (0 : ℝ) < B.totient := by exact_mod_cast Nat.totient_pos.mpr hBpos
  have hmain : ((m : ℝ) * C + 1) / B < Real.log 2 / (8 * (B.totient : ℝ)) := by
    rw [div_lt_div_iff₀ hBreal (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog2] at hratio
    convert hratio using 1 <;> ring
  obtain ⟨L, hL⟩ := exists_nat_gt ((B : ℝ) * ((m : ℝ) * Real.log B - Real.log δ))
  obtain ⟨X, hXL, hX⟩ := exists_large_prime_product B L
  let M := ∏ p ∈ progressionPrimes B X, p
  let E := B * Nat.lcmUpto (X / B)
  have hM : 0 < M := prod_pos fun p hp => (mem_progressionPrimes.mp hp).2.1.pos
  have hE : 0 < E := Nat.mul_pos hBpos (Nat.lcmUpto_pos _)
  have hlogM : Real.log (M : ℝ) = ∑ p ∈ progressionPrimes B X, Real.log p := by
    rw [Nat.cast_prod, Real.log_prod]
    exact fun p hp => Nat.cast_ne_zero.mpr (mem_progressionPrimes.mp hp).2.1.ne_zero
  have hlogE : Real.log (E : ℝ) ≤ Real.log B + C * ((X : ℝ) / B) := by
    change Real.log ((B * Nat.lcmUpto (X / B) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, Real.log_mul hBreal.ne' (by exact_mod_cast Nat.lcmUpto_ne_zero (X / B)),
      ← Chebyshev.psi_eq_log_lcmUpto]
    gcongr
    exact (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (X / B))).trans
      (mul_le_mul_of_nonneg_left Nat.cast_div_le hC.le)
  have hXlarge : (m : ℝ) * Real.log B - Real.log δ < (X : ℝ) / B := by
    apply (lt_div_iff₀ hBreal).2
    exact (by simpa only [mul_comm] using hL : _ < (L : ℝ)).trans_le
      (by exact_mod_cast hXL)
  have hlog : Real.log (((E ^ m : ℕ) : ℝ) / (M : ℝ)) < Real.log δ := by
    rw [Nat.cast_pow, Real.log_div (by positivity) (by positivity), Real.log_pow, hlogM]
    have h₁ := mul_le_mul_of_nonneg_left hlogE (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have h₂ := mul_le_mul_of_nonneg_right hmain.le (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
    rw [div_mul_eq_mul_div, mul_div_assoc] at h₂
    nlinarith
  refine ⟨M, E, hM, hE, ?_, ?_, ?_⟩
  · simpa only [M, E, Nat.cast_prod, Nat.cast_ofNat] using common_period (X := X) hB (a := 2) (by decide) (by decide)
  · simpa only [M, E, Nat.cast_prod, Nat.cast_ofNat] using common_period (X := X) hB (a := 3) (by decide) (by decide)
  · exact (Real.log_lt_log_iff (by positivity) hδ).mp hlog

theorem OMA.solution : type_of% @OMA.S_mo_392622.main := by
  intro n m _ c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, E, _, hE, h₂, h₃, hsmall⟩ := exists_modulus m (half_pos hε)
  have hper (i : Fin m) : base n i ^ E ≡ 1 [ZMOD (M : ℤ)] := by
    unfold base
    split_ifs <;> assumption
  obtain ⟨N, hN⟩ := exists_nat_gt (((E ^ m : ℕ) : ℝ) / (ε / 2))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  have hc := count_values n m c hE hper k
  have hc' : ((Set.Icc (-(k : ℤ)) k ∩ values n m c).ncard : ℝ) ≤
      ((E ^ m : ℕ) : ℝ) * ((2 * (k : ℝ)) / M + 1) := by
    have hh : ((2 * k / M : ℕ) : ℝ) ≤ (2 * (k : ℝ)) / M := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (m := 2 * k) (n := M))
    calc
      _ ≤ ((E ^ m : ℕ) : ℝ) * (((2 * k / M : ℕ) : ℝ) + 1) := by exact_mod_cast hc
      _ ≤ _ := by gcongr
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hN' := (div_lt_iff₀ (half_pos hε)).mp (hN.trans_le hNk)
  have hsmall' := mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ 2 * (k : ℝ) by positivity)
  rw [div_mul_eq_mul_div] at hsmall'
  rw [mul_add, mul_one, ← mul_div_assoc] at hc'
  nlinarith
