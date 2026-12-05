import FormalConjectures.ErdosProblems.«4»

/-!
Rankin's prime gap bound. This rewrite follows Marcus Buffett's completion of
the OpenAI sieve (Left to Solve PR 2593) and senamakel's gap reduction (PR 2097).
The sieve estimates adapt OpenAI's LongGapsBetweenPrimes, revision
03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b, under Apache-2.0 (see LICENSE).
-/

open Finset Filter Real

namespace RankinProof

noncomputable section

private lemma logFour : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  norm_num

private lemma primeLogSum {N : ℕ} (hN : 2 ≤ N) :
    (∑ p ∈ N.primesLE, log p / p) ≤ 3 * log N := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hf : N.factorial.primeFactors = N.primesLE := by
    ext p
    simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp.dvd_factorial.mp hd, hp⟩,
      fun ⟨hpN, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hpN, N.factorial_ne_zero⟩⟩
  have hs : ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * log p ≤ log N.factorial := by
    rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, hf]
    gcongr with p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.mp hp
    have hl : 1 ≤ p.log N := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpn)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_self (p.log N))]
    simpa using single_le_sum (f := fun i : ℕ => N / p ^ i) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < p.log N + 1 by omega))
  have hfact : log N.factorial ≤ (N : ℝ) * log N :=
    (log_le_log (by positivity) (by exact_mod_cast N.factorial_le_pow)).trans_eq (log_pow ..)
  have htheta := Chebyshev.theta_le_log4_mul_x hN₀.le
  rw [Chebyshev.theta_eq_sum_primesLE_log] at htheta
  have hlog4 : log 4 ≤ 2 * log N := by
    rw [logFour]
    gcongr
    exact_mod_cast hN
  apply (mul_le_mul_iff_right₀ hN₀).mp
  calc
    _ = ∑ p ∈ N.primesLE, (N : ℝ) * (log p / p) := mul_sum ..
    _ ≤ ∑ p ∈ N.primesLE, (((N / p : ℕ) : ℝ) * log p + log p) := by
      refine sum_le_sum fun p _ => ?_
      have h : (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
        simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
          (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
      rw [div_eq_mul_inv] at h ⊢
      nlinarith only [mul_le_mul_of_nonneg_right h (log_natCast_nonneg p)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      nlinarith only [hs, hfact, htheta, mul_le_mul_of_nonneg_right hlog4 hN₀.le]

private def euler (N : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ s)⁻¹

private def weight (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' a b := by simp [Nat.cast_mul, mul_rpow]

private lemma eulerSum (N : ℕ) {s : ℝ} (hs : s < 0) :
    HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ s) (euler N s) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := weight s) (fun {p} hp => by
      change ‖(p : ℝ) ^ s‖ < 1
      rw [norm_of_nonneg (by positivity)]
      exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hs) (N + 1)).2

private lemma eulerSmooth {N : ℕ} {s : ℝ} (hs : s < 0) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ s) ≤ euler N s := by
  classical
  rw [← sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun _ _ => by positivity) (eulerSum N hs)

private lemma eulerLower (N : ℕ) : log N ≤ euler N (-1) := by
  have h := eulerSmooth (N := N) (by norm_num : (-1 : ℝ) < 0) (Icc 1 N)
    (fun n hn => Nat.mem_smoothNumbers_of_lt
      (by have := mem_Icc.mp hn; omega) (by have := mem_Icc.mp hn; omega))
  have hlog := log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast, harmonic_eq_sum_Icc] at hlog
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  simp only [rpow_neg_one] at h
  exact hlog.trans h

private lemma eulerZeta (N : ℕ) {s : ℝ} (hs : s < -1) :
    euler N s ≤ 1 + 1 / (-s - 1) := by
  have hsumm := summable_nat_rpow.mpr hs
  have hsum := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ s)
    ((N + 1).smoothNumbers) (fun _ => by positivity) hsumm
  rw [(eulerSum N (by linarith : s < 0)).tsum_eq] at hsum
  have hs₁ := (summable_nat_add_iff 1).mpr hsumm
  rw [hsumm.tsum_eq_zero_add, hs₁.tsum_eq_zero_add] at hsum
  simp only [Nat.cast_zero, zero_rpow (by linarith : s ≠ 0), zero_add, Nat.cast_one, one_rpow] at hsum
  have htail := AntitoneOn.tsum_comp_add_le_integral 1
    (f := fun x : ℝ => x ^ s)
    (fun _ ha _ _ hab => rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by simpa using ha)) hab (by linarith))
    (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
    (fun _ hx => rpow_nonneg (zero_le_one.trans (by simpa using (Set.mem_Ioi.mp hx).le)) _)
  rw [integral_Ioi_rpow_of_lt hs (by norm_num), Nat.cast_one, one_rpow,
    show -1 / (s + 1) = 1 / (-s - 1) by rw [show -s - 1 = -(s + 1) by ring, div_neg, neg_div]] at htail
  exact hsum.trans (add_le_add le_rfl htail)

private lemma factor_pos {p s : ℝ} (hp : 1 < p) (hs : s < 0) :
    0 < 1 - p ^ s := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg hp hs)

-- A single comparison with the exponent to the right of one gives both
-- the unshifted Mertens bound and the estimate for the smooth-number sieve.
private lemma factorCompare {p u t : ℝ} (hp : 2 ≤ p) (hpu : log p ≤ u)
    (hu : 0 < u) (ht : t ≤ 1 / 2) :
    (1 - p ^ (t - 1))⁻¹ ≤ (1 - p ^ (-u⁻¹ - 1))⁻¹ *
      exp ((log p / p) * (4 * exp (t * u) / u)) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 < p := by linarith
  let a := p ^ (t - 1)
  let b := p ^ (-u⁻¹ - 1)
  let q := log p / u
  let d := q * exp (t * u) / p
  have ha : 1 / 4 ≤ 1 - a := by
    have h := (rpow_le_rpow_of_exponent_le hp₁.le (by linarith : t - 1 ≤ -(1 / 2 : ℝ))).trans
      (rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp (by norm_num))
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← sqrt_eq_rpow] at h
    have h' := inv_anti₀ (show (0 : ℝ) < 4 / 3 by norm_num)
      (show 4 / 3 ≤ √(2 : ℝ) by rw [le_sqrt] <;> norm_num)
    norm_num at h'
    change a ≤ (√2)⁻¹ at h
    linarith
  have hb : 0 < 1 - b := factor_pos hp₁ (by linarith [inv_pos.mpr hu])
  have hlog := (log_pos hp₁).le
  have hd : 0 ≤ d := by dsimp [d, q]; positivity
  have hab : a - b ≤ d := by
    have hq : 0 ≤ q := div_nonneg hlog hu.le
    have hq₁ : q ≤ 1 := (div_le_one hu).2 hpu
    have h := convexOn_exp.2 (Set.mem_univ (t * u)) (Set.mem_univ (0 : ℝ))
      hq (sub_nonneg.mpr hq₁) (show q + (1 - q) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
    rw [show q * (t * u) = log p * t by dsimp [q]; field_simp] at h
    have h' : -q + 1 ≤ exp (log p * -u⁻¹) := by
      simpa [show log p * -u⁻¹ = -q by simp [q, div_eq_mul_inv]] using add_one_le_exp (-q)
    change p ^ (t - 1) - p ^ (-u⁻¹ - 1) ≤ q * exp (t * u) / p
    rw [rpow_sub_one hp₀.ne', rpow_sub_one hp₀.ne', rpow_def_of_pos hp₀ t,
      rpow_def_of_pos hp₀ (-u⁻¹), ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h, h']) hp₀.le
  change (1 - a)⁻¹ ≤ (1 - b)⁻¹ * _
  have hden : (0 : ℝ) < 1 / 4 := by norm_num
  rw [← div_eq_inv_mul, le_div_iff₀ hb, show log p / p * (4 * exp (t * u) / u) =
    d / (1 / 4) by dsimp [d, q]; ring]
  calc
    _ = (a - b) / (1 - a) + 1 := by
      field_simp [(hden.trans_le ha).ne']
      ring
    _ ≤ d / (1 / 4) + 1 := add_le_add
      ((div_le_div_of_nonneg_right hab (hden.trans_le ha).le).trans
        (div_le_div_of_nonneg_left hd hden ha)) le_rfl
    _ ≤ _ := add_one_le_exp _

private lemma eulerUpper {N : ℕ} {u t : ℝ} (hN : 2 ≤ N) (hu : 0 < u)
    (hNu : log N ≤ u) (ht : t ≤ 1 / 2) :
    euler N (t - 1) ≤ (1 + u) * exp (12 * exp (t * u)) := by
  have hsum := (primeLogSum hN).trans (by linarith : 3 * log N ≤ 3 * u)
  have hrs : -u⁻¹ - 1 < -1 := by linarith [inv_pos.mpr hu]
  have hpos p (hp : p ∈ N.primesLE) : (2 : ℝ) ≤ p := by
    exact_mod_cast Nat.two_le_of_mem_primesLE hp
  have hcost : 0 ≤ 4 * exp (t * u) / u := by positivity
  calc
    _ ≤ ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-u⁻¹ - 1))⁻¹ *
          exp ((log p / p) * (4 * exp (t * u) / u)) := by
      apply Finset.prod_le_prod
      · exact fun p hp => inv_nonneg.mpr (factor_pos (by linarith [hpos p hp]) (by linarith)).le
      · intro p hp
        refine factorCompare (hpos p hp) ((log_le_log (by linarith [hpos p hp]) ?_).trans hNu) hu ht
        exact_mod_cast Nat.le_of_mem_primesLE hp
    _ = euler N (-u⁻¹ - 1) *
          exp ((∑ p ∈ N.primesLE, log p / p) * (4 * exp (t * u) / u)) := by
      rw [euler, prod_mul_distrib, ← exp_sum, ← sum_mul]
    _ ≤ _ := by
      refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
      · have h := eulerZeta N hrs
        rwa [show -(-u⁻¹ - 1) - 1 = u⁻¹ by ring, one_div, inv_inv] at h
      · calc
          _ ≤ (3 * u) * (4 * exp (t * u) / u) := mul_le_mul_of_nonneg_right hsum hcost
          _ = _ := by field_simp [hu.ne']; ring

private lemma greedyProduct {W Z : ℕ} (hW : 2 ≤ W) (hWZ : W ≤ Z) :
    (∏ p ∈ Z.primesLE \ W.primesLE, (1 - (p : ℝ)⁻¹)) ≤
      exp 12 * (1 + log W) / log Z := by
  have hw : 0 < log (W : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < W))
  have hz : 0 < log (Z : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hf p (hp : p ∈ Z.primesLE \ W.primesLE) : 0 < 1 - (p : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast
      (Nat.one_lt_of_mem_primesLE (mem_sdiff.mp hp).1)))
  apply (le_div_iff₀ hz).2
  calc
    _ ≤ (∏ p ∈ Z.primesLE \ W.primesLE, (1 - (p : ℝ)⁻¹)) * euler Z (-1) :=
      mul_le_mul_of_nonneg_left (eulerLower Z) (prod_pos hf).le
    _ = euler W (-1) := by
      simp only [euler, rpow_neg_one, prod_inv_distrib]
      rw [← prod_sdiff (Nat.primesLE_mono hWZ) (f := fun p : ℕ => 1 - (p : ℝ)⁻¹),
        mul_inv_rev, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ (prod_pos hf).ne', one_mul]
    _ ≤ _ := by simpa [mul_comm] using eulerUpper hW hw le_rfl (t := 0) (by norm_num)

private def survivors (S P : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun i => ∀ p ∈ P, i % p ≠ a p

-- For each prime choose a residue containing at least the average number
-- of offsets still available.
private lemma greedy (S P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∃ a, ((survivors S P a).card : ℝ) ≤
      (S.card : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [survivors]⟩
  | @insert p P hp ih =>
    have hp₀ := hP p (mem_insert_self ..)
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp₀
    obtain ⟨a, ha⟩ := ih (fun q hq => hP q (mem_insert_of_mem hq))
    let T := survivors S P a
    have hsum : (∑ r ∈ range p, ((T.filter (fun n => n % p = r)).card : ℝ)) = T.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise
        (f := fun n => n % p) (s := T) (fun n _ => mem_range.mpr (Nat.mod_lt n hp₀))).symm
    obtain ⟨r, _, hr⟩ : ∃ r ∈ range p,
        (T.card : ℝ) / p ≤ ((T.filter (fun n => n % p = r)).card : ℝ) := by
      apply exists_le_of_sum_le (nonempty_range_iff.mpr hp₀.ne')
      simp only [hsum, sum_const, card_range, nsmul_eq_mul]
      field_simp
      rfl
    have hsplit : ((T.filter fun n => n % p = r).card : ℝ) +
        ((T.filter fun n => n % p ≠ r).card : ℝ) = T.card := by
      exact_mod_cast T.card_filter_add_card_filter_not (fun n => n % p = r)
    have hstep : ((T.filter fun n => n % p ≠ r).card : ℝ) ≤ T.card * (1 - (p : ℝ)⁻¹) := by
      rw [div_eq_mul_inv] at hr
      linarith only [hr, hsplit]
    have hupdate q (hq : q ∈ P) : Function.update a p r q = a q :=
      Function.update_of_ne (ne_of_mem_of_not_mem hq hp) r a
    have hT : survivors S (insert p P) (Function.update a p r) = T.filter (fun n => n % p ≠ r) := by
      ext n
      simp +contextual only [survivors, mem_filter, mem_insert, forall_eq_or_imp,
        Function.update_self, T, hupdate]
      tauto
    refine ⟨Function.update a p r, ?_⟩
    rw [hT, prod_insert hp]
    calc
      _ ≤ _ := hstep.trans
        (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpR)))
      _ = _ := by ring

-- A composite survivor with a prime factor above Z must have one
-- factor above X and another above W.
private lemma primeOrSmooth {X W Z H n : ℕ} (hWX : W ≤ X) (hH : H < (X + 1) * (W + 1))
    (hn : n ∈ survivors (Icc 1 H) (X.primesLE \ (Z.primesLE \ W.primesLE)) (fun _ => 0)) :
    n ∈ H.primesLE ∨ n ∈ (Z + 1).smoothNumbers := by
  obtain ⟨hnI, hh⟩ := mem_filter.mp hn
  obtain ⟨hn₁, hnH⟩ := mem_Icc.mp hnI
  by_cases hnp : n.Prime
  · exact Or.inl (Nat.mem_primesLE.mpr ⟨hnH, hnp⟩)
  right
  have hn₀ : n ≠ 0 := by omega
  refine Nat.mem_smoothNumbers.mpr ⟨hn₀, fun p hpf => ?_⟩
  obtain ⟨hp, hpn⟩ := Nat.mem_primeFactorsList hn₀ |>.mp hpf
  by_contra! hpZ
  have hpX : X < p := by
    by_contra! hpX
    exact hh p (by simp [Nat.mem_primesLE, hp, hpX, show ¬ p ≤ Z by omega]) (Nat.mod_eq_zero_of_dvd hpn)
  obtain ⟨k, rfl⟩ := hpn
  have hk : k ≠ 1 := by rintro rfl; simp [hp] at hnp
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn₀)
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk
  have hqW : W < q := by
    by_contra! hqW
    exact hh q (by simp [Nat.mem_primesLE, hq, hqW, hqW.trans hWX])
      (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqk p))
  exact (not_lt_of_ge hnH) (hH.trans_le (Nat.mul_le_mul hpX
    (hqW.trans_le (Nat.le_of_dvd hk₀ hqk))))

private lemma countSmooth {Z H : ℕ} {R t : ℝ} (ht : t < 1) (hR : (H : ℝ) ≤ R)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 H) (hs : ∀ n ∈ S, n ∈ (Z + 1).smoothNumbers) :
    (S.card : ℝ) ≤ R ^ (1 - t) * euler Z (t - 1) := by
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ S, R ^ (1 - t) * (n : ℝ) ^ (t - 1) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn₁, hnH⟩ := mem_Icc.mp (hS hn)
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [show t - 1 = -(1 - t) by ring, rpow_neg hn₀.le, ← div_eq_mul_inv]
      exact (one_le_div (rpow_pos_of_pos hn₀ _)).2
        (rpow_le_rpow hn₀.le ((Nat.cast_le.mpr hnH).trans hR) (by linarith))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (eulerSmooth (by linarith : t - 1 < 0) S hs)
        (rpow_nonneg ((Nat.cast_nonneg H).trans hR) _)

private def scale (x : ℝ) : ℝ :=
  x * log x ^ 2 * log (log (log x)) / log (log x) ^ 2

private def lengthFactor : ℝ := (1 + 360 * exp 12)⁻¹
private lemma lengthFactor_pos : 0 < lengthFactor := by unfold lengthFactor; positivity

private lemma logFloorExp {z : ℝ} (hz : 2 ≤ z) :
    z / 2 ≤ log (⌊exp z⌋₊ : ℝ) := by
  have he : 2 ≤ exp z := by linarith [add_one_le_exp z]
  have hf : exp z / 2 ≤ (⌊exp z⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (exp z)]
  have hl := log_le_log (by positivity) hf
  rw [log_div (exp_pos z).ne' (by norm_num), log_exp] at hl
  linarith [log_two_lt_d9]

-- Sieve first with residue zero outside (W,Z], then use greedy residues
-- inside (W,Z]. The remaining offsets fit into the later prime budget.
private lemma sieve : ∀ᶠ x : ℝ in atTop,
    ∃ a, ((survivors (Icc 1 ⌊lengthFactor * scale x⌋₊) ⌊x⌋₊.primesLE a).card : ℝ) ≤ x := by
  classical
  let η := lengthFactor
  have hη : 0 < η := lengthFactor_pos
  have hη₁ : η ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity : 0 ≤ 360 * exp 12))
  have hηK : η * (360 * exp 12) ≤ 1 := by
    dsimp [η, lengthFactor]
    rw [inv_mul_eq_div, div_le_one (by positivity)]
    linarith
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hll := tendsto_log_atTop.comp tendsto_log_atTop
  have hlll := tendsto_log_atTop.comp hll
  have hsmall : ∀ᶠ x : ℝ in atTop, 30 * log (log x) ^ 2 ≤ log x := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_atTop
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 30 by norm_num),
      tendsto_log_atTop.eventually_gt_atTop 0] with x h hx
    change log (log x) ^ 2 / (1 * log x + 0) ≤ 1 / 30 at h
    rw [one_mul, add_zero, div_le_iff₀ hx] at h
    linarith
  filter_upwards [eventually_ge_atTop (max 2 b), tendsto_log_atTop.eventually_ge_atTop (max 2 η⁻¹),
    hll.eventually_ge_atTop 2, hlll.eventually_ge_atTop 1, hsmall] with x hx hl hB hT hsmall
  let L := log x
  let B := log L
  let T := log B
  change 2 ≤ B at hB
  change 1 ≤ T at hT
  change 30 * B ^ 2 ≤ L at hsmall
  have hx₂ : 2 ≤ x := le_max_left .. |>.trans hx
  have hL : 2 ≤ L := le_max_left .. |>.trans hl
  have hηL : 1 ≤ η * L := (inv_le_iff_one_le_mul₀' hη).1 ((le_max_right ..).trans hl)
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by linarith
  have hB₀ : 0 < B := by linarith
  have hT₀ : 0 < T := by linarith
  have hTB : T ≤ B := by linarith [log_le_sub_one_of_pos hB₀]
  let z := L * T / (15 * B)
  let t := 15 * B / L
  have hz₁ : 2 * B ≤ z := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ = 30 * B ^ 2 := by ring
      _ ≤ L := hsmall
      _ ≤ L * T := le_mul_of_one_le_right hL₀.le hT
  have hz₀ : 0 < z := by linarith
  have hzL : z ≤ L := by
    apply (div_le_iff₀ (by positivity)).2
    gcongr
    linarith
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ 1 / 2 := by
    apply (div_le_iff₀ hL₀).2
    nlinarith only [hsmall, mul_nonneg hB₀.le (show 0 ≤ B - 1 by linarith)]
  have htz : t * z = T := by dsimp [t, z]; field_simp
  let W := ⌊L ^ 2⌋₊
  let Z := ⌊exp z⌋₊
  let X := ⌊x⌋₊
  have hW : 2 ≤ W := by
    apply Nat.le_floor
    simpa using hL.trans (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 2 ≠ 0))
  have hWZ : W ≤ Z := by
    apply Nat.floor_mono
    calc
      L ^ 2 = exp ((2 : ℕ) * B) := by rw [exp_nat_mul, show exp B = L from exp_log hL₀]
      _ ≤ exp z := exp_le_exp.mpr (by simpa using hz₁)
  have hZX : Z ≤ X := Nat.floor_mono ((exp_le_exp.mpr hzL).trans_eq (exp_log hx₀))
  have hW₀ : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hZ₀ : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hlogW : 1 + log W ≤ 3 * B := by
    have h := log_le_log hW₀ (Nat.floor_le (by positivity : 0 ≤ L ^ 2))
    change log W ≤ log (L ^ 2) at h
    rw [log_pow] at h
    push_cast at h
    linarith
  have hlogZ₁ : z / 2 ≤ log Z := logFloorExp (by linarith)
  have hlogZ₂ : log Z ≤ z :=
    (log_le_log hZ₀ (Nat.floor_le (exp_pos z).le)).trans_eq (log_exp z)
  let R := η * scale x
  let H := ⌊R⌋₊
  have hR : x ≤ R := by
    change x ≤ η * (x * L ^ 2 * T / B ^ 2)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    have hBsq : B ^ 2 ≤ L := by nlinarith only [hsmall, sq_nonneg B]
    calc
      _ ≤ (x * L) * (η * L) * T := by
        grw [hBsq, ← hηL, ← hT]
        simp
      _ = _ := by ring
  have hR₀ := hx₀.trans_le hR
  have hHR : (H : ℝ) ≤ R := Nat.floor_le hR₀.le
  have hR' : R ≤ x * L ^ 2 := by
    change η * (x * L ^ 2 * T / B ^ 2) ≤ x * L ^ 2
    have h := hTB.trans (le_self_pow₀ (by linarith : 1 ≤ B) (by decide : 2 ≠ 0))
    rw [mul_div_assoc]
    grw [hη₁, (div_le_one (by positivity : 0 < B ^ 2)).2 h]
    simp
  have hHW : H < (X + 1) * (W + 1) := by
    exact_mod_cast (hHR.trans hR').trans_lt
      (mul_lt_mul_of_pos_of_nonneg' (Nat.lt_floor_add_one x)
        (Nat.lt_floor_add_one (L ^ 2)).le (by positivity) (by positivity))
  let P := Z.primesLE \ W.primesLE
  let S := survivors (Icc 1 H) (X.primesLE \ P) (fun _ => 0)
  let Q := (Icc 1 H).filter (fun n => n ∈ (Z + 1).smoothNumbers)
  have hsub : S ⊆ H.primesLE ∪ Q := by
    intro n hn
    rcases primeOrSmooth (hWZ.trans hZX) hHW hn with hp | hq
    · exact mem_union_left _ hp
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hn).1, hq⟩)
  have hpcount := hb R ((le_max_right .. |>.trans hx).trans hR)
  rw [← Nat.primesLE_card_eq_primeCounting] at hpcount
  have hpc : (H.primesLE.card : ℝ) ≤ 3 * R / L := by
    refine hpcount.trans ?_
    gcongr
    · rw [logFour]; linarith [log_two_lt_d9]
    · exact log_le_log hx₀ hR
  have hE : euler Z (t - 1) ≤ exp (14 * B) := by
    have h := eulerUpper (hW.trans hWZ) hz₀ hlogZ₂ ht
    rw [htz, exp_log hB₀] at h
    calc
      _ ≤ (1 + z) * exp (12 * B) := h
      _ ≤ L ^ 2 * exp (12 * B) := by gcongr; nlinarith
      _ = _ := by
        rw [show 14 * B = 2 * B + 12 * B by ring, exp_add]
        congr 1
        simpa [show exp B = L from exp_log hL₀] using (exp_nat_mul B 2).symm
  have hpow : R ^ (1 - t) ≤ R * exp (-15 * B) := by
    rw [sub_eq_add_neg, rpow_add hR₀, rpow_one]
    gcongr
    calc
      _ ≤ x ^ (-t) := rpow_le_rpow_of_nonpos hx₀ hR (neg_nonpos.mpr ht₀)
      _ = _ := by
        rw [rpow_def_of_pos hx₀]
        congr 1
        change L * -(15 * B / L) = _
        field_simp [hL₀.ne']
  have hqc : (Q.card : ℝ) ≤ R / L := by
    calc
      _ ≤ R ^ (1 - t) * euler Z (t - 1) :=
        countSmooth (by linarith) hHR Q (filter_subset ..) (fun n hn => (mem_filter.mp hn).2)
      _ ≤ (R * exp (-15 * B)) * exp (14 * B) := by
        refine mul_le_mul hpow hE ?_ (by positivity)
        exact (prod_pos fun p hp => inv_pos.mpr (factor_pos
          (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp) (by linarith))).le
      _ = _ := by
        rw [mul_assoc, ← exp_add, show -15 * B + 14 * B = -B by
          ring, exp_neg, exp_log hL₀, div_eq_mul_inv]
  have hSc : (S.card : ℝ) ≤ 4 * R / L := by
    have he : (S.card : ℝ) ≤ (H.primesLE.card : ℝ) + Q.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
    calc
      _ ≤ (H.primesLE.card : ℝ) + Q.card := he
      _ ≤ 3 * R / L + R / L := add_le_add hpc hqc
      _ = _ := by ring
  have hP : P ⊆ X.primesLE := fun p hp => Nat.primesLE_mono hZX (mem_sdiff.mp hp).1
  obtain ⟨a, ha⟩ := greedy S P (fun p hp => (Nat.prime_of_mem_primesLE (hP hp)).pos)
  let r (p : ℕ) := if p ∈ P then a p else 0
  have hsurv : survivors (Icc 1 H) X.primesLE r ⊆ survivors S P a := by
    intro n hn
    obtain ⟨hn, h⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hn, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨hp, hp'⟩ := mem_sdiff.mp hp
      simpa [r, hp'] using h p hp
    · intro p hp
      simpa [r, hp] using h p (hP hp)
  have hprod : (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ≤ 6 * exp 12 * B / z := by
    refine (greedyProduct hW hWZ).trans ?_
    calc
      _ ≤ exp 12 * (3 * B) / (z / 2) := by gcongr
      _ = _ := by ring
  refine ⟨r, ?_⟩
  calc
    _ ≤ (S.card : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) :=
      (Nat.cast_le.mpr (card_le_card hsurv)).trans ha
    _ ≤ (4 * R / L) * (6 * exp 12 * B / z) := by
      refine mul_le_mul hSc hprod ?_ (by positivity)
      exact prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.one_lt_of_mem_primesLE (hP hp)).le))
    _ = η * (360 * exp 12) * x := by
      change (4 * (η * (x * L ^ 2 * T / B ^ 2)) / L) *
        (6 * exp 12 * B / (L * T / (15 * B))) = _
      field_simp [hL₀.ne', hB₀.ne', hT₀.ne']
      ring
    _ ≤ x := mul_le_of_le_one_left hx₀.le hηK

-- Assign one unused prime to each survivor and solve the congruences.
private lemma cover {H X y : ℕ} (hX : X ≤ y) (a : ℕ → ℕ)
    (hc : (survivors (Icc 1 H) X.primesLE a).card ≤ (y.primesLE \ X.primesLE).card) :
    ∃ r : ℕ, ∀ i ∈ Icc 1 H, ∃ p ∈ y.primesLE, p ∣ r + i := by
  classical
  let S := survivors (Icc 1 H) X.primesLE a
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := S)
    (s := y.primesLE \ X.primesLE) (by simpa [S] using hc)
  have hem (s : S) := mem_sdiff.mp (he ⟨s, rfl⟩)
  let b (p : ℕ) := if h : ∃ s : S, e s = p then h.choose.val else a p
  have hcover (i : ℕ) (hi : i ∈ Icc 1 H) : ∃ p ∈ y.primesLE, i % p = b p % p := by
    by_cases hs : i ∈ S
    · let s : S := ⟨i, hs⟩
      have h : ∃ u : S, e u = e s := ⟨s, rfl⟩
      refine ⟨e s, (hem s).1, ?_⟩
      simp only [b, dif_pos h, e.injective h.choose_spec]
      rfl
    · obtain ⟨p, hp, hi⟩ : ∃ p ∈ X.primesLE, i % p = a p := by
        simpa [S, survivors, hi] using hs
      have hn : ¬ ∃ s : S, e s = p := by
        rintro ⟨s, rfl⟩
        exact (hem s).2 hp
      refine ⟨p, Nat.primesLE_mono hX hp, ?_⟩
      have hb : b p = a p := dif_neg hn
      rw [hb, ← hi, Nat.mod_mod]
  let r := Nat.chineseRemainderOfFinset (fun p => p - b p % p) id y.primesLE
    (fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero)
    (fun _ hp _ hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).2 hpq)
  refine ⟨r.val, fun i hi => ?_⟩
  obtain ⟨p, hp, hmod⟩ := hcover i hi
  have hd := (r.property p hp).add_right i
  refine ⟨p, hp, (hd.dvd_iff (dvd_refl p)).2 ?_⟩
  have hh : i ≡ b p % p [MOD p] := by simpa [Nat.ModEq] using hmod
  rw [((hh.add_left (p - b p % p)).dvd_iff (dvd_refl p)),
    Nat.sub_add_cancel (Nat.mod_lt _ (Nat.prime_of_mem_primesLE hp).pos).le]

-- Translate the CRT solution just past the prime with index 4^(y+1).
private lemma coveredGap {y H r : ℕ}
    (hr : ∀ i ∈ Icc 1 H, ∃ p ∈ y.primesLE, p ∣ r + i) :
    ∃ n : ℕ, 4 ^ (y + 1) ≤ n ∧ n ≤ 2 * 4 ^ (y + 1) ∧
      (H : ℝ) + 1 ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
  let N := 4 ^ (y + 1)
  let P := primorial y
  let p := Nat.nth Nat.Prime N
  let m := r % P + P * (p / P + 1)
  have hP : 0 < P := primorial_pos y
  have hPN : 2 * P ≤ N := by
    dsimp [P, N]
    rw [pow_succ]
    have := primorial_le_four_pow y
    omega
  have hsplit := Nat.div_add_mod p P
  have hrem := Nat.mod_lt p hP
  have hr' := Nat.mod_lt r hP
  have hdist : p ≤ m ∧ m < p + 2 * P := by
    dsimp only [m]
    rw [mul_add, mul_one]
    constructor <;> omega
  have hspread := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat N N
  change N + p ≤ Nat.nth Nat.Prime (N + N) at hspread
  have hmhi : m < Nat.nth Nat.Prime (2 * N) := by rw [two_mul]; omega
  have hyN : y ≤ N := (Nat.le_succ y).trans (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hcomp (i : ℕ) (hi : 1 ≤ i) (hH : i ≤ H) : ¬ (m + i).Prime := by
    intro hp
    obtain ⟨q, hq, hd⟩ := hr i (mem_Icc.mpr ⟨hi, hH⟩)
    have hqP : q ∣ P := by simpa [P, primorial_eq_prod_primesLE] using dvd_prod_of_mem id hq
    have hmod : m ≡ r [MOD P] := by simp [Nat.ModEq, m]
    have hd' := ((hmod.add_right i).dvd_iff hqP).2 hd
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hq) hp).1 hd'
    have hq' := Nat.le_of_mem_primesLE hq
    have hp' : N + 2 ≤ p := Nat.add_two_le_nth_prime N
    omega
  let k := Nat.primeCounting m
  let n := k - 1
  have hk : N + 1 ≤ k :=
    (Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N).ge.trans
      (Nat.monotone_primeCounting hdist.1)
  have hn : n + 1 = k := by dsimp [n]; omega
  have hnext : m + H + 1 ≤ Nat.nth Nat.Prime k := by
    have h := Nat.le_nth_count Nat.infinite_setOfPred_prime (m + 1)
    change m + 1 ≤ Nat.nth Nat.Prime k at h
    by_contra! hc
    let i := Nat.nth Nat.Prime k - m
    have he : m + i = Nat.nth Nat.Prime k := by dsimp [i]; omega
    exact hcomp i (by omega) (by omega) (he.symm ▸ Nat.prime_nth_prime k)
  have hprev : Nat.nth Nat.Prime n ≤ m := by
    have h := Nat.nth_lt_of_lt_count (p := Nat.Prime)
      (show n < Nat.count Nat.Prime (m + 1) from lt_of_lt_of_eq (Nat.lt_succ_self n) hn)
    omega
  have hupper : k ≤ 2 * N := Nat.le_nth_of_count_le (Nat.succ_le_of_lt hmhi)
  refine ⟨n, by omega, by omega, ?_⟩
  rw [hn]
  have hnr : (m : ℝ) + H + 1 ≤ Nat.nth Nat.Prime k := by exact_mod_cast hnext
  have hpr : (Nat.nth Nat.Prime n : ℝ) ≤ m := by exact_mod_cast hprev
  linarith

private lemma logIndex {y n : ℕ} (hn : 4 ^ (y + 1) ≤ n) (hn' : n ≤ 2 * 4 ^ (y + 1)) :
    (y : ℝ) ≤ log n ∧ log n ≤ 2 * y + 3 := by
  have hlo : (4 : ℝ) ^ (y + 1) ≤ n := by exact_mod_cast hn
  have hhi : (n : ℝ) ≤ 2 * 4 ^ (y + 1) := by exact_mod_cast hn'
  have hl := log_le_log (by positivity) hlo
  have hu := log_le_log ((by positivity : 0 < (4 : ℝ) ^ (y + 1)).trans_le hlo) hhi
  rw [log_pow] at hl
  rw [log_mul (by norm_num) (by positivity), log_pow] at hu
  push_cast at hl hu
  have h4 : 1 ≤ log 4 := by rw [logFour]; linarith [log_two_gt_d9]
  have h4' : log 4 ≤ 2 := by rw [logFour]; linarith [log_two_lt_d9]
  have hy₀ : 0 ≤ (y : ℝ) + 1 := by positivity
  exact ⟨by nlinarith only [hl, mul_le_mul_of_nonneg_left h4 hy₀],
    by nlinarith only [hu, log_two_lt_d9, mul_le_mul_of_nonneg_left h4' hy₀]⟩

private lemma largeGaps : ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, x ≤ n ∧
    lengthFactor / 256 * log (log n) * log (log (log (log n))) /
      log (log (log n)) ^ 2 * log n <
      (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
  have hll := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [sieve, eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 2,
    hll.eventually_ge_atTop 2, (tendsto_log_atTop.comp hll).eventually_ge_atTop 1,
    isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 64 by norm_num)] with x hs hx hl hb ht hsmall
  let L := log x
  let B := log L
  let T := log B
  change 2 ≤ B at hb
  change 1 ≤ T at ht
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by linarith
  have hB₀ : 0 < B := by linarith
  let y := ⌈16 * x * L⌉₊
  have hy₁ : 16 * x * L ≤ (y : ℝ) := Nat.le_ceil _
  have hxL : 2 * x ≤ x * L := by
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hl hx₀.le)
  have hy₂ : 2 * (y : ℝ) + 3 ≤ 64 * x * L := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 16 * x * L by positivity)
    nlinarith only [hc, hx, hxL]
  have hxy : x ≤ (y : ℝ) := by nlinarith only [hy₁, hx₀, hxL]
  have hsmall' : L ≤ 1 / 64 * x := by
    simpa [abs_of_nonneg (show 0 ≤ log x from hL₀.le), norm_of_nonneg hx₀.le] using hsmall
  have hlogSq {a : ℝ} (ha : 0 < a) (hu : a ≤ 64 * x * L) : log a ≤ 2 * L := by
    calc
      _ ≤ log (x ^ 2) := log_le_log ha (hu.trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hsmall' hx₀.le]))
      _ = _ := by simp [log_pow, L]
  have hyℓ : log y ≤ 2 * L := hlogSq (hx₀.trans_le hxy)
    (by linarith only [hy₂, Nat.cast_nonneg (α := ℝ) y])
  have hyπ : 2 * x ≤ (y.primeCounting : ℝ) := by
    have hy₀ : (0 : ℝ) < y := hx₀.trans_le hxy
    have hπ := (div_le_iff₀ (log_pos (by linarith : 1 < (y : ℝ)))).1 (Chebyshev.pi_ge y)
    have hlog := log_le_log (by positivity : 0 < (y : ℝ) + 1)
      (show (y : ℝ) + 1 ≤ 2 * y by linarith)
    rw [log_mul (by norm_num) hy₀.ne'] at hlog
    apply (mul_le_mul_iff_right₀ hL₀).mp
    nlinarith only [hy₁, hπ, hlog, log_two_lt_d9, hyℓ, hl, mul_le_mul_of_nonneg_right hx hL₀.le,
      mul_le_mul_of_nonneg_left (show 1 / 2 ≤ log 2 by linarith [log_two_gt_d9]) hy₀.le,
      mul_le_mul_of_nonneg_left hyℓ (Nat.cast_nonneg (α := ℝ) y.primeCounting)]
  let X := ⌊x⌋₊
  let H := ⌊lengthFactor * scale x⌋₊
  have hXy : X ≤ y := by exact_mod_cast (Nat.floor_le hx₀.le).trans hxy
  have hXnat : X.primesLE.card ≤ X := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    simpa using card_filter_le (s := Icc 1 X) (p := Nat.Prime)
  have hX := (Nat.cast_le.mpr hXnat).trans (Nat.floor_le hx₀.le)
  obtain ⟨a, ha⟩ := hs
  have hcard : (survivors (Icc 1 H) X.primesLE a).card ≤ (y.primesLE \ X.primesLE).card := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hc := card_le_card_sdiff_add_card (s := y.primesLE) (t := X.primesLE)
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    have hc' := (Nat.cast_le (α := ℝ)).2 hc
    push_cast at hc'
    linarith only [ha, hX, hc', hyπ]
  obtain ⟨r, hr⟩ := cover hXy a hcard
  obtain ⟨n, hn, hn', hgap⟩ := coveredGap hr
  obtain ⟨hiny, hina⟩ := logIndex hn hn'
  let A := log (n : ℝ)
  have hxA : x ≤ A := hxy.trans hiny
  have hA := hina.trans hy₂
  have hlogA : L ≤ log A := log_le_log hx₀ hxA
  have hlogA' := hlogSq (hx₀.trans_le hxA) hA
  have hlogA₀ : 0 < log A := hL₀.trans_le hlogA
  have hloglogA : B ≤ log (log A) := log_le_log hL₀ hlogA
  have hloglogA' : log (log A) ≤ 2 * B := by
    have h := log_le_log hlogA₀ hlogA'
    rw [log_mul (by norm_num) hL₀.ne'] at h
    linarith only [h, hb, log_two_lt_d9]
  have hloglogA₀ : 0 < log (log A) := hB₀.trans_le hloglogA
  have hlog3A : log (log (log A)) ≤ 2 * T := by
    have h := log_le_log hloglogA₀ hloglogA'
    rw [log_mul (by norm_num) hB₀.ne'] at h
    linarith only [h, ht, log_two_lt_d9]
  have hlog3A₀ : 0 ≤ log (log (log A)) :=
    (show 0 ≤ T by linarith).trans (log_le_log hB₀ hloglogA)
  have hscale : lengthFactor / 256 * log A * log (log (log A)) / log (log A) ^ 2 * A ≤
      lengthFactor * scale x := by
    have := lengthFactor_pos
    calc
      _ ≤ lengthFactor / 256 * (2 * L) * (2 * T) / B ^ 2 * (64 * x * L) := by gcongr
      _ = _ := by
        change _ = lengthFactor * (x * L ^ 2 * T / B ^ 2)
        ring
  refine ⟨n, ?_, hscale.trans_lt ((Nat.lt_floor_add_one _).trans_le hgap)⟩
  exact hxA.trans (log_le_self (Nat.cast_nonneg _))

end
end RankinProof

open RankinProof in
theorem OMA.solution : type_of% @Erdos4.erdos_4.variants.rankin := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp largeGaps
  refine ⟨lengthFactor / 256, div_pos lengthFactor_pos (by norm_num), Set.infinite_of_forall_exists_gt ?_⟩
  intro k
  obtain ⟨n, hn, hgap⟩ := hb (max b (k + 1)) (le_max_left ..)
  exact ⟨n, hgap, by
    exact_mod_cast ((show (k : ℝ) < k + 1 by linarith).trans_le ((le_max_right ..).trans hn))⟩
