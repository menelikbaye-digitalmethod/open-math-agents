import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
The periodic-residue remainder for the Selberg prime-pair sieve.

Credit for the registered reduction: @hoodbroskillson, PR #101954.
For the classical residue-class remainder argument, see Zeév Rudnick,
"Selberg's sieve — twin primes" (2015), §1.
The divisor-pair argument below allows nonsquarefree moduli.
-/

open Filter Finset

namespace SelbergRemainders

/-- Shift the interval by one to use the library count on a half-open range. -/
private theorem count_ioc_mod_bounds {m : ℕ} (hm : 0 < m) (N r : ℕ) :
    let C := ((Ioc 0 N).filter (fun n : ℕ => n ≡ r [MOD m])).card
    N / m ≤ C ∧ C ≤ N / m + 1 := by
  let v := r + m - 1
  have hv : v + 1 ≡ r [MOD m] := by
    dsimp only [v]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r + m)]
    simp [Nat.ModEq]
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hset :
      ((range N).filter (fun n => n ≡ v [MOD m])).map e =
        (Ioc 0 N).filter (fun n : ℕ => n ≡ r [MOD m]) := by
    ext n
    simp only [Finset.mem_map, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨x, ⟨hx, hxm⟩, rfl⟩
      change (0 < x + 1 ∧ x + 1 ≤ N) ∧ x + 1 ≡ r [MOD m]
      exact ⟨⟨by omega, by omega⟩, (hxm.add_right 1).trans hv⟩
    · rintro ⟨⟨hp, hN⟩, hnr⟩
      refine ⟨n - 1, ⟨by omega, ?_⟩, by change n - 1 + 1 = n; omega⟩
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel hp]
      exact hnr.trans hv.symm
  dsimp only
  rw [← hset, card_map, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hm]
  split_ifs <;> omega

private theorem periodic_error_le {m : ℕ} (hm : 0 < m) (N : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P (n % m) ↔ P n) :
    |(((Ioc 0 N).filter P).card : ℝ) -
      (N : ℝ) / (m : ℝ) * (((range m).filter P).card : ℝ)| ≤
      (((range m).filter P).card : ℝ) := by
  let T := (range m).filter P
  let A := ((Ioc 0 N).filter P).card
  have hsum : A = ∑ r ∈ T, ((Ioc 0 N).filter (fun n => n % m = r)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    apply congrArg Finset.card
    ext n
    simp [T, Nat.mod_lt _ hm, hP]
  have hres r (hr : r ∈ T) :
      (N / m ≤ ((Ioc 0 N).filter (fun n => n % m = r)).card) ∧
        ((Ioc 0 N).filter (fun n => n % m = r)).card ≤ N / m + 1 := by
    have hrm : r < m := mem_range.mp (mem_filter.mp hr).1
    have hfilter : (Ioc 0 N).filter (fun n => n % m = r) =
        (Ioc 0 N).filter (fun n : ℕ => n ≡ r [MOD m]) := by
      ext n
      simp [Nat.ModEq, Nat.mod_eq_of_lt hrm]
    rw [hfilter]
    exact count_ioc_mod_bounds hm N r
  have hlo : T.card * (N / m) ≤ A := by
    rw [hsum]
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (s := T) (f := fun _ => N / m) (fun r hr => (hres r hr).1))
  have hhi : A ≤ T.card * (N / m + 1) := by
    rw [hsum]
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (s := T) (g := fun _ => N / m + 1) (fun r hr => (hres r hr).2))
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hqL : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  have hqU : (N : ℝ) / m ≤ ((N / m : ℕ) : ℝ) + 1 := by
    apply le_of_lt
    rw [div_lt_iff₀ hmR]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (N / m))
  change |(A : ℝ) - (N : ℝ) / m * (T.card : ℝ)| ≤ (T.card : ℝ)
  have hloR : (T.card : ℝ) * ((N / m : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hlo
  have hhiR : (A : ℝ) ≤ (T.card : ℝ) * (((N / m : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
  have hT : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hL := mul_le_mul_of_nonneg_left hqL hT
  have hU := mul_le_mul_of_nonneg_left hqU hT
  exact abs_le.mpr ⟨by nlinarith only [hU, hloR], by nlinarith only [hL, hhiR]⟩

private theorem divisors_card_le (d : ℕ) (hd : 0 < d) : d.divisors.card ≤ 2 * d.sqrt := by
  let small := Icc 1 d.sqrt
  have hsub : d.divisors ⊆ small ∪ small.image (d / ·) := by
    intro u hu
    obtain ⟨hud, _⟩ := Nat.mem_divisors.mp hu
    have hup := Nat.pos_of_dvd_of_pos hud hd
    by_cases hus : u ≤ d.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hup, hus⟩)
    · have hprod : d = u * (d / u) := (Nat.mul_div_cancel_left' hud).symm
      have hvp : 0 < d / u := Nat.div_pos (Nat.le_of_dvd hd hud) hup
      have hvs : d / u ≤ d.sqrt := by
        by_contra! hv
        have hm : (d.sqrt + 1) * (d.sqrt + 1) ≤ u * (d / u) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact (not_le_of_gt (Nat.lt_succ_sqrt d)) (hm.trans (le_of_eq hprod.symm))
      have hdiv : d / (d / u) = u := by
        conv_lhs => congr; rw [hprod]
        exact Nat.mul_div_cancel u hvp
      exact mem_union_right _ (mem_image.mpr ⟨d / u, mem_Icc.mpr ⟨hvp, hvs⟩, hdiv⟩)
  calc
    d.divisors.card ≤ (small ∪ small.image (d / ·)).card := card_le_card hsub
    _ ≤ small.card + (small.image (d / ·)).card := card_union_le _ _
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = 2 * d.sqrt := by simp [small, Nat.card_Icc, two_mul]

/-- A compatible pair of residues has one class modulo the least common multiple. -/
private theorem fibre_card_le (W u v a b : ℕ) (hu : 0 < u) (hv : 0 < v) (hab : a ≠ b) :
    ((range (W * (u * v))).filter (fun x => u ∣ x + a ∧ v ∣ x + b)).card ≤
      W * a.dist b := by
  let T := (range (W * (u * v))).filter (fun x => u ∣ x + a ∧ v ∣ x + b)
  let l := u.lcm v
  let g := u.gcd v
  have hl : 0 < l := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hu.ne' hv.ne')
  have hperiod : W * (u * v) = (W * g) * l := by
    rw [Nat.mul_assoc, Nat.gcd_mul_lcm]
  change T.card ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx⟩ := hT
    obtain ⟨_, hxa, hxb⟩ := mem_filter.mp hx
    have hga : g ∣ x + a := (Nat.gcd_dvd_left u v).trans hxa
    have hgb : g ∣ x + b := (Nat.gcd_dvd_right u v).trans hxb
    have hdist_dvd : g ∣ a.dist b := by
      rcases le_total a b with hab | hba
      · rw [Nat.dist_eq_sub_of_le hab]
        simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hgb hga
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
        simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hga hgb
    have hcard : T.card ≤ W * g := by
      rw [← card_range (W * g)]
      refine card_le_card_of_injOn (fun y => y / l) ?_ ?_
      · intro y hy
        have hyl := mem_range.mp (mem_filter.mp hy).1
        rw [hperiod] at hyl
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr hyl)
      · intro y hy z hz hc
        obtain ⟨_, hya, hyb⟩ := mem_filter.mp hy
        obtain ⟨_, hza, hzb⟩ := mem_filter.mp hz
        have hm₁ : y ≡ z [MOD u] := Nat.ModEq.add_right_cancel' a
          (hya.modEq_zero_nat.trans hza.zero_modEq_nat)
        have hm₂ : y ≡ z [MOD v] := Nat.ModEq.add_right_cancel' b
          (hyb.modEq_zero_nat.trans hzb.zero_modEq_nat)
        have hmod : y % l = z % l := Nat.mod_lcm hm₁ hm₂
        change y / l = z / l at hc
        exact (Nat.mod_add_div y l).symm.trans (by rw [hmod, hc, Nat.mod_add_div])
    have hdist := Nat.dist_pos_of_ne hab
    exact hcard.trans (Nat.mul_le_mul_left W (Nat.le_of_dvd hdist hdist_dvd))
  · simp [not_nonempty_iff_eq_empty.mp hT]

private noncomputable def remainder (W d N a b : ℕ) (r : ZMod W) : ℝ :=
  (((Ioc 0 N).filter (fun x : ℕ => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card : ℝ) -
    ((N : ℝ) / ((W : ℝ) * (d : ℝ))) *
      (((range (W * d)).filter (fun x : ℕ =>
        (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card : ℝ)

private def uniformRemainder (W a b : ℕ) (r : ZMod W) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (W : ℝ) / (N : ℝ) * Real.log ((N : ℝ) + 2) ^ 2 *
      ∑ d₁ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)),
        ∑ d₂ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)), |remainder W (d₁.lcm d₂) N a b r| ≤ C
private theorem roots_card_le {W d a b : ℕ} (hd : 0 < d) (hab : a ≠ b) (r : ZMod W) :
    ((range (W * d)).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card ≤ 2 * W * a.dist b * d.sqrt := by
  let T := (range (W * d)).filter (fun x : ℕ => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))
  let part := fun u => (range (W * d)).filter (fun x => u ∣ x + a ∧ d / u ∣ x + b)
  have hsub : T ⊆ d.divisors.biUnion part := by
    intro x hx
    obtain ⟨hx, _, hroot⟩ := mem_filter.mp hx
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hroot
    have hud : u ∣ d := huv ▸ Nat.dvd_mul_right u v
    have hdiv : d / u = v := by
      rw [← huv, Nat.mul_div_cancel_left v (Nat.pos_of_dvd_of_pos hud hd)]
    refine mem_biUnion.mpr ⟨u, Nat.mem_divisors.mpr ⟨hud, hd.ne'⟩, mem_filter.mpr ⟨hx, hu, ?_⟩⟩
    rw [hdiv]
    exact hv
  calc
    T.card ≤ (d.divisors.biUnion part).card := card_le_card hsub
    _ ≤ ∑ u ∈ d.divisors, (part u).card := card_biUnion_le
    _ ≤ ∑ _ ∈ d.divisors, W * a.dist b := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hud, _⟩ := Nat.mem_divisors.mp hu
      have hu0 := Nat.pos_of_dvd_of_pos hud hd
      have hv0 := Nat.div_pos (Nat.le_of_dvd hd hud) hu0
      simpa only [part, Nat.mul_div_cancel_left' hud] using
        fibre_card_le W u (d / u) a b hu0 hv0 hab
    _ = d.divisors.card * (W * a.dist b) := sum_const_nat (fun _ _ => rfl)
    _ ≤ (2 * d.sqrt) * (W * a.dist b) :=
      Nat.mul_le_mul_right _ (divisors_card_le d hd)
    _ = 2 * W * a.dist b * d.sqrt := by ring

private theorem remainder_le {W d a b : ℕ} (hW : 0 < W) (hd : 0 < d) (hab : a ≠ b)
    (N : ℕ) (r : ZMod W) :
    |remainder W d N a b r| ≤ 2 * (W : ℝ) * (a.dist b : ℝ) * (d.sqrt : ℝ) := by
  let P : ℕ → Prop := fun x => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b)
  have hP (x : ℕ) : P (x % (W * d)) ↔ P x := by
    have hmod := Nat.mod_modEq x (W * d)
    have hw := hmod.of_dvd (Nat.dvd_mul_right W d)
    have hd' := hmod.of_dvd (Nat.dvd_mul_left d W)
    have hw' := (ZMod.natCast_eq_natCast_iff _ _ W).mpr hw
    have hp := (hd'.add_right a).mul (hd'.add_right b)
    exact and_congr (by rw [hw']) (hp.dvd_iff dvd_rfl)
  have herr := periodic_error_le (Nat.mul_pos hW hd) N P hP
  have hbound := roots_card_le hd hab r
  have hboundR : (((range (W * d)).filter P).card : ℝ) ≤
      2 * (W : ℝ) * (a.dist b : ℝ) * (d.sqrt : ℝ) := by
    exact_mod_cast hbound
  simpa only [remainder, P, Nat.cast_mul] using herr.trans hboundR

private theorem log_scale_le (N z : ℕ) (hN : 1 ≤ N) (hz : z ^ 4 ≤ N) :
    (Real.log ((N : ℝ) + 2)) ^ 2 * (z : ℝ) ^ 3 ≤ 192 * (N : ℝ) := by
  let x : ℝ := (N : ℝ) + 2
  let t := x ^ (1 / 8 : ℝ)
  have hx : 0 ≤ x := by positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hx _
  have ht8 : t ^ 8 = x := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hz4 : (z : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hz
  have hzt : (z : ℝ) ≤ t ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (sq_nonneg t) ?_
    rw [show (t ^ 2) ^ 4 = t ^ 8 by ring, ht8]
    exact hz4.trans (by dsimp only [x]; linarith)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog : Real.log x ≤ 8 * t := by
    have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 8 by norm_num)
    convert h using 1
    dsimp only [t]
    ring
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  change (Real.log x) ^ 2 * (z : ℝ) ^ 3 ≤ _
  calc
    _ ≤ (8 * t) ^ 2 * (t ^ 2) ^ 3 := by gcongr
    _ = 64 * x := by rw [← ht8]; ring
    _ ≤ 192 * (N : ℝ) := by dsimp only [x]; linarith

private theorem uniform_remainder_bound {W a b : ℕ} (hW : 0 < W) (hab : a ≠ b) (r : ZMod W) :
    uniformRemainder W a b r := by
  let K : ℝ := 2 * (W : ℝ) * (a.dist b : ℝ)
  have hWP : (0 : ℝ) < W := by exact_mod_cast hW
  have hdP : (0 : ℝ) < (a.dist b : ℝ) := by exact_mod_cast Nat.dist_pos_of_ne hab
  have hKP : 0 < K := by dsimp only [K]; positivity
  refine ⟨192 * (W : ℝ) * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let z := Nat.sqrt (Nat.sqrt N)
  have hz4 : z ^ 4 ≤ N := by
    calc
      z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ N.sqrt * N.sqrt :=
        Nat.mul_le_mul (Nat.sqrt_le N.sqrt) (Nat.sqrt_le N.sqrt)
      _ ≤ N := Nat.sqrt_le N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpoint (d₁ d₂ : ℕ) (h₁ : d₁ ∈ Icc 1 z) (h₂ : d₂ ∈ Icc 1 z) :
      |remainder W (d₁.lcm d₂) N a b r| ≤ K * (z : ℝ) := by
    have h₁' := mem_Icc.mp h₁
    have h₂' := mem_Icc.mp h₂
    have h₁p : 0 < d₁ := h₁'.1
    have h₂p : 0 < d₂ := h₂'.1
    have hl := Nat.pos_of_ne_zero (Nat.lcm_ne_zero h₁p.ne' h₂p.ne')
    have hdz : d₁.lcm d₂ ≤ z * z :=
      (Nat.le_of_dvd (Nat.mul_pos h₁p h₂p) (Nat.lcm_dvd_mul d₁ d₂)).trans
        (Nat.mul_le_mul h₁'.2 h₂'.2)
    have hsq : (d₁.lcm d₂).sqrt ≤ z := by
      simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hdz
    exact (remainder_le hW hl hab N r).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsq) hKP.le)
  have hsum :
      ∑ d₁ ∈ Icc 1 z, ∑ d₂ ∈ Icc 1 z, |remainder W (d₁.lcm d₂) N a b r| ≤ K * (z : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 z, ∑ _ ∈ Icc 1 z, (K * (z : ℝ)) :=
        sum_le_sum fun d₁ h₁ => sum_le_sum fun d₂ h₂ => hpoint d₁ d₂ h₁ h₂
      _ = K * (z : ℝ) ^ 3 := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
  calc
    _ ≤ (W : ℝ) / N * Real.log ((N : ℝ) + 2) ^ 2 * (K * (z : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((W : ℝ) / N * K) * (Real.log ((N : ℝ) + 2) ^ 2 * (z : ℝ) ^ 3) := by ring
    _ ≤ ((W : ℝ) / N * K) * (192 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (log_scale_le N z hN hz4) (by positivity)
    _ = 192 * (W : ℝ) * K := by field_simp

end SelbergRemainders

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k m _ _ hinj _ i₁ i₂ hne
  apply Filter.Eventually.of_forall
  intro s W r _
  exact SelbergRemainders.uniform_remainder_bound
    (OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s) (hinj.ne hne) r
