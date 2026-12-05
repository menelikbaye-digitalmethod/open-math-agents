import OMAStatements.S_oeis_a398329

/-!
# The A398329 asymptotic ratio

Source: https://oeis.org/A398329 (Vaclav Kotesovec).

Use independent Bernoulli choices of distinct vectors with an exponential tilt
whose two coordinate means equal n. Moment estimates give a Gaussian approximation
on the scale of the square of the tilt parameter. A square grid of available parts
controls both the central Fourier integral and its complement. Removing the two
unit vectors changes the scaled integral by a quantity tending to zero, while its
real part stays bounded below. Exact Fourier inversion and the two removed
normalizing factors then give the ratio 1/4.
-/

section

open scoped BigOperators Topology
open Filter

namespace OEISA398329Proof

abbrev Vec := ℕ × ℕ
abbrev Freq := ℝ × ℝ

def weight (v : Vec) : ℕ := v.1 + v.2

def parts (minWeight n : ℕ) : Finset Vec :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun v => minWeight ≤ weight v)

noncomputable def dot (v : Vec) (t : Freq) : ℝ :=
  (v.1 : ℝ) * t.1 + (v.2 : ℝ) * t.2

noncomputable def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

noncomputable def q (l : ℝ) (v : Vec) : ℝ := Real.exp (-l * (weight v : ℝ))

noncomputable def p (l : ℝ) (v : Vec) : ℝ := q l v / (1 + q l v)

noncomputable def factor (l : ℝ) (v : Vec) (t : Freq) : ℂ :=
  (1 + (q l v : ℂ) * phase (dot v t)) / (1 + (q l v : ℂ))

noncomputable def centeredFactor (l : ℝ) (v : Vec) (t : Freq) : ℂ :=
  phase (-p l v * dot v t) * factor l v t

noncomputable def charProd (s : Finset Vec) (l : ℝ) (t : Freq) : ℂ :=
  ∏ v ∈ s, factor l v t

noncomputable def centeredProd (s : Finset Vec) (l : ℝ) (t : Freq) : ℂ :=
  ∏ v ∈ s, centeredFactor l v t

noncomputable def meanX (s : Finset Vec) (l : ℝ) : ℝ :=
  ∑ v ∈ s, p l v * (v.1 : ℝ)

noncomputable def meanY (s : Finset Vec) (l : ℝ) : ℝ :=
  ∑ v ∈ s, p l v * (v.2 : ℝ)

noncomputable def quadratic (s : Finset Vec) (l : ℝ) (t : Freq) : ℝ :=
  ∑ v ∈ s, p l v * (1 - p l v) * (dot v t)^2

noncomputable def gaussian (s : Finset Vec) (l : ℝ) (t : Freq) : ℂ :=
  (Real.exp (-quadratic s l t / 2) : ℝ)

noncomputable def centeredAt (n : ℕ) (s : Finset Vec) (l : ℝ) (t : Freq) : ℂ :=
  phase (-(n : ℝ) * (t.1 + t.2)) * charProd s l t

noncomputable def moment (s : Finset Vec) (l : ℝ) (k : ℕ) : ℝ :=
  ∑ v ∈ s, p l v * (weight v : ℝ)^k

noncomputable def radius (t : Freq) : ℝ := |t.1| + |t.2|

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem norm_phase_sub_one_le (x : ℝ) : ‖phase x - 1‖ ≤ |x| := by
  simpa [phase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))

theorem q_pos (l : ℝ) (v : Vec) : 0 < q l v := Real.exp_pos _

theorem p_pos (l : ℝ) (v : Vec) : 0 < p l v := by
  unfold p
  have hq := q_pos l v
  positivity

theorem p_lt_one (l : ℝ) (v : Vec) : p l v < 1 := by
  have hq := q_pos l v
  rw [p, div_lt_one (by positivity : 0 < 1 + q l v)]
  linarith

theorem p_nonneg (l : ℝ) (v : Vec) : 0 ≤ p l v := (p_pos l v).le

theorem p_le_one (l : ℝ) (v : Vec) : p l v ≤ 1 := (p_lt_one l v).le

theorem p_le_q (l : ℝ) (v : Vec) : p l v ≤ q l v := by
  have hq := q_pos l v
  rw [p, div_le_iff₀ (by positivity : 0 < 1 + q l v)]
  nlinarith [sq_nonneg (q l v)]

@[simp] theorem norm_centeredFactor (l : ℝ) (v : Vec) (t : Freq) :
    ‖centeredFactor l v t‖ = ‖factor l v t‖ := by
  simp [centeredFactor]

@[simp] theorem norm_centeredProd (s : Finset Vec) (l : ℝ) (t : Freq) :
    ‖centeredProd s l t‖ = ‖charProd s l t‖ := by
  simp only [centeredProd, charProd, norm_prod, norm_centeredFactor]

@[simp] theorem norm_centeredAt (n : ℕ) (s : Finset Vec) (l : ℝ) (t : Freq) :
    ‖centeredAt n s l t‖ = ‖charProd s l t‖ := by simp [centeredAt]

theorem norm_factor_le_one (l : ℝ) (v : Vec) (t : Freq) : ‖factor l v t‖ ≤ 1 := by
  have hq := (q_pos l v).le
  have hd : ‖(1 : ℂ) + (q l v : ℂ)‖ = 1 + q l v := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [factor, norm_div, hd]
  apply (div_le_one (by positivity : 0 < 1 + q l v)).2
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖(q l v : ℂ) * phase (dot v t)‖ := norm_add_le _ _
    _ = _ := by simp [norm_mul, abs_of_nonneg hq]

theorem norm_centeredFactor_le_one (l : ℝ) (v : Vec) (t : Freq) :
    ‖centeredFactor l v t‖ ≤ 1 := by simpa using norm_factor_le_one l v t

theorem norm_charProd_le_one (s : Finset Vec) (l : ℝ) (t : Freq) :
    ‖charProd s l t‖ ≤ 1 := by
  rw [charProd, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun v _ => norm_factor_le_one l v t)

@[simp] theorem phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  simp [phase, Complex.exp_re]

@[simp] theorem phase_im (x : ℝ) : (phase x).im = Real.sin x := by
  simp [phase, Complex.exp_im]

theorem factor_eq_convex (l : ℝ) (v : Vec) (t : Freq) :
    factor l v t = ((1 - p l v : ℝ) : ℂ) + (p l v : ℂ) * phase (dot v t) := by
  have hq := q_pos l v
  have hdR : 1 + q l v ≠ 0 := by positivity
  have hd : (1 : ℂ) + (q l v : ℂ) ≠ 0 := by exact_mod_cast hdR
  simp only [factor, p, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_add]
  field_simp
  <;> ring

theorem norm_factor_sq (l : ℝ) (v : Vec) (t : Freq) :
    ‖factor l v t‖^2 = 1 - 2 * (p l v * (1 - p l v)) * (1 - Real.cos (dot v t)) := by
  rw [factor_eq_convex, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, phase_re, phase_im, zero_mul, sub_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have htrig := Real.sin_sq_add_cos_sq (dot v t)
  nlinarith [congrArg (fun z : ℝ => (p l v)^2 * z) htrig]

theorem norm_factor_le_exp (l : ℝ) (v : Vec) (t : Freq) :
    ‖factor l v t‖ ≤
      Real.exp (-(p l v * (1 - p l v)) * (1 - Real.cos (dot v t))) := by
  let a := (p l v * (1 - p l v)) * (1 - Real.cos (dot v t))
  have hn : ‖factor l v t‖^2 = 1 - 2 * a := by
    simpa [a, mul_assoc] using norm_factor_sq l v t
  have he := Real.add_one_le_exp (-2 * a)
  have heq : Real.exp (-a)^2 = Real.exp (-2 * a) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbound : ‖factor l v t‖ ≤ Real.exp (-a) := by
    nlinarith [norm_nonneg (factor l v t), Real.exp_pos (-a)]
  simpa [a, neg_mul] using hbound

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Finset

namespace OEISA398329Proof

theorem phase_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    phase (∑ v ∈ s, f v) = ∏ v ∈ s, phase (f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, phase_add, ih]

theorem centeredProd_eq_phase_mul (s : Finset Vec) (l : ℝ) (t : Freq) :
    centeredProd s l t =
      phase (-(meanX s l * t.1 + meanY s l * t.2)) * charProd s l t := by
  have hs : (∑ v ∈ s, -p l v * dot v t) =
      -(meanX s l * t.1 + meanY s l * t.2) := by
    calc
      _ = ∑ v ∈ s, -(p l v * (v.1 : ℝ) * t.1 + p l v * (v.2 : ℝ) * t.2) := by
        apply sum_congr rfl
        intro v hv
        unfold dot
        ring
      _ = _ := by simp only [sum_neg_distrib, sum_add_distrib, ← sum_mul, meanX, meanY]
  simp only [centeredProd, centeredFactor, prod_mul_distrib, ← phase_finset_sum, hs, charProd]

theorem centeredAt_eq_centeredProd_of_mean (n : ℕ) (s : Finset Vec) (l : ℝ)
    (hx : meanX s l = n) (hy : meanY s l = n) (t : Freq) :
    centeredAt n s l t = centeredProd s l t := by
  rw [centeredProd_eq_phase_mul, hx, hy]
  unfold centeredAt
  congr 2
  ring

theorem parts_one_eq_insert (n : ℕ) (hn : 1 ≤ n) :
    parts 1 n = insert (1,0) (insert (0,1) (parts 2 n)) := by
  ext v
  obtain ⟨a,b⟩ := v
  have hm (m : ℕ) : (a,b) ∈ parts m n ↔ a < n+1 ∧ b < n+1 ∧ m ≤ a+b := by
    unfold parts
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    simp only [weight]
    tauto
  rw [Finset.mem_insert, Finset.mem_insert, hm, hm]
  simp only [Prod.mk.injEq]
  omega

theorem unitX_not_mem_parts_two (n : ℕ) : (1,0) ∉ parts 2 n := by
  intro h
  have hw := (Finset.mem_filter.mp h).2
  norm_num [weight] at hw

theorem unitY_not_mem_parts_two (n : ℕ) : (0,1) ∉ parts 2 n := by
  intro h
  have hw := (Finset.mem_filter.mp h).2
  norm_num [weight] at hw

theorem q_unitX (l : ℝ) : q l (1,0) = Real.exp (-l) := by
  simp [q, weight]

theorem q_unitY (l : ℝ) : q l (0,1) = Real.exp (-l) := by
  simp [q, weight]

theorem p_unitX (l : ℝ) : p l (1,0) = Real.exp (-l) / (1 + Real.exp (-l)) := by
  simp only [p, q_unitX]

theorem p_unitY (l : ℝ) : p l (0,1) = Real.exp (-l) / (1 + Real.exp (-l)) := by
  simp only [p, q_unitY]

theorem charProd_one_eq_two (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (t : Freq) :
    charProd (parts 1 n) l t =
      factor l (1,0) t * factor l (0,1) t * charProd (parts 2 n) l t := by
  rw [parts_one_eq_insert n hn]
  simp [charProd, unitX_not_mem_parts_two, unitY_not_mem_parts_two, mul_assoc]

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open MeasureTheory Set Finset

namespace OEISA398329Proof

noncomputable def mass (s : Finset Vec) (l : ℝ) : ℝ := ∏ v ∈ s, (1 + q l v)

def count (s : Finset Vec) (n : ℕ) : ℕ :=
  (s.powerset.filter fun a => (∑ v ∈ a, v.1) = n ∧ (∑ v ∈ a, v.2) = n).card

def totalX (a : Finset Vec) : ℕ := ∑ v ∈ a, v.1
def totalY (a : Finset Vec) : ℕ := ∑ v ∈ a, v.2

theorem mass_pos (s : Finset Vec) (l : ℝ) : 0 < mass s l := by
  exact Finset.prod_pos fun v _ => by have := q_pos l v; positivity

theorem phase_continuous : Continuous phase := by unfold phase; fun_prop

theorem dot_continuous (v : Vec) : Continuous (dot v) := by unfold dot; fun_prop

theorem factor_continuous (l : ℝ) (v : Vec) : Continuous (factor l v) := by
  unfold factor
  exact (continuous_const.add (continuous_const.mul
    (phase_continuous.comp (dot_continuous v)))).div_const _

theorem charProd_continuous (s : Finset Vec) (l : ℝ) : Continuous (charProd s l) := by
  unfold charProd
  exact continuous_finsetProd _ fun v _ => factor_continuous l v

theorem phase_int_integral (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, phase ((k : ℝ) * t)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [phase_zero]
    ring
  · rw [if_neg hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (a := -Real.pi) (b := Real.pi) hkR
    have he : (fun t : ℝ => phase ((k : ℝ) * t)) =
        (fun t : ℝ => Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)) := by
      funext t
      simp only [phase, mul_comm Complex.I]
    rw [he, h]
    rw [show (k : ℝ) * -Real.pi = -((k : ℝ) * Real.pi) by ring,
      integral_exp_mul_I_eq_sin, Real.sin_int_mul_pi]
    simp

theorem phase_nat_sub_integral (m n : ℕ) :
    (∫ t in Icc (-Real.pi) Real.pi, phase (((m : ℝ) - n) * t)) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have h := phase_int_integral ((m : ℤ) - n)
  simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.natCast_inj] using h

theorem phase_pair_integral (a b n : ℕ) :
    (∫ t in Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi,
      phase (((a : ℝ) - n) * t.1 + ((b : ℝ) - n) * t.2)) =
      if a = n ∧ b = n then ((2 * Real.pi)^2 : ℂ) else 0 := by
  simp_rw [phase_add]
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => phase (((a : ℝ)-n)*x))
      (fun y : ℝ => phase (((b : ℝ)-n)*y))
      (Icc (-Real.pi) Real.pi) (Icc (-Real.pi) Real.pi),
    phase_nat_sub_integral, phase_nat_sub_integral]
  by_cases ha : a = n <;> by_cases hb : b = n <;> simp [ha, hb, pow_two]

theorem prod_q (a : Finset Vec) (l : ℝ) :
    (∏ v ∈ a, q l v) = Real.exp (-l * ((totalX a : ℝ) + totalY a)) := by
  simp only [q, ← Real.exp_sum, ← Finset.mul_sum, weight, Nat.cast_add,
    Finset.sum_add_distrib, totalX, totalY, Nat.cast_sum]

theorem sum_dot (a : Finset Vec) (t : Freq) :
    (∑ v ∈ a, dot v t) = (totalX a : ℝ) * t.1 + (totalY a : ℝ) * t.2 := by
  simp only [dot, Finset.sum_add_distrib, ← Finset.sum_mul, totalX, totalY, Nat.cast_sum]

theorem centeredAt_expansion (n : ℕ) (s : Finset Vec) (l : ℝ) (t : Freq) :
    centeredAt n s l t = (mass s l : ℂ)⁻¹ *
      ∑ a ∈ s.powerset, (Real.exp (-l * ((totalX a : ℝ) + totalY a)) : ℂ) *
        phase (((totalX a : ℝ) - n) * t.1 + ((totalY a : ℝ) - n) * t.2) := by
  have hm : (∏ v ∈ s, (1 + (q l v : ℂ))) = (mass s l : ℂ) := by
    simp [mass]
  have hp : charProd s l t = (mass s l : ℂ)⁻¹ *
      ∑ a ∈ s.powerset, (Real.exp (-l * ((totalX a : ℝ) + totalY a)) : ℂ) *
        phase ((totalX a : ℝ) * t.1 + (totalY a : ℝ) * t.2) := by
    unfold charProd factor
    rw [Finset.prod_div_distrib, hm, Finset.prod_one_add, div_eq_mul_inv, mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.prod_mul_distrib, ← phase_finset_sum, sum_dot]
    congr 1
    exact_mod_cast prod_q a l
  rw [centeredAt, hp, ← mul_assoc, mul_comm (phase _), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← mul_assoc, mul_comm (phase _), mul_assoc, ← phase_add]
  congr 2
  ring

theorem centeredAt_integral (n : ℕ) (s : Finset Vec) (l : ℝ) :
    (∫ t in Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi,
      centeredAt n s l t) =
      ((2 * Real.pi)^2 : ℂ) * (Real.exp (-2 * l * n) : ℂ) *
        (count s n : ℂ) / (mass s l : ℂ) := by
  simp_rw [centeredAt_expansion]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, phase_pair_integral]
    have hs : (∑ a ∈ s.powerset,
        (Real.exp (-l * ((totalX a : ℝ) + totalY a)) : ℂ) *
          (if totalX a = n ∧ totalY a = n then ((2 * Real.pi)^2 : ℂ) else 0)) =
        (count s n : ℂ) * ((Real.exp (-2 * l * n) : ℂ) * (2 * Real.pi)^2) := by
      calc
        _ = ∑ a ∈ s.powerset, if totalX a = n ∧ totalY a = n then
            (Real.exp (-2 * l * n) : ℂ) * (2 * Real.pi)^2 else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          split_ifs with h
          · rw [h.1, h.2]
            congr 2
            ring
          · simp
        _ = _ := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, count, totalX, totalY]
          rfl
    rw [hs]
    ring
  · intro a ha
    have hc : Continuous (fun t : Freq =>
        (Real.exp (-l * ((totalX a : ℝ) + totalY a)) : ℂ) *
          phase (((totalX a : ℝ) - n) * t.1 + ((totalY a : ℝ) - n) * t.2)) :=
      continuous_const.mul (phase_continuous.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem centeredAt_integral_re (n : ℕ) (s : Finset Vec) (l : ℝ) :
    (∫ t in Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi,
      centeredAt n s l t).re =
      (2 * Real.pi)^2 * Real.exp (-2 * l * n) * (count s n : ℝ) / mass s l := by
  rw [centeredAt_integral]
  norm_cast

theorem count_parts_one_pos (n : ℕ) (hn : 1 ≤ n) : 0 < count (parts 1 n) n := by
  apply Finset.card_pos.mpr
  refine ⟨{(n,n)}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [Finset.mem_powerset, Finset.singleton_subset_iff]
    unfold parts
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    dsimp [weight]
    omega
  · simp

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter Finset

namespace OEISA398329Proof

theorem q_continuous_left (v : Vec) : Continuous (fun l => q l v) := by
  unfold q
  fun_prop

theorem p_continuous_left (v : Vec) : Continuous (fun l => p l v) := by
  unfold p
  exact (q_continuous_left v).div (continuous_const.add (q_continuous_left v))
    (fun l => ne_of_gt (by positivity [q_pos l v]))

theorem meanX_continuous (s : Finset Vec) : Continuous (meanX s) := by
  unfold meanX
  exact continuous_finsetSum s (fun v _ => (p_continuous_left v).mul continuous_const)

theorem q_antitone (v : Vec) : Antitone (fun l => q l v) := by
  intro l m hlm
  unfold q
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hlm) (Nat.cast_nonneg _)

theorem p_antitone (v : Vec) : Antitone (fun l => p l v) := by
  intro l m hlm
  have hq := q_antitone v hlm
  unfold p
  rw [div_le_div_iff₀ (by positivity [q_pos m v]) (by positivity [q_pos l v])]
  nlinarith

theorem meanX_antitone (s : Finset Vec) : Antitone (meanX s) := by
  intro l m hlm
  exact sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (p_antitone v hlm)
    (Nat.cast_nonneg _))

theorem meanX_parts_one (n : ℕ) (l : ℝ) :
    meanX (parts 1 n) l =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), p l (a,b) * (a : ℝ) := by
  simp only [meanX, parts, sum_filter, sum_product]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases h : 1 ≤ weight (a,b)
  · simp [h]
  · have ha0 : a = 0 := by simp only [weight] at h; omega
    simp [ha0]

theorem meanX_eq_meanY_parts (m n : ℕ) (l : ℝ) :
    meanX (parts m n) l = meanY (parts m n) l := by
  simp only [meanX, meanY, parts, sum_filter, sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  simp [p, q, weight, Nat.add_comm]

theorem tilt_sum_range (n : ℕ) :
    (∑ a ∈ range (n + 1), (a : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring

theorem tilt_sum_rectangle (n : ℕ) :
    (∑ a ∈ range (n + 1), ∑ _b ∈ range (n + 1), (a : ℝ)) =
      (n : ℝ) * ((n : ℝ) + 1)^2 / 2 := by
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, tilt_sum_range]
  push_cast
  ring

theorem meanX_zero (n : ℕ) :
    meanX (parts 1 n) 0 = (n : ℝ) * ((n : ℝ) + 1)^2 / 4 := by
  rw [meanX_parts_one]
  simp only [p, q, neg_zero, zero_mul, Real.exp_zero, show (1 : ℝ) / (1 + 1) = 1/2 by norm_num,
    ← mul_sum, tilt_sum_rectangle]
  ring

theorem meanX_zero_gt (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) < meanX (parts 1 n) 0 := by
  rw [meanX_zero]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (9 : ℝ) ≤ ((n : ℝ) + 1)^2 := by nlinarith
  nlinarith

theorem q_tendsto_atTop_zero (v : Vec) (hv : 0 < weight v) :
    Tendsto (fun l : ℝ => q l v) atTop (𝓝 0) := by
  have hw : (0 : ℝ) < weight v := by exact_mod_cast hv
  simpa only [q, neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const hw)

theorem p_tendsto_atTop_zero (v : Vec) (hv : 0 < weight v) :
    Tendsto (fun l : ℝ => p l v) atTop (𝓝 0) := by
  have hq := q_tendsto_atTop_zero v hv
  have h := hq.div (tendsto_const_nhds.add hq) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  convert h using 1
  · funext l
    rfl
  · simp

theorem meanX_tendsto_atTop_zero (n : ℕ) :
    Tendsto (meanX (parts 1 n)) atTop (𝓝 0) := by
  have h : Tendsto (meanX (parts 1 n)) atTop
      (𝓝 (∑ v ∈ parts 1 n, (0 : ℝ) * (v.1 : ℝ))) := by
    apply tendsto_finsetSum
    intro v hv
    have hw : 0 < weight v := (mem_filter.mp hv).2
    exact (p_tendsto_atTop_zero v hw).mul_const _
  simpa using h

theorem exists_tilt (n : ℕ) (hn : 2 ≤ n) :
    ∃ l : ℝ, 0 < l ∧ meanX (parts 1 n) l = n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : ∀ᶠ l : ℝ in atTop, meanX (parts 1 n) l < n :=
    (tendsto_order.mp (meanX_tendsto_atTop_zero n)).2 _ hn0
  obtain ⟨L, hL⟩ := eventually_atTop.mp ht
  let R : ℝ := max L 1
  have hR0 : 0 ≤ R := le_trans (by norm_num) (le_max_right L 1)
  have hRn : meanX (parts 1 n) R ≤ n := (hL R (le_max_left _ _)).le
  obtain ⟨l, hl, heq⟩ := intermediate_value_Icc' hR0
    (meanX_continuous (parts 1 n)).continuousOn ⟨hRn, (meanX_zero_gt n hn).le⟩
  refine ⟨l, ?_, heq⟩
  have hne : l ≠ 0 := by
    intro h
    rw [h] at heq
    exact (meanX_zero_gt n hn).ne' heq
  exact lt_of_le_of_ne hl.1 hne.symm

noncomputable def tilt (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then Classical.choose (exists_tilt n hn) else 1

theorem tilt_pos (n : ℕ) : 0 < tilt n := by
  unfold tilt
  split_ifs with hn
  · exact (Classical.choose_spec (exists_tilt n hn)).1
  · norm_num

theorem meanX_tilt (n : ℕ) (hn : 2 ≤ n) : meanX (parts 1 n) (tilt n) = n := by
  simp only [tilt, dif_pos hn]
  exact (Classical.choose_spec (exists_tilt n hn)).2

theorem meanY_tilt (n : ℕ) (hn : 2 ≤ n) : meanY (parts 1 n) (tilt n) = n := by
  rw [← meanX_eq_meanY_parts, meanX_tilt n hn]

theorem meanX_lower_rectangle (n : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    Real.exp (-2 * (n : ℝ) * l) * (n : ℝ) * ((n : ℝ) + 1)^2 / 4 ≤
      meanX (parts 1 n) l := by
  have hpoint : ∀ a ∈ range (n + 1), ∀ b ∈ range (n + 1),
      Real.exp (-2 * (n : ℝ) * l) / 2 ≤ p l (a,b) := by
    intro a ha b hb
    have ha' : (a : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp ha))
    have hb' : (b : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hb))
    have hq : q l (a,b) ≤ 1 := by
      rw [q, Real.exp_le_one_iff]
      simp only [weight, Nat.cast_add]
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    have hlo : Real.exp (-2 * (n : ℝ) * l) ≤ q l (a,b) := by
      rw [q, Real.exp_le_exp]
      simp only [weight, Nat.cast_add]
      nlinarith
    rw [p, le_div_iff₀ (by positivity [q_pos l (a,b)])]
    nlinarith [Real.exp_pos (-2 * (n : ℝ) * l)]
  rw [meanX_parts_one]
  calc
    _ = ∑ a ∈ range (n + 1), ∑ _b ∈ range (n + 1),
          (Real.exp (-2 * (n : ℝ) * l) / 2) * (a : ℝ) := by
        simp only [← mul_sum, tilt_sum_rectangle]
        ring
    _ ≤ _ := sum_le_sum (fun a ha => sum_le_sum (fun b hb =>
      mul_le_mul_of_nonneg_right (hpoint a ha b hb) (Nat.cast_nonneg _)))

theorem nat_mul_tilt_tendsto_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) * tilt n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let c : ℝ := Real.exp (-2 * b)
  have hc : 0 < c := Real.exp_pos _
  have hnlarge : ∀ᶠ n : ℕ in atTop, 4 / c < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4 / c))
  filter_upwards [eventually_ge_atTop 2, hnlarge] with n hn hnlarge
  by_contra hb
  have hb' : (n : ℝ) * tilt n ≤ b := (lt_of_not_ge hb).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : c ≤ Real.exp (-2 * (n : ℝ) * tilt n) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hlower := meanX_lower_rectangle n (tilt n) (tilt_pos n).le
  rw [meanX_tilt n hn] at hlower
  have hprod := mul_le_mul_of_nonneg_right he
    (show (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1)^2 by positivity)
  have hbound : c * ((n : ℝ) + 1)^2 ≤ 4 := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    nlinarith [hprod, hlower]
  have hlarge : 4 < (n : ℝ) * c := (div_lt_iff₀ hc).mp hnlarge
  have hs : (n : ℝ) ≤ ((n : ℝ) + 1)^2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hs hc.le
  nlinarith

theorem tilt_tendsto_zero_of_bounded_mean
    (hbound : ∀ l : ℝ, 0 < l → ∃ C : ℝ, ∀ n : ℕ, meanX (parts 1 n) l ≤ C) :
    Tendsto tilt atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => lt_trans ha (tilt_pos n))
  · intro b hb
    obtain ⟨C, hC⟩ := hbound b hb
    have hnlarge : ∀ᶠ n : ℕ in atTop, C < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)
    filter_upwards [eventually_ge_atTop 2, hnlarge] with n hn hnlarge
    by_contra h
    have hle := meanX_antitone (parts 1 n) (le_of_not_gt h)
    rw [meanX_tilt n hn] at hle
    exact (not_lt_of_ge (hle.trans (hC n))) hnlarge

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter

namespace OEISA398329Proof

noncomputable def momentConst (k : ℕ) : ℝ :=
  (2 : ℝ)^(k+1) * Real.exp 2 * (k.factorial : ℝ)

theorem momentConst_pos (k : ℕ) : 0 < momentConst k := by
  unfold momentConst
  positivity

theorem sum_exp_moment_le (n k : ℕ) {l : ℝ} (hl : 0 < l) :
    (∑ i ∈ Finset.range (n+1), (i : ℝ)^k * Real.exp (-(l * i))) ≤
      Real.exp l * (k.factorial : ℝ) / l^(k+1) := by
  simpa only [Nat.Ico_zero_eq_range] using
    (sum_Ico_pow_mul_exp_neg_le (k := k) (M := n+1) hl)

theorem sum_exp_le (n : ℕ) {l : ℝ} (hl : 0 < l) :
    (∑ i ∈ Finset.range (n+1), Real.exp (-(l * i))) ≤ Real.exp l / l := by
  simpa using sum_exp_moment_le n 0 hl

theorem add_pow_le_loose (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a+b)^k ≤ (2 : ℝ)^k * (a^k+b^k) := by
  calc
    _ ≤ (2 : ℝ)^(k-1) * (a^k+b^k) := add_pow_le ha hb k
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le k 1)) (by positivity)

theorem moment_le_box (a n k : ℕ) (l : ℝ) :
    moment (parts a n) l k ≤
      ∑ v ∈ Finset.range (n+1) ×ˢ Finset.range (n+1),
        Real.exp (-l * (weight v : ℝ)) * (weight v : ℝ)^k := by
  unfold moment parts
  calc
    _ ≤ ∑ v ∈ (Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
          (fun v => a ≤ weight v),
        Real.exp (-l * (weight v : ℝ)) * (weight v : ℝ)^k := by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_right (p_le_q l v) (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => by positivity)

theorem moment_le_exp_bound (a n k : ℕ) {l : ℝ} (hl : 0 < l) :
    moment (parts a n) l k ≤
      (2 : ℝ)^(k+1) * Real.exp (2*l) * (k.factorial : ℝ) / l^(k+2) := by
  let f : ℕ → ℝ := fun i => (i : ℝ)^k * Real.exp (-(l * i))
  let g : ℕ → ℝ := fun i => Real.exp (-(l * i))
  have hf : 0 ≤ ∑ i ∈ Finset.range (n+1), f i :=
    Finset.sum_nonneg (fun i _ => by dsimp [f]; positivity)
  have hg : 0 ≤ ∑ i ∈ Finset.range (n+1), g i :=
    Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
  have hfbound : (∑ i ∈ Finset.range (n+1), f i) ≤
      Real.exp l * (k.factorial : ℝ) / l^(k+1) := sum_exp_moment_le n k hl
  have hgbound : (∑ i ∈ Finset.range (n+1), g i) ≤ Real.exp l / l :=
    sum_exp_le n hl
  calc
    moment (parts a n) l k ≤
        ∑ v ∈ Finset.range (n+1) ×ˢ Finset.range (n+1),
          Real.exp (-l * (weight v : ℝ)) * (weight v : ℝ)^k :=
      moment_le_box a n k l
    _ ≤ ∑ v ∈ Finset.range (n+1) ×ˢ Finset.range (n+1),
        (2 : ℝ)^k * (f v.1 * g v.2 + g v.1 * f v.2) := by
      apply Finset.sum_le_sum
      intro v hv
      have hv0 : (0 : ℝ) ≤ v.1 := Nat.cast_nonneg _
      have hv1 : (0 : ℝ) ≤ v.2 := Nat.cast_nonneg _
      have hp := mul_le_mul_of_nonneg_left
        (add_pow_le_loose (v.1 : ℝ) (v.2 : ℝ) hv0 hv1 k)
        (Real.exp_pos (-l * (weight v : ℝ))).le
      have he : Real.exp (-l * (weight v : ℝ)) = g v.1 * g v.2 := by
        dsimp [weight, g]
        rw [Nat.cast_add, mul_add, Real.exp_add]
        simp only [neg_mul]
      calc
        _ ≤ Real.exp (-l * (weight v : ℝ)) *
            ((2 : ℝ)^k * ((v.1 : ℝ)^k + (v.2 : ℝ)^k)) := by
          simpa only [weight, Nat.cast_add] using hp
        _ = _ := by rw [he]; dsimp [f, g]; ring
    _ = (2 : ℝ)^(k+1) * (∑ i ∈ Finset.range (n+1), f i) *
        (∑ i ∈ Finset.range (n+1), g i) := by
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [pow_succ]
      ring
    _ ≤ (2 : ℝ)^(k+1) * (Real.exp l * (k.factorial : ℝ) / l^(k+1)) *
        (Real.exp l / l) := by
      gcongr
    _ = (2 : ℝ)^(k+1) * Real.exp (2*l) * (k.factorial : ℝ) / l^(k+2) := by
      have he : Real.exp (2*l) = Real.exp l * Real.exp l := by
        rw [show 2*l = l+l by ring, Real.exp_add]
      rw [he, show k+2 = (k+1)+1 by omega, pow_succ]
      field_simp
      ring

theorem moment_le (a n k : ℕ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    moment (parts a n) l k ≤ momentConst k / l^(k+2) := by
  apply (moment_le_exp_bound a n k hl).trans
  unfold momentConst
  gcongr
  linarith

theorem meanX_le_moment_one (s : Finset Vec) (l : ℝ) :
    meanX s l ≤ moment s l 1 := by
  unfold meanX moment
  apply Finset.sum_le_sum
  intro v hv
  simp only [pow_one, weight, Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg v.2))
    (p_nonneg l v)

theorem meanX_le_exp_bound (n : ℕ) {l : ℝ} (hl : 0 < l) :
    meanX (parts 1 n) l ≤ 4 * Real.exp (2*l) / l^3 := by
  have h := moment_le_exp_bound 1 n 1 hl
  norm_num at h
  exact (meanX_le_moment_one _ _).trans h

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter Finset

namespace OEISA398329Proof

theorem tilt_tendsto_zero : Tendsto tilt atTop (𝓝 0) := by
  apply tilt_tendsto_zero_of_bounded_mean
  intro l hl
  exact ⟨4 * Real.exp (2*l) / l^3, fun n => meanX_le_exp_bound n hl⟩

theorem tilt_tendsto_zero_pos : Tendsto tilt atTop (𝓝[>] (0 : ℝ)) := by
  exact tendsto_nhdsWithin_iff.2 ⟨tilt_tendsto_zero, Eventually.of_forall tilt_pos⟩

theorem centeredAt_tilt_eq_centeredProd (n : ℕ) (hn : 2 ≤ n) (t : Freq) :
    centeredAt n (parts 1 n) (tilt n) t = centeredProd (parts 1 n) (tilt n) t :=
  centeredAt_eq_centeredProd_of_mean n (parts 1 n) (tilt n)
    (meanX_tilt n hn) (meanY_tilt n hn) t

theorem partition_mass_one_eq_two (n : ℕ) (hn : 1 ≤ n) (l : ℝ) :
    (∏ v ∈ parts 1 n, (1 + q l v)) =
      (1 + Real.exp (-l))^2 * ∏ v ∈ parts 2 n, (1 + q l v) := by
  rw [parts_one_eq_insert n hn]
  simp [unitX_not_mem_parts_two, unitY_not_mem_parts_two, q_unitX, q_unitY,
    pow_two, mul_assoc]

theorem unit_mass_tilt_tendsto :
    Tendsto (fun n => (1 + Real.exp (-tilt n))^2) atTop (𝓝 (4 : ℝ)) := by
  have he : Tendsto (fun n => Real.exp (-tilt n)) atTop (𝓝 (1 : ℝ)) := by
    have hn : Tendsto (fun n => -tilt n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using tilt_tendsto_zero.neg
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hn
  convert ((tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add he).pow 2 using 1 <;> norm_num

end OEISA398329Proof

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OEISA398329Proof

def squareBox (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r

theorem mem_squareBox (r : ℝ) (x : ℝ × ℝ) :
    x ∈ squareBox r ↔ |x.1| ≤ r ∧ |x.2| ≤ r := by
  simp only [squareBox, mem_prod, mem_Icc, ← abs_le]

theorem measurableSet_squareBox (r : ℝ) : MeasurableSet (squareBox r) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem isCompact_squareBox (r : ℝ) : IsCompact (squareBox r) :=
  isCompact_Icc.prod isCompact_Icc

theorem squareBox_mono {a b : ℝ} (hab : a ≤ b) : squareBox a ⊆ squareBox b := by
  intro x hx
  rw [mem_squareBox] at hx ⊢
  exact ⟨hx.1.trans hab, hx.2.trans hab⟩

theorem volume_real_squareBox {r : ℝ} (hr : 0 ≤ r) :
    volume.real (squareBox r) = (2 * r)^2 := by
  rw [squareBox, Measure.volume_eq_prod, measureReal_prod_prod]
  simp only [Real.volume_real_Icc, sub_neg_eq_add]
  rw [max_eq_left (by linarith : 0 ≤ r + r)]
  ring

theorem mem_squareBox_smul (a c : ℝ) (hc : 0 < c) (u : ℝ × ℝ) :
    c • u ∈ squareBox a ↔ u ∈ squareBox (a / c) := by
  simp only [mem_squareBox, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    abs_mul, abs_of_pos hc, le_div_iff₀ hc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem square_integral_smul (f : (ℝ × ℝ) → ℂ) (a c : ℝ) (hc : 0 < c) :
    (∫ u in squareBox (a / c), f (c • u)) =
      (c^2)⁻¹ • (∫ u in squareBox a, f u) := by
  have hfun : (fun u : ℝ × ℝ => (squareBox a).indicator f (c • u)) =
      (squareBox (a / c)).indicator (fun u => f (c • u)) := by
    funext u
    by_cases hu : u ∈ squareBox (a / c)
    · have hcu := (mem_squareBox_smul a c hc u).2 hu
      simp [hu, hcu]
    · have hcu : c • u ∉ squareBox a := by
        intro h
        exact hu ((mem_squareBox_smul a c hc u).1 h)
      simp [hu, hcu]
  have h := Measure.integral_comp_smul_of_nonneg volume
    ((squareBox a).indicator f) c (hR := hc.le)
  rw [hfun, integral_indicator (measurableSet_squareBox _),
    integral_indicator (measurableSet_squareBox _)] at h
  simpa only [Module.finrank_prod, Module.finrank_self] using h

noncomputable def gaussian2 (c : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp (-c * (x.1^2 + x.2^2))

theorem gaussian2_eq_mul (c : ℝ) (x : ℝ × ℝ) :
    gaussian2 c x = Real.exp (-c * x.1^2) * Real.exp (-c * x.2^2) := by
  rw [gaussian2, mul_add, Real.exp_add]

theorem integrable_gaussian2 {c : ℝ} (hc : 0 < c) : Integrable (gaussian2 c) := by
  have he : gaussian2 c = fun x : ℝ × ℝ =>
      Real.exp (-c * x.1^2) * Real.exp (-c * x.2^2) := funext (gaussian2_eq_mul c)
  rw [he]
  exact (integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)

theorem integral_gaussian2_pos {c : ℝ} (hc : 0 < c) : 0 < ∫ x, gaussian2 c x := by
  simp_rw [gaussian2_eq_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun x : ℝ => Real.exp (-c * x^2)) (fun x : ℝ => Real.exp (-c * x^2)),
    integral_gaussian]
  positivity

theorem norm_square_integral_sub_le (f : (ℝ × ℝ) → ℂ) (a b C : ℝ)
    (hf : Continuous f) (ha : 0 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hb : ∀ x ∈ squareBox b \ squareBox a, ‖f x‖ ≤ C) :
    ‖(∫ x in squareBox b, f x) - (∫ x in squareBox a, f x)‖ ≤ C * (2 * b)^2 := by
  have hi : IntegrableOn f (squareBox b) :=
    hf.continuousOn.integrableOn_compact (isCompact_squareBox b)
  rw [← setIntegral_sdiff (measurableSet_squareBox a) hi (squareBox_mono hab)]
  calc
    _ ≤ C * volume.real (squareBox b \ squareBox a) :=
      norm_setIntegral_le_of_norm_le_const
        (lt_of_le_of_lt (measure_mono sdiff_subset) (isCompact_squareBox b).measure_lt_top) hb
    _ ≤ C * volume.real (squareBox b) :=
      mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset
        (isCompact_squareBox b).measure_ne_top) hC
    _ = _ := by rw [volume_real_squareBox (ha.trans hab)]

end OEISA398329Proof

end

section

open scoped BigOperators
open Filter

namespace OEISA398329Proof

def grid (L : ℕ) : Finset Vec := Finset.Icc 1 L ×ˢ Finset.Icc 1 L

lemma grid_mem {L : ℕ} {v : Vec} :
    v ∈ grid L ↔ 1 ≤ v.1 ∧ v.1 ≤ L ∧ 1 ≤ v.2 ∧ v.2 ≤ L := by
  simp only [grid, Finset.mem_product, Finset.mem_Icc]
  tauto

lemma grid_card (L : ℕ) : (grid L).card = L ^ 2 := by
  simp [grid, pow_two]

lemma grid_mono {K L : ℕ} (h : K ≤ L) : grid K ⊆ grid L := by
  intro v hv
  simp only [grid_mem] at hv ⊢
  omega

lemma grid_subset_parts {L n : ℕ} (h : L ≤ n) (k : ℕ) (hk : k ≤ 2) :
    grid L ⊆ parts k n := by
  intro v hv
  simp only [grid_mem] at hv
  change v ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun w => k ≤ weight w)
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · unfold weight
    omega

lemma grid_sum_Icc_id (L : ℕ) :
    ∑ i ∈ Finset.Icc 1 L, (i : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp), ih]
    push_cast
    ring

lemma grid_sum_Icc_sq (L : ℕ) :
    ∑ i ∈ Finset.Icc 1 L, (i : ℝ) ^ 2 =
      (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp), ih]
    push_cast
    ring

lemma grid_sum_dot_sq (L : ℕ) (t : Freq) :
    ∑ v ∈ grid L, (dot v t) ^ 2 =
      (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 - 1) / 12 * (t.1 ^ 2 + t.2 ^ 2) +
      (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 / 4 * (t.1 + t.2) ^ 2 := by
  unfold grid dot
  rw [Finset.sum_product]
  simp only
  calc
    (∑ i ∈ Finset.Icc 1 L, ∑ j ∈ Finset.Icc 1 L,
      ((i : ℝ) * t.1 + (j : ℝ) * t.2) ^ 2) =
      ∑ i ∈ Finset.Icc 1 L, ∑ j ∈ Finset.Icc 1 L,
        ((i : ℝ) ^ 2 * t.1 ^ 2 + (2 * (i : ℝ) * t.1 * t.2) * j +
          (j : ℝ) ^ 2 * t.2 ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        grid_sum_Icc_id, grid_sum_Icc_sq]
      ring

lemma grid_sum_dot_sq_lower {L : ℕ} (hL : 2 ≤ L) (t : Freq) :
    (L : ℝ) ^ 4 / 16 * (t.1 ^ 2 + t.2 ^ 2) ≤ ∑ v ∈ grid L, (dot v t) ^ 2 := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hc : (L : ℝ) ^ 4 / 16 ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 - 1) / 12 := by
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) (sub_nonneg.mpr hL2)]
  calc
    _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 - 1) / 12 * (t.1 ^ 2 + t.2 ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [grid_sum_dot_sq]
      exact le_add_of_nonneg_right (by positivity)

lemma grid_cos_le_one_sub_sq_div_four {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 4 := by
  have h := (abs_le.mp (Real.cos_bound hx)).2
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have ha4 : |x| ^ 4 = x ^ 4 := by
    calc
      _ = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = _ := by ring
  rw [ha4] at h
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]
  nlinarith [sq_nonneg x]

lemma grid_cos_deficit_small {L : ℕ} (hL : 2 ≤ L) (t : Freq)
    (ht : ∀ v ∈ grid L, |dot v t| ≤ 1) :
    (L : ℝ) ^ 4 / 64 * (t.1 ^ 2 + t.2 ^ 2) ≤
      ∑ v ∈ grid L, (1 - Real.cos (dot v t)) := by
  calc
    _ = ((L : ℝ) ^ 4 / 16 * (t.1 ^ 2 + t.2 ^ 2)) / 4 := by ring
    _ ≤ (∑ v ∈ grid L, (dot v t) ^ 2) / 4 := by
      exact div_le_div_of_nonneg_right (grid_sum_dot_sq_lower hL t) (by norm_num)
    _ = ∑ v ∈ grid L, (dot v t) ^ 2 / 4 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun v hv => by
      have := grid_cos_le_one_sub_sq_div_four (ht v hv)
      linarith

lemma grid_phase_nat_mul (i : ℕ) (t : ℝ) : phase ((i : ℝ) * t) = phase t ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [add_mul, one_mul, phase_add, ih, pow_succ]

lemma grid_phase_sum_eq_geom (L : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.Icc 1 L, phase ((i : ℝ) * t) =
      phase t * ∑ i ∈ Finset.range L, phase t ^ i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp), ih, Finset.sum_range_succ,
      grid_phase_nat_mul, pow_succ]
    ring

lemma grid_norm_phase_sub_one (t : ℝ) :
    ‖phase t - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp [Real.norm_eq_abs]

lemma grid_norm_phase_sum_le_card (L : ℕ) (t : ℝ) :
    ‖∑ i ∈ Finset.Icc 1 L, phase ((i : ℝ) * t)‖ ≤ (L : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 L, ‖phase ((i : ℝ) * t)‖ := norm_sum_le _ _
    _ = _ := by simp

lemma grid_abs_sin_ge_half {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    |t| / 2 ≤ |Real.sin t| := by
  have hc : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_le_four]
  have h := mul_le_mul_of_nonneg_right hc (abs_nonneg t)
  exact (by nlinarith : |t| / 2 ≤ 2 / Real.pi * |t|).trans (Real.mul_abs_le_abs_sin ht)

lemma grid_norm_phase_sum_le_inv {L : ℕ} {t : ℝ} (ht : |t| ≤ Real.pi)
    (ht0 : 0 < |t|) :
    ‖∑ i ∈ Finset.Icc 1 L, phase ((i : ℝ) * t)‖ ≤ 4 / |t| := by
  have harg : |t / 2| ≤ Real.pi / 2 := by
    simpa [abs_div] using div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2)
  have hs := grid_abs_sin_ge_half harg
  have hs' : |t| / 4 ≤ |Real.sin (t / 2)| := by
    calc
      |t| / 4 = |t / 2| / 2 := by rw [abs_div]; norm_num; ring
      _ ≤ _ := hs
  rw [grid_phase_sum_eq_geom, norm_mul, norm_phase, one_mul]
  apply (le_div_iff₀ ht0).mpr
  have h := norm_sub_le (phase t ^ L) (1 : ℂ)
  rw [← geom_sum_mul] at h
  simp only [norm_mul, grid_norm_phase_sub_one, norm_pow, norm_phase, one_pow, norm_one] at h
  have hn := norm_nonneg (∑ i ∈ Finset.range L, phase t ^ i)
  nlinarith

lemma grid_norm_phase_sum_small {L : ℕ} (hL : 0 < L) {t : ℝ}
    (ht : |t| ≤ Real.pi) (ht0 : 16 / (L : ℝ) ≤ |t|) :
    ‖∑ i ∈ Finset.Icc 1 L, phase ((i : ℝ) * t)‖ ≤ (L : ℝ) / 4 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have htpos : 0 < |t| := lt_of_lt_of_le (by positivity) ht0
  apply (grid_norm_phase_sum_le_inv ht htpos).trans
  apply (div_le_iff₀ htpos).mpr
  have h := (div_le_iff₀ hLR).mp ht0
  nlinarith

lemma grid_sum_phase_factor (L : ℕ) (t : Freq) :
    ∑ v ∈ grid L, phase (dot v t) =
      (∑ i ∈ Finset.Icc 1 L, phase ((i : ℝ) * t.1)) *
      (∑ j ∈ Finset.Icc 1 L, phase ((j : ℝ) * t.2)) := by
  simp only [grid, dot, Finset.sum_product, phase_add, ← Finset.mul_sum, ← Finset.sum_mul]

lemma grid_cos_deficit_far {L : ℕ} (hL : 0 < L) (t : Freq)
    (ht1 : |t.1| ≤ Real.pi) (ht2 : |t.2| ≤ Real.pi)
    (ht : 16 / (L : ℝ) ≤ |t.1| ∨ 16 / (L : ℝ) ≤ |t.2|) :
    (L : ℝ) ^ 2 / 2 ≤ ∑ v ∈ grid L, (1 - Real.cos (dot v t)) := by
  have hs : ‖∑ v ∈ grid L, phase (dot v t)‖ ≤ (L : ℝ)^2 / 4 := by
    rw [grid_sum_phase_factor, norm_mul]
    rcases ht with h1 | h2
    · calc
        _ ≤ ((L : ℝ) / 4) * (L : ℝ) := mul_le_mul
          (grid_norm_phase_sum_small hL ht1 h1) (grid_norm_phase_sum_le_card L t.2)
          (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · calc
        _ ≤ (L : ℝ) * ((L : ℝ) / 4) := mul_le_mul
          (grid_norm_phase_sum_le_card L t.1) (grid_norm_phase_sum_small hL ht2 h2)
          (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hr : ∑ v ∈ grid L, Real.cos (dot v t) ≤ (L : ℝ)^2 / 4 := by
    calc
      _ = (∑ v ∈ grid L, phase (dot v t)).re := by
        simp [phase, Complex.exp_re]
      _ ≤ ‖∑ v ∈ grid L, phase (dot v t)‖ := Complex.re_le_norm _
      _ ≤ _ := hs
  rw [Finset.sum_sub_distrib]
  have hc : (∑ _v ∈ grid L, (1 : ℝ)) = (L : ℝ)^2 := by simp [grid_card]
  rw [hc]
  nlinarith [sq_nonneg (L : ℝ)]

lemma grid_q_le_one {l : ℝ} (hl : 0 ≤ l) (v : Vec) : q l v ≤ 1 := by
  unfold q
  apply Real.exp_le_one_iff.mpr
  have hw : 0 ≤ (weight v : ℝ) := by positivity
  nlinarith

lemma grid_q_lower {L : ℕ} {l : ℝ} (hl : 0 ≤ l) (hLl : l * (L : ℝ) ≤ 1)
    {v : Vec} (hv : v ∈ grid L) : Real.exp (-2) ≤ q l v := by
  have hv' := grid_mem.mp hv
  have hw : (weight v : ℝ) ≤ 2 * (L : ℝ) := by
    unfold weight
    exact_mod_cast (show v.1 + v.2 ≤ 2 * L by omega)
  have hm := mul_le_mul_of_nonneg_left hw hl
  unfold q
  apply Real.exp_le_exp.mpr
  nlinarith

lemma grid_variance_lower {L : ℕ} {l : ℝ} (hl : 0 ≤ l) (hLl : l * (L : ℝ) ≤ 1)
    {v : Vec} (hv : v ∈ grid L) : Real.exp (-2) / 4 ≤ p l v * (1 - p l v) := by
  have hq0 := (q_pos l v).le
  have hq1 := grid_q_le_one hl v
  have hq := grid_q_lower hl hLl hv
  have hp0 := p_nonneg l v
  have hp1 := p_le_one l v
  have hpvar : 0 ≤ p l v * (1 - p l v) := mul_nonneg hp0 (by linarith)
  have hden : (1 + q l v) ^ 2 ≤ 4 := by nlinarith
  have heq : p l v * (1 - p l v) * (1 + q l v) ^ 2 = q l v := by
    unfold p
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left hden hpvar
  nlinarith

lemma grid_small_argument {L : ℕ} (hL : 128 ≤ L) {v : Vec}
    (hv : v ∈ grid (L / 64)) {t : Freq}
    (ht1 : |t.1| ≤ 32 / (L : ℝ)) (ht2 : |t.2| ≤ 32 / (L : ℝ)) :
    |dot v t| ≤ 1 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hv' := grid_mem.mp hv
  have hv1 : (v.1 : ℝ) ≤ (L : ℝ) / 64 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
    exact_mod_cast (show v.1 * 64 ≤ L by omega)
  have hv2 : (v.2 : ℝ) ≤ (L : ℝ) / 64 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
    exact_mod_cast (show v.2 * 64 ≤ L by omega)
  have hm1 : (v.1 : ℝ) * |t.1| ≤ 1 / 2 := by
    calc
      _ ≤ ((L : ℝ) / 64) * (32 / (L : ℝ)) :=
        mul_le_mul hv1 ht1 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have hm2 : (v.2 : ℝ) * |t.2| ≤ 1 / 2 := by
    calc
      _ ≤ ((L : ℝ) / 64) * (32 / (L : ℝ)) :=
        mul_le_mul hv2 ht2 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  unfold dot
  calc
    _ ≤ |(v.1 : ℝ) * t.1| + |(v.2 : ℝ) * t.2| := abs_add_le _ _
    _ = (v.1 : ℝ) * |t.1| + (v.2 : ℝ) * |t.2| := by
      simp only [abs_mul, Nat.abs_cast]
    _ ≤ 1 := by linarith

lemma norm_charProd_le_grid_exp {s : Finset Vec} {L : ℕ} {l : ℝ}
    (hl : 0 ≤ l) (hLl : l * (L : ℝ) ≤ 1) (hgrid : grid L ⊆ s) (t : Freq) :
    ‖charProd s l t‖ ≤
      Real.exp (-(Real.exp (-2) / 4) * ∑ v ∈ grid L, (1 - Real.cos (dot v t))) := by
  rw [charProd, norm_prod]
  calc
    _ ≤ ∏ v ∈ grid L, ‖factor l v t‖ :=
      Finset.prod_le_prod_of_subset_of_le_one hgrid
        (fun _ _ => norm_nonneg _) (fun v _ _ => norm_factor_le_one l v t)
    _ ≤ ∏ v ∈ grid L, Real.exp (-(Real.exp (-2) / 4) * (1 - Real.cos (dot v t))) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro v hv
      apply (norm_factor_le_exp l v t).trans
      apply Real.exp_le_exp.mpr
      have hvar := grid_variance_lower hl hLl hv
      have hc : 0 ≤ 1 - Real.cos (dot v t) := sub_nonneg.mpr (Real.cos_le_one _)
      nlinarith [mul_le_mul_of_nonneg_right hvar hc]
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

lemma norm_charProd_grid_small {s : Finset Vec} {L : ℕ} {l : ℝ}
    (hL : 128 ≤ L) (hl : 0 ≤ l) (hLl : l * (L : ℝ) ≤ 1)
    (hgrid : grid L ⊆ s) {t : Freq}
    (ht1 : |t.1| ≤ 32 / (L : ℝ)) (ht2 : |t.2| ≤ 32 / (L : ℝ)) :
    ‖charProd s l t‖ ≤ Real.exp
      (-Real.exp (-2) * (L : ℝ)^4 * (t.1^2 + t.2^2) / 68719476736) := by
  let M := L / 64
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hML : M ≤ L := by dsimp [M]; omega
  have hMLR : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hML
  have hlM : l * (M : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hMLR hl).trans hLl
  have hg : grid M ⊆ s := (grid_mono hML).trans hgrid
  have harg (v : Vec) (hv : v ∈ grid M) : |dot v t| ≤ 1 :=
    grid_small_argument hL hv ht1 ht2
  have hs := grid_cos_deficit_small hM t harg
  have hLM : (L : ℝ) ≤ 128 * (M : ℝ) := by
    exact_mod_cast (show L ≤ 128 * M by dsimp [M]; omega)
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ L by positivity) hLM 4
  have hcoeff : (L : ℝ)^4 / 17179869184 ≤ (M : ℝ)^4 / 64 := by
    nlinarith
  have hs' : (L : ℝ)^4 / 17179869184 * (t.1^2 + t.2^2) ≤
      ∑ v ∈ grid M, (1 - Real.cos (dot v t)) :=
    (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans hs
  apply (norm_charProd_le_grid_exp hl hlM hg t).trans
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ Real.exp (-2) / 4)
  nlinarith

lemma norm_charProd_grid_far {s : Finset Vec} {L : ℕ} {l : ℝ}
    (hL : 0 < L) (hl : 0 ≤ l) (hLl : l * (L : ℝ) ≤ 1)
    (hgrid : grid L ⊆ s) {t : Freq}
    (ht1 : |t.1| ≤ Real.pi) (ht2 : |t.2| ≤ Real.pi)
    (ht : 16 / (L : ℝ) ≤ |t.1| ∨ 16 / (L : ℝ) ≤ |t.2|) :
    ‖charProd s l t‖ ≤ Real.exp (-Real.exp (-2) * (L : ℝ)^2 / 8) := by
  apply (norm_charProd_le_grid_exp hl hLl hgrid t).trans
  apply Real.exp_le_exp.mpr
  have hs := grid_cos_deficit_far hL t ht1 ht2 ht
  have he := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.exp (-2) / 4)
  nlinarith

noncomputable def gridScale (l : ℝ) : ℕ := ⌊1 / l⌋₊

lemma gridScale_constraints {l : ℝ} {n : ℕ} (hl : 0 < l) (hlsmall : l ≤ 1 / 256)
    (hn : 1 ≤ l * (n : ℝ)) :
    128 ≤ gridScale l ∧ gridScale l ≤ n ∧
      1 / 2 ≤ l * (gridScale l : ℝ) ∧ l * (gridScale l : ℝ) ≤ 1 := by
  have hpos : 0 ≤ 1 / l := by positivity
  have hlow := Nat.lt_floor_add_one (1 / l)
  have hupp := Nat.floor_le hpos
  have h128 : (128 : ℝ) ≤ 1 / l := by
    apply (le_div_iff₀ hl).mpr
    linarith
  have hn' : 1 / l ≤ (n : ℝ) := by
    apply (div_le_iff₀ hl).mpr
    linarith
  refine ⟨Nat.le_floor h128, Nat.floor_le_of_le hn', ?_, ?_⟩
  · have hm := mul_lt_mul_of_pos_left hlow hl
    have he : l * (1 / l) = 1 := by field_simp
    rw [he] at hm
    dsimp [gridScale]
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left hupp hl.le
    have he : l * (1 / l) = 1 := by field_simp
    rw [he] at hm
    exact hm

lemma gridScale_core_cutoff {l : ℝ} {L : ℕ} (hL : 0 < L)
    (hLl : l * (L : ℝ) ≤ 1) : 32 * l ≤ 32 / (L : ℝ) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  apply (le_div_iff₀ hLR).mpr
  nlinarith

lemma gridScale_far_cutoff {l : ℝ} {L : ℕ} (hL : 0 < L)
    (hLl : 1 / 2 ≤ l * (L : ℝ)) : 16 / (L : ℝ) ≤ 32 * l := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  apply (div_le_iff₀ hLR).mpr
  nlinarith

noncomputable def gridDecay : ℝ := Real.exp (-2) / 1099511627776

lemma gridDecay_pos : 0 < gridDecay := by unfold gridDecay; positivity

lemma norm_centeredAt_scaled_core (k n : ℕ) (hk : k ≤ 2) {l : ℝ}
    (hl : 0 < l) (hlsmall : l ≤ 1 / 256) (hn : 1 ≤ l * (n : ℝ)) (u : Freq)
    (hu1 : |u.1| ≤ 32 / l) (hu2 : |u.2| ≤ 32 / l) :
    ‖centeredAt n (parts k n) l (l^2 • u)‖ ≤
      Real.exp (-gridDecay * (u.1^2 + u.2^2)) := by
  obtain ⟨hL, hLn, hlo, hhi⟩ := gridScale_constraints hl hlsmall hn
  have hLp : 0 < gridScale l := by omega
  have hc := gridScale_core_cutoff hLp hhi
  have ht1 : |(l^2 • u).1| ≤ 32 / (gridScale l : ℝ) := by
    simp only [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg l)]
    calc
      _ ≤ l^2 * (32 / l) := mul_le_mul_of_nonneg_left hu1 (sq_nonneg l)
      _ = 32 * l := by field_simp
      _ ≤ _ := hc
  have ht2 : |(l^2 • u).2| ≤ 32 / (gridScale l : ℝ) := by
    simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg l)]
    calc
      _ ≤ l^2 * (32 / l) := mul_le_mul_of_nonneg_left hu2 (sq_nonneg l)
      _ = 32 * l := by field_simp
      _ ≤ _ := hc
  rw [norm_centeredAt]
  apply (norm_charProd_grid_small hL hl.le hhi (grid_subset_parts hLn k hk) ht1 ht2).trans
  apply Real.exp_le_exp.mpr
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hlo 4
  have hmul := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ u.1^2 + u.2^2)
  have he := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-2))
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  unfold gridDecay
  nlinarith

lemma norm_centeredAt_far (k n : ℕ) (hk : k ≤ 2) {l : ℝ}
    (hl : 0 < l) (hlsmall : l ≤ 1 / 256) (hn : 1 ≤ l * (n : ℝ)) (t : Freq)
    (ht1 : |t.1| ≤ Real.pi) (ht2 : |t.2| ≤ Real.pi)
    (ht : 32 * l ≤ |t.1| ∨ 32 * l ≤ |t.2|) :
    ‖centeredAt n (parts k n) l t‖ ≤ Real.exp (-Real.exp (-2) / (32 * l^2)) := by
  obtain ⟨hL, hLn, hlo, hhi⟩ := gridScale_constraints hl hlsmall hn
  have hLp : 0 < gridScale l := by omega
  have hc := gridScale_far_cutoff hLp hlo
  rw [norm_centeredAt]
  apply (norm_charProd_grid_far hLp hl.le hhi (grid_subset_parts hLn k hk) ht1 ht2
    (ht.imp hc.trans hc.trans)).trans
  apply Real.exp_le_exp.mpr
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hlo 2
  have he := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (-2))
  apply (le_div_iff₀ (by positivity : 0 < 32 * l^2)).mpr
  nlinarith

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter

namespace OEISA398329Proof

theorem norm_factor_sub_one_le (l : ℝ) (v : Vec) (t : Freq) :
    ‖factor l v t - 1‖ ≤ |dot v t| := by
  have he : factor l v t - 1 = (p l v : ℂ) * (phase (dot v t) - 1) := by
    rw [factor_eq_convex]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (p_nonneg l v)]
  calc
    _ ≤ p l v * |dot v t| :=
      mul_le_mul_of_nonneg_left (norm_phase_sub_one_le _) (p_nonneg l v)
    _ ≤ |dot v t| := mul_le_of_le_one_left (abs_nonneg _) (p_le_one l v)

theorem norm_unit_factor_product_sub_one_le (l : ℝ) (t : Freq) :
    ‖factor l (1,0) t * factor l (0,1) t - 1‖ ≤ |t.1| + |t.2| := by
  have he : factor l (1,0) t * factor l (0,1) t - 1 =
      factor l (1,0) t * (factor l (0,1) t - 1) + (factor l (1,0) t - 1) := by ring
  rw [he]
  calc
    _ ≤ ‖factor l (1,0) t * (factor l (0,1) t - 1)‖ + ‖factor l (1,0) t - 1‖ :=
      norm_add_le _ _
    _ = ‖factor l (1,0) t‖ * ‖factor l (0,1) t - 1‖ + ‖factor l (1,0) t - 1‖ := by rw [norm_mul]
    _ ≤ 1 * |dot (0,1) t| + |dot (1,0) t| := by
      apply add_le_add
      · exact mul_le_mul (norm_factor_le_one l (1,0) t)
          (norm_factor_sub_one_le l (0,1) t) (norm_nonneg _) (by norm_num)
      · exact norm_factor_sub_one_le l (1,0) t
    _ = _ := by simp [dot, add_comm]

theorem centeredAt_one_eq_two (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (t : Freq) :
    centeredAt n (parts 1 n) l t =
      (factor l (1,0) t * factor l (0,1) t) * centeredAt n (parts 2 n) l t := by
  unfold centeredAt
  rw [charProd_one_eq_two n hn l t]
  ring

theorem norm_centeredAt_difference_le (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (t : Freq) :
    ‖centeredAt n (parts 1 n) l t - centeredAt n (parts 2 n) l t‖ ≤
      (|t.1| + |t.2|) * ‖centeredAt n (parts 2 n) l t‖ := by
  rw [centeredAt_one_eq_two n hn l t]
  rw [← sub_one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_unit_factor_product_sub_one_le l t) (norm_nonneg _)

theorem norm_centeredAt_scaled_difference_le (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (u : Freq) :
    ‖centeredAt n (parts 1 n) l (l^2 • u) - centeredAt n (parts 2 n) l (l^2 • u)‖ ≤
      l^2 * (|u.1| + |u.2|) := by
  apply (norm_centeredAt_difference_le n hn l (l^2 • u)).trans
  have hnrm : ‖centeredAt n (parts 2 n) l (l^2 • u)‖ ≤ 1 := by
    rw [norm_centeredAt]
    exact norm_charProd_le_one _ _ _
  calc
    _ ≤ (|(l^2 • u).1| + |(l^2 • u).2|) * 1 :=
      mul_le_mul_of_nonneg_left hnrm (by positivity)
    _ = _ := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
        abs_of_nonneg (sq_nonneg l), mul_one]
      ring

theorem centeredAt_scaled_difference_tendsto {ls : ℕ → ℝ}
    (hl : Tendsto ls atTop (nhds 0)) (u : Freq) :
    Tendsto (fun n => centeredAt n (parts 1 n) (ls n) ((ls n)^2 • u) -
      centeredAt n (parts 2 n) (ls n) ((ls n)^2 • u)) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun n => (ls n)^2 * (|u.1| + |u.2|)) atTop (nhds 0) := by
    simpa using (hl.pow 2).mul_const (|u.1| + |u.2|)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_centeredAt_scaled_difference_le n hn (ls n) u

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter

namespace OEISA398329Proof

noncomputable def taylorConst : ℝ := Real.exp 1 + 4

theorem taylorConst_pos : 0 < taylorConst := by unfold taylorConst; positivity

theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hF : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) hf'
    have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self _ _)
    have hrec := ih hf' hg'
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have heq : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [heq]
    calc
      _ ≤ ‖(f a - g a) * (∏ i ∈ s, f i)‖ +
          ‖g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ = ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ +
          ‖g a‖ * ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖ := by
        have h₁ := mul_le_mul_of_nonneg_left hF (norm_nonneg (f a - g a))
        have h₂ := mul_le_mul_of_nonneg_right hga
          (norm_nonneg ((∏ i ∈ s, f i) - ∏ i ∈ s, g i))
        nlinarith

theorem norm_phase_taylor_le_small (x : ℝ) (hx : |x| ≤ 1) :
    ‖phase x - (1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2)‖ ≤
      Real.exp 1 * |x|^3 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * (x : ℂ)) 3
  have hs : (∑ m ∈ Finset.range 3, (Complex.I * (x : ℂ))^m / (m.factorial : ℂ)) =
      1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2 := by
    norm_num [Finset.sum_range_succ, mul_pow, Complex.I_sq]
    ring
  have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by simp
  rw [hs, hn] at h
  change ‖phase x - _‖ ≤ _ at h
  exact h.trans (by
    have he : Real.exp |x| ≤ Real.exp 1 := Real.exp_le_exp.mpr hx
    have hm := mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x) 3)
    simpa [mul_comm] using hm)

theorem norm_phase_taylor_le (x : ℝ) :
    ‖phase x - (1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2)‖ ≤
      taylorConst * |x|^3 := by
  by_cases hx : |x| ≤ 1
  · exact (norm_phase_taylor_le_small x hx).trans (by
      unfold taylorConst
      have ha := pow_nonneg (abs_nonneg x) 3
      nlinarith)
  · have hx1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hlarge : ‖phase x - (1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2)‖ ≤
        2 + |x| + |x|^2 / 2 := by
      calc
        _ ≤ ‖phase x‖ + ‖1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2‖ := norm_sub_le _ _
        _ ≤ 1 + (‖(1 : ℂ) + Complex.I * (x : ℂ)‖ + ‖(x : ℂ)^2 / 2‖) := by
          rw [norm_phase]
          gcongr
          exact norm_sub_le _ _
        _ ≤ 1 + ((‖(1 : ℂ)‖ + ‖Complex.I * (x : ℂ)‖) + ‖(x : ℂ)^2 / 2‖) := by
          gcongr
          exact norm_add_le _ _
        _ = _ := by simp [norm_div, norm_pow]; ring
    apply hlarge.trans
    have hpow : |x|^2 ≤ |x|^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg |x|)]
    have hpow2 : |x| ≤ |x|^2 := by nlinarith [sq_nonneg (|x|-1)]
    have hp0 := Real.exp_pos 1
    unfold taylorConst
    nlinarith [mul_nonneg hp0.le (pow_nonneg (abs_nonneg x) 3)]

theorem centeredFactor_eq_convex (l : ℝ) (v : Vec) (t : Freq) :
    centeredFactor l v t =
      ((1-p l v : ℝ) : ℂ) * phase (-p l v * dot v t) +
      (p l v : ℂ) * phase ((1-p l v) * dot v t) := by
  have he : phase (-p l v * dot v t) * phase (dot v t) =
      phase ((1-p l v) * dot v t) := by
    rw [← phase_add]
    congr 1
    ring
  rw [centeredFactor, factor_eq_convex]
  calc
    _ = ((1-p l v : ℝ) : ℂ) * phase (-p l v * dot v t) +
        (p l v : ℂ) * (phase (-p l v * dot v t) * phase (dot v t)) := by ring
    _ = _ := by rw [he]

theorem norm_centeredFactor_taylor_le (l : ℝ) (v : Vec) (t : Freq) :
    ‖centeredFactor l v t -
      ((1 - p l v * (1-p l v) * (dot v t)^2 / 2 : ℝ) : ℂ)‖ ≤
      taylorConst * p l v * |dot v t|^3 := by
  let r := p l v
  let x := dot v t
  have hr0 : 0 ≤ r := p_nonneg l v
  have hr1 : r ≤ 1 := p_le_one l v
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr hr1
  have heq : centeredFactor l v t -
      ((1-r*(1-r)*x^2/2 : ℝ) : ℂ) =
      ((1-r : ℝ) : ℂ) * (phase (-r*x) -
        (1+Complex.I*((-r*x : ℝ) : ℂ)-((-r*x : ℝ) : ℂ)^2/2)) +
      (r : ℂ) * (phase ((1-r)*x) -
        (1+Complex.I*(((1-r)*x : ℝ) : ℂ)-(((1-r)*x : ℝ) : ℂ)^2/2)) := by
    rw [centeredFactor_eq_convex]
    dsimp [r, x]
    push_cast
    ring
  change ‖centeredFactor l v t - ((1-r*(1-r)*x^2/2 : ℝ) : ℂ)‖ ≤ _
  rw [heq]
  have hc : (1-r)*r^3+r*(1-r)^3 ≤ r := by
    calc
      _ = r*(1-r)*(r^2+(1-r)^2) := by ring
      _ ≤ r*1*1 := by
        gcongr <;> nlinarith [mul_nonneg hr0 hr']
      _ = r := by ring
  calc
    _ ≤ ‖((1-r : ℝ) : ℂ) * (phase (-r*x) -
        (1+Complex.I*((-r*x : ℝ) : ℂ)-((-r*x : ℝ) : ℂ)^2/2))‖ +
        ‖(r : ℂ) * (phase ((1-r)*x) -
        (1+Complex.I*(((1-r)*x : ℝ) : ℂ)-(((1-r)*x : ℝ) : ℂ)^2/2))‖ := norm_add_le _ _
    _ = (1-r) * ‖phase (-r*x) -
        (1+Complex.I*((-r*x : ℝ) : ℂ)-((-r*x : ℝ) : ℂ)^2/2)‖ +
        r * ‖phase ((1-r)*x) -
        (1+Complex.I*(((1-r)*x : ℝ) : ℂ)-(((1-r)*x : ℝ) : ℂ)^2/2)‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0, abs_of_nonneg hr']
    _ ≤ (1-r) * (taylorConst * |-r*x|^3) +
        r * (taylorConst * |(1-r)*x|^3) := by
      gcongr <;> exact norm_phase_taylor_le _
    _ = (taylorConst * |x|^3) * ((1-r)*r^3+r*(1-r)^3) := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hr0, abs_of_nonneg hr', mul_pow]
      ring
    _ ≤ (taylorConst * |x|^3) * r :=
      mul_le_mul_of_nonneg_left hc (by have h := taylorConst_pos; positivity)
    _ = _ := by dsimp [r, x]; ring

theorem exp_neg_taylor_le (s : ℝ) (hs : 0 ≤ s) :
    |Real.exp (-s) - (1-s)| ≤ s^2 := by
  by_cases hs1 : s ≤ 1
  · have h := Real.norm_exp_sub_one_sub_id_le (x := -s)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hs] using hs1)
    simpa [Real.norm_eq_abs, abs_of_nonneg hs, sub_eq_add_neg, add_assoc, add_comm] using h
  · have hs1' : 1 ≤ s := le_of_lt (lt_of_not_ge hs1)
    have he0 := Real.add_one_le_exp (-s)
    have he1 : Real.exp (-s) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hs)
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp (-s)-(1-s))]
    nlinarith [sq_nonneg (s-1)]

theorem norm_centeredFactor_sub_gaussian_le (l : ℝ) (v : Vec) (t : Freq) :
    ‖centeredFactor l v t -
      ((Real.exp (-p l v*(1-p l v)*(dot v t)^2/2) : ℝ) : ℂ)‖ ≤
      taylorConst * p l v * |dot v t|^3 + p l v * (dot v t)^4 := by
  let a := p l v * (1-p l v)
  let x := dot v t
  have hp0 := p_nonneg l v
  have hp1 := p_le_one l v
  have ha0 : 0 ≤ a := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hap : a ≤ p l v := by dsimp [a]; nlinarith [sq_nonneg (p l v)]
  have ha1 : a ≤ 1 := hap.trans hp1
  have hasq : a^2/4 ≤ p l v := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hs : 0 ≤ a*x^2/2 := by positivity
  have he := exp_neg_taylor_le (a*x^2/2) hs
  have he' : ‖((1-a*x^2/2 : ℝ) : ℂ) - ((Real.exp (-a*x^2/2) : ℝ) : ℂ)‖ ≤
      p l v * x^4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have heq : -(a*x^2/2) = -a*x^2/2 := by ring
    rw [heq] at he
    apply he.trans
    calc
      _ = (a^2/4)*x^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hasq (by positivity)
  have htr := norm_centeredFactor_taylor_le l v t
  have htri := norm_add_le
    (centeredFactor l v t - ((1-a*x^2/2 : ℝ) : ℂ))
    (((1-a*x^2/2 : ℝ) : ℂ) - ((Real.exp (-a*x^2/2) : ℝ) : ℂ))
  rw [sub_add_sub_cancel] at htri
  dsimp [a, x] at he' htri
  simp only [neg_mul] at he' htri
  simpa only [neg_mul] using htri.trans (add_le_add htr he')

noncomputable def gaussianFactor (l : ℝ) (v : Vec) (t : Freq) : ℂ :=
  (Real.exp (-p l v*(1-p l v)*(dot v t)^2/2) : ℝ)

theorem norm_gaussianFactor_le_one (l : ℝ) (v : Vec) (t : Freq) :
    ‖gaussianFactor l v t‖ ≤ 1 := by
  have hp0 := p_nonneg l v
  have hp1 := p_le_one l v
  simp only [gaussianFactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have ha := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hb := mul_nonneg ha (sq_nonneg (dot v t))
  nlinarith

theorem prod_gaussianFactor (s : Finset Vec) (l : ℝ) (t : Freq) :
    (∏ v ∈ s, gaussianFactor l v t) = gaussian s l t := by
  unfold gaussianFactor gaussian
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  unfold quadratic
  simp only [neg_mul, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem radius_nonneg (t : Freq) : 0 ≤ radius t := by unfold radius; positivity

theorem radius_smul (c : ℝ) (t : Freq) : radius (c • t) = |c| * radius t := by
  simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
  ring

theorem abs_dot_le (v : Vec) (t : Freq) :
    |dot v t| ≤ (weight v : ℝ) * radius t := by
  unfold dot weight radius
  calc
    _ ≤ |(v.1 : ℝ) * t.1| + |(v.2 : ℝ) * t.2| := abs_add_le _ _
    _ = (v.1 : ℝ)*|t.1|+(v.2 : ℝ)*|t.2| := by
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg v.1 : (0 : ℝ) ≤ v.1),
        abs_of_nonneg (Nat.cast_nonneg v.2 : (0 : ℝ) ≤ v.2)]
    _ ≤ _ := by
      rw [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg v.1 : (0 : ℝ) ≤ v.1) (abs_nonneg t.2),
        mul_nonneg (Nat.cast_nonneg v.2 : (0 : ℝ) ≤ v.2) (abs_nonneg t.1)]

theorem norm_centeredProd_sub_gaussian_le (s : Finset Vec) (l : ℝ) (t : Freq) :
    ‖centeredProd s l t - gaussian s l t‖ ≤
      taylorConst * moment s l 3 * (radius t)^3 + moment s l 4 * (radius t)^4 := by
  rw [← prod_gaussianFactor, centeredProd]
  calc
    _ ≤ ∑ v ∈ s, ‖centeredFactor l v t - gaussianFactor l v t‖ :=
      norm_prod_sub_prod_le_sum s _ _
        (fun v _ => norm_centeredFactor_le_one l v t)
        (fun v _ => norm_gaussianFactor_le_one l v t)
    _ ≤ ∑ v ∈ s,
        (taylorConst * p l v * ((weight v : ℝ)*radius t)^3 +
          p l v * ((weight v : ℝ)*radius t)^4) := by
      apply Finset.sum_le_sum
      intro v hv
      apply (norm_centeredFactor_sub_gaussian_le l v t).trans
      have hdot := abs_dot_le v t
      have hc := taylorConst_pos.le
      have hp := p_nonneg l v
      have h4 : (dot v t)^4 = |dot v t|^4 := by
        simp only [show (4 : ℕ)=2*2 by decide, pow_mul, sq_abs]
      rw [h4]
      gcongr
    _ = _ := by
      unfold moment
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro v hv
        ring
      · apply Finset.sum_congr rfl
        intro v hv
        ring

theorem quadratic_le_moment (s : Finset Vec) (l : ℝ) (t : Freq) :
    quadratic s l t ≤ moment s l 2 * (radius t)^2 := by
  unfold quadratic moment
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v hv
  have hp0 := p_nonneg l v
  have hp1 := p_le_one l v
  have hdot := abs_dot_le v t
  calc
    p l v * (1-p l v) * (dot v t)^2 ≤ p l v * (dot v t)^2 := by
      have hpp : p l v*(1-p l v) ≤ p l v := by nlinarith [sq_nonneg (p l v)]
      exact mul_le_mul_of_nonneg_right hpp (sq_nonneg _)
    _ = p l v * |dot v t|^2 := by rw [sq_abs]
    _ ≤ p l v * ((weight v : ℝ) * radius t)^2 := by gcongr
    _ = _ := by ring

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter

namespace OEISA398329Proof

theorem scaled_gaussian_error_le (a n : ℕ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (u : Freq) :
    ‖centeredProd (parts a n) l (l^2 • u) - gaussian (parts a n) l (l^2 • u)‖ ≤
      taylorConst * momentConst 3 * l * (radius u)^3 +
        momentConst 4 * l^2 * (radius u)^4 := by
  have h := norm_centeredProd_sub_gaussian_le (parts a n) l (l^2 • u)
  rw [radius_smul, abs_of_nonneg (sq_nonneg l)] at h
  have hrad := radius_nonneg u
  have hC := taylorConst_pos.le
  apply h.trans
  calc
    _ ≤ taylorConst * (momentConst 3/l^5) * (l^2*radius u)^3 +
        (momentConst 4/l^6) * (l^2*radius u)^4 := by
      gcongr
      · exact moment_le a n 3 hl hl1
      · exact moment_le a n 4 hl hl1
    _ = _ := by field_simp

theorem quadratic_scaled_le (a n : ℕ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (u : Freq) :
    quadratic (parts a n) l (l^2 • u) ≤ momentConst 2 * (radius u)^2 := by
  have h := quadratic_le_moment (parts a n) l (l^2 • u)
  rw [radius_smul, abs_of_nonneg (sq_nonneg l)] at h
  have hrad := radius_nonneg u
  apply h.trans
  calc
    _ ≤ (momentConst 2/l^4) * (l^2*radius u)^2 := by
      gcongr
      exact moment_le a n 2 hl hl1
    _ = _ := by field_simp

theorem radius_sq_le (u : Freq) : (radius u)^2 ≤ 2*(u.1^2+u.2^2) := by
  unfold radius
  nlinarith [sq_nonneg (|u.1|-|u.2|), sq_abs u.1, sq_abs u.2]

noncomputable def lowerGaussian (u : Freq) : ℝ :=
  Real.exp (-momentConst 2 * (u.1^2+u.2^2))

theorem lowerGaussian_le_gaussian_re (a n : ℕ) {l : ℝ} (hl : 0 < l)
    (hl1 : l ≤ 1) (u : Freq) :
    lowerGaussian u ≤ (gaussian (parts a n) l (l^2 • u)).re := by
  unfold lowerGaussian gaussian
  simp only [Complex.ofReal_re]
  apply Real.exp_le_exp.mpr
  have hq := quadratic_scaled_le a n hl hl1 u
  have hr := mul_le_mul_of_nonneg_left (radius_sq_le u) (momentConst_pos 2).le
  nlinarith

theorem scaled_gaussian_error_tendsto (a : ℕ) (l : ℕ → ℝ)
    (hl : ∀ᶠ n in atTop, 0 < l n) (hl0 : Tendsto l atTop (𝓝 0)) (u : Freq) :
    Tendsto (fun n => centeredProd (parts a n) (l n) ((l n)^2 • u) -
      gaussian (parts a n) (l n) ((l n)^2 • u)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => taylorConst * momentConst 3 * l n * (radius u)^3 +
      momentConst 4 * (l n)^2 * (radius u)^4) atTop (𝓝 0) := by
    simpa using ((hl0.const_mul (taylorConst*momentConst 3)).mul_const ((radius u)^3)).add
      (((hl0.pow 2).const_mul (momentConst 4)).mul_const ((radius u)^4))
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hl, hl0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))] with n hn hn1
  exact scaled_gaussian_error_le a n hn hn1.le u

end OEISA398329Proof

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OEISA398329Proof

theorem negative_part_tendsto_zero_of_approx
    (z : ℕ → ℂ) (g : ℕ → ℝ) (L : ℝ)
    (hg : ∀ᶠ n in atTop, L ≤ g n)
    (he : Tendsto (fun n => z n - (g n : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun n => max 0 (L - (z n).re)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖z n - (g n : ℂ)‖) atTop (𝓝 0) := by
    simpa using he.norm
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hnorm
  filter_upwards [hg] with n hn
  apply max_le (norm_nonneg _)
  have h := Complex.abs_re_le_norm (z n - (g n : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  have := (abs_le.mp h).1
  linarith

theorem positive_integral_lower_bound {α : Type*} [MeasureSpace α]
    (F : ℕ → α → ℂ) (L B : α → ℝ)
    (hL : Integrable L) (hB : Integrable B)
    (hpos : 0 < ∫ x, L x)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n))
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x, ‖F n x‖ ≤ B x)
    (happrox : ∀ᵐ x, Tendsto (fun n => max 0 (L x - (F n x).re)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (∫ x, F n x).re := by
  let D (n : ℕ) (x : α) := max 0 (L x - (F n x).re)
  have hFi : ∀ᶠ n in atTop, Integrable (F n) := by
    filter_upwards [hmeas, hbound] with n hm hb
    exact hB.mono' hm hb
  have hDm : ∀ᶠ n in atTop, AEStronglyMeasurable (D n) := by
    filter_upwards [hmeas] with n hm
    exact (aemeasurable_const.max
      (hL.aestronglyMeasurable.aemeasurable.sub
        (Complex.continuous_re.measurable.comp_aemeasurable hm.aemeasurable))).aestronglyMeasurable
  have hDb : ∀ᶠ n in atTop, ∀ᵐ x, ‖D n x‖ ≤ ‖L x‖ + B x := by
    filter_upwards [hbound] with n hn
    filter_upwards [hn] with x hx
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    apply max_le
    · have hb0 : 0 ≤ B x := (norm_nonneg _).trans hx
      exact add_nonneg (norm_nonneg _) hb0
    · have h1 := le_abs_self (L x)
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (F n x))).1
      rw [Real.norm_eq_abs]
      linarith
  have hBi : Integrable (fun x => ‖L x‖ + B x) := hL.norm.add hB
  have hDi : ∀ᶠ n in atTop, Integrable (D n) := by
    filter_upwards [hDm, hDb] with n hm hb
    exact hBi.mono' hm hb
  have hDt := tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖L x‖ + B x) hDm hDb hBi happrox
  simp only [integral_zero] at hDt
  refine ⟨(∫ x, L x) / 2, by positivity, ?_⟩
  have he := hDt.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (∫ x, L x) / 2))
  filter_upwards [hFi, hDi, he] with n hfn hdn hn
  have hm : (∫ x, L x) - (∫ x, D n x) ≤ (∫ x, F n x).re := by
    have hre : (∫ x, (F n x).re) = (∫ x, F n x).re := integral_re hfn
    rw [← integral_sub hL hdn, ← hre]
    apply integral_mono (hL.sub hdn) hfn.re
    intro x
    have := le_max_right 0 (L x - (F n x).re)
    change L x - max 0 (L x - (F n x).re) ≤ (F n x).re
    linarith
  linarith

theorem real_ratio_tendsto_one (x y : ℕ → ℝ)
    (hdiff : Tendsto (fun n => y n - x n) atTop (𝓝 0))
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ x n) :
    Tendsto (fun n => y n / x n) atTop (𝓝 1) := by
  obtain ⟨c, hc, hcx⟩ := hlower
  have hsmall : Tendsto (fun n => (y n - x n) / x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have htarget := hdiff.abs.div_const c
    simp only [abs_zero, zero_div] at htarget
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ htarget
    filter_upwards [hcx] with n hn
    rw [abs_div, abs_of_pos (hc.trans_le hn)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc hn
  have h := hsmall.add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [hcx] with n hn
  have hx : x n ≠ 0 := (hc.trans_le hn).ne'
  field_simp
  ring

end OEISA398329Proof

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OEISA398329Proof

theorem square_integral_tendsto_zero
    (F : ℕ → (ℝ × ℝ) → ℂ) (r : ℕ → ℝ) (B : (ℝ × ℝ) → ℝ)
    (hc : ∀ n, Continuous (F n))
    (hzero : ∀ u, Tendsto (fun n => F n u) atTop (𝓝 0))
    (hB : Integrable B) (hB0 : ∀ u, 0 ≤ B u)
    (hb : ∀ᶠ n in atTop, ∀ u ∈ squareBox (r n), ‖F n u‖ ≤ B u) :
    Tendsto (fun n => ∫ u in squareBox (r n), F n u) atTop (𝓝 0) := by
  let G (n : ℕ) := (squareBox (r n)).indicator (F n)
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) :=
    Eventually.of_forall fun n => (hc n).aestronglyMeasurable.indicator
      (measurableSet_squareBox (r n))
  have hbound : ∀ᶠ n in atTop, ∀ᵐ u, ‖G n u‖ ≤ B u := by
    filter_upwards [hb] with n hn
    apply ae_of_all
    intro u
    by_cases hu : u ∈ squareBox (r n)
    · simpa [G, hu] using hn u hu
    · simpa [G, hu] using hB0 u
  have hz : ∀ᵐ u, Tendsto (fun n => G n u) atTop (𝓝 (0 : ℂ)) := by
    apply ae_of_all
    intro u
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => norm_indicator_le_norm_self _ _)
    simpa using (hzero u).norm
  have hi := tendsto_integral_filter_of_dominated_convergence B hm hbound hB hz
  simpa only [G, integral_indicator (measurableSet_squareBox _), integral_zero] using hi

theorem expanding_square_positive_lower_bound
    (F : ℕ → (ℝ × ℝ) → ℂ) (g : ℕ → (ℝ × ℝ) → ℝ)
    (r : ℕ → ℝ) (L B : (ℝ × ℝ) → ℝ)
    (hr : Tendsto r atTop atTop) (hc : ∀ n, Continuous (F n))
    (hL : Integrable L) (hB : Integrable B) (hB0 : ∀ u, 0 ≤ B u)
    (hpos : 0 < ∫ u, L u)
    (hbound : ∀ᶠ n in atTop, ∀ u ∈ squareBox (r n), ‖F n u‖ ≤ B u)
    (hlower : ∀ u, ∀ᶠ n in atTop, L u ≤ g n u)
    (happrox : ∀ u, Tendsto (fun n => F n u - (g n u : ℂ)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ (∫ u in squareBox (r n), F n u).re := by
  let G (n : ℕ) := (squareBox (r n)).indicator (F n)
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) :=
    Eventually.of_forall fun n => (hc n).aestronglyMeasurable.indicator
      (measurableSet_squareBox (r n))
  have hb : ∀ᶠ n in atTop, ∀ᵐ u, ‖G n u‖ ≤ B u := by
    filter_upwards [hbound] with n hn
    apply ae_of_all
    intro u
    by_cases hu : u ∈ squareBox (r n)
    · simpa [G, hu] using hn u hu
    · simpa [G, hu] using hB0 u
  have ha : ∀ᵐ u, Tendsto (fun n => max 0 (L u - (G n u).re)) atTop (𝓝 0) := by
    apply ae_of_all
    intro u
    apply (negative_part_tendsto_zero_of_approx (fun n => F n u)
      (fun n => g n u) (L u) (hlower u) (happrox u)).congr'
    filter_upwards [hr.eventually (eventually_ge_atTop (max |u.1| |u.2|))] with n hn
    have hu : u ∈ squareBox (r n) := (mem_squareBox _ _).2
      ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
    simp [G, hu]
  simpa only [G, integral_indicator (measurableSet_squareBox _)] using
    positive_integral_lower_bound G L B hL hB hpos hm hb ha

theorem positive_lower_bound_of_close (x y : ℕ → ℂ)
    (hx : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (x n).re)
    (hclose : Tendsto (fun n => y n - x n) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (y n).re := by
  obtain ⟨c, hc, hxc⟩ := hx
  refine ⟨c / 2, by positivity, ?_⟩
  have hn : Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0) := by
    simpa using hclose.norm
  filter_upwards [hxc, hn.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 2))]
    with n hx hy
  have h := (abs_le.mp (Complex.abs_re_le_norm (y n - x n))).1
  simp only [Complex.sub_re] at h
  linarith

theorem inverse_square_tendsto_atTop (l : ℕ → ℝ)
    (hl : Tendsto l atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n => (l n)^2)⁻¹ atTop atTop := by
  have hsq : Tendsto (fun n => (l n)^2) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · simpa using hl.mono_right nhdsWithin_le_nhds |>.pow 2
    · filter_upwards [hl.eventually self_mem_nhdsWithin] with n hn
      exact sq_pos_of_pos hn
  exact hsq.inv_tendsto_nhdsGT_zero

theorem exponential_square_tail_tendsto_zero (l : ℕ → ℝ) (c A : ℝ)
    (hl : Tendsto l atTop (𝓝[>] (0 : ℝ))) (hc : 0 < c) :
    Tendsto (fun n => Real.exp (-c / (l n)^2) * (A / (l n)^2)^2)
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
    (inverse_square_tendsto_atTop l hl)
  have h' := h.const_mul (A^2)
  simp only [mul_zero] at h'
  convert h' using 1
  funext n
  simp only [Function.comp_apply, Pi.inv_apply, Real.rpow_two, div_eq_mul_inv]
  ring

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter MeasureTheory Set

namespace OEISA398329Proof

noncomputable def scaledKernel (k n : ℕ) (u : Freq) : ℂ :=
  centeredAt n (parts k n) (tilt n) ((tilt n)^2 • u)

noncomputable def coreRadius (n : ℕ) : ℝ := 32 / tilt n
noncomputable def fullRadius (n : ℕ) : ℝ := Real.pi / (tilt n)^2

noncomputable def coreIntegral (k n : ℕ) : ℂ :=
  ∫ u in squareBox (coreRadius n), scaledKernel k n u

noncomputable def scaledIntegral (k n : ℕ) : ℂ :=
  ∫ u in squareBox (Real.pi / (tilt n)^2),
    centeredAt n (parts k n) (tilt n) ((tilt n)^2 • u)

theorem scaledKernel_continuous (k n : ℕ) : Continuous (scaledKernel k n) := by
  unfold scaledKernel centeredAt charProd factor phase dot
  fun_prop

theorem eventually_tilt_grid : ∀ᶠ n in atTop,
    tilt n ≤ 1 / 256 ∧ 1 ≤ tilt n * (n : ℝ) := by
  filter_upwards [tilt_tendsto_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/256)),
    nat_mul_tilt_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hs hn
  exact ⟨hs.le, by simpa [mul_comm] using hn⟩

theorem coreRadius_pos (n : ℕ) : 0 < coreRadius n := by
  unfold coreRadius
  exact div_pos (by norm_num) (tilt_pos n)

theorem coreRadius_tendsto : Tendsto coreRadius atTop atTop := by
  change Tendsto (fun n => 32 / tilt n) atTop atTop
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    tilt_tendsto_zero_pos.inv_tendsto_nhdsGT_zero.const_mul_atTop
      (by norm_num : (0 : ℝ) < 32)

theorem coreRadius_le_fullRadius {n : ℕ} (hs : tilt n ≤ 1/256) :
    coreRadius n ≤ fullRadius n := by
  have hp := tilt_pos n
  have hshort : 32 * tilt n ≤ Real.pi := by linarith [Real.two_le_pi]
  unfold coreRadius fullRadius
  apply (div_le_div_iff₀ hp (sq_pos_of_pos hp)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hshort hp.le]

theorem scaledKernel_core_bound (k : ℕ) (hk : k ≤ 2) : ∀ᶠ n in atTop,
    ∀ u ∈ squareBox (coreRadius n), ‖scaledKernel k n u‖ ≤ gaussian2 gridDecay u := by
  filter_upwards [eventually_tilt_grid] with n hn
  intro u hu
  obtain ⟨h1,h2⟩ := (mem_squareBox _ _).mp hu
  exact norm_centeredAt_scaled_core k n hk (tilt_pos n) hn.1 hn.2 u h1 h2

theorem scaledKernel_difference_tendsto (u : Freq) :
    Tendsto (fun n => scaledKernel 1 n u - scaledKernel 2 n u) atTop (nhds 0) :=
  centeredAt_scaled_difference_tendsto tilt_tendsto_zero u

theorem coreIntegral_difference_tendsto :
    Tendsto (fun n => coreIntegral 1 n - coreIntegral 2 n) atTop (nhds 0) := by
  have hB : Integrable (fun u => 2 * gaussian2 gridDecay u) :=
    (integrable_gaussian2 gridDecay_pos).const_mul 2
  have hb : ∀ᶠ n in atTop, ∀ u ∈ squareBox (coreRadius n),
      ‖scaledKernel 1 n u - scaledKernel 2 n u‖ ≤ 2 * gaussian2 gridDecay u := by
    filter_upwards [scaledKernel_core_bound 1 (by norm_num),
      scaledKernel_core_bound 2 (by norm_num)] with n h1 h2
    intro u hu
    calc
      _ ≤ ‖scaledKernel 1 n u‖ + ‖scaledKernel 2 n u‖ := norm_sub_le _ _
      _ ≤ gaussian2 gridDecay u + gaussian2 gridDecay u := add_le_add (h1 u hu) (h2 u hu)
      _ = _ := by ring
  have h := square_integral_tendsto_zero
    (fun n u => scaledKernel 1 n u - scaledKernel 2 n u) coreRadius
    (fun u => 2 * gaussian2 gridDecay u)
    (fun n => (scaledKernel_continuous 1 n).sub (scaledKernel_continuous 2 n))
    scaledKernel_difference_tendsto hB (fun u => by unfold gaussian2; positivity) hb
  convert h using 1
  funext n
  unfold coreIntegral
  rw [integral_sub
    ((scaledKernel_continuous 1 n).continuousOn.integrableOn_compact (isCompact_squareBox _))
    ((scaledKernel_continuous 2 n).continuousOn.integrableOn_compact (isCompact_squareBox _))]

theorem scaledKernel_far_bound (k : ℕ) (hk : k ≤ 2) {n : ℕ}
    (hn : tilt n ≤ 1/256 ∧ 1 ≤ tilt n * (n : ℝ))
    (u : Freq) (hu : u ∈ squareBox (fullRadius n) \ squareBox (coreRadius n)) :
    ‖scaledKernel k n u‖ ≤ Real.exp (-(Real.exp (-2) / 32) / (tilt n)^2) := by
  have hp := tilt_pos n
  have hsq := sq_pos_of_pos hp
  obtain ⟨h1,h2⟩ := (mem_squareBox _ _).mp hu.1
  have hout : ¬ (|u.1| ≤ coreRadius n ∧ |u.2| ≤ coreRadius n) := by
    simpa only [mem_squareBox] using hu.2
  have hupper (x : ℝ) (hx : |x| ≤ fullRadius n) : |(tilt n)^2 * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos hsq]
    calc
      _ ≤ (tilt n)^2 * fullRadius n := mul_le_mul_of_nonneg_left hx hsq.le
      _ = _ := by unfold fullRadius; field_simp
  have hlower (x : ℝ) (hx : coreRadius n < |x|) : 32 * tilt n ≤ |(tilt n)^2 * x| := by
    rw [abs_mul, abs_of_pos hsq]
    calc
      _ = (tilt n)^2 * coreRadius n := by unfold coreRadius; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hx.le hsq.le
  have hfar : 32 * tilt n ≤ |((tilt n)^2 • u).1| ∨
      32 * tilt n ≤ |((tilt n)^2 • u).2| := by
    rcases not_and_or.mp hout with h | h
    · exact Or.inl (hlower _ (lt_of_not_ge h))
    · exact Or.inr (hlower _ (lt_of_not_ge h))
  have h := norm_centeredAt_far k n hk hp hn.1 hn.2 ((tilt n)^2 • u)
    (hupper _ h1) (hupper _ h2) hfar
  convert h using 1 <;> (congr 1 <;> ring)

theorem scaledIntegral_sub_coreIntegral_tendsto (k : ℕ) (hk : k ≤ 2) :
    Tendsto (fun n => scaledIntegral k n - coreIntegral k n) atTop (nhds 0) := by
  have hlim := exponential_square_tail_tendsto_zero tilt (Real.exp (-2)/32)
    (2*Real.pi) tilt_tendsto_zero_pos (by positivity)
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_tilt_grid] with n hn
  have hb := norm_square_integral_sub_le (scaledKernel k n)
    (coreRadius n) (fullRadius n)
    (Real.exp (-(Real.exp (-2)/32) / (tilt n)^2))
    (scaledKernel_continuous k n) (coreRadius_pos n).le
    (coreRadius_le_fullRadius hn.1) (by positivity)
    (scaledKernel_far_bound k hk hn)
  change ‖scaledIntegral k n - coreIntegral k n‖ ≤ _ at hb
  calc
    _ ≤ _ := hb
    _ = _ := by unfold fullRadius; ring

theorem scaledIntegral_difference_tendsto :
    Tendsto (fun n => scaledIntegral 2 n - scaledIntegral 1 n) atTop (nhds 0) := by
  have h := ((scaledIntegral_sub_coreIntegral_tendsto 2 (by norm_num)).sub
    (scaledIntegral_sub_coreIntegral_tendsto 1 (by norm_num))).sub coreIntegral_difference_tendsto
  simp only [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun n => by ring)

theorem scaledKernel_gaussian_approx (u : Freq) :
    Tendsto (fun n => scaledKernel 1 n u -
      (((gaussian (parts 1 n) (tilt n) ((tilt n)^2 • u)).re : ℝ) : ℂ))
      atTop (nhds 0) := by
  have h := scaled_gaussian_error_tendsto 1 tilt (Eventually.of_forall tilt_pos)
    tilt_tendsto_zero u
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [scaledKernel, centeredAt_tilt_eq_centeredProd n hn, gaussian, Complex.ofReal_re]

theorem coreIntegral_one_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (coreIntegral 1 n).re := by
  have hLi : Integrable lowerGaussian := by
    exact integrable_gaussian2 (momentConst_pos 2)
  have hLp : 0 < ∫ u, lowerGaussian u := integral_gaussian2_pos (momentConst_pos 2)
  have hg (u : Freq) : ∀ᶠ n in atTop,
      lowerGaussian u ≤ (gaussian (parts 1 n) (tilt n) ((tilt n)^2 • u)).re := by
    filter_upwards [tilt_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with n hn
    exact lowerGaussian_le_gaussian_re 1 n (tilt_pos n) hn.le u
  exact expanding_square_positive_lower_bound (scaledKernel 1)
    (fun n u => (gaussian (parts 1 n) (tilt n) ((tilt n)^2 • u)).re)
    coreRadius lowerGaussian (gaussian2 gridDecay) coreRadius_tendsto
    (scaledKernel_continuous 1) hLi (integrable_gaussian2 gridDecay_pos)
    (fun u => Real.exp_nonneg _) hLp
    (scaledKernel_core_bound 1 (by norm_num)) hg scaledKernel_gaussian_approx

theorem scaledIntegral_one_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (scaledIntegral 1 n).re :=
  positive_lower_bound_of_close (coreIntegral 1) (scaledIntegral 1)
    coreIntegral_one_lower_bound (scaledIntegral_sub_coreIntegral_tendsto 1 (by norm_num))

theorem scaledIntegral_ratio_tendsto :
    Tendsto (fun n => (scaledIntegral 2 n).re / (scaledIntegral 1 n).re)
      atTop (nhds 1) := by
  apply real_ratio_tendsto_one _ _ ?_ scaledIntegral_one_lower_bound
  simpa only [Function.comp_def, Complex.sub_re, Complex.zero_re] using
    (Complex.continuous_re.tendsto 0).comp scaledIntegral_difference_tendsto

end OEISA398329Proof

end

section

open scoped BigOperators Topology
open Filter MeasureTheory

namespace OEISA398329Proof

noncomputable def scaledIntegralForCount (k n : ℕ) : ℂ :=
  ∫ u in squareBox (Real.pi / (tilt n)^2),
    centeredAt n (parts k n) (tilt n) ((tilt n)^2 • u)

noncomputable def fourierCountScale (n : ℕ) : ℝ :=
  ((tilt n)^4)⁻¹ * (2 * Real.pi)^2 * Real.exp (-2 * tilt n * (n : ℝ))

theorem fourierCountScale_pos (n : ℕ) : 0 < fourierCountScale n := by
  have hl := tilt_pos n
  have hp := Real.pi_pos
  unfold fourierCountScale
  positivity

theorem scaledIntegralForCount_re (k n : ℕ) :
    (scaledIntegralForCount k n).re =
      fourierCountScale n * (count (parts k n) n : ℝ) / mass (parts k n) (tilt n) := by
  rw [scaledIntegralForCount,
    square_integral_smul _ Real.pi ((tilt n)^2) (sq_pos_of_pos (tilt_pos n))]
  rw [Complex.smul_re, smul_eq_mul]
  change (((tilt n)^2)^2)⁻¹ *
    (∫ t in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
      centeredAt n (parts k n) (tilt n) t).re = _
  rw [centeredAt_integral_re]
  simp only [fourierCountScale, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num]
  ring

theorem mass_one_eq_two (n : ℕ) (hn : 1 ≤ n) (l : ℝ) :
    mass (parts 1 n) l = (1 + Real.exp (-l))^2 * mass (parts 2 n) l :=
  partition_mass_one_eq_two n hn l

theorem count_normalized_ratio_eq (n : ℕ) (hn : 1 ≤ n) :
    (count (parts 2 n) n : ℝ) / ((count (parts 1 n) n : ℝ) / 4) =
      (4 / (1 + Real.exp (-tilt n))^2) *
        ((scaledIntegralForCount 2 n).re / (scaledIntegralForCount 1 n).re) := by
  rw [scaledIntegralForCount_re, scaledIntegralForCount_re, mass_one_eq_two n hn]
  have hc : (count (parts 1 n) n : ℝ) ≠ 0 := by
    exact_mod_cast (count_parts_one_pos n hn).ne'
  have hs := (fourierCountScale_pos n).ne'
  have hm := (mass_pos (parts 2 n) (tilt n)).ne'
  have hu : 1 + Real.exp (-tilt n) ≠ 0 := by positivity
  field_simp [hc, hs, hm, hu]

theorem count_asymptotic_of_scaled_integral_ratio
    (h : Tendsto (fun n : ℕ =>
      (scaledIntegralForCount 2 n).re / (scaledIntegralForCount 1 n).re)
      atTop (𝓝 (1 : ℝ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (count (parts 2 n) n : ℝ))
      (fun n : ℕ => (count (parts 1 n) n : ℝ) / 4) := by
  have hfactor : Tendsto (fun n : ℕ => 4 / (1 + Real.exp (-tilt n))^2)
      atTop (𝓝 (1 : ℝ)) := by
    have hq := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4)).div
      unit_mass_tilt_tendsto (by norm_num : (4 : ℝ) ≠ 0)
    convert hq using 1
    · funext n
      rfl
    · norm_num
  have hproduct : Tendsto (fun n : ℕ =>
      (4 / (1 + Real.exp (-tilt n))^2) *
      ((scaledIntegralForCount 2 n).re / (scaledIntegralForCount 1 n).re))
      atTop (𝓝 (1 : ℝ)) := by
    convert hfactor.mul h using 1 <;> norm_num
  have hratio : Tendsto (fun n : ℕ =>
      (count (parts 2 n) n : ℝ) / ((count (parts 1 n) n : ℝ) / 4))
      atTop (𝓝 (1 : ℝ)) := by
    apply hproduct.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (count_normalized_ratio_eq n hn).symm
  apply Asymptotics.isEquivalent_of_tendsto_one
  convert hratio using 1
  funext n
  rfl

end OEISA398329Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a398329.main := by
  apply OEISA398329Proof.count_asymptotic_of_scaled_integral_ratio
  simpa only [OEISA398329Proof.scaledIntegralForCount,
    OEISA398329Proof.scaledIntegral, OEISA398329Proof.fullRadius,
    OEISA398329Proof.scaledKernel] using OEISA398329Proof.scaledIntegral_ratio_tendsto
