import OMAStatements.S_oeis_a329067
import Mathlib

open Filter Topology MeasureTheory Real
open scoped Real

namespace OMA.A329067Proof

open OMA.S_oeis_a329067

/-!
### Proof of A329067: `a(n) ~ 400^n / (17 * π * n)`

1. Exact 2D real Fourier inversion via induction on `k`:
   `(walks k p : ℝ) * (2 * π)^2 = ∫ θ in -π..π, ∫ φ in -π..π, (P θ φ)^k * cos (p.1 * θ + p.2 * φ)`,
   where `P θ φ = ∑ s ∈ steps, cos (s.1 * θ + s.2 * φ)`.
2. Since every `(u, v) ∈ steps` has `u, v` odd, `(P θ φ)^(2n)` is `π`-periodic in both variables,
   reducing to `(a n : ℝ) / 400^n = (1 / π^2) * ∫ θ in -(π/2)..(π/2), ∫ φ in -(π/2)..(π/2), (P θ φ / 20)^(2n)`.
3. Using the exact 5-term cosine factorization of `P θ φ` and compactness, `|P θ φ / 20| ≤ r < 1`
   on `[-π/2, π/2]^2 \ (-δ, δ)^2`.
4. Elementary Taylor bounds `1 - x^2/2 ≤ cos x ≤ 1 - x^2/2 + x^4/24` and
   `1 - u ≤ exp(-u) ≤ 1 - u + u^2/2` sandwich `(P θ φ / 20)^(2n)` between factorizable 2D Gaussians
   `exp(-(17 ± ε) * n * θ^2) * exp(-(17 ± ε) * n * φ^2)` on `[-δ, δ]^2`.
5. Scaling by `√((17 ± ε) * n)` and applying `intervalIntegral_tendsto_integral` + `integral_gaussian`
   squeezes `n * (a n : ℝ) / 400^n → 1 / (17 * π)`.
-/

noncomputable def P (θ φ : ℝ) : ℝ :=
  ∑ s ∈ steps, cos ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ)

private lemma steps_card : steps.card = 20 := by decide

private lemma steps_neg_mem : ∀ s ∈ steps, -s ∈ steps := by decide

private lemma steps_odd : ∀ s ∈ steps, Odd s.1 ∧ Odd s.2 := by
  have hmod : ∀ s ∈ steps, s.1 % 2 = 1 ∧ s.2 % 2 = 1 := by decide
  intro s hs
  obtain ⟨h1, h2⟩ := hmod s hs
  exact ⟨Int.odd_iff.2 h1, Int.odd_iff.2 h2⟩

private lemma steps_abs_le : ∀ s ∈ steps, |s.1| ≤ 5 ∧ |s.2| ≤ 5 := by decide

private lemma steps_sum_sq_fst : (∑ s ∈ steps, (s.1 : ℝ) ^ 2) = 340 := by
  have h : (∑ s ∈ steps, s.1 ^ 2) = (340 : ℤ) := by decide
  exact_mod_cast h

private lemma steps_sum_sq_snd : (∑ s ∈ steps, (s.2 : ℝ) ^ 2) = 340 := by
  have h : (∑ s ∈ steps, s.2 ^ 2) = (340 : ℤ) := by decide
  exact_mod_cast h

private lemma steps_sum_mul : (∑ s ∈ steps, (s.1 : ℝ) * (s.2 : ℝ)) = 0 := by
  have h : (∑ s ∈ steps, s.1 * s.2) = (0 : ℤ) := by decide
  exact_mod_cast h

private lemma continuous_P : Continuous (Function.uncurry P) := by
  unfold Function.uncurry P
  refine continuous_finsetSum _ fun s _ => ?_
  fun_prop

-- Explicit 5-term factorization of P θ φ
private lemma P_eq_five_terms (θ φ : ℝ) :
    P θ φ = 4 * (cos (5 * θ) * cos (5 * φ) +
      cos (5 * θ) * cos (3 * φ) +
      cos (5 * θ) * cos φ +
      cos (3 * θ) * cos (5 * φ) +
      cos θ * cos (5 * φ)) := by
  have hpair : ∀ a b : ℝ,
      cos (a + b) + cos (a - b) + cos (-a + b) + cos (-a - b) =
        4 * (cos a * cos b) := by
    intro a b
    have h1 : cos (-a + b) = cos (a - b) := by rw [← cos_neg]; ring_nf
    have h2 : cos (-a - b) = cos (a + b) := by rw [← cos_neg]; ring_nf
    rw [h1, h2, cos_add, cos_sub]
    ring
  have hsteps : steps = {
      (5, 5), (5, -5), (-5, 5), (-5, -5),
      (5, 3), (5, -3), (-5, 3), (-5, -3),
      (5, 1), (5, -1), (-5, 1), (-5, -1),
      (3, 5), (3, -5), (-3, 5), (-3, -5),
      (1, 5), (1, -5), (-1, 5), (-1, -5)
    } := by decide
  unfold P
  rw [hsteps]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Int.reduceNeg, Int.reduceEq, and_false, false_and, or_self,
    not_false_eq_true, Int.cast_ofNat, Int.cast_neg, Int.cast_one, one_mul, neg_mul]
  have p1 := hpair (5 * θ) (5 * φ)
  have p2 := hpair (5 * θ) (3 * φ)
  have p3 := hpair (5 * θ) φ
  have p4 := hpair (3 * θ) (5 * φ)
  have p5 := hpair θ (5 * φ)
  simp only [← sub_eq_add_neg] at *
  linarith

-- Step 1: 1D trig integrals on [-π, π]
private lemma integral_cos_int_mul (m : ℤ) :
    ∫ θ in -π..Real.pi, cos ((m : ℝ) * θ) = if m = 0 then 2 * π else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [two_mul]
  · rw [if_neg hm]
    have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    have hderiv : ∀ x ∈ Set.uIcc (-π) π,
        HasDerivAt (fun t => sin ((m : ℝ) * t) / (m : ℝ)) (cos ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (m : ℝ)
      have h2 := ((hasDerivAt_sin ((m : ℝ) * x)).comp x h1).div_const (m : ℝ)
      rwa [mul_div_cancel_right₀ _ hm'] at h2
    have hint : IntervalIntegrable (fun t => cos ((m : ℝ) * t)) volume (-π) π :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : sin ((m : ℝ) * π) = 0 := sin_int_mul_pi m
    have h2 : sin ((m : ℝ) * (-π)) = 0 := by
      rw [mul_neg, sin_neg, h1, neg_zero]
    rw [h1, h2]
    ring

private lemma integral_sin_int_mul (m : ℤ) :
    ∫ θ in -π..Real.pi, sin ((m : ℝ) * θ) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    have hderiv : ∀ x ∈ Set.uIcc (-π) π,
        HasDerivAt (fun t => -cos ((m : ℝ) * t) / (m : ℝ)) (sin ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (m : ℝ)
      have h2 := (((hasDerivAt_cos ((m : ℝ) * x)).comp x h1).neg).div_const (m : ℝ)
      have h3 : -(-sin ((m : ℝ) * x) * (m : ℝ)) / (m : ℝ) = sin ((m : ℝ) * x) := by
        rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hm']
      rwa [h3] at h2
    have hint : IntervalIntegrable (fun t => sin ((m : ℝ) * t)) volume (-π) π :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [mul_neg, cos_neg]
    ring

private lemma integral_cos_2d (p : ℤ × ℤ) :
    ∫ θ in -π..Real.pi, ∫ φ in -π..Real.pi,
        cos ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ) =
      if p = 0 then (2 * π) ^ 2 else 0 := by
  have hinner : ∀ θ : ℝ,
      ∫ φ in -π..Real.pi, cos ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ) =
        cos ((p.1 : ℝ) * θ) * (if p.2 = 0 then 2 * π else 0) := by
    intro θ
    have hexp : (fun φ => cos ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ)) =
        (fun φ => cos ((p.1 : ℝ) * θ) * cos ((p.2 : ℝ) * φ) -
          sin ((p.1 : ℝ) * θ) * sin ((p.2 : ℝ) * φ)) := by
      ext φ; exact cos_add _ _
    rw [hexp, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_int_mul, integral_sin_int_mul, mul_zero, sub_zero]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_cos_int_mul]
  rcases p with ⟨u, v⟩
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv, sq, Prod.mk_eq_zero]

-- Symmetry product identity: P θ φ * cos(p · (θ, φ)) = ∑ s ∈ steps, cos((p - s) · (θ, φ))
private lemma P_mul_cos (p : ℤ × ℤ) (θ φ : ℝ) :
    P θ φ * cos ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ) =
      ∑ s ∈ steps, cos ((((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ) := by
  unfold P
  rw [Finset.sum_mul]
  have hcos_mul : ∀ s : ℤ × ℤ,
      cos ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) * cos ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ) =
        (1 / 2 : ℝ) * cos ((((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ) +
        (1 / 2 : ℝ) * cos ((((p - (-s)).1 : ℤ) : ℝ) * θ + (((p - (-s)).2 : ℤ) : ℝ) * φ) := by
    intro s
    have h1 : (((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ =
        ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ) - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) := by
      simp [sub_eq_add_neg]; ring
    have h2 : (((p - (-s)).1 : ℤ) : ℝ) * θ + (((p - (-s)).2 : ℤ) : ℝ) * φ =
        ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ) + ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) := by
      simp; ring
    rw [h1, h2, cos_sub, cos_add ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ)]
    ring
  simp_rw [hcos_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hneg_sum : ∑ s ∈ steps,
      cos ((((p - (-s)).1 : ℤ) : ℝ) * θ + (((p - (-s)).2 : ℤ) : ℝ) * φ) =
      ∑ s ∈ steps, cos ((((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ) := by
    refine Finset.sum_bij (fun s _ => -s) (fun s hs => steps_neg_mem s hs)
      (fun _ _ _ _ h => neg_inj.1 h)
      (fun s hs => ⟨-s, steps_neg_mem s hs, neg_neg s⟩)
      (fun _ _ => rfl)
  rw [hneg_sum]
  ring

-- Exact 2D Fourier formula for walks k p
private lemma walks_fourier (k : ℕ) : ∀ p : ℤ × ℤ,
    (walks k p : ℝ) * (2 * π) ^ 2 =
      ∫ θ in -π..Real.pi, ∫ φ in -π..Real.pi,
        (P θ φ) ^ k * cos ((p.1 : ℝ) * θ + (p.2 : ℝ) * φ) := by
  induction k with
  | zero =>
    intro p
    simp only [walks, pow_zero, one_mul, integral_cos_2d]
    split_ifs <;> simp
  | succ k ih =>
    intro p
    simp only [walks, Nat.cast_sum, Finset.sum_mul]
    simp_rw [ih]
    have hcont_inner : ∀ s : ℤ × ℤ, Continuous (fun θ =>
        ∫ φ in -π..Real.pi,
          (P θ φ) ^ k * cos ((((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ)) := by
      intro s
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ φ => (P θ φ) ^ k * cos ((((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ)) ?_ _ _
      have h1 : Continuous (fun q : ℝ × ℝ => (P q.1 q.2) ^ k) := (continuous_P).pow k
      have h2 : Continuous (fun q : ℝ × ℝ =>
          cos ((((p - s).1 : ℤ) : ℝ) * q.1 + (((p - s).2 : ℤ) : ℝ) * q.2)) := by fun_prop
      exact h1.mul h2
    rw [← intervalIntegral.integral_finsetSum (fun s _ => (hcont_inner s).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcont_phi : ∀ s : ℤ × ℤ, Continuous (fun φ =>
        (P θ φ) ^ k * cos ((((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ)) := by
      intro s
      have h1 : Continuous (fun φ => (P θ φ) ^ k) :=
        (continuous_P.comp (continuous_const.prodMk continuous_id)).pow k
      have h2 : Continuous (fun φ =>
          cos ((((p - s).1 : ℤ) : ℝ) * θ + (((p - s).2 : ℤ) : ℝ) * φ)) := by fun_prop
      exact h1.mul h2
    rw [← intervalIntegral.integral_finsetSum (fun s _ => (hcont_phi s).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [← Finset.mul_sum, ← P_mul_cos, pow_succ, mul_assoc]

-- Step 2: π-periodicity and reduction to [-π/2, π/2]^2
private lemma P_add_pi_fst (θ φ : ℝ) : P (θ + π) φ = -P θ φ := by
  unfold P
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨⟨m, hm⟩, _⟩ := steps_odd s hs
  have h1 : (s.1 : ℝ) * (θ + π) + (s.2 : ℝ) * φ =
      ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ + π) + (m : ℝ) * (2 * π) := by
    have hm' : (s.1 : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hm']; ring
  rw [h1, cos_add_int_mul_two_pi, cos_add_pi]

private lemma P_add_pi_snd (θ φ : ℝ) : P θ (φ + π) = -P θ φ := by
  unfold P
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨_, ⟨m, hm⟩⟩ := steps_odd s hs
  have h1 : (s.1 : ℝ) * θ + (s.2 : ℝ) * (φ + π) =
      ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ + π) + (m : ℝ) * (2 * π) := by
    have hm' : (s.2 : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hm']; ring
  rw [h1, cos_add_int_mul_two_pi, cos_add_pi]

private lemma integral_pi_periodic {g : ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ x, g (x + π) = g x) :
    ∫ x in -π..Real.pi, g x = 2 * ∫ x in -(π / 2)..(π / 2), g x := by
  have hint : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have hsplit : ∫ x in -π..Real.pi, g x =
      (∫ x in -π..-(π / 2), g x) +
      (∫ x in -(π / 2)..(π / 2), g x) +
      (∫ x in (π / 2)..Real.pi, g x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hleft : ∫ x in -π..-(π / 2), g x = ∫ x in (0 : ℝ)..(π / 2), g x := by
    have h1 := intervalIntegral.integral_comp_add_right g π (a := -π) (b := -(π / 2))
    simp_rw [hper] at h1
    rw [show -π + π = (0 : ℝ) by ring,
        show -(π / 2) + π = π / 2 by ring] at h1
    exact h1
  have hright : ∫ x in (π / 2)..Real.pi, g x = ∫ x in -(π / 2)..(0 : ℝ), g x := by
    have h1 := intervalIntegral.integral_comp_add_right g (-π) (a := π / 2) (b := π)
    have hper' : ∀ x, g (x + -π) = g x := by
      intro x; have h := hper (x + -π); rw [neg_add_cancel_right] at h; exact h.symm
    simp_rw [hper'] at h1
    rw [show π / 2 + -π = -(π / 2) by ring,
        show π + -π = (0 : ℝ) by ring] at h1
    exact h1
  have hmid : (∫ x in -(π / 2)..(0 : ℝ), g x) + (∫ x in (0 : ℝ)..(π / 2), g x) =
      ∫ x in -(π / 2)..(π / 2), g x :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  linarith

private lemma a_div_400_eq (n : ℕ) :
    (a n : ℝ) / (400 : ℝ) ^ n =
      (1 / π ^ 2) *
        ∫ θ in -(π / 2)..(π / 2),
          ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n) := by
  have hfour := walks_fourier (2 * n) 0
  simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, add_zero, cos_zero,
    mul_one] at hfour
  change (a n : ℝ) * (2 * π) ^ 2 =
    ∫ θ in -π..Real.pi, ∫ φ in -π..Real.pi, (P θ φ) ^ (2 * n) at hfour
  have hper_phi : ∀ θ φ, (P θ (φ + π) / 20) ^ (2 * n) = (P θ φ / 20) ^ (2 * n) := by
    intro θ φ
    rw [P_add_pi_snd, neg_div, pow_mul, neg_sq, ← pow_mul]
  have hper_theta : ∀ θ φ, (P (θ + π) φ / 20) ^ (2 * n) = (P θ φ / 20) ^ (2 * n) := by
    intro θ φ
    rw [P_add_pi_fst, neg_div, pow_mul, neg_sq, ← pow_mul]
  have hcont_f : Continuous (fun q : ℝ × ℝ => (P q.1 q.2 / 20) ^ (2 * n)) :=
    (continuous_P.div_const 20).pow (2 * n)
  have hcont_phi : ∀ θ, Continuous (fun φ => (P θ φ / 20) ^ (2 * n)) := by
    intro θ
    have hP : Continuous (fun φ => P θ φ) := by
      unfold P; refine continuous_finsetSum _ fun s _ => by fun_prop
    exact (hP.div_const 20).pow (2 * n)
  have hred1 : ∀ θ, ∫ φ in -π..Real.pi, (P θ φ / 20) ^ (2 * n) =
      2 * ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n) := fun θ =>
    integral_pi_periodic (hcont_phi θ) (hper_phi θ)
  have hcont_outer : Continuous (fun θ => ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => (P θ φ / 20) ^ (2 * n)) hcont_f _ _
  have hper_outer : ∀ θ, (∫ φ in -(π / 2)..(π / 2), (P (θ + π) φ / 20) ^ (2 * n)) =
      ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n) := by
    intro θ; refine intervalIntegral.integral_congr fun φ _ => hper_theta θ φ
  have hred2 : ∫ θ in -π..Real.pi, ∫ φ in -π..Real.pi, (P θ φ / 20) ^ (2 * n) =
      4 * ∫ θ in -(π / 2)..(π / 2),
        ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n) := by
    simp_rw [hred1]
    rw [intervalIntegral.integral_const_mul, integral_pi_periodic hcont_outer hper_outer]
    ring
  have hscale : ∫ θ in -π..Real.pi, ∫ φ in -π..Real.pi, (P θ φ / 20) ^ (2 * n) =
      (∫ θ in -π..Real.pi, ∫ φ in -π..Real.pi, (P θ φ) ^ (2 * n)) / (400 : ℝ) ^ n := by
    have h400 : ((20 : ℝ) ^ (2 * n)) = (400 : ℝ) ^ n := by
      rw [pow_mul]; norm_num
    simp_rw [div_pow, h400, intervalIntegral.integral_div]
  have hpi_ne : π ≠ 0 := ne_of_gt pi_pos
  have hpi2_ne : π ^ 2 ≠ 0 := pow_ne_zero 2 hpi_ne
  rw [← hfour] at hscale
  rw [hscale] at hred2
  have hmul : (a n : ℝ) / (400 : ℝ) ^ n * (4 * π ^ 2) =
      4 * ∫ θ in -(π / 2)..(π / 2),
        ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n) := by
    calc (a n : ℝ) / (400 : ℝ) ^ n * (4 * π ^ 2)
        = (a n : ℝ) * (2 * π) ^ 2 / (400 : ℝ) ^ n := by ring
      _ = 4 * ∫ θ in -(π / 2)..(π / 2),
            ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n) := hred2
  have hmul2 : (a n : ℝ) / (400 : ℝ) ^ n * π ^ 2 =
      ∫ θ in -(π / 2)..(π / 2),
        ∫ φ in -(π / 2)..(π / 2), (P θ φ / 20) ^ (2 * n) := by linarith
  rw [one_div, inv_mul_eq_div, eq_div_iff hpi2_ne]
  exact hmul2

-- Step 3: Strict off-origin bound |P θ φ / 20| < 1 on [-π/2, π/2]^2 \ {(0, 0)} and compactness
private lemma abs_P_div_20_le_one (θ φ : ℝ) : |P θ φ / 20| ≤ 1 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20), div_le_one (by norm_num)]
  unfold P
  calc |∑ s ∈ steps, cos ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ)|
      ≤ ∑ s ∈ steps, |cos ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ steps, (1 : ℝ) := Finset.sum_le_sum fun _ _ => abs_cos_le_one _
    _ = 20 := by simp [steps_card]

private lemma abs_P_div_20_lt_one {θ φ : ℝ}
    (hθ : θ ∈ Set.Icc (-(π / 2)) (π / 2))
    (hφ : φ ∈ Set.Icc (-(π / 2)) (π / 2))
    (hne : θ ≠ 0 ∨ φ ≠ 0) : |P θ φ / 20| < 1 := by
  have hle := abs_P_div_20_le_one θ φ
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20), div_eq_one_iff_eq (by norm_num)] at heq
  rw [P_eq_five_terms, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at heq
  set t1 := cos (5 * θ) * cos (5 * φ)
  set t2 := cos (5 * θ) * cos (3 * φ)
  set t3 := cos (5 * θ) * cos φ
  set t4 := cos (3 * θ) * cos (5 * φ)
  set t5 := cos θ * cos (5 * φ)
  have hbd : ∀ a b : ℝ, |cos a * cos b| ≤ 1 := fun a b => by
    rw [abs_mul]; nlinarith [abs_cos_le_one a, abs_cos_le_one b, abs_nonneg (cos a), abs_nonneg (cos b)]
  have hb1 : |t1| ≤ 1 := hbd _ _
  have hb2 : |t2| ≤ 1 := hbd _ _
  have hb3 : |t3| ≤ 1 := hbd _ _
  have hb4 : |t4| ≤ 1 := hbd _ _
  have hb5 : |t5| ≤ 1 := hbd _ _
  have hsum_le : |t1 + t2 + t3 + t4 + t5| ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by
    calc |t1 + t2 + t3 + t4 + t5|
        ≤ |t1 + t2 + t3 + t4| + |t5| := abs_add_le _ _
      _ ≤ |t1 + t2 + t3| + |t4| + |t5| := by linarith [abs_add_le (t1 + t2 + t3) t4]
      _ ≤ |t1 + t2| + |t3| + |t4| + |t5| := by linarith [abs_add_le (t1 + t2) t3]
      _ ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by linarith [abs_add_le t1 t2]
  have ht3_eq : |t3| = 1 := by linarith
  have ht5_eq : |t5| = 1 := by linarith
  have hcos_eq_one : ∀ x ∈ Set.Icc (-(π / 2)) (π / 2), |cos x| = 1 → x = 0 := by
    intro x hx hcx
    have hnonneg : 0 ≤ cos x := cos_nonneg_of_mem_Icc hx
    rw [abs_of_nonneg hnonneg] at hcx
    rw [cos_eq_one_iff] at hcx
    obtain ⟨m, hm⟩ := hcx
    have hm0 : m = 0 := by
      have h1 : (-(π / 2) : ℝ) ≤ (m : ℝ) * (2 * π) := by linarith [hx.1]
      have h2 : (m : ℝ) * (2 * π) ≤ π / 2 := by linarith [hx.2]
      have hpi : 0 < π := pi_pos
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have hm_lt : (m : ℝ) < 1 := by nlinarith
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
      have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
    subst hm0; simp at hm; exact hm.symm
  have hcos_phi : |cos φ| = 1 := by
    have h1 : |cos (5 * θ)| * |cos φ| = 1 := by simpa [t3, abs_mul] using ht3_eq
    nlinarith [abs_cos_le_one (5 * θ), abs_cos_le_one φ, abs_nonneg (cos (5 * θ)), abs_nonneg (cos φ)]
  have hcos_theta : |cos θ| = 1 := by
    have h1 : |cos θ| * |cos (5 * φ)| = 1 := by simpa [t5, abs_mul] using ht5_eq
    nlinarith [abs_cos_le_one θ, abs_cos_le_one (5 * φ), abs_nonneg (cos θ), abs_nonneg (cos (5 * φ))]
  have hθ0 := hcos_eq_one θ hθ hcos_theta
  have hφ0 := hcos_eq_one φ hφ hcos_phi
  rcases hne with h | h <;> contradiction

private lemma exists_off_origin_bound {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < π / 2) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ θ φ, θ ∈ Set.Icc (-(π / 2)) (π / 2) →
        φ ∈ Set.Icc (-(π / 2)) (π / 2) →
        (δ ≤ |θ| ∨ δ ≤ |φ|) → |P θ φ / 20| ≤ r := by
  let B : Set (ℝ × ℝ) := Set.Icc (-(π / 2)) (π / 2) ×ˢ Set.Icc (-(π / 2)) (π / 2)
  let K : Set (ℝ × ℝ) := B ∩ {q : ℝ × ℝ | δ ≤ |q.1| ∨ δ ≤ |q.2|}
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hK_closed : IsClosed {q : ℝ × ℝ | δ ≤ |q.1| ∨ δ ≤ |q.2|} := by
    refine IsClosed.union ?_ ?_
    · exact isClosed_le continuous_const (continuous_abs.comp continuous_fst)
    · exact isClosed_le continuous_const (continuous_abs.comp continuous_snd)
  have hK_comp : IsCompact K := hB_comp.inter_right hK_closed
  have hK_nonempty : K.Nonempty := by
    refine ⟨(π / 2, 0), ⟨⟨by linarith [pi_pos], le_rfl⟩,
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩⟩, Or.inl ?_⟩
    rw [abs_of_pos (by linarith [pi_pos])]
    exact le_of_lt hδ_lt
  have hcont : Continuous (fun q : ℝ × ℝ => |P q.1 q.2 / 20|) :=
    (continuous_P.div_const 20).abs
  obtain ⟨q₀, hq₀K, hmax⟩ := hK_comp.exists_isMaxOn hK_nonempty hcont.continuousOn
  refine ⟨|P q₀.1 q₀.2 / 20|, abs_nonneg _, ?_, ?_⟩
  · have hne : q₀.1 ≠ 0 ∨ q₀.2 ≠ 0 := by
      rcases hq₀K.2 with h | h
      · left; intro h0; rw [h0, abs_zero] at h; linarith
      · right; intro h0; rw [h0, abs_zero] at h; linarith
    exact abs_P_div_20_lt_one hq₀K.1.1 hq₀K.1.2 hne
  · intro θ φ hθ hφ hfar
    exact hmax (a := (θ, φ)) ⟨⟨hθ, hφ⟩, hfar⟩

-- Step 4: Elementary Taylor inequalities
private lemma cos_le_taylor4 (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact hpos x hx
    · have := hpos (-x) (by linarith)
      rw [cos_neg] at this
      linarith
  intro t ht
  have hsin : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ sin u := by
    intro u hu
    let f : ℝ → ℝ := fun y => sin y - (y - y ^ 3 / 6)
    have hderiv : ∀ y, HasDerivAt f (cos y - (1 - y ^ 2 / 2)) y := by
      intro y
      have h1 := hasDerivAt_sin y
      have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - y ^ 2 / 2) y := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (y ^ 2 / 2) y := by
          have := (hasDerivAt_pow 3 y).div_const 6
          simpa [Nat.cast_ofNat, (by ring : (3 : ℝ) * y ^ 2 / 6 = y ^ 2 / 2)] using this
        exact (hasDerivAt_id y).sub hp
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
      intro y _
      rw [(hderiv y).deriv]
      linarith [one_sub_sq_div_two_le_cos (x := y)]
    have h0 := hmono (Set.mem_Ici.2 le_rfl) hu hu
    simp only [f, sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h0
    linarith
  let g : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y
  have hgderiv : ∀ y, HasDerivAt g (sin y - (y - y ^ 3 / 6)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-y + y ^ 3 / 6) y := by
      have hp2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
        have := (hasDerivAt_pow 2 y).div_const 2
        simpa [Nat.cast_ofNat, (by ring : (2 : ℝ) * y ^ 1 / 2 = y)] using this
      have hp4 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (y ^ 3 / 6) y := by
        have := (hasDerivAt_pow 4 y).div_const 24
        simpa [Nat.cast_ofNat, (by ring : (4 : ℝ) * y ^ 3 / 24 = y ^ 3 / 6)] using this
      have ha : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (0 - y) y :=
        (hasDerivAt_const y (1 : ℝ)).sub hp2
      have hb : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (0 - y + y ^ 3 / 6) y :=
        ha.add hp4
      rwa [zero_sub] at hb
    have hsub : HasDerivAt g (-y + y ^ 3 / 6 - -sin y) y := h1.sub (hasDerivAt_cos y)
    have heq : -y + y ^ 3 / 6 - -sin y = sin y - (y - y ^ 3 / 6) := by ring
    rwa [heq] at hsub
  have hgmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hgderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hgderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(hgderiv y).deriv]
    rw [interior_Ici] at hy
    linarith [hsin y (le_of_lt hy)]
  have h0 := hgmono (Set.mem_Ici.2 le_rfl) ht ht
  simp only [g, cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

private lemma exp_neg_le_taylor2 {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - exp (-y)
  have hgderiv : ∀ y, HasDerivAt g (exp (-y) - (1 - y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + y) y := by
      have hp2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
        have := (hasDerivAt_pow 2 y).div_const 2
        simpa [Nat.cast_ofNat, (by ring : (2 : ℝ) * y ^ 1 / 2 = y)] using this
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) y :=
        (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
      have hb : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (0 - 1 + y) y :=
        ha.add hp2
      rwa [zero_sub] at hb
    have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-y)) y := by
      have hc : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-y) * (-1)) y :=
        (hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      rwa [mul_neg_one] at hc
    have hsub : HasDerivAt g (-1 + y - -exp (-y)) y := h1.sub h2
    have heq : -1 + y - -exp (-y) = exp (-y) - (1 - y) := by ring
    rwa [heq] at hsub
  have hgmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hgderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hgderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y _
    rw [(hgderiv y).deriv]
    linarith [add_one_le_exp (-y)]
  have h0 := hgmono (Set.mem_Ici.2 le_rfl) hu hu
  simp only [g, neg_zero, exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
    add_zero, sub_self] at h0
  linarith

private lemma P_div_20_lower (θ φ : ℝ) :
    1 - (17 / 2 : ℝ) * (θ ^ 2 + φ ^ 2) ≤ P θ φ / 20 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
  unfold P
  have hsum : ∑ s ∈ steps, (1 - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 / 2) =
      20 - 170 * (θ ^ 2 + φ ^ 2) := by
    have hexp : ∀ s : ℤ × ℤ, 1 - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 / 2 =
        1 - (s.1 : ℝ) ^ 2 * (θ ^ 2 / 2) - (s.2 : ℝ) ^ 2 * (φ ^ 2 / 2) -
          (s.1 : ℝ) * (s.2 : ℝ) * (θ * φ) := fun s => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
      steps_card, steps_sum_sq_fst, steps_sum_sq_snd, steps_sum_mul]
    norm_num; ring
  have hle : ∑ s ∈ steps, (1 - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 / 2) ≤
      ∑ s ∈ steps, cos ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) :=
    Finset.sum_le_sum fun s _ => one_sub_sq_div_two_le_cos
  linarith

private lemma P_div_20_upper (θ φ : ℝ) :
    P θ φ / 20 ≤ 1 - (17 / 2 : ℝ) * (θ ^ 2 + φ ^ 2) + 125 * (θ ^ 2 + φ ^ 2) ^ 2 := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
  unfold P
  have hsum1 : ∑ s ∈ steps, (1 - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 / 2) =
      20 - 170 * (θ ^ 2 + φ ^ 2) := by
    have hexp : ∀ s : ℤ × ℤ, 1 - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 / 2 =
        1 - (s.1 : ℝ) ^ 2 * (θ ^ 2 / 2) - (s.2 : ℝ) ^ 2 * (φ ^ 2 / 2) -
          (s.1 : ℝ) * (s.2 : ℝ) * (θ * φ) := fun s => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
      steps_card, steps_sum_sq_fst, steps_sum_sq_snd, steps_sum_mul]
    norm_num; ring
  have hquad : ∀ s ∈ steps, ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 4 / 24 ≤ 125 * (θ ^ 2 + φ ^ 2) ^ 2 := by
    intro s hs
    obtain ⟨h1, h2⟩ := steps_abs_le s hs
    have h1r : |(s.1 : ℝ)| ≤ 5 := by exact_mod_cast h1
    have h2r : |(s.2 : ℝ)| ≤ 5 := by exact_mod_cast h2
    have hsq1 : (s.1 : ℝ) ^ 2 ≤ 25 := by
      have habs : (s.1 : ℝ) ^ 2 = |(s.1 : ℝ)| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (s.1 : ℝ)]
    have hsq2 : (s.2 : ℝ) ^ 2 ≤ 25 := by
      have habs : (s.2 : ℝ) ^ 2 = |(s.2 : ℝ)| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (s.2 : ℝ)]
    have hcs : ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 ≤ 50 * (θ ^ 2 + φ ^ 2) := by
      have hcs1 : ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 ≤
          2 * (((s.1 : ℝ) * θ) ^ 2 + ((s.2 : ℝ) * φ) ^ 2) := by
        nlinarith [sq_nonneg ((s.1 : ℝ) * θ - (s.2 : ℝ) * φ)]
      nlinarith [sq_nonneg θ, sq_nonneg φ]
    have hpow4 : ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 4 ≤ 2500 * (θ ^ 2 + φ ^ 2) ^ 2 := by
      have hnn : 0 ≤ ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 := sq_nonneg _
      nlinarith
    have hsq_nn : 0 ≤ (θ ^ 2 + φ ^ 2) ^ 2 := sq_nonneg _
    linarith
  calc ∑ s ∈ steps, cos ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ)
      ≤ ∑ s ∈ steps, (1 - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 / 2 +
          ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 4 / 24) :=
        Finset.sum_le_sum fun s _ => cos_le_taylor4 _
    _ = (∑ s ∈ steps, (1 - ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 2 / 2)) +
        ∑ s ∈ steps, ((s.1 : ℝ) * θ + (s.2 : ℝ) * φ) ^ 4 / 24 := Finset.sum_add_distrib
    _ ≤ (20 - 170 * (θ ^ 2 + φ ^ 2)) + ∑ _s ∈ steps, 125 * (θ ^ 2 + φ ^ 2) ^ 2 := by
        rw [hsum1]; exact add_le_add le_rfl (Finset.sum_le_sum hquad)
    _ = (1 - 17 / 2 * (θ ^ 2 + φ ^ 2) + 125 * (θ ^ 2 + φ ^ 2) ^ 2) * 20 := by
        simp [steps_card]; ring

-- Step 5: 1D Gaussian scaling limit
private lemma gaussian_sq_limit {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (∫ θ in -δ..δ, exp (-A * (n : ℝ) * θ ^ 2)) ^ 2)
      atTop (𝓝 (π / A)) := by
  have hscale : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (∫ θ in -δ..δ, exp (-A * (n : ℝ) * θ ^ 2)) ^ 2 =
        (1 / A) * (∫ u in -(δ * sqrt (A * (n : ℝ)))..(δ * sqrt (A * (n : ℝ))),
          exp (-1 * u ^ 2)) ^ 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set c : ℝ := sqrt (A * (n : ℝ))
    have hc_pos : 0 < c := sqrt_pos.2 (mul_pos hA hn_pos)
    have hc_sq : c ^ 2 = A * (n : ℝ) := sq_sqrt (le_of_lt (mul_pos hA hn_pos))
    have hcomp : ∫ θ in -δ..δ, exp (-A * (n : ℝ) * θ ^ 2) =
        c⁻¹ * ∫ u in -(δ * c)..(δ * c), exp (-1 * u ^ 2) := by
      have hfun : (fun θ => exp (-A * (n : ℝ) * θ ^ 2)) =
          (fun θ => exp (-1 * (c * θ) ^ 2)) := by
        ext θ; congr 1; nlinarith [hc_sq]
      rw [hfun]
      have h1 := intervalIntegral.integral_comp_mul_left (fun u => exp (-1 * u ^ 2))
        (ne_of_gt hc_pos) (a := -δ) (b := δ)
      simp only [smul_eq_mul] at h1
      rw [h1]
      congr 2 <;> ring
    rw [hcomp, mul_pow, inv_pow, hc_sq]
    field_simp [ne_of_gt hA, ne_of_gt hn_pos]
  have hsqrt_top : Tendsto (fun n : ℕ => δ * sqrt (A * (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => A * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hA tendsto_natCast_atTop_atTop
    exact Tendsto.const_mul_atTop hδ (tendsto_sqrt_atTop.comp h1)
  have hneg_bot : Tendsto (fun n : ℕ => -(δ * sqrt (A * (n : ℝ)))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hsqrt_top
  have hint_lim : Tendsto
      (fun n : ℕ => ∫ u in -(δ * sqrt (A * (n : ℝ)))..(δ * sqrt (A * (n : ℝ))),
        exp (-1 * u ^ 2))
      atTop (𝓝 (sqrt π)) := by
    have h := MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)) hneg_bot hsqrt_top
    rwa [integral_gaussian (1 : ℝ), div_one] at h
  have hlim_rhs : Tendsto (fun n : ℕ =>
      (1 / A) * (∫ u in -(δ * sqrt (A * (n : ℝ)))..(δ * sqrt (A * (n : ℝ))),
        exp (-1 * u ^ 2)) ^ 2) atTop (𝓝 (π / A)) := by
    have h1 := (hint_lim.pow 2).const_mul (1 / A)
    have hval : (1 / A) * (sqrt π) ^ 2 = π / A := by
      rw [sq_sqrt (le_of_lt pi_pos)]; ring
    rwa [hval] at h1
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hscale n hn).symm

-- Step 6: Split iterated integral on [-π/2, π/2]^2 into main box [-δ, δ]^2 + tail
private lemma split_2d_integral {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hf_nn : ∀ θ φ, 0 ≤ f θ φ) {δ M : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < π / 2)
    (hM_nn : 0 ≤ M)
    (hfar : ∀ θ φ, θ ∈ Set.Icc (-(π / 2)) (π / 2) →
      φ ∈ Set.Icc (-(π / 2)) (π / 2) → (δ ≤ |θ| ∨ δ ≤ |φ|) → f θ φ ≤ M) :
    (∫ θ in -δ..δ, ∫ φ in -δ..δ, f θ φ) ≤
      (∫ θ in -(π / 2)..(π / 2), ∫ φ in -(π / 2)..(π / 2), f θ φ) ∧
    (∫ θ in -(π / 2)..(π / 2), ∫ φ in -(π / 2)..(π / 2), f θ φ) ≤
      (∫ θ in -δ..δ, ∫ φ in -δ..δ, f θ φ) + 2 * π ^ 2 * M := by
  set L := -(π / 2) with hL_def
  set R := π / 2 with hR_def
  have hL_le : L ≤ -δ := by linarith [hL_def]
  have hnegδ_le : -δ ≤ δ := by linarith
  have hδ_le_R : δ ≤ R := by linarith [hR_def]
  have hL_le_R : L ≤ R := by linarith [hL_def, hR_def, pi_pos]
  have hcont_phi : ∀ θ, Continuous (fun φ => f θ φ) := fun θ =>
    hf.comp (continuous_const.prodMk continuous_id)
  have hcont_outer : ∀ a b, Continuous (fun θ => ∫ φ in a..b, f θ φ) := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b
  -- Split outer integral into L..-δ, -δ..δ, δ..R
  have hsplit_out :
      (∫ θ in L..R, ∫ φ in L..R, f θ φ) =
        (∫ θ in L..(-δ), ∫ φ in L..R, f θ φ) +
        (∫ θ in -δ..δ, ∫ φ in L..R, f θ φ) +
        (∫ θ in δ..R, ∫ φ in L..R, f θ φ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        ((hcont_outer L R).intervalIntegrable _ _) ((hcont_outer L R).intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        ((hcont_outer L R).intervalIntegrable _ _) ((hcont_outer L R).intervalIntegrable _ _)]
  -- Split inner integral for θ ∈ [-δ, δ] into L..-δ, -δ..δ, δ..R
  have hsplit_in : ∀ θ,
      (∫ φ in L..R, f θ φ) =
        (∫ φ in L..(-δ), f θ φ) + (∫ φ in -δ..δ, f θ φ) + (∫ φ in δ..R, f θ φ) := by
    intro θ
    rw [intervalIntegral.integral_add_adjacent_intervals
        ((hcont_phi θ).intervalIntegrable _ _) ((hcont_phi θ).intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        ((hcont_phi θ).intervalIntegrable _ _) ((hcont_phi θ).intervalIntegrable _ _)]
  have hsplit_mid :
      (∫ θ in -δ..δ, ∫ φ in L..R, f θ φ) =
        (∫ θ in -δ..δ, ∫ φ in L..(-δ), f θ φ) +
        (∫ θ in -δ..δ, ∫ φ in -δ..δ, f θ φ) +
        (∫ θ in -δ..δ, ∫ φ in δ..R, f θ φ) := by
    simp_rw [hsplit_in]
    have hcont12 : Continuous (fun θ => (∫ φ in L..(-δ), f θ φ) + (∫ φ in -δ..δ, f θ φ)) :=
      (hcont_outer L (-δ)).add (hcont_outer (-δ) δ)
    rw [intervalIntegral.integral_add (hcont12.intervalIntegrable _ _)
          ((hcont_outer δ R).intervalIntegrable _ _),
      intervalIntegral.integral_add ((hcont_outer L (-δ)).intervalIntegrable _ _)
          ((hcont_outer (-δ) δ).intervalIntegrable _ _)]
  -- Nonnegativity of any sub-integral with a ≤ b, c ≤ d
  have hnn_2d : ∀ a b c d, a ≤ b → c ≤ d → 0 ≤ ∫ θ in a..b, ∫ φ in c..d, f θ φ := by
    intro a b c d hab hcd
    exact intervalIntegral.integral_nonneg hab fun θ _ =>
      intervalIntegral.integral_nonneg hcd fun φ _ => hf_nn θ φ
  -- Upper bound on any sub-integral where f ≤ M
  have hle_2d : ∀ a b c d, a ≤ b → c ≤ d →
      (∀ θ ∈ Set.Icc a b, ∀ φ ∈ Set.Icc c d, f θ φ ≤ M) →
      (∫ θ in a..b, ∫ φ in c..d, f θ φ) ≤ (b - a) * (d - c) * M := by
    intro a b c d hab hcd hbd
    calc ∫ θ in a..b, ∫ φ in c..d, f θ φ
        ≤ ∫ _θ in a..b, ((d - c) * M) := by
          refine intervalIntegral.integral_mono_on hab
            ((hcont_outer c d).intervalIntegrable _ _) intervalIntegrable_const fun θ hθ => ?_
          calc ∫ φ in c..d, f θ φ
              ≤ ∫ _φ in c..d, M :=
                intervalIntegral.integral_mono_on hcd
                  ((hcont_phi θ).intervalIntegrable _ _) intervalIntegrable_const (fun φ hφ => hbd θ hθ φ hφ)
            _ = (d - c) * M := by simp [smul_eq_mul]
      _ = (b - a) * (d - c) * M := by simp [smul_eq_mul]; ring
  constructor
  · have h1 := hnn_2d L (-δ) L R hL_le hL_le_R
    have h2 := hnn_2d δ R L R hδ_le_R hL_le_R
    have h3 := hnn_2d (-δ) δ L (-δ) hnegδ_le hL_le
    have h4 := hnn_2d (-δ) δ δ R hnegδ_le hδ_le_R
    linarith
  · have hb1 : (∫ θ in L..(-δ), ∫ φ in L..R, f θ φ) ≤ (-δ - L) * (R - L) * M :=
      hle_2d L (-δ) L R hL_le hL_le_R fun θ hθ φ hφ =>
        hfar θ φ ⟨hθ.1, by linarith [hθ.2]⟩ hφ (Or.inl (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]))
    have hb2 : (∫ θ in δ..R, ∫ φ in L..R, f θ φ) ≤ (R - δ) * (R - L) * M :=
      hle_2d δ R L R hδ_le_R hL_le_R fun θ hθ φ hφ =>
        hfar θ φ ⟨by linarith [hθ.1], hθ.2⟩ hφ (Or.inl (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]))
    have hb3 : (∫ θ in -δ..δ, ∫ φ in L..(-δ), f θ φ) ≤ (δ - (-δ)) * (-δ - L) * M :=
      hle_2d (-δ) δ L (-δ) hnegδ_le hL_le fun θ hθ φ hφ =>
        hfar θ φ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨hφ.1, by linarith [hφ.2]⟩
          (Or.inr (by rw [abs_of_nonpos (by linarith [hφ.2])]; linarith [hφ.2]))
    have hb4 : (∫ θ in -δ..δ, ∫ φ in δ..R, f θ φ) ≤ (δ - (-δ)) * (R - δ) * M :=
      hle_2d (-δ) δ δ R hnegδ_le hδ_le_R fun θ hθ φ hφ =>
        hfar θ φ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith [hφ.1], hφ.2⟩
          (Or.inr (by rw [abs_of_nonneg (by linarith [hφ.1])]; linarith [hφ.1]))
    have harea : (-δ - L) * (R - L) + (R - δ) * (R - L) + (δ - -δ) * (-δ - L) + (δ - -δ) * (R - δ) ≤
        2 * π ^ 2 := by
      have hpi : 0 < π := pi_pos
      dsimp only [L, R]
      nlinarith
    have hsum_le : ((-δ - L) * (R - L) + (R - δ) * (R - L) + (δ - -δ) * (-δ - L) + (δ - -δ) * (R - δ)) * M ≤
        2 * π ^ 2 * M := mul_le_mul_of_nonneg_right harea hM_nn
    linarith

private lemma tendsto_nat_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * r ^ (2 * n)) atTop (𝓝 0) := by
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (r := r ^ 2) 1 hr2_nn hr2_lt
  refine h1.congr fun n => ?_
  simp [pow_mul]

-- Main theorem
theorem main_proof :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (400 : ℝ) ^ n / (17 * π * n)) := by
  suffices hlim : Tendsto (fun n : ℕ => (n : ℝ) * ((a n : ℝ) / (400 : ℝ) ^ n))
      atTop (𝓝 (1 / (17 * π))) by
    rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
    refine ⟨fun n => (a n : ℝ) / ((400 : ℝ) ^ n / (17 * π * (n : ℝ))), ?_, ?_⟩
    · have h1 := hlim.const_mul (17 * π)
      have hval : 17 * π * (1 / (17 * π)) = 1 := by
        have hpi : π ≠ 0 := ne_of_gt pi_pos
        field_simp
      rw [hval] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hpi : π ≠ 0 := ne_of_gt pi_pos
      have h400 : (400 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hpi : π ≠ 0 := ne_of_gt pi_pos
      have h400 : (400 : ℝ) ^ n ≠ 0 := by positivity
      simp only [Pi.mul_apply]
      field_simp
  -- Prove n * a(n) / 400^n → 1 / (17 * π) via ε-squeeze
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose γ ∈ (0, 1/2] so that 1/((17-γ)π) - 1/(17π) < ε/2 and 1/(17π) - 1/((17+γ)π) < ε/2
  set γ : ℝ := min (1 / 2) (ε * (17 * π) * 4)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_small : γ ≤ ε * (17 * π) * 4 := min_le_right _ _
  have hA1 : 0 < 17 - γ := by linarith
  have hA2 : 0 < 17 + γ := by linarith
  have hhi_lt : 1 / ((17 - γ) * π) < 1 / (17 * π) + ε / 2 := by
    have hpi : 0 < π := pi_pos
    have hdiff : 1 / ((17 - γ) * π) - 1 / (17 * π) =
        γ / ((17 - γ) * (17 * π)) := by
      field_simp [ne_of_gt hA1, ne_of_gt hpi]; ring
    have h1 : γ / ((17 - γ) * (17 * π)) < γ / (16 * (17 * π)) := by
      exact div_lt_div_of_pos_left hγ_pos (by positivity) (by nlinarith)
    have h2 : γ / (16 * (17 * π)) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hlo_lt : 1 / (17 * π) - ε / 2 < 1 / ((17 + γ) * π) := by
    have hpi : 0 < π := pi_pos
    have hdiff : 1 / (17 * π) - 1 / ((17 + γ) * π) =
        γ / ((17 + γ) * (17 * π)) := by
      field_simp [ne_of_gt hA2, ne_of_gt hpi]; ring
    have h1 : γ / ((17 + γ) * (17 * π)) < γ / (16 * (17 * π)) := by
      exact div_lt_div_of_pos_left hγ_pos (by positivity) (by nlinarith)
    have h2 : γ / (16 * (17 * π)) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  -- Choose δ > 0 small enough for the local Gaussian sandwich
  set δ : ℝ := min (1 / 100) (sqrt (γ / 500))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sqrt_pos.2 (by positivity))
  have hδ_le_c : δ ≤ 1 / 100 := min_le_left _ _
  have hδ_lt_pi : δ < π / 2 := by linarith [pi_gt_three]
  have hδ_sq : δ ^ 2 ≤ γ / 500 := by
    have h1 : δ ≤ sqrt (γ / 500) := min_le_right _ _
    have h2 : δ ^ 2 ≤ (sqrt (γ / 500)) ^ 2 := by nlinarith
    rwa [sq_sqrt (by positivity)] at h2
  -- Local Gaussian sandwich on [-δ, δ]^2
  have hloc : ∀ θ φ, θ ∈ Set.Icc (-δ) δ → φ ∈ Set.Icc (-δ) δ →
      exp (-((17 + γ) / 2) * (θ ^ 2 + φ ^ 2)) ≤ P θ φ / 20 ∧
      P θ φ / 20 ≤ exp (-((17 - γ) / 2) * (θ ^ 2 + φ ^ 2)) := by
    intro θ φ hθ hφ
    set s : ℝ := θ ^ 2 + φ ^ 2
    have hs_nn : 0 ≤ s := by positivity
    have hs_le : s ≤ 2 * δ ^ 2 := by
      have hθ2 : θ ^ 2 ≤ δ ^ 2 := by nlinarith [hθ.1, hθ.2]
      have hφ2 : φ ^ 2 ≤ δ ^ 2 := by nlinarith [hφ.1, hφ.2]
      linarith
    constructor
    · have hu_nn : 0 ≤ ((17 + γ) / 2) * s := by positivity
      have hexp := exp_neg_le_taylor2 hu_nn
      have hcoeff : ((17 + γ) / 2) ^ 2 / 2 * s ≤ γ / 2 := by
        have h1 : ((17 + γ) / 2) ^ 2 / 2 ≤ 40 := by nlinarith
        nlinarith [hδ_sq]
      have hquad : 1 - ((17 + γ) / 2) * s + (((17 + γ) / 2) * s) ^ 2 / 2 ≤ 1 - (17 / 2) * s := by
        have hfact : (((17 + γ) / 2) * s) ^ 2 / 2 = (((17 + γ) / 2) ^ 2 / 2 * s) * s := by ring
        rw [hfact]
        nlinarith
      have hlow := P_div_20_lower θ φ
      have hneg : -((17 + γ) / 2) * s = -(((17 + γ) / 2) * s) := by ring
      rw [hneg]
      linarith
    · have hup := P_div_20_upper θ φ
      have hcoeff : 125 * s ≤ γ / 2 := by nlinarith [hδ_sq]
      have h1 : 1 - (17 / 2 : ℝ) * s + 125 * s ^ 2 ≤ 1 - ((17 - γ) / 2) * s := by nlinarith
      have h2 := add_one_le_exp (-((17 - γ) / 2) * s)
      linarith
  -- Off-origin exponential bound
  obtain ⟨r, hr0, hr1, hr_bd⟩ := exists_off_origin_bound hδ_pos hδ_lt_pi
  -- Limit of Gaussian squares and tail
  have hlim_hi := (gaussian_sq_limit hA1 hδ_pos).const_mul (1 / π ^ 2)
  have hlim_lo := (gaussian_sq_limit hA2 hδ_pos).const_mul (1 / π ^ 2)
  have hval_hi : (1 / π ^ 2) * (π / (17 - γ)) = 1 / ((17 - γ) * π) := by
    have hpi : π ≠ 0 := ne_of_gt pi_pos; field_simp
  have hval_lo : (1 / π ^ 2) * (π / (17 + γ)) = 1 / ((17 + γ) * π) := by
    have hpi : π ≠ 0 := ne_of_gt pi_pos; field_simp
  rw [hval_hi] at hlim_hi
  rw [hval_lo] at hlim_lo
  have hlim_tail : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * r ^ (2 * n))) atTop (𝓝 0) := by
    simpa using (tendsto_nat_mul_pow_zero hr0 hr1).const_mul 2
  have hlim_hi_tot := hlim_hi.add hlim_tail
  rw [add_zero] at hlim_hi_tot
  -- Extract N where both bounds are within ε/2 of their limits
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim_hi_tot (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim_lo (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- Apply split_2d_integral to f_n θ φ = (P θ φ / 20)^(2n)
  let f : ℝ → ℝ → ℝ := fun θ φ => (P θ φ / 20) ^ (2 * n)
  have hf_cont : Continuous (Function.uncurry f) := (continuous_P.div_const 20).pow (2 * n)
  have hf_nn : ∀ θ φ, 0 ≤ f θ φ := fun θ φ => by
    dsimp only [f]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  have hf_far : ∀ θ φ, θ ∈ Set.Icc (-(π / 2)) (π / 2) →
      φ ∈ Set.Icc (-(π / 2)) (π / 2) → (δ ≤ |θ| ∨ δ ≤ |φ|) → f θ φ ≤ r ^ (2 * n) := by
    intro θ φ hθ hφ hfar
    dsimp only [f]
    have h1 := hr_bd θ φ hθ hφ hfar
    have h2 : (P θ φ / 20) ^ (2 * n) = |P θ φ / 20| ^ (2 * n) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 (2 * n)
  obtain ⟨hlow_split, hhi_split⟩ := split_2d_integral hf_cont hf_nn hδ_pos hδ_lt_pi
    (pow_nonneg hr0 (2 * n)) hf_far
  -- Bound main box integral by factorized Gaussian squares
  have hbox_lo : (∫ θ in -δ..δ, exp (-(17 + γ) * (n : ℝ) * θ ^ 2)) ^ 2 ≤
      ∫ θ in -δ..δ, ∫ φ in -δ..δ, f θ φ := by
    have hfact : (∫ θ in -δ..δ, exp (-(17 + γ) * (n : ℝ) * θ ^ 2)) ^ 2 =
        ∫ θ in -δ..δ, ∫ φ in -δ..δ,
          exp (-(17 + γ) * (n : ℝ) * θ ^ 2) * exp (-(17 + γ) * (n : ℝ) * φ ^ 2) := by
      simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]
    rw [hfact]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ φ => exp (-(17 + γ) * (n : ℝ) * θ ^ 2) * exp (-(17 + γ) * (n : ℝ) * φ ^ 2))
        (by fun_prop) (-δ) δ).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont (-δ) δ).intervalIntegrable _ _)
      fun θ hθ => ?_
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      fun φ hφ => ?_
    have h1 := (hloc θ φ hθ hφ).1
    have hpow := pow_le_pow_left₀ (le_of_lt (exp_pos _)) h1 (2 * n)
    have hexp_eq : exp (-((17 + γ) / 2) * (θ ^ 2 + φ ^ 2)) ^ (2 * n) =
        exp (-(17 + γ) * (n : ℝ) * θ ^ 2) * exp (-(17 + γ) * (n : ℝ) * φ ^ 2) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1; push_cast; ring
    rw [← hexp_eq]
    exact hpow
  have hbox_hi : (∫ θ in -δ..δ, ∫ φ in -δ..δ, f θ φ) ≤
      (∫ θ in -δ..δ, exp (-(17 - γ) * (n : ℝ) * θ ^ 2)) ^ 2 := by
    have hfact : (∫ θ in -δ..δ, exp (-(17 - γ) * (n : ℝ) * θ ^ 2)) ^ 2 =
        ∫ θ in -δ..δ, ∫ φ in -δ..δ,
          exp (-(17 - γ) * (n : ℝ) * θ ^ 2) * exp (-(17 - γ) * (n : ℝ) * φ ^ 2) := by
      simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]
    rw [hfact]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont (-δ) δ).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ φ => exp (-(17 - γ) * (n : ℝ) * θ ^ 2) * exp (-(17 - γ) * (n : ℝ) * φ ^ 2))
        (by fun_prop) (-δ) δ).intervalIntegrable _ _)
      fun θ hθ => ?_
    refine intervalIntegral.integral_mono_on (by linarith)
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun φ hφ => ?_
    have h1 := (hloc θ φ hθ hφ).1
    have h2 := (hloc θ φ hθ hφ).2
    have hnn : 0 ≤ P θ φ / 20 := le_trans (le_of_lt (exp_pos _)) h1
    have hpow := pow_le_pow_left₀ hnn h2 (2 * n)
    have hexp_eq : exp (-((17 - γ) / 2) * (θ ^ 2 + φ ^ 2)) ^ (2 * n) =
        exp (-(17 - γ) * (n : ℝ) * θ ^ 2) * exp (-(17 - γ) * (n : ℝ) * φ ^ 2) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1; push_cast; ring
    rw [← hexp_eq]
    exact hpow
  -- Combine with a_div_400_eq and hN₁, hN₂
  have hpi2_pos : 0 < π ^ 2 := sq_pos_of_pos pi_pos
  have ha_eq : (n : ℝ) * ((a n : ℝ) / (400 : ℝ) ^ n) =
      (1 / π ^ 2) * ((n : ℝ) *
        ∫ θ in -(π / 2)..(π / 2), ∫ φ in -(π / 2)..(π / 2), f θ φ) := by
    rw [a_div_400_eq]; ring
  have hval_lo_le : (1 / π ^ 2) * ((n : ℝ) *
        (∫ θ in -δ..δ, exp (-(17 + γ) * (n : ℝ) * θ ^ 2)) ^ 2) ≤
      (n : ℝ) * ((a n : ℝ) / (400 : ℝ) ^ n) := by
    rw [ha_eq]
    have hcomb := le_trans hbox_lo hlow_split
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg n)) (by positivity)
  have hval_hi_le : (n : ℝ) * ((a n : ℝ) / (400 : ℝ) ^ n) ≤
      (1 / π ^ 2) * ((n : ℝ) *
        (∫ θ in -δ..δ, exp (-(17 - γ) * (n : ℝ) * θ ^ 2)) ^ 2) +
      2 * ((n : ℝ) * r ^ (2 * n)) := by
    rw [ha_eq]
    have hcomb : (∫ θ in -(π / 2)..(π / 2), ∫ φ in -(π / 2)..(π / 2), f θ φ) ≤
        (∫ θ in -δ..δ, exp (-(17 - γ) * (n : ℝ) * θ ^ 2)) ^ 2 +
          2 * π ^ 2 * r ^ (2 * n) := by linarith
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg n))
      (show 0 ≤ 1 / π ^ 2 by positivity)
    have hcancel : (1 / π ^ 2) * ((n : ℝ) * (2 * π ^ 2 * r ^ (2 * n))) =
        2 * ((n : ℝ) * r ^ (2 * n)) := by
      field_simp [ne_of_gt hpi2_pos]
    linarith
  have hd1 := hN₁ n hn1
  have hd2 := hN₂ n hn2
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.A329067Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329067.main :=
  OMA.A329067Proof.main_proof
