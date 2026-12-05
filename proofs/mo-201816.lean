import OMAStatements.S_mo_201816
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace OMA.P_mo_201816

open OMA.S_mo_201816

/-! ### Section 1: Elementary Real Power Inequalities and Convexity Helpers -/

private lemma rpow_midpoint_le {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ r ≤ (a ^ r + b ^ r) / 2 := by
  have h := (convexOn_rpow hr).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have h1 : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  have h2 : 1 / 2 * a ^ r + 1 / 2 * b ^ r = (a ^ r + b ^ r) / 2 := by ring
  rwa [h1, h2] at h

private lemma add_rpow_le_rpow_add {r u v : ℝ} (hr : 1 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ r + v ^ r ≤ (u + v) ^ r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow (ne_of_gt hr0)]
  · have hu_le : u / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hv_le : v / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hu_r : (u / (u + v)) ^ r ≤ u / (u + v) := by
      calc (u / (u + v)) ^ r ≤ (u / (u + v)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hu (le_of_lt hpos)) hu_le zero_le_one hr
        _ = u / (u + v) := Real.rpow_one _
    have hv_r : (v / (u + v)) ^ r ≤ v / (u + v) := by
      calc (v / (u + v)) ^ r ≤ (v / (u + v)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hv (le_of_lt hpos)) hv_le zero_le_one hr
        _ = v / (u + v) := Real.rpow_one _
    rw [Real.div_rpow hu (le_of_lt hpos)] at hu_r
    rw [Real.div_rpow hv (le_of_lt hpos)] at hv_r
    have hsum : u ^ r / (u + v) ^ r + v ^ r / (u + v) ^ r ≤ 1 := by
      calc u ^ r / (u + v) ^ r + v ^ r / (u + v) ^ r
          ≤ u / (u + v) + v / (u + v) := add_le_add hu_r hv_r
        _ = (u + v) / (u + v) := (add_div u v (u + v)).symm
        _ = 1 := div_self (ne_of_gt hpos)
    rw [← add_div, div_le_one (Real.rpow_pos_of_pos hpos r)] at hsum
    exact hsum

private lemma bernoulli_ge {u r : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) :
    1 + r * u ≤ (1 + u) ^ r := by
  let f : ℝ → ℝ := fun t => (1 + t) ^ r - (1 + r * t)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (r * ((1 + t) ^ (r - 1) - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 := h1.rpow_const (p := r) (Or.inl (ne_of_gt (by linarith [Set.mem_Ici.mp ht])))
    have h3 : HasDerivAt (fun x : ℝ => 1 + r * x) (r * 1) t :=
      ((hasDerivAt_id t).const_mul r).const_add 1
    exact (h2.sub h3).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t (interior_subset ht)).deriv]
      have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      have hge1 : 1 ≤ (1 + t) ^ (r - 1) := Real.one_le_rpow (by linarith) (by linarith)
      exact mul_nonneg (by linarith) (by linarith)
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at h0
  simp only [add_zero, Real.one_rpow, mul_zero, sub_self] at h0
  linarith

private lemma bernoulli_le_of_le_one {u r : ℝ} (hu : 0 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + u) ^ r ≤ 1 + r * u := by
  let f : ℝ → ℝ := fun t => (1 + r * t) - (1 + t) ^ r
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (r * (1 - (1 + t) ^ (r - 1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 := h1.rpow_const (p := r) (Or.inl (ne_of_gt (by linarith [Set.mem_Ici.mp ht])))
    have h3 : HasDerivAt (fun x : ℝ => 1 + r * x) (r * 1) t :=
      ((hasDerivAt_id t).const_mul r).const_add 1
    exact (h3.sub h2).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t (interior_subset ht)).deriv]
      have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      have hle1 : (1 + t) ^ (r - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      exact mul_nonneg hr0 (by linarith)
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at h0
  simp only [add_zero, Real.one_rpow, mul_zero, sub_self] at h0
  linarith

private lemma one_sub_rpow_ge {u q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hq : 1 ≤ q) :
    u / q ≤ 1 - (1 - u) ^ (1 / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let f : ℝ → ℝ := fun t => (1 - t / q) ^ q - (1 - t)
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (1 - (1 - t / q) ^ (q - 1)) t := by
    intro t ht
    have hbase_pos : 0 < 1 - t / q := by
      have : t / q < 1 := (div_lt_one hq0).mpr (lt_of_lt_of_le ht.2 hq)
      linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 - x / q) (-(1 / q)) t := by
      simpa using ((hasDerivAt_id t).div_const q).const_sub 1
    have h2 := h1.rpow_const (p := q) (Or.inl (ne_of_gt hbase_pos))
    have h3 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact (h2.sub h3).congr_deriv (by field_simp; ring)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuous_const.sub continuous_id).continuousOn
    refine ContinuousOn.rpow_const ?_ (fun t _ => Or.inr (le_of_lt hq0))
    exact (continuous_const.sub (continuous_id.div_const q)).continuousOn
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t ht).deriv]
      have hbase_nn : 0 ≤ 1 - t / q := by
        have : t / q ≤ 1 := (div_le_one hq0).mpr (le_trans (le_of_lt ht.2) hq)
        linarith
      have hbase_le : 1 - t / q ≤ 1 := by
        have : 0 ≤ t / q := div_nonneg (le_of_lt ht.1) (le_of_lt hq0)
        linarith
      have hpow_le : (1 - t / q) ^ (q - 1) ≤ 1 :=
        Real.rpow_le_one hbase_nn hbase_le (by linarith)
      linarith
  have h0 := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  dsimp only [f] at h0
  simp only [zero_div, sub_zero, Real.one_rpow, sub_self] at h0
  have hbase_nn : 0 ≤ 1 - u / q := by
    have : u / q ≤ 1 := (div_le_one hq0).mpr (le_trans hu1 hq)
    linarith
  have hpow : (1 - u) ^ (1 / q) ≤ 1 - u / q := by
    calc (1 - u) ^ (1 / q)
        ≤ ((1 - u / q) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      _ = (1 - u / q) ^ (q * (1 / q)) := (Real.rpow_mul hbase_nn q (1 / q)).symm
      _ = 1 - u / q := by rw [mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one]
  linarith

private lemma minkowski_two_vec {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ((∑ i ∈ s, a i) ^ r + (∑ i ∈ s, b i) ^ r) ^ (1 / r) ≤
      ∑ i ∈ s, (a i ^ r + b i ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have htwo : ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ y₁ → 0 ≤ x₂ → 0 ≤ y₂ →
      ((x₁ + x₂) ^ r + (y₁ + y₂) ^ r) ^ (1 / r) ≤
        (x₁ ^ r + y₁ ^ r) ^ (1 / r) + (x₂ ^ r + y₂ ^ r) ^ (1 / r) := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
    let f : Fin 2 → ℝ := fun k => if k = 0 then x₁ else y₁
    let g : Fin 2 → ℝ := fun k => if k = 0 then x₂ else y₂
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hLp := Real.Lp_add_le (s := Finset.univ) (f := f) (g := g) hr
    simp only [Fin.sum_univ_two, f, g, ↓reduceIte, h10,
      abs_of_nonneg (add_nonneg hx₁ hx₂), abs_of_nonneg (add_nonneg hy₁ hy₂),
      abs_of_nonneg hx₁, abs_of_nonneg hy₁, abs_of_nonneg hx₂, abs_of_nonneg hy₂] at hLp
    exact hLp
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty,
      Real.zero_rpow (ne_of_gt hr0), add_zero, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hr0))]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    have ha_i : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hb_i : 0 ≤ b i := hb i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, 0 ≤ b j := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    calc ((a i + ∑ j ∈ s, a j) ^ r + (b i + ∑ j ∈ s, b j) ^ r) ^ (1 / r)
        ≤ (a i ^ r + b i ^ r) ^ (1 / r) +
            ((∑ j ∈ s, a j) ^ r + (∑ j ∈ s, b j) ^ r) ^ (1 / r) :=
          htwo _ _ _ _ ha_i hb_i (Finset.sum_nonneg ha_s) (Finset.sum_nonneg hb_s)
      _ ≤ (a i ^ r + b i ^ r) ^ (1 / r) + ∑ j ∈ s, (a j ^ r + b j ^ r) ^ (1 / r) :=
          add_le_add le_rfl (ih ha_s hb_s)

/-! ### Section 2: Basic Properties of `lpNorm` and `mixedNorm` -/

private lemma lpNorm_nonneg {m : ℕ} (p : ℝ) (u : Fin m → ℝ) : 0 ≤ lpNorm p u := by
  unfold lpNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) p) _

private lemma mixedNorm_nonneg {m n : ℕ} (p₁ p₂ : ℝ) (X : Fin m → Fin n → ℝ) :
    0 ≤ mixedNorm p₁ p₂ X := by
  unfold mixedNorm
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₂) _

private lemma lpNorm_rpow {m : ℕ} {p : ℝ} (hp : 0 < p) (u : Fin m → ℝ) :
    (lpNorm p u) ^ p = ∑ i : Fin m, |u i| ^ p := by
  unfold lpNorm
  have hnn : 0 ≤ ∑ i : Fin m, |u i| ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) p
  rw [← Real.rpow_mul hnn, one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]

private lemma mixedNorm_rpow {m n : ℕ} {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (X : Fin m → Fin n → ℝ) :
    (mixedNorm p₁ p₂ X) ^ p₂ = ∑ j : Fin n, (lpNorm p₁ (fun i => X i j)) ^ p₂ := by
  unfold mixedNorm
  have hnn : 0 ≤ ∑ j : Fin n, (lpNorm p₁ (fun i => X i j)) ^ p₂ :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₂
  rw [← Real.rpow_mul hnn, one_div_mul_cancel (ne_of_gt hp₂), Real.rpow_one]

private lemma lpNorm_smul {m : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (u : Fin m → ℝ) :
    lpNorm p (fun i => c * u i) = |c| * lpNorm p u := by
  unfold lpNorm
  have hsum : (∑ i : Fin m, |c * u i| ^ p) = |c| ^ p * ∑ i : Fin m, |u i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (u i))]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel (ne_of_gt hp), Real.rpow_one]

private lemma mixedNorm_smul {m n : ℕ} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (c : ℝ) (X : Fin m → Fin n → ℝ) :
    mixedNorm p₁ p₂ (fun i j => c * X i j) = |c| * mixedNorm p₁ p₂ X := by
  unfold mixedNorm
  have hsum : (∑ j : Fin n, (lpNorm p₁ (fun i => c * X i j)) ^ p₂) =
      |c| ^ p₂ * ∑ j : Fin n, (lpNorm p₁ (fun i => X i j)) ^ p₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lpNorm_smul hp₁ c (fun i => X i j),
      Real.mul_rpow (abs_nonneg c) (lpNorm_nonneg p₁ _)]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p₂)
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₂),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel (ne_of_gt hp₂), Real.rpow_one]

private lemma lpNorm_add_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (u v : Fin m → ℝ) :
    lpNorm p (fun i => u i + v i) ≤ lpNorm p u + lpNorm p v :=
  Real.Lp_add_le (s := Finset.univ) (f := u) (g := v) hp

private lemma mixedNorm_add_le {m n : ℕ} {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (X Y : Fin m → Fin n → ℝ) :
    mixedNorm p₁ p₂ (fun i j => X i j + Y i j) ≤ mixedNorm p₁ p₂ X + mixedNorm p₁ p₂ Y := by
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le zero_lt_one hp₂
  unfold mixedNorm
  have hstep :
      (∑ j : Fin n, (lpNorm p₁ (fun i => X i j + Y i j)) ^ p₂) ^ (1 / p₂) ≤
        (∑ j : Fin n, |lpNorm p₁ (fun i => X i j) + lpNorm p₁ (fun i => Y i j)| ^ p₂) ^ (1 / p₂) := by
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₂)
      (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    rw [abs_of_nonneg (add_nonneg (lpNorm_nonneg p₁ _) (lpNorm_nonneg p₁ _))]
    exact Real.rpow_le_rpow (lpNorm_nonneg p₁ _) (lpNorm_add_le hp₁ _ _) (le_of_lt hp₂0)
  have hmink := Real.Lp_add_le (s := Finset.univ)
    (f := fun j => lpNorm p₁ (fun i => X i j)) (g := fun j => lpNorm p₁ (fun i => Y i j)) hp₂
  simp only [abs_of_nonneg (lpNorm_nonneg p₁ _)] at hmink
  exact le_trans hstep hmink

private lemma mixedNorm_midpoint_le {m n : ℕ} {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (X Y : Fin m → Fin n → ℝ) :
    mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ≤
      (mixedNorm p₁ p₂ X + mixedNorm p₁ p₂ Y) / 2 := by
  have hp₁0 : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le zero_lt_one hp₂
  have hrewrite : (fun i j => (X i j + Y i j) / 2) = fun i j => (1 / 2 : ℝ) * (X i j + Y i j) := by
    ext i j; ring
  rw [hrewrite, mixedNorm_smul hp₁0 hp₂0 (1 / 2 : ℝ), abs_of_nonneg (by norm_num)]
  have hadd := mixedNorm_add_le hp₁ hp₂ X Y
  linarith

private lemma lpNorm_zero {m : ℕ} {p : ℝ} (hp : 0 < p) :
    lpNorm p (fun _ : Fin m => (0 : ℝ)) = 0 := by
  unfold lpNorm
  have hsum : (∑ _i : Fin m, |(0 : ℝ)| ^ p) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [abs_zero, Real.zero_rpow (ne_of_gt hp)]
  rw [hsum, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hp))]

/-! ### Section 3: Scalar `g_p(t)` Bounds (Steps A and A') -/

private noncomputable def gp (p t : ℝ) : ℝ :=
  ((1 + t) ^ p + (1 - t) ^ p) / 2

private lemma gp_hasDerivAt {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (gp p) ((p / 2) * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) t := by
  have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h1 := hadd.rpow_const (p := p) (Or.inl (ne_of_gt (by linarith)))
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 := hsub.rpow_const (p := p) (Or.inl (ne_of_gt (by linarith)))
  exact ((h1.add h2).div_const 2).congr_deriv (by ring)

private lemma gp_deriv_hasDerivAt {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => (p / 2) * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1)))
      ((p * (p - 1) / 2) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2))) t := by
  have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h1 := hadd.rpow_const (p := p - 1) (Or.inl (ne_of_gt (by linarith)))
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 := hsub.rpow_const (p := p - 1) (Or.inl (ne_of_gt (by linarith)))
  have h3 := (h1.sub h2).const_mul (p / 2)
  have hexp : p - 1 - 1 = p - 2 := by ring
  rw [hexp] at h3
  exact h3.congr_deriv (by ring)

private lemma gp_continuousOn {p : ℝ} (hp : 0 < p) :
    ContinuousOn (gp p) (Set.Icc 0 1) := by
  refine (ContinuousOn.add ?_ ?_).div_const 2
  · exact (continuous_const.add continuous_id).continuousOn.rpow_const (fun _ _ => Or.inr (le_of_lt hp))
  · exact (continuous_const.sub continuous_id).continuousOn.rpow_const (fun _ _ => Or.inr (le_of_lt hp))

/-- Step A: For all `p > 1` and `t ∈ [0, 1]`, `g_p(t) ≥ 1 + p(p - 1)/4 * t^2`. -/
private lemma gp_ge_quad {p t : ℝ} (hp : 1 < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + p * (p - 1) / 4 * t ^ 2 ≤ gp p t := by
  let h : ℝ → ℝ := fun x => gp p x - (1 + p * (p - 1) / 4 * x ^ 2)
  let h' : ℝ → ℝ := fun x =>
    (p / 2) * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1)) - (p * (p - 1) / 2) * x
  have hh_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x hx
    have h1 := gp_hasDerivAt (p := p) hx.1 hx.2
    have h2 : HasDerivAt (fun y : ℝ => 1 + p * (p - 1) / 4 * y ^ 2)
        (p * (p - 1) / 4 * ((2 : ℕ) * x ^ (2 - 1))) x :=
      ((hasDerivAt_pow 2 x).const_mul _).const_add 1
    exact (h1.sub h2).congr_deriv (by
      simp only [h', Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      ring)
  have hh'_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h' ((p * (p - 1) / 2) * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2) - 1)) x := by
    intro x hx
    have h1 := gp_deriv_hasDerivAt (p := p) hx.1 hx.2
    have h2 : HasDerivAt (fun y : ℝ => (p * (p - 1) / 2) * y) (p * (p - 1) / 2 * 1) x :=
      (hasDerivAt_id x).const_mul _
    exact (h1.sub h2).congr_deriv (by ring)
  have hh'_mono : MonotoneOn h' (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hh'_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hh'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
      rw [(hh'_deriv x hx').deriv]
      refine mul_nonneg (by nlinarith) ?_
      by_cases hp2 : 2 ≤ p
      · have h1 : 1 ≤ (1 + x) ^ (p - 2) := Real.one_le_rpow (by linarith [hx'.1]) (by linarith)
        have h2 : 0 ≤ (1 - x) ^ (p - 2) := Real.rpow_nonneg (by linarith [hx'.2]) _
        linarith
      · push Not at hp2
        have h1 : 0 ≤ (1 + x) ^ (p - 2) := Real.rpow_nonneg (by linarith [hx'.1]) _
        have h2 : 1 ≤ (1 - x) ^ (p - 2) := by
          have := Real.rpow_le_rpow_of_nonpos (by linarith [hx'.2] : 0 < 1 - x)
            (by linarith [hx'.1] : 1 - x ≤ 1) (by linarith : p - 2 ≤ 0)
          simpa using this
        linarith
  have hh'_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ h' x := by
    intro x hx
    have h0 := hh'_mono ⟨le_rfl, zero_lt_one⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt hx.1)
    have hz : h' 0 = 0 := by simp [h']
    linarith
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (gp_continuousOn (by linarith)).sub
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
  have hh_mono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hh_cont ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (hh_deriv x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hh_deriv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      exact hh'_nonneg x hx
  have hres := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  have hz : h 0 = 0 := by simp [h, gp]
  dsimp only [h] at hres
  linarith

/-- Generic 2nd-derivative upper bound on `g_p(t) - 1` on `[0, b]` (`b ≤ 1`). -/
private lemma gp_le_quad_of_second_deriv_le {p b M t : ℝ} (hp : 1 < p)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hM : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      (p * (p - 1) / 2) * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2)) ≤ M)
    (ht0 : 0 ≤ t) (htb : t ≤ b) :
    gp p t ≤ 1 + (M / 2) * t ^ 2 := by
  let h : ℝ → ℝ := fun x => (1 + (M / 2) * x ^ 2) - gp p x
  let h' : ℝ → ℝ := fun x =>
    M * x - (p / 2) * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1))
  have hh_deriv : ∀ x ∈ Set.Ico (0 : ℝ) b, HasDerivAt h (h' x) x := by
    intro x hx
    have h1 := gp_hasDerivAt (p := p) hx.1 (lt_of_lt_of_le hx.2 hb1)
    have h2 : HasDerivAt (fun y : ℝ => 1 + (M / 2) * y ^ 2)
        ((M / 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
      ((hasDerivAt_pow 2 x).const_mul _).const_add 1
    exact (h2.sub h1).congr_deriv (by
      simp only [h', Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      ring)
  have hh'_deriv : ∀ x ∈ Set.Ico (0 : ℝ) b,
      HasDerivAt h' (M - (p * (p - 1) / 2) * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2))) x := by
    intro x hx
    have h1 := gp_deriv_hasDerivAt (p := p) hx.1 (lt_of_lt_of_le hx.2 hb1)
    have h2 : HasDerivAt (fun y : ℝ => M * y) (M * 1) x := (hasDerivAt_id x).const_mul M
    exact (h2.sub h1).congr_deriv (by ring)
  have hh'_mono : MonotoneOn h' (Set.Ico 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 b) ?_ ?_ ?_
    · exact fun x hx => (hh'_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hh'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hh'_deriv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      linarith [hM x hx]
  have hh'_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 ≤ h' x := by
    intro x hx
    have h0 := hh'_mono ⟨le_rfl, hb0⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt hx.1)
    have hz : h' 0 = 0 := by simp [h']
    linarith
  have hh_cont : ContinuousOn h (Set.Icc 0 b) :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn.sub
      ((gp_continuousOn (by linarith)).mono (Set.Icc_subset_Icc_right hb1))
  have hh_mono : MonotoneOn h (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hh_cont ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (hh_deriv x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hh_deriv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      exact hh'_nonneg x hx
  have hres := hh_mono ⟨le_rfl, le_of_lt hb0⟩ ⟨ht0, htb⟩ ht0
  have hz : h 0 = 0 := by simp [h, gp]
  dsimp only [h] at hres
  linarith

private lemma gp_le_quad_ge_two {q t : ℝ} (hq : 2 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gp q t ≤ 1 + (q * (q - 1) * (2 : ℝ) ^ (q - 2) / 2) * t ^ 2 := by
  refine gp_le_quad_of_second_deriv_le (by linarith) zero_lt_one le_rfl ?_ ht0 ht1
  intro x hx
  have h1 : (1 + x) ^ (q - 2) ≤ (2 : ℝ) ^ (q - 2) :=
    Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)
  have h2 : (1 - x) ^ (q - 2) ≤ (2 : ℝ) ^ (q - 2) :=
    Real.rpow_le_rpow (by linarith [hx.2]) (by linarith [hx.1]) (by linarith)
  have hsum : (1 + x) ^ (q - 2) + (1 - x) ^ (q - 2) ≤ 2 * (2 : ℝ) ^ (q - 2) := by linarith
  have hc : 0 ≤ q * (q - 1) / 2 := by nlinarith
  calc (q * (q - 1) / 2) * ((1 + x) ^ (q - 2) + (1 - x) ^ (q - 2))
      ≤ (q * (q - 1) / 2) * (2 * (2 : ℝ) ^ (q - 2)) := mul_le_mul_of_nonneg_left hsum hc
    _ = q * (q - 1) * (2 : ℝ) ^ (q - 2) := by ring

private lemma gp_le_quad_half {p t : ℝ} (hp : 1 < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    gp p t ≤ 1 + (p * (p - 1) * (2 : ℝ) ^ p / 2) * t ^ 2 := by
  refine gp_le_quad_of_second_deriv_le hp (by norm_num) (by norm_num) ?_ ht0 ht1
  intro x hx
  have hsum : (1 + x) ^ (p - 2) + (1 - x) ^ (p - 2) ≤ 2 * (2 : ℝ) ^ p := by
    by_cases hp2 : 2 ≤ p
    · have h1 : (1 + x) ^ (p - 2) ≤ (2 : ℝ) ^ p :=
        le_trans (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by linarith))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have h2 : (1 - x) ^ (p - 2) ≤ (2 : ℝ) ^ p :=
        le_trans (Real.rpow_le_rpow (by linarith [hx.2]) (by linarith [hx.1]) (by linarith))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      linarith
    · push Not at hp2
      have h1 : (1 + x) ^ (p - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by linarith)
      have h2 : (1 - x) ^ (p - 2) ≤ 2 := by
        calc (1 - x) ^ (p - 2)
            ≤ (1 / 2 : ℝ) ^ (p - 2) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.2]) (by linarith)
          _ = (2 : ℝ) ^ (2 - p) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hp)
      linarith
  have hc : 0 ≤ p * (p - 1) / 2 := by nlinarith
  calc (p * (p - 1) / 2) * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2))
      ≤ (p * (p - 1) / 2) * (2 * (2 : ℝ) ^ p) := mul_le_mul_of_nonneg_left hsum hc
    _ = p * (p - 1) * (2 : ℝ) ^ p := by ring

/-! ### Section 4: Step B — Inner `ℓ_{p₁}` Uniform `q₁`-Convexity -/

private lemma scalar_clarkson_ge_two {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |(a + b) / 2| ^ p + |(a - b) / 2| ^ p ≤ (|a| ^ p + |b| ^ p) / 2 := by
  have hr : 1 ≤ p / 2 := by linarith
  set u := ((a + b) / 2) ^ 2
  set v := ((a - b) / 2) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hv : 0 ≤ v := sq_nonneg _
  have h1 : |(a + b) / 2| ^ p = u ^ (p / 2) := by
    rw [show u = |(a + b) / 2| ^ (2 : ℝ) by norm_cast; exact (sq_abs _).symm,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have h2 : |(a - b) / 2| ^ p = v ^ (p / 2) := by
    rw [show v = |(a - b) / 2| ^ (2 : ℝ) by norm_cast; exact (sq_abs _).symm,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have ha : |a| ^ p = (a ^ 2) ^ (p / 2) := by
    rw [show a ^ 2 = |a| ^ (2 : ℝ) by norm_cast; exact (sq_abs _).symm,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have hb : |b| ^ p = (b ^ 2) ^ (p / 2) := by
    rw [show b ^ 2 = |b| ^ (2 : ℝ) by norm_cast; exact (sq_abs _).symm,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have huv : u + v = (a ^ 2 + b ^ 2) / 2 := by dsimp only [u, v]; ring
  rw [h1, h2, ha, hb]
  calc u ^ (p / 2) + v ^ (p / 2)
      ≤ (u + v) ^ (p / 2) := add_rpow_le_rpow_add hr hu hv
    _ = ((a ^ 2 + b ^ 2) / 2) ^ (p / 2) := by rw [huv]
    _ ≤ ((a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2)) / 2 :=
        rpow_midpoint_le hr (sq_nonneg a) (sq_nonneg b)

private lemma scalar_clarkson_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (a b : ℝ) :
    (((a + b) / 2) ^ 2 + ((p - 1) / 4) * ((a - b) / 2) ^ 2) ^ (p / 2) ≤
      (|a| ^ p + |b| ^ p) / 2 := by
  set c₁ := (p - 1) / 4
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt : c₁ < 1 / 4 := by dsimp only [c₁]; linarith
  set x := (a + b) / 2
  set y := (a - b) / 2
  set u := |x|
  set v := |y|
  have hu : 0 ≤ u := abs_nonneg x
  have hv : 0 ≤ v := abs_nonneg y
  have hab : |a| ^ p + |b| ^ p = (u + v) ^ p + |u - v| ^ p := by
    have ha_eq : a = x + y := by dsimp only [x, y]; ring
    have hb_eq : b = x - y := by dsimp only [x, y]; ring
    rw [ha_eq, hb_eq]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · have h1 : |x + y| = u + v := by
        dsimp only [u, v]; rw [abs_of_nonneg (by linarith), abs_of_nonneg hx, abs_of_nonneg hy]
      have h2 : |x - y| = |u - v| := by
        dsimp only [u, v]; rw [abs_of_nonneg hx, abs_of_nonneg hy]
      rw [h1, h2]
    · have h1 : |x - y| = u + v := by
        dsimp only [u, v]; rw [abs_of_nonneg (by linarith), abs_of_nonneg hx, abs_of_nonpos hy]; ring
      have h2 : |x + y| = |u - v| := by
        dsimp only [u, v]; rw [abs_of_nonneg hx, abs_of_nonpos hy]; congr 1; ring
      rw [h1, h2, add_comm]
    · have h1 : |x - y| = u + v := by
        dsimp only [u, v]; rw [abs_of_nonpos (by linarith), abs_of_nonpos hx, abs_of_nonneg hy]; ring
      have h2 : |x + y| = |u - v| := by
        dsimp only [u, v]; rw [abs_of_nonpos hx, abs_of_nonneg hy, ← abs_neg (x + y)]; congr 1; ring
      rw [h1, h2, add_comm]
    · have h1 : |x + y| = u + v := by
        dsimp only [u, v]; rw [abs_of_nonpos (by linarith), abs_of_nonpos hx, abs_of_nonpos hy]; ring
      have h2 : |x - y| = |u - v| := by
        dsimp only [u, v]; rw [abs_of_nonpos hx, abs_of_nonpos hy, ← abs_neg (x - y)]; congr 1; ring
      rw [h1, h2]
  have hx2 : x ^ 2 = u ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = v ^ 2 := (sq_abs y).symm
  change (x ^ 2 + c₁ * y ^ 2) ^ (p / 2) ≤ (|a| ^ p + |b| ^ p) / 2
  rw [hx2, hy2, hab]
  by_cases huv : v ≤ u
  · rcases eq_or_lt_of_le hu with hu0 | hu_pos
    · have hv0 : v = 0 := le_antisymm (by linarith) hv
      rw [← hu0, hv0]
      simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p / 2 ≠ 0)]
    · set t := v / u
      have ht0 : 0 ≤ t := div_nonneg hv (le_of_lt hu_pos)
      have ht1 : t ≤ 1 := (div_le_one hu_pos).mpr huv
      have hlhs : (u ^ 2 + c₁ * v ^ 2) ^ (p / 2) = u ^ p * (1 + c₁ * t ^ 2) ^ (p / 2) := by
        have hfac : u ^ 2 + c₁ * v ^ 2 = u ^ 2 * (1 + c₁ * t ^ 2) := by
          dsimp only [t]; field_simp
        rw [hfac, Real.mul_rpow (sq_nonneg u) (by positivity),
          show u ^ 2 = u ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hu]
        congr 2; ring
      have hrhs : ((u + v) ^ p + |u - v| ^ p) / 2 = u ^ p * gp p t := by
        have h1 : u + v = u * (1 + t) := by dsimp only [t]; field_simp
        have h2 : |u - v| = u * (1 - t) := by
          rw [abs_of_nonneg (by linarith)]; dsimp only [t]; field_simp
        rw [h1, h2, Real.mul_rpow hu (by linarith), Real.mul_rpow hu (by linarith)]
        dsimp only [gp]; ring
      rw [hlhs, hrhs]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu p)
      calc (1 + c₁ * t ^ 2) ^ (p / 2)
          ≤ 1 + (p / 2) * (c₁ * t ^ 2) :=
            bernoulli_le_of_le_one (by positivity) (by linarith) (by linarith)
        _ ≤ 1 + p * (p - 1) / 4 * t ^ 2 := by
            have hc1_eq : c₁ = (p - 1) / 4 := rfl
            have hnn : 0 ≤ p * (p - 1) * t ^ 2 :=
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg t)
            rw [hc1_eq]
            linarith
        _ ≤ gp p t := gp_ge_quad hp1 ht0 ht1
  · push Not at huv
    have hv_pos : 0 < v := lt_of_le_of_lt hu huv
    set s := u / v
    have hs0 : 0 ≤ s := div_nonneg hu (le_of_lt hv_pos)
    have hs1 : s ≤ 1 := (div_le_one hv_pos).mpr (le_of_lt huv)
    have hlhs : (u ^ 2 + c₁ * v ^ 2) ^ (p / 2) = v ^ p * (s ^ 2 + c₁) ^ (p / 2) := by
      have hfac : u ^ 2 + c₁ * v ^ 2 = v ^ 2 * (s ^ 2 + c₁) := by
        dsimp only [s]; field_simp
      rw [hfac, Real.mul_rpow (sq_nonneg v) (by positivity),
        show v ^ 2 = v ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hv]
      congr 2; ring
    have hrhs : ((u + v) ^ p + |u - v| ^ p) / 2 = v ^ p * gp p s := by
      have h1 : u + v = v * (1 + s) := by dsimp only [s]; field_simp; ring
      have h2 : |u - v| = v * (1 - s) := by
        rw [abs_of_nonpos (by linarith)]; dsimp only [s]; field_simp; ring
      rw [h1, h2, Real.mul_rpow hv (by linarith), Real.mul_rpow hv (by linarith)]
      dsimp only [gp]; ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hv p)
    by_cases hle1 : s ^ 2 + c₁ ≤ 1
    · calc (s ^ 2 + c₁) ^ (p / 2)
          ≤ 1 := Real.rpow_le_one (by positivity) hle1 (by linarith)
        _ ≤ 1 + p * (p - 1) / 4 * s ^ 2 := by
            have hnn : 0 ≤ p * (p - 1) * s ^ 2 :=
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg s)
            linarith
        _ ≤ gp p s := gp_ge_quad hp1 hs0 hs1
    · push Not at hle1
      have hs2_ge : 1 / 2 ≤ s ^ 2 := by linarith
      have hs2_le : s ^ 2 ≤ 1 := by nlinarith
      calc (s ^ 2 + c₁) ^ (p / 2)
          = (1 + (s ^ 2 + c₁ - 1)) ^ (p / 2) := by ring_nf
        _ ≤ 1 + (p / 2) * (s ^ 2 + c₁ - 1) :=
            bernoulli_le_of_le_one (by linarith) (by linarith) (by linarith)
        _ ≤ 1 + (p / 2) * c₁ := by nlinarith
        _ ≤ 1 + p * (p - 1) / 4 * s ^ 2 := by
            have hc1_eq : c₁ = (p - 1) / 4 := rfl
            have hpp : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
            rw [hc1_eq]
            nlinarith
        _ ≤ gp p s := gp_ge_quad hp1 hs0 hs1

/-- Step B: Uniform `q₁`-convexity of `ℓ_{p₁}` with `q₁ = max 2 p₁`. -/
private lemma lpNorm_uniform_convex {p₁ : ℝ} (hp₁ : 1 < p₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (m : ℕ) (u v : Fin m → ℝ),
      lpNorm p₁ (fun i => (u i + v i) / 2) ^ (max 2 p₁) +
        c₁ * lpNorm p₁ (fun i => (u i - v i) / 2) ^ (max 2 p₁) ≤
        (lpNorm p₁ u ^ (max 2 p₁) + lpNorm p₁ v ^ (max 2 p₁)) / 2 := by
  have hp₁0 : 0 < p₁ := lt_trans zero_lt_one hp₁
  by_cases hp2 : 2 ≤ p₁
  · refine ⟨1, zero_lt_one, fun m u v => ?_⟩
    rw [max_eq_right hp2, one_mul, lpNorm_rpow hp₁0, lpNorm_rpow hp₁0,
      lpNorm_rpow hp₁0, lpNorm_rpow hp₁0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => scalar_clarkson_ge_two hp2 (u i) (v i)
  · push Not at hp2
    set c₁ := (p₁ - 1) / 4
    have hc₁ : 0 < c₁ := by dsimp only [c₁]; linarith
    refine ⟨c₁, hc₁, fun m u v => ?_⟩
    rw [max_eq_left (le_of_lt hp2)]
    set r := 2 / p₁
    have hr : 1 ≤ r := (one_le_div hp₁0).mpr (le_of_lt hp2)
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let a : Fin m → ℝ := fun i => |(u i + v i) / 2| ^ p₁
    let b : Fin m → ℝ := fun i => (Real.sqrt c₁ * |(u i - v i) / 2|) ^ p₁
    have ha : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ a i := fun i _ =>
      Real.rpow_nonneg (abs_nonneg _) p₁
    have hb : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ b i := fun i _ =>
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) p₁
    have hmink := minkowski_two_vec Finset.univ hr a b ha hb
    have hterm : ∀ i : Fin m,
        (a i ^ r + b i ^ r) ^ (1 / r) ≤ (|u i| ^ p₁ + |v i| ^ p₁) / 2 := by
      intro i
      have hai : a i ^ r = ((u i + v i) / 2) ^ 2 := by
        dsimp only [a, r]
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ 2 (ne_of_gt hp₁0)]
        norm_cast; exact sq_abs _
      have hbi : b i ^ r = c₁ * ((u i - v i) / 2) ^ 2 := by
        dsimp only [b, r]
        rw [← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
          mul_div_cancel₀ 2 (ne_of_gt hp₁0)]
        norm_cast
        rw [mul_pow, Real.sq_sqrt (le_of_lt hc₁), sq_abs]
      have hinv : 1 / r = p₁ / 2 := by dsimp only [r]; field_simp
      rw [hai, hbi, hinv]
      exact scalar_clarkson_lt_two hp₁ hp2 (u i) (v i)
    have hsum_le :
        ((∑ i : Fin m, a i) ^ r + (∑ i : Fin m, b i) ^ r) ^ (1 / r) ≤
          (lpNorm p₁ u ^ p₁ + lpNorm p₁ v ^ p₁) / 2 := by
      calc ((∑ i : Fin m, a i) ^ r + (∑ i : Fin m, b i) ^ r) ^ (1 / r)
          ≤ ∑ i : Fin m, (a i ^ r + b i ^ r) ^ (1 / r) := hmink
        _ ≤ ∑ i : Fin m, (|u i| ^ p₁ + |v i| ^ p₁) / 2 :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (lpNorm p₁ u ^ p₁ + lpNorm p₁ v ^ p₁) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, lpNorm_rpow hp₁0, lpNorm_rpow hp₁0]
    have hpow_le := Real.rpow_le_rpow
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg ha) r)
        (Real.rpow_nonneg (Finset.sum_nonneg hb) r)) _)
      hsum_le (le_of_lt hr0)
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg ha) r)
      (Real.rpow_nonneg (Finset.sum_nonneg hb) r)),
      one_div_mul_cancel (ne_of_gt hr0), Real.rpow_one] at hpow_le
    have hA : (∑ i : Fin m, a i) ^ r = lpNorm p₁ (fun i => (u i + v i) / 2) ^ (2 : ℝ) := by
      rw [show (∑ i : Fin m, a i) = lpNorm p₁ (fun i => (u i + v i) / 2) ^ p₁ from
        (lpNorm_rpow hp₁0 _).symm,
        ← Real.rpow_mul (lpNorm_nonneg p₁ _)]
      congr 1; dsimp only [r]; field_simp
    have hB : (∑ i : Fin m, b i) ^ r = c₁ * lpNorm p₁ (fun i => (u i - v i) / 2) ^ (2 : ℝ) := by
      have hbeq : ∑ i : Fin m, b i = (Real.sqrt c₁) ^ p₁ * lpNorm p₁ (fun i => (u i - v i) / 2) ^ p₁ := by
        rw [lpNorm_rpow hp₁0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b]
        exact Real.mul_rpow (Real.sqrt_nonneg c₁) (abs_nonneg _)
      rw [hbeq, Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg c₁) p₁)
        (Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₁),
        ← Real.rpow_mul (Real.sqrt_nonneg c₁), ← Real.rpow_mul (lpNorm_nonneg p₁ _)]
      have hexp : p₁ * r = 2 := by dsimp only [r]; field_simp
      rw [hexp]
      have hsqc : (Real.sqrt c₁) ^ (2 : ℝ) = c₁ := by
        norm_cast; exact Real.sq_sqrt (le_of_lt hc₁)
      rw [hsqc]
    have hU : (lpNorm p₁ u ^ p₁) ^ r = lpNorm p₁ u ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (lpNorm_nonneg p₁ _)]
      congr 1; dsimp only [r]; field_simp
    have hV : (lpNorm p₁ v ^ p₁) ^ r = lpNorm p₁ v ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (lpNorm_nonneg p₁ _)]
      congr 1; dsimp only [r]; field_simp
    calc lpNorm p₁ (fun i => (u i + v i) / 2) ^ (2 : ℝ) +
          c₁ * lpNorm p₁ (fun i => (u i - v i) / 2) ^ (2 : ℝ)
        = (∑ i : Fin m, a i) ^ r + (∑ i : Fin m, b i) ^ r := by rw [hA, hB]
      _ ≤ ((lpNorm p₁ u ^ p₁ + lpNorm p₁ v ^ p₁) / 2) ^ r := hpow_le
      _ ≤ ((lpNorm p₁ u ^ p₁) ^ r + (lpNorm p₁ v ^ p₁) ^ r) / 2 :=
          rpow_midpoint_le hr (Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₁)
            (Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₁)
      _ = (lpNorm p₁ u ^ (2 : ℝ) + lpNorm p₁ v ^ (2 : ℝ)) / 2 := by rw [hU, hV]

/-! ### Section 5: Steps C & D — Upgrade to `q = max 2 (max p₁ p₂)` and Lift to `ℓ_{p₁, p₂}` -/

/-- Step D scalar inequality for `1 < p₂ < q` and `q ≥ 2`. -/
private lemma stepD_scalar {p₂ q : ℝ} (hp₂ : 1 < p₂) (hq2 : 2 ≤ q) (hp₂q : p₂ < q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let θ := (p₂ - 1) / ((q - 1) * (2 : ℝ) ^ (q - 1))
    (1 - θ) * ((x + y) / 2) ^ q + θ * ((x ^ q + y ^ q) / 2) ≤
      ((x ^ p₂ + y ^ p₂) / 2) ^ (q / p₂) := by
  intro θ
  have hq0 : 0 < q := by linarith
  have hp₂0 : 0 < p₂ := by linarith
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    exact div_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _))
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow (ne_of_gt hq0), Real.zero_rpow (ne_of_gt hp₂0),
      Real.zero_rpow (ne_of_gt (div_pos hq0 hp₂0))]
  · set m := (x + y) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    set t := |x - y| / (x + y)
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) (le_of_lt hpos)
    have ht1 : t ≤ 1 := by
      rw [div_le_one hpos, abs_le]
      constructor <;> linarith
    have hxy_pow : ∀ r : ℝ, (x ^ r + y ^ r) / 2 = m ^ r * gp r t := by
      intro r
      rcases le_total y x with hyx | hxy
      · have hx_eq : x = m * (1 + t) := by
          dsimp only [m, t]; rw [abs_of_nonneg (by linarith)]; field_simp; ring
        have hy_eq : y = m * (1 - t) := by
          dsimp only [m, t]; rw [abs_of_nonneg (by linarith)]; field_simp; ring
        rw [hx_eq, hy_eq, Real.mul_rpow (le_of_lt hm_pos) (by linarith),
          Real.mul_rpow (le_of_lt hm_pos) (by linarith)]
        dsimp only [gp]; ring
      · have hx_eq : x = m * (1 - t) := by
          dsimp only [m, t]; rw [abs_of_nonpos (by linarith)]; field_simp; ring
        have hy_eq : y = m * (1 + t) := by
          dsimp only [m, t]; rw [abs_of_nonpos (by linarith)]; field_simp; ring
        rw [hx_eq, hy_eq, Real.mul_rpow (le_of_lt hm_pos) (by linarith),
          Real.mul_rpow (le_of_lt hm_pos) (by linarith)]
        dsimp only [gp]; ring
    have hlhs : (1 - θ) * ((x + y) / 2) ^ q + θ * ((x ^ q + y ^ q) / 2) =
        m ^ q * ((1 - θ) + θ * gp q t) := by
      rw [hxy_pow q]; dsimp only [m]; ring
    have hrhs : ((x ^ p₂ + y ^ p₂) / 2) ^ (q / p₂) = m ^ q * (gp p₂ t) ^ (q / p₂) := by
      rw [hxy_pow p₂, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hm_pos) p₂)
        (by dsimp only [gp]; positivity),
        ← Real.rpow_mul (le_of_lt hm_pos), mul_div_cancel₀ q (ne_of_gt hp₂0)]
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hm_pos) q)
    have hgq := gp_le_quad_ge_two hq2 ht0 ht1
    have hgp2 := gp_ge_quad hp₂ ht0 ht1
    have hgp2_ge1 : 1 ≤ gp p₂ t := by
      have hnn : 0 ≤ p₂ * (p₂ - 1) * t ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg t)
      linarith
    have hbern : 1 + (q / p₂) * (gp p₂ t - 1) ≤ (gp p₂ t) ^ (q / p₂) := by
      have h := bernoulli_ge (u := gp p₂ t - 1) (r := q / p₂) (by linarith)
        ((one_le_div hp₂0).mpr (le_of_lt hp₂q))
      simpa using h
    have hθ_coeff : θ * (q * (q - 1) * (2 : ℝ) ^ (q - 2) / 2) = q * (p₂ - 1) / 4 := by
      dsimp only [θ]
      have h2pow : (2 : ℝ) ^ (q - 1) = 2 * (2 : ℝ) ^ (q - 2) := by
        rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
      have hq1 : q - 1 ≠ 0 := by linarith
      have h2ne : (2 : ℝ) ^ (q - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)
      rw [h2pow]
      field_simp
      ring
    have hstep1 : (1 - θ) + θ * gp q t ≤ 1 + (q * (p₂ - 1) / 4) * t ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgq (le_of_lt hθ_pos)
      calc (1 - θ) + θ * gp q t
          ≤ (1 - θ) + θ * (1 + (q * (q - 1) * (2 : ℝ) ^ (q - 2) / 2) * t ^ 2) := by linarith
        _ = 1 + (θ * (q * (q - 1) * (2 : ℝ) ^ (q - 2) / 2)) * t ^ 2 := by ring
        _ = 1 + (q * (p₂ - 1) / 4) * t ^ 2 := by rw [hθ_coeff]
    have hstep2 : 1 + (q * (p₂ - 1) / 4) * t ^ 2 ≤ 1 + (q / p₂) * (gp p₂ t - 1) := by
      have hmul := mul_le_mul_of_nonneg_left (show p₂ * (p₂ - 1) / 4 * t ^ 2 ≤ gp p₂ t - 1 by linarith)
        (le_of_lt (div_pos hq0 hp₂0))
      have heq : (q / p₂) * (p₂ * (p₂ - 1) / 4 * t ^ 2) = (q * (p₂ - 1) / 4) * t ^ 2 := by
        field_simp
      linarith
    exact le_trans (le_trans hstep1 hstep2) hbern

/-- Part 1: Uniform `q`-convexity of `ℓ_{p₁, p₂}` for all `1 < p₁, p₂ < ∞`, `q = max 2 (max p₁ p₂)`. -/
private lemma mixedNorm_uniform_convex {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) :
    let q := max 2 (max p₁ p₂)
    ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ) (X Y : Fin m → Fin n → ℝ),
      mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q +
        c * mixedNorm p₁ p₂ (fun i j => (X i j - Y i j) / 2) ^ q ≤
        (mixedNorm p₁ p₂ X ^ q + mixedNorm p₁ p₂ Y ^ q) / 2 := by
  intro q
  set q₁ := max 2 p₁
  have hq₁_ge2 : 2 ≤ q₁ := le_max_left 2 p₁
  have hq₁_pos : 0 < q₁ := by linarith
  have hq_ge_q₁ : q₁ ≤ q := by
    dsimp only [q, q₁]
    exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq_ge2 : 2 ≤ q := le_max_left 2 _
  have hq_ge_p₂ : p₂ ≤ q := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq_pos : 0 < q := by linarith
  have hp₂0 : 0 < p₂ := by linarith
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := lpNorm_uniform_convex hp₁
  -- Step C: Upgrade column inequality from q₁ to q
  set c₂ := c₁ ^ (q / q₁)
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos hc₁_pos _
  have hcol_q : ∀ (m : ℕ) (u v : Fin m → ℝ),
      lpNorm p₁ (fun i => (u i + v i) / 2) ^ q +
        c₂ * lpNorm p₁ (fun i => (u i - v i) / 2) ^ q ≤
        (lpNorm p₁ u ^ q + lpNorm p₁ v ^ q) / 2 := by
    intro m u v
    set r := q / q₁
    have hr : 1 ≤ r := (one_le_div hq₁_pos).mpr hq_ge_q₁
    have hstep := hc₁ m u v
    set s := lpNorm p₁ (fun i => (u i + v i) / 2)
    set d := lpNorm p₁ (fun i => (u i - v i) / 2)
    set x := lpNorm p₁ u
    set y := lpNorm p₁ v
    have hs : 0 ≤ s := lpNorm_nonneg p₁ _
    have hd : 0 ≤ d := lpNorm_nonneg p₁ _
    have hx : 0 ≤ x := lpNorm_nonneg p₁ _
    have hy : 0 ≤ y := lpNorm_nonneg p₁ _
    have hs_eq : (s ^ q₁) ^ r = s ^ q := by
      rw [← Real.rpow_mul hs]; congr 1; dsimp only [r]; field_simp
    have hd_eq : (c₁ * d ^ q₁) ^ r = c₂ * d ^ q := by
      rw [Real.mul_rpow (le_of_lt hc₁_pos) (Real.rpow_nonneg hd q₁),
        ← Real.rpow_mul hd]
      congr 2; dsimp only [r]; field_simp
    have hx_eq : (x ^ q₁) ^ r = x ^ q := by
      rw [← Real.rpow_mul hx]; congr 1; dsimp only [r]; field_simp
    have hy_eq : (y ^ q₁) ^ r = y ^ q := by
      rw [← Real.rpow_mul hy]; congr 1; dsimp only [r]; field_simp
    calc s ^ q + c₂ * d ^ q
        = (s ^ q₁) ^ r + (c₁ * d ^ q₁) ^ r := by rw [hs_eq, hd_eq]
      _ ≤ (s ^ q₁ + c₁ * d ^ q₁) ^ r :=
          add_rpow_le_rpow_add hr (Real.rpow_nonneg hs q₁)
            (mul_nonneg (le_of_lt hc₁_pos) (Real.rpow_nonneg hd q₁))
      _ ≤ ((x ^ q₁ + y ^ q₁) / 2) ^ r :=
          Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg hs q₁)
              (mul_nonneg (le_of_lt hc₁_pos) (Real.rpow_nonneg hd q₁)))
            hstep (by linarith)
      _ ≤ ((x ^ q₁) ^ r + (y ^ q₁) ^ r) / 2 :=
          rpow_midpoint_le hr (Real.rpow_nonneg hx q₁) (Real.rpow_nonneg hy q₁)
      _ = (x ^ q + y ^ q) / 2 := by rw [hx_eq, hy_eq]
  -- Step D: Lift from columns to outer ℓ_{p₂}
  rcases eq_or_lt_of_le hq_ge_p₂ with hp₂_eq | hp₂_lt
  · refine ⟨c₂, hc₂_pos, fun m n X Y => ?_⟩
    rw [← hp₂_eq, mixedNorm_rpow hp₂0, mixedNorm_rpow hp₂0,
      mixedNorm_rpow hp₂0, mixedNorm_rpow hp₂0, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcj := hcol_q m (fun i => X i j) (fun i => Y i j)
    rwa [← hp₂_eq] at hcj
  · set θ := (p₂ - 1) / ((q - 1) * (2 : ℝ) ^ (q - 1))
    have hθ_pos : 0 < θ :=
      div_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _))
    have hθ_le1 : θ ≤ 1 := by
      dsimp only [θ]
      rw [div_le_one (mul_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _))]
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) :=
        Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith
    set c := θ * c₂
    have hc_pos : 0 < c := mul_pos hθ_pos hc₂_pos
    refine ⟨c, hc_pos, fun m n X Y => ?_⟩
    set r := q / p₂
    have hr : 1 ≤ r := (one_le_div hp₂0).mpr (le_of_lt hp₂_lt)
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let s : Fin n → ℝ := fun j => lpNorm p₁ (fun i => (X i j + Y i j) / 2)
    let d : Fin n → ℝ := fun j => lpNorm p₁ (fun i => (X i j - Y i j) / 2)
    let x : Fin n → ℝ := fun j => lpNorm p₁ (fun i => X i j)
    let y : Fin n → ℝ := fun j => lpNorm p₁ (fun i => Y i j)
    let A : Fin n → ℝ := fun j => (s j) ^ p₂
    let B : Fin n → ℝ := fun j => (c ^ (1 / q) * d j) ^ p₂
    have hA : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ A j := fun j _ =>
      Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₂
    have hB : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ B j := fun j _ =>
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hc_pos) _) (lpNorm_nonneg p₁ _)) p₂
    have hmink := minkowski_two_vec Finset.univ hr A B hA hB
    have hcol_p₂ : ∀ j : Fin n,
        ((A j) ^ r + (B j) ^ r) ^ (1 / r) ≤ ((x j) ^ p₂ + (y j) ^ p₂) / 2 := by
      intro j
      have hAj : (A j) ^ r = (s j) ^ q := by
        dsimp only [A, r]
        rw [← Real.rpow_mul (lpNorm_nonneg p₁ _), mul_div_cancel₀ q (ne_of_gt hp₂0)]
      have hBj : (B j) ^ r = c * (d j) ^ q := by
        dsimp only [B, r]
        rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt hc_pos) _)
          (lpNorm_nonneg p₁ _)), mul_div_cancel₀ q (ne_of_gt hp₂0),
          Real.mul_rpow (Real.rpow_nonneg (le_of_lt hc_pos) _) (lpNorm_nonneg p₁ _),
          ← Real.rpow_mul (le_of_lt hc_pos), one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one]
      have hs_tri : s j ≤ (x j + y j) / 2 := by
        dsimp only [s, x, y]
        have hrew : (fun i => (X i j + Y i j) / 2) = fun i => (1 / 2 : ℝ) * (X i j + Y i j) := by
          ext i; ring
        rw [hrew, lpNorm_smul (by linarith) (1 / 2 : ℝ), abs_of_nonneg (by norm_num)]
        linarith [lpNorm_add_le (le_of_lt hp₁) (fun i => X i j) (fun i => Y i j)]
      have hcomb : (s j) ^ q + c * (d j) ^ q ≤ ((x j ^ p₂ + y j ^ p₂) / 2) ^ r := by
        calc (s j) ^ q + c * (d j) ^ q
            = (1 - θ) * (s j) ^ q + θ * ((s j) ^ q + c₂ * (d j) ^ q) := by
              dsimp only [c]; ring
          _ ≤ (1 - θ) * ((x j + y j) / 2) ^ q + θ * ((x j ^ q + y j ^ q) / 2) :=
              add_le_add
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (lpNorm_nonneg p₁ _) hs_tri (le_of_lt hq_pos))
                  (by linarith))
                (mul_le_mul_of_nonneg_left (hcol_q m (fun i => X i j) (fun i => Y i j))
                  (le_of_lt hθ_pos))
          _ ≤ ((x j ^ p₂ + y j ^ p₂) / 2) ^ r :=
              stepD_scalar hp₂ hq_ge2 hp₂_lt (lpNorm_nonneg p₁ _) (lpNorm_nonneg p₁ _)
      have hxy_nn : 0 ≤ (x j ^ p₂ + y j ^ p₂) / 2 :=
        div_nonneg (add_nonneg (Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₂)
          (Real.rpow_nonneg (lpNorm_nonneg p₁ _) p₂)) zero_le_two
      rw [hAj, hBj]
      calc ((s j) ^ q + c * (d j) ^ q) ^ (1 / r)
          ≤ (((x j ^ p₂ + y j ^ p₂) / 2) ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (lpNorm_nonneg p₁ _) q)
              (mul_nonneg (le_of_lt hc_pos) (Real.rpow_nonneg (lpNorm_nonneg p₁ _) q)))
              hcomb (by positivity)
        _ = (x j ^ p₂ + y j ^ p₂) / 2 := by
            rw [← Real.rpow_mul hxy_nn, mul_one_div_cancel (ne_of_gt hr0), Real.rpow_one]
    have hsum_le :
        ((∑ j : Fin n, A j) ^ r + (∑ j : Fin n, B j) ^ r) ^ (1 / r) ≤
          (mixedNorm p₁ p₂ X ^ p₂ + mixedNorm p₁ p₂ Y ^ p₂) / 2 := by
      calc ((∑ j : Fin n, A j) ^ r + (∑ j : Fin n, B j) ^ r) ^ (1 / r)
          ≤ ∑ j : Fin n, ((A j) ^ r + (B j) ^ r) ^ (1 / r) := hmink
        _ ≤ ∑ j : Fin n, (x j ^ p₂ + y j ^ p₂) / 2 := Finset.sum_le_sum fun j _ => hcol_p₂ j
        _ = (mixedNorm p₁ p₂ X ^ p₂ + mixedNorm p₁ p₂ Y ^ p₂) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, mixedNorm_rpow hp₂0, mixedNorm_rpow hp₂0]
    have hpow_le := Real.rpow_le_rpow
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg hA) r)
        (Real.rpow_nonneg (Finset.sum_nonneg hB) r)) _)
      hsum_le (le_of_lt hr0)
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg hA) r)
      (Real.rpow_nonneg (Finset.sum_nonneg hB) r)),
      one_div_mul_cancel (ne_of_gt hr0), Real.rpow_one] at hpow_le
    have hS : (∑ j : Fin n, A j) ^ r = mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q := by
      rw [show (∑ j : Fin n, A j) = mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ p₂ from
        (mixedNorm_rpow hp₂0 _).symm, ← Real.rpow_mul (mixedNorm_nonneg p₁ p₂ _)]
      congr 1; dsimp only [r]; field_simp
    have hT : (∑ j : Fin n, B j) ^ r = c * mixedNorm p₁ p₂ (fun i j => (X i j - Y i j) / 2) ^ q := by
      have hBeq : ∑ j : Fin n, B j =
          (c ^ (1 / q)) ^ p₂ * mixedNorm p₁ p₂ (fun i j => (X i j - Y i j) / 2) ^ p₂ := by
        rw [mixedNorm_rpow hp₂0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [B, d]
        exact Real.mul_rpow (Real.rpow_nonneg (le_of_lt hc_pos) _) (lpNorm_nonneg p₁ _)
      rw [hBeq, Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (le_of_lt hc_pos) _) p₂)
        (Real.rpow_nonneg (mixedNorm_nonneg p₁ p₂ _) p₂),
        ← Real.rpow_mul (Real.rpow_nonneg (le_of_lt hc_pos) _),
        ← Real.rpow_mul (mixedNorm_nonneg p₁ p₂ _)]
      have hexp : p₂ * r = q := by dsimp only [r]; field_simp
      rw [hexp, ← Real.rpow_mul (le_of_lt hc_pos), one_div_mul_cancel (ne_of_gt hq_pos),
        Real.rpow_one]
    have hX : (mixedNorm p₁ p₂ X ^ p₂) ^ r = mixedNorm p₁ p₂ X ^ q := by
      rw [← Real.rpow_mul (mixedNorm_nonneg p₁ p₂ _)]
      congr 1; dsimp only [r]; field_simp
    have hY : (mixedNorm p₁ p₂ Y ^ p₂) ^ r = mixedNorm p₁ p₂ Y ^ q := by
      rw [← Real.rpow_mul (mixedNorm_nonneg p₁ p₂ _)]
      congr 1; dsimp only [r]; field_simp
    calc mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q +
          c * mixedNorm p₁ p₂ (fun i j => (X i j - Y i j) / 2) ^ q
        = (∑ j : Fin n, A j) ^ r + (∑ j : Fin n, B j) ^ r := by rw [hS, hT]
      _ ≤ ((mixedNorm p₁ p₂ X ^ p₂ + mixedNorm p₁ p₂ Y ^ p₂) / 2) ^ r := hpow_le
      _ ≤ ((mixedNorm p₁ p₂ X ^ p₂) ^ r + (mixedNorm p₁ p₂ Y ^ p₂) ^ r) / 2 :=
          rpow_midpoint_le hr (Real.rpow_nonneg (mixedNorm_nonneg p₁ p₂ _) p₂)
            (Real.rpow_nonneg (mixedNorm_nonneg p₁ p₂ _) p₂)
      _ = (mixedNorm p₁ p₂ X ^ q + mixedNorm p₁ p₂ Y ^ q) / 2 := by rw [hX, hY]

/-! ### Section 6: Witness Helpers and Part 2 (Modulus of Convexity Lower Bound) -/

private lemma lpNorm_single {m : ℕ} {p : ℝ} (hp : 0 < p) (i₀ : Fin m) (a : ℝ) :
    lpNorm p (fun i => if i = i₀ then a else 0) = |a| := by
  unfold lpNorm
  rw [Finset.sum_eq_single i₀]
  · simp only [↓reduceIte, ← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel (ne_of_gt hp),
      Real.rpow_one]
  · intro i _ hi
    simp [hi, Real.zero_rpow (ne_of_gt hp)]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma lpNorm_pair {m : ℕ} {p : ℝ} (hp : 0 < p) {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁) (a b : ℝ) :
    lpNorm p (fun i => if i = i₀ then a else if i = i₁ then b else 0) =
      (|a| ^ p + |b| ^ p) ^ (1 / p) := by
  unfold lpNorm
  congr 1
  have hsum : (∑ i : Fin m, |if i = i₀ then a else if i = i₁ then b else 0| ^ p) =
      ∑ i ∈ ({i₀, i₁} : Finset (Fin m)), |if i = i₀ then a else if i = i₁ then b else 0| ^ p := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2, Real.zero_rpow (ne_of_gt hp)]
  rw [hsum, Finset.sum_pair hne]
  simp [hne.symm]

private lemma mixedNorm_col {m n : ℕ} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (j₀ : Fin n) (u : Fin m → ℝ) :
    mixedNorm p₁ p₂ (fun i j => if j = j₀ then u i else 0) = lpNorm p₁ u := by
  unfold mixedNorm
  rw [Finset.sum_eq_single j₀]
  · simp only [↓reduceIte, ← Real.rpow_mul (lpNorm_nonneg p₁ u), mul_one_div_cancel (ne_of_gt hp₂),
      Real.rpow_one]
  · intro j _ hj
    simp only [hj, ↓reduceIte, lpNorm_zero hp₁, Real.zero_rpow (ne_of_gt hp₂)]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma mixedNorm_row_pair {m n : ℕ} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (i₀ : Fin m) {j₀ j₁ : Fin n} (hne : j₀ ≠ j₁) (a b : ℝ) :
    mixedNorm p₁ p₂ (fun i j => if i = i₀ then (if j = j₀ then a else if j = j₁ then b else 0) else 0) =
      (|a| ^ p₂ + |b| ^ p₂) ^ (1 / p₂) := by
  unfold mixedNorm
  congr 1
  have hsum :
      (∑ j : Fin n, (lpNorm p₁ (fun i =>
          if i = i₀ then (if j = j₀ then a else if j = j₁ then b else 0) else 0)) ^ p₂) =
        ∑ j ∈ ({j₀, j₁} : Finset (Fin n)), (lpNorm p₁ (fun i =>
          if i = i₀ then (if j = j₀ then a else if j = j₁ then b else 0) else 0)) ^ p₂ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2, lpNorm_zero hp₁, Real.zero_rpow (ne_of_gt hp₂)]
  rw [hsum, Finset.sum_pair hne]
  simp only [↓reduceIte, hne.symm, lpNorm_single hp₁ i₀]

private lemma modulus_set_nonempty {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {p₁ p₂ ε : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hε : ε ≤ 2) :
    {r : ℝ | ∃ X Y : Fin m → Fin n → ℝ,
      mixedNorm p₁ p₂ X = 1 ∧ mixedNorm p₁ p₂ Y = 1 ∧
      ε ≤ mixedNorm p₁ p₂ (fun i j => X i j - Y i j) ∧
      r = 1 - mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2)}.Nonempty := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let X : Fin m → Fin n → ℝ := fun i j => if j = j₀ then (if i = i₀ then 1 else 0) else 0
  let Y : Fin m → Fin n → ℝ := fun i j => if j = j₀ then (if i = i₀ then -1 else 0) else 0
  refine ⟨1 - mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2), X, Y, ?_, ?_, ?_, rfl⟩
  · rw [mixedNorm_col hp₁ hp₂ j₀, lpNorm_single hp₁ i₀, abs_one]
  · rw [mixedNorm_col hp₁ hp₂ j₀, lpNorm_single hp₁ i₀, abs_neg, abs_one]
  · have hdiff : (fun i j => X i j - Y i j) =
        fun i j => if j = j₀ then (if i = i₀ then (2 : ℝ) else 0) else 0 := by
      ext i j; dsimp only [X, Y]; split_ifs <;> ring
    rw [hdiff, mixedNorm_col hp₁ hp₂ j₀, lpNorm_single hp₁ i₀, abs_of_nonneg (by norm_num)]
    exact hε

private lemma modulus_set_bddBelow {m n : ℕ} {p₁ p₂ ε : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) :
    BddBelow {r : ℝ | ∃ X Y : Fin m → Fin n → ℝ,
      mixedNorm p₁ p₂ X = 1 ∧ mixedNorm p₁ p₂ Y = 1 ∧
      ε ≤ mixedNorm p₁ p₂ (fun i j => X i j - Y i j) ∧
      r = 1 - mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨X, Y, hX, hY, _, rfl⟩
  have hmid := mixedNorm_midpoint_le hp₁ hp₂ X Y
  rw [hX, hY] at hmid
  linarith

/-- Part 2: Modulus of convexity lower bound `C * ε ^ q ≤ δ(ε)`. -/
private lemma modulus_lower_bound {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) :
    let q := max 2 (max p₁ p₂)
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 → C * ε ^ q ≤ modulusOfConvexity m n p₁ p₂ ε := by
  intro q
  have hq_ge2 : 2 ≤ q := le_max_left 2 _
  have hq_ge1 : 1 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hp₁0 : 0 < p₁ := by linarith
  have hp₂0 : 0 < p₂ := by linarith
  obtain ⟨c, hc_pos, hc⟩ := mixedNorm_uniform_convex hp₁ hp₂
  refine ⟨c / (q * (2 : ℝ) ^ q), div_pos hc_pos (mul_pos hq_pos (Real.rpow_pos_of_pos zero_lt_two q)),
    fun m n hm hn ε hε0 hε2 => ?_⟩
  unfold modulusOfConvexity
  refine le_csInf (modulus_set_nonempty hm hn hp₁0 hp₂0 hε2) ?_
  rintro r ⟨X, Y, hX, hY, hdist, rfl⟩
  have hunif := hc m n X Y
  rw [hX, hY, Real.one_rpow] at hunif
  have hhalf_diff :
      mixedNorm p₁ p₂ (fun i j => (X i j - Y i j) / 2) =
        mixedNorm p₁ p₂ (fun i j => X i j - Y i j) / 2 := by
    have hrew : (fun i j => (X i j - Y i j) / 2) = fun i j => (1 / 2 : ℝ) * (X i j - Y i j) := by
      ext i j; ring
    rw [hrew, mixedNorm_smul hp₁0 hp₂0 (1 / 2 : ℝ), abs_of_nonneg (by norm_num)]
    ring
  rw [hhalf_diff] at hunif
  set u := c * (ε / 2) ^ q
  have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hc_pos) (Real.rpow_nonneg (by linarith) q)
  have hε_le : u ≤ c * (mixedNorm p₁ p₂ (fun i j => X i j - Y i j) / 2) ^ q := by
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hq_pos)) (le_of_lt hc_pos)
  have hmid_pow : mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q ≤ 1 - u := by linarith
  have hu1 : u ≤ 1 := by
    have hnn : 0 ≤ mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q :=
      Real.rpow_nonneg (mixedNorm_nonneg p₁ p₂ _) q
    linarith
  have hmid_le : mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ≤ (1 - u) ^ (1 / q) := by
    calc mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2)
        = (mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul (mixedNorm_nonneg p₁ p₂ _),
            mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one]
      _ ≤ (1 - u) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (mixedNorm_nonneg p₁ p₂ _) q) hmid_pow (by positivity)
  have hbern := one_sub_rpow_ge hu0 hu1 hq_ge1
  have hu_eq : u / q = c / (q * (2 : ℝ) ^ q) * ε ^ q := by
    dsimp only [u]
    rw [Real.div_rpow hε0 (by norm_num)]
    ring
  linarith

/-! ### Section 7: Part 3 — Sharpness of the Exponent `q = max 2 (max p₁ p₂)` -/

private lemma modulus_le_p1 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {p₁ p₂ ε : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₁ := by
  have hp₁0 : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le zero_lt_one hp₂
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  set b := ε / 2
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith
  have hb1 : b ≤ 1 := by dsimp only [b]; linarith
  have hbp_nn : 0 ≤ b ^ p₁ := Real.rpow_nonneg hb0 p₁
  have hbp_le1 : b ^ p₁ ≤ 1 := Real.rpow_le_one hb0 hb1 (le_of_lt hp₁0)
  set a := (1 - b ^ p₁) ^ (1 / p₁)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  let X : Fin m → Fin n → ℝ :=
    fun i j => if j = j₀ then (if i = i₀ then a else if i = i₁ then b else 0) else 0
  let Y : Fin m → Fin n → ℝ :=
    fun i j => if j = j₀ then (if i = i₀ then a else if i = i₁ then -b else 0) else 0
  have hX : mixedNorm p₁ p₂ X = 1 := by
    rw [mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_pair hp₁0 hne, abs_of_nonneg ha0, abs_of_nonneg hb0]
    have hap : a ^ p₁ = 1 - b ^ p₁ := by
      dsimp only [a]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hp₁0), Real.rpow_one]
    rw [hap, sub_add_cancel, Real.one_rpow]
  have hY : mixedNorm p₁ p₂ Y = 1 := by
    rw [mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_pair hp₁0 hne, abs_of_nonneg ha0, abs_neg,
      abs_of_nonneg hb0]
    have hap : a ^ p₁ = 1 - b ^ p₁ := by
      dsimp only [a]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hp₁0), Real.rpow_one]
    rw [hap, sub_add_cancel, Real.one_rpow]
  have hdiff : mixedNorm p₁ p₂ (fun i j => X i j - Y i j) = ε := by
    have heq : (fun i j => X i j - Y i j) =
        fun i j => if j = j₀ then (if i = i₁ then (2 * b) else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hj : j = j₀ <;> by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
        (simp_all [hne.symm]; try ring)
    rw [heq, mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_single hp₁0 i₁, abs_of_nonneg (by linarith)]
    dsimp only [b]; ring
  have hmid : mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) = a := by
    have heq : (fun i j => (X i j + Y i j) / 2) =
        fun i j => if j = j₀ then (if i = i₀ then a else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hj : j = j₀ <;> by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
        simp_all [hne.symm]
    rw [heq, mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_single hp₁0 i₀, abs_of_nonneg ha0]
  have hmem : 1 - a ∈ {r : ℝ | ∃ X Y : Fin m → Fin n → ℝ,
      mixedNorm p₁ p₂ X = 1 ∧ mixedNorm p₁ p₂ Y = 1 ∧
      ε ≤ mixedNorm p₁ p₂ (fun i j => X i j - Y i j) ∧
      r = 1 - mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2)} :=
    ⟨X, Y, hX, hY, hdiff.ge, by rw [hmid]⟩
  have hinf : modulusOfConvexity m n p₁ p₂ ε ≤ 1 - a :=
    csInf_le (modulus_set_bddBelow hp₁ hp₂) hmem
  have ha_ge : 1 - b ^ p₁ ≤ a := by
    dsimp only [a]
    calc 1 - b ^ p₁ = (1 - b ^ p₁) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 - b ^ p₁) ^ (1 / p₁) :=
          Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith)
            (one_div_nonneg.mpr (le_of_lt hp₁0)) (div_le_one_of_le₀ hp₁ (le_of_lt hp₁0))
  linarith

private lemma modulus_le_p2 {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {p₁ p₂ ε : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₂ := by
  have hp₁0 : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le zero_lt_one hp₂
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by simp [j₀, j₁]
  set b := ε / 2
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith
  have hb1 : b ≤ 1 := by dsimp only [b]; linarith
  have hbp_nn : 0 ≤ b ^ p₂ := Real.rpow_nonneg hb0 p₂
  have hbp_le1 : b ^ p₂ ≤ 1 := Real.rpow_le_one hb0 hb1 (le_of_lt hp₂0)
  set a := (1 - b ^ p₂) ^ (1 / p₂)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  let X : Fin m → Fin n → ℝ :=
    fun i j => if i = i₀ then (if j = j₀ then a else if j = j₁ then b else 0) else 0
  let Y : Fin m → Fin n → ℝ :=
    fun i j => if i = i₀ then (if j = j₀ then a else if j = j₁ then -b else 0) else 0
  have hX : mixedNorm p₁ p₂ X = 1 := by
    rw [mixedNorm_row_pair hp₁0 hp₂0 i₀ hne, abs_of_nonneg ha0, abs_of_nonneg hb0]
    have hap : a ^ p₂ = 1 - b ^ p₂ := by
      dsimp only [a]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hp₂0), Real.rpow_one]
    rw [hap, sub_add_cancel, Real.one_rpow]
  have hY : mixedNorm p₁ p₂ Y = 1 := by
    rw [mixedNorm_row_pair hp₁0 hp₂0 i₀ hne, abs_of_nonneg ha0, abs_neg, abs_of_nonneg hb0]
    have hap : a ^ p₂ = 1 - b ^ p₂ := by
      dsimp only [a]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hp₂0), Real.rpow_one]
    rw [hap, sub_add_cancel, Real.one_rpow]
  have hdiff : mixedNorm p₁ p₂ (fun i j => X i j - Y i j) = ε := by
    have heq : (fun i j => X i j - Y i j) =
        fun i j => if j = j₁ then (if i = i₀ then (2 * b) else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hi : i = i₀ <;> by_cases hj0 : j = j₀ <;> by_cases hj1 : j = j₁ <;>
        (simp_all [hne.symm]; try ring)
    rw [heq, mixedNorm_col hp₁0 hp₂0 j₁, lpNorm_single hp₁0 i₀, abs_of_nonneg (by linarith)]
    dsimp only [b]; ring
  have hmid : mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) = a := by
    have heq : (fun i j => (X i j + Y i j) / 2) =
        fun i j => if j = j₀ then (if i = i₀ then a else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hi : i = i₀ <;> by_cases hj0 : j = j₀ <;> by_cases hj1 : j = j₁ <;>
        simp_all [hne.symm]
    rw [heq, mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_single hp₁0 i₀, abs_of_nonneg ha0]
  have hmem : 1 - a ∈ {r : ℝ | ∃ X Y : Fin m → Fin n → ℝ,
      mixedNorm p₁ p₂ X = 1 ∧ mixedNorm p₁ p₂ Y = 1 ∧
      ε ≤ mixedNorm p₁ p₂ (fun i j => X i j - Y i j) ∧
      r = 1 - mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2)} :=
    ⟨X, Y, hX, hY, hdiff.ge, by rw [hmid]⟩
  have hinf : modulusOfConvexity m n p₁ p₂ ε ≤ 1 - a :=
    csInf_le (modulus_set_bddBelow hp₁ hp₂) hmem
  have ha_ge : 1 - b ^ p₂ ≤ a := by
    dsimp only [a]
    calc 1 - b ^ p₂ = (1 - b ^ p₂) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 - b ^ p₂) ^ (1 / p₂) :=
          Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith)
            (one_div_nonneg.mpr (le_of_lt hp₂0)) (div_le_one_of_le₀ hp₂ (le_of_lt hp₂0))
  linarith

private lemma modulus_le_sq {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      modulusOfConvexity m n p₁ p₂ ε ≤ C₂ * ε ^ 2 := by
  have hp₁0 : 0 < p₁ := by linarith
  have hp₂0 : 0 < p₂ := by linarith
  set C₂ := p₁ * (p₁ - 1) * (2 : ℝ) ^ p₁ / 2
  have hC₂ : 0 < C₂ := by
    dsimp only [C₂]
    exact div_pos (mul_pos (mul_pos hp₁0 (by linarith)) (Real.rpow_pos_of_pos zero_lt_two p₁))
      zero_lt_two
  refine ⟨C₂, hC₂, fun ε hε0 hεhalf => ?_⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  set M := (gp p₁ ε) ^ (1 / p₁)
  have hgp_ge1 : 1 ≤ gp p₁ ε := by
    have hq := gp_ge_quad hp₁ (le_of_lt hε0) (by linarith)
    have hnn : 0 ≤ p₁ * (p₁ - 1) * ε ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg ε)
    linarith
  have hgp_le : gp p₁ ε ≤ (2 : ℝ) ^ p₁ := by
    dsimp only [gp]
    have h1 : (1 + ε) ^ p₁ ≤ (2 : ℝ) ^ p₁ :=
      Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hp₁0)
    have h2 : (1 - ε) ^ p₁ ≤ (2 : ℝ) ^ p₁ :=
      Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hp₁0)
    linarith
  have hM_ge1 : 1 ≤ M := Real.one_le_rpow hgp_ge1 (by positivity)
  have hM_pos : 0 < M := by linarith
  have hM_le2 : M ≤ 2 := by
    calc M ≤ ((2 : ℝ) ^ p₁) ^ (1 / p₁) :=
          Real.rpow_le_rpow (by linarith) hgp_le (by positivity)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (ne_of_gt hp₁0), Real.rpow_one]
  set N := (2 : ℝ) ^ (1 / p₁) * M
  have hN_pos : 0 < N := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hM_pos
  have hsum_nn : 0 ≤ (1 + ε) ^ p₁ + (1 - ε) ^ p₁ :=
    add_nonneg (Real.rpow_nonneg (by linarith) p₁) (Real.rpow_nonneg (by linarith) p₁)
  have hN_eq : N = ((1 + ε) ^ p₁ + (1 - ε) ^ p₁) ^ (1 / p₁) := by
    dsimp only [N, M]
    rw [← Real.mul_rpow (by norm_num) (by linarith : 0 ≤ gp p₁ ε)]
    congr 1; dsimp only [gp]; ring
  let X : Fin m → Fin n → ℝ :=
    fun i j => if j = j₀ then (if i = i₀ then (1 + ε) / N else if i = i₁ then (1 - ε) / N else 0) else 0
  let Y : Fin m → Fin n → ℝ :=
    fun i j => if j = j₀ then (if i = i₀ then (1 - ε) / N else if i = i₁ then (1 + ε) / N else 0) else 0
  have hX : mixedNorm p₁ p₂ X = 1 := by
    rw [mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_pair hp₁0 hne,
      abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos)),
      abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos)),
      Real.div_rpow (by linarith) (le_of_lt hN_pos),
      Real.div_rpow (by linarith) (le_of_lt hN_pos),
      ← add_div, Real.div_rpow hsum_nn (Real.rpow_nonneg (le_of_lt hN_pos) p₁),
      ← Real.rpow_mul (le_of_lt hN_pos), mul_one_div_cancel (ne_of_gt hp₁0), Real.rpow_one,
      ← hN_eq, div_self (ne_of_gt hN_pos)]
  have hY : mixedNorm p₁ p₂ Y = 1 := by
    rw [mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_pair hp₁0 hne,
      abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos)),
      abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos)),
      Real.div_rpow (by linarith) (le_of_lt hN_pos),
      Real.div_rpow (by linarith) (le_of_lt hN_pos),
      ← add_div, add_comm ((1 - ε) ^ p₁),
      Real.div_rpow hsum_nn (Real.rpow_nonneg (le_of_lt hN_pos) p₁),
      ← Real.rpow_mul (le_of_lt hN_pos), mul_one_div_cancel (ne_of_gt hp₁0), Real.rpow_one,
      ← hN_eq, div_self (ne_of_gt hN_pos)]
  have hdiff : ε ≤ mixedNorm p₁ p₂ (fun i j => X i j - Y i j) := by
    have heq : (fun i j => X i j - Y i j) =
        fun i j => if j = j₀ then
          (if i = i₀ then (2 * ε) / N else if i = i₁ then -(2 * ε / N) else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hj : j = j₀ <;> by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
        (simp_all [hne.symm]; try ring)
    rw [heq, mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_pair hp₁0 hne, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos)), ← two_mul,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos)) p₁),
      ← Real.rpow_mul (div_nonneg (by linarith) (le_of_lt hN_pos)),
      mul_one_div_cancel (ne_of_gt hp₁0), Real.rpow_one]
    have hsimp : (2 : ℝ) ^ (1 / p₁) * (2 * ε / N) = 2 * ε / M := by
      dsimp only [N]
      have h2ne : (2 : ℝ) ^ (1 / p₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)
      field_simp
    rw [hsimp, le_div_iff₀ hM_pos]
    nlinarith
  have hmid : mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) = 1 / M := by
    have heq : (fun i j => (X i j + Y i j) / 2) =
        fun i j => if j = j₀ then (if i = i₀ then 1 / N else if i = i₁ then 1 / N else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hj : j = j₀ <;> by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
        (simp_all [hne.symm]; try ring)
    rw [heq, mixedNorm_col hp₁0 hp₂0 j₀, lpNorm_pair hp₁0 hne,
      abs_of_nonneg (div_nonneg zero_le_one (le_of_lt hN_pos)), ← two_mul,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (div_nonneg zero_le_one (le_of_lt hN_pos)) p₁),
      ← Real.rpow_mul (div_nonneg zero_le_one (le_of_lt hN_pos)),
      mul_one_div_cancel (ne_of_gt hp₁0), Real.rpow_one]
    dsimp only [N]
    have h2ne : (2 : ℝ) ^ (1 / p₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)
    field_simp
  have hmem : 1 - 1 / M ∈ {r : ℝ | ∃ X Y : Fin m → Fin n → ℝ,
      mixedNorm p₁ p₂ X = 1 ∧ mixedNorm p₁ p₂ Y = 1 ∧
      ε ≤ mixedNorm p₁ p₂ (fun i j => X i j - Y i j) ∧
      r = 1 - mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2)} :=
    ⟨X, Y, hX, hY, hdiff, by rw [hmid]⟩
  have hinf : modulusOfConvexity m n p₁ p₂ ε ≤ 1 - 1 / M :=
    csInf_le (modulus_set_bddBelow (le_of_lt hp₁) (le_of_lt hp₂)) hmem
  have h1M : 1 - 1 / M ≤ M - 1 := by
    have : 1 - 1 / M = (M - 1) / M := by field_simp
    rw [this]
    exact div_le_self (by linarith) hM_ge1
  have hM_le_gp : M ≤ gp p₁ ε := by
    dsimp only [M]
    calc (gp p₁ ε) ^ (1 / p₁) ≤ (gp p₁ ε) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hgp_ge1 (div_le_one_of_le₀ (le_of_lt hp₁) (le_of_lt hp₁0))
      _ = gp p₁ ε := Real.rpow_one _
  have hgp_ub := gp_le_quad_half hp₁ (le_of_lt hε0) hεhalf
  dsimp only [C₂]
  linarith

private lemma sharpness_from_upper {f : ℝ → ℝ} {C s r c : ℝ}
    (hC : 0 < C) (hsr : r < s) (hc : 0 < c)
    (hf : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → f ε ≤ C * ε ^ s) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 ∧ f ε < c * ε ^ r := by
  have hsr_pos : 0 < s - r := by linarith
  set ε := min (1 / 2 : ℝ) ((c / (2 * C)) ^ (1 / (s - r)))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hc (by linarith)) _)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_pow : ε ≤ (c / (2 * C)) ^ (1 / (s - r)) := min_le_right _ _
  have hε_pow : ε ^ (s - r) ≤ c / (2 * C) := by
    calc ε ^ (s - r)
        ≤ ((c / (2 * C)) ^ (1 / (s - r))) ^ (s - r) :=
          Real.rpow_le_rpow (le_of_lt hε_pos) hε_le_pow (le_of_lt hsr_pos)
      _ = c / (2 * C) := by
          rw [← Real.rpow_mul (le_of_lt (div_pos hc (by linarith))),
            one_div_mul_cancel (ne_of_gt hsr_pos), Real.rpow_one]
  refine ⟨ε, hε_pos, by linarith, ?_⟩
  have hεr_pos : 0 < ε ^ r := Real.rpow_pos_of_pos hε_pos r
  have hsplit : ε ^ s = ε ^ (s - r) * ε ^ r := by
    rw [← Real.rpow_add hε_pos]; congr 1; ring
  calc f ε ≤ C * ε ^ s := hf ε hε_pos hε_half
    _ = C * ε ^ (s - r) * ε ^ r := by rw [hsplit]; ring
    _ ≤ C * (c / (2 * C)) * ε ^ r := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε_pow (le_of_lt hC)) (le_of_lt hεr_pos)
    _ = (c / 2) * ε ^ r := by field_simp
    _ < c * ε ^ r := by nlinarith

private lemma part3_sharpness {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) :
    let q := max 2 (max p₁ p₂)
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 →
      modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₁ ∧
      modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₂) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      modulusOfConvexity m n p₁ p₂ ε ≤ C₂ * ε ^ 2) ∧
    (∀ r : ℝ, r < q → ∀ c : ℝ, 0 < c →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 ∧ modulusOfConvexity m n p₁ p₂ ε < c * ε ^ r) := by
  intro q
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := modulus_le_sq hm hn1 hp₁ hp₂
  refine ⟨fun ε hε0 hε2 =>
    ⟨modulus_le_p1 hm hn1 (le_of_lt hp₁) (le_of_lt hp₂) hε0 hε2,
     modulus_le_p2 hm1 hn (le_of_lt hp₁) (le_of_lt hp₂) hε0 hε2⟩,
    ⟨C₂, hC₂_pos, hC₂⟩, fun r hrq c hc => ?_⟩
  have hcases : r < 2 ∨ r < p₁ ∨ r < p₂ := by
    dsimp only [q] at hrq
    rw [lt_max_iff, lt_max_iff] at hrq
    exact hrq
  rcases hcases with hr2 | hrp1 | hrp2
  · exact sharpness_from_upper hC₂_pos hr2 hc fun ε h1 h2 => by
      simpa [Real.rpow_two] using hC₂ ε h1 h2
  · refine sharpness_from_upper (C := (1 / 2 : ℝ) ^ p₁) (Real.rpow_pos_of_pos (by norm_num) p₁)
      hrp1 hc fun ε hε0 hεhalf => ?_
    have h := modulus_le_p1 hm hn1 (le_of_lt hp₁) (le_of_lt hp₂) (le_of_lt hε0) (by linarith)
    rw [show ε / 2 = (1 / 2 : ℝ) * ε by ring, Real.mul_rpow (by norm_num) (le_of_lt hε0)] at h
    exact h
  · refine sharpness_from_upper (C := (1 / 2 : ℝ) ^ p₂) (Real.rpow_pos_of_pos (by norm_num) p₂)
      hrp2 hc fun ε hε0 hεhalf => ?_
    have h := modulus_le_p2 hm1 hn (le_of_lt hp₁) (le_of_lt hp₂) (le_of_lt hε0) (by linarith)
    rw [show ε / 2 = (1 / 2 : ℝ) * ε by ring, Real.mul_rpow (by norm_num) (le_of_lt hε0)] at h
    exact h

/-! ### Section 8: Part 4 — Boundary Failure of Uniform Convexity at `p₁ = 1` or `p₂ = 1` -/

private lemma boundary_p1_eq_one {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {p₂ ε : ℝ} (hp₂ : 1 ≤ p₂) (_hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    modulusOfConvexity m n 1 p₂ ε = 0 := by
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le zero_lt_one hp₂
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let X : Fin m → Fin n → ℝ := fun i j => if j = j₀ then (if i = i₀ then 1 else 0) else 0
  let Y : Fin m → Fin n → ℝ := fun i j => if j = j₀ then (if i = i₁ then 1 else 0) else 0
  have hX : mixedNorm 1 p₂ X = 1 := by
    rw [mixedNorm_col zero_lt_one hp₂0 j₀, lpNorm_single zero_lt_one i₀, abs_one]
  have hY : mixedNorm 1 p₂ Y = 1 := by
    rw [mixedNorm_col zero_lt_one hp₂0 j₀, lpNorm_single zero_lt_one i₁, abs_one]
  have hdiff : mixedNorm 1 p₂ (fun i j => X i j - Y i j) = 2 := by
    have heq : (fun i j => X i j - Y i j) =
        fun i j => if j = j₀ then (if i = i₀ then (1 : ℝ) else if i = i₁ then -1 else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hj : j = j₀ <;> by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
        simp_all [hne.symm]
    rw [heq, mixedNorm_col zero_lt_one hp₂0 j₀, lpNorm_pair zero_lt_one hne]
    norm_num
  have hmid : mixedNorm 1 p₂ (fun i j => (X i j + Y i j) / 2) = 1 := by
    have heq : (fun i j => (X i j + Y i j) / 2) =
        fun i j => if j = j₀ then
          (if i = i₀ then (1 / 2 : ℝ) else if i = i₁ then 1 / 2 else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hj : j = j₀ <;> by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
        simp_all [hne.symm]
    rw [heq, mixedNorm_col zero_lt_one hp₂0 j₀, lpNorm_pair zero_lt_one hne]
    norm_num
  have hle0 : modulusOfConvexity m n 1 p₂ ε ≤ 0 := by
    unfold modulusOfConvexity
    refine csInf_le (modulus_set_bddBelow le_rfl hp₂) ⟨X, Y, hX, hY, by rw [hdiff]; exact hε2, ?_⟩
    rw [hmid]; ring
  have hge0 : 0 ≤ modulusOfConvexity m n 1 p₂ ε := by
    unfold modulusOfConvexity
    refine le_csInf (modulus_set_nonempty (by omega) hn zero_lt_one hp₂0 hε2) ?_
    rintro r ⟨A, B, hA, hB, _, rfl⟩
    have hm_le := mixedNorm_midpoint_le le_rfl hp₂ A B
    rw [hA, hB] at hm_le
    linarith
  exact le_antisymm hle0 hge0

private lemma boundary_p2_eq_one {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {p₁ ε : ℝ} (hp₁ : 1 ≤ p₁) (_hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    modulusOfConvexity m n p₁ 1 ε = 0 := by
  have hp₁0 : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by simp [j₀, j₁]
  let X : Fin m → Fin n → ℝ := fun i j => if j = j₀ then (if i = i₀ then 1 else 0) else 0
  let Y : Fin m → Fin n → ℝ := fun i j => if j = j₁ then (if i = i₀ then 1 else 0) else 0
  have hX : mixedNorm p₁ 1 X = 1 := by
    rw [mixedNorm_col hp₁0 zero_lt_one j₀, lpNorm_single hp₁0 i₀, abs_one]
  have hY : mixedNorm p₁ 1 Y = 1 := by
    rw [mixedNorm_col hp₁0 zero_lt_one j₁, lpNorm_single hp₁0 i₀, abs_one]
  have hdiff : mixedNorm p₁ 1 (fun i j => X i j - Y i j) = 2 := by
    have heq : (fun i j => X i j - Y i j) =
        fun i j => if i = i₀ then (if j = j₀ then (1 : ℝ) else if j = j₁ then -1 else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hi : i = i₀ <;> by_cases hj0 : j = j₀ <;> by_cases hj1 : j = j₁ <;>
        simp_all [hne.symm]
    rw [heq, mixedNorm_row_pair hp₁0 zero_lt_one i₀ hne]
    norm_num
  have hmid : mixedNorm p₁ 1 (fun i j => (X i j + Y i j) / 2) = 1 := by
    have heq : (fun i j => (X i j + Y i j) / 2) =
        fun i j => if i = i₀ then
          (if j = j₀ then (1 / 2 : ℝ) else if j = j₁ then 1 / 2 else 0) else 0 := by
      ext i j; dsimp only [X, Y]
      by_cases hi : i = i₀ <;> by_cases hj0 : j = j₀ <;> by_cases hj1 : j = j₁ <;>
        simp_all [hne.symm]
    rw [heq, mixedNorm_row_pair hp₁0 zero_lt_one i₀ hne]
    norm_num
  have hle0 : modulusOfConvexity m n p₁ 1 ε ≤ 0 := by
    unfold modulusOfConvexity
    refine csInf_le (modulus_set_bddBelow hp₁ le_rfl) ⟨X, Y, hX, hY, by rw [hdiff]; exact hε2, ?_⟩
    rw [hmid]; ring
  have hge0 : 0 ≤ modulusOfConvexity m n p₁ 1 ε := by
    unfold modulusOfConvexity
    refine le_csInf (modulus_set_nonempty hm (by omega) hp₁0 zero_lt_one hε2) ?_
    rintro r ⟨A, B, hA, hB, _, rfl⟩
    have hm_le := mixedNorm_midpoint_le hp₁ le_rfl A B
    rw [hA, hB] at hm_le
    linarith
  exact le_antisymm hle0 hge0

end OMA.P_mo_201816

open OMA.S_mo_201816 OMA.P_mo_201816 in
theorem OMA.solution : type_of% @OMA.S_mo_201816.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ hp₁ hp₂
    exact mixedNorm_uniform_convex hp₁ hp₂
  · intro p₁ p₂ hp₁ hp₂
    exact modulus_lower_bound hp₁ hp₂
  · intro m n hm hn p₁ p₂ hp₁ hp₂
    exact part3_sharpness hm hn hp₁ hp₂
  · intro m n hm hn p₂ hp₂ ε hε0 hε2
    exact boundary_p1_eq_one hm hn hp₂ hε0 hε2
  · intro m n hm hn p₁ hp₁ ε hε0 hε2
    exact boundary_p2_eq_one hm hn hp₁ hε0 hε2
