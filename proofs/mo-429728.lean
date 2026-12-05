import OMAStatements.S_mo_429728
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.MGFAnalytic

namespace OMA.P_mo_429728

open OMA.S_mo_429728 MeasureTheory ProbabilityTheory Matrix Finset

local instance instIsProbStdGaussianPi (b d : ℕ) :
    IsProbabilityMeasure (stdGaussianPi b d) := by
  unfold stdGaussianPi
  infer_instance

private lemma iadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma isub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) := integral_add hf hg

private lemma int_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x - g x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) := integral_sub hf hg

/-! ### Part 1: Moments and integrability of the 1D standard Gaussian `gaussianReal 0 1` -/

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have hmem : MemLp id ((m + 1 : ℕ) : NNReal) (gaussianReal 0 1) :=
      memLp_id_gaussianReal _
    have hnorm : Integrable (fun x : ℝ => ‖x‖ ^ (m + 1)) (gaussianReal 0 1) := by
      simpa using hmem.integrable_norm_pow (by positivity)
    refine hnorm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp [norm_pow]

private lemma integral_pow_gaussianReal_eq_iteratedDeriv (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 = iteratedDeriv n (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet (id : ℝ → ℝ) (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    trivial
  have h := iteratedDeriv_mgf_zero hmem n
  have hmgf : mgf (id : ℝ → ℝ) (gaussianReal 0 1) = fun t : ℝ => Real.exp (t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]
    ext t
    simp
  rw [hmgf] at h
  simpa using h.symm

private lemma hasDerivAt_exp_half_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t :=
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  exact (h1.exp).congr_deriv (by ring)

private lemma deriv_poly_mul_exp_half_sq (p p' : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t : ℝ => p t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (p' t + t * p t) * Real.exp (t ^ 2 / 2) := by
  ext t
  exact (((hp t).fun_mul (hasDerivAt_exp_half_sq t)).congr_deriv (by ring)).deriv

private lemma integral_pow0_gaussianReal : ∫ x : ℝ, x ^ 0 ∂gaussianReal 0 1 = 1 := by
  simp

private lemma integral_pow1_gaussianReal : ∫ x : ℝ, x ^ 1 ∂gaussianReal 0 1 = 0 := by
  simp [integral_id_gaussianReal]

private lemma integral_pow2_gaussianReal : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [integral_pow_gaussianReal_eq_iteratedDeriv 2, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => t * Real.exp (t ^ 2 / 2) := by
    ext t; exact (hasDerivAt_exp_half_sq t).deriv
  have hd2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    have h := deriv_poly_mul_exp_half_sq (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)
    simpa [sq] using h
  rw [hd1, hd2]
  norm_num

private lemma integral_pow3_gaussianReal : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
  rw [integral_pow_gaussianReal_eq_iteratedDeriv 3, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => t * Real.exp (t ^ 2 / 2) := by
    ext t; exact (hasDerivAt_exp_half_sq t).deriv
  have hd2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    have h := deriv_poly_mul_exp_half_sq (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)
    simpa [sq] using h
  have hd3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    have hp : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := fun t =>
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have h := deriv_poly_mul_exp_half_sq (fun x => 1 + x ^ 2) (fun t => 2 * t) hp
    rw [h]; ext t; ring
  rw [hd1, hd2, hd3]
  norm_num

private lemma integral_pow4_gaussianReal : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [integral_pow_gaussianReal_eq_iteratedDeriv 4, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => t * Real.exp (t ^ 2 / 2) := by
    ext t; exact (hasDerivAt_exp_half_sq t).deriv
  have hd2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    have h := deriv_poly_mul_exp_half_sq (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)
    simpa [sq] using h
  have hd3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    have hp : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := fun t =>
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have h := deriv_poly_mul_exp_half_sq (fun x => 1 + x ^ 2) (fun t => 2 * t) hp
    rw [h]; ext t; ring
  have hd4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    have hp : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 3 * x + x ^ 3) (3 + 3 * t ^ 2) t := fun t =>
      (((hasDerivAt_id t).const_mul 3).fun_add (hasDerivAt_pow 3 t)).congr_deriv (by ring)
    have h := deriv_poly_mul_exp_half_sq (fun x => 3 * x + x ^ 3) (fun t => 3 + 3 * t ^ 2) hp
    rw [h]; ext t; ring
  rw [hd1, hd2, hd3, hd4]
  norm_num

/-! ### Part 2: Product standard Gaussian monomials and Isserlis's theorem -/

private lemma list_prod_eq_fintype_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ι → ℝ) (l : List ι) :
    (l.map ω).prod = ∏ x : ι, ω x ^ l.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.count_cons]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [beq_self_eq_true, ↓reduceIte, pow_succ', mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro x hx
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    have hbeq : (a == x) = false := beq_false_of_ne hxa.symm
    simp [hbeq]

private lemma integrable_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    Integrable (fun ω : ι → ℝ => (l.map ω).prod)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  have heq : (fun ω : ι → ℝ => (l.map ω).prod) =
      (fun ω : ι → ℝ => ∏ x : ι, ω x ^ l.count x) := by
    ext ω; exact list_prod_eq_fintype_prod ω l
  rw [heq]
  exact Integrable.fintype_prod (fun x => integrable_pow_gaussianReal (l.count x))

private lemma integral_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    ∫ ω : ι → ℝ, (l.map ω).prod ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)) =
      ∏ x : ι, ∫ t : ℝ, t ^ l.count x ∂gaussianReal 0 1 := by
  have heq : (fun ω : ι → ℝ => (l.map ω).prod) =
      (fun ω : ι → ℝ => ∏ x : ι, ω x ^ l.count x) := by
    ext ω; exact list_prod_eq_fintype_prod ω l
  rw [heq]
  exact integral_fintype_prod_eq_prod (fun x t => t ^ l.count x)

private lemma prod_gauss_zero_of_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (x : ι) (hx : l.count x = 1 ∨ l.count x = 3) :
    (∏ y : ι, ∫ t : ℝ, t ^ l.count y ∂gaussianReal 0 1) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
  rcases hx with h1 | h3
  · rw [h1, integral_pow1_gaussianReal]
  · rw [h3, integral_pow3_gaussianReal]

private lemma integrable_coord1 {b d : ℕ} (a : Fin b × Fin d) :
    Integrable (fun ω => ω a) (stdGaussianPi b d) := by
  unfold stdGaussianPi
  simpa using integrable_list_prod [a]

private lemma integrable_coord2 {b d : ℕ} (a c : Fin b × Fin d) :
    Integrable (fun ω => ω a * ω c) (stdGaussianPi b d) := by
  unfold stdGaussianPi
  simpa [mul_assoc] using integrable_list_prod [a, c]

private lemma integrable_coord3 {b d : ℕ} (a c e : Fin b × Fin d) :
    Integrable (fun ω => ω a * ω c * ω e) (stdGaussianPi b d) := by
  unfold stdGaussianPi
  have h := integrable_list_prod [a, c, e]
  have heq : (fun ω : (Fin b × Fin d) → ℝ => ([a, c, e].map ω).prod) =
      (fun ω => ω a * ω c * ω e) := by
    ext ω; simp [mul_assoc]
  rwa [heq] at h

private lemma integrable_coord4 {b d : ℕ} (a c e f : Fin b × Fin d) :
    Integrable (fun ω => ω a * ω c * ω e * ω f) (stdGaussianPi b d) := by
  unfold stdGaussianPi
  have h := integrable_list_prod [a, c, e, f]
  have heq : (fun ω : (Fin b × Fin d) → ℝ => ([a, c, e, f].map ω).prod) =
      (fun ω => ω a * ω c * ω e * ω f) := by
    ext ω; simp [mul_assoc]
  rwa [heq] at h

private lemma integral_coord1 {b d : ℕ} (a : Fin b × Fin d) :
    ∫ ω, ω a ∂stdGaussianPi b d = 0 := by
  unfold stdGaussianPi
  have h := integral_list_prod [a]
  have heq : (fun ω : (Fin b × Fin d) → ℝ => ([a].map ω).prod) = (fun ω => ω a) := by ext ω; simp
  rw [heq] at h
  rw [h]
  exact prod_gauss_zero_of_count [a] a (Or.inl (by simp))

private lemma integral_coord2 {b d : ℕ} (a c : Fin b × Fin d) :
    ∫ ω, ω a * ω c ∂stdGaussianPi b d = if a = c then 1 else 0 := by
  unfold stdGaussianPi
  have h := integral_list_prod [a, c]
  have heq : (fun ω : (Fin b × Fin d) → ℝ => ([a, c].map ω).prod) = (fun ω => ω a * ω c) := by
    ext ω; simp
  rw [heq] at h
  rw [h]
  by_cases hac : a = c
  · subst hac
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single a]
    · simp [integral_pow2_gaussianReal]
    · intro x _ hxa
      simp [Ne.symm hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hac, ↓reduceIte]
    refine prod_gauss_zero_of_count [a, c] a (Or.inl ?_)
    simp [Ne.symm hac]

private lemma integral_coord3 {b d : ℕ} (a c e : Fin b × Fin d) :
    ∫ ω, ω a * ω c * ω e ∂stdGaussianPi b d = 0 := by
  unfold stdGaussianPi
  have h := integral_list_prod [a, c, e]
  have heq : (fun ω : (Fin b × Fin d) → ℝ => ([a, c, e].map ω).prod) =
      (fun ω => ω a * ω c * ω e) := by
    ext ω; simp [mul_assoc]
  rw [heq] at h
  rw [h]
  by_cases hac : a = c
  · subst hac
    by_cases hae : a = e
    · subst hae
      exact prod_gauss_zero_of_count [a, a, a] a (Or.inr (by simp))
    · refine prod_gauss_zero_of_count [a, a, e] e (Or.inl ?_)
      simp [hae]
  · by_cases hae : a = e
    · subst hae
      refine prod_gauss_zero_of_count [a, c, a] c (Or.inl ?_)
      simp [hac]
    · refine prod_gauss_zero_of_count [a, c, e] a (Or.inl ?_)
      simp [Ne.symm hac, Ne.symm hae]

private lemma prod_gauss_two_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (a b : ι) (hab : a ≠ b)
    (ha : l.count a = 2) (hb : l.count b = 2)
    (hother : ∀ x, x ≠ a → x ≠ b → l.count x = 0) :
    (∏ x : ι, ∫ t : ℝ, t ^ l.count x ∂gaussianReal 0 1) = 1 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb_mem]
  have hrest : (∏ x ∈ (Finset.univ.erase a).erase b,
      ∫ t : ℝ, t ^ l.count x ∂gaussianReal 0 1) = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [hother x hxa hxb, integral_pow0_gaussianReal]
  rw [ha, hb, integral_pow2_gaussianReal, hrest]
  ring

private lemma integral_coord4 {b d : ℕ} (a b' c d' : Fin b × Fin d) :
    ∫ ω, ω a * ω b' * ω c * ω d' ∂stdGaussianPi b d =
      (if a = b' ∧ c = d' then 1 else 0) +
      (if a = c ∧ b' = d' then 1 else 0) +
      (if a = d' ∧ b' = c then 1 else 0) := by
  unfold stdGaussianPi
  have h := integral_list_prod [a, b', c, d']
  have heq : (fun ω : (Fin b × Fin d) → ℝ => ([a, b', c, d'].map ω).prod) =
      (fun ω => ω a * ω b' * ω c * ω d') := by
    ext ω; simp [mul_assoc]
  rw [heq] at h
  rw [h]
  by_cases hab : a = b'
  · subst hab
    by_cases hcd : c = d'
    · subst hcd
      by_cases hac : a = c
      · subst hac
        simp only [and_self, ↓reduceIte]
        rw [Finset.prod_eq_single a]
        · norm_num [integral_pow4_gaussianReal]
        · intro x _ hxa
          simp [Ne.symm hxa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp only [hac, and_self, ↓reduceIte, add_zero]
        refine prod_gauss_two_pairs [a, a, c, c] a c hac ?_ ?_ ?_
        · simp [Ne.symm hac]
        · simp [hac]
        · intro x hxa hxc
          simp [Ne.symm hxa, Ne.symm hxc]
    · by_cases hac : a = c
      · subst hac
        simp only [hcd, and_false, false_and, ↓reduceIte, add_zero]
        refine prod_gauss_zero_of_count [a, a, a, d'] d' (Or.inl ?_)
        simp [hcd]
      · simp only [hcd, hac, and_false, false_and, ↓reduceIte, add_zero]
        refine prod_gauss_zero_of_count [a, a, c, d'] c (Or.inl ?_)
        simp [hac, Ne.symm hcd]
  · by_cases hac : a = c
    · subst hac
      by_cases hbd : b' = d'
      · subst hbd
        simp only [hab, Ne.symm hab, and_self, ↓reduceIte, zero_add, add_zero]
        refine prod_gauss_two_pairs [a, b', a, b'] a b' hab ?_ ?_ ?_
        · simp [Ne.symm hab]
        · simp [hab]
        · intro x hxa hxb
          simp [Ne.symm hxa, Ne.symm hxb]
      · simp only [hab, hbd, false_and, and_false, ↓reduceIte, zero_add]
        rw [if_neg (by intro ⟨_, h2⟩; exact hab h2.symm)]
        refine prod_gauss_zero_of_count [a, b', a, d'] b' (Or.inl ?_)
        simp [hab, Ne.symm hbd]
    · by_cases had : a = d'
      · subst had
        by_cases hbc : b' = c
        · subst hbc
          simp only [hab, false_and, and_self, ↓reduceIte, zero_add]
          refine prod_gauss_two_pairs [a, b', b', a] a b' hab ?_ ?_ ?_
          · simp [Ne.symm hab]
          · simp [hab]
          · intro x hxa hxb
            simp [Ne.symm hxa, Ne.symm hxb]
        · simp only [hab, hac, hbc, false_and, and_false, ↓reduceIte, zero_add]
          refine prod_gauss_zero_of_count [a, b', c, a] b' (Or.inl ?_)
          simp [hab, Ne.symm hbc]
      · simp only [hab, hac, had, false_and, ↓reduceIte, zero_add]
        refine prod_gauss_zero_of_count [a, b', c, d'] a (Or.inl ?_)
        simp [Ne.symm hab, Ne.symm hac, Ne.symm had]

/-! ### Part 3: Sample vector moments, integrability, and Wishart Frobenius calculations -/

private lemma sampleVec_apply {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (ω : (Fin b × Fin d) → ℝ) (i : Fin b) (p : Fin d) :
    sampleVec μ A ω i p = μ p + ∑ k : Fin d, A p k * ω (i, k) := by
  simp [sampleVec, Matrix.mulVec, dotProduct]

private lemma sampleVec_mul_expand {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (ω : (Fin b × Fin d) → ℝ) (i : Fin b) (p q : Fin d) :
    sampleVec μ A ω i p * sampleVec μ A ω i q =
      μ p * μ q +
      (∑ k : Fin d, (μ p * A q k + μ q * A p k) * ω (i, k)) +
      (∑ k : Fin d, ∑ l : Fin d, A p k * A q l * (ω (i, k) * ω (i, l))) := by
  rw [sampleVec_apply, sampleVec_apply]
  have h1 : μ p * ∑ l : Fin d, A q l * ω (i, l) = ∑ k : Fin d, μ p * A q k * ω (i, k) := by
    rw [Finset.mul_sum]; congr 1; ext k; ring
  have h2 : (∑ k : Fin d, A p k * ω (i, k)) * μ q = ∑ k : Fin d, μ q * A p k * ω (i, k) := by
    rw [Finset.sum_mul]; congr 1; ext k; ring
  have h3 : (∑ k : Fin d, A p k * ω (i, k)) * (∑ l : Fin d, A q l * ω (i, l)) =
      ∑ k : Fin d, ∑ l : Fin d, A p k * A q l * (ω (i, k) * ω (i, l)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h12 : (∑ k : Fin d, μ p * A q k * ω (i, k)) + (∑ k : Fin d, μ q * A p k * ω (i, k)) =
      ∑ k : Fin d, (μ p * A q k + μ q * A p k) * ω (i, k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  calc (μ p + ∑ k : Fin d, A p k * ω (i, k)) * (μ q + ∑ l : Fin d, A q l * ω (i, l))
      = μ p * μ q + (μ p * ∑ l : Fin d, A q l * ω (i, l) +
          (∑ k : Fin d, A p k * ω (i, k)) * μ q) +
          (∑ k : Fin d, A p k * ω (i, k)) * (∑ l : Fin d, A q l * ω (i, l)) := by ring
    _ = _ := by rw [h1, h2, h12, h3]

private lemma integrable_linear {b d : ℕ} (c : Fin d → ℝ) (i : Fin b) :
    Integrable (fun ω => ∑ k : Fin d, c k * ω (i, k)) (stdGaussianPi b d) :=
  integrable_finsetSum _ fun k _ => (integrable_coord1 (i, k)).const_mul (c k)

private lemma integrable_quad {b d : ℕ} (C : Fin d → Fin d → ℝ) (i j : Fin b) :
    Integrable (fun ω => ∑ k : Fin d, ∑ l : Fin d, C k l * (ω (i, k) * ω (j, l)))
      (stdGaussianPi b d) :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_coord2 (i, k) (j, l)).const_mul (C k l)

private lemma integrable_lin_mul_lin {b d : ℕ} (c₁ c₂ : Fin d → ℝ) (i j : Fin b) :
    Integrable (fun ω => (∑ k : Fin d, c₁ k * ω (i, k)) * (∑ l : Fin d, c₂ l * ω (j, l)))
      (stdGaussianPi b d) := by
  have heq : (fun ω : (Fin b × Fin d) → ℝ =>
      (∑ k : Fin d, c₁ k * ω (i, k)) * (∑ l : Fin d, c₂ l * ω (j, l))) =
      fun ω => ∑ k : Fin d, ∑ l : Fin d, (c₁ k * c₂ l) * (ω (i, k) * ω (j, l)) := by
    ext ω
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _; ring
  rw [heq]
  exact integrable_quad (fun k l => c₁ k * c₂ l) i j

private lemma integrable_lin_mul_quad {b d : ℕ} (c : Fin d → ℝ) (C : Fin d → Fin d → ℝ)
    (i j : Fin b) :
    Integrable (fun ω => (∑ k : Fin d, c k * ω (i, k)) *
      (∑ l : Fin d, ∑ m : Fin d, C l m * (ω (j, l) * ω (j, m)))) (stdGaussianPi b d) := by
  have heq : (fun ω : (Fin b × Fin d) → ℝ =>
      (∑ k : Fin d, c k * ω (i, k)) *
      (∑ l : Fin d, ∑ m : Fin d, C l m * (ω (j, l) * ω (j, m)))) =
      fun ω => ∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
        (c k * C l m) * (ω (i, k) * ω (j, l) * ω (j, m)) := by
    ext ω
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun m _ =>
      (integrable_coord3 (i, k) (j, l) (j, m)).const_mul (c k * C l m)

private lemma integrable_quad_mul_quad {b d : ℕ} (C₁ C₂ : Fin d → Fin d → ℝ) (i j : Fin b) :
    Integrable (fun ω =>
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, C₁ k₁ k₂ * (ω (i, k₁) * ω (i, k₂))) *
      (∑ l₁ : Fin d, ∑ l₂ : Fin d, C₂ l₁ l₂ * (ω (j, l₁) * ω (j, l₂)))) (stdGaussianPi b d) := by
  have heq : (fun ω : (Fin b × Fin d) → ℝ =>
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, C₁ k₁ k₂ * (ω (i, k₁) * ω (i, k₂))) *
      (∑ l₁ : Fin d, ∑ l₂ : Fin d, C₂ l₁ l₂ * (ω (j, l₁) * ω (j, l₂)))) =
      fun ω => ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (C₁ k₁ k₂ * C₂ l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (j, l₁) * ω (j, l₂)) := by
    ext ω
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l₂ _; ring
  rw [heq]
  exact integrable_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
    integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
      (integrable_coord4 (i, k₁) (i, k₂) (j, l₁) (j, l₂)).const_mul (C₁ k₁ k₂ * C₂ l₁ l₂)

private lemma integral_linear {b d : ℕ} (c : Fin d → ℝ) (i : Fin b) :
    ∫ ω, (∑ k : Fin d, c k * ω (i, k)) ∂stdGaussianPi b d = 0 := by
  rw [integral_finsetSum _ fun k _ => (integrable_coord1 (i, k)).const_mul (c k)]
  apply Finset.sum_eq_zero
  intro k _
  rw [integral_const_mul, integral_coord1, mul_zero]

private lemma integral_quad_same {b d : ℕ} (C : Fin d → Fin d → ℝ) (i : Fin b) :
    ∫ ω, (∑ k : Fin d, ∑ l : Fin d, C k l * (ω (i, k) * ω (i, l))) ∂stdGaussianPi b d =
      ∑ k : Fin d, C k k := by
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_coord2 (i, k) (i, l)).const_mul (C k l)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ fun l _ => (integrable_coord2 (i, k) (i, l)).const_mul (C k l)]
  simp_rw [integral_const_mul, integral_coord2]
  simp

private lemma integral_lin_mul_lin {b d : ℕ} (c₁ c₂ : Fin d → ℝ) (i j : Fin b) :
    ∫ ω, (∑ k : Fin d, c₁ k * ω (i, k)) * (∑ l : Fin d, c₂ l * ω (j, l)) ∂stdGaussianPi b d =
      if i = j then ∑ k : Fin d, c₁ k * c₂ k else 0 := by
  have heq : (fun ω : (Fin b × Fin d) → ℝ =>
      (∑ k : Fin d, c₁ k * ω (i, k)) * (∑ l : Fin d, c₂ l * ω (j, l))) =
      fun ω => ∑ k : Fin d, ∑ l : Fin d, (c₁ k * c₂ l) * (ω (i, k) * ω (j, l)) := by
    ext ω
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _; ring
  rw [heq, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_coord2 (i, k) (j, l)).const_mul (c₁ k * c₂ l)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    apply Finset.sum_congr rfl; intro k _
    rw [integral_finsetSum _ fun l _ => (integrable_coord2 (i, k) (i, l)).const_mul (c₁ k * c₂ l)]
    simp_rw [integral_const_mul, integral_coord2]
    simp
  · simp only [hij, ↓reduceIte]
    apply Finset.sum_eq_zero; intro k _
    rw [integral_finsetSum _ fun l _ => (integrable_coord2 (i, k) (j, l)).const_mul (c₁ k * c₂ l)]
    apply Finset.sum_eq_zero; intro l _
    rw [integral_const_mul, integral_coord2]
    have hne : (i, k) ≠ (j, l) := fun h => hij (congrArg Prod.fst h)
    simp [hne]

private lemma integral_lin_mul_quad {b d : ℕ} (c : Fin d → ℝ) (C : Fin d → Fin d → ℝ)
    (i j : Fin b) :
    ∫ ω, (∑ k : Fin d, c k * ω (i, k)) *
      (∑ l : Fin d, ∑ m : Fin d, C l m * (ω (j, l) * ω (j, m))) ∂stdGaussianPi b d = 0 := by
  have heq : (fun ω : (Fin b × Fin d) → ℝ =>
      (∑ k : Fin d, c k * ω (i, k)) *
      (∑ l : Fin d, ∑ m : Fin d, C l m * (ω (j, l) * ω (j, m)))) =
      fun ω => ∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
        (c k * C l m) * (ω (i, k) * ω (j, l) * ω (j, m)) := by
    ext ω
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [heq]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun m _ =>
      (integrable_coord3 (i, k) (j, l) (j, m)).const_mul (c k * C l m)]
  apply Finset.sum_eq_zero; intro k _
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ =>
    (integrable_coord3 (i, k) (j, l) (j, m)).const_mul (c k * C l m)]
  apply Finset.sum_eq_zero; intro l _
  rw [integral_finsetSum _ fun m _ =>
    (integrable_coord3 (i, k) (j, l) (j, m)).const_mul (c k * C l m)]
  apply Finset.sum_eq_zero; intro m _
  rw [integral_const_mul, integral_coord3, mul_zero]

private lemma integral_quad_mul_quad_ne {b d : ℕ} (C₁ C₂ : Fin d → Fin d → ℝ)
    {i j : Fin b} (hij : i ≠ j) :
    ∫ ω, (∑ k₁ : Fin d, ∑ k₂ : Fin d, C₁ k₁ k₂ * (ω (i, k₁) * ω (i, k₂))) *
      (∑ l₁ : Fin d, ∑ l₂ : Fin d, C₂ l₁ l₂ * (ω (j, l₁) * ω (j, l₂))) ∂stdGaussianPi b d =
      (∑ k : Fin d, C₁ k k) * (∑ l : Fin d, C₂ l l) := by
  have heq : (fun ω : (Fin b × Fin d) → ℝ =>
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, C₁ k₁ k₂ * (ω (i, k₁) * ω (i, k₂))) *
      (∑ l₁ : Fin d, ∑ l₂ : Fin d, C₂ l₁ l₂ * (ω (j, l₁) * ω (j, l₂)))) =
      fun ω => ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (C₁ k₁ k₂ * C₂ l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (j, l₁) * ω (j, l₂)) := by
    ext ω
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l₂ _; ring
  rw [heq]
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
    integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
      (integrable_coord4 (i, k₁) (i, k₂) (j, l₁) (j, l₂)).const_mul (C₁ k₁ k₂ * C₂ l₁ l₂)]
  have hinner : ∀ k₁ : Fin d,
      (∫ ω, (∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (C₁ k₁ k₂ * C₂ l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (j, l₁) * ω (j, l₂)))
        ∂stdGaussianPi b d) = C₁ k₁ k₁ * (∑ l : Fin d, C₂ l l) := by
    intro k₁
    rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun l₁ _ =>
      integrable_finsetSum _ fun l₂ _ =>
        (integrable_coord4 (i, k₁) (i, k₂) (j, l₁) (j, l₂)).const_mul (C₁ k₁ k₂ * C₂ l₁ l₂)]
    have h2 : ∀ k₂ : Fin d,
        (∫ ω, (∑ l₁ : Fin d, ∑ l₂ : Fin d,
          (C₁ k₁ k₂ * C₂ l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (j, l₁) * ω (j, l₂)))
          ∂stdGaussianPi b d) = if k₁ = k₂ then C₁ k₁ k₂ * (∑ l : Fin d, C₂ l l) else 0 := by
      intro k₂
      rw [integral_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
        (integrable_coord4 (i, k₁) (i, k₂) (j, l₁) (j, l₂)).const_mul (C₁ k₁ k₂ * C₂ l₁ l₂)]
      have h3 : ∀ l₁ : Fin d,
          (∫ ω, (∑ l₂ : Fin d,
            (C₁ k₁ k₂ * C₂ l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (j, l₁) * ω (j, l₂)))
            ∂stdGaussianPi b d) = if k₁ = k₂ then C₁ k₁ k₂ * C₂ l₁ l₁ else 0 := by
        intro l₁
        rw [integral_finsetSum _ fun l₂ _ =>
          (integrable_coord4 (i, k₁) (i, k₂) (j, l₁) (j, l₂)).const_mul (C₁ k₁ k₂ * C₂ l₁ l₂)]
        simp_rw [integral_const_mul, integral_coord4]
        have hne2 : ∀ l₂ : Fin d, ((i, k₁) = (j, l₂)) = False := fun _ =>
          eq_false (fun h => hij (congrArg Prod.fst h))
        simp [hne2]
        by_cases hk : k₁ = k₂ <;> simp [hk]
      simp_rw [h3]
      by_cases hk : k₁ = k₂
      · simp [hk, Finset.mul_sum]
      · simp [hk]
    simp_rw [h2]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_mul]

private lemma integral_quad_sq_symm {b d : ℕ} (B : Fin d → Fin d → ℝ)
    (hB : ∀ k l, B k l = B l k) (i : Fin b) :
    ∫ ω, (∑ k₁ : Fin d, ∑ k₂ : Fin d, B k₁ k₂ * (ω (i, k₁) * ω (i, k₂))) *
      (∑ l₁ : Fin d, ∑ l₂ : Fin d, B l₁ l₂ * (ω (i, l₁) * ω (i, l₂))) ∂stdGaussianPi b d =
      (∑ k : Fin d, B k k) ^ 2 + 2 * ∑ k : Fin d, ∑ l : Fin d, (B k l) ^ 2 := by
  have heq : (fun ω : (Fin b × Fin d) → ℝ =>
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, B k₁ k₂ * (ω (i, k₁) * ω (i, k₂))) *
      (∑ l₁ : Fin d, ∑ l₂ : Fin d, B l₁ l₂ * (ω (i, l₁) * ω (i, l₂)))) =
      fun ω => ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (B k₁ k₂ * B l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (i, l₁) * ω (i, l₂)) := by
    ext ω
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l₂ _; ring
  rw [heq]
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
    integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
      (integrable_coord4 (i, k₁) (i, k₂) (i, l₁) (i, l₂)).const_mul (B k₁ k₂ * B l₁ l₂)]
  have hinner : ∀ k₁ : Fin d,
      (∫ ω, (∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (B k₁ k₂ * B l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (i, l₁) * ω (i, l₂)))
        ∂stdGaussianPi b d) =
      B k₁ k₁ * (∑ l : Fin d, B l l) + 2 * ∑ k₂ : Fin d, (B k₁ k₂) ^ 2 := by
    intro k₁
    rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun l₁ _ =>
      integrable_finsetSum _ fun l₂ _ =>
        (integrable_coord4 (i, k₁) (i, k₂) (i, l₁) (i, l₂)).const_mul (B k₁ k₂ * B l₁ l₂)]
    have h2 : ∀ k₂ : Fin d,
        (∫ ω, (∑ l₁ : Fin d, ∑ l₂ : Fin d,
          (B k₁ k₂ * B l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (i, l₁) * ω (i, l₂)))
          ∂stdGaussianPi b d) =
        (if k₁ = k₂ then B k₁ k₂ * (∑ l : Fin d, B l l) else 0) + 2 * (B k₁ k₂) ^ 2 := by
      intro k₂
      rw [integral_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
        (integrable_coord4 (i, k₁) (i, k₂) (i, l₁) (i, l₂)).const_mul (B k₁ k₂ * B l₁ l₂)]
      have h3 : ∀ l₁ : Fin d,
          (∫ ω, (∑ l₂ : Fin d,
            (B k₁ k₂ * B l₁ l₂) * (ω (i, k₁) * ω (i, k₂) * ω (i, l₁) * ω (i, l₂)))
            ∂stdGaussianPi b d) =
          (if k₁ = k₂ then B k₁ k₂ * B l₁ l₁ else 0) +
          (if k₁ = l₁ then B k₁ k₂ * B l₁ k₂ else 0) +
          (if k₂ = l₁ then B k₁ k₂ * B l₁ k₁ else 0) := by
        intro l₁
        rw [integral_finsetSum _ fun l₂ _ =>
          (integrable_coord4 (i, k₁) (i, k₂) (i, l₁) (i, l₂)).const_mul (B k₁ k₂ * B l₁ l₂)]
        simp_rw [integral_const_mul, integral_coord4]
        simp only [Prod.mk.injEq, true_and, mul_add, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · by_cases hk : k₁ = k₂ <;> simp [hk]
          · by_cases hk : k₁ = l₁ <;> simp [hk]
        · by_cases hk : k₂ = l₁
          · subst hk
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single k₁]
            · simp
            · intro l₂ _ hl₂
              simp [hl₂.symm]
            · intro hk1; exact absurd (Finset.mem_univ k₁) hk1
          · simp only [hk, ↓reduceIte]
            apply Finset.sum_eq_zero; intro l₂ _
            simp
      simp_rw [h3, Finset.sum_add_distrib]
      have hs1 : (∑ l₁ : Fin d, if k₁ = k₂ then B k₁ k₂ * B l₁ l₁ else 0) =
          if k₁ = k₂ then B k₁ k₂ * (∑ l : Fin d, B l l) else 0 := by
        by_cases hk : k₁ = k₂ <;> simp [hk, Finset.mul_sum]
      have hs2 : (∑ l₁ : Fin d, if k₁ = l₁ then B k₁ k₂ * B l₁ k₂ else 0) = (B k₁ k₂) ^ 2 := by
        simp [sq]
      have hs3 : (∑ l₁ : Fin d, if k₂ = l₁ then B k₁ k₂ * B l₁ k₁ else 0) = (B k₁ k₂) ^ 2 := by
        simp [hB k₂ k₁, sq]
      rw [hs1, hs2, hs3]
      ring
    simp_rw [h2, Finset.sum_add_distrib]
    simp [Finset.mul_sum]
  simp_rw [hinner, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma integrable_sampleVec_mul {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin b) (p q : Fin d) :
    Integrable (fun ω => sampleVec μ A ω i p * sampleVec μ A ω i q) (stdGaussianPi b d) := by
  have heq : (fun ω => sampleVec μ A ω i p * sampleVec μ A ω i q) =
      fun ω => μ p * μ q +
        (∑ k : Fin d, (μ p * A q k + μ q * A p k) * ω (i, k)) +
        (∑ k : Fin d, ∑ l : Fin d, A p k * A q l * (ω (i, k) * ω (i, l))) := by
    ext ω; exact sampleVec_mul_expand μ A ω i p q
  rw [heq]
  exact ((integrable_const _).add (integrable_linear _ i)).add (integrable_quad _ i i)

private lemma integral_sampleVec_mul {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin b) (p q : Fin d) :
    ∫ ω, sampleVec μ A ω i p * sampleVec μ A ω i q ∂stdGaussianPi b d = secondMoment μ A p q := by
  have heq : (fun ω => sampleVec μ A ω i p * sampleVec μ A ω i q) =
      fun ω => μ p * μ q +
        (∑ k : Fin d, (μ p * A q k + μ q * A p k) * ω (i, k)) +
        (∑ k : Fin d, ∑ l : Fin d, A p k * A q l * (ω (i, k) * ω (i, l))) := by
    ext ω; exact sampleVec_mul_expand μ A ω i p q
  rw [heq]
  have h1 : Integrable (fun _ : (Fin b × Fin d) → ℝ => μ p * μ q) (stdGaussianPi b d) :=
    integrable_const _
  have h2 := integrable_linear (b := b) (fun k => μ p * A q k + μ q * A p k) i
  have h3 := integrable_quad (b := b) (fun k l => A p k * A q l) i i
  rw [int_add (iadd h1 h2) h3, int_add h1 h2, integral_const, integral_linear,
    integral_quad_same]
  simp only [probReal_univ, one_smul, add_zero, secondMoment, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply]
  ring

private lemma integrable_sampleVec_quad {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin b) (p q : Fin d) :
    Integrable (fun ω => sampleVec μ A ω i p * sampleVec μ A ω i q *
      (sampleVec μ A ω j p * sampleVec μ A ω j q)) (stdGaussianPi b d) := by
  let c₀ : ℝ := μ p * μ q
  let c₁ : Fin d → ℝ := fun k => μ p * A q k + μ q * A p k
  let C₂ : Fin d → Fin d → ℝ := fun k l => A p k * A q l
  let Li : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, c₁ k * ω (i, k)
  let Lj : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, c₁ k * ω (j, k)
  let Qi : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, ∑ l : Fin d, C₂ k l * (ω (i, k) * ω (i, l))
  let Qj : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, ∑ l : Fin d, C₂ k l * (ω (j, k) * ω (j, l))
  have heq : (fun ω => sampleVec μ A ω i p * sampleVec μ A ω i q *
      (sampleVec μ A ω j p * sampleVec μ A ω j q)) =
      fun ω => c₀ * c₀ + c₀ * Lj ω + c₀ * Qj ω + c₀ * Li ω + Li ω * Lj ω +
        Li ω * Qj ω + c₀ * Qi ω + Lj ω * Qi ω + Qi ω * Qj ω := by
    ext ω
    rw [sampleVec_mul_expand μ A ω i p q, sampleVec_mul_expand μ A ω j p q]
    change (c₀ + Li ω + Qi ω) * (c₀ + Lj ω + Qj ω) = _
    ring
  rw [heq]
  have i1 : Integrable (fun _ : (Fin b × Fin d) → ℝ => c₀ * c₀) (stdGaussianPi b d) := integrable_const _
  have i2 : Integrable (fun ω => c₀ * Lj ω) (stdGaussianPi b d) := (integrable_linear c₁ j).const_mul c₀
  have i3 : Integrable (fun ω => c₀ * Qj ω) (stdGaussianPi b d) := (integrable_quad C₂ j j).const_mul c₀
  have i4 : Integrable (fun ω => c₀ * Li ω) (stdGaussianPi b d) := (integrable_linear c₁ i).const_mul c₀
  have i5 : Integrable (fun ω => Li ω * Lj ω) (stdGaussianPi b d) := integrable_lin_mul_lin c₁ c₁ i j
  have i6 : Integrable (fun ω => Li ω * Qj ω) (stdGaussianPi b d) := integrable_lin_mul_quad c₁ C₂ i j
  have i7 : Integrable (fun ω => c₀ * Qi ω) (stdGaussianPi b d) := (integrable_quad C₂ i i).const_mul c₀
  have i8 : Integrable (fun ω => Lj ω * Qi ω) (stdGaussianPi b d) := integrable_lin_mul_quad c₁ C₂ j i
  have i9 : Integrable (fun ω => Qi ω * Qj ω) (stdGaussianPi b d) := integrable_quad_mul_quad C₂ C₂ i j
  exact (((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9

private lemma integral_sampleVec_quad_ne {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    {i j : Fin b} (hij : i ≠ j) (p q : Fin d) :
    ∫ ω, sampleVec μ A ω i p * sampleVec μ A ω i q *
      (sampleVec μ A ω j p * sampleVec μ A ω j q) ∂stdGaussianPi b d =
      (secondMoment μ A p q) ^ 2 := by
  let c₀ : ℝ := μ p * μ q
  let c₁ : Fin d → ℝ := fun k => μ p * A q k + μ q * A p k
  let C₂ : Fin d → Fin d → ℝ := fun k l => A p k * A q l
  let Li : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, c₁ k * ω (i, k)
  let Lj : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, c₁ k * ω (j, k)
  let Qi : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, ∑ l : Fin d, C₂ k l * (ω (i, k) * ω (i, l))
  let Qj : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, ∑ l : Fin d, C₂ k l * (ω (j, k) * ω (j, l))
  have heq : (fun ω => sampleVec μ A ω i p * sampleVec μ A ω i q *
      (sampleVec μ A ω j p * sampleVec μ A ω j q)) =
      fun ω => c₀ * c₀ + c₀ * Lj ω + c₀ * Qj ω + c₀ * Li ω + Li ω * Lj ω +
        Li ω * Qj ω + c₀ * Qi ω + Lj ω * Qi ω + Qi ω * Qj ω := by
    ext ω
    rw [sampleVec_mul_expand μ A ω i p q, sampleVec_mul_expand μ A ω j p q]
    change (c₀ + Li ω + Qi ω) * (c₀ + Lj ω + Qj ω) = _
    ring
  rw [heq]
  have i1 : Integrable (fun _ : (Fin b × Fin d) → ℝ => c₀ * c₀) (stdGaussianPi b d) := integrable_const _
  have i2 : Integrable (fun ω => c₀ * Lj ω) (stdGaussianPi b d) := (integrable_linear c₁ j).const_mul c₀
  have i3 : Integrable (fun ω => c₀ * Qj ω) (stdGaussianPi b d) := (integrable_quad C₂ j j).const_mul c₀
  have i4 : Integrable (fun ω => c₀ * Li ω) (stdGaussianPi b d) := (integrable_linear c₁ i).const_mul c₀
  have i5 : Integrable (fun ω => Li ω * Lj ω) (stdGaussianPi b d) := integrable_lin_mul_lin c₁ c₁ i j
  have i6 : Integrable (fun ω => Li ω * Qj ω) (stdGaussianPi b d) := integrable_lin_mul_quad c₁ C₂ i j
  have i7 : Integrable (fun ω => c₀ * Qi ω) (stdGaussianPi b d) := (integrable_quad C₂ i i).const_mul c₀
  have i8 : Integrable (fun ω => Lj ω * Qi ω) (stdGaussianPi b d) := integrable_lin_mul_quad c₁ C₂ j i
  have i9 : Integrable (fun ω => Qi ω * Qj ω) (stdGaussianPi b d) := integrable_quad_mul_quad C₂ C₂ i j
  rw [int_add (iadd (iadd (iadd (iadd (iadd (iadd (iadd i1 i2) i3) i4) i5) i6) i7) i8) i9,
      int_add (iadd (iadd (iadd (iadd (iadd (iadd i1 i2) i3) i4) i5) i6) i7) i8,
      int_add (iadd (iadd (iadd (iadd (iadd i1 i2) i3) i4) i5) i6) i7,
      int_add (iadd (iadd (iadd (iadd i1 i2) i3) i4) i5) i6,
      int_add (iadd (iadd (iadd i1 i2) i3) i4) i5,
      int_add (iadd (iadd i1 i2) i3) i4,
      int_add (iadd i1 i2) i3,
      int_add i1 i2]
  have e1 : ∫ _ : (Fin b × Fin d) → ℝ, c₀ * c₀ ∂stdGaussianPi b d = c₀ * c₀ := by
    simp [integral_const]
  have e2 : ∫ ω, c₀ * Lj ω ∂stdGaussianPi b d = 0 := by
    rw [integral_const_mul, integral_linear, mul_zero]
  have e3 : ∫ ω, c₀ * Qj ω ∂stdGaussianPi b d = c₀ * ∑ k : Fin d, C₂ k k := by
    rw [integral_const_mul, integral_quad_same]
  have e4 : ∫ ω, c₀ * Li ω ∂stdGaussianPi b d = 0 := by
    rw [integral_const_mul, integral_linear, mul_zero]
  have e5 : ∫ ω, Li ω * Lj ω ∂stdGaussianPi b d = 0 := by
    rw [integral_lin_mul_lin, if_neg hij]
  have e6 : ∫ ω, Li ω * Qj ω ∂stdGaussianPi b d = 0 := integral_lin_mul_quad c₁ C₂ i j
  have e7 : ∫ ω, c₀ * Qi ω ∂stdGaussianPi b d = c₀ * ∑ k : Fin d, C₂ k k := by
    rw [integral_const_mul, integral_quad_same]
  have e8 : ∫ ω, Lj ω * Qi ω ∂stdGaussianPi b d = 0 := integral_lin_mul_quad c₁ C₂ j i
  have e9 : ∫ ω, Qi ω * Qj ω ∂stdGaussianPi b d = (∑ k : Fin d, C₂ k k) * (∑ l : Fin d, C₂ l l) :=
    integral_quad_mul_quad_ne C₂ C₂ hij
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  simp only [secondMoment, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, c₀, C₂]
  ring

private lemma trace_cov_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * Aᵀ).trace = ∑ k : Fin d, ∑ p : Fin d, A p k * A p k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma trace_cov_sq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ((A * Aᵀ) * (A * Aᵀ)).trace =
      ∑ k : Fin d, ∑ l : Fin d, (∑ p : Fin d, A p k * A p l) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc ∑ p : Fin d, ∑ q : Fin d, (∑ k : Fin d, A p k * A q k) * (∑ l : Fin d, A q l * A p l)
      = ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d, ∑ l : Fin d, A p k * A q k * (A q l * A p l) := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
    _ = ∑ k : Fin d, ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d, A p k * A p l * (A q k * A q l) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext q
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        conv_lhs =>
          arg 2; ext q
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        ring
    _ = ∑ k : Fin d, ∑ l : Fin d, (∑ p : Fin d, A p k * A p l) * (∑ q : Fin d, A q k * A q l) := by
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum]

private lemma dotProduct_cov_mulVec_eq {d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    dotProduct μ ((A * Aᵀ).mulVec μ) = ∑ k : Fin d, (∑ p : Fin d, A p k * μ p) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc ∑ p : Fin d, μ p * ∑ q : Fin d, (∑ k : Fin d, A p k * A q k) * μ q
      = ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d, μ p * (A p k * A q k * μ q) := by
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k : Fin d, ∑ p : Fin d, ∑ q : Fin d, A p k * μ p * (A q k * μ q) := by
        conv_lhs =>
          arg 2; ext p
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        ring
    _ = ∑ k : Fin d, (∑ p : Fin d, A p k * μ p) * (∑ q : Fin d, A q k * μ q) := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum]

private lemma integral_sampleVec_diag {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin b) :
    ∫ ω, (∑ p : Fin d, ∑ q : Fin d,
      sampleVec μ A ω i p * sampleVec μ A ω i q *
      (sampleVec μ A ω i p * sampleVec μ A ω i q)) ∂stdGaussianPi b d =
      ((A * Aᵀ).trace + ∑ j : Fin d, (μ j) ^ 2) ^ 2 +
        2 * ((A * Aᵀ) * (A * Aᵀ)).trace + 4 * dotProduct μ ((A * Aᵀ).mulVec μ) := by
  let m : ℝ := ∑ p : Fin d, (μ p) ^ 2
  let w : Fin d → ℝ := fun k => ∑ p : Fin d, A p k * μ p
  let B : Fin d → Fin d → ℝ := fun k l => ∑ p : Fin d, A p k * A p l
  let L : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, w k * ω (i, k)
  let Q : ((Fin b × Fin d) → ℝ) → ℝ := fun ω => ∑ k : Fin d, ∑ l : Fin d, B k l * (ω (i, k) * ω (i, l))
  have hnorm_sq : ∀ ω : (Fin b × Fin d) → ℝ,
      (∑ p : Fin d, (sampleVec μ A ω i p) ^ 2) = m + 2 * L ω + Q ω := by
    intro ω
    have h1 : ∀ p : Fin d, (sampleVec μ A ω i p) ^ 2 =
        (μ p) ^ 2 + 2 * ∑ k : Fin d, (A p k * μ p) * ω (i, k) +
        ∑ k : Fin d, ∑ l : Fin d, (A p k * A p l) * (ω (i, k) * ω (i, l)) := by
      intro p
      have h := sampleVec_mul_expand μ A ω i p p
      rw [← sq] at h
      rw [h]
      have hlin : (∑ k : Fin d, (μ p * A p k + μ p * A p k) * ω (i, k)) =
          2 * ∑ k : Fin d, (A p k * μ p) * ω (i, k) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hlin, sq]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.sum_mul]
  have hfun : (fun ω : (Fin b × Fin d) → ℝ =>
      ∑ p : Fin d, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q *
        (sampleVec μ A ω i p * sampleVec μ A ω i q)) =
      fun ω => m ^ 2 + 4 * m * L ω + 2 * m * Q ω + 4 * (L ω * L ω) +
        4 * (L ω * Q ω) + Q ω * Q ω := by
    ext ω
    have hsq : (∑ p : Fin d, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q *
        (sampleVec μ A ω i p * sampleVec μ A ω i q)) =
        (∑ p : Fin d, (sampleVec μ A ω i p) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _; ring
    rw [hsq, hnorm_sq ω]
    ring
  rw [hfun]
  have i1 : Integrable (fun _ : (Fin b × Fin d) → ℝ => m ^ 2) (stdGaussianPi b d) := integrable_const _
  have i2 : Integrable (fun ω => 4 * m * L ω) (stdGaussianPi b d) := (integrable_linear w i).const_mul (4 * m)
  have i3 : Integrable (fun ω => 2 * m * Q ω) (stdGaussianPi b d) := (integrable_quad B i i).const_mul (2 * m)
  have i4 : Integrable (fun ω => 4 * (L ω * L ω)) (stdGaussianPi b d) := (integrable_lin_mul_lin w w i i).const_mul 4
  have i5 : Integrable (fun ω => 4 * (L ω * Q ω)) (stdGaussianPi b d) := (integrable_lin_mul_quad w B i i).const_mul 4
  have i6 : Integrable (fun ω => Q ω * Q ω) (stdGaussianPi b d) := integrable_quad_mul_quad B B i i
  rw [int_add (iadd (iadd (iadd (iadd i1 i2) i3) i4) i5) i6,
      int_add (iadd (iadd (iadd i1 i2) i3) i4) i5,
      int_add (iadd (iadd i1 i2) i3) i4,
      int_add (iadd i1 i2) i3,
      int_add i1 i2]
  have e1 : ∫ _ : (Fin b × Fin d) → ℝ, m ^ 2 ∂stdGaussianPi b d = m ^ 2 := by simp [integral_const]
  have e2 : ∫ ω, 4 * m * L ω ∂stdGaussianPi b d = 0 := by
    rw [integral_const_mul, integral_linear, mul_zero]
  have e3 : ∫ ω, 2 * m * Q ω ∂stdGaussianPi b d = 2 * m * ∑ k : Fin d, B k k := by
    rw [integral_const_mul, integral_quad_same]
  have e4 : ∫ ω, 4 * (L ω * L ω) ∂stdGaussianPi b d = 4 * ∑ k : Fin d, (w k) ^ 2 := by
    rw [integral_const_mul, integral_lin_mul_lin]
    simp [sq]
  have e5 : ∫ ω, 4 * (L ω * Q ω) ∂stdGaussianPi b d = 0 := by
    rw [integral_const_mul, integral_lin_mul_quad, mul_zero]
  have hB_symm : ∀ k l, B k l = B l k := fun k l => by
    simp only [B]; apply Finset.sum_congr rfl; intro p _; ring
  have e6 : ∫ ω, Q ω * Q ω ∂stdGaussianPi b d =
      (∑ k : Fin d, B k k) ^ 2 + 2 * ∑ k : Fin d, ∑ l : Fin d, (B k l) ^ 2 :=
    integral_quad_sq_symm B hB_symm i
  rw [e1, e2, e3, e4, e5, e6, trace_cov_eq, trace_cov_sq_eq, dotProduct_cov_mulVec_eq]
  change m ^ 2 + 0 + 2 * m * (∑ k : Fin d, B k k) + 4 * (∑ k : Fin d, (w k) ^ 2) + 0 +
      ((∑ k : Fin d, B k k) ^ 2 + 2 * ∑ k : Fin d, ∑ l : Fin d, (B k l) ^ 2) =
      ((∑ k : Fin d, B k k) + m) ^ 2 + 2 * (∑ k : Fin d, ∑ l : Fin d, (B k l) ^ 2) +
      4 * (∑ k : Fin d, (w k) ^ 2)
  ring

private lemma fB_expand {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (ω : (Fin b × Fin d) → ℝ) :
    fB b μ A ω = (1 / (b : ℝ) ^ 2) *
      ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin d, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q *
        (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
  unfold fB frobSq empiricalSecondMoment
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have h1 : ∀ p q : Fin d,
      ((1 / (b : ℝ)) * ∑ i : Fin b, sampleVec μ A ω i p * sampleVec μ A ω i q) ^ 2 =
      (1 / (b : ℝ) ^ 2) * ∑ i : Fin b, ∑ j : Fin b,
        sampleVec μ A ω i p * sampleVec μ A ω i q *
        (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
    intro p q
    have hinv : (1 / (b : ℝ)) ^ 2 = 1 / (b : ℝ) ^ 2 := by ring
    rw [mul_pow, hinv]
    congr 1
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  simp_rw [h1]
  have hpull : (∑ p : Fin d, ∑ q : Fin d, (1 / (b : ℝ) ^ 2) *
      ∑ i : Fin b, ∑ j : Fin b,
        sampleVec μ A ω i p * sampleVec μ A ω i q * (sampleVec μ A ω j p * sampleVec μ A ω j q)) =
      (1 / (b : ℝ) ^ 2) * ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin b, ∑ j : Fin b,
        sampleVec μ A ω i p * sampleVec μ A ω i q * (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
  rw [hpull]
  congr 1
  calc ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin b, ∑ j : Fin b,
        sampleVec μ A ω i p * sampleVec μ A ω i q * (sampleVec μ A ω j p * sampleVec μ A ω j q)
      = ∑ p : Fin d, ∑ i : Fin b, ∑ q : Fin d, ∑ j : Fin b,
        sampleVec μ A ω i p * sampleVec μ A ω i q * (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
          apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
    _ = ∑ i : Fin b, ∑ p : Fin d, ∑ q : Fin d, ∑ j : Fin b,
        sampleVec μ A ω i p * sampleVec μ A ω i q * (sampleVec μ A ω j p * sampleVec μ A ω j q) :=
          Finset.sum_comm
    _ = ∑ i : Fin b, ∑ p : Fin d, ∑ j : Fin b, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q * (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
    _ = ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin d, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q * (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]

private lemma integrable_fB {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fB b μ A) (stdGaussianPi b d) := by
  have heq : fB b μ A = fun ω => (1 / (b : ℝ) ^ 2) *
      ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin d, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q *
        (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
    ext ω; exact fB_expand μ A ω
  rw [heq]
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      integrable_sampleVec_quad μ A i j p q).const_mul _

/-! ### Part 4: Main Wishart Frobenius identities and Jensen bound -/

private lemma claim1 (d : ℕ) (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d =
      ((A * Aᵀ).trace + ∑ j : Fin d, (μ j) ^ 2) ^ 2 +
        2 * ((A * Aᵀ) * (A * Aᵀ)).trace + 4 * dotProduct μ ((A * Aᵀ).mulVec μ) := by
  have heq : fB 1 μ A = fun ω => ∑ p : Fin d, ∑ q : Fin d,
      sampleVec μ A ω 0 p * sampleVec μ A ω 0 q *
      (sampleVec μ A ω 0 p * sampleVec μ A ω 0 q) := by
    ext ω
    rw [fB_expand]
    simp
  rw [heq]
  exact integral_sampleVec_diag μ A 0

private lemma claim2 (b d : ℕ) (hb : 0 < b) (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, fB b μ A ω ∂stdGaussianPi b d =
      (1 / (b : ℝ)) * (∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) +
        (((b : ℝ) - 1) / (b : ℝ)) * frobSq (secondMoment μ A) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have heq : fB b μ A = fun ω => (1 / (b : ℝ) ^ 2) *
      ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin d, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q *
        (sampleVec μ A ω j p * sampleVec μ A ω j q) := by
    ext ω; exact fB_expand μ A ω
  rw [heq, integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      integrable_sampleVec_quad μ A i j p q]
  have hrow : ∀ i : Fin b,
      (∫ ω, (∑ j : Fin b, ∑ p : Fin d, ∑ q : Fin d,
        sampleVec μ A ω i p * sampleVec μ A ω i q *
        (sampleVec μ A ω j p * sampleVec μ A ω j q)) ∂stdGaussianPi b d) =
      (∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) +
        ((b : ℝ) - 1) * frobSq (secondMoment μ A) := by
    intro i
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun q _ => integrable_sampleVec_quad μ A i j p q]
    have hterm : ∀ j : Fin b,
        (∫ ω, (∑ p : Fin d, ∑ q : Fin d,
          sampleVec μ A ω i p * sampleVec μ A ω i q *
          (sampleVec μ A ω j p * sampleVec μ A ω j q)) ∂stdGaussianPi b d) =
        if i = j then ∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d else frobSq (secondMoment μ A) := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, claim1]
        exact integral_sampleVec_diag μ A i
      · simp only [hij, ↓reduceIte]
        rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          integrable_sampleVec_quad μ A i j p q]
        unfold frobSq
        apply Finset.sum_congr rfl; intro p _
        rw [integral_finsetSum _ fun q _ => integrable_sampleVec_quad μ A i j p q]
        apply Finset.sum_congr rfl; intro q _
        exact integral_sampleVec_quad_ne μ A hij p q
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : (∑ j ∈ Finset.univ.erase i,
        if i = j then ∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d else frobSq (secondMoment μ A)) =
        ((b : ℝ) - 1) * frobSq (secondMoment μ A) := by
      have hconst : ∀ j ∈ Finset.univ.erase i,
          (if i = j then ∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d else frobSq (secondMoment μ A)) =
          frobSq (secondMoment μ A) := by
        intro j hj
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hb, Nat.cast_one]
    rw [herase]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hb_ne]

private lemma frobSq_cov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobSq (A * Aᵀ) = ((A * Aᵀ) * (A * Aᵀ)).trace := by
  unfold frobSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  congr 1
  apply Finset.sum_congr rfl; intro k _
  ring

private lemma claim3 (b d : ℕ) (hb : 0 < b) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, fB b 0 A ω ∂stdGaussianPi b d =
      (((b : ℝ) + 1) / (b : ℝ)) * ((A * Aᵀ) * (A * Aᵀ)).trace +
        (1 / (b : ℝ)) * ((A * Aᵀ).trace) ^ 2 := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  rw [claim2 b d hb 0 A, claim1 d 0 A]
  have hM0 : secondMoment (0 : Fin d → ℝ) A = A * Aᵀ := by
    ext p q; simp [secondMoment]
  rw [hM0, frobSq_cov]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
  field_simp [hb_ne]
  ring

private lemma claim4 (b d : ℕ) (hb : 0 < b) (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, frobSq (empiricalSecondMoment b μ A ω - secondMoment μ A) ∂stdGaussianPi b d =
      (1 / (b : ℝ)) * ((∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) - frobSq (secondMoment μ A)) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  let M := secondMoment μ A
  have hexpand : (fun ω => frobSq (empiricalSecondMoment b μ A ω - M)) =
      fun ω => fB b μ A ω -
        2 * (∑ p : Fin d, ∑ q : Fin d, empiricalSecondMoment b μ A ω p q * M p q) +
        frobSq M := by
    ext ω
    unfold fB frobSq
    simp only [Matrix.sub_apply]
    have hsq : ∀ p q : Fin d, (empiricalSecondMoment b μ A ω p q - M p q) ^ 2 =
        (empiricalSecondMoment b μ A ω p q) ^ 2 -
        2 * (empiricalSecondMoment b μ A ω p q * M p q) + (M p q) ^ 2 := fun p q => by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hint_entry : ∀ p q : Fin d,
      Integrable (fun ω => empiricalSecondMoment b μ A ω p q * M p q) (stdGaussianPi b d) := by
    intro p q
    have heq : (fun ω => empiricalSecondMoment b μ A ω p q * M p q) =
        fun ω => ((1 / (b : ℝ)) * M p q) *
          ∑ i : Fin b, sampleVec μ A ω i p * sampleVec μ A ω i q := by
      ext ω
      simp only [empiricalSecondMoment, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (integrable_finsetSum _ fun i _ => integrable_sampleVec_mul μ A i p q).const_mul _
  have hint_cross : Integrable
      (fun ω => 2 * ∑ p : Fin d, ∑ q : Fin d, empiricalSecondMoment b μ A ω p q * M p q)
      (stdGaussianPi b d) :=
    (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      hint_entry p q).const_mul 2
  have hval_entry : ∀ p q : Fin d,
      ∫ ω, empiricalSecondMoment b μ A ω p q * M p q ∂stdGaussianPi b d = (M p q) ^ 2 := by
    intro p q
    have heq : (fun ω => empiricalSecondMoment b μ A ω p q * M p q) =
        fun ω => ((1 / (b : ℝ)) * M p q) *
          ∑ i : Fin b, sampleVec μ A ω i p * sampleVec μ A ω i q := by
      ext ω
      simp only [empiricalSecondMoment, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    rw [heq, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_sampleVec_mul μ A i p q]
    simp_rw [integral_sampleVec_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change ((1 / (b : ℝ)) * M p q) * ((b : ℝ) * M p q) = (M p q) ^ 2
    field_simp [hb_ne]
  have hval_cross :
      ∫ ω, (2 * ∑ p : Fin d, ∑ q : Fin d, empiricalSecondMoment b μ A ω p q * M p q)
        ∂stdGaussianPi b d = 2 * frobSq M := by
    rw [integral_const_mul,
      integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint_entry p q]
    congr 1
    unfold frobSq
    apply Finset.sum_congr rfl; intro p _
    rw [integral_finsetSum _ fun q _ => hint_entry p q]
    apply Finset.sum_congr rfl; intro q _
    exact hval_entry p q
  rw [hexpand, int_add (isub (integrable_fB μ A) hint_cross) (integrable_const _),
    int_sub (integrable_fB μ A) hint_cross, hval_cross, integral_const]
  simp only [probReal_univ, one_smul]
  rw [claim2 b d hb μ A]
  change (1 / (b : ℝ)) * (∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) +
    (((b : ℝ) - 1) / (b : ℝ)) * frobSq M - 2 * frobSq M + frobSq M =
    (1 / (b : ℝ)) * ((∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) - frobSq M)
  field_simp [hb_ne]
  ring

private lemma claim5a (b d : ℕ) (hb : 0 < b) (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (b : ℝ) / (∫ ω, fB b μ A ω ∂stdGaussianPi b d) =
      (b : ℝ) ^ 2 / ((∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) +
        ((b : ℝ) - 1) * frobSq (secondMoment μ A)) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  rw [claim2 b d hb μ A]
  set E1 := ∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d
  set finf := frobSq (secondMoment μ A)
  have hrew : (1 / (b : ℝ)) * E1 + (((b : ℝ) - 1) / (b : ℝ)) * finf =
      (E1 + ((b : ℝ) - 1) * finf) / (b : ℝ) := by
    field_simp [hb_ne]
  rw [hrew, div_div_eq_mul_div, sq]

private lemma claim5b (b d : ℕ) (hb : 0 < b) (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hpos : ∀ᵐ ω ∂stdGaussianPi b d, 0 < fB b μ A ω)
    (hint_inv : Integrable (fun ω => (b : ℝ) / fB b μ A ω) (stdGaussianPi b d)) :
    (b : ℝ) ^ 2 / ((∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) +
        ((b : ℝ) - 1) * frobSq (secondMoment μ A)) ≤
      ∫ ω, (b : ℝ) / fB b μ A ω ∂stdGaussianPi b d := by
  rw [← claim5a b d hb μ A]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  set c : ℝ := ∫ ω, fB b μ A ω ∂stdGaussianPi b d
  have hc_pos : 0 < c := by
    have hnn : 0 ≤ᵐ[stdGaussianPi b d] fB b μ A := hpos.mono fun _ h => le_of_lt h
    rw [integral_pos_iff_support_of_nonneg_ae hnn (integrable_fB μ A)]
    have hsupp : Function.support (fB b μ A) =ᵐ[stdGaussianPi b d] (Set.univ : Set _) := by
      filter_upwards [hpos] with ω hω
      exact propext ⟨fun _ => trivial, fun _ => ne_of_gt hω⟩
    rw [measure_congr hsupp, measure_univ]
    exact zero_lt_one
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hle_ae : ∀ᵐ ω ∂stdGaussianPi b d,
      (b : ℝ) * (2 / c - fB b μ A ω / c ^ 2) ≤ (b : ℝ) / fB b μ A ω := by
    filter_upwards [hpos] with ω hω
    have hdiff : (b : ℝ) / fB b μ A ω - (b : ℝ) * (2 / c - fB b μ A ω / c ^ 2) =
        (b : ℝ) * (fB b μ A ω - c) ^ 2 / (fB b μ A ω * c ^ 2) := by
      field_simp [ne_of_gt hω, hc_ne]
      ring
    have hnonneg : 0 ≤ (b : ℝ) * (fB b μ A ω - c) ^ 2 / (fB b μ A ω * c ^ 2) :=
      div_nonneg (mul_nonneg (le_of_lt hb_pos) (sq_nonneg _))
        (mul_nonneg (le_of_lt hω) (sq_nonneg _))
    linarith [hdiff, hnonneg]
  have hint_lhs : Integrable (fun ω => (b : ℝ) * (2 / c - fB b μ A ω / c ^ 2))
      (stdGaussianPi b d) :=
    ((integrable_const (2 / c)).sub ((integrable_fB μ A).div_const (c ^ 2))).const_mul (b : ℝ)
  have hmono := integral_mono_ae hint_lhs hint_inv hle_ae
  have hlhs_val : ∫ ω, (b : ℝ) * (2 / c - fB b μ A ω / c ^ 2) ∂stdGaussianPi b d =
      (b : ℝ) / c := by
    rw [integral_const_mul,
      integral_sub (integrable_const (2 / c)) ((integrable_fB μ A).div_const (c ^ 2)),
      integral_const, integral_div]
    simp only [probReal_univ, one_smul]
    change (b : ℝ) * (2 / c - c / c ^ 2) = (b : ℝ) / c
    field_simp [hc_ne]
    ring
  rw [hlhs_val] at hmono
  exact hmono

end OMA.P_mo_429728

theorem OMA.solution : type_of% @OMA.S_mo_429728.main := fun b d hb μ A =>
  ⟨OMA.P_mo_429728.claim1 d μ A,
   OMA.P_mo_429728.claim2 b d hb μ A,
   OMA.P_mo_429728.claim3 b d hb A,
   OMA.P_mo_429728.claim4 b d hb μ A,
   OMA.P_mo_429728.claim5a b d hb μ A,
   OMA.P_mo_429728.claim5b b d hb μ A⟩
