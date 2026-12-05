import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H1_R1_H2_R1_H1_R1

-- Step Erdos5.erdos_5.variants.pintz.R2.H1.R1.H2.R1.H1.R1.H1: the hypothesis is the same as that of step Erdos6.erdos_6.variants.decreasing.R1.H1.R1.H2.R1.H1.R1.H1; its proof, adapted.
/-
Erdos6.erdos_6.variants.decreasing.R1.H1.R1.H2.R1.H1.R1.H1: the prime number theorem for primitive
characters with a possible exceptional real zero, uniformly for q at most exp(sqrt(log x)/2).

The analytic input (zero-free regions, the exceptional zero, zero counting, contour shifting and the
character Riesz-mean estimate OAI.Ostmann.character_riesz_canonical_sqrt_decay) is extracted, with only
the declarations it uses, from openai/math at commit 3344da59991ed94f9ba711217b29c1d760badfa6
(lean/OAI/NumberTheory/Ostmann/..., Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0),
together with two files of PrimeNumberTheoremAnd at c39a751 (Apache License 2.0). Modified: unused
declarations removed, files concatenated, comments removed, adapted to the pinned Lean and Mathlib.
New here (namespace H1Port): recovering the sharp sum from the Riesz mean by differencing, the main
term of the exceptional zero, the packaging of the character, and the final assembly.
-/
section OMACompat
theorem logDeriv_fun_mul {𝕜 : Type*} {𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] {f g : 𝕜 → 𝕜'} (x : 𝕜)
    (hf : f x ≠ 0) (hg : g x ≠ 0) (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
    logDeriv (fun i => f i * g i) x = logDeriv f x + logDeriv g x :=
  logDeriv_mul x hf hg hdf hdg
theorem logDeriv_fun_prod {𝕜 : Type*} {𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] {ι : Type*} {s : Finset ι}
    {f : ι → 𝕜 → 𝕜'} {x : 𝕜} (hf : ∀ i ∈ s, f i x ≠ 0)
    (hd : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    logDeriv (fun a => ∏ c ∈ s, f c a) x = ∑ i ∈ s, logDeriv (f i) x :=
  logDeriv_prod hf hd
theorem ite_eq_right {c : Prop} {h : Decidable c} (hc : ¬c) {α : Sort*} {t e : α} :
    (if c then t else e) = e := if_neg hc
theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort*} {t e : α} :
    (if c then t else e) = t := if_pos hc
theorem dite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort*} {t : c → α}
    {e : ¬c → α} : dite c t e = t hc := dif_pos hc
theorem Finset.prod_le_prod₀ {ι : Type*} {R : Type*} [CommMonoidWithZero R] [Preorder R]
    [ZeroLEOneClass R] [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1
theorem Finset.one_le_prod₀ {ι : Type*} {R : Type*} [CommMonoidWithZero R] [Preorder R]
    [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} {s : Finset ι} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i :=
  Finset.one_le_prod h
theorem HasDerivAt.logDeriv_Gamma {g : ℂ → ℂ} {a s : ℂ} (hg : HasDerivAt g a s)
    (h : ∀ m : ℕ, g s ≠ -(m : ℂ)) :
    logDeriv (fun z => Complex.Gamma (g z)) s = a * Complex.digamma (g s) := by
  rw [show (fun z => Complex.Gamma (g z)) = Complex.Gamma ∘ g from rfl,
    logDeriv_comp (Complex.differentiableAt_Gamma _ h) hg.differentiableAt, hg.deriv,
    Complex.digamma_def]
  exact mul_comm _ _
theorem logDeriv_mul_pi {𝕜 : Type*} {𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] {f g : 𝕜 → 𝕜'} (x : 𝕜)
    (hf : f x ≠ 0) (hg : g x ≠ 0) (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
    logDeriv (f * g) x = logDeriv f x + logDeriv g x :=
  logDeriv_mul x hf hg hdf hdg
end OMACompat
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszMellinKernel
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
noncomputable def rieszPrimeTest (u : ℝ) : ℂ := (max (1 - u) 0 : ℝ)
noncomputable def rieszMellinKernel (s : ℂ) : ℂ := 1 / (s * (s + 1))
theorem rieszPrimeTest_continuous : Continuous rieszPrimeTest := by
  unfold rieszPrimeTest
  fun_prop
theorem rieszPrimeTest_hasMellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin rieszPrimeTest s (rieszMellinKernel s) := by
  let f : ℝ → ℂ := indicator (Ioc 0 1) (fun _ => 1)
  let g : ℝ → ℂ := indicator (Ioc 0 1) (fun u => (u : ℂ) ^ (1 : ℂ))
  have hf : HasMellin f s (1 / s) := hasMellin_one_Ioc hs
  have hg : HasMellin g s (1 / (s + 1)) :=
    hasMellin_cpow_Ioc 1 (by simpa using (show 0 < s.re + 1 by linarith))
  have hsub := hasMellin_sub hf.1 hg.1
  rw [hf.2, hg.2] at hsub
  have heq : EqOn (fun u => f u - g u) rieszPrimeTest (Ioi 0) := by
    intro u hu
    change 0 < u at hu
    by_cases hle : u ≤ 1
    · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, hle⟩
      simp [f, g, hm, rieszPrimeTest,
        max_eq_left (sub_nonneg.mpr hle), Complex.ofReal_sub]
    · have hn : u ∉ Ioc (0 : ℝ) 1 := fun h => hle h.2
      simp [f, g, indicator_of_notMem hn, rieszPrimeTest,
        max_eq_right (by linarith : 1 - u ≤ 0)]
  refine ⟨hsub.1.congr_fun (fun u hu =>
    congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a) (heq hu)) measurableSet_Ioi, ?_⟩
  have hi : mellin rieszPrimeTest s = mellin (fun u => f u - g u) s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a) (heq hu).symm
  rw [hi, hsub.2]
  have hsn : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  dsimp [rieszMellinKernel]
  field_simp
  ring
theorem rieszMellinKernel_line_bound (σ t : ℝ) (hσ : 1 ≤ σ) :
    ‖rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      4 * (1 + |t|) ^ (-(2 : ℝ)) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have h1 : 1 ≤ ‖s‖ := by linarith [Complex.re_le_norm s]
  have h2 : 1 ≤ ‖s + 1‖ := by
    have hh := Complex.re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re, hsre] at hh
    linarith
  have ht1 : |t| ≤ ‖s‖ := by simpa only [hsim] using Complex.abs_im_le_norm s
  have ht2 : |t| ≤ ‖s + 1‖ := by simpa [hsim] using Complex.abs_im_le_norm (s + 1)
  have ha : 0 < 1 + |t| := by positivity
  have hp : (1 + |t|) ^ 2 ≤ 4 * (‖s‖ * ‖s + 1‖) := by
    have hh := mul_le_mul (show 1 + |t| ≤ 2 * ‖s‖ by linarith)
      (show 1 + |t| ≤ 2 * ‖s + 1‖ by linarith) (by positivity) (by positivity)
    nlinarith
  change ‖1 / (s * (s + 1))‖ ≤ _
  rw [norm_div, norm_one, norm_mul, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|),
    Real.rpow_two]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (sq_pos_of_pos ha)).mpr
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszMellinKernel
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszMellinInversion
namespace OAI
namespace Ostmann
open Complex MeasureTheory
theorem rieszMellinKernel_verticalIntegrable (σ : ℝ) (hσ : 1 ≤ σ) :
    Complex.VerticalIntegrable rieszMellinKernel σ := by
  have hmajor : Integrable (fun t : ℝ => 4 * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul 4
  have hc : Continuous (fun t : ℝ => rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)) := by
    unfold rieszMellinKernel
    apply continuous_const.div
    · fun_prop
    · intro t
      apply mul_ne_zero
      · intro h
        have hh := congrArg Complex.re h
        simp at hh
        linarith
      · intro h
        have hh := congrArg Complex.re h
        simp at hh
        linarith
  apply hmajor.mono' hc.aestronglyMeasurable
  filter_upwards with t
  simpa only [Real.norm_eq_abs] using rieszMellinKernel_line_bound σ t hσ
theorem rieszPrimeTest_mellin_inversion (σ x : ℝ) (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ rieszMellinKernel x = rieszPrimeTest x := by
  have hσp : 0 < σ := by linarith
  have hF : Complex.VerticalIntegrable (mellin rieszPrimeTest) σ := by
    have hfun : (fun t : ℝ => mellin rieszPrimeTest ((σ : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ => rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)) := by
      funext t
      exact (rieszPrimeTest_hasMellin _ (by simpa using hσp)).2
    change Integrable (fun t : ℝ => mellin rieszPrimeTest ((σ : ℂ) + (t : ℂ) * I))
    rw [hfun]
    exact rieszMellinKernel_verticalIntegrable σ hσ
  have hi := mellinInv_mellin_eq σ rieszPrimeTest hx
    (rieszPrimeTest_hasMellin (σ : ℂ) hσp).1 hF rieszPrimeTest_continuous.continuousAt
  rw [← hi]
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [(rieszPrimeTest_hasMellin ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσp)).2]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszMellinInversion
section M_OAI_NumberTheory_Ostmann_ZeroDensity_PublishedProgressionInputs
namespace OAI
namespace Ostmann
structure PrimitiveRealZero where
  modulus : ℕ
  positive : 0 < modulus
  character : DirichletCharacter ℝ modulus
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1
  beta : ℝ
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  zero : @DirichletCharacter.LFunction modulus ⟨Nat.ne_of_gt positive⟩
    (character.ringHomComp Complex.ofRealHom) (beta : ℂ) = 0
noncomputable def pageBeta (z : Option PrimitiveRealZero) : ℝ :=
  match z with
  | none => 1
  | some e => e.beta
theorem pageBeta_pos (z : Option PrimitiveRealZero) : 0 < pageBeta z := by
  cases z with
  | none => norm_num [pageBeta]
  | some e => exact e.beta_pos
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_PublishedProgressionInputs
section M_OAI_NumberTheory_Ostmann_ZeroDensity_OrdinaryPrimeIntervals
namespace OAI
namespace Ostmann
open Filter MeasureTheory
theorem PrimitiveRealZero.modulus_ne_one (e : PrimitiveRealZero) : e.modulus ≠ 1 := by
  let : NeZero e.modulus := ⟨Nat.ne_of_gt e.positive⟩
  intro h
  apply e.nontrivial
  exact (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := e.character)).mpr (e.primitive.trans h)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_OrdinaryPrimeIntervals
section M_OAI_NumberTheory_Ostmann_Preliminaries_PrimeDivisors
namespace OAI
namespace Ostmann
open scoped BigOperators
theorem sum_log_prime_divisors_le (P : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hsub : P ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hp, hdiv p hp, Nat.ne_of_gt hn⟩
  have hprod_dvd : (∏ p ∈ P, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset P n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hprod_le : (∏ p ∈ P, p) ≤ n := Nat.le_of_dvd hn hprod_dvd
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hprime p hp).ne_zero),
    ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Preliminaries_PrimeDivisors
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroKernel
namespace OAI
namespace Ostmann
noncomputable def realZeroKernel (a y : ℝ) : ℝ := a / (a ^ 2 + y ^ 2)
theorem realZeroKernel_nonneg {a y : ℝ} (ha : 0 ≤ a) : 0 ≤ realZeroKernel a y :=
  div_nonneg ha (add_nonneg (sq_nonneg _) (sq_nonneg _))
theorem realZeroKernel_complex (s : ℝ) (ρ : ℂ) :
    ((s : ℂ) - ρ)⁻¹.re = realZeroKernel (s - ρ.re) ρ.im := by
  rw [Complex.inv_re]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.normSq_apply,
    Complex.sub_im, Complex.ofReal_im, zero_sub, neg_mul_neg, realZeroKernel, pow_two]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroKernel
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroSum
namespace OAI
namespace Ostmann
open scoped BigOperators Classical
theorem realZeroKernel_le_inv {a y : ℝ} (ha : 0 < a) :
    realZeroKernel a y ≤ a⁻¹ := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  calc
    _ ≤ a / a ^ 2 := div_le_div_of_nonneg_left ha.le ha2 (by nlinarith [sq_nonneg y])
    _ = _ := by field_simp
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroSum
section M_OAI_NumberTheory_Ostmann_ZeroDensity_DirichletLogDerivativeBound
namespace OAI
namespace Ostmann
open scoped BigOperators ComplexOrder
open Complex LSeries
theorem residue_one_eq_vonMangoldt :
    ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) = ArithmeticFunction.vonMangoldt := by
  funext n
  simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
theorem exists_vonMangoldt_series_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ)‖ ≤ 1 / (s - 1) + C := by
  let F := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1)
  have hcont : ContinuousOn (fun s : ℝ => F (s : ℂ)) (Set.Icc 1 2) := by
    apply ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (0 : ZMod 1) |>.comp
      Complex.continuous_ofReal.continuousOn
    intro s hs
    exact hs.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro s hs hs2
  have hunit : IsUnit (0 : ZMod 1) := by
    rw [Subsingleton.elim (0 : ZMod 1) 1]
    exact isUnit_one
  have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux hunit
    (show (s : ℂ) ∈ {z : ℂ | 1 < z.re} by exact hs)
  rw [residue_one_eq_vonMangoldt] at heq
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at heq
  have he : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) =
      F (s : ℂ) + 1 / ((s : ℂ) - 1) := by
    change F (s : ℂ) = _ at heq
    rw [heq]
    ring
  have hnorm : ‖1 / ((s : ℂ) - 1)‖ = 1 / (s - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [he]
  have hb := norm_add_le (F (s : ℂ)) (1 / ((s : ℂ) - 1))
  rw [hnorm] at hb
  have hg := hM s ⟨hs.le, hs2⟩
  have hMabs := le_abs_self M
  linarith
theorem dirichlet_logDerivative_le_vonMangoldt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℝ) (hs : 1 < s) :
    ‖deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
      DirichletCharacter.LFunction χ (s : ℂ)‖ ≤
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ)‖ := by
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hs' : 1 < (s : ℂ).re := hs
  have ha : LSeriesSummable a (s : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs'
  have ht := χ.LSeriesSummable_twist_vonMangoldt hs'
  have he := χ.LSeries_twist_vonMangoldt_eq hs'
  rw [← χ.deriv_LFunction_eq_deriv_LSeries hs', ← χ.LFunction_eq_LSeries hs'] at he
  have hn (n : ℕ) : ‖LSeries.term (fun n => χ n * a n) (s : ℂ) n‖ ≤
      ‖LSeries.term a (s : ℂ) n‖ := by
    apply LSeries.norm_term_le
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hr (n : ℕ) : ‖LSeries.term a (s : ℂ) n‖ = (LSeries.term a (s : ℂ) n).re := by
    have hp : (0 : ℂ) ≤ a n := by
      change (0 : ℂ) ≤ (ArithmeticFunction.vonMangoldt n : ℂ)
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hh := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg hp s))
    simpa only [Complex.ofReal_re] using hh.symm
  calc
    _ = ‖LSeries (fun n => χ n * a n) (s : ℂ)‖ := by
      change LSeries (fun n => χ n * a n) (s : ℂ) = _ at he
      rw [he]
      simp only [neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (fun n => χ n * a n) (s : ℂ) n‖ := norm_tsum_le_tsum_norm ht.norm
    _ ≤ ∑' n, ‖LSeries.term a (s : ℂ) n‖ := ht.norm.tsum_le_tsum hn ha.norm
    _ = (LSeries a (s : ℂ)).re := by simp_rw [hr]; exact (Complex.re_tsum ha).symm
    _ ≤ ‖LSeries a (s : ℂ)‖ := Complex.re_le_norm _
theorem exists_dirichlet_logDerivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℝ), 1 < s → s ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
        DirichletCharacter.LFunction χ (s : ℂ)‖ ≤ 1 / (s - 1) + C := by
  obtain ⟨C, hC, hbound⟩ := exists_vonMangoldt_series_bound
  refine ⟨C, hC, ?_⟩
  intro q hq χ s hs hs2
  exact (dirichlet_logDerivative_le_vonMangoldt χ s hs).trans (hbound s hs hs2)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_DirichletLogDerivativeBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_PublishedRealZeros
namespace OAI
namespace Ostmann
open scoped BigOperators
structure PrimitiveRealCharacter where
  modulus : ℕ
  positive : 0 < modulus
  character : DirichletCharacter ℝ modulus
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1
noncomputable def PrimitiveRealCharacter.complexCharacter (χ : PrimitiveRealCharacter) :
    DirichletCharacter ℂ χ.modulus := χ.character.ringHomComp Complex.ofRealHom
noncomputable def PrimitiveRealCharacter.L (χ : PrimitiveRealCharacter) : ℂ → ℂ :=
  @DirichletCharacter.LFunction χ.modulus ⟨χ.positive.ne'⟩ χ.complexCharacter
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_PublishedRealZeros
section M_OAI_NumberTheory_Ostmann_ZeroDensity_PublishedComplexZeroDensity
namespace OAI
namespace Ostmann
open scoped Classical BigOperators
structure PrimitiveComplexCharacter where
  modulus : ℕ
  positive : 0 < modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1
noncomputable def PrimitiveComplexCharacter.L (χ : PrimitiveComplexCharacter) : ℂ → ℂ :=
  @DirichletCharacter.LFunction χ.modulus ⟨χ.positive.ne'⟩ χ.character
structure ComplexZeroEnumeration (χ : PrimitiveComplexCharacter) where
  zeros : ℕ → ℂ
  in_strip : ∀ i, 0 < (zeros i).re ∧ (zeros i).re < 1
  actual_zero : ∀ i, χ.L (zeros i) = 0
  finite_height : ∀ T : ℝ, {i | |(zeros i).im| ≤ T}.Finite
noncomputable def ComplexZeroEnumeration.heightIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (T : ℝ) : Finset ℕ := (Z.finite_height T).toFinset
@[simp] theorem ComplexZeroEnumeration.mem_heightIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (T : ℝ) (i : ℕ) :
    i ∈ Z.heightIndices T ↔ |(Z.zeros i).im| ≤ T := Set.Finite.mem_toFinset _
noncomputable def ComplexZeroEnumeration.count {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (σ T : ℝ) : ℕ :=
  ((Z.heightIndices T).filter (fun i => σ ≤ (Z.zeros i).re)).card
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_PublishedComplexZeroDensity
section M_OAI_NumberTheory_Ostmann_Characters_CharacterPartialSum
namespace OAI
namespace Ostmann
open Finset Filter
open scoped Classical BigOperators
theorem PrimitiveComplexCharacter.period_sum (χ : PrimitiveComplexCharacter) :
    (∑ n ∈ range χ.modulus, χ.character (n : ZMod χ.modulus)) = 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hsum : (∑ n ∈ range χ.modulus, χ.character (n : ZMod χ.modulus)) =
      ∑ a : ZMod χ.modulus, χ.character a := by
    apply sum_bij (t := (univ : Finset (ZMod χ.modulus)))
      (fun (n : ℕ) _ => (n : ZMod χ.modulus))
    · intro n hn
      exact mem_univ _
    · intro n hn m hm he
      have h := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hn),
        ZMod.val_natCast_of_lt (mem_range.mp hm)] using h
    · intro a ha
      exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
    · intro n hn
      rfl
  rw [hsum]
  exact MulChar.sum_eq_zero_of_ne_one χ.nontrivial
theorem PrimitiveComplexCharacter.period_blocks_sum (χ : PrimitiveComplexCharacter) (k : ℕ) :
    (∑ n ∈ range (k * χ.modulus), χ.character (n : ZMod χ.modulus)) = 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, zero_add]
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      using χ.period_sum
theorem PrimitiveComplexCharacter.prefix_remainder (χ : PrimitiveComplexCharacter) (N : ℕ) :
    (∑ n ∈ range N, χ.character (n : ZMod χ.modulus)) =
      ∑ n ∈ range (N % χ.modulus), χ.character (n : ZMod χ.modulus) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hN : N = (N / χ.modulus) * χ.modulus + N % χ.modulus := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  conv_lhs => rw [hN]
  rw [sum_range_add, χ.period_blocks_sum, zero_add]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
theorem PrimitiveComplexCharacter.prefix_bound (χ : PrimitiveComplexCharacter) (N : ℕ) :
    ‖∑ n ∈ range N, χ.character (n : ZMod χ.modulus)‖ ≤ χ.modulus := by
  rw [χ.prefix_remainder]
  calc
    _ ≤ ∑ n ∈ range (N % χ.modulus), ‖χ.character (n : ZMod χ.modulus)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range (N % χ.modulus), (1 : ℝ) := sum_le_sum (fun _ _ => χ.character.norm_le_one _)
    _ = (N % χ.modulus : ℕ) := by simp
    _ ≤ (χ.modulus : ℝ) := by exact_mod_cast (Nat.mod_lt N χ.positive).le
theorem PrimitiveComplexCharacter.prefix_Icc_bound (χ : PrimitiveComplexCharacter) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ.character (n : ZMod χ.modulus)‖ ≤ χ.modulus + 1 := by
  have he : (∑ n ∈ range (N + 1), χ.character (n : ZMod χ.modulus)) =
      χ.character 0 + ∑ n ∈ Icc 1 N, χ.character (n : ZMod χ.modulus) := by
    rw [Nat.range_succ_eq_Icc_zero,
      ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), sum_insert (by simp)]
    simp
  have hb := χ.prefix_bound (N + 1)
  have hn := norm_sub_le (∑ n ∈ range (N + 1), χ.character (n : ZMod χ.modulus)) (χ.character 0)
  rw [he] at hn hb
  simpa only [add_sub_cancel_left] using hn.trans
    (add_le_add hb (χ.character.norm_le_one 0))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterPartialSum
section M_OAI_NumberTheory_Ostmann_Characters_CharacterRightHalfPlane
namespace OAI
namespace Ostmann
open MeasureTheory Filter
open scoped Classical BigOperators
theorem lSeries_norm_bound_re_two (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, n ≠ 0 → ‖f n‖ ≤ 1) (s : ℂ) (hs : s.re = 2) :
    ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re hf (by rw [hs]; norm_num)
  have hpoint (n : ℕ) : ‖LSeries.term f s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    rw [LSeries.norm_term_eq, hs, Real.rpow_two]
    split_ifs with hn
    · simp [hn]
    · exact div_le_div_of_nonneg_right (hf n hn) (sq_nonneg _)
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 :=
      hsum.norm.tsum_le_tsum hpoint hasSum_zeta_two.summable
    _ = _ := hasSum_zeta_two.tsum_eq
theorem PrimitiveComplexCharacter.L_lower_re_two (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : s.re = 2) : 1 / 3 ≤ ‖χ.L s‖ := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  let f : ℕ → ℂ := fun n => χ.character (n : ZMod χ.modulus) * ArithmeticFunction.moebius n
  have hf (n : ℕ) (hn : n ≠ 0) : ‖f n‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul]
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    exact (mul_le_mul (χ.character.norm_le_one _) hm (norm_nonneg _) (by norm_num)).trans_eq
      (one_mul 1)
  have hb := lSeries_norm_bound_re_two f hf s hs
  have he : χ.L s * LSeries f s = 1 := by
    rw [PrimitiveComplexCharacter.L, DirichletCharacter.LFunction_eq_LSeries _ (by rw [hs]; norm_num)]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ.character (by rw [hs]; norm_num)
  have hn := congrArg norm he
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by
    have h := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  have hmul := mul_le_mul_of_nonneg_left (hb.trans hpi) (norm_nonneg (χ.L s))
  rw [hn] at hmul
  linarith
theorem PrimitiveComplexCharacter.partial_sum_bigO (χ : PrimitiveComplexCharacter) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ.character (n : ZMod χ.modulus)) =O[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (χ.modulus + 1 : ℝ)
  filter_upwards with N
  simpa using χ.prefix_Icc_bound N
theorem PrimitiveComplexCharacter.L_integral_right (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 1 < s.re) :
    χ.L s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1)) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  rw [PrimitiveComplexCharacter.L, DirichletCharacter.LFunction_eq_LSeries _ hs]
  apply LSeries_eq_mul_integral _ (r := 0) le_rfl (by linarith)
    (χ.character.LSeriesSummable_of_one_lt_re hs)
  simpa only [Real.rpow_zero] using χ.partial_sum_bigO
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterRightHalfPlane
section M_OAI_NumberTheory_Ostmann_ZeroDensity_SmoothVerticalKernel
namespace OAI
namespace Ostmann
open MeasureTheory
open scoped BigOperators
noncomputable def characterMangoldtCoefficient (χ : PrimitiveComplexCharacter) (n : ℕ) : ℂ :=
  χ.character (n : ZMod χ.modulus) * (ArithmeticFunction.vonMangoldt n : ℂ)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_SmoothVerticalKernel
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszVerticalWeight
namespace OAI
namespace Ostmann
open Complex MeasureTheory
noncomputable def rieszMellinLine (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
@[simp] theorem rieszMellinLine_re (σ t : ℝ) : (rieszMellinLine σ t).re = σ := by
  simp [rieszMellinLine]
 theorem rieszMellinLine_continuous (σ : ℝ) : Continuous (rieszMellinLine σ) := by
  unfold rieszMellinLine
  fun_prop
theorem rieszMellinKernel_analyticAt_pos (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ rieszMellinKernel s := by
  apply analyticAt_const.div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
  apply mul_ne_zero
  · intro h
    change s = 0 at h
    simp [h] at hs
  · intro h
    change s + 1 = 0 at h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
noncomputable def rieszVerticalWeight (X σ t : ℝ) : ℂ :=
  (X : ℂ) ^ rieszMellinLine σ t * rieszMellinKernel (rieszMellinLine σ t)
theorem rieszVerticalWeight_continuous (X σ : ℝ) (hX : 0 < X) (hσ : 0 < σ) :
    Continuous (rieszVerticalWeight X σ) := by
  apply Continuous.mul
  · exact (rieszMellinLine_continuous σ).const_cpow (.inl (by exact_mod_cast hX.ne'))
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact ((rieszMellinKernel_analyticAt_pos _ (by simpa using hσ)).continuousAt).comp
      (rieszMellinLine_continuous σ).continuousAt
theorem rieszVerticalWeight_norm (X σ t : ℝ) (hX : 0 < X) :
    ‖rieszVerticalWeight X σ t‖ = X ^ σ * ‖rieszMellinKernel (rieszMellinLine σ t)‖ := by
  rw [rieszVerticalWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    rieszMellinLine_re]
theorem rieszVerticalWeight_integrable (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) :
    Integrable (rieszVerticalWeight X σ) := by
  have hk : Integrable (fun t => rieszMellinKernel (rieszMellinLine σ t)) :=
    rieszMellinKernel_verticalIntegrable σ hσ
  apply (hk.norm.const_mul (X ^ σ)).mono'
    (rieszVerticalWeight_continuous X σ hX (by linarith)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => (rieszVerticalWeight_norm X σ t hX).le)
theorem characterMangoldt_riesz_term_norm (χ : PrimitiveComplexCharacter)
    (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖ := by
  simp [LSeries.norm_term_eq]
theorem characterMangoldt_riesz_term_continuous (χ : PrimitiveComplexCharacter)
    (σ : ℝ) (n : ℕ) :
    Continuous (fun t => LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div ((rieszMellinLine_continuous σ).const_cpow
      (.inl (by exact_mod_cast hn))) (fun _ => Complex.cpow_ne_zero_iff.mpr
        (.inl (by exact_mod_cast hn)))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszVerticalWeight
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RectangleLogIntegrals
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
noncomputable def rectangleBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I)) +
    I * (∫ y in c..d, f (b + y * I)) - I * (∫ y in c..d, f (a + y * I))
theorem reciprocal_horizontal_integral (a b h : ℝ) (hh : h ≠ 0) :
    (∫ x in a..b, ((x : ℂ) + h * I)⁻¹) = log (b + h * I) - log (a + h * I) := by
  have hne (x : ℝ) : (x : ℂ) + h * I ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp only [add_im, ofReal_im, mul_im, I_im, I_re, ofReal_re, mul_one,
      mul_zero, add_zero, zero_add, zero_im] at this
    exact hh this
  have hc : Continuous (fun x : ℝ => ((x : ℂ) + h * I)⁻¹) :=
    (Complex.continuous_ofReal.add continuous_const).inv₀ hne
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable _ _)
  intro x _
  have hp := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * I)
  have hs : (x : ℂ) + h * I ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    simpa using hh
  simpa using hp.clog_real hs
theorem reciprocal_vertical_integral_right (x c d : ℝ) (hx : 0 < x) :
    I * (∫ y in c..d, ((x : ℂ) + y * I)⁻¹) =
      log (x + d * I) - log (x + c * I) := by
  have hne (y : ℝ) : (x : ℂ) + y * I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hc : Continuous (fun y : ℝ => I * ((x : ℂ) + y * I)⁻¹) :=
    continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable _ _)
  intro y _
  have hp := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  have hs : (x : ℂ) + y * I ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    simpa using hx
  simpa [div_eq_mul_inv] using hp.clog_real hs
theorem reciprocal_vertical_integral_left (x c d : ℝ) (hx : x < 0) :
    I * (∫ y in c..d, ((x : ℂ) + y * I)⁻¹) =
      log (-(x + d * I)) - log (-(x + c * I)) := by
  have hne (y : ℝ) : (x : ℂ) + y * I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hc : Continuous (fun y : ℝ => I * ((x : ℂ) + y * I)⁻¹) :=
    continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable _ _)
  intro y _
  have hp := (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).neg
  have hs : -((x : ℂ) + y * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    simpa using neg_pos.mpr hx
  simpa only [Pi.neg_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, one_mul, neg_div_neg_eq, div_eq_mul_inv, inv_neg, neg_mul_neg] using hp.clog_real hs
theorem log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    log (-z) = log z - (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simpa only [log_im, sub_im, add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, mul_one, mul_zero, add_zero, zero_mul] using arg_neg_eq_arg_sub_pi_of_im_pos hz
theorem log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    log (-z) = log z + (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simpa only [log_im, sub_im, add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, mul_one, mul_zero, add_zero, zero_mul] using arg_neg_eq_arg_add_pi_of_im_neg hz
theorem rectangleBoundaryIntegral_reciprocal (a b c d : ℝ)
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectangleBoundaryIntegral (fun z => z⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  rw [rectangleBoundaryIntegral, reciprocal_horizontal_integral a b c hc.ne,
    reciprocal_horizontal_integral a b d hd.ne', reciprocal_vertical_integral_right b c d hb,
    reciprocal_vertical_integral_left a c d ha,
    log_neg_of_im_pos (by simpa using hd), log_neg_of_im_neg (by simpa using hc)]
  ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RectangleLogIntegrals
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RectangleBoundary
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval BigOperators
structure RectangleIntegrable (f : ℂ → ℂ) (a b c d : ℝ) : Prop where
  bottom : IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b
  top : IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b
  right : IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d
  left : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d
theorem rectangleBoundaryIntegral_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : RectangleIntegrable f a b c d) (hg : RectangleIntegrable g a b c d) :
    rectangleBoundaryIntegral (fun z => f z + g z) a b c d =
      rectangleBoundaryIntegral f a b c d + rectangleBoundaryIntegral g a b c d := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_add hf.bottom hg.bottom,
    intervalIntegral.integral_add hf.top hg.top, intervalIntegral.integral_add hf.right hg.right,
    intervalIntegral.integral_add hf.left hg.left]
  ring
theorem RectangleIntegrable.const_mul {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : RectangleIntegrable f a b c d) (v : ℂ) :
    RectangleIntegrable (fun z => v * f z) a b c d :=
  ⟨hf.bottom.const_mul v, hf.top.const_mul v, hf.right.const_mul v, hf.left.const_mul v⟩
theorem rectangleBoundaryIntegral_const_mul (f : ℂ → ℂ) (v : ℂ) (a b c d : ℝ) :
    rectangleBoundaryIntegral (fun z => v * f z) a b c d = v * rectangleBoundaryIntegral f a b c d := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_const_mul]
  ring
theorem rectangleBoundaryIntegral_translate (f : ℂ → ℂ) (z : ℂ) (a b c d : ℝ) :
    rectangleBoundaryIntegral (fun s => f (s - z)) a b c d =
      rectangleBoundaryIntegral f (a - z.re) (b - z.re) (c - z.im) (d - z.im) := by
  have hh (h : ℝ) (x : ℝ) : (x : ℂ) + h * I - z =
      ((x - z.re : ℝ) : ℂ) + (h - z.im) * I := by
    apply Complex.ext <;> simp
  have hv (h : ℝ) (y : ℝ) : (h : ℂ) + y * I - z =
      ((h - z.re : ℝ) : ℂ) + (y - z.im) * I := by
    apply Complex.ext <;> simp
  have hi (h : ℝ) : (∫ x in a..b, f ((x : ℂ) + h * I - z)) =
      ∫ x in a - z.re..b - z.re, f ((x : ℂ) + (h - z.im) * I) := by
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => f ((x : ℂ) + (h - z.im) * I)) z.re]
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (hh h x)
  have hj (h : ℝ) : (∫ y in c..d, f ((h : ℂ) + y * I - z)) =
      ∫ y in c - z.im..d - z.im, f (((h - z.re : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => f (((h - z.re : ℝ) : ℂ) + y * I)) z.im]
    apply intervalIntegral.integral_congr
    intro y _
    simpa only [Complex.ofReal_sub] using congrArg f (hv h y)
  unfold rectangleBoundaryIntegral
  rw [hi, hi, hj, hj]
  simp only [Complex.ofReal_sub]
theorem rectangleBoundaryIntegral_sub_inv (z : ℂ) (a b c d : ℝ)
    (ha : a < z.re) (hb : z.re < b) (hc : c < z.im) (hd : z.im < d) :
    rectangleBoundaryIntegral (fun s => (s - z)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  rw [rectangleBoundaryIntegral_translate]
  exact rectangleBoundaryIntegral_reciprocal _ _ _ _ (sub_neg.mpr ha) (sub_pos.mpr hb)
    (sub_neg.mpr hc) (sub_pos.mpr hd)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RectangleBoundary
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RectangleGeometry
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
def contourRectangleBoundary (a b c d : ℝ) : Set ℂ :=
  {z | z.re ∈ uIcc a b ∧ z.im ∈ uIcc c d ∧
    (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d)}
theorem contourBoundary_bottom {a b c d x : ℝ} (hx : x ∈ uIcc a b) :
    (x : ℂ) + c * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hx
theorem contourBoundary_top {a b c d x : ℝ} (hx : x ∈ uIcc a b) :
    (x : ℂ) + d * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hx
theorem contourBoundary_right {a b c d y : ℝ} (hy : y ∈ uIcc c d) :
    (b : ℂ) + y * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hy
theorem contourBoundary_left {a b c d y : ℝ} (hy : y ∈ uIcc c d) :
    (a : ℂ) + y * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hy
theorem rectangleIntegrable_of_continuousOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (contourRectangleBoundary a b c d)) :
    RectangleIntegrable f a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hf.comp (continuous_ofReal.add continuous_const).continuousOn
      (fun _ hx => contourBoundary_bottom hx)).intervalIntegrable
  · exact (hf.comp (continuous_ofReal.add continuous_const).continuousOn
      (fun _ hx => contourBoundary_top hx)).intervalIntegrable
  · exact (hf.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hy => contourBoundary_right hy)).intervalIntegrable
  · exact (hf.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hy => contourBoundary_left hy)).intervalIntegrable
theorem rectangleBoundaryIntegral_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (h : EqOn f g (contourRectangleBoundary a b c d)) :
    rectangleBoundaryIntegral f a b c d = rectangleBoundaryIntegral g a b c d := by
  unfold rectangleBoundaryIntegral
  rw [intervalIntegral.integral_congr (fun x hx => h (contourBoundary_bottom hx)),
    intervalIntegral.integral_congr (fun x hx => h (contourBoundary_top hx)),
    intervalIntegral.integral_congr (fun y hy => h (contourBoundary_right hy)),
    intervalIntegral.integral_congr (fun y hy => h (contourBoundary_left hy))]
theorem contourBoundary_ne_interior {a b c d : ℝ} {z w : ℂ}
    (hz : a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d)
    (hw : w ∈ contourRectangleBoundary a b c d) : w ≠ z := by
  intro he
  subst w
  rcases hw.2.2 with ha | hb | hc | hd <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
theorem rectangleIntegrable_sub_inv {a b c d : ℝ} {z : ℂ}
    (hz : a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d) :
    RectangleIntegrable (fun w => (w - z)⁻¹) a b c d := by
  apply rectangleIntegrable_of_continuousOn
  exact (continuous_id.sub continuous_const).continuousOn.inv₀
    (fun w hw => sub_ne_zero.mpr (contourBoundary_ne_interior hz hw))
theorem rectangleBoundaryIntegral_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : AnalyticOnNhd ℂ f (uIcc a b ×ℂ uIcc c d)) :
    rectangleBoundaryIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) (by simpa using hf.differentiableOn)
  simpa [rectangleBoundaryIntegral, smul_eq_mul] using h
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RectangleGeometry
section M_OAI_NumberTheory_Ostmann_Characters_CharacterMellinIntegral
namespace OAI
namespace Ostmann
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology
noncomputable def characterSummatory (χ : PrimitiveComplexCharacter) (t : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator
    (fun t => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) t
theorem characterSummatory_zero (χ : PrimitiveComplexCharacter) {t : ℝ} (ht : t ≤ 1) :
    characterSummatory χ t = 0 := by simp [characterSummatory, not_lt.mpr ht]
theorem characterSummatory_bound (χ : PrimitiveComplexCharacter) (t : ℝ) :
    ‖characterSummatory χ t‖ ≤ χ.modulus + 1 := by
  by_cases ht : 1 < t
  · simpa [characterSummatory, ht] using χ.prefix_Icc_bound ⌊t⌋₊
  · rw [characterSummatory_zero χ (le_of_not_gt ht), norm_zero]
    positivity
theorem characterSummatory_locallyIntegrable (χ : PrimitiveComplexCharacter) :
    LocallyIntegrableOn (characterSummatory χ) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  refine ⟨Icc (t / 2) (t + 1), nhdsWithin_le_nhds
    (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  have hi := integrableOn_mul_sum_Icc
    (fun n => χ.character (n : ZMod χ.modulus)) (m := 1)
    (show 0 ≤ t / 2 by linarith) (b := t + 1)
    (show IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Icc (t / 2) (t + 1)) from
      continuousOn_const.integrableOn_Icc)
  simp only [one_mul] at hi
  exact hi.indicator measurableSet_Ioi
theorem characterSummatory_bigO (χ : PrimitiveComplexCharacter) :
    characterSummatory χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (χ.modulus + 1 : ℝ)
  filter_upwards with t
  simpa using characterSummatory_bound χ t
theorem characterSummatory_zero_bigO (χ : PrimitiveComplexCharacter) (b : ℝ) :
    characterSummatory χ =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  simp [characterSummatory_zero χ ht.le]
theorem characterSummatory_mellin (χ : PrimitiveComplexCharacter) (s : ℂ) :
    mellin (characterSummatory χ) (-s) = ∫ t in Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1)) := by
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (-s - 1) * characterSummatory χ t
  have hF (t : ℝ) (ht : t ≤ 1) : F t = 0 := by
    simp [F, characterSummatory_zero χ ht]
  change (∫ t in Ioi (0 : ℝ), F t) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hF t (by
    simp only [mem_Ioi, not_lt] at ht; linarith))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi (1 : ℝ)) (fun t ht => hF t (le_of_not_gt ht))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [F, characterSummatory, indicator_of_mem ht]
  rw [show -s - 1 = -(s + 1) by ring]
  exact mul_comm _ _
noncomputable def characterMellinL (χ : PrimitiveComplexCharacter) (s : ℂ) : ℂ :=
  s * mellin (characterSummatory χ) (-s)
theorem characterMellinL_differentiableAt (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 0 < s.re) : DifferentiableAt ℂ (characterMellinL χ) s := by
  have hm := mellin_differentiableAt_of_isBigO_rpow
    (characterSummatory_locallyIntegrable χ) (characterSummatory_bigO χ)
    (s := -s) (by simpa using neg_neg_of_pos hs)
    (characterSummatory_zero_bigO χ (-s.re - 1)) (by simp)
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)
theorem characterMellinL_eq_L (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 0 < s.re) :
    characterMellinL χ s = χ.L s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (characterMellinL χ) {s : ℂ | 0 < s.re} :=
    (show DifferentiableOn ℂ (characterMellinL χ) {s : ℂ | 0 < s.re} from
      fun s hs => (characterMellinL_differentiableAt χ s hs).differentiableWithinAt).analyticOnNhd hopen
  have hg : AnalyticOnNhd ℂ χ.L {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction χ.nontrivial).differentiableOn.analyticOnNhd hopen
  have he : characterMellinL χ =ᶠ[𝓝 (2 : ℂ)] χ.L := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
    rw [characterMellinL, characterSummatory_mellin, χ.L_integral_right z hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected (by norm_num : (2 : ℂ) ∈ {s : ℂ | 0 < s.re})
    he hs
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterMellinIntegral
section M_OAI_NumberTheory_Ostmann_Characters_CharacterMellinBound
namespace OAI
namespace Ostmann
open MeasureTheory Set
open scoped BigOperators
theorem PrimitiveComplexCharacter.L_integral_positive (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) :
    χ.L s = s * ∫ t in Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1)) := by
  rw [← characterMellinL_eq_L χ s hs, characterMellinL, characterSummatory_mellin]
theorem PrimitiveComplexCharacter.L_norm_bound_positive (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) :
    ‖χ.L s‖ ≤ ‖s‖ * ((χ.modulus : ℝ) + 1) / s.re := by
  have hg : IntegrableOn (fun t : ℝ => ((χ.modulus : ℝ) + 1) * t ^ (-s.re - 1))
      (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hmean : ‖∫ t in Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Ioi (1 : ℝ), ((χ.modulus : ℝ) + 1) * t ^ (-s.re - 1) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    rw [show -(s.re + 1) = -s.re - 1 by ring]
    exact mul_le_mul_of_nonneg_right (χ.prefix_Icc_bound _) (Real.rpow_nonneg ht0.le _)
  have heval : (∫ t in Ioi (1 : ℝ), ((χ.modulus : ℝ) + 1) * t ^ (-s.re - 1)) =
      ((χ.modulus : ℝ) + 1) / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)]
    simp only [Real.one_rpow]
    field_simp [hs.ne']
    ring
  rw [χ.L_integral_positive s hs, norm_mul]
  calc
    _ ≤ ‖s‖ * (((χ.modulus : ℝ) + 1) / s.re) :=
      mul_le_mul_of_nonneg_left (hmean.trans_eq heval) (norm_nonneg _)
    _ = _ := by ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterMellinBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterLocalZeroCount
namespace OAI
namespace Ostmann
open Metric Set MeromorphicOn
open scoped BigOperators
noncomputable def characterZeroCenter (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I
@[simp] theorem characterZeroCenter_re (t : ℝ) : (characterZeroCenter t).re = 2 := by
  simp [characterZeroCenter]
@[simp] theorem characterZeroCenter_im (t : ℝ) : (characterZeroCenter t).im = t := by
  simp [characterZeroCenter]
theorem characterZeroCenter_norm (t : ℝ) : ‖characterZeroCenter t‖ ≤ 2 + |t| := by
  simpa using Complex.norm_le_abs_re_add_abs_im (characterZeroCenter t)
theorem character_disk_re (t : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (characterZeroCenter t) (7 / 4 : ℝ)) : 1 / 4 ≤ z.re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hr := (Complex.abs_re_le_norm (z - characterZeroCenter t)).trans hz
  simp only [Complex.sub_re, characterZeroCenter_re] at hr
  linarith [(abs_le.mp hr).1]
theorem character_disk_norm (t : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (characterZeroCenter t) (7 / 4 : ℝ)) : ‖z‖ ≤ |t| + 4 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have htri := norm_add_le (z - characterZeroCenter t) (characterZeroCenter t)
  rw [sub_add_cancel] at htri
  linarith [characterZeroCenter_norm t]
theorem PrimitiveComplexCharacter.L_disk_bound (χ : PrimitiveComplexCharacter)
    (t : ℝ) (z : ℂ) (hz : z ∈ closedBall (characterZeroCenter t) (7 / 4 : ℝ)) :
    ‖χ.L z‖ ≤ 16 * (χ.modulus : ℝ) * (|t| + 2) := by
  have hr := character_disk_re t z hz
  have hnorm := character_disk_norm t z hz
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  calc
    _ ≤ ‖z‖ * ((χ.modulus : ℝ) + 1) / z.re := χ.L_norm_bound_positive z (by linarith)
    _ ≤ ‖z‖ * ((χ.modulus : ℝ) + 1) / (1 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hr
    _ ≤ (|t| + 4) * ((χ.modulus : ℝ) + 1) / (1 / 4) := by gcongr
    _ ≤ _ := by
      norm_num only [div_eq_mul_inv, inv_div, inv_one]
      nlinarith [abs_nonneg t, mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg t)]
noncomputable def characterLocalZeroMass (χ : PrimitiveComplexCharacter) (t : ℝ) : ℤ :=
  ∑ᶠ z, divisor χ.L (closedBall (characterZeroCenter t) (13 / 8 : ℝ)) z
theorem PrimitiveComplexCharacter.local_zero_mass_bound (χ : PrimitiveComplexCharacter)
    (t : ℝ) :
    (characterLocalZeroMass χ t : ℝ) ≤
      Real.log (48 * (χ.modulus : ℝ) * (|t| + 2)) / Real.log (14 / 13) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have ha : AnalyticOnNhd ℂ χ.L (closedBall (characterZeroCenter t) |(7 / 4 : ℝ)|) :=
    fun _ _ => (DirichletCharacter.differentiable_LFunction χ.nontrivial).analyticAt _
  have hlo := χ.L_lower_re_two (characterZeroCenter t) (characterZeroCenter_re t)
  have hne : χ.L (characterZeroCenter t) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hlo
    linarith
  have hM : 1 ≤ 16 * (χ.modulus : ℝ) * (|t| + 2) := by
    nlinarith [abs_nonneg t, mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg t)]
  have hj := ha.sum_divisor_le (r := (13 / 8 : ℝ)) (R := (7 / 4 : ℝ))
    (by norm_num) (by norm_num) hM hne (fun z hz =>
      χ.L_disk_bound t z (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] using
        sphere_subset_closedBall hz))
  have hratio : (16 * (χ.modulus : ℝ) * (|t| + 2)) / ‖χ.L (characterZeroCenter t)‖ ≤
      48 * (χ.modulus : ℝ) * (|t| + 2) := by
    apply (div_le_iff₀ (by linarith : 0 < ‖χ.L (characterZeroCenter t)‖)).2
    nlinarith [mul_le_mul_of_nonneg_left hlo
      (show 0 ≤ 48 * (χ.modulus : ℝ) * (|t| + 2) by positivity)]
  have hlog : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hlogratio := Real.log_le_log (div_pos (by positivity)
    (by linarith : 0 < ‖χ.L (characterZeroCenter t)‖)) hratio
  rw [show |(13 / 8 : ℝ)| = 13 / 8 by norm_num,
    show (7 / 4 : ℝ) / (13 / 8) = 14 / 13 by norm_num] at hj
  exact hj.trans (div_le_div_of_nonneg_right hlogratio hlog.le)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterLocalZeroCount
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroMultiplicity
namespace OAI
namespace Ostmann
open Metric Set MeromorphicOn
open scoped BigOperators Classical
theorem PrimitiveComplexCharacter.L_analytic (χ : PrimitiveComplexCharacter) (z : ℂ) :
    AnalyticAt ℂ χ.L z := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact (DirichletCharacter.differentiable_LFunction χ.nontrivial).analyticAt z
theorem PrimitiveComplexCharacter.L_order_ne_top (χ : PrimitiveComplexCharacter) (z : ℂ) :
    analyticOrderAt χ.L z ≠ ⊤ := by
  intro h
  have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z χ.L_analytic).mp h
  have hn := χ.L_lower_re_two (2 : ℂ) (by norm_num)
  rw [he] at hn
  norm_num at hn
noncomputable def characterZeroOrder (χ : PrimitiveComplexCharacter) (z : ℂ) : ℤ :=
  divisor χ.L univ z
theorem characterZeroOrder_eq_local (χ : PrimitiveComplexCharacter) (t : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (characterZeroCenter t) (13 / 8 : ℝ)) :
    characterZeroOrder χ z =
      divisor χ.L (closedBall (characterZeroCenter t) (13 / 8 : ℝ)) z := by
  simp only [characterZeroOrder, AnalyticOnNhd.divisor_apply
    (show AnalyticOnNhd ℂ χ.L univ from fun z _ => χ.L_analytic z) (mem_univ z),
    AnalyticOnNhd.divisor_apply
    (show AnalyticOnNhd ℂ χ.L (closedBall (characterZeroCenter t) (13 / 8 : ℝ)) from
      fun z _ => χ.L_analytic z) hz]
theorem characterZeroOrder_sum_le_local (χ : PrimitiveComplexCharacter) (t : ℝ)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall (characterZeroCenter t) (13 / 8 : ℝ)) :
    ∑ z ∈ S, characterZeroOrder χ z ≤ characterLocalZeroMass χ t := by
  let D := divisor χ.L (closedBall (characterZeroCenter t) (13 / 8 : ℝ))
  have hfin := D.finiteSupport (isCompact_closedBall (characterZeroCenter t) (13 / 8 : ℝ))
  have hnonneg : ∀ z, 0 ≤ D z :=
    (show AnalyticOnNhd ℂ χ.L (closedBall (characterZeroCenter t) (13 / 8 : ℝ)) from
      fun z _ => χ.L_analytic z).divisor_nonneg
  calc
    _ = ∑ z ∈ S, D z := Finset.sum_congr rfl (fun z hz => characterZeroOrder_eq_local χ t z (hS z hz))
    _ ≤ ∑ z ∈ S ∪ hfin.toFinset, D z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro z _ _
      exact hnonneg z
    _ = ∑ᶠ z, D z := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro z hz
      exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr hz)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroMultiplicity
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszContourRectangle
namespace OAI
namespace Ostmann
open Complex Set
open scoped Interval
noncomputable def rieszContourWeight (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s * rieszMellinKernel s
theorem rieszContourWeight_analyticAt (X : ℝ) (hX : 0 < X) (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (rieszContourWeight X) s := by
  exact ((differentiable_id.const_cpow (.inl (by exact_mod_cast hX.ne'))).analyticAt s).mul
    (rieszMellinKernel_analyticAt_pos s hs)
theorem rieszContour_rectangle_zero (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (a b c d : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hne : ∀ s ∈ uIcc a b ×ℂ uIcc c d, χ.L s ≠ 0) :
    rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s)
      a b c d = 0 := by
  apply rectangleBoundaryIntegral_eq_zero
  intro s hs
  have hspos : 0 < s.re := ha.trans_le ((uIcc_of_le hab) ▸ hs.1).1
  have hl : AnalyticAt ℂ (fun s => -logDeriv χ.L s) s := by
    exact ((χ.L_analytic s).deriv.div (χ.L_analytic s) (hne s hs)).neg
  exact hl.mul (rieszContourWeight_analyticAt X hX s hspos)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszContourRectangle
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroCover
namespace OAI
namespace Ostmann
open Metric Set
open scoped BigOperators Classical
theorem character_strip_mem_disk (z : ℂ) (t : ℝ)
    (hr : 1 / 2 ≤ z.re) (hr' : z.re ≤ 1) (hi : |z.im - t| ≤ 1 / 2) :
    z ∈ closedBall (characterZeroCenter t) (13 / 8 : ℝ) := by
  rw [mem_closedBall, dist_eq_norm]
  have hs : ‖z - characterZeroCenter t‖ ^ 2 = (z.re - 2) ^ 2 + (z.im - t) ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two]
  have hire := abs_le.mp hi
  have hprod := mul_nonneg (show 0 ≤ z.re - 1 / 2 by linarith)
    (show 0 ≤ 1 - z.re by linarith)
  have hiprod := mul_nonneg (show 0 ≤ 1 / 2 - (z.im - t) by linarith)
    (show 0 ≤ 1 / 2 + (z.im - t) by linarith)
  nlinarith [norm_nonneg (z - characterZeroCenter t)]
noncomputable def characterOrdinateBins (T : ℝ) : Finset ℤ :=
  Finset.Icc ⌊-T⌋ ⌊T⌋
theorem characterOrdinateBins_mem (T : ℝ) (z : ℂ) (hz : |z.im| ≤ T) :
    ⌊z.im⌋ ∈ characterOrdinateBins T := by
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp hz).1, Int.floor_mono (abs_le.mp hz).2⟩
theorem characterOrdinateBins_card (T : ℝ) (hT : 0 ≤ T) :
    ((characterOrdinateBins T).card : ℝ) ≤ 2 * T + 2 := by
  have hle : ⌊-T⌋ ≤ ⌊T⌋ + 1 := by
    have h := Int.floor_mono (show -T ≤ T by linarith)
    omega
  have hc := Int.card_Icc_of_le _ _ hle
  have hc' : ((characterOrdinateBins T).card : ℝ) = (⌊T⌋ : ℝ) + 1 - (⌊-T⌋ : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  linarith [Int.floor_le T, Int.lt_floor_add_one (-T)]
theorem characterOrdinateBins_center_bound (T : ℝ) (n : ℤ)
    (hn : n ∈ characterOrdinateBins T) : |(n : ℝ) + 1 / 2| ≤ T + 1 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  have hlo' : (⌊-T⌋ : ℝ) ≤ n := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ ⌊T⌋ := by exact_mod_cast hhi
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (-T)], by linarith [Int.floor_le T]⟩
theorem character_floor_mem_disk (z : ℂ) (hr : 1 / 2 ≤ z.re) (hr' : z.re ≤ 1) :
    z ∈ closedBall (characterZeroCenter ((⌊z.im⌋ : ℝ) + 1 / 2)) (13 / 8 : ℝ) := by
  apply character_strip_mem_disk z _ hr hr'
  exact abs_le.mpr ⟨by linarith [Int.floor_le z.im], by linarith [Int.lt_floor_add_one z.im]⟩
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroCover
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRightZeroCount
namespace OAI
namespace Ostmann
open Metric Set
open scoped BigOperators Classical
theorem PrimitiveComplexCharacter.right_zero_sum_bound (χ : PrimitiveComplexCharacter)
    (T : ℝ) (hT : 0 ≤ T) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) :
    ∑ z ∈ S, (characterZeroOrder χ z : ℝ) ≤
      (2 * T + 2) * (Real.log (48 * (χ.modulus : ℝ) * (T + 3)) / Real.log (14 / 13)) := by
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hden : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 ≤ Real.log (48 * (χ.modulus : ℝ) * (T + 3)) / Real.log (14 / 13) := by
    apply div_nonneg _ hden.le
    apply Real.log_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hT]
  have hfiber (n : ℤ) (hn : n ∈ characterOrdinateBins T) :
      ∑ z ∈ S.filter (fun z => ⌊z.im⌋ = n), (characterZeroOrder χ z : ℝ) ≤
        Real.log (48 * (χ.modulus : ℝ) * (T + 3)) / Real.log (14 / 13) := by
    have hlocal := characterZeroOrder_sum_le_local χ ((n : ℝ) + 1 / 2)
      (S.filter fun z => ⌊z.im⌋ = n) (by
        intro z hz
        obtain ⟨hzS, hzn⟩ := Finset.mem_filter.mp hz
        simpa only [hzn] using character_floor_mem_disk z (hS z hzS).1 (hS z hzS).2.1)
    have hlocalR : ∑ z ∈ S.filter (fun z => ⌊z.im⌋ = n), (characterZeroOrder χ z : ℝ) ≤
        (characterLocalZeroMass χ ((n : ℝ) + 1 / 2) : ℝ) := by exact_mod_cast hlocal
    have hb := χ.local_zero_mass_bound ((n : ℝ) + 1 / 2)
    refine (hlocalR.trans hb).trans (div_le_div_of_nonneg_right ?_ hden.le)
    apply Real.log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn' := characterOrdinateBins_center_bound T n hn
    linarith
  calc
    _ = ∑ n ∈ characterOrdinateBins T,
        ∑ z ∈ S.filter (fun z => ⌊z.im⌋ = n), (characterZeroOrder χ z : ℝ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun z hz => characterOrdinateBins_mem T z (hS z hz).2.2) _
    _ ≤ ∑ _n ∈ characterOrdinateBins T,
        Real.log (48 * (χ.modulus : ℝ) * (T + 3)) / Real.log (14 / 13) :=
      Finset.sum_le_sum hfiber
    _ = ((characterOrdinateBins T).card : ℝ) *
        (Real.log (48 * (χ.modulus : ℝ) * (T + 3)) / Real.log (14 / 13)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (characterOrdinateBins_card T hT) hpos
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRightZeroCount
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroCountRate
namespace OAI
namespace Ostmann
open scoped BigOperators
theorem character_zero_log_cost (q T : ℝ) (hq : 1 ≤ q) (hT : 0 ≤ T) :
    Real.log (48 * q * (T + 3)) ≤ 8 * Real.log (q * (T + 2)) := by
  have hx : 2 ≤ q * (T + 2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hT]
  have hpow : (2 : ℝ) ^ 7 ≤ (q * (T + 2)) ^ 7 := pow_le_pow_left₀ (by norm_num) hx 7
  have hy : 48 * q * (T + 3) ≤ 72 * (q * (T + 2)) := by
    nlinarith [mul_nonneg (show 0 ≤ q by linarith) hT]
  have hfinal : 48 * q * (T + 3) ≤ (q * (T + 2)) ^ 8 := by
    calc
      _ ≤ 72 * (q * (T + 2)) := hy
      _ ≤ 2 ^ 7 * (q * (T + 2)) := by nlinarith
      _ ≤ (q * (T + 2)) ^ 7 * (q * (T + 2)) :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      _ = _ := by ring
  have hl := Real.log_le_log (show 0 < 48 * q * (T + 3) by positivity) hfinal
  simpa [Real.log_pow] using hl
theorem PrimitiveComplexCharacter.right_zero_sum_rate (χ : PrimitiveComplexCharacter)
    (T : ℝ) (hT : 0 ≤ T) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) :
    ∑ z ∈ S, (characterZeroOrder χ z : ℝ) ≤
      (16 / Real.log (14 / 13)) * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)) := by
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hden : 0 ≤ Real.log (14 / 13 : ℝ) := (Real.log_pos (by norm_num)).le
  calc
    _ ≤ (2 * T + 2) * (Real.log (48 * (χ.modulus : ℝ) * (T + 3)) / Real.log (14 / 13)) :=
      χ.right_zero_sum_bound T hT S hS
    _ ≤ (2 * T + 2) * (8 * Real.log ((χ.modulus : ℝ) * (T + 2)) / Real.log (14 / 13)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (character_zero_log_cost _ _ hq hT) hden) (by linarith)
    _ = _ := by ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroCountRate
section M_OAI_NumberTheory_Ostmann_Characters_CharacterFunctionalEquation
namespace OAI
namespace Ostmann
open Filter Set
open scoped Topology
noncomputable def PrimitiveComplexCharacter.inverse (χ : PrimitiveComplexCharacter) :
    PrimitiveComplexCharacter := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact {
    modulus := χ.modulus
    positive := χ.positive
    character := χ.character⁻¹
    primitive := by
      simpa only [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        using χ.primitive
    nontrivial := inv_ne_one.mpr χ.nontrivial }
@[simp] theorem PrimitiveComplexCharacter.inverse_modulus (χ : PrimitiveComplexCharacter) :
    χ.inverse.modulus = χ.modulus := rfl
noncomputable def PrimitiveComplexCharacter.completed (χ : PrimitiveComplexCharacter) : ℂ → ℂ :=
  @DirichletCharacter.completedLFunction χ.modulus ⟨χ.positive.ne'⟩ χ.character
noncomputable def PrimitiveComplexCharacter.gammaInverse (χ : PrimitiveComplexCharacter) : ℂ → ℂ :=
  fun s => (DirichletCharacter.gammaFactor χ.character s)⁻¹
theorem PrimitiveComplexCharacter.completed_analytic (χ : PrimitiveComplexCharacter) (z : ℂ) :
    AnalyticAt ℂ χ.completed z := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact (DirichletCharacter.differentiable_completedLFunction χ.nontrivial).analyticAt z
theorem PrimitiveComplexCharacter.gammaInverse_analytic (χ : PrimitiveComplexCharacter) (z : ℂ) :
    AnalyticAt ℂ χ.gammaInverse z := by
  classical
  unfold gammaInverse DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.differentiable_Gammaℝ_inv.analyticAt z
  · exact (Complex.differentiable_Gammaℝ_inv.comp
      (differentiable_id.add_const (1 : ℂ))).analyticAt z
theorem PrimitiveComplexCharacter.gammaInverse_ne_zero (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : 0 < z.re) : χ.gammaInverse z ≠ 0 := by
  classical
  unfold gammaInverse DirichletCharacter.gammaFactor
  split_ifs
  · exact inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
  · apply inv_ne_zero
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using (show 0 < z.re + 1 by linarith))
theorem PrimitiveComplexCharacter.L_eq_completed_mul (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : z ≠ 0) : χ.L z = χ.completed z * χ.gammaInverse z := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ.character z (.inl hz)).trans
    (div_eq_mul_inv _ _)
theorem PrimitiveComplexCharacter.L_order_eq_completed (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : 0 < z.re) : analyticOrderAt χ.L z = analyticOrderAt χ.completed z := by
  have he : χ.L =ᶠ[𝓝 z] fun s => χ.completed s * χ.gammaInverse s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with s hs
    apply χ.L_eq_completed_mul
    intro heq
    simp [heq] at hs
  rw [analyticOrderAt_congr he]
  rw [show (fun s => χ.completed s * χ.gammaInverse s) = χ.completed * χ.gammaInverse from rfl,
    analyticOrderAt_mul (χ.completed_analytic z) (χ.gammaInverse_analytic z),
    (χ.gammaInverse_analytic z).analyticOrderAt_eq_zero.mpr (χ.gammaInverse_ne_zero z hz), add_zero]
theorem PrimitiveComplexCharacter.rootNumber_ne_zero (χ : PrimitiveComplexCharacter) :
    @DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character ≠ 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  intro hz
  have he := χ.primitive.completedLFunction_one_sub (-1)
  rw [hz, mul_zero, zero_mul] at he
  norm_num at he
  have hL := χ.L_eq_completed_mul 2 (by norm_num)
  change χ.completed 2 = 0 at he
  rw [he, zero_mul] at hL
  have hlo := χ.L_lower_re_two (2 : ℂ) (by norm_num)
  rw [hL, norm_zero] at hlo
  norm_num at hlo
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterFunctionalEquation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroReflection
namespace OAI
namespace Ostmann
open Filter Set
open scoped Topology
theorem PrimitiveComplexCharacter.completed_order_reflection (χ : PrimitiveComplexCharacter)
    (s : ℂ) : analyticOrderAt χ.completed (1 - s) =
      analyticOrderAt χ.inverse.completed s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  let G : ℂ → ℂ := fun z => (χ.modulus : ℂ) ^ (z - 1 / 2) *
    DirichletCharacter.rootNumber χ.character
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hG : AnalyticAt ℂ G s :=
    (((differentiable_id.sub_const (1 / 2 : ℂ)).const_cpow (.inl hq)).mul_const
      (DirichletCharacter.rootNumber χ.character)).analyticAt s
  have hGne : G s ≠ 0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hq)) χ.rootNumber_ne_zero
  have he : χ.completed ∘ (fun z => 1 - z) = G * χ.inverse.completed := by
    funext z
    exact χ.primitive.completedLFunction_one_sub z
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero
    (f := χ.completed) (z₀ := s)
    (show AnalyticAt ℂ (fun z => 1 - z) s from analyticAt_const.sub analyticAt_id)
    (show deriv (fun z : ℂ => 1 - z) s ≠ 0 by
      change deriv (fun z : ℂ => 1 - id z) s ≠ 0
      rw [((hasDerivAt_id s).const_sub (1 : ℂ)).deriv]
      norm_num)
  rw [he, analyticOrderAt_mul hG (χ.inverse.completed_analytic s),
    hG.analyticOrderAt_eq_zero.mpr hGne, zero_add] at hcomp
  exact hcomp.symm
theorem PrimitiveComplexCharacter.L_order_reflection (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    analyticOrderAt χ.L (1 - s) = analyticOrderAt χ.inverse.L s := by
  rw [χ.L_order_eq_completed (1 - s) (by simp; linarith),
    χ.inverse.L_order_eq_completed s hs]
  exact χ.completed_order_reflection s
theorem characterZeroOrder_reflection (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    characterZeroOrder χ (1 - s) = characterZeroOrder χ.inverse s := by
  rw [characterZeroOrder, characterZeroOrder,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (show AnalyticOnNhd ℂ χ.L univ from fun z _ => χ.L_analytic z) (mem_univ _),
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (show AnalyticOnNhd ℂ χ.inverse.L univ from fun z _ => χ.inverse.L_analytic z) (mem_univ _),
    χ.L_order_reflection s hs hs']
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroReflection
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterFullZeroCount
namespace OAI
namespace Ostmann
open Set
open scoped BigOperators Classical
theorem PrimitiveComplexCharacter.full_zero_sum_rate (χ : PrimitiveComplexCharacter)
    (T : ℝ) (hT : 0 ≤ T) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T) :
    ∑ z ∈ S, (characterZeroOrder χ z : ℝ) ≤
      (32 / Real.log (14 / 13)) * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)) := by
  let A := S.filter (fun z => 1 / 2 ≤ z.re)
  let B := S.filter (fun z => ¬ 1 / 2 ≤ z.re)
  let C := B.image (fun z : ℂ => 1 - z)
  have hA := χ.right_zero_sum_rate T hT A (by
    intro z hz
    obtain ⟨hzS, hzre⟩ := Finset.mem_filter.mp hz
    exact ⟨hzre, (hS z hzS).2.1.le, (hS z hzS).2.2⟩)
  have hC := χ.inverse.right_zero_sum_rate T hT C (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hzS, hzre⟩ := Finset.mem_filter.mp hz
    obtain ⟨hr, hr', hi⟩ := hS z hzS
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      zero_sub, abs_neg]
    exact ⟨by linarith, by linarith, hi⟩)
  have heq : ∑ z ∈ B, (characterZeroOrder χ z : ℝ) =
      ∑ w ∈ C, (characterZeroOrder χ.inverse w : ℝ) := by
    dsimp only [C]
    rw [Finset.sum_image (by
      intro z hz w hw he
      exact sub_right_injective he)]
    apply Finset.sum_congr rfl
    intro z hz
    have hzS := (Finset.mem_filter.mp hz).1
    obtain ⟨hr, hr', hi⟩ := hS z hzS
    have hh := characterZeroOrder_reflection χ (1 - z)
      (by simp; linarith) (by simp; linarith)
    rw [show (1 : ℂ) - (1 - z) = z by ring] at hh
    exact_mod_cast hh
  have hsplit : ∑ z ∈ S, (characterZeroOrder χ z : ℝ) =
      (∑ z ∈ A, (characterZeroOrder χ z : ℝ)) + ∑ z ∈ B, (characterZeroOrder χ z : ℝ) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun z => 1 / 2 ≤ z.re)
      (fun z => (characterZeroOrder χ z : ℝ))).symm
  rw [hsplit, heq]
  simp only [PrimitiveComplexCharacter.inverse_modulus] at hC
  calc
    _ ≤ (16 / Real.log (14 / 13)) * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)) +
        (16 / Real.log (14 / 13)) * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)) :=
      add_le_add hA hC
    _ = _ := by ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterFullZeroCount
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroSet
namespace OAI
namespace Ostmann
open Metric Set MeromorphicOn
open scoped BigOperators Classical
theorem characterZeroOrder_eq_nat (χ : PrimitiveComplexCharacter) (z : ℂ) :
    characterZeroOrder χ z = (analyticOrderNatAt χ.L z : ℤ) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (χ.L_order_ne_top z)
  rw [characterZeroOrder, AnalyticOnNhd.divisor_apply
    (show AnalyticOnNhd ℂ χ.L univ from fun z _ => χ.L_analytic z) (mem_univ z)]
  simp [analyticOrderNatAt, ← hn]
theorem characterZeroOrder_pos_iff (χ : PrimitiveComplexCharacter) (z : ℂ) :
    0 < characterZeroOrder χ z ↔ χ.L z = 0 := by
  rw [characterZeroOrder_eq_nat, Int.natCast_pos]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (χ.L_order_ne_top z)
  have hnat : analyticOrderNatAt χ.L z = n := by simp [analyticOrderNatAt, ← hn]
  rw [hnat]
  have hf := (χ.L_analytic z).analyticOrderAt_ne_zero
  have hnzero : n ≠ 0 ↔ χ.L z = 0 := by simpa only [← hn, Nat.cast_ne_zero] using hf
  exact Nat.pos_iff_ne_zero.trans hnzero
def complexCharacterZeros (χ : PrimitiveComplexCharacter) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ χ.L z = 0}
theorem PrimitiveComplexCharacter.strip_zeros_finite (χ : PrimitiveComplexCharacter) (T : ℝ) :
    {z : ℂ | z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T}.Finite := by
  by_cases hT : 0 ≤ T
  · let K := closedBall (0 : ℂ) (T + 1)
    have ha : AnalyticOnNhd ℂ χ.L K := fun z _ => χ.L_analytic z
    apply ((divisor χ.L K).finiteSupport (isCompact_closedBall _ _)).subset
    intro z hz
    obtain ⟨⟨hr, hr', hzero⟩, hi⟩ := hz
    have hzK : z ∈ K := by
      rw [mem_closedBall, dist_zero_right]
      have hn := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hr] at hn
      linarith
    have hdiv : divisor χ.L K z = characterZeroOrder χ z := by
      rw [ha.divisor_apply hzK, characterZeroOrder,
        AnalyticOnNhd.divisor_apply
          (show AnalyticOnNhd ℂ χ.L univ from fun z _ => χ.L_analytic z) (mem_univ z)]
    change divisor χ.L K z ≠ 0
    rw [hdiv]
    exact ne_of_gt ((characterZeroOrder_pos_iff χ z).mpr hzero)
  · have he : {z : ℂ | z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hT ((abs_nonneg z.im).trans hz.2)
    rw [he]
    exact finite_empty
theorem PrimitiveComplexCharacter.zeros_countable (χ : PrimitiveComplexCharacter) :
    (complexCharacterZeros χ).Countable := by
  apply (Set.countable_iUnion (fun n : ℕ => (χ.strip_zeros_finite (n : ℝ)).countable)).mono
  intro z hz
  obtain ⟨n, hn⟩ := exists_nat_ge |z.im|
  exact Set.mem_iUnion.mpr ⟨n, hz, hn⟩
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroSet
section M_OAI_NumberTheory_Ostmann_Characters_CharacterLogDerivativePole
namespace OAI
namespace Ostmann
open Filter
open scoped Topology
theorem PrimitiveComplexCharacter.logDeriv_local_split (χ : PrimitiveComplexCharacter)
    (z : ℂ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      logDeriv χ.L =ᶠ[𝓝[≠] z] fun w =>
        (analyticOrderNatAt χ.L z : ℂ) / (w - z) + logDeriv g w := by
  obtain ⟨g, hg, hgne, he⟩ := (χ.L_analytic z).analyticOrderAt_ne_top.mp (χ.L_order_ne_top z)
  have he' : χ.L =ᶠ[𝓝 z] fun w => (w - z) ^ analyticOrderNatAt χ.L z * g w := by
    simpa only [smul_eq_mul] using he
  have hlog := logDeriv_congr_nhds he'
  refine ⟨g, hg, hgne, ?_⟩
  filter_upwards [hlog.filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hgne).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hgw hgnw hwz
  have hnz : w - z ≠ 0 := sub_ne_zero.mpr hwz
  rw [hw, logDeriv_fun_mul (f := fun u : ℂ => (u - z) ^ analyticOrderNatAt χ.L z)
    (g := g) w (pow_ne_zero _ hnz) hgnw
    ((differentiableAt_id.sub_const z).pow _) hgw.differentiableAt]
  have hp : logDeriv (fun u : ℂ => (u - z) ^ analyticOrderNatAt χ.L z) w =
      (analyticOrderNatAt χ.L z : ℂ) * logDeriv (fun u : ℂ => u - z) w := by
    simpa only [id_eq] using logDeriv_fun_pow
      (f := fun u : ℂ => u - z) (x := w) (differentiableAt_id.sub_const z)
      (analyticOrderNatAt χ.L z)
  rw [hp]
  simp [logDeriv_apply, div_eq_mul_inv]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterLogDerivativePole
section M_OAI_NumberTheory_Ostmann_ZeroDensity_SmoothDirichletIntegral
namespace OAI
namespace Ostmann
open MeasureTheory
open scoped BigOperators
theorem PrimitiveComplexCharacter.mangoldt_LSeries_eq (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (characterMangoldtCoefficient χ) s = -deriv χ.L s / χ.L s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  change LSeries (characterMangoldtCoefficient χ) s =
    -deriv (DirichletCharacter.LFunction χ.character) s / DirichletCharacter.LFunction χ.character s
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ.character hs,
    DirichletCharacter.LFunction_eq_LSeries χ.character hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ.character hs
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_SmoothDirichletIntegral
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszPoleRectangle
namespace OAI
namespace Ostmann
open Complex Filter Set
open scoped Topology Interval
theorem rieszWeight_dslope_analytic (X : ℝ) (hX : 0 < X) (β : ℂ) (hβ : 0 < β.re)
    (s : ℂ) (hs : 0 < s.re) : AnalyticAt ℂ (dslope (rieszContourWeight X) β) s := by
  by_cases he : s = β
  · subst s
    obtain ⟨p, hp⟩ := rieszContourWeight_analyticAt X hX β hβ
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hh : dslope (rieszContourWeight X) β =ᶠ[𝓝 s]
        (fun z => (z - β)⁻¹ * (rieszContourWeight X z - rieszContourWeight X β)) := by
      filter_upwards [isOpen_ne.mem_nhds he] with z hz
      rw [dslope_of_ne _ hz]
      rfl
    exact (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr he)).mul
      ((rieszContourWeight_analyticAt X hX s hs).sub analyticAt_const)).congr hh.symm
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszPoleRectangle
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszSingleZeroRectangle
namespace OAI
namespace Ostmann
open Complex Filter Set
open scoped Topology Interval
theorem rieszContour_regular_part (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (z : ℂ) (hz : 0 < z.re) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧
      (fun s => -logDeriv χ.L s * rieszContourWeight X s +
        (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z / (s - z)) =ᶠ[𝓝[≠] z] R := by
  obtain ⟨g, hg, hgne, hsplit⟩ := χ.logDeriv_local_split z
  let W := rieszContourWeight X
  have hW : AnalyticAt ℂ W z := rieszContourWeight_analyticAt X hX z hz
  have hds := rieszWeight_dslope_analytic X hX z hz z hz
  have hlog : AnalyticAt ℂ (logDeriv g) z := hg.deriv.div hg hgne
  let R : ℂ → ℂ := fun s => -(analyticOrderNatAt χ.L z : ℂ) * dslope W z s - logDeriv g s * W s
  refine ⟨R, (analyticAt_const.mul hds).sub (hlog.mul hW), ?_⟩
  filter_upwards [hsplit, self_mem_nhdsWithin] with s hs hsz
  rw [hs]
  dsimp only [R]
  rw [dslope_of_ne W hsz]
  simp only [slope, smul_eq_mul, vsub_eq_sub]
  ring
theorem rieszContour_single_regularization (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (K : Set ℂ) (z : ℂ) (hz : 0 < z.re)
    (hK : ∀ s ∈ K, 0 < s.re) (hzeros : ∀ s ∈ K, χ.L s = 0 → s = z) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F K ∧ ∀ s ≠ z,
      F s = -logDeriv χ.L s * rieszContourWeight X s +
        (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z / (s - z) := by
  classical
  obtain ⟨R, hR, heR⟩ := rieszContour_regular_part χ X hX z hz
  let f : ℂ → ℂ := fun s => -logDeriv χ.L s * rieszContourWeight X s +
    (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z / (s - z)
  let F : ℂ → ℂ := fun s => if s = z then R z else f s
  refine ⟨F, ?_, fun s hs => by simp [F, hs, f]⟩
  intro s hsK
  by_cases hs : s = z
  · subst s
    apply hR.congr
    have he : ∀ᶠ s in 𝓝 z, s ≠ z → f s = R s := by
      simpa only [mem_compl_iff, mem_singleton_iff, f] using (eventually_nhdsWithin_iff.mp heR)
    filter_upwards [he] with s hs
    by_cases hsz : s = z
    · simp [F, hsz]
    · simpa only [F, ite_eq_right hsz] using (hs hsz).symm
  · have hn : χ.L s ≠ 0 := fun he => hs (hzeros s hsK he)
    have hf : AnalyticAt ℂ f s := by
      apply (((χ.L_analytic s).deriv.div (χ.L_analytic s) hn).neg.mul
        (rieszContourWeight_analyticAt X hX s (hK s hsK))).add
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)
    apply hf.congr
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    simp [F, ht]
theorem rieszContour_single_zero_rectangle (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (a b c d : ℝ) (z : ℂ)
    (ha : 0 < a) (haz : a < z.re) (hzb : z.re < b) (hcz : c < z.im) (hzd : z.im < d)
    (hzeros : ∀ s ∈ uIcc a b ×ℂ uIcc c d, χ.L s = 0 → s = z) :
    rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s) a b c d =
      -(2 * (Real.pi : ℂ) * I) *
        ((analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z) := by
  let f : ℂ → ℂ := fun s => -logDeriv χ.L s * rieszContourWeight X s
  let v : ℂ := (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z
  let p : ℂ → ℂ := fun s => v * (s - z)⁻¹
  have hpos (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc c d) : 0 < s.re :=
    ha.trans_le ((uIcc_of_le (haz.trans hzb).le) ▸ hs.1).1
  obtain ⟨F, hF, heF⟩ := rieszContour_single_regularization χ X hX
    (uIcc a b ×ℂ uIcc c d) z (ha.trans haz) hpos hzeros
  have hnot (s : ℂ) (hs : s ∈ contourRectangleBoundary a b c d) : s ≠ z :=
    contourBoundary_ne_interior ⟨haz, hzb, hcz, hzd⟩ hs
  have hf : RectangleIntegrable f a b c d := by
    apply rectangleIntegrable_of_continuousOn
    intro s hs
    have hn : χ.L s ≠ 0 := fun he => hnot s hs (hzeros s ⟨hs.1, hs.2.1⟩ he)
    exact ((((χ.L_analytic s).deriv.div (χ.L_analytic s) hn).neg).mul
      (rieszContourWeight_analyticAt X hX s (hpos s ⟨hs.1, hs.2.1⟩))).continuousAt.continuousWithinAt
  have hp : RectangleIntegrable p a b c d :=
    (rectangleIntegrable_sub_inv ⟨haz, hzb, hcz, hzd⟩).const_mul v
  have he : rectangleBoundaryIntegral F a b c d =
      rectangleBoundaryIntegral (fun s => f s + p s) a b c d := by
    apply rectangleBoundaryIntegral_congr
    intro s hs
    simpa only [f, p, v, div_eq_mul_inv] using heF s (hnot s hs)
  have hzero := rectangleBoundaryIntegral_eq_zero hF
  have hpval : rectangleBoundaryIntegral p a b c d = (2 * (Real.pi : ℂ) * I) * v := by
    rw [show p = (fun s => v * (s - z)⁻¹) from rfl, rectangleBoundaryIntegral_const_mul,
      rectangleBoundaryIntegral_sub_inv z a b c d haz hzb hcz hzd]
    ring
  rw [he, rectangleBoundaryIntegral_add hf hp, hpval] at hzero
  change rectangleBoundaryIntegral f a b c d = -(2 * (Real.pi : ℂ) * I) * v
  linear_combination hzero
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszSingleZeroRectangle
section M_PrimeNumberTheoremAnd_Mathlib_Analysis_Complex_Basic
section
namespace Complex
theorem div_sub_one_eq_one_add_one_div (z : ℂ) (hz : z ≠ 1) : z / (z - 1) = 1 + (z - 1)⁻¹ := by
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  calc
    z / (z - 1) = ((z - 1) + 1) / (z - 1) := by ring_nf
    _ = (z - 1) / (z - 1) + 1 / (z - 1) := by rw [add_div]
    _ = 1 + (z - 1)⁻¹ := by simp [div_eq_mul_inv, h]
lemma exists_norm_bound_on_closedBall {f : ℂ → ℂ} {R : ℝ}
    (hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  exact (hM z (Metric.mem_closedBall.mpr (by simpa using hz))).trans (le_max_left _ _)
theorem exists_pos_radius_forall_mem_ball_re_ge {z₀ : ℂ} {a : ℝ} (ha : a < z₀.re) :
    ∃ δ > 0, ∀ (x y : ℂ), dist x z₀ < δ → dist y x < δ → a ≤ y.re := by
  set δ : ℝ := (z₀.re - a) / 2 with hδdef
  have hpos : 0 < z₀.re - a := sub_pos.mpr ha
  have hδpos : 0 < δ := by simpa [hδdef] using half_pos hpos
  refine ⟨δ, hδpos, ?_⟩
  intro x y hx hy
  have htri : dist y z₀ ≤ dist y x + dist x z₀ := dist_triangle y x z₀
  have hsumlt : dist y x + dist x z₀ < δ + δ := add_lt_add hy hx
  have hnorm_lt : ‖y - z₀‖ < δ + δ := by simpa [dist_eq_norm] using lt_of_le_of_lt htri hsumlt
  have hdeltaSum : δ + δ = z₀.re - a := by simp [hδdef, add_halves]
  have hnorm_lt_re : ‖y - z₀‖ < z₀.re - a := by simpa [hdeltaSum] using hnorm_lt
  have h_eps_lt : a < z₀.re - ‖y - z₀‖ := by
    have hsum' : a + ‖y - z₀‖ < z₀.re := by
      simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using
        (add_lt_add_left hnorm_lt_re a)
    simpa [lt_sub_iff_add_lt] using hsum'
  have hre_lower : -‖y - z₀‖ ≤ (y - z₀).re := (abs_le.mp (abs_re_le_norm (y - z₀))).1
  have hyge : z₀.re - ‖y - z₀‖ ≤ y.re := by
    have h' : z₀.re + (-‖y - z₀‖) ≤ z₀.re + (y - z₀).re := add_le_add_right hre_lower z₀.re
    have h'' : z₀.re + (y - z₀).re = y.re := by
      simp [sub_eq_add_neg]
    simpa [sub_eq_add_neg, h''] using h'
  exact le_of_lt (lt_of_lt_of_le h_eps_lt hyge)
end Complex
end
end M_PrimeNumberTheoremAnd_Mathlib_Analysis_Complex_Basic
section M_PrimeNumberTheoremAnd_Mathlib_Analysis_Complex_Convex
section
namespace Complex
theorem isPathConnected_halfSpace_re_gt_diff_singleton (a : ℝ) (p : ℂ) (hp : a < p.re) :
    IsPathConnected ({z : ℂ | a < z.re} \ ({p} : Set ℂ)) := by
  classical
  let S1 : Set ℂ := {z : ℂ | a < z.re ∧ z.im < p.im}
  let S2 : Set ℂ := {z : ℂ | a < z.re ∧ z.re < p.re}
  let S3 : Set ℂ := {z : ℂ | a < z.re ∧ p.im < z.im}
  let S4 : Set ℂ := {z : ℂ | p.re < z.re}
  have hS1conv : Convex ℝ S1 := by
    have h1 : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_re_gt (r := a)
    have h2 : Convex ℝ {z : ℂ | z.im < p.im} := convex_halfSpace_im_lt (r := p.im)
    simpa [S1, Set.ofPred_and] using h1.inter h2
  have hS2conv : Convex ℝ S2 := by
    have h1 : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_re_gt (r := a)
    have h2 : Convex ℝ {z : ℂ | z.re < p.re} := convex_halfSpace_re_lt (r := p.re)
    simpa [S2, Set.ofPred_and] using h1.inter h2
  have hS3conv : Convex ℝ S3 := by
    have h1 : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_re_gt (r := a)
    have h2 : Convex ℝ {z : ℂ | p.im < z.im} := convex_halfSpace_im_gt (r := p.im)
    simpa [S3, Set.ofPred_and] using h1.inter h2
  have hS4conv : Convex ℝ S4 := by
    simpa [S4] using (convex_halfSpace_re_gt (r := p.re))
  have hS1ne : S1.Nonempty := by
    refine ⟨((max a p.re) + 1 : ℝ) + (p.im - 1) * Complex.I, ?_⟩
    have h1 : a < (max a p.re) + 1 := by
      have : a ≤ max a p.re := le_max_left _ _
      exact lt_of_le_of_lt this (by linarith)
    have h2 : (p.im - 1) < p.im := by linarith
    simpa [S1, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      using And.intro h1 h2
  have hS2ne : S2.Nonempty := by
    refine ⟨((a + p.re) / 2 : ℝ) + (p.im : ℝ) * Complex.I, ?_⟩
    have h1 : a < (a + p.re) / 2 := by linarith
    have h2 : (a + p.re) / 2 < p.re := by linarith
    simpa [S2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      using And.intro h1 h2
  have hS3ne : S3.Nonempty := by
    refine ⟨((max a p.re) + 1 : ℝ) + (p.im + 1) * Complex.I, ?_⟩
    have h1 : a < (max a p.re) + 1 := by
      have : a ≤ max a p.re := le_max_left _ _
      exact lt_of_le_of_lt this (by linarith)
    have h2 : p.im < (p.im + 1) := by linarith
    simpa [S3, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      using And.intro h1 h2
  have hS4ne : S4.Nonempty := by
    refine ⟨(p.re + 1 : ℝ) + (0 : ℝ) * Complex.I, ?_⟩
    have : p.re < p.re + 1 := by linarith
    simp [S4, Complex.add_re]
  have hS1pc : IsPathConnected S1 := (hS1conv.isPathConnected hS1ne)
  have hS2pc : IsPathConnected S2 := (hS2conv.isPathConnected hS2ne)
  have hS3pc : IsPathConnected S3 := (hS3conv.isPathConnected hS3ne)
  have hS4pc : IsPathConnected S4 := (hS4conv.isPathConnected hS4ne)
  let A : Set ℂ := S1 ∪ S2
  let B : Set ℂ := S3 ∪ S4
  have hS1S2_int : (S1 ∩ S2).Nonempty := by
    refine ⟨((a + p.re) / 2 : ℝ) + (p.im - (1/2)) * Complex.I, ?_⟩
    have h1a : a < (a + p.re) / 2 := by linarith
    have h1b : (p.im - (1/2)) < p.im := by linarith
    have h2a : a < (a + p.re) / 2 := by linarith
    have h2b : (a + p.re) / 2 < p.re := by linarith
    constructor
    · simpa [S1, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h1a h1b
    · simpa [S2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h2a h2b
  have hApc : IsPathConnected A :=
    IsPathConnected.union (U := S1) (V := S2) hS1pc hS2pc (by
      rcases hS1S2_int with ⟨z, hz⟩; exact ⟨z, hz⟩)
  have hS3S4_int : (S3 ∩ S4).Nonempty := by
    refine ⟨(p.re + 1 : ℝ) + (p.im + 1) * Complex.I, ?_⟩
    have h3a : a < p.re + 1 := lt_trans hp (by linarith)
    have h3b : p.im < p.im + 1 := by linarith
    have h4 : p.re < p.re + 1 := by linarith
    constructor
    · simpa [S3, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h3a h3b
    · simp [S4, Complex.add_re, Complex.mul_re]
  have hBpc : IsPathConnected B :=
    IsPathConnected.union (U := S3) (V := S4) hS3pc hS4pc (by
      rcases hS3S4_int with ⟨z, hz⟩; exact ⟨z, hz⟩)
  have hABint : (A ∩ B).Nonempty := by
    refine ⟨(p.re + 1 : ℝ) + (p.im - 1) * Complex.I, ?_⟩
    constructor
    · refine Or.inl ?_
      have h1 : a < p.re + 1 := lt_trans hp (by linarith)
      have h2 : (p.im - 1) < p.im := by linarith
      simpa [S1, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h1 h2
    · refine Or.inr ?_
      have h4 : p.re < p.re + 1 := by linarith
      simp [S4, Complex.add_re, Complex.mul_re]
  have hUnionPC : IsPathConnected (A ∪ B) :=
    IsPathConnected.union (U := A) (V := B) hApc hBpc (by
      rcases hABint with ⟨z, hz⟩; exact ⟨z, hz⟩)
  have hcover : ({z : ℂ | a < z.re} \ ({p} : Set ℂ)) = A ∪ B := by
    ext z; constructor
    · intro hz
      rcases hz with ⟨hzH, hznot⟩
      rcases lt_trichotomy z.re p.re with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hzH, hlt⟩)
      · rcases lt_trichotomy z.im p.im with himlt | himeq | himgt
        · exact Or.inl (Or.inl ⟨hzH, himlt⟩)
        · have hz_eq : z = p := by
            have hzdecomp : (z.re : ℂ) + (z.im : ℝ) * Complex.I = z := by simp
            have hpdecomp : (p.re : ℂ) + (p.im : ℝ) * Complex.I = p := by simp
            have : (z.re : ℂ) + (z.im : ℝ) * Complex.I = (p.re : ℂ) + (p.im : ℝ) * Complex.I := by
              simp [heq, himeq]
            simpa [hzdecomp, hpdecomp] using this
          have : z ∈ ({p} : Set ℂ) := by simp [Set.mem_singleton_iff, hz_eq]
          exact (hznot this).elim
        · exact Or.inr (Or.inl ⟨hzH, himgt⟩)
      · exact Or.inr (Or.inr hgt)
    · intro hz
      have hzH : a < z.re := by
        rcases hz with hA | hB
        · rcases hA with hS1 | hS2
          · exact hS1.1
          · exact hS2.1
        · rcases hB with hS3 | hS4
          · exact hS3.1
          · exact lt_trans hp hS4
      have hzneq : z ≠ p := by
        rcases hz with hA | hB
        · rcases hA with hS1 | hS2
          · intro h
            have : z.im = p.im := by simp [h]
            have : z.im < z.im := by simpa [this] using hS1.2
            exact lt_irrefl _ this
          · intro h
            have : z.re = p.re := by simp [h]
            exact (ne_of_lt hS2.2) this
        · rcases hB with hS3 | hS4
          · intro h
            have : p.im = z.im := by simp [h]
            have : z.im < z.im := by simpa [this] using hS3.2
            exact lt_irrefl _ this
          · intro h
            have : p.re = z.re := by simp [h]
            exact (ne_of_gt hS4) this.symm
      exact And.intro hzH (by intro hzmem; exact hzneq (by simpa [Set.mem_singleton_iff] using hzmem))
  simpa [hcover] using hUnionPC
end Complex
end
end M_PrimeNumberTheoremAnd_Mathlib_Analysis_Complex_Convex
section M_PrimeNumberTheoremAnd_Mathlib_MeasureTheory_Integral_IntegrableOn
section
namespace MeasureTheory
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ : Measure α} {s : Set α}
lemma IntegrableOn.mono' {f : α → E} {g : α → ℝ} (hg : IntegrableOn g s μ)
    (hf : AEStronglyMeasurable f (μ.restrict s))
    (h : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ g x) : IntegrableOn f s μ := by
  exact Integrable.mono' hg hf h
end MeasureTheory
end
end M_PrimeNumberTheoremAnd_Mathlib_MeasureTheory_Integral_IntegrableOn
section M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_ImproperIntegrals
section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
theorem integral_interval_rpow_neg_one_sub {ε m n : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ u in m..n, u ^ (-1 - ε) = (m ^ (-ε) - n ^ (-ε)) / ε := by
  have h0notIcc : (0 : ℝ) ∉ Set.Icc m n := by
    intro hx
    exact (not_le.mpr (lt_of_lt_of_le zero_lt_one hm)) hx.1
  have h0not : (0 : ℝ) ∉ Set.uIcc m n := by simpa [uIcc_of_le hmn] using h0notIcc
  have hrne : (-1 - ε) ≠ (-1 : ℝ) := by
    intro h
    exact (ne_of_gt hε) (by linarith [h])
  have hint : ∫ u in m..n, u ^ (-1 - ε)
      = (n ^ ((-1 - ε) + 1) - m ^ ((-1 - ε) + 1)) / ((-1 - ε) + 1) := by
    simpa using integral_rpow (a := m) (b := n) (r := -1 - ε) (Or.inr ⟨hrne, h0not⟩)
  calc
    ∫ u in m..n, u ^ (-1 - ε)
        = (n ^ ((-1 - ε) + 1) - m ^ ((-1 - ε) + 1)) / ((-1 - ε) + 1) := hint
    _ = (n ^ (-ε) - m ^ (-ε)) / (-ε) := by
      simp [sub_eq_add_neg, add_left_comm, add_comm]
    _ = (m ^ (-ε) - n ^ (-ε)) / ε := by ring
theorem integral_interval_rpow_neg_le {ε m n : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ u in m..n, u ^ (-1 - ε) ≤ (1 / ε) * m ^ (-ε) := by
  rw [integral_interval_rpow_neg_one_sub hε hm hmn, div_eq_mul_one_div, mul_comm]
  gcongr
  exact sub_le_self _ (Real.rpow_nonneg (le_trans zero_le_one (le_trans hm hmn)) _)
theorem intervalIntegral.tendsto_integral_Ioi_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (g : ℝ → ℝ) (c : ℝ)
    (hfm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Ioi c)))
    (hbound : ∀ᵐ u ∂MeasureTheory.volume.restrict (Ioi c), ‖f u‖ ≤ g u)
    (hg : MeasureTheory.IntegrableOn g (Ioi c) MeasureTheory.volume) :
    Tendsto (fun N : ℕ => ∫ u in c..N, f u) atTop (𝓝 (∫ u in Ioi c, f u)) :=
  intervalIntegral_tendsto_integral_Ioi c (MeasureTheory.IntegrableOn.mono' hg hfm hbound)
    tendsto_natCast_atTop_atTop
theorem integral_Ioi_rpow_neg_re_sub_one {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) = 1 / s.re := by
  have ha : (-s.re - 1) < -1 := by linarith
  have hc : 0 < (1 : ℝ) := zero_lt_one
  have h := integral_Ioi_rpow_of_lt (a := (-s.re - 1)) ha (c := (1 : ℝ)) hc
  have h' : ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) = - (1 : ℝ) ^ (-s.re) / (-s.re) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  calc
    ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1)
        = - (1 : ℝ) ^ (-s.re) / (-s.re) := h'
    _ = - (1 : ℝ) / (-s.re) := by simp [Real.one_rpow]
    _ = 1 / s.re := by simp
end
end M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_ImproperIntegrals
section M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZeta
section
open scoped BigOperators Topology
open Complex Filter Real Set
def verticalLine (σ t : ℝ) : ℂ := σ + t * Complex.I
lemma verticalLine_re (σ t : ℝ) : (verticalLine σ t).re = σ := by
  simp only [verticalLine, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero]
  ring
lemma verticalLine_im (σ t : ℝ) : (verticalLine σ t).im = t := by
  simp only [verticalLine, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero]
  ring
lemma verticalLine_add_const (s : ℂ) (h t : ℝ) :
    s + (h : ℂ) + t * Complex.I = verticalLine (s.re + h) (s.im + t) := by
  apply Complex.ext
  · simp [verticalLine, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      add_assoc, add_comm]
  · simp [verticalLine, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, add_assoc, add_comm]
namespace Nat.Primes
lemma norm_cpow_neg_lt_one (p : Nat.Primes) (s : ℂ) (hs : 1 < s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have hx1 : 1 < ((p : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (p.2.two_le : 2 ≤ (p : ℕ))
    exact lt_of_lt_of_le one_lt_two h2
  have hx0 : 0 < ((p : ℕ) : ℝ) := lt_trans zero_lt_one hx1
  have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) :=
    Complex.norm_cpow_eq_rpow_re_of_pos hx0 (-s)
  have hz : -s.re < 0 := neg_lt_zero.mpr (lt_trans zero_lt_one hs)
  simpa [hnorm] using Real.rpow_lt_one_of_one_lt_of_neg hx1 hz
lemma norm_cpow_neg_eq_rpow_neg_re (p : Nat.Primes) (s : ℂ) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) := by
  have hx : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.property.pos
  simpa [Complex.ofReal_natCast, Complex.neg_re] using
    Complex.norm_cpow_eq_rpow_re_of_pos hx (-s)
lemma cpow_neg_ofReal (p : Nat.Primes) (r : ℝ) :
    (((((p : ℕ) : ℝ) ^ (-r)) : ℝ) : ℂ) = ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)) := by
  have hp : 0 ≤ ((p : ℕ) : ℝ) := by positivity
  simpa using Complex.ofReal_cpow (x := ((p : ℕ) : ℝ)) (hx := hp) (y := -r)
lemma cast_inv_one_add (p : Nat.Primes) (r : ℝ) :
    ((1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹) =
      (((1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) := by
  calc
    ((1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹)
        = ((1 + (((((p : ℕ) : ℝ) ^ (-r)) : ℝ) : ℂ))⁻¹) := by rw [← cpow_neg_ofReal p r]
    _ = (((1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) := by
      simp [Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_one]
lemma norm_cast_inv_one_add (p : Nat.Primes) (r : ℝ) :
    ‖((1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹)‖ = (1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ := by
  have hden : 0 ≤ 1 + ((p : ℕ) : ℝ) ^ (-r) := by positivity
  rw [cast_inv_one_add, Complex.norm_real]
  exact Real.norm_of_nonneg (inv_nonneg.mpr hden)
lemma norm_one_sub_cpow_neg_vertical_le (p : Nat.Primes) (σ t : ℝ) :
    ‖(1 - ((p : ℕ) : ℂ) ^ (-verticalLine σ t))‖ ≤ 1 + ((p : ℕ) : ℝ) ^ (-σ) := by
  set s := verticalLine σ t
  have hre : s.re = σ := verticalLine_re σ t
  calc
    ‖1 - ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 + ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
      simpa [sub_eq_add_neg, norm_one, norm_neg] using
        norm_add_le (1 : ℂ) (-((p : ℕ) : ℂ) ^ (-s))
    _ = 1 + ((p : ℕ) : ℝ) ^ (-σ) := by rw [norm_cpow_neg_eq_rpow_neg_re, hre]
lemma one_sub_cpow_neg_vertical_ne_zero (p : Nat.Primes) (σ t : ℝ) (hσ : 1 < σ) :
    1 - ((p : ℕ) : ℂ) ^ (-verticalLine σ t) ≠ 0 := by
  intro h
  set s := verticalLine σ t
  have hs : 1 < s.re := by rw [verticalLine_re]; exact hσ
  have hp_eq_one : ((p : ℕ) : ℂ) ^ (-s) = 1 := by
    rw [sub_eq_zero] at h; exact h.symm
  have h_abs_lt : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_cpow_neg_lt_one p s hs
  rw [hp_eq_one, show ‖(1 : ℂ)‖ = 1 from by simp] at h_abs_lt
  exact lt_irrefl 1 h_abs_lt
lemma inv_one_add_rpow_le_inv_norm_one_sub_cpow_neg_vertical (p : Nat.Primes) (σ t : ℝ)
    (hσ : 1 < σ) :
    (1 + ((p : ℕ) : ℝ) ^ (-σ))⁻¹ ≤
      (‖(1 - ((p : ℕ) : ℂ) ^ (-verticalLine σ t))‖)⁻¹ := by
  have hpos : 0 < ‖(1 - ((p : ℕ) : ℂ) ^ (-verticalLine σ t))‖ :=
    norm_pos_iff.mpr (one_sub_cpow_neg_vertical_ne_zero p σ t hσ)
  simpa [one_div] using one_div_le_one_div_of_le hpos (norm_one_sub_cpow_neg_vertical_le p σ t)
lemma multipliable_inv_one_add (r : ℝ) (hr : 1 < r) :
    Multipliable fun p : Nat.Primes => (1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ := by
  have hsum : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-r) := by
    rw [Nat.Primes.summable_rpow]
    linarith
  have hlog : Summable fun p : Nat.Primes => Real.log (1 + ((p : ℕ) : ℝ) ^ (-r)) :=
    Real.summable_log_one_add_of_summable hsum
  exact Real.multipliable_of_summable_log (fun _ => by positivity)
    (by simpa [Real.log_inv, neg_mul] using hlog.neg)
lemma multipliable_complex_inv_one_add (r : ℝ) (hr : 1 < r) :
    Multipliable fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹ := by
  have hu := multipliable_inv_one_add r hr
  have hmap := hu.map Complex.ofRealHom Complex.continuous_ofReal
  have h_eq :
      (fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹) =
        (fun x : ℝ => (x : ℂ)) ∘ fun p : Nat.Primes => (1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ := by
    funext p
    exact cast_inv_one_add p r
  simpa [h_eq, Function.comp_def] using hmap
lemma inv_one_sub_sq_eq_mul_inv_one_sub_one_add (z : ℂ) (hz : ‖z‖ < 1) :
    (1 - z ^ 2)⁻¹ = (1 - z)⁻¹ * (1 + z)⁻¹ := by
  have hz0 : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    simp [this, norm_one] at hz
  have hz1 : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := by exact Eq.symm (neg_eq_of_add_eq_zero_right h)
    simp [this, norm_neg, norm_one] at hz
  calc
    (1 - z ^ 2)⁻¹ = ((1 - z) * (1 + z))⁻¹ := by ring
    _ = (1 + z)⁻¹ * (1 - z)⁻¹ := by simp [mul_inv_rev]
    _ = (1 - z)⁻¹ * (1 + z)⁻¹ := by ring
lemma eulerFactor_two_mul (p : Nat.Primes) (s : ℂ) (hs : 1 < s.re) :
    (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ =
      (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
  set z := ((p : ℕ) : ℂ) ^ (-s)
  have hz : ‖z‖ < 1 := norm_cpow_neg_lt_one p s hs
  have hpow : ((p : ℕ) : ℂ) ^ (-(2 * s)) = z ^ 2 := by
    simp only [z]
    rw [show -(2 * s) = (2 : ℂ) * (-s) by ring,
      show (2 : ℂ) * (-s) = ((2 : ℕ) : ℂ) * (-s) by norm_num, Complex.cpow_nat_mul]
  calc
    (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ = (1 - z ^ 2)⁻¹ := by rw [hpow]
    _ = (1 - z)⁻¹ * (1 + z)⁻¹ := inv_one_sub_sq_eq_mul_inv_one_sub_one_add z hz
    _ = (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by simp [z]
end Nat.Primes
section RiemannZetaEulerProduct
open Nat.Primes
theorem riemannZeta_eq_mul_tprod_inv_one_add (r : ℝ) (hr : 1 < r) :
    riemannZeta (2 * (r : ℂ)) =
      riemannZeta (r : ℂ) * ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹ := by
  set s : ℂ := (r : ℂ)
  have hs : 1 < s.re := by simpa [s] using hr
  have hs2 : 1 < (2 * s).re := by
    simp [s, Complex.mul_re, Complex.ofReal_re]
    linarith
  have hζ := (riemannZeta_eulerProduct_hasProd hs).multipliable
  have hμ := multipliable_complex_inv_one_add r hr
  calc
    riemannZeta (2 * s)
        = ∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ :=
          (riemannZeta_eulerProduct_tprod hs2).symm
    _ = ∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
      refine tprod_congr fun p => eulerFactor_two_mul p s hs
    _ = (∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹) *
          ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
      rw [Multipliable.tprod_mul hζ hμ]
    _ = riemannZeta s * ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
      rw [← riemannZeta_eulerProduct_tprod hs]
theorem riemannZeta_div_riemannZeta_eq_tprod_inv_one_add (r : ℝ) (hr : 1 < r) :
    riemannZeta (2 * (r : ℂ)) / riemannZeta (r : ℂ) =
      ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹ := by
  set s : ℂ := (r : ℂ)
  have hs : 1 < s.re := by simpa [s] using hr
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  calc
    riemannZeta (2 * s) / riemannZeta s
        = (riemannZeta s * ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹) / riemannZeta s := by
          rw [riemannZeta_eq_mul_tprod_inv_one_add r hr]
    _ = ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
      rw [mul_div_cancel_left₀ _ hzeta_ne]
theorem norm_riemannZeta_eulerProduct (s : ℂ) (hs : 1 < s.re) :
    ‖riemannZeta s‖ = ∏' p : Nat.Primes, (‖1 - ((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ := by
  calc
    ‖riemannZeta s‖ = ‖∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹‖ := by
      rw [riemannZeta_eulerProduct_tprod hs]
    _ = ∏' p : Nat.Primes, ‖(1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹‖ := by
      exact Multipliable.norm_tprod (riemannZeta_eulerProduct_hasProd hs).multipliable
    _ = ∏' p : Nat.Primes, (‖1 - ((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ := by
      congr 1; ext p; simp [norm_inv]
theorem norm_riemannZeta_div_riemannZeta (r : ℝ) (hr : 1 < r) :
    ‖riemannZeta (2 * (r : ℂ)) / riemannZeta (r : ℂ)‖ =
      ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ := by
  set s : ℂ := (r : ℂ)
  have hw := multipliable_complex_inv_one_add r hr
  calc
    ‖riemannZeta (2 * s) / riemannZeta s‖ = ‖∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹‖ := by
      simpa [s] using congrArg norm (riemannZeta_div_riemannZeta_eq_tprod_inv_one_add r hr)
    _ = ∏' p : Nat.Primes, ‖(1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹‖ := Multipliable.norm_tprod hw
    _ = ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ := by
      refine tprod_congr fun p => norm_cast_inv_one_add p r
private lemma multipliable_norm_eulerFactor_inv {ι : Type*} (g : ι → ℂ)
    (h : Multipliable fun i => (1 - g i)⁻¹) :
    Multipliable fun i => (‖1 - g i‖)⁻¹ := by
  simpa [norm_inv] using Multipliable.norm h
private lemma hasProd_nonneg_of_pos {ι : Type*} (f : ι → ℝ) (hf₀ : ∀ i, 0 < f i) (a : ℝ)
    (ha : HasProd f a) : 0 ≤ a :=
  ge_of_tendsto ha <| Filter.Eventually.of_forall fun _ =>
    le_of_lt <| Finset.prod_pos fun i _ => hf₀ i
private lemma hasProd_nnreal_of_coe {ι : Type*} (g : ι → NNReal) (b : NNReal)
    (h : HasProd (fun i => (g i : ℝ)) (b : ℝ)) : HasProd g b := by
  have h_eq : (fun s => ∏ i ∈ s, (g i : ℝ)) = fun s => ↑(∏ i ∈ s, g i) := by
    ext s; exact (NNReal.coe_prod s g).symm
  exact
    (NNReal.isEmbedding_coe.tendsto_nhds_iff.mpr <| by
      change Filter.Tendsto (fun s => ↑(∏ i ∈ s, g i)) Filter.atTop (𝓝 (b : ℝ))
      rw [← h_eq]
      exact h)
private lemma multipliable_toNNReal {ι : Type*} (f : ι → ℝ) (hf₀ : ∀ i, 0 < f i)
    (hf : Multipliable f) : Multipliable fun i => (⟨f i, (hf₀ i).le⟩ : NNReal) := by
  obtain ⟨a, ha⟩ := hf
  let a_nnreal : NNReal := ⟨a, hasProd_nonneg_of_pos f hf₀ a ha⟩
  exact ⟨a_nnreal, hasProd_nnreal_of_coe _ _ (by simpa [a_nnreal] using! ha)⟩
private lemma nnreal_coe_tprod {ι : Type*} (f : ι → NNReal) (hf : Multipliable f) :
    ∏' i, (↑(f i) : ℝ) = ↑(∏' i, f i) :=
  (HasProd.map (Multipliable.hasProd hf) NNReal.toRealHom NNReal.continuous_coe).tprod_eq
private lemma nnreal_tprod_le_coe {ι : Type*} (f g : ι → NNReal) (hf : Multipliable f)
    (hg : Multipliable g) (h : ∏' i, f i ≤ ∏' i, g i) :
    ∏' i, (f i : ℝ) ≤ ∏' i, (g i : ℝ) := by
  rw [nnreal_coe_tprod f hf, nnreal_coe_tprod g hg]
  exact NNReal.coe_le_coe.mpr h
theorem tprod_inv_one_add_real_le_riemannZeta_norm_on_verticalLine (σ t : ℝ) (hσ : 1 < σ) :
    ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℝ) ^ (-σ))⁻¹ ≤
      ∏' p : Nat.Primes, (‖1 - ((p : ℕ) : ℂ) ^ (-verticalLine σ t)‖)⁻¹ := by
  set s := verticalLine σ t
  have hs : 1 < s.re := by rw [verticalLine_re]; exact hσ
  have hf₀ : ∀ p : Nat.Primes, 0 < (1 + ((p : ℕ) : ℝ) ^ (-σ))⁻¹ := fun _ => by positivity
  have hg₀ : ∀ p : Nat.Primes, 0 < (‖1 - ((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ := fun p =>
    inv_pos.mpr (norm_pos_iff.mpr (Nat.Primes.one_sub_cpow_neg_vertical_ne_zero p σ t hσ))
  let f : Nat.Primes → NNReal := fun p => ⟨(1 + ((p : ℕ) : ℝ) ^ (-σ))⁻¹, (hf₀ p).le⟩
  let g : Nat.Primes → NNReal := fun p => ⟨(‖1 - ((p : ℕ) : ℂ) ^ (-s)‖)⁻¹, (hg₀ p).le⟩
  have hf := multipliable_toNNReal _ hf₀ <| Nat.Primes.multipliable_inv_one_add σ hσ
  have hg := multipliable_toNNReal _ hg₀ <|
    multipliable_norm_eulerFactor_inv (g := fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s))
      (riemannZeta_eulerProduct_hasProd hs).multipliable
  have hle : ∏' p, f p ≤ ∏' p, g p :=
    Multipliable.tprod_le_tprod (fun p =>
      Nat.Primes.inv_one_add_rpow_le_inv_norm_one_sub_cpow_neg_vertical p σ t hσ) hf hg
  calc
    ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℝ) ^ (-σ))⁻¹
        = ∏' p, (f p : ℝ) := tprod_congr fun p => by unfold f; rfl
    _ ≤ ∏' p, (g p : ℝ) := nnreal_tprod_le_coe f g hf hg hle
    _ = ∏' p : Nat.Primes, (‖1 - ((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ :=
        tprod_congr fun p => by unfold g; rfl
end RiemannZetaEulerProduct
theorem one_div_natCast_cpow_eq_ite_cpow_neg (s : ℂ) (hs : s ≠ 0) (n : ℕ) :
    1 / (n : ℂ) ^ s = if n = 0 then 0 else (n : ℂ) ^ (-s) := by
  by_cases h : n = 0
  · simp [h, Complex.zero_cpow hs]
  · simp [h, one_div, Complex.cpow_neg]
end
end M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZeta
section M_PrimeNumberTheoremAnd_Mathlib_Algebra_Order_Floor_Ring
section
namespace Int
variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
theorem fract_abs_le_one (a : R) : |fract a| ≤ 1 := by
  rw [abs_fract]
  exact (fract_lt_one a).le
end Int
end
end M_PrimeNumberTheoremAnd_Mathlib_Algebra_Order_Floor_Ring
section M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_Pow_Deriv
section
namespace Complex
theorem continuousOn_ofReal_cpow {r : ℂ} {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ r) (Set.Icc a b) :=
  (continuous_ofReal.continuousOn.cpow continuousOn_const
    (fun _ hu => (ofReal_mem_slitPlane).2 (lt_of_lt_of_le ha hu.1))).mono Set.Subset.rfl
theorem deriv_ofReal_cpow_neg (s : ℂ) {x : ℝ} (hx : 0 < x) :
    deriv (fun (t : ℝ) => (t : ℂ) ^ (-s)) x = -s * (x : ℂ) ^ (-s - 1) := by
  by_cases hs : s = 0
  · simp [hs, deriv_const, cpow_zero, sub_eq_add_neg]
  · simpa [sub_eq_add_neg] using deriv_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)
theorem continuousOn_deriv_ofReal_cpow_neg (s : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (deriv (fun (t : ℝ) => (t : ℂ) ^ (-s))) (Set.Icc a b) :=
    ((continuousOn_const : ContinuousOn (fun (_ : ℝ) => (-s : ℂ)) (Set.Icc a b)).mul
      (continuousOn_ofReal_cpow (r := -s - 1) ha)).congr fun _ ht =>
    deriv_ofReal_cpow_neg s (lt_of_lt_of_le ha ht.1)
theorem ofReal_cpow_mul_cpow_neg_sub_one (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) * (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s) := by
  have hx : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  calc
    (u : ℂ) * (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (-s - 1) := by simp [cpow_one]
    _ = (u : ℂ) ^ (-s) := by rw [← cpow_add _ _ hx]; ring_nf
theorem natCast_mul_cpow_neg_eq_cpow_one_sub (N : ℕ) (s : ℂ) (hN : N ≠ 0) :
    (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  calc
    (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 : ℂ) * (N : ℂ) ^ (-s) := by simp [cpow_one]
    _ = (N : ℂ) ^ (1 - s) := by rw [← cpow_add _ _ hN']; ring_nf
theorem HasDerivAt.const_mul_ofReal_cpow_neg_sub_one (a : ℂ) {u : ℝ} (hu : 0 < u) (z : ℂ) :
    HasDerivAt (fun w => a * (u : ℂ) ^ (-w - 1))
      (-a * (Complex.log u) * (u : ℂ) ^ (-z - 1)) z := by
  set huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hf : HasDerivAt (fun w => -w - 1) (-1) z := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (hasDerivAt_id z).neg.sub_const (1 : ℂ)
  have hbase : HasDerivAt (fun w => (u : ℂ) ^ (-w - 1))
      ((u : ℂ) ^ (-z - 1) * Complex.log (u : ℂ) * (-1)) z :=
    HasDerivAt.const_cpow (c := (u : ℂ)) hf (Or.inl huC)
  have hbase' : HasDerivAt (fun w => (u : ℂ) ^ (-w - 1))
      (-(Complex.log (u : ℂ)) * (u : ℂ) ^ (-z - 1)) z := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbase
  have hlog : (Real.log u : ℂ) = Complex.log (u : ℂ) := by
    simpa using (ofReal_log (x := u) (hx := le_of_lt hu))
  simpa [hlog, mul_comm, mul_left_comm, mul_assoc] using hbase'.const_mul a
end Complex
end
end M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_Pow_Deriv
section M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_Pow_Real
section
namespace Real
theorem log_mul_rpow_neg_le_two_div_mul_rpow_neg {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 1 < u) :
    Real.log u * u ^ (-1 - ε) ≤ (2 / ε) * u ^ (-1 - ε / 2) := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hpos_coeff : 0 < 2 / ε := by
    simpa [one_div, div_eq_mul_inv] using mul_pos (by norm_num : (0 : ℝ) < 2) (inv_pos.mpr hε)
  have hle_exp : (ε / 2) * Real.log u ≤ Real.exp ((ε / 2) * Real.log u) :=
    le_trans (by linarith) (Real.add_one_le_exp ((ε / 2) * Real.log u))
  have hlog_bound : Real.log u ≤ (2 / ε) * Real.exp ((ε / 2) * Real.log u) := by
    calc
      Real.log u = (2 / ε) * ((ε / 2) * Real.log u) := by field_simp [hεne]
      _ ≤ (2 / ε) * Real.exp ((ε / 2) * Real.log u) :=
        mul_le_mul_of_nonneg_left hle_exp (le_of_lt hpos_coeff)
  have hexp_rpow : Real.exp ((ε / 2) * Real.log u) = u ^ (ε / 2) := by
    simp [Real.rpow_def_of_pos hu0, mul_comm]
  have hmul : Real.log u * u ^ (-1 - ε) ≤ ((2 / ε) * u ^ (ε / 2)) * u ^ (-1 - ε) :=
    mul_le_mul_of_nonneg_right (by simpa [hexp_rpow] using hlog_bound)
      (le_of_lt (Real.rpow_pos_of_pos hu0 _))
  have hpow_mul : u ^ (ε / 2) * u ^ (-1 - ε) = u ^ (-1 - ε / 2) := by
    rw [← Real.rpow_add hu0, show ε / 2 + (-1 - ε) = -1 - ε / 2 by ring]
  calc
    Real.log u * u ^ (-1 - ε)
        ≤ ((2 / ε) * u ^ (ε / 2)) * u ^ (-1 - ε) := hmul
    _ = (2 / ε) * u ^ (-1 - ε / 2) := by rw [mul_assoc, hpow_mul]
end Real
namespace Complex
theorem one_le_one_add_norm_rpow (z : ℂ) {p : ℝ} (hp : 0 ≤ p) : (1 : ℝ) ≤ (1 + ‖z‖) ^ p :=
  Real.one_le_rpow (by linarith [norm_nonneg z]) hp
end Complex
end
end M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_Pow_Real
section M_PrimeNumberTheoremAnd_Mathlib_MeasureTheory_Integral_IntervalIntegral_Basic
section
open Set MeasureTheory
namespace intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℝ → E} {μ : Measure ℝ}
theorem integral_congr_Ioc_of_le {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Ioc a b, f u = g u) :
    ∫ u in a..b, f u ∂μ = ∫ u in a..b, g u ∂μ := by
  refine integral_congr_ae' (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_) <;>
    intro u hu
  · exact h u hu
  · have hempty : Ioc b a = ∅ := Ioc_eq_empty hab.not_gt
    exact (hempty ▸ hu).elim
end intervalIntegral
end
end M_PrimeNumberTheoremAnd_Mathlib_MeasureTheory_Integral_IntervalIntegral_Basic
section M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZetaAbelKernel
section
open scoped Topology
open Real Set Filter Topology MeasureTheory Complex
noncomputable def zetaAbelFractKernel (s : ℂ) (u : ℝ) : ℂ :=
  ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
theorem norm_zetaAbelFractKernel_le (u : ℝ) (hu : 1 ≤ u) (s : ℂ) :
    ‖zetaAbelFractKernel s u‖ ≤ u ^ (-s.re - 1) := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have hfract_le1 : ‖((Int.fract u : ℝ) : ℂ)‖ ≤ 1 := by simpa using Int.fract_abs_le_one u
  have hle : ‖zetaAbelFractKernel s u‖ ≤ ‖(u : ℂ) ^ (-s - 1)‖ := by
    calc
      _ = ‖((Int.fract u : ℝ) : ℂ)‖ * ‖(u : ℂ) ^ (-s - 1)‖ := by rw [zetaAbelFractKernel, norm_mul]
      _ ≤ 1 * ‖(u : ℂ) ^ (-s - 1)‖ := by
        exact mul_le_mul_of_nonneg_right hfract_le1 (norm_nonneg _)
      _ = ‖(u : ℂ) ^ (-s - 1)‖ := one_mul _
  have hb : ‖(u : ℂ) ^ (-s - 1)‖ = u ^ (-s.re - 1) := by
    have hre : (-s - 1).re = -s.re - 1 := by
      simp [sub_eq_add_neg]
    simpa [hre] using Complex.norm_cpow_eq_rpow_re_of_pos hu0 (-s - 1)
  exact hle.trans_eq hb
namespace ZetaAbelFractKernel
lemma aestronglyMeasurable (s : ℂ) (S : Set ℝ) (_ : MeasurableSet S) :
    AEStronglyMeasurable (fun u => zetaAbelFractKernel s u) (volume.restrict S) := by
  refine (measurable_fract.complex_ofReal.mul ?_).aestronglyMeasurable
  simpa using Complex.measurable_ofReal.pow_const (-s - 1)
lemma ae_bound_Ioi (s : ℂ) :
    ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖zetaAbelFractKernel s u‖ ≤ u ^ (-s.re - 1) :=
  ae_restrict_iff' measurableSet_Ioi |>.2 <| ae_of_all _ fun u hu =>
    norm_zetaAbelFractKernel_le u (le_of_lt hu) s
lemma intervalIntegrable (s : ℂ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => zetaAbelFractKernel s u) volume a b := by
  let μ := volume.restrict (Icc a b)
  set g : ℝ → ℝ := fun u => ‖(u : ℂ) ^ (-s - 1)‖
  have hmeas := aestronglyMeasurable s (Icc a b) measurableSet_Icc
  have hbound_ae : ∀ᵐ u ∂μ, ‖zetaAbelFractKernel s u‖ ≤ g u := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ ?_)
    intro u huIcc
    have hu0 : 0 < u := lt_of_lt_of_le one_pos (ha.trans huIcc.1)
    have hg_eq : g u = u ^ (-s.re - 1) := by
      simp [g, Complex.norm_cpow_eq_rpow_re_of_pos hu0, sub_eq_add_neg]
    exact (norm_zetaAbelFractKernel_le u (ha.trans huIcc.1) s).trans (le_of_eq hg_eq.symm)
  have hg : Integrable g μ := by
    simpa [μ, g] using!
      (Complex.continuousOn_ofReal_cpow (ha := one_pos.trans_le ha)).norm.integrableOn_compact
        isCompact_Icc
  have hf0 : Integrable (fun _ : ℝ => (0 : ℂ)) μ := by simp [μ]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 <|
    integrable_of_norm_sub_le hmeas hf0 hg
      (hbound_ae.mono fun u hu => by simpa [sub_eq_add_neg, μ, g] using hu)
theorem tendsto_integral_Ioi (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u) atTop
      (𝓝 (∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)) :=
  intervalIntegral.tendsto_integral_Ioi_of_ae_norm_le (f := fun u => zetaAbelFractKernel s u)
    (g := fun u => u ^ (-s.re - 1)) 1
    (aestronglyMeasurable s (Ioi (1 : ℝ)) measurableSet_Ioi) (ae_bound_Ioi s)
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
theorem integrableOn_Ioi (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun u => zetaAbelFractKernel s u) (volume.restrict (Ioi (1 : ℝ))) := by
  set ε : ℝ := s.re / 2
  set g : ℝ → ℝ := fun u => u ^ (-1 - ε)
  have hfm := aestronglyMeasurable s (Ioi (1 : ℝ)) measurableSet_Ioi
  have hε : 0 < ε := half_pos hs
  have hεle : ε ≤ s.re := half_le_self (le_of_lt hs)
  have hbound : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), ‖zetaAbelFractKernel s u‖ ≤ g u :=
    ae_restrict_iff' measurableSet_Ioi |>.2 <| ae_of_all _ fun u hu =>
      (norm_zetaAbelFractKernel_le u (le_of_lt hu) s).trans
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu) (by linarith [hεle]))
  simpa [IntegrableOn] using
    IntegrableOn.mono' (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) hfm hbound
lemma aestronglyMeasurable_param_deriv (z : ℂ) :
    AEStronglyMeasurable (fun u : ℝ => -((Real.log u) : ℂ) * zetaAbelFractKernel z u)
      (volume.restrict (Ioi (1 : ℝ))) := by
  have hmeas : Measurable (fun u : ℝ => zetaAbelFractKernel z u) :=
    (measurable_fract.complex_ofReal.mul <| by simpa using Complex.measurable_ofReal.pow_const (-z - 1))
  simpa only [neg_mul] using
    (Real.measurable_log.complex_ofReal.fun_mul hmeas).fun_neg.aestronglyMeasurable
lemma eventually_aestronglyMeasurable_param (s : ℂ) :
    ∀ᶠ z in 𝓝 s,
      AEStronglyMeasurable (fun u : ℝ => zetaAbelFractKernel z u) (volume.restrict (Ioi (1 : ℝ))) :=
  Eventually.of_forall fun z => aestronglyMeasurable z (Ioi (1 : ℝ)) measurableSet_Ioi
theorem hasDerivAt_in_param (u : ℝ) (hu : 1 < u) (z : ℂ) :
    HasDerivAt (fun w => zetaAbelFractKernel w u)
      (-((Real.log u) : ℂ) * zetaAbelFractKernel z u) z := by
  have h := HasDerivAt.const_mul_ofReal_cpow_neg_sub_one ((Int.fract u : ℝ) : ℂ)
    (lt_trans zero_lt_one hu) z
  have hfun : (fun w => zetaAbelFractKernel w u) = fun w => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1) := by
    ext w; simp [zetaAbelFractKernel]
  exact (h.congr_of_eventuallyEq (EventuallyEq.of_eq hfun)).congr_deriv (by
    simp [zetaAbelFractKernel, Complex.ofReal_log (x := u) (hx := le_of_lt (lt_trans zero_lt_one hu)),
      mul_comm, mul_assoc, mul_left_comm])
theorem kernel_deriv_norm_bound_on_ball (ε : ℝ) (u : ℝ) (hu : 1 < u) (x : ℂ) (hx : ε ≤ x.re) :
    ‖-((Real.log u) : ℂ) * zetaAbelFractKernel x u‖ ≤ Real.log u * u ^ (-1 - ε) := by
  have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
  have hinner : ‖zetaAbelFractKernel x u‖ ≤ u ^ (-1 - ε) :=
    (norm_zetaAbelFractKernel_le u hu1 x).trans (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith))
  have hlognorm : ‖-((Real.log u) : ℂ)‖ = Real.log u := by
    have hnonneg : 0 ≤ Real.log u := le_of_lt (Real.log_pos hu)
    simp [norm_neg, Complex.norm_real, abs_of_nonneg hnonneg]
  calc
    ‖-((Real.log u) : ℂ) * zetaAbelFractKernel x u‖
        = Real.log u * ‖zetaAbelFractKernel x u‖ := by rw [norm_mul, hlognorm]
    _ ≤ Real.log u * u ^ (-1 - ε) := mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.log_pos hu))
private lemma ae_on_Ioi_of_all {p : ℝ → Prop} (h : ∀ u ∈ Ioi (1 : ℝ), p u) :
    ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), p u :=
  ae_restrict_iff' measurableSet_Ioi |>.2 (ae_of_all _ fun u hu => h u hu)
private lemma dist_lt_of_mem_ball_half {z s : ℂ} {δ : ℝ} (hz : z ∈ Metric.ball s (δ / 2)) (hδ : 0 < δ) :
    dist z s < δ :=
  lt_trans (Metric.mem_ball.mp hz) (half_lt_self hδ)
lemma hasDerivAt_integral_param_dominated_Ioi
  (F F' : ℂ → ℝ → ℂ) (s : ℂ) (δ : ℝ) (hδ : 0 < δ)
  (hmeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict (Ioi (1 : ℝ))))
  (hFint : Integrable (F s) (volume.restrict (Ioi (1 : ℝ))))
  (hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (1 : ℝ))))
  (bound : ℝ → ℝ) (hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))))
  (hbound : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s δ, ‖F' z u‖ ≤ bound u)
  (hderiv : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s δ,
    HasDerivAt (fun w => F w u) (F' z u) z) :
  HasDerivAt (fun z => ∫ u in Ioi (1 : ℝ), F z u) (∫ u in Ioi (1 : ℝ), F' s u) s := by
  have h :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (1 : ℝ))) (F := F) (F' := F') (x₀ := s)
      (s := Metric.ball s δ) (bound := bound) (Metric.ball_mem_nhds s hδ)
      (hF_meas := hmeas) (hF_int := hFint) (hF'_meas := hF'meas)
      (h_bound := hbound) (bound_integrable := hbound_int) (h_diff := hderiv)
  rcases h with ⟨_, hDeriv⟩
  exact hDeriv
theorem integral_analytic (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z => ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel z u) s := by
  set ε : ℝ := s.re / 2
  have hεpos : 0 < ε := half_pos hs
  obtain ⟨δ, hδpos, hδprop⟩ :=
    Complex.exists_pos_radius_forall_mem_ball_re_ge (z₀ := s) (a := ε) (half_lt_self hs)
  set F : ℂ → ℝ → ℂ := zetaAbelFractKernel
  set F' : ℂ → ℝ → ℂ := fun z u => -((Real.log u) : ℂ) * F z u
  set bound : ℝ → ℝ := fun u => (2 / ε) * u ^ (-1 - ε / 2)
  have hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))) := by
    simpa [bound, IntegrableOn] using
      (integrableOn_Ioi_rpow_of_lt (by linarith [half_pos hεpos]) one_pos).const_mul (2 / ε)
  have hDiff : ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ (fun z0 => ∫ u in Ioi (1 : ℝ), F z0 u) z := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds s (half_pos hδpos)) ?_
    intro z hz
    set δ' : ℝ := δ / 2
    have hz_lt : dist z s < δ := dist_lt_of_mem_ball_half hz hδpos
    have hRe : ∀ y ∈ Metric.ball z δ', ε ≤ y.re := fun y hy =>
      hδprop z y hz_lt (dist_lt_of_mem_ball_half hy hδpos)
    have hzRe : ε ≤ z.re := hδprop s z (by simpa [dist_self] using hδpos) hz_lt
    exact (hasDerivAt_integral_param_dominated_Ioi F F' z δ' (half_pos hδpos)
      (eventually_aestronglyMeasurable_param z)
      (by simpa using integrableOn_Ioi z (lt_of_lt_of_le hεpos hzRe))
      (by simpa [F, F'] using aestronglyMeasurable_param_deriv z)
      bound hbound_int
      (ae_on_Ioi_of_all fun u hu w hw =>
        (kernel_deriv_norm_bound_on_ball ε u hu w (hRe w hw)).trans
          (by simpa [bound] using Real.log_mul_rpow_neg_le_two_div_mul_rpow_neg hεpos hu))
      (ae_on_Ioi_of_all fun u hu w hw => by simpa [F, F'] using hasDerivAt_in_param u hu w)).differentiableAt
  exact (Complex.analyticAt_iff_eventually_differentiableAt
    (f := fun z => ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel z u)).2 hDiff
end ZetaAbelFractKernel
end
end M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZetaAbelKernel
section M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_AbelSummation
section
open Finset
open scoped BigOperators
variable {𝕜 : Type*} [AddCommGroup 𝕜]
theorem _root_.Finset.sum_Icc_one_eq_sum_range {N : ℕ} (f : ℕ → 𝕜) :
    ∑ k ∈ Icc 1 N, f k = ∑ n ∈ range N, f (n + 1) := by
  symm
  refine sum_bij (s := range N) (t := Icc 1 N)
    (f := fun n => f (n + 1)) (g := fun k => f k)
    (i := fun n _ => n + 1)
    ?hi ?hinj ?hsurj ?hcongr
  · intro n hn
    have hlt : n < N := mem_range.mp hn
    exact mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), Nat.succ_le_of_lt hlt⟩
  · intro a ha b hb h
    exact Nat.succ_injective h
  · intro k hk
    rcases mem_Icc.mp hk with ⟨hk1, hk2⟩
    refine ⟨k - 1, mem_range.mpr ?_, ?_⟩
    · have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa [hsucc] using hk2)
    · simp [Nat.sub_add_cancel hk1]
  · intro n hn
    rfl
theorem _root_.Finset.sum_Icc_zero_eq_sum_Icc_one {N : ℕ} {f : ℕ → 𝕜} (h0 : f 0 = 0) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  have hdecomp : insert 0 (Icc 1 N) = Icc 0 N := by
    simpa [Nat.succ_eq_add_one] using
      insert_Icc_succ_left_eq_Icc (a := 0) (b := N) (h := Nat.zero_le N)
  have hnotmem : (0 : ℕ) ∉ Icc 1 N := by
    intro h
    exact (not_le.mpr (Nat.lt_succ_self 0)) (mem_Icc.mp h).1
  calc
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ insert 0 (Icc 1 N), f k := by simp [hdecomp]
    _ = f 0 + ∑ k ∈ Icc 1 N, f k := by simp
    _ = ∑ k ∈ Icc 1 N, f k := by simp [h0]
theorem _root_.Finset.sum_Icc_zero_eq_sum_range_succ {m : ℕ} {f : ℕ → 𝕜} (h0 : f 0 = 0) :
    ∑ k ∈ Icc 0 m, f k = ∑ n ∈ range m, f (n + 1) := by
  rw [sum_Icc_zero_eq_sum_Icc_one h0, sum_Icc_one_eq_sum_range]
theorem _root_.sum_Icc_zero_floor_eq_sum_range {c : ℕ → 𝕜} (hc0 : c 0 = 0) (t : ℝ) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, c k = ∑ n ∈ range ⌊t⌋₊, c (n + 1) :=
  Finset.sum_Icc_zero_eq_sum_range_succ (m := ⌊t⌋₊) (f := c) hc0
end
end M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_AbelSummation
section M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZetaPartialSum
section
open scoped BigOperators Topology
open Real Set Filter Topology MeasureTheory Complex Nat ZetaAbelFractKernel
noncomputable def zetaPartialSum (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, (n + 1 : ℂ) ^ (-s)
namespace ZetaPartialSum
private lemma natCast_floor_eq_sub_fract (u : ℝ) (hu : 0 ≤ u) :
    (Nat.floor u : ℂ) = (u : ℂ) - ((Int.fract u : ℝ) : ℂ) := by
  have hfloorR : (Nat.floor u : ℝ) = (Int.floor u : ℝ) := by
    simpa using natCast_floor_eq_intCast_floor (R := ℝ) (a := u) hu
  have hfloorC : (Nat.floor u : ℂ) = ((Int.floor u : ℝ) : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hfloorR
  have hIFR : (Int.floor u : ℝ) = u - Int.fract u := (eq_sub_iff_add_eq).2 (Int.floor_add_fract u)
  have hIFC : ((Int.floor u : ℝ) : ℂ) = ((u - Int.fract u : ℝ) : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hIFR
  exact hfloorC.trans (by simpa [sub_eq_add_neg] using hIFC)
private lemma intervalIntegrable_mul_cpow_id (s : ℂ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) * (u : ℂ) ^ (-s - 1)) volume a b := by
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) * (u : ℂ) ^ (-s - 1)) (Icc a b) :=
    Complex.continuous_ofReal.continuousOn.mul
      (Complex.continuousOn_ofReal_cpow (r := -s - 1) (ha := one_pos.trans_le ha))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (a := a) (b := b)
    (f := fun u : ℝ => (u : ℂ) * (u : ℂ) ^ (-s - 1)) hab).2
    (hcont.integrableOn_compact isCompact_Icc)
private lemma abel_summation (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N
      = (N : ℂ) * (N : ℂ) ^ (-s)
        - ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
  let c : ℕ → ℂ := fun k => if k = 0 then 0 else (1 : ℂ)
  have hle : (1 : ℝ) ≤ N := mod_cast hN
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) N, DifferentiableAt ℝ f t := fun t ht => by
    by_cases hs : s = 0; · simp [f, hs]
    simpa [f] using (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one ht.1).ne'
      (neg_ne_zero.mpr hs)).differentiableAt
  have hint : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) (N : ℝ)) :=
    (Complex.continuousOn_deriv_ofReal_cpow_neg (s := s) (a := (1 : ℝ)) (b := (N : ℝ)) zero_lt_one).integrableOn_compact
      isCompact_Icc
  have habel :=
    sum_mul_eq_sub_integral_mul₀' (c := c) (f := f) (m := N)
      (hc := by simp [c]) (hf_diff := hdiff) (hf_int := hint)
  have hLHS : (∑ k ∈ Finset.Icc 0 N, f k * c k) = zetaPartialSum s N := by
    rw [Finset.sum_Icc_zero_eq_sum_range_succ (by simp [c])]
    simp [zetaPartialSum, f, c]
  have hInt_congr :
      (∫ u in (1 : ℝ)..N, deriv f u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k)
        = ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
    apply intervalIntegral.integral_congr_Ioc_of_le hle
    intro u hu
    rw [sum_Icc_zero_floor_eq_sum_range (hc0 := by simp [c]) u, Complex.deriv_ofReal_cpow_neg s (lt_trans zero_lt_one hu.1)]
    simp [c, Finset.sum_const, Finset.card_range, mul_comm, mul_left_comm]
  calc
    zetaPartialSum s N
        = f N * (∑ k ∈ Finset.Icc 0 N, c k)
            - ∫ u in (1 : ℝ)..N, deriv f u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k := by
          simpa [hLHS] using habel.trans (by rw [← intervalIntegral.integral_of_le hle])
    _ = f N * (∑ k ∈ Finset.Icc 0 N, c k)
            - ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
          rw [hInt_congr]
    _ = (N : ℂ) * (N : ℂ) ^ (-s)
            - ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
          have hMain : f N * (∑ k ∈ Finset.Icc 0 N, c k) = (N : ℂ) * f N := by
            rw [Finset.sum_Icc_zero_eq_sum_range_succ (by simp [c])]
            simp [c, f, Finset.sum_const, Finset.card_range, mul_comm]
          rw [hMain]; simp [f]
private lemma abel_split (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N = (N : ℂ) ^ (1 - s) + s * ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  rw [abel_summation s N hN]
  have hInt :
      ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1))
        = (-s) * ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_Ioc_of_le (mod_cast hN)]
    intro u _; simp [neg_mul, mul_left_comm]
  rw [hInt, sub_eq_add_neg, neg_mul, neg_neg]
  simp [Complex.natCast_mul_cpow_neg_eq_cpow_one_sub N s (Nat.ne_of_gt (Nat.succ_le_iff.mp hN))]
private lemma integral_split_fract (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1)
      = (∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s))
        - ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
  have hab : (1 : ℝ) ≤ N := mod_cast hN
  have hI1 := intervalIntegrable_mul_cpow_id s le_rfl hab
  have hI2 := ZetaAbelFractKernel.intervalIntegrable s le_rfl hab
  calc
    ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1)
        = ∫ u in (1 : ℝ)..N, ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) * (u : ℂ) ^ (-s - 1) := by
          apply intervalIntegral.integral_congr_Ioc_of_le hab
          intro u hu
          simp [natCast_floor_eq_sub_fract u (le_trans zero_le_one (le_of_lt hu.1)), sub_eq_add_neg]
    _ = (∫ u in (1 : ℝ)..N, (u : ℂ) * (u : ℂ) ^ (-s - 1))
          - ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
          rw [← intervalIntegral.integral_sub hI1 hI2]
          apply intervalIntegral.integral_congr_Ioc_of_le hab
          intro u _; simp [sub_mul, zetaAbelFractKernel]
    _ = (∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s))
          - ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
          congr 1
          apply intervalIntegral.integral_congr_Ioc_of_le hab
          intro u hu
          exact Complex.ofReal_cpow_mul_cpow_neg_sub_one (s := s) (hu := lt_trans zero_lt_one hu.1)
private lemma cpow_integral (s : ℂ) (hs : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    s * ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s) = s / (1 - s) * ((N : ℂ) ^ (1 - s) - 1) := by
  have h01leN : (1 : ℝ) ≤ (N : ℝ) := mod_cast hN
  have hint : ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s)
      = ((N : ℂ) ^ ((-s) + 1) - (1 : ℂ) ^ ((-s) + 1)) / ((-s) + 1) := by
    have hrne : -s ≠ (-1 : ℂ) := fun h => hs (neg_inj.mp h)
    simpa using integral_cpow (a := (1 : ℝ)) (b := (N : ℝ)) (r := -s)
      (Or.inr ⟨hrne, by simp [uIcc_of_le h01leN]⟩)
  calc s * ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s)
      = s * (((N : ℂ) ^ ((-s) + 1) - (1 : ℂ) ^ ((-s) + 1)) / ((-s) + 1)) := by
        simpa using congrArg (s * ·) hint
      _ = s * (((N : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
        rw [one_cpow, show (1 : ℂ) - s = -s + 1 from by ring]
      _ = s / (1 - s) * ((N : ℂ) ^ (1 - s) - 1) := by field_simp
private lemma abel_sub_fract (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N
      = (N : ℂ) ^ (1 - s)
        + (s * ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s))
        - (s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u) := by
  rw [abel_split s N hN, integral_split_fract s N hN, mul_sub, add_sub_assoc]
theorem abel_formula (s : ℂ) (hs : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N
      = (N : ℂ) ^ (1 - s) / (1 - s) + 1 + 1 / (s - 1)
        - s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
  have hstep := abel_sub_fract s N hN
  rw [cpow_integral s hs N hN] at hstep
  let A := (N : ℂ) ^ (1 - s)
  have halg : A + s / (1 - s) * (A - 1) = A / (1 - s) + 1 + 1 / (s - 1) := by
    field_simp [sub_ne_zero.mpr hs, sub_ne_zero.mpr hs.symm]; ring
  rwa [halg] at hstep
lemma tendsto_natCast_cpow_zero_of_neg_re (w : ℂ) (hw : w.re < 0) :
    Tendsto (fun N : ℕ => (N : ℂ) ^ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : (fun N : ℕ => (N : ℝ) ^ w.re) =ᶠ[atTop] fun N : ℕ => ‖(N : ℂ) ^ w‖ := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Complex.norm_natCast_cpow_of_pos hN w]
  rw [tendsto_congr' (EventuallyEq.symm h1)]
  rw [show w.re = -(-w.re) from by ring]
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp tendsto_natCast_atTop_atTop
theorem tendsto_riemannZeta (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => zetaPartialSum s N) atTop (𝓝 (riemannZeta s)) := by
  set g : ℕ → ℂ := fun n => if n = 0 then 0 else (n : ℂ) ^ (-s)
  set h : ℕ → ℂ := fun n => (n + 1 : ℂ) ^ (-s)
  have hsne : s ≠ 0 := by
    intro h0
    have : (0 : ℝ) < s.re := lt_trans (show (0 : ℝ) < 1 by norm_num) hs
    simpa [h0] using ne_of_gt this
  have hgSumm : Summable g := by
    simpa [g, one_div_natCast_cpow_eq_ite_cpow_neg s hsne] using
      (Complex.summable_one_div_nat_cpow (p := s)).2 hs
  have hhSumm : Summable h := by
    have : Summable (fun n => g (n + 1)) := (summable_nat_add_iff (f := g) (k := 1)).2 hgSumm
    simpa [Function.comp_apply, h, g] using this
  have hg0 : g 0 = 0 := by simp [g]
  have h_tsum_eq : (∑' n, h n) = ∑' n, g n := by
    have : (∑' n, g n) = ∑' n, g (n + 1) := by simpa [hg0, add_comm] using Summable.tsum_eq_zero_add hgSumm
    simpa [h, g] using this.symm
  have hzeta : riemannZeta s = ∑' n, g n := by
    simpa [g, one_div_natCast_cpow_eq_ite_cpow_neg s hsne] using
      zeta_eq_tsum_one_div_nat_cpow (s := s) hs
  simpa [zetaPartialSum, h, h_tsum_eq.trans hzeta.symm] using Summable.tendsto_sum_tsum_nat hhSumm
end ZetaPartialSum
end
end M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZetaPartialSum
section M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZetaAbelContinuation
section
open scoped Topology
open Real Set Filter Topology MeasureTheory Complex ZetaPartialSum ZetaAbelFractKernel
noncomputable def zetaAbelContinuationReLower : ℝ := 1 / 10
theorem zetaAbelContinuationReLower_pos : 0 < zetaAbelContinuationReLower := by
  change 0 < (1 / 10 : ℝ)
  norm_num
theorem one_lt_zetaAbelContinuationReLower : zetaAbelContinuationReLower < (1 : ℝ) := by
  change (1 / 10 : ℝ) < 1
  norm_num
theorem one_sub_zetaAbelContinuationReLower :
    (1 - zetaAbelContinuationReLower : ℝ) = 9 / 10 := by
  change (1 - 1 / 10 : ℝ) = 9 / 10
  norm_num
theorem zetaAbelContinuationReLower_lt_half : zetaAbelContinuationReLower < (2⁻¹ : ℝ) := by
  change (1 / 10 : ℝ) < (2⁻¹ : ℝ)
  norm_num
def zetaAbelContinuationDomain : Set ℂ :=
  {s | s ≠ (1 : ℂ) ∧ zetaAbelContinuationReLower < s.re}
theorem isOpen_zetaAbelContinuationDomain : IsOpen zetaAbelContinuationDomain := by
  change IsOpen ({s : ℂ | s ≠ 1} ∩ {s : ℂ | zetaAbelContinuationReLower < s.re})
  exact isOpen_compl_singleton.inter (isOpen_lt continuous_const Complex.continuous_re)
theorem isPreconnected_zetaAbelContinuationDomain : IsPreconnected zetaAbelContinuationDomain := by
  convert (Complex.isPathConnected_halfSpace_re_gt_diff_singleton
      (a := zetaAbelContinuationReLower) (p := (1 : ℂ)) one_lt_zetaAbelContinuationReLower).isConnected.isPreconnected using 1
  ext z; simp [zetaAbelContinuationDomain, and_comm]
theorem two_mem_zetaAbelContinuationDomain : (2 : ℂ) ∈ zetaAbelContinuationDomain := by
  refine ⟨by norm_num, ?_⟩
  change (1 / 10 : ℝ) < (2 : ℂ).re
  norm_num
theorem zetaAbelContinuationDomain_re_pos {s : ℂ} (hs : s ∈ zetaAbelContinuationDomain) :
    0 < s.re := lt_trans zetaAbelContinuationReLower_pos hs.2
theorem mem_zetaAbelContinuationDomain_of_re {s : ℂ} (hs_ne : s ≠ 1)
    (hs_re : zetaAbelContinuationReLower < s.re) : s ∈ zetaAbelContinuationDomain :=
  ⟨hs_ne, hs_re⟩
theorem norm_div_re_le_ten_mul_norm_of_mem {z : ℂ} (hz : z ∈ zetaAbelContinuationDomain) :
    ‖z‖ / z.re ≤ 10 * ‖z‖ := by
  rw [div_eq_mul_inv, mul_comm]
  gcongr
  calc
    z.re⁻¹ = 1 / z.re := by rw [one_div]
    _ ≤ 1 / zetaAbelContinuationReLower :=
      one_div_le_one_div_of_le zetaAbelContinuationReLower_pos (le_of_lt hz.2)
    _ = 10 := by
      change (1 / (1 / 10 : ℝ)) = 10
      norm_num
noncomputable def zetaAbelContinuationFormula (s : ℂ) : ℂ :=
  1 + 1 / (s - 1) - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u
theorem riemannZeta_abel_integral (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = zetaAbelContinuationFormula s := by
  have hsne : s ≠ 1 := by
    intro h
    have hre : s.re = 1 := by simp [h]
    linarith
  set G : ℕ → ℂ := fun N =>
    (N : ℂ) ^ (1 - s) / (1 - s) + 1 + 1 / (s - 1)
      - s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u
  have hEv : ∀ᶠ N in atTop, zetaPartialSum s N = G N :=
    (eventually_ge_atTop 1).mono fun N hN => (abel_formula s hsne N hN).trans rfl
  have hG_to_zeta := (tendsto_congr' hEv).mp (tendsto_riemannZeta s hs)
  have hA : Tendsto (fun N : ℕ => (N : ℂ) ^ (1 - s) / (1 - s)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (Tendsto.const_mul (1 / (1 - s))
        (tendsto_natCast_cpow_zero_of_neg_re (1 - s)
          (by rw [Complex.sub_re, Complex.one_re]; linarith)))
  have hK : Tendsto (fun _ : ℕ => (1 + 1 / (s - 1) : ℂ)) atTop
      (𝓝 (1 + 1 / (s - 1))) := tendsto_const_nhds
  have hIntMul := (tendsto_integral_Ioi s hs).const_mul s
  set Aseq : ℕ → ℂ := fun N => (N : ℂ) ^ (1 - s) / (1 - s)
  set Kseq : ℕ → ℂ := fun _ => (1 + 1 / (s - 1) : ℂ)
  set Iseq : ℕ → ℂ := fun N => s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u
  have hSum : Tendsto (fun N => Aseq N + Kseq N) atTop (𝓝 (1 + 1 / (s - 1))) := by
    simpa using! ((continuous_fst.add continuous_snd).tendsto _).comp (hA.prodMk_nhds hK)
  have hG_limit : Tendsto G atTop
      (𝓝 ((1 + 1 / (s - 1)) - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)) := by
    have hSub : Tendsto (fun N => Aseq N + Kseq N - Iseq N) atTop
        (𝓝 ((1 + 1 / (s - 1)) - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)) := by
      simpa [Function.comp_apply, Function.comp_def, sub_eq_add_neg] using
        ((continuous_fst.add continuous_snd).tendsto _).comp (hSum.prodMk_nhds hIntMul.neg)
    have hGdef : (fun N => Aseq N + Kseq N - Iseq N) = G := by
      funext N
      simp [Aseq, Kseq, Iseq, G, add_comm, add_left_comm, add_assoc, sub_eq_add_neg]
    simpa [hGdef] using hSub
  have huniq := tendsto_nhds_unique hG_to_zeta hG_limit
  simpa [zetaAbelContinuationFormula, sub_eq_add_neg] using huniq
theorem norm_zetaAbelContinuationFormula_le (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    ‖zetaAbelContinuationFormula s‖ ≤ 1 + ‖1 / (s - 1)‖ + ‖s‖ / s.re := by
  set g : ℝ → ℝ := fun u => u ^ (-s.re - 1)
  let μ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
  have hs_re := zetaAbelContinuationDomain_re_pos hs
  have hint :
      ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ ≤ ‖s‖ / s.re :=
    mul_le_mul_of_nonneg_left
      ((MeasureTheory.norm_integral_le_of_norm_le (μ := μ)
        (f := fun u => zetaAbelFractKernel s u) (g := g)
        (by
          simpa [μ, g, IntegrableOn] using
            (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos))
        (by
          refine (ae_restrict_iff' measurableSet_Ioi).2 (MeasureTheory.ae_of_all _ ?_)
          intro u hu
          simpa [g] using norm_zetaAbelFractKernel_le u (le_of_lt hu) s)).trans
        (by simpa [μ, g, one_div] using
          (le_of_eq (by simp [integral_Ioi_rpow_neg_re_sub_one (s := s) hs_re]))))
      (norm_nonneg s)
  have hsplit :
      ‖zetaAbelContinuationFormula s‖ ≤
        1 + ‖(s - 1)⁻¹‖ + ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := by
    simp only [zetaAbelContinuationFormula, one_div]
    calc
      ‖1 + (s - 1)⁻¹ - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖
          ≤ ‖1 + (s - 1)⁻¹‖ + ‖-s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := by
            simpa [sub_eq_add_neg] using
              norm_add_le (1 + (s - 1)⁻¹) (-s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)
      _ ≤ 1 + ‖(s - 1)⁻¹‖ + ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := by
        gcongr
        · simpa [norm_one] using norm_add_le (1 : ℂ) ((s - 1)⁻¹)
        · exact (norm_mul_le (-s) (∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)).trans_eq
            (by rw [norm_neg])
  calc
    ‖zetaAbelContinuationFormula s‖
        ≤ 1 + ‖(s - 1)⁻¹‖ + ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := hsplit
    _ ≤ 1 + ‖(s - 1)⁻¹‖ + ‖s‖ / s.re := add_le_add_right hint _
    _ ≤ 1 + ‖1 / (s - 1)‖ + ‖s‖ / s.re := by simp [one_div]
theorem analyticOn_zetaAbelContinuationFormula :
    AnalyticOn ℂ zetaAbelContinuationFormula zetaAbelContinuationDomain := by
  simp only [AnalyticOn, zetaAbelContinuationDomain, Set.mem_ofPred_eq]
  intro s ⟨hs_ne, hs_re⟩
  apply AnalyticAt.analyticWithinAt
  refine analyticAt_const.add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) ?_) |>.sub
    (analyticAt_id.mul (integral_analytic s (lt_trans zetaAbelContinuationReLower_pos hs_re)))
  exact sub_ne_zero.mpr hs_ne
theorem riemannZeta_eq_zetaAbelContinuationFormula (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    riemannZeta s = zetaAbelContinuationFormula s := by
  have hUo := isOpen_zetaAbelContinuationDomain
  have hζ : AnalyticOnNhd ℂ riemannZeta zetaAbelContinuationDomain := by
    rw [← hUo.analyticOn_iff_analyticOnNhd]
    have h : AnalyticOn ℂ riemannZeta ({1} : Set ℂ)ᶜ :=
      isOpen_compl_singleton.analyticOn_iff_analyticOnNhd.mpr analyticOn_riemannZeta
    exact AnalyticOn.mono h fun _ hz => hz.1
  have hF : AnalyticOnNhd ℂ zetaAbelContinuationFormula zetaAbelContinuationDomain := by
    rw [← hUo.analyticOn_iff_analyticOnNhd]
    exact analyticOn_zetaAbelContinuationFormula
  have hEq : riemannZeta =ᶠ[𝓝 (2 : ℂ)] zetaAbelContinuationFormula := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
      using riemannZeta_abel_integral w hw
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    hζ hF isPreconnected_zetaAbelContinuationDomain two_mem_zetaAbelContinuationDomain hEq) hs
end
end M_PrimeNumberTheoremAnd_Mathlib_NumberTheory_LSeries_RiemannZetaAbelContinuation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RegularizedZeta
namespace OAI
namespace Ostmann
open Complex Filter Metric Set
open scoped Topology
noncomputable def regularizedZeta : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
@[simp] theorem regularizedZeta_one : regularizedZeta 1 = 1 := by simp [regularizedZeta]
theorem regularizedZeta_eq (s : ℂ) (hs : s ≠ 1) :
    regularizedZeta s = (s - 1) * riemannZeta s := by
  simp [regularizedZeta, hs]
theorem regularizedZeta_analytic (s : ℂ) : AnalyticAt ℂ regularizedZeta s := by
  have hoff (z : ℂ) (hz : z ≠ 1) : AnalyticAt ℂ regularizedZeta z := by
    have he : regularizedZeta =ᶠ[𝓝 z] (fun w => (w - 1) * riemannZeta w) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact regularizedZeta_eq w hw
    exact ((analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta z hz)).congr he.symm
  by_cases hs : s = 1
  · subst s
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hoff z hz).differentiableAt
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact hoff s hs
theorem regularizedZeta_ne_zero_right (s : ℂ) (hs : 1 ≤ s.re) : regularizedZeta s ≠ 0 := by
  by_cases he : s = 1
  · simp [he]
  · rw [regularizedZeta_eq s he]
    exact mul_ne_zero (sub_ne_zero.mpr he) (riemannZeta_ne_zero_of_one_le_re hs)
theorem regularizedZeta_logDeriv (s : ℂ) (hs : 1 < s.re) :
    logDeriv regularizedZeta s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro he; simp [he] at hs
  have he : regularizedZeta =ᶠ[𝓝 s] ((fun z : ℂ => z - 1) * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    exact regularizedZeta_eq z hz
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_mul_pi (f := fun z : ℂ => z - 1) (g := riemannZeta) s
      (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs.le)
      (differentiableAt_id.sub_const _) (differentiableAt_riemannZeta hne)]
  simp [logDeriv_apply]
theorem regularizedZeta_norm_bound (s : ℂ) (hs : 1 / 4 ≤ s.re) :
    ‖regularizedZeta s‖ ≤ ‖s - 1‖ + 1 + 4 * ‖s - 1‖ * ‖s‖ := by
  by_cases he : s = 1
  · simp [he]
  · have hdomain : s ∈ zetaAbelContinuationDomain := ⟨he, by
      change (1 / 10 : ℝ) < s.re
      linarith⟩
    have hb := norm_zetaAbelContinuationFormula_le s hdomain
    rw [← riemannZeta_eq_zetaAbelContinuationFormula s hdomain] at hb
    rw [regularizedZeta_eq s he, norm_mul]
    have hn : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hsr : 0 < s.re := by linarith
    have hc : ‖s‖ / s.re ≤ 4 * ‖s‖ := by
      apply (div_le_iff₀ hsr).mpr
      nlinarith [norm_nonneg s]
    have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg (s - 1))
    rw [one_div, norm_inv, mul_add, mul_add, mul_one, mul_inv_cancel₀ hn.ne'] at hm
    nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (s - 1))]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RegularizedZeta
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaDiskBounds
namespace OAI
namespace Ostmann
open Complex Metric Set
theorem riemannZeta_lower_re_two (s : ℂ) (hs : s.re = 2) :
    1 / 3 ≤ ‖riemannZeta s‖ := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hf (n : ℕ) (_hn : n ≠ 0) : ‖f n‖ ≤ 1 := by
    dsimp [f]
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  have hb := lSeries_norm_bound_re_two f hf s hs
  have he : riemannZeta s * LSeries f s = 1 := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by rw [hs]; norm_num)]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (by rw [hs]; norm_num)
  have hn := congrArg norm he
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hm := mul_le_mul_of_nonneg_left (hb.trans hpi) (norm_nonneg (riemannZeta s))
  rw [hn] at hm
  linarith
theorem regularizedZeta_lower_center (t : ℝ) :
    1 / 3 ≤ ‖regularizedZeta (characterZeroCenter t)‖ := by
  have hne : characterZeroCenter t ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
  have hlo := riemannZeta_lower_re_two (characterZeroCenter t) (characterZeroCenter_re t)
  have hnorm : 1 ≤ ‖characterZeroCenter t - 1‖ := by
    have hh := Complex.re_le_norm (characterZeroCenter t - 1)
    norm_num only [Complex.sub_re, characterZeroCenter_re, Complex.one_re, Nat.reduceSub,
      show (2 : ℝ) - 1 = 1 by norm_num] at hh
    exact hh
  rw [regularizedZeta_eq _ hne, norm_mul]
  nlinarith [norm_nonneg (riemannZeta (characterZeroCenter t))]
theorem regularizedZeta_disk_bound (t : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (characterZeroCenter t) (7 / 4 : ℝ)) :
    ‖regularizedZeta z‖ ≤ 32 * (|t| + 2) ^ 2 := by
  have hbound := regularizedZeta_norm_bound z (character_disk_re t z hz)
  have hn := character_disk_norm t z hz
  have hsub : ‖z - 1‖ ≤ |t| + 5 := by
    have hh := norm_sub_le z 1
    rw [norm_one] at hh
    linarith
  have hprod : ‖z - 1‖ * ‖z‖ ≤ (|t| + 5) * (|t| + 4) :=
    mul_le_mul hsub hn (norm_nonneg _) (by positivity)
  nlinarith [abs_nonneg t, sq_nonneg t]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaDiskBounds
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteAnalyticZeroFactors
namespace OAI
namespace Ostmann
open Filter Set
open scoped Topology BigOperators Classical
noncomputable def finiteZeroPolynomial (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) : ℂ :=
  ∏ z ∈ S, (s - z) ^ analyticOrderNatAt f z
theorem finiteZeroPolynomial_analytic (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) : AnalyticAt ℂ (finiteZeroPolynomial f S) s := by
  exact S.analyticAt_fun_prod fun z _ => (analyticAt_id.sub analyticAt_const).pow _
theorem finiteZeroPolynomial_ne_zero (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) (hs : s ∉ S) : finiteZeroPolynomial f S s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro z hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hs (he ▸ hz)))
theorem finiteZeroPolynomial_insert (f : ℂ → ℂ)
    (S : Finset ℂ) (z s : ℂ) (hz : z ∈ S) :
    finiteZeroPolynomial f S s =
      (s - z) ^ analyticOrderNatAt f z * finiteZeroPolynomial f (S.erase z) s := by
  exact (Finset.mul_prod_erase S _ hz).symm
theorem remove_finite_analytic_zeros (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (horder : ∀ z, analyticOrderAt f z ≠ ⊤) (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ s, AnalyticAt ℂ g s) ∧
      (∀ s, f s = finiteZeroPolynomial f S s * g s) ∧
      (∀ s ∈ S, g s ≠ 0) := by
  choose R hR hRne heR using fun z =>
    (hf z).analyticOrderAt_ne_top.mp (horder z)
  let g : ℂ → ℂ := fun z => if z ∈ S then
    R z z / finiteZeroPolynomial f (S.erase z) z
    else f z / finiteZeroPolynomial f S z
  have hlocal (z : ℂ) (hz : z ∈ S) :
      g =ᶠ[𝓝 z] fun s => R z s / finiteZeroPolynomial f (S.erase z) s := by
    have hav : ∀ᶠ s in 𝓝 z, s ∉ S.erase z :=
      (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hav, heR z] with s hs he
    by_cases hsz : s = z
    · subst s
      simp only [g, ite_eq_left hz]
    · have hsS : s ∉ S := fun h => hs (Finset.mem_erase.mpr ⟨hsz, h⟩)
      simp only [g, ite_eq_right hsS]
      rw [finiteZeroPolynomial_insert f S z s hz, he]
      simp only [smul_eq_mul]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hsz))
  have ha : ∀ s, AnalyticAt ℂ g s := by
    intro s
    by_cases hs : s ∈ S
    · exact ((hR s).div (finiteZeroPolynomial_analytic f (S.erase s) s)
        (finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp))).congr
          (hlocal s hs).symm
    · apply ((hf s).div (finiteZeroPolynomial_analytic f S s)
        (finiteZeroPolynomial_ne_zero f S s hs)).congr
      have hav : ∀ᶠ z in 𝓝 s, z ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
      filter_upwards [hav] with z hz
      simp only [g, ite_eq_right hz, Pi.div_apply]
  refine ⟨g, ha, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ S
    · rw [(hlocal s hs).self_of_nhds, finiteZeroPolynomial_insert f S s s hs]
      have he := (heR s).self_of_nhds
      simp only [smul_eq_mul] at he
      rw [he]
      field_simp [finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp)]
    · simp only [g, ite_eq_right hs]
      exact (mul_div_cancel₀ _ (finiteZeroPolynomial_ne_zero f S s hs)).symm
  · intro s hs
    simp only [g, ite_eq_left hs]
    exact div_ne_zero (hRne s) (finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteAnalyticZeroFactors
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaDiskZeros
namespace OAI
namespace Ostmann
open Complex Filter Metric Set MeromorphicOn
open scoped Classical BigOperators
noncomputable def zetaAtHeight (t : ℝ) (w : ℂ) : ℂ :=
  regularizedZeta (w + characterZeroCenter t)
theorem zetaAtHeight_analytic (t : ℝ) (w : ℂ) : AnalyticAt ℂ (zetaAtHeight t) w :=
  (regularizedZeta_analytic _).comp (analyticAt_id.add analyticAt_const)
theorem zetaAtHeight_lower_zero (t : ℝ) : 1 / 3 ≤ ‖zetaAtHeight t 0‖ := by
  simpa [zetaAtHeight] using regularizedZeta_lower_center t
theorem zetaAtHeight_order_ne_top (t : ℝ) (w : ℂ) :
    analyticOrderAt (zetaAtHeight t) w ≠ ⊤ := by
  intro he
  have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w (zetaAtHeight_analytic t)).mp he
  have hl := zetaAtHeight_lower_zero t
  rw [hz] at hl
  norm_num at hl
noncomputable def zetaDiskDivisor (t : ℝ) :=
  divisor (zetaAtHeight t) (closedBall 0 (3 / 2 : ℝ))
noncomputable def zetaDiskZeros (t : ℝ) : Finset ℂ :=
  ((zetaDiskDivisor t).finiteSupport (isCompact_closedBall 0 (3 / 2 : ℝ))).toFinset
theorem zetaDiskDivisor_eq (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 3 / 2) :
    zetaDiskDivisor t w = (analyticOrderNatAt (zetaAtHeight t) w : ℤ) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (zetaAtHeight_order_ne_top t w)
  rw [zetaDiskDivisor, AnalyticOnNhd.divisor_apply
    (fun z _ => zetaAtHeight_analytic t z) (by simpa using hw)]
  simp [analyticOrderNatAt, ← hn]
theorem mem_zetaDiskZeros (t : ℝ) (w : ℂ) :
    w ∈ zetaDiskZeros t ↔ ‖w‖ ≤ 3 / 2 ∧ zetaAtHeight t w = 0 := by
  change w ∈ ((zetaDiskDivisor t).finiteSupport (isCompact_closedBall _ _)).toFinset ↔ _
  rw [Set.Finite.mem_toFinset]
  change zetaDiskDivisor t w ≠ 0 ↔ _
  have hord : analyticOrderNatAt (zetaAtHeight t) w ≠ 0 ↔ zetaAtHeight t w = 0 := by
    have hh := (zetaAtHeight_analytic t w).analyticOrderAt_ne_zero
    rw [← Nat.cast_analyticOrderNatAt (zetaAtHeight_order_ne_top t w)] at hh
    simpa only [Nat.cast_ne_zero] using hh
  constructor
  · intro hn
    have hw : ‖w‖ ≤ 3 / 2 := by
      simpa using (zetaDiskDivisor t).supportWithinDomain hn
    exact ⟨hw, hord.mp (by simpa only [zetaDiskDivisor_eq t w hw, Int.natCast_ne_zero] using hn)⟩
  · rintro ⟨hw, hz⟩
    rw [zetaDiskDivisor_eq t w hw, Int.natCast_ne_zero]
    exact hord.mpr hz
theorem zetaAtHeight_disk_bound (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 7 / 4) :
    ‖zetaAtHeight t w‖ ≤ 32 * (|t| + 2) ^ 2 := by
  apply regularizedZeta_disk_bound
  simpa [dist_eq_norm] using hw
theorem zetaDiskZeros_mass_bound (t : ℝ) :
    (∑ w ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) w : ℝ)) ≤
      Real.log (96 * (|t| + 2) ^ 2) / Real.log (7 / 6) := by
  let M := 32 * (|t| + 2) ^ 2
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t, sq_nonneg (|t| + 2)]
  have hlo := zetaAtHeight_lower_zero t
  have hne : zetaAtHeight t 0 ≠ 0 := by intro he; rw [he, norm_zero] at hlo; linarith
  have ha : AnalyticOnNhd ℂ (zetaAtHeight t) (closedBall 0 |(7 / 4 : ℝ)|) :=
    fun z _ => zetaAtHeight_analytic t z
  have hj := ha.sum_divisor_le (r := (3 / 2 : ℝ)) (R := (7 / 4 : ℝ))
    (by norm_num) (by norm_num) hM hne (fun z hz =>
      zetaAtHeight_disk_bound t z (by
        simpa only [mem_closedBall, dist_zero_right, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
          using sphere_subset_closedBall hz))
  have hratio : M / ‖zetaAtHeight t 0‖ ≤ 3 * M := by
    apply (div_le_iff₀ (by linarith : 0 < ‖zetaAtHeight t 0‖)).mpr
    nlinarith
  have hlog := Real.log_le_log (div_pos (by linarith : 0 < M) (norm_pos_iff.mpr hne)) hratio
  have hlogp : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  have hmass : (∑ w ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) w : ℝ)) =
      ((∑ᶠ w, zetaDiskDivisor t w : ℤ) : ℝ) := by
    rw [finsum_eq_sum_of_support_subset (s := zetaDiskZeros t) _ (by
      intro w hw
      exact ((zetaDiskDivisor t).finiteSupport (isCompact_closedBall _ _)).mem_toFinset.mpr hw),
      Int.cast_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [zetaDiskDivisor_eq t w ((mem_zetaDiskZeros t w).mp hw).1]
    simp
  rw [hmass]
  change ((∑ᶠ w, divisor (zetaAtHeight t) (closedBall 0 (3 / 2 : ℝ)) w : ℤ) : ℝ) ≤ _
  rw [show |(3 / 2 : ℝ)| = 3 / 2 by norm_num,
    show (7 / 4 : ℝ) / (3 / 2) = 7 / 6 by norm_num] at hj
  apply hj.trans
  convert div_le_div_of_nonneg_right hlog hlogp.le using 1 <;> try with_reducible_and_instances rfl
  dsimp [M]
  congr 2
  ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaDiskZeros
section M_OAI_NumberTheory_Ostmann_ZeroDensity_AnalyticLogBall
namespace OAI
namespace Ostmann
open Complex Filter Metric Set
open scoped Topology
theorem exists_normalized_log_on_ball (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ (∀ z ∈ ball 0 R, HasDerivAt F (logDeriv g z) z) ∧
      ∀ z ∈ ball 0 R, g z = g 0 * exp (F z) := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := by
    intro z hz
    exact ((hg z hz).deriv.div (hg z hz) (hne z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨F, hF0, hF, ?_⟩
  let H : ℂ → ℂ := fun z => g z * exp (-F z)
  have hH (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt H 0 z := by
    have h := (hg z hz).differentiableAt.hasDerivAt.mul ((hF z hz).neg.cexp)
    convert h using 1 <;> try with_reducible_and_instances rfl
    try dsimp only [logDeriv_apply]
    field_simp [hne z hz]
    ring
  have hHD : DifferentiableOn ℂ H (ball 0 R) := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    hHD (fun w hw => (hH w hw).deriv) hz (mem_ball_self hR)
  change g z * exp (-F z) = g 0 * exp (-F 0) at hc
  rw [hF0, neg_zero, exp_zero, mul_one, exp_neg] at hc
  have hmul := congrArg (fun w : ℂ => w * exp (F z)) hc
  simpa [mul_assoc, exp_ne_zero] using hmul
theorem normalized_log_re (g F : ℂ → ℂ) (z : ℂ) (hg0 : g 0 ≠ 0)
    (he : g z = g 0 * exp (F z)) :
    (F z).re = Real.log ‖g z‖ - Real.log ‖g 0‖ := by
  have hnorm := congrArg norm he
  rw [norm_mul, norm_exp] at hnorm
  have hh := congrArg Real.log hnorm
  rw [Real.log_mul (norm_ne_zero_iff.mpr hg0) (Real.exp_ne_zero _), Real.log_exp] at hh
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_AnalyticLogBall
section M_OAI_NumberTheory_Ostmann_ZeroDensity_SmallDiskLogDerivative
namespace OAI
namespace Ostmann
open Complex Metric Set
theorem logDeriv_norm_le_small_disk (g : ℂ → ℂ) (A : ℝ) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 (3 / 2)))
    (hne : ∀ z ∈ ball 0 (3 / 2), g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 (3 / 2), Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖logDeriv g w‖ ≤ 48 * A := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g (3 / 2)
    (by norm_num) hg hne
  have hd : DifferentiableOn ℂ F (ball 0 (3 / 2)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 (3 / 2)) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self (by norm_num))) (heF z hz)]
    exact hlog z hz
  have hv (v : ℂ) (hv : v ∈ closedBall w (1 / 8)) : ‖v‖ ≤ 9 / 8 := by
    have hh := norm_le_norm_sub_add v w
    have hdist : ‖v - w‖ ≤ 1 / 8 := by simpa only [mem_closedBall, dist_eq_norm] using hv
    linarith
  have hvball (v : ℂ) (h : v ∈ closedBall w (1 / 8)) : v ∈ ball 0 (3 / 2) := by
    rw [mem_ball, dist_zero_right]
    linarith [hv v h]
  have hdc : DiffContOnCl ℂ F (ball w (1 / 8)) := by
    apply DiffContOnCl.mk_ball
    · intro v hv'
      exact (hF v (hvball v (ball_subset_closedBall hv'))).differentiableAt.differentiableWithinAt
    · exact fun v hv' => (hF v (hvball v hv')).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ sphere w (1 / 8), ‖F v‖ ≤ 6 * A := by
    intro v hv'
    have hvC := sphere_subset_closedBall hv'
    have hnv := hv v hvC
    have hden : 0 < 3 / 2 - ‖v‖ := by linarith
    have hh := Complex.borelCaratheodory_zero hA hd hreal (by norm_num)
      (hvball v hvC) hF0
    apply hh.trans
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 8) hdc hbound
  have hwball : w ∈ ball 0 (3 / 2) := by rw [mem_ball, dist_zero_right]; linarith
  rw [(hF w hwball).deriv] at hh
  convert hh using 1 <;> try with_reducible_and_instances rfl
  ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_SmallDiskLogDerivative
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroPolynomialLogDerivative
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators
theorem finiteZeroPolynomial_logDeriv (f : ℂ → ℂ) (S : Finset ℂ)
    (s : ℂ) (hs : s ∉ S) :
    logDeriv (finiteZeroPolynomial f S) s =
      ∑ z ∈ S, (analyticOrderNatAt f z : ℂ) / (s - z) := by
  change logDeriv (fun w => ∏ z ∈ S, (w - z) ^ analyticOrderNatAt f z) s = _
  rw [logDeriv_fun_prod]
  · apply Finset.sum_congr rfl
    intro z hz
    have hp := logDeriv_fun_pow (f := fun w : ℂ => w - z) (x := s)
      (differentiableAt_id.sub_const z) (analyticOrderNatAt f z)
    rw [hp]
    simp [logDeriv_apply, div_eq_mul_inv]
  · intro z hz
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hs (he ▸ hz)))
  · intro z _
    exact (differentiableAt_id.sub_const z).pow _
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroPolynomialLogDerivative
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroQuotientDisk
namespace OAI
namespace Ostmann
open Complex Metric Set
open scoped BigOperators
theorem finiteZeroPolynomial_norm_le (f : ℂ → ℂ) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (_hr : 0 ≤ r) (hS : ∀ w ∈ S, ‖z - w‖ ≤ r) :
    ‖finiteZeroPolynomial f S z‖ ≤ r ^ (∑ w ∈ S, analyticOrderNatAt f w) := by
  simp only [finiteZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hS w hw) _)
theorem finiteZeroPolynomial_norm_ge (f : ℂ → ℂ) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (hS : ∀ w ∈ S, r ≤ ‖z - w‖) :
    r ^ (∑ w ∈ S, analyticOrderNatAt f w) ≤ ‖finiteZeroPolynomial f S z‖ := by
  simp only [finiteZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hr _)
    (fun w hw => pow_le_pow_left₀ hr (hS w hw) _)
theorem finite_zero_quotient_disk_bound (f g : ℂ → ℂ) (S : Finset ℂ)
    (R M : ℝ) (hR : 0 < R) (_hM : 0 ≤ M)
    (hS : ∀ w ∈ S, ‖w‖ ≤ 2 * R)
    (hg : ∀ s, AnalyticAt ℂ g s)
    (he : ∀ s, f s = finiteZeroPolynomial f S s * g s)
    (hf : ∀ z ∈ sphere (0 : ℂ) (3 * R), ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) (3 * R),
      ‖g z‖ ≤ M / R ^ (∑ w ∈ S, analyticOrderNatAt f w) := by
  let N := ∑ w ∈ S, analyticOrderNatAt f w
  have hb : ∀ z ∈ sphere (0 : ℂ) (3 * R), ‖g z‖ ≤ M / R ^ N := by
    intro z hz
    have hnorm : ‖z‖ = 3 * R := by simpa using hz
    have hp : R ^ N ≤ ‖finiteZeroPolynomial f S z‖ := by
      apply finiteZeroPolynomial_norm_ge f S z R hR.le
      intro w hw
      have ht := norm_add_le (z - w) w
      rw [sub_add_cancel] at ht
      linarith [hS w hw]
    have hfm := hf z hz
    rw [he, norm_mul] at hfm
    apply (le_div_iff₀ (pow_pos hR N)).mpr
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hfm
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (3 * R))
    isBounded_ball (f := g)
  · exact DiffContOnCl.mk_ball (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
      (fun w _ => (hg w).continuousAt.continuousWithinAt)
  · rw [frontier_ball (0 : ℂ) (by positivity : 3 * R ≠ 0)]
    exact hb
  · rwa [closure_ball (0 : ℂ) (by positivity : 3 * R ≠ 0)]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroQuotientDisk
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaDiskQuotient
namespace OAI
namespace Ostmann
open Complex Metric Set
open scoped BigOperators
theorem zeta_disk_quotient_exists (t : ℝ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, zetaAtHeight t z = finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) z * g z) ∧
      (∀ z ∈ closedBall 0 (3 / 2 : ℝ), g z ≠ 0) := by
  obtain ⟨g, hg, he, hne⟩ := remove_finite_analytic_zeros (zetaAtHeight t)
    (zetaAtHeight_analytic t) (zetaAtHeight_order_ne_top t) (zetaDiskZeros t)
  refine ⟨g, hg, he, ?_⟩
  intro z hz
  by_cases hS : z ∈ zetaDiskZeros t
  · exact hne z hS
  · intro hzero
    apply hS
    apply (mem_zetaDiskZeros t z).mpr
    exact ⟨by simpa using hz, by rw [he, hzero, mul_zero]⟩
theorem zeta_disk_quotient_bound (t M : ℝ) (hM : 32 * (|t| + 2) ^ 2 ≤ M)
    (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, zetaAtHeight t z = finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) z * g z)
    (z : ℂ) (hz : ‖z‖ ≤ 7 / 4) :
    ‖g z‖ ≤ M * 4 ^ (∑ w ∈ zetaDiskZeros t, analyticOrderNatAt (zetaAtHeight t) w) := by
  let N := ∑ w ∈ zetaDiskZeros t, analyticOrderNatAt (zetaAtHeight t) w
  have hb : ∀ u ∈ sphere (0 : ℂ) (7 / 4), ‖g u‖ ≤ M * 4 ^ N := by
    intro u hu
    have hnu : ‖u‖ = 7 / 4 := by simpa using hu
    have hp : (1 / 4 : ℝ) ^ N ≤ ‖finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) u‖ := by
      apply finiteZeroPolynomial_norm_ge _ _ _ _ (by norm_num)
      intro w hw
      have hnw := ((mem_zetaDiskZeros t w).mp hw).1
      have htri := norm_le_norm_sub_add u w
      linarith
    have hm := (zetaAtHeight_disk_bound t u hnu.le).trans hM
    rw [he, norm_mul] at hm
    have hprod := (mul_le_mul_of_nonneg_right hp (norm_nonneg (g u))).trans hm
    have hh := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) N)).mpr
      (by simpa only [mul_comm] using hprod)
    simpa only [one_div, inv_pow, div_inv_eq_mul] using hh
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (7 / 4)) isBounded_ball
  · exact DiffContOnCl.mk_ball (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
      (fun u _ => (hg u).continuousAt.continuousWithinAt)
  · rw [frontier_ball (0 : ℂ) (by norm_num : (7 / 4 : ℝ) ≠ 0)]
    exact hb
  · simpa [closure_ball (0 : ℂ) (by norm_num : (7 / 4 : ℝ) ≠ 0)] using hz
theorem zeta_disk_quotient_log_bound (t M : ℝ) (hM : 32 * (|t| + 2) ^ 2 ≤ M)
    (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, zetaAtHeight t z = finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) z * g z)
    (hne : ∀ z ∈ closedBall 0 (3 / 2 : ℝ), g z ≠ 0)
    (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) :
    Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ Real.log (3 * M) +
      (∑ w ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) w : ℝ)) * Real.log 6 := by
  let N := ∑ w ∈ zetaDiskZeros t, analyticOrderNatAt (zetaAtHeight t) w
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hgc : 0 < ‖g 0‖ := norm_pos_iff.mpr (hne 0 (mem_closedBall_self (by norm_num)))
  have hp : ‖finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) 0‖ ≤ (3 / 2 : ℝ) ^ N := by
    apply finiteZeroPolynomial_norm_le _ _ _ _ (by norm_num)
    intro w hw
    simpa only [zero_sub, norm_neg] using ((mem_zetaDiskZeros t w).mp hw).1
  have hlo : (1 / 3 : ℝ) ≤ (3 / 2 : ℝ) ^ N * ‖g 0‖ := by
    have hh := zetaAtHeight_lower_zero t
    rw [he, norm_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hpow : (4 : ℝ) ^ N * (3 / 2 : ℝ) ^ N = 6 ^ N := by rw [← mul_pow]; norm_num
  have hm : M * 4 ^ N ≤ 3 * M * 6 ^ N * ‖g 0‖ := by
    calc
      _ = (3 * M * 4 ^ N) * (1 / 3) := by ring
      _ ≤ (3 * M * 4 ^ N) * ((3 / 2) ^ N * ‖g 0‖) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = 3 * M * (4 ^ N * (3 / 2) ^ N) * ‖g 0‖ := by ring
      _ = _ := by rw [hpow]
  have hu := zeta_disk_quotient_bound t M hM g hg he z (by linarith)
  have hratio : ‖g z‖ / ‖g 0‖ ≤ 3 * M * 6 ^ N := (div_le_iff₀ hgc).mpr (hu.trans hm)
  have hgz : 0 < ‖g z‖ := norm_pos_iff.mpr (hne z (by simpa using hz))
  rw [← Real.log_div hgz.ne' hgc.ne']
  apply (Real.log_le_log (div_pos hgz hgc) hratio).trans_eq
  rw [Real.log_mul (by positivity : 3 * M ≠ 0) (by positivity : (6 : ℝ) ^ N ≠ 0), Real.log_pow]
  simp only [N, Nat.cast_sum]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaDiskQuotient
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaLocalLogDerivative
namespace OAI
namespace Ostmann
open Complex Metric Set
open scoped BigOperators
theorem zetaAtHeight_zero_left (t : ℝ) (z : ℂ) (hz : zetaAtHeight t z = 0) : z.re < -1 := by
  have hn : ¬ 1 ≤ (z + characterZeroCenter t).re := by
    intro h
    exact regularizedZeta_ne_zero_right _ h hz
  simp only [Complex.add_re, characterZeroCenter_re] at hn
  linarith
theorem zetaAtHeight_logDeriv_lower (t σ : ℝ) (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    -(logDeriv (zetaAtHeight t) ((σ - 2 : ℝ) : ℂ)).re ≤
      48 * (Real.log (96 * (|t| + 2) ^ 2) +
        (Real.log (96 * (|t| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 + 1) := by
  obtain ⟨g, hg, he, hne⟩ := zeta_disk_quotient_exists t
  let M := 32 * (|t| + 2) ^ 2
  let N := ∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℝ)
  let A := Real.log (3 * M) + N * Real.log 6 + 1
  let w : ℂ := ((σ - 2 : ℝ) : ℂ)
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t, sq_nonneg (|t| + 2)]
  have hA : 0 < A := by
    have hl : 0 ≤ Real.log (3 * M) := Real.log_nonneg (by linarith)
    have hl6 : 0 ≤ Real.log (6 : ℝ) := Real.log_nonneg (by norm_num)
    have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    dsimp [A]
    positivity
  have hw : ‖w‖ ≤ 1 := by
    change ‖((σ - 2 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hgb := logDeriv_norm_le_small_disk g A hA (fun z _ => hg z)
    (fun z hz => hne z (ball_subset_closedBall hz)) (fun z hz => ?_) w hw
  · have hwball : w ∈ closedBall 0 (3 / 2 : ℝ) := by
      simpa using hw.trans (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hfne : zetaAtHeight t w ≠ 0 := by
      apply regularizedZeta_ne_zero_right
      simp only [w, Complex.add_re, Complex.ofReal_re, characterZeroCenter_re]
      linarith
    have hwS : w ∉ zetaDiskZeros t := fun hh => hfne ((mem_zetaDiskZeros t w).mp hh).2
    have hsplit : logDeriv (zetaAtHeight t) w =
        (∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)) +
          logDeriv g w := by
      have hfun := funext he
      conv_lhs => rw [hfun]
      rw [logDeriv_fun_mul w (finiteZeroPolynomial_ne_zero _ _ w hwS) (hne w hwball)
        (finiteZeroPolynomial_analytic _ _ w).differentiableAt (hg w).differentiableAt,
        finiteZeroPolynomial_logDeriv _ _ w hwS]
    have hsum : 0 ≤ (∑ z ∈ zetaDiskZeros t,
        (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro z hz
      have hzleft := zetaAtHeight_zero_left t z ((mem_zetaDiskZeros t z).mp hz).2
      have hd : 0 ≤ (w - z).re := by
        simp only [Complex.sub_re, w, Complex.ofReal_re]
        linarith
      rw [div_eq_mul_inv, Complex.mul_re]
      simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by
        rw [Complex.inv_re]
        exact div_nonneg hd (Complex.normSq_nonneg _))
    have hre := Complex.re_le_norm (-logDeriv g w)
    rw [Complex.neg_re, norm_neg] at hre
    have hmass := zetaDiskZeros_mass_bound t
    have hprod := mul_le_mul_of_nonneg_right hmass (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6))
    have hlog : Real.log (3 * M) = Real.log (96 * (|t| + 2) ^ 2) := by
      congr 1
      dsimp [M]
      ring
    rw [hsplit, Complex.add_re]
    dsimp only [A, N] at hgb
    rw [hlog] at hgb
    linarith
  · exact (zeta_disk_quotient_log_bound t M le_rfl g hg he hne z
      (by simpa using (mem_ball_iff_norm.mp hz).le)).trans (by dsimp [A, N]; linarith)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ZetaLocalLogDerivative
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterContourZeros
namespace OAI
namespace Ostmann
open Complex
theorem PrimitiveComplexCharacter.L_ne_zero_one_le_re (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : 1 ≤ z.re) : χ.L z ≠ 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ.character (.inl χ.nontrivial) hz
theorem PrimitiveComplexCharacter.completed_ne_zero_left (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : z.re ≤ 0) : χ.completed z ≠ 0 := by
  apply (χ.completed_analytic z).analyticOrderAt_eq_zero.mp
  have hpos : 0 < (1 - z).re := by simp; linarith
  have hge : 1 ≤ (1 - z).re := by simp; linarith
  calc
    analyticOrderAt χ.completed z = analyticOrderAt χ.inverse.completed (1 - z) := by
      simpa using χ.completed_order_reflection (1 - z)
    _ = analyticOrderAt χ.inverse.L (1 - z) := (χ.inverse.L_order_eq_completed _ hpos).symm
    _ = 0 := (χ.inverse.L_analytic _).analyticOrderAt_eq_zero.mpr
      (χ.inverse.L_ne_zero_one_le_re _ hge)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterContourZeros
section M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaStripBound
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
theorem gamma_norm_le_real (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp [Complex.norm_exp]
theorem gamma_positive_strip_bound (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc a b) := by
    intro x hx
    apply (Real.differentiableAt_Gamma (fun n => ?_)).continuousAt.continuousWithinAt
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hx.1]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro z hza hzb
  calc
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := gamma_norm_le_real z (lt_of_lt_of_le ha hza)
    _ ≤ ‖Real.Gamma z.re‖ := le_abs_self _
    _ ≤ C := hC z.re ⟨hza, hzb⟩
    _ ≤ max C 1 := le_max_left _ _
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaStripBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaRealLogDerivative
namespace OAI
namespace Ostmann
open Complex
theorem gammaReal_logDeriv (s : ℂ) (hs : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    logDeriv Complex.Gammaℝ s = (Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let p : ℂ → ℂ := fun u => (Real.pi : ℂ) ^ (-u / 2)
  have hpne : p s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hpi)
  have hp := (((hasDerivAt_id s).neg).div_const 2).const_cpow (.inl hpi)
  have hplog : logDeriv p s = -(Complex.log (Real.pi : ℂ)) / 2 := by
    rw [logDeriv_apply, show deriv p s = p s * Complex.log (Real.pi : ℂ) * (-1 / 2) from hp.deriv]
    field_simp [hpne]
  have hgamma := ((hasDerivAt_id s).div_const 2).logDeriv_Gamma hs
  simp only [id_eq] at hgamma
  have hgd : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) s :=
    (Complex.differentiableAt_Gamma _ hs).comp s (differentiableAt_id.div_const 2)
  have he : Complex.Gammaℝ = fun u => p u * Complex.Gamma (u / 2) := rfl
  rw [he, logDeriv_fun_mul (f := p) (g := fun u => Complex.Gamma (u / 2)) s hpne
    (Complex.Gamma_ne_zero hs) hp.differentiableAt hgd, hplog, hgamma]
  ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaRealLogDerivative
section M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaRealContourBound
namespace OAI
namespace Ostmann
open Complex
theorem gammaReal_differentiableAt (s : ℂ) (hs : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (((differentiableAt_id.neg).div_const 2).const_cpow (.inl hpi)).mul
    ((Complex.differentiableAt_Gamma _ hs).comp s (differentiableAt_id.div_const 2))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaRealContourBound
section M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedLogDerivative
namespace OAI
namespace Ostmann
open Complex
open scoped Classical
theorem PrimitiveComplexCharacter.L_eq_completed_mul_all (χ : PrimitiveComplexCharacter) :
    χ.L = χ.completed * χ.gammaInverse := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hq : χ.modulus ≠ 1 := fun h => χ.nontrivial (DirichletCharacter.level_one' χ.character h)
  funext s
  exact (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ.character s (.inr hq)).trans
    (div_eq_mul_inv _ _)
theorem PrimitiveComplexCharacter.logDeriv_L_eq_completed_add
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : χ.L s ≠ 0) :
    logDeriv χ.L s = logDeriv χ.completed s + logDeriv χ.gammaInverse s := by
  have he := congrFun χ.L_eq_completed_mul_all s
  change χ.L s = χ.completed s * χ.gammaInverse s at he
  have hne : χ.completed s ≠ 0 ∧ χ.gammaInverse s ≠ 0 :=
    mul_ne_zero_iff.mp (he ▸ hs)
  rw [χ.L_eq_completed_mul_all,
    logDeriv_mul_pi s hne.1 hne.2 (χ.completed_analytic s).differentiableAt
      (χ.gammaInverse_analytic s).differentiableAt]
theorem PrimitiveComplexCharacter.completed_ne_zero_right
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) : χ.completed s ≠ 0 := by
  have h := χ.L_ne_zero_one_le_re s hs
  rw [χ.L_eq_completed_mul_all] at h
  exact (mul_ne_zero_iff.mp h).1
theorem PrimitiveComplexCharacter.completed_logDeriv_reflection
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.completed (1 - s) =
      -Complex.log (χ.modulus : ℂ) - logDeriv χ.inverse.completed s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  let G : ℂ → ℂ := fun z => (χ.modulus : ℂ) ^ (z - 1 / 2) *
    DirichletCharacter.rootNumber χ.character
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hp := ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).const_cpow (.inl hq)
  simp only [id_eq, mul_one] at hp
  have hpne : (χ.modulus : ℂ) ^ (s - 1 / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq)
  have hG : DifferentiableAt ℂ G s := hp.differentiableAt.mul_const _
  have hGne : G s ≠ 0 := mul_ne_zero hpne χ.rootNumber_ne_zero
  have hGlog : logDeriv G s = Complex.log (χ.modulus : ℂ) := by
    rw [show G = (fun z => (χ.modulus : ℂ) ^ (z - 1 / 2) *
      DirichletCharacter.rootNumber χ.character) from rfl,
      logDeriv_mul_const s _ χ.rootNumber_ne_zero, logDeriv_apply, hp.deriv]
    rw [mul_div_right_comm, div_self hpne, one_mul]
  have he : χ.completed ∘ (fun z => 1 - z) = G * χ.inverse.completed := by
    funext z
    exact χ.primitive.completedLFunction_one_sub z
  have hl := congrArg (fun f : ℂ → ℂ => logDeriv f s) he
  rw [logDeriv_comp (χ.completed_analytic (1 - s)).differentiableAt
      ((hasDerivAt_id s).const_sub 1).differentiableAt,
    logDeriv_mul_pi s hGne (χ.inverse.completed_ne_zero_right s hs) hG
      (χ.inverse.completed_analytic s).differentiableAt, hGlog] at hl
  have hd : deriv (fun z : ℂ => 1 - z) s = -1 := by
    simp
  rw [hd] at hl
  linear_combination -hl
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedLogDerivative
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterCompletedZeros
namespace OAI
namespace Ostmann
open Complex
theorem PrimitiveComplexCharacter.completed_order_ne_top (χ : PrimitiveComplexCharacter)
    (z : ℂ) : analyticOrderAt χ.completed z ≠ ⊤ := by
  intro h
  have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z χ.completed_analytic).mp h
  exact χ.completed_ne_zero_right 2 (by norm_num) (congrFun he 2)
theorem PrimitiveComplexCharacter.completed_zero_iff (χ : PrimitiveComplexCharacter)
    (z : ℂ) : χ.completed z = 0 ↔ z ∈ complexCharacterZeros χ := by
  constructor
  · intro hz
    have hpos : 0 < z.re := by
      by_contra h
      exact χ.completed_ne_zero_left z (not_lt.mp h) hz
    have hlt : z.re < 1 := by
      by_contra h
      exact χ.completed_ne_zero_right z (not_lt.mp h) hz
    refine ⟨hpos, hlt, ?_⟩
    have he := congrFun χ.L_eq_completed_mul_all z
    change χ.L z = χ.completed z * χ.gammaInverse z at he
    rw [he, hz, zero_mul]
  · rintro ⟨hpos, _, hzero⟩
    have he := congrFun χ.L_eq_completed_mul_all z
    change χ.L z = χ.completed z * χ.gammaInverse z at he
    rw [hzero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (χ.gammaInverse_ne_zero z hpos)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterCompletedZeros
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroQuotientNormalized
namespace OAI
namespace Ostmann
open Complex Metric Set
open scoped BigOperators
theorem finite_zero_quotient_normalized_log (f g : ℂ → ℂ) (S : Finset ℂ)
    (R M : ℝ) (hR : 0 < R) (hM : 0 < M) (hf0 : f 0 ≠ 0)
    (hS : ∀ w ∈ S, ‖w‖ ≤ 2 * R)
    (hg : ∀ s, AnalyticAt ℂ g s)
    (he : ∀ s, f s = finiteZeroPolynomial f S s * g s)
    (hf : ∀ z ∈ sphere (0 : ℂ) (3 * R), ‖f z‖ ≤ M)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (2 * R)) (hgz : g z ≠ 0) :
    Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ Real.log M +
      (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) * Real.log 2 - Real.log ‖f 0‖ := by
  let N := ∑ w ∈ S, analyticOrderNatAt f w
  have hgne : g 0 ≠ 0 := by
    intro h
    exact hf0 (by rw [he, h, mul_zero])
  have hgn : 0 < ‖g 0‖ := norm_pos_iff.mpr hgne
  have hfn : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
  have hp : ‖finiteZeroPolynomial f S 0‖ ≤ (2 * R) ^ N := by
    apply finiteZeroPolynomial_norm_le f S 0 (2 * R) (by positivity)
    intro w hw
    simpa only [zero_sub, norm_neg] using hS w hw
  have hb : ‖f 0‖ ≤ (2 * R) ^ N * ‖g 0‖ := by
    rw [he 0, norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hu := finite_zero_quotient_disk_bound f g S R M hR hM.le hS hg he hf z
    (closedBall_subset_closedBall (by linarith) hz)
  have hm : ‖g z‖ * ‖f 0‖ ≤ M * 2 ^ N * ‖g 0‖ := by
    calc
      _ ≤ (M / R ^ N) * ((2 * R) ^ N * ‖g 0‖) :=
        mul_le_mul hu hb hfn.le (div_nonneg hM.le (pow_nonneg hR.le _))
      _ = _ := by
        rw [mul_pow]
        field_simp [hR.ne']
  have hratio : ‖g z‖ / ‖g 0‖ ≤ (M * 2 ^ N) / ‖f 0‖ :=
    (div_le_div_iff₀ hgn hfn).mpr hm
  have hzn : 0 < ‖g z‖ := norm_pos_iff.mpr hgz
  rw [← Real.log_div hzn.ne' hgn.ne']
  apply (Real.log_le_log (div_pos hzn hgn) hratio).trans_eq
  rw [Real.log_div (by positivity) hfn.ne', Real.log_mul hM.ne' (by positivity), Real.log_pow]
  simp only [N, Nat.cast_sum]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroQuotientNormalized
section M_OAI_NumberTheory_Ostmann_Characters_CharacterEnumerationCount
namespace OAI
namespace Ostmann
open scoped Classical BigOperators
def ComplexZeroEnumeration.RespectsMultiplicity {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) : Prop :=
  ∀ (S : Finset ℕ) (z : ℂ),
    (S.filter (fun i => Z.zeros i = z)).card ≤ analyticOrderNatAt χ.L z
theorem ComplexZeroEnumeration.count_zero_eq_card {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (T : ℝ) : Z.count 0 T = (Z.heightIndices T).card := by
  unfold ComplexZeroEnumeration.count
  congr 1
  apply Finset.filter_true_of_mem
  intro i _
  exact (Z.in_strip i).1.le
theorem ComplexZeroEnumeration.count_bound_of_multiplicity {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (hZ : Z.RespectsMultiplicity) (T : ℝ) (hT : 0 ≤ T) :
    (Z.count 0 T : ℝ) ≤ (32 / Real.log (14 / 13)) * (T + 1) *
      Real.log ((χ.modulus : ℝ) * (T + 2)) := by
  let S := Z.heightIndices T
  let F := S.image Z.zeros
  have hcard : S.card = ∑ z ∈ F, (S.filter fun i => Z.zeros i = z).card :=
    Finset.card_eq_sum_card_image Z.zeros S
  have hbound : (S.card : ℝ) ≤ ∑ z ∈ F, (characterZeroOrder χ z : ℝ) := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hh := hZ S z
    rw [characterZeroOrder_eq_nat]
    exact_mod_cast hh
  rw [Z.count_zero_eq_card]
  apply hbound.trans
  apply χ.full_zero_sum_rate T hT F
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨(Z.in_strip i).1, (Z.in_strip i).2, (Z.mem_heightIndices T i).mp hi⟩
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterEnumerationCount
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroCopies
namespace OAI
namespace Ostmann
open Set
open scoped Classical
abbrev CharacterZeroCopy (χ : PrimitiveComplexCharacter) :=
  {p : ℂ × ℕ // p.1 ∈ complexCharacterZeros χ ∧ p.2 < analyticOrderNatAt χ.L p.1}
theorem characterZeroCopy_finite_height (χ : PrimitiveComplexCharacter) (T : ℝ) :
    {c : CharacterZeroCopy χ | |c.val.1.im| ≤ T}.Finite := by
  let V : Set (ℂ × ℕ) := ⋃ z ∈ {z : ℂ | z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T},
    ({z} ×ˢ {n : ℕ | n < analyticOrderNatAt χ.L z})
  have hV : V.Finite := (χ.strip_zeros_finite T).biUnion
    (fun z _ => (finite_singleton z).prod (finite_lt_nat _))
  apply (hV.preimage (fun _ _ _ _ h => Subtype.ext h)).subset
  intro c hc
  exact Set.mem_iUnion.mpr ⟨c.val.1, Set.mem_iUnion.mpr
    ⟨⟨c.property.1, hc⟩, ⟨rfl, c.property.2⟩⟩⟩
noncomputable def characterZeroEnumeration (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) : ComplexZeroEnumeration χ where
  zeros i := (e i).val.1
  in_strip i := ⟨(e i).property.1.1, (e i).property.1.2.1⟩
  actual_zero i := (e i).property.1.2.2
  finite_height T := (characterZeroCopy_finite_height χ T).preimage
    (fun _ _ _ _ h => e.injective h)
theorem characterZeroEnumeration_respectsMultiplicity (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) : (characterZeroEnumeration χ e).RespectsMultiplicity := by
  intro S z
  change (S.filter (fun i => (e i).val.1 = z)).card ≤ analyticOrderNatAt χ.L z
  rw [← Finset.card_range (analyticOrderNatAt χ.L z)]
  apply Finset.card_le_card_of_injOn (fun i => (e i).val.2)
  · intro i hi
    have hzi := (Finset.mem_filter.mp hi).2
    have hbound := (e i).property.2
    rw [hzi] at hbound
    exact Finset.mem_range.mpr hbound
  · intro i hi j hj hindex
    apply e.injective
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hindex
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroCopies
section M_OAI_NumberTheory_Ostmann_ZeroDensity_SmoothTruncatedContour
namespace OAI
namespace Ostmann
open Complex Set
open scoped BigOperators Classical Interval
noncomputable def criticalZerosUpTo (χ : PrimitiveComplexCharacter) (T : ℝ) : Finset ℂ :=
  (χ.strip_zeros_finite T).toFinset
@[simp] theorem mem_criticalZerosUpTo {χ : PrimitiveComplexCharacter} {T : ℝ} {z : ℂ} :
    z ∈ criticalZerosUpTo χ T ↔ z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T := by
  exact Set.Finite.mem_toFinset _
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_SmoothTruncatedContour
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroPartialSums
namespace OAI
namespace Ostmann
open Filter
open scoped Topology BigOperators Classical
theorem characterZeroEnumeration_fiber_card (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (T : ℝ) (z : ℂ)
    (hz : z ∈ criticalZerosUpTo χ T) :
    (((characterZeroEnumeration χ e).heightIndices T).filter
      (fun i => (characterZeroEnumeration χ e).zeros i = z)).card = analyticOrderNatAt χ.L z := by
  have hz' := mem_criticalZerosUpTo.mp hz
  let Z := characterZeroEnumeration χ e
  calc
    _ = (Finset.range (analyticOrderNatAt χ.L z)).card := by
      apply Finset.card_bij (fun i _ => (e i).val.2)
      · intro i hi
        have hzi : (e i).val.1 = z := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (hzi ▸ (e i).property.2)
      · intro i hi j hj he
        apply e.injective
        apply Subtype.ext
        exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) he
      · intro k hk
        let c : CharacterZeroCopy χ := ⟨(z, k), hz'.1, Finset.mem_range.mp hk⟩
        refine ⟨e.symm c, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · change e.symm c ∈ Z.heightIndices T
          rw [Z.mem_heightIndices]
          change |(e (e.symm c)).val.1.im| ≤ T
          simpa [c] using hz'.2
        · change (e (e.symm c)).val.1 = z
          simp [c]
        · simp [c]
    _ = _ := Finset.card_range _
theorem characterZeroEnumeration_height_sum (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (T : ℝ) (W : ℂ → ℂ) :
    (∑ z ∈ criticalZerosUpTo χ T, (analyticOrderNatAt χ.L z : ℂ) * W z) =
      ∑ i ∈ (characterZeroEnumeration χ e).heightIndices T,
        W ((characterZeroEnumeration χ e).zeros i) := by
  let Z := characterZeroEnumeration χ e
  have hm : ∀ i ∈ Z.heightIndices T, Z.zeros i ∈ criticalZerosUpTo χ T := by
    intro i hi
    exact mem_criticalZerosUpTo.mpr
      ⟨⟨(Z.in_strip i).1, (Z.in_strip i).2, Z.actual_zero i⟩, (Z.mem_heightIndices T i).mp hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun i => W (Z.zeros i))]
  apply Finset.sum_congr rfl
  intro z hz
  calc
    (analyticOrderNatAt χ.L z : ℂ) * W z =
        ∑ i ∈ (Z.heightIndices T).filter (fun i => Z.zeros i = z), W z := by
      simp [Z, characterZeroEnumeration_fiber_card χ e T z hz, nsmul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroPartialSums
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedDiskZeros
namespace OAI
namespace Ostmann
open Complex Metric Set
open scoped BigOperators Classical
noncomputable def completedDiskZeros (χ : PrimitiveComplexCharacter) (R : ℝ) : Finset ℂ :=
  (criticalZerosUpTo χ (2 * R)).filter (fun z => ‖z‖ ≤ 2 * R)
@[simp] theorem mem_completedDiskZeros (χ : PrimitiveComplexCharacter) (R : ℝ) (z : ℂ) :
    z ∈ completedDiskZeros χ R ↔ ‖z‖ ≤ 2 * R ∧ χ.completed z = 0 := by
  rw [completedDiskZeros, Finset.mem_filter, mem_criticalZerosUpTo]
  constructor
  · rintro ⟨⟨hz, _⟩, hn⟩
    exact ⟨hn, (χ.completed_zero_iff z).mpr hz⟩
  · rintro ⟨hn, hz⟩
    exact ⟨⟨(χ.completed_zero_iff z).mp hz, (abs_im_le_norm z).trans hn⟩, hn⟩
theorem completed_disk_quotient_exists (χ : PrimitiveComplexCharacter) (R : ℝ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, χ.completed z = finiteZeroPolynomial χ.completed (completedDiskZeros χ R) z * g z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (2 * R), g z ≠ 0) := by
  obtain ⟨g, hg, he, hne⟩ := remove_finite_analytic_zeros χ.completed χ.completed_analytic
    χ.completed_order_ne_top (completedDiskZeros χ R)
  refine ⟨g, hg, he, ?_⟩
  intro z hz
  by_cases hm : z ∈ completedDiskZeros χ R
  · exact hne z hm
  · intro hzero
    apply hm
    refine (mem_completedDiskZeros χ R z).mpr ⟨?_, ?_⟩
    · simpa using hz
    · rw [he, hzero, mul_zero]
theorem completedDiskZeros_mass_bound (χ : PrimitiveComplexCharacter) (R : ℝ) (hR : 0 ≤ R) :
    (∑ z ∈ completedDiskZeros χ R, (analyticOrderNatAt χ.completed z : ℝ)) ≤
      (32 / Real.log (14 / 13)) * (2 * R + 1) * Real.log ((χ.modulus : ℝ) * (2 * R + 2)) := by
  have he : ∀ z ∈ completedDiskZeros χ R,
      (analyticOrderNatAt χ.completed z : ℝ) = (characterZeroOrder χ z : ℝ) := by
    intro z hz
    have hr := ((χ.completed_zero_iff z).mp ((mem_completedDiskZeros χ R z).mp hz).2).1
    rw [characterZeroOrder_eq_nat]
    congr 1
    exact (congrArg ENat.toNat (χ.L_order_eq_completed z hr)).symm
  rw [Finset.sum_congr rfl he]
  apply χ.full_zero_sum_rate (2 * R) (by positivity)
  intro z hz
  obtain ⟨hn, hz0⟩ := (mem_completedDiskZeros χ R z).mp hz
  have hz' := (χ.completed_zero_iff z).mp hz0
  exact ⟨hz'.1, hz'.2.1, (abs_im_le_norm z).trans hn⟩
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedDiskZeros
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedFiniteLogDerivative
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators
noncomputable def completedZeroPartialFraction (χ : PrimitiveComplexCharacter) (R : ℝ) (s : ℂ) : ℂ :=
  ∑ z ∈ completedDiskZeros χ R, (analyticOrderNatAt χ.completed z : ℂ) / (s - z)
theorem completed_logDeriv_remove_finite (χ : PrimitiveComplexCharacter) (R : ℝ)
    (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, χ.completed z = finiteZeroPolynomial χ.completed (completedDiskZeros χ R) z * g z)
    (s : ℂ) (hs : χ.completed s ≠ 0) :
    logDeriv χ.completed s - completedZeroPartialFraction χ R s = logDeriv g s := by
  have hsS : s ∉ completedDiskZeros χ R := fun h => hs ((mem_completedDiskZeros χ R s).mp h).2
  have hgn : g s ≠ 0 := by
    intro h
    exact hs (by rw [he, h, mul_zero])
  have hfun : χ.completed = fun z => finiteZeroPolynomial χ.completed (completedDiskZeros χ R) z * g z := funext he
  have hsplit : logDeriv χ.completed s =
      logDeriv (finiteZeroPolynomial χ.completed (completedDiskZeros χ R)) s + logDeriv g s := by
    conv_lhs => rw [hfun]
    exact logDeriv_fun_mul s (finiteZeroPolynomial_ne_zero _ _ s hsS) hgn
      (finiteZeroPolynomial_analytic _ _ s).differentiableAt (hg s).differentiableAt
  rw [hsplit, finiteZeroPolynomial_logDeriv _ _ s hsS]
  simp [completedZeroPartialFraction]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedFiniteLogDerivative
section M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaFactorialGrowth
namespace OAI
namespace Ostmann
open Complex
theorem gamma_factorial_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (s : ℂ), (1 / 4 : ℝ) ≤ s.re → s.re ≤ (N : ℝ) + 2 →
      ‖Complex.Gamma s‖ ≤ C + ((N + 1).factorial : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := gamma_positive_strip_bound (1 / 4) 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro N s hs hs'
  by_cases hsmall : s.re ≤ 2
  · exact (hbound s hs hsmall).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · have hpos : 0 < s.re := by linarith
    have hm : Real.Gamma s.re ≤ Real.Gamma ((N : ℝ) + 2) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (by change 2 ≤ s.re; linarith)
        (by change 2 ≤ (N : ℝ) + 2; linarith [Nat.cast_nonneg (α := ℝ) N]) hs'
    have he : Real.Gamma ((N : ℝ) + 2) = ((N + 1).factorial : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        Real.Gamma_nat_eq_factorial (N + 1)
    calc
      _ ≤ Real.Gamma s.re := gamma_norm_le_real s hpos
      _ ≤ Real.Gamma ((N : ℝ) + 2) := hm
      _ = _ := he
      _ ≤ _ := le_add_of_nonneg_left hC.le
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaFactorialGrowth
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterGammaFactorialGrowth
namespace OAI
namespace Ostmann
open Complex
theorem gammaReal_factorial_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (s : ℂ), (1 / 2 : ℝ) ≤ s.re → s.re ≤ (N : ℝ) + 2 →
      ‖Complex.Gammaℝ s‖ ≤ C + ((N + 1).factorial : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := gamma_factorial_growth
  refine ⟨C, hC, ?_⟩
  intro N s hs hs'
  have hg := hbound N (s / 2) (by simp; linarith) (by simp; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hp : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
    simp
    linarith
  rw [Complex.Gammaℝ_def, norm_mul]
  exact (mul_le_mul hp hg (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
theorem characterGamma_factorial_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (N : ℕ) (s : ℂ),
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ (N : ℝ) + 1 →
      ‖DirichletCharacter.gammaFactor χ.character s‖ ≤ C + ((N + 1).factorial : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := gammaReal_factorial_growth
  refine ⟨C, hC, ?_⟩
  intro χ N s hs hs'
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact hbound N s hs (by linarith)
  · exact hbound N (s + 1) (by simp; linarith) (by simp; linarith)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterGammaFactorialGrowth
section M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedRightGrowth
namespace OAI
namespace Ostmann
open Complex
theorem PrimitiveComplexCharacter.completed_eq_L_mul_gamma
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 0 < s.re) :
    χ.completed s = χ.L s * DirichletCharacter.gammaFactor χ.character s := by
  have hgne : DirichletCharacter.gammaFactor χ.character s ≠ 0 := by
    intro h
    have hh := χ.gammaInverse_ne_zero s hs
    apply hh
    change (DirichletCharacter.gammaFactor χ.character s)⁻¹ = 0
    rw [h, inv_zero]
  have hL := congrFun χ.L_eq_completed_mul_all s
  change χ.L s = χ.completed s / DirichletCharacter.gammaFactor χ.character s at hL
  exact ((eq_div_iff hgne).mp hL).symm
theorem character_completed_right_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (N : ℕ) (s : ℂ),
      (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ (N : ℝ) + 1 →
      ‖χ.completed s‖ ≤ 2 * ((N : ℝ) + 1) * ((χ.modulus : ℝ) + 1) *
        (C + ((N + 1).factorial : ℝ)) := by
  obtain ⟨C, hC, hgamma⟩ := characterGamma_factorial_growth
  refine ⟨C, hC, ?_⟩
  intro χ N s hs hn
  have hspos : 0 < s.re := by linarith
  have hl : ‖χ.L s‖ ≤ 2 * ((N : ℝ) + 1) * ((χ.modulus : ℝ) + 1) := by
    apply (χ.L_norm_bound_positive s hspos).trans
    apply (div_le_iff₀ hspos).mpr
    have hb := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (χ.modulus : ℝ) + 1)
    have hc := mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ 2 * ((N : ℝ) + 1) * ((χ.modulus : ℝ) + 1))
    nlinarith
  have hg := hgamma χ N s hs ((le_abs_self s.re).trans ((abs_re_le_norm s).trans hn))
  rw [χ.completed_eq_L_mul_gamma s hspos, norm_mul]
  exact mul_le_mul hl hg (norm_nonneg _) (by positivity)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedRightGrowth
section M_OAI_NumberTheory_Ostmann_Characters_CharacterRootNumberBound
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators Classical
theorem PrimitiveComplexCharacter.rootNumber_norm_le (χ : PrimitiveComplexCharacter) :
    ‖@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character‖ ≤ χ.modulus := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hG : ‖gaussSum χ.character ZMod.stdAddChar‖ ≤ (χ.modulus : ℝ) := by
    unfold gaussSum
    calc
      _ ≤ ∑ x : ZMod χ.modulus, ‖χ.character x * ZMod.stdAddChar x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod χ.modulus, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by simp [ZMod.stdAddChar_apply, Circle.norm_coe]
        rw [norm_mul, hnorm, mul_one]
        exact χ.character.norm_le_one x
      _ = _ := by simp
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hp : 1 ≤ ‖(χ.modulus : ℂ) ^ (1 / 2 : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.one_le_rpow hq
    norm_num
  simp only [DirichletCharacter.rootNumber, norm_div, norm_pow, norm_I, one_pow, div_one]
  apply (div_le_iff₀ (by linarith : 0 < ‖(χ.modulus : ℂ) ^ (1 / 2 : ℂ)‖)).mpr
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterRootNumberBound
section M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedDiskGrowth
namespace OAI
namespace Ostmann
open Complex
theorem character_completed_disk_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (N : ℕ) (s : ℂ), ‖s‖ ≤ (N : ℝ) + 1 →
      ‖χ.completed s‖ ≤ 2 * ((N : ℝ) + 2) * ((χ.modulus : ℝ) + 1) *
        (χ.modulus : ℝ) ^ (N + 3) * (C + ((N + 2).factorial : ℝ)) := by
  obtain ⟨C, hC, hright⟩ := character_completed_right_growth
  refine ⟨C, hC, ?_⟩
  intro χ N s hs
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqpos : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hn : ‖s‖ ≤ ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  by_cases hr : 1 / 2 ≤ s.re
  · have hh := hright χ (N + 1) s hr hn
    push_cast at hh
    calc
      _ ≤ 2 * ((N : ℝ) + 2) * ((χ.modulus : ℝ) + 1) * (C + ((N + 2).factorial : ℝ)) := by
        simpa only [show N + 1 + 1 = N + 2 by omega,
          show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring] using hh
      _ ≤ _ := by
        have hp : 1 ≤ (χ.modulus : ℝ) ^ (N + 3) := one_le_pow₀ hq
        nlinarith [mul_le_mul_of_nonneg_left hp (by positivity :
          0 ≤ 2 * ((N : ℝ) + 2) * ((χ.modulus : ℝ) + 1) * (C + ((N + 2).factorial : ℝ)))]
  · let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    have hns : ‖1 - s‖ ≤ ((N + 1 : ℕ) : ℝ) + 1 := by
      have hh := norm_sub_le (1 : ℂ) s
      norm_num at hh
      push_cast
      linarith
    have hw := hright χ.inverse (N + 1) (1 - s) (by simp; linarith) hns
    simp only [PrimitiveComplexCharacter.inverse_modulus, Nat.cast_add, Nat.cast_one] at hw
    have hp : ‖(χ.modulus : ℂ) ^ (1 / 2 - s)‖ ≤ (χ.modulus : ℝ) ^ (N + 2) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
      calc
        _ ≤ (χ.modulus : ℝ) ^ ((N + 2 : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hq
          have hh := abs_re_le_norm s
          simp only [sub_re, div_ofNat_re, one_re]
          push_cast
          linarith [(abs_le.mp (hh.trans hs)).1]
        _ = _ := Real.rpow_natCast _ _
    have hf := χ.primitive.completedLFunction_one_sub (1 - s)
    rw [show (1 : ℂ) - (1 - s) = s by ring,
      show (1 : ℂ) - s - 1 / 2 = 1 / 2 - s by ring] at hf
    change χ.completed s = (χ.modulus : ℂ) ^ (1 / 2 - s) *
      DirichletCharacter.rootNumber χ.character * χ.inverse.completed (1 - s) at hf
    rw [hf, norm_mul, norm_mul]
    calc
      _ ≤ (χ.modulus : ℝ) ^ (N + 2) * (χ.modulus : ℝ) *
          (2 * ((N : ℝ) + 1 + 1) * ((χ.modulus : ℝ) + 1) *
            (C + ((N + 1 + 1).factorial : ℝ))) := by
        exact mul_le_mul (mul_le_mul hp χ.rootNumber_norm_le (norm_nonneg _) (by positivity))
          hw (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show N + 1 + 1 = N + 2 by omega,
          show N + 3 = (N + 2) + 1 by omega, pow_succ]
        ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedDiskGrowth
section M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedLogGrowth
namespace OAI
namespace Ostmann
open Complex
theorem character_completed_log_growth (χ : PrimitiveComplexCharacter) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (s : ℂ), ‖s‖ ≤ (N : ℝ) + 1 →
      Real.log ‖χ.completed s‖ ≤
        A * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) := by
  obtain ⟨C, hC, hbound⟩ := character_completed_disk_growth
  let B := 2 * ((χ.modulus : ℝ) + 1) * (C + 1)
  let A := |Real.log B| + Real.log (χ.modulus : ℝ) + 1
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqpos : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hlogq : 0 ≤ Real.log (χ.modulus : ℝ) := Real.log_nonneg hq
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro N s hs
  have hN : 1 ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow : 1 ≤ ((N : ℝ) + 2) ^ (N + 2) := one_le_pow₀ hN
  have hfac : ((N + 2).factorial : ℝ) ≤ ((N : ℝ) + 2) ^ (N + 2) := by
    exact_mod_cast Nat.factorial_le_pow (N + 2)
  have hcf : C + ((N + 2).factorial : ℝ) ≤ (C + 1) * ((N : ℝ) + 2) ^ (N + 2) := by
    nlinarith
  have hnorm : ‖χ.completed s‖ ≤ B * (χ.modulus : ℝ) ^ (N + 3) * ((N : ℝ) + 2) ^ (N + 3) := by
    apply (hbound χ N s hs).trans
    apply (mul_le_mul_of_nonneg_left hcf (by positivity)).trans_eq
    dsimp [B]
    rw [show N + 3 = (N + 2) + 1 by omega, pow_succ]
    ring
  have hlogN : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  by_cases hzero : χ.completed s = 0
  · rw [hzero, norm_zero, Real.log_zero]
    positivity
  · have hl := Real.log_le_log (norm_pos_iff.mpr hzero) hnorm
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    have hn : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hb : Real.log B ≤ |Real.log B| * ((N : ℝ) + 3) := by
      apply (le_abs_self _).trans
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have hpos : 0 ≤ (|Real.log B| + Real.log (χ.modulus : ℝ)) *
        ((N : ℝ) + 3) * Real.log ((N : ℝ) + 3) := by positivity
    dsimp [A]
    push_cast at hl
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (N : ℝ) + 3)]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedLogGrowth
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedDiskGrowthRate
namespace OAI
namespace Ostmann
private theorem affine_log_growth_bound (a b x : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : 1 ≤ x) (hxab : x ≤ a * b) :
    x * (1 + Real.log x) ≤ a * (1 + Real.log a) * b * (1 + Real.log b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hla := Real.log_nonneg ha
  have hlb := Real.log_nonneg hb
  have hlx := Real.log_nonneg hx
  have hl := Real.log_le_log hx0 hxab
  rw [Real.log_mul ha0.ne' hb0.ne'] at hl
  calc
    _ ≤ (a * b) * (1 + Real.log a + Real.log b) :=
      mul_le_mul hxab (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha0.le hb0.le) hla) hlb]
theorem completed_circle_log_growth (χ : PrimitiveComplexCharacter) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 3 * ((n : ℝ) + 1) →
      Real.log ‖χ.completed z‖ ≤ C * ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9)) := by
  obtain ⟨A, hA, hg⟩ := character_completed_log_growth χ
  refine ⟨A * (3 * (1 + Real.log 3)), by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)], ?_⟩
  intro n z hz
  have hb : 1 ≤ (n : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh := hg (3 * n + 3) z (by push_cast; linarith)
  have hx : 1 ≤ ((3 * n + 3 : ℕ) : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) (3 * n + 3)]
  have hxab : ((3 * n + 3 : ℕ) : ℝ) + 3 ≤ 3 * ((n : ℝ) + 9) := by push_cast; linarith
  have hh' := mul_le_mul_of_nonneg_left
    (affine_log_growth_bound 3 ((n : ℝ) + 9) _ (by norm_num) hb hx hxab) hA.le
  exact hh.trans (by convert hh' using 1 <;> ring)
theorem completed_disk_mass_log_growth (χ : PrimitiveComplexCharacter) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑ z ∈ completedDiskZeros χ ((n : ℝ) + 1), (analyticOrderNatAt χ.completed z : ℝ)) ≤
        C * ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9)) := by
  let K : ℝ := 32 / Real.log (14 / 13)
  let a : ℝ := 2 * χ.modulus
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hK : 0 < K := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hla := Real.log_nonneg ha
  refine ⟨K * a * (1 + Real.log a), by positivity, ?_⟩
  intro n
  let x : ℝ := χ.modulus * (2 * ((n : ℝ) + 1) + 2)
  have hx : 1 ≤ x := by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hxlog := Real.log_nonneg hx
  have hb : 1 ≤ (n : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hxab : x ≤ a * ((n : ℝ) + 9) := by
    dsimp [x, a]
    nlinarith
  have h0 : 0 ≤ 2 * ((n : ℝ) + 1) + 1 := by positivity
  have h1 : 2 * ((n : ℝ) + 1) + 1 ≤ x := by dsimp [x]; nlinarith
  have hm := completedDiskZeros_mass_bound χ ((n : ℝ) + 1) (by positivity)
  change _ ≤ K * (2 * ((n : ℝ) + 1) + 1) * Real.log x at hm
  have hp : K * (2 * ((n : ℝ) + 1) + 1) * Real.log x ≤ K * (x * (1 + Real.log x)) := by
    nlinarith [mul_le_mul h1 (show Real.log x ≤ 1 + Real.log x by linarith)
      hxlog (by linarith : 0 ≤ x)]
  have hh := mul_le_mul_of_nonneg_left
    (affine_log_growth_bound a ((n : ℝ) + 9) x ha hb hx hxab) hK.le
  exact hm.trans (hp.trans (by convert hh using 1; ring))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedDiskGrowthRate
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeSecondBound
namespace OAI
namespace Ostmann
open Complex Filter Metric Set
open scoped Topology
theorem deriv_logDeriv_norm_le_of_disk (g : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A) :
    ‖deriv (logDeriv g) 0‖ ≤ 16 * A / R ^ 2 := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g R hR hg hne
  have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 R) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self hR)) (heF z hz)]
    exact hlog z hz
  have hhalf : 0 < R / 2 := by positivity
  have hsmall (z : ℂ) (hz : z ∈ closedBall 0 (R / 2)) : z ∈ ball 0 R :=
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
  have hdc : DiffContOnCl ℂ F (ball 0 (R / 2)) := by
    refine ⟨hd.mono (ball_subset_ball (by linarith)), ?_⟩
    rw [closure_ball 0 hhalf.ne']
    exact fun z hz => (hF z (hsmall z hz)).continuousAt.continuousWithinAt
  have hb : ∀ z ∈ sphere 0 (R / 2), ‖F z‖ ≤ 2 * A := by
    intro z hz
    have hn : ‖z‖ = R / 2 := by simpa using hz
    have hh := Complex.borelCaratheodory_zero hA hd hreal hR
      (hsmall z (sphere_subset_closedBall hz)) hF0
    rw [hn] at hh
    convert hh using 1 <;> try with_reducible_and_instances rfl
    field_simp
    ring
  have he : deriv F =ᶠ[𝓝 (0 : ℂ)] logDeriv g := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
    exact (hF z hz).deriv
  have he' : iteratedDeriv 2 F 0 = deriv (logDeriv g) 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using he.deriv_eq
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hhalf hdc hb
  rw [he'] at hh
  convert hh using 1 <;> try with_reducible_and_instances rfl
  norm_num
  field_simp
  ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeSecondBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeInnerSecondBound
namespace OAI
namespace Ostmann
open Complex Filter Metric Set
open scoped Topology
theorem deriv_logDeriv_norm_le_inner_disk (g : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ R / 4) :
    ‖deriv (logDeriv g) w‖ ≤ 64 * A / R ^ 2 := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g R hR hg hne
  have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 R) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self hR)) (heF z hz)]
    exact hlog z hz
  have hquarter : 0 < R / 4 := by positivity
  have hsmall (z : ℂ) (hz : z ∈ closedBall w (R / 4)) : ‖z‖ ≤ R / 2 := by
    have hz' : ‖z - w‖ ≤ R / 4 := mem_closedBall_iff_norm.mp hz
    have ht := norm_add_le (z - w) w
    rw [sub_add_cancel] at ht
    linarith
  have hin (z : ℂ) (hz : z ∈ closedBall w (R / 4)) : z ∈ ball 0 R := by
    simpa only [mem_ball, dist_zero_right] using (hsmall z hz).trans_lt (by linarith : R / 2 < R)
  have hdc : DiffContOnCl ℂ F (ball w (R / 4)) := by
    refine ⟨fun z hz => (hF z (hin z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball w hquarter.ne']
    exact fun z hz => (hF z (hin z hz)).continuousAt.continuousWithinAt
  have hb : ∀ z ∈ sphere w (R / 4), ‖F z‖ ≤ 2 * A := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    have hn := hsmall z hz'
    have hh := Complex.borelCaratheodory_zero hA hd hreal hR (hin z hz') hF0
    apply hh.trans
    have hden : 0 < R - ‖z‖ := by linarith
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hwball : w ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using hw.trans_lt (by linarith : R / 4 < R)
  have he : deriv F =ᶠ[𝓝 w] logDeriv g := by
    filter_upwards [isOpen_ball.mem_nhds hwball] with z hz
    exact (hF z hz).deriv
  have he' : iteratedDeriv 2 F w = deriv (logDeriv g) w := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using he.deriv_eq
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hquarter hdc hb
  rw [he'] at hh
  convert hh using 1 <;> try with_reducible_and_instances rfl
  norm_num
  field_simp
  ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeInnerSecondBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeDiskOscillation
namespace OAI
namespace Ostmann
open Complex Metric Set
theorem logDeriv_disk_oscillation (g : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (x y : ℂ) (hx : ‖x‖ ≤ R / 4) (hy : ‖y‖ ≤ R / 4) :
    ‖logDeriv g y - logDeriv g x‖ ≤ (64 * A / R ^ 2) * ‖y - x‖ := by
  have hin (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R / 4)) : z ∈ ball 0 R := by
    have hz' : ‖z‖ ≤ R / 4 := by simpa using hz
    simpa only [mem_ball, dist_zero_right] using hz'.trans_lt (by linarith : R / 4 < R)
  have hd (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R / 4)) :
      DifferentiableAt ℂ (logDeriv g) z :=
    ((hg z (hin z hz)).deriv.div (hg z (hin z hz)) (hne z (hin z hz))).differentiableAt
  apply (convex_closedBall (0 : ℂ) (R / 4)).norm_image_sub_le_of_norm_deriv_le hd
  · intro z hz
    exact deriv_logDeriv_norm_le_inner_disk g R A hR hA hg hne hlog z (by simpa using hz)
  · simpa using hx
  · simpa using hy
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeDiskOscillation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedQuotientGrowth
namespace OAI
namespace Ostmann
open Complex Metric Set
open scoped BigOperators
theorem completed_quotient_log_growth (χ : PrimitiveComplexCharacter) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ g : ℂ → ℂ,
      (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, χ.completed z =
        finiteZeroPolynomial χ.completed (completedDiskZeros χ ((n : ℝ) + 1)) z * g z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (2 * ((n : ℝ) + 1)), g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * ((n : ℝ) + 1)),
        Real.log ‖g z‖ - Real.log ‖g 0‖ ≤
          C * ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9)) +
            |Real.log ‖χ.completed 0‖| + 1) := by
  obtain ⟨U, hU, hf⟩ := completed_circle_log_growth χ
  obtain ⟨V, hV, hmass⟩ := completed_disk_mass_log_growth χ
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨U + V * Real.log 2 + 1, by positivity, ?_⟩
  intro n
  let R : ℝ := (n : ℝ) + 1
  let B : ℝ := ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9))
  let M : ℝ := Real.exp (U * B)
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by
    have hh : 0 ≤ Real.log ((n : ℝ) + 9) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [B]
    positivity
  have hM : 0 < M := Real.exp_pos _
  have hf0 : χ.completed 0 ≠ 0 := χ.completed_ne_zero_left 0 (by simp)
  obtain ⟨g, hg, he, hne⟩ := completed_disk_quotient_exists χ R
  refine ⟨g, hg, he, hne, ?_⟩
  intro z hz
  have hfM : ∀ w ∈ sphere (0 : ℂ) (3 * R), ‖χ.completed w‖ ≤ M := by
    intro w hw
    have hwn : ‖w‖ = 3 * R := by simpa using hw
    have hh := hf n w (by change ‖w‖ ≤ 3 * R; exact hwn.le)
    apply (Real.le_exp_log ‖χ.completed w‖).trans
    apply Real.exp_le_exp.mpr
    simpa only [B, mul_assoc] using hh
  have hb := finite_zero_quotient_normalized_log χ.completed g (completedDiskZeros χ R)
    R M hR hM hf0 (fun w hw => ((mem_completedDiskZeros χ R w).mp hw).1) hg he
    hfM z (ball_subset_closedBall hz) (hne z (ball_subset_closedBall hz))
  have hm := mul_le_mul_of_nonneg_right (hmass n) hl2
  dsimp only [M] at hb
  rw [Real.log_exp] at hb
  dsimp only [R, B] at hb
  nlinarith [neg_le_abs (Real.log ‖χ.completed 0‖)]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedQuotientGrowth
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LogarithmicDiskRate
namespace OAI
namespace Ostmann
open Filter
open scoped Topology
theorem logarithmic_disk_rate (A b D : ℝ) (hb : 1 ≤ b) :
    Tendsto (fun n : ℕ =>
      (A * ((n : ℝ) + b) * (1 + Real.log ((n : ℝ) + b)) + D) / ((n : ℝ) + 1) ^ 2)
      atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => (b - 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hy
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + b) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hh := hc.const_add 1
    convert hh using 1 <;> try with_reducible_and_instances rfl
    · funext n
      field_simp
      ring
    · simp
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + b) / ((n : ℝ) + b)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hx
  have hlog' : Tendsto (fun n : ℕ => (1 + Real.log ((n : ℝ) + b)) / ((n : ℝ) + b)) atTop (𝓝 0) := by
    simpa only [zero_add, add_div] using (tendsto_const_nhds.div_atTop hx).add hlog
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hy
  have hd : Tendsto (fun n : ℕ => D / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hh := ((hr.pow 2).const_mul A).mul hlog' |>.add hd
  simp only [one_pow, mul_one, mul_zero, zero_add] at hh
  convert hh using 1 <;> try with_reducible_and_instances rfl
  funext n
  have hxn : (n : ℝ) + b ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hyn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hxn, hyn]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LogarithmicDiskRate
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedPartialFractionLimit
namespace OAI
namespace Ostmann
open Complex Filter Metric Set
open scoped Topology
theorem completed_partial_fraction_difference_tendsto (χ : PrimitiveComplexCharacter)
    (x y : ℂ) (hx : χ.completed x ≠ 0) (hy : χ.completed y ≠ 0) :
    Tendsto (fun n : ℕ => completedZeroPartialFraction χ ((n : ℝ) + 1) y -
      completedZeroPartialFraction χ ((n : ℝ) + 1) x) atTop
      (𝓝 (logDeriv χ.completed y - logDeriv χ.completed x)) := by
  obtain ⟨C, hC, hgrowth⟩ := completed_quotient_log_growth χ
  let D : ℝ := |Real.log ‖χ.completed 0‖| + 1
  let A : ℕ → ℝ := fun n => C * ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9)) + D
  have hA (n : ℕ) : 0 < A n := by
    have hl : 0 ≤ Real.log ((n : ℝ) + 9) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [A, D]
    positivity
  have hlim : Tendsto (fun n : ℕ =>
      (64 * A n / (2 * ((n : ℝ) + 1)) ^ 2) * ‖y - x‖) atTop (𝓝 0) := by
    have hh := (logarithmic_disk_rate C 9 D (by norm_num)).const_mul (16 * ‖y - x‖)
    simp only [mul_zero] at hh
    convert hh using 1 <;> try with_reducible_and_instances rfl
    funext n
    dsimp [A]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (‖x‖ + ‖y‖) + 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [hlarge] with n hn
  obtain ⟨g, hg, he, hne, hl⟩ := hgrowth n
  have hxsize : ‖x‖ ≤ (2 * ((n : ℝ) + 1)) / 4 := by linarith [norm_nonneg y]
  have hysize : ‖y‖ ≤ (2 * ((n : ℝ) + 1)) / 4 := by linarith [norm_nonneg x]
  have hh := logDeriv_disk_oscillation g (2 * ((n : ℝ) + 1)) (A n)
    (by positivity) (hA n) (fun z _ => hg z)
    (fun z hz => hne z (ball_subset_closedBall hz))
    (by simpa only [A, D, add_assoc] using hl) x y hxsize hysize
  have hx' := completed_logDeriv_remove_finite χ ((n : ℝ) + 1) g hg he x hx
  have hy' := completed_logDeriv_remove_finite χ ((n : ℝ) + 1) g hg he y hy
  have herr : (completedZeroPartialFraction χ ((n : ℝ) + 1) y -
      completedZeroPartialFraction χ ((n : ℝ) + 1) x) -
      (logDeriv χ.completed y - logDeriv χ.completed x) =
        -(logDeriv g y - logDeriv g x) := by
    rw [← hx', ← hy']
    ring
  rw [herr, norm_neg]
  exact hh
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedPartialFractionLimit
section M_OAI_NumberTheory_Ostmann_Characters_CharacterDiskIndices
namespace OAI
namespace Ostmann
open Filter
open scoped Topology BigOperators Classical
noncomputable def ComplexZeroEnumeration.diskIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (R : ℝ) : Finset ℕ :=
  (Z.heightIndices (2 * R)).filter (fun i => ‖Z.zeros i‖ ≤ 2 * R)
@[simp] theorem ComplexZeroEnumeration.mem_diskIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (R : ℝ) (i : ℕ) :
    i ∈ Z.diskIndices R ↔ ‖Z.zeros i‖ ≤ 2 * R := by
  simp only [ComplexZeroEnumeration.diskIndices, Finset.mem_filter, Z.mem_heightIndices]
  exact and_iff_right_of_imp (fun h => (Complex.abs_im_le_norm _).trans h)
theorem ComplexZeroEnumeration.tendsto_diskIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) : Tendsto Z.diskIndices atTop atTop := by
  apply tendsto_atTop.2
  intro S
  have hh : ∀ᶠ R : ℝ in atTop, ∀ i ∈ S, ‖Z.zeros i‖ ≤ R :=
    (Filter.eventually_all_finset S).mpr (fun i _ => eventually_ge_atTop _)
  filter_upwards [hh, eventually_ge_atTop 0] with R hR hR0
  intro i hi
  exact (Z.mem_diskIndices R i).mpr (by linarith [hR i hi])
theorem characterZeroEnumeration_disk_sum (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (R : ℝ) (W : ℂ → ℂ) :
    (∑ z ∈ completedDiskZeros χ R, (analyticOrderNatAt χ.completed z : ℂ) * W z) =
      ∑ i ∈ (characterZeroEnumeration χ e).diskIndices R,
        W ((characterZeroEnumeration χ e).zeros i) := by
  let Z := characterZeroEnumeration χ e
  have ho (z : ℂ) (hz : z ∈ criticalZerosUpTo χ (2 * R)) :
      analyticOrderNatAt χ.completed z = analyticOrderNatAt χ.L z :=
    (congrArg ENat.toNat (χ.L_order_eq_completed z (mem_criticalZerosUpTo.mp hz).1.1)).symm
  unfold completedDiskZeros ComplexZeroEnumeration.diskIndices
  rw [Finset.sum_filter, Finset.sum_filter]
  calc
    _ = ∑ z ∈ criticalZerosUpTo χ (2 * R),
        (analyticOrderNatAt χ.L z : ℂ) * (if ‖z‖ ≤ 2 * R then W z else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [ho z hz]
      split_ifs <;> simp
    _ = _ := characterZeroEnumeration_height_sum χ e (2 * R) _
theorem completedZeroPartialFraction_index_sum (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (R : ℝ) (s : ℂ) :
    completedZeroPartialFraction χ R s =
      ∑ i ∈ (characterZeroEnumeration χ e).diskIndices R,
        (s - (characterZeroEnumeration χ e).zeros i)⁻¹ := by
  simpa only [completedZeroPartialFraction, div_eq_mul_inv] using
    characterZeroEnumeration_disk_sum χ e R (fun z => (s - z)⁻¹)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterDiskIndices
section M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedFiniteFactors
namespace OAI
namespace Ostmann
open Set
open scoped Classical
theorem character_completed_finite_factors (χ : PrimitiveComplexCharacter)
    (hfinite : (complexCharacterZeros χ).Finite) :
    ∃ g : ℂ → ℂ, (∀ s, AnalyticAt ℂ g s) ∧ (∀ s, g s ≠ 0) ∧
      ∀ s, χ.completed s = finiteZeroPolynomial χ.completed hfinite.toFinset s * g s := by
  obtain ⟨g, hg, he, hgne⟩ := remove_finite_analytic_zeros χ.completed
    χ.completed_analytic χ.completed_order_ne_top hfinite.toFinset
  refine ⟨g, hg, ?_, he⟩
  intro s
  by_cases hs : s ∈ hfinite.toFinset
  · exact hgne s hs
  · intro hzero
    have hc : χ.completed s = 0 := by rw [he, hzero, mul_zero]
    exact hs (hfinite.mem_toFinset.mpr ((χ.completed_zero_iff s).mp hc))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedFiniteFactors
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroQuotientGrowth
namespace OAI
namespace Ostmann
open Complex Metric Set
open scoped BigOperators
theorem finite_zero_quotient_log_growth (f g : ℂ → ℂ) (S : Finset ℂ) (R : ℕ)
    (hS : ∀ z ∈ S, ‖z‖ ≤ (R : ℝ)) (A : ℝ) (_hA : 0 < A)
    (hg : ∀ z, AnalyticAt ℂ g z) (hne : ∀ z, g z ≠ 0)
    (he : ∀ z, f z = finiteZeroPolynomial f S z * g z)
    (hf : ∀ (N : ℕ) (z : ℂ), ‖z‖ ≤ (N : ℝ) + 1 →
      Real.log ‖f z‖ ≤ A * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3))) :
    ∀ (N : ℕ) (z : ℂ), ‖z‖ ≤ (N : ℝ) + 1 →
      Real.log ‖g z‖ ≤ A * ((N : ℝ) + R + 4) * (1 + Real.log ((N : ℝ) + R + 4)) := by
  intro N z hz
  let r : ℝ := (N : ℝ) + R + 2
  let B : ℝ := A * ((N : ℝ) + R + 4) * (1 + Real.log ((N : ℝ) + R + 4))
  have hr : 0 < r := by dsimp [r]; positivity
  have hbd : ∀ w ∈ sphere (0 : ℂ) r, ‖g w‖ ≤ Real.exp B := by
    intro w hw
    have hnw : ‖w‖ = r := by simpa using hw
    have hdist (u : ℂ) (hu : u ∈ S) : 1 ≤ ‖w - u‖ := by
      have hh := norm_le_norm_sub_add w u
      have hsu := hS u hu
      dsimp [r] at hnw
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hp : 1 ≤ ‖finiteZeroPolynomial f S w‖ := by
      rw [finiteZeroPolynomial, norm_prod]
      apply Finset.one_le_prod₀
      intro u hu
      rw [norm_pow]
      exact one_le_pow₀ (hdist u hu)
    have hfn : 0 < ‖f w‖ := by
      rw [he w, norm_mul]
      exact mul_pos (by linarith) (norm_pos_iff.mpr (hne w))
    have hlog := hf (N + R + 1) w (by push_cast; dsimp [r] at hnw; linarith)
    have hlog' : Real.log ‖f w‖ ≤ B := by
      simpa only [Nat.cast_add, Nat.cast_one, B,
        show (N : ℝ) + R + 1 + 3 = (N : ℝ) + R + 4 by ring] using hlog
    calc
      _ ≤ ‖finiteZeroPolynomial f S w‖ * ‖g w‖ := le_mul_of_one_le_left (norm_nonneg _) hp
      _ = ‖f w‖ := by rw [he w, norm_mul]
      _ ≤ Real.exp B := by simpa only [Real.exp_log hfn] using Real.exp_le_exp.mpr hlog'
  have hn : ‖g z‖ ≤ Real.exp B := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
    · exact DiffContOnCl.mk_ball (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
        (fun w _ => (hg w).continuousAt.continuousWithinAt)
    · rwa [frontier_ball 0 hr.ne']
    · rw [closure_ball 0 hr.ne', mem_closedBall, dist_zero_right]
      dsimp [r]
      linarith [Nat.cast_nonneg (α := ℝ) R]
  have hh := Real.log_le_log (norm_pos_iff.mpr (hne z)) hn
  simpa only [Real.log_exp] using hh
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroQuotientGrowth
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeVanishing
namespace OAI
namespace Ostmann
open Complex Filter Metric
open scoped Topology
theorem deriv_logDeriv_eq_zero_of_disk_bounds (g : ℂ → ℂ)
    (hg : ∀ z, AnalyticAt ℂ g z) (hne : ∀ z, g z ≠ 0)
    (R A : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hA : ∀ n, 0 < A n)
    (hlog : ∀ n z, z ∈ ball 0 (R n) →
      Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A n)
    (hsmall : Tendsto (fun n => A n / (R n) ^ 2) atTop (𝓝 0)) :
    deriv (logDeriv g) 0 = 0 := by
  have hb (n : ℕ) : ‖deriv (logDeriv g) 0‖ ≤ 16 * (A n / (R n) ^ 2) := by
    simpa only [mul_div_assoc] using deriv_logDeriv_norm_le_of_disk g (R n) (A n)
      (hR n) (hA n) (fun z _ => hg z) (fun z _ => hne z) (hlog n)
  have ht : Tendsto (fun n => 16 * (A n / (R n) ^ 2)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul 16
  have hh : ‖deriv (logDeriv g) 0‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hb)
  exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LogDerivativeVanishing
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroLogDerivative
namespace OAI
namespace Ostmann
open Complex Filter Metric Set
open scoped Topology BigOperators
theorem finite_zero_quotient_logDeriv_constant (f g : ℂ → ℂ) (S : Finset ℂ)
    (hg : ∀ z, AnalyticAt ℂ g z) (hne : ∀ z, g z ≠ 0)
    (he : ∀ z, f z = finiteZeroPolynomial f S z * g z)
    (A : ℝ) (hA : 0 < A)
    (hf : ∀ (N : ℕ) (z : ℂ), ‖z‖ ≤ (N : ℝ) + 1 →
      Real.log ‖f z‖ ≤ A * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3))) :
    ∃ c : ℂ, ∀ z, logDeriv g z = c := by
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ z ∈ S, ‖z‖)
  have hS : ∀ z ∈ S, ‖z‖ ≤ (R : ℝ) := by
    intro z hz
    exact (Finset.single_le_sum (fun w _ => norm_nonneg w) hz).trans hR.le
  have hgrowth := finite_zero_quotient_log_growth f g S R hS A hA hg hne he hf
  have hderiv : ∀ w, deriv (logDeriv g) w = 0 := by
    intro w
    obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
    let b : ℝ := (m : ℝ) + R + 4
    let D : ℝ := |Real.log ‖g w‖| + 1
    let B : ℕ → ℝ := fun n => A * ((n : ℝ) + b) * (1 + Real.log ((n : ℝ) + b)) + D
    have hb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) R]
    have hB (n : ℕ) : 0 < B n := by
      have hl : 0 ≤ Real.log ((n : ℝ) + b) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [B, D]
      positivity
    have hlocal : ∀ (n : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) ((n : ℝ) + 1) →
        Real.log ‖g (z + w)‖ - Real.log ‖g (0 + w)‖ ≤ B n := by
      intro n z hz
      have hzn : ‖z‖ < (n : ℝ) + 1 := by simpa only [mem_ball, dist_zero_right] using hz
      have hzw : ‖z + w‖ ≤ ((n + m : ℕ) : ℝ) + 1 := by
        have hh := norm_add_le z w
        push_cast
        linarith
      have hh := hgrowth (n + m) (z + w) hzw
      simp only [Nat.cast_add] at hh
      dsimp [B, b, D]
      simp only [zero_add]
      simp only [add_assoc] at hh ⊢
      linarith [neg_le_abs (Real.log ‖g w‖)]
    have hh := deriv_logDeriv_eq_zero_of_disk_bounds (fun z => g (z + w))
      (fun z => (hg (z + w)).comp (f := fun u : ℂ => u + w) (x := z) (by fun_prop))
      (fun z => hne (z + w)) (fun n => (n : ℝ) + 1) B (fun _ => by positivity) hB hlocal
      (logarithmic_disk_rate A b D hb)
    have hshift : logDeriv (fun z => g (z + w)) = fun z => logDeriv g (z + w) := by
      funext z
      have hc := logDeriv_comp (f := g) (g := fun u : ℂ => u + w) (x := z)
        (hg (z + w)).differentiableAt (differentiableAt_id.add_const w)
      simpa [Function.comp_def] using hc
    rw [hshift, deriv_comp_add_const, zero_add] at hh
    exact hh
  have hd : Differentiable ℂ (logDeriv g) := fun z =>
    ((hg z).deriv.div (hg z) (hne z)).differentiableAt
  refine ⟨logDeriv g 0, fun z => ?_⟩
  exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    hd.differentiableOn (fun w _ => hderiv w) (mem_univ z) (mem_univ 0)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteZeroLogDerivative
section M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedFiniteBound
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators Classical
theorem completed_logDeriv_bounded_of_finite_zeros (χ : PrimitiveComplexCharacter)
    (hfinite : (complexCharacterZeros χ).Finite) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ s : ℂ, R ≤ s.re →
      ‖logDeriv χ.completed s‖ ≤ C := by
  obtain ⟨g, hg, hgne, he⟩ := character_completed_finite_factors χ hfinite
  obtain ⟨A, hA, hgrowth⟩ := character_completed_log_growth χ
  let S := hfinite.toFinset
  obtain ⟨c, hc⟩ := finite_zero_quotient_logDeriv_constant χ.completed g S hg hgne he A hA hgrowth
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ z ∈ S, ‖z‖)
  let D : ℝ := ∑ z ∈ S, (analyticOrderNatAt χ.completed z : ℝ)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨(R : ℝ) + 1, ‖c‖ + D + 1, by positivity, by positivity, ?_⟩
  intro s hs
  have hdist (z : ℂ) (hz : z ∈ S) : 1 ≤ ‖s - z‖ := by
    have hzR : ‖z‖ ≤ (R : ℝ) :=
      (Finset.single_le_sum (fun w _ => norm_nonneg w) hz).trans hR.le
    have ha := abs_re_le_norm (s - z)
    have hb := (le_abs_self z.re).trans (abs_re_le_norm z)
    have hh := le_abs_self ((s - z).re)
    simp only [sub_re] at ha hh
    linarith
  have hsnot : s ∉ S := by
    intro hz
    have hh := hdist s hz
    simp only [sub_self, norm_zero] at hh
    linarith
  have hsum : ‖∑ z ∈ S, (analyticOrderNatAt χ.completed z : ℂ) / (s - z)‖ ≤ D := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro z hz
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (Nat.cast_nonneg _) (hdist z hz)
  have hfun : χ.completed = fun z => finiteZeroPolynomial χ.completed S z * g z := funext he
  have hsplit : logDeriv χ.completed s = logDeriv (finiteZeroPolynomial χ.completed S) s + logDeriv g s := by
    conv_lhs => rw [hfun]
    exact logDeriv_fun_mul s (finiteZeroPolynomial_ne_zero χ.completed S s hsnot) (hgne s)
      (finiteZeroPolynomial_analytic χ.completed S s).differentiableAt (hg s).differentiableAt
  rw [hsplit, hc s, finiteZeroPolynomial_logDeriv χ.completed S s hsnot]
  exact (norm_add_le _ _).trans (by linarith)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedFiniteBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaLogDerivativeGrowth
namespace OAI
namespace Ostmann
open Complex Filter
open scoped Topology
theorem gamma_logDeriv_nat (n : ℕ) :
    logDeriv Complex.Gamma ((n : ℂ) + 1) =
      (-Real.eulerMascheroniConstant + (harmonic n : ℝ) : ℂ) := by
  rw [logDeriv_apply, Complex.deriv_Gamma_nat, Complex.Gamma_nat_eq_factorial]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_div_cancel_left₀ _ hn]
  push_cast
  rfl
theorem gamma_logDeriv_nat_re_tendsto :
    Tendsto (fun n : ℕ => (logDeriv Complex.Gamma ((n : ℂ) + 1)).re) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have h1 := Real.tendsto_harmonic_sub_log.eventually
    (lt_mem_nhds (show Real.eulerMascheroniConstant - 1 < Real.eulerMascheroniConstant by linarith))
  have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (b + 1)
  filter_upwards [h1, h2] with n hn hn'
  simp only [Function.comp_apply] at hn'
  rw [gamma_logDeriv_nat]
  simp only [add_re, neg_re, ofReal_re]
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaLogDerivativeGrowth
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterGammaGrowthSequence
namespace OAI
namespace Ostmann
open Complex Filter
open scoped Topology Classical
noncomputable def characterGammaSample (χ : PrimitiveComplexCharacter) (n : ℕ) : ℂ :=
  if χ.character.Even then 2 * ((n : ℂ) + 1) else 2 * (n : ℂ) + 1
theorem characterGammaSample_re_lower (χ : PrimitiveComplexCharacter) (n : ℕ) :
    2 * (n : ℝ) + 1 ≤ (characterGammaSample χ n).re := by
  unfold characterGammaSample
  split_ifs <;> simp
  linarith
theorem gammaReal_logDeriv_double_nat (n : ℕ) :
    logDeriv Complex.Gammaℝ (2 * ((n : ℂ) + 1)) =
      ((-Real.eulerMascheroniConstant + (harmonic n : ℝ) - Real.log Real.pi) / 2 : ℝ) := by
  have harg : 2 * ((n : ℂ) + 1) / 2 = (n : ℂ) + 1 := by ring
  have hn : ∀ k : ℕ, (n : ℂ) + 1 ≠ -(k : ℂ) := by
    intro k hk
    have hh := congrArg Complex.re hk
    simp only [add_re, natCast_re, one_re, neg_re] at hh
    have := Nat.cast_nonneg (α := ℝ) n
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  rw [gammaReal_logDeriv _ (by rwa [harg]), harg, Complex.digamma_def,
    gamma_logDeriv_nat, ← Complex.ofReal_log Real.pi_pos.le]
  push_cast
  rfl
theorem characterGamma_logDeriv_sample (χ : PrimitiveComplexCharacter) (n : ℕ) :
    logDeriv (DirichletCharacter.gammaFactor χ.character) (characterGammaSample χ n) =
      ((-Real.eulerMascheroniConstant + (harmonic n : ℝ) - Real.log Real.pi) / 2 : ℝ) := by
  by_cases hc : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, hc])]
    simpa [characterGammaSample, hc] using gammaReal_logDeriv_double_nat n
  · have he : DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) := by
      funext u
      simp [DirichletCharacter.gammaFactor, hc]
    rw [he]
    simp only [characterGammaSample, hc, ↓reduceIte]
    have ha : 2 * (n : ℂ) + 1 + 1 = 2 * ((n : ℂ) + 1) := by ring
    have hreg : ∀ k : ℕ, (2 * (n : ℂ) + 1 + 1) / 2 ≠ -(k : ℂ) := by
      intro k hk
      have hh := congrArg Complex.re hk
      norm_num at hh
      have := Nat.cast_nonneg (α := ℝ) n
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := 2 * (n : ℂ) + 1)
      (gammaReal_differentiableAt _ hreg)
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa only [deriv_add_const, deriv_id'', mul_one, ha] using gammaReal_logDeriv_double_nat n
theorem characterGamma_logDeriv_sample_re_tendsto (χ : PrimitiveComplexCharacter) :
    Tendsto (fun n => (logDeriv (DirichletCharacter.gammaFactor χ.character)
      (characterGammaSample χ n)).re) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hh := gamma_logDeriv_nat_re_tendsto.eventually_ge_atTop (2 * b + Real.log Real.pi)
  filter_upwards [hh] with n hn
  rw [characterGamma_logDeriv_sample]
  rw [gamma_logDeriv_nat] at hn
  simp only [add_re, neg_re, ofReal_re] at hn ⊢
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterGammaGrowthSequence
section M_OAI_NumberTheory_Ostmann_Characters_CharacterRightLogDerivativeBound
namespace OAI
namespace Ostmann
open Complex
theorem character_logDeriv_right_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 2 ≤ s.re → ‖logDeriv χ.L s‖ ≤ C := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let C : ℝ := ∑' n, ‖LSeries.term f (2 : ℂ) n‖
  have hsum : LSeriesSummable f (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hC : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨C + 1, by positivity, ?_⟩
  intro χ s hs
  have hcs : LSeriesSummable (characterMangoldtCoefficient χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by linarith)
  have hterm (n : ℕ) : ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ ≤
      ‖LSeries.term f (2 : ℂ) n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    rw [show (2 : ℂ).re = (2 : ℝ) by norm_num]
    split_ifs with hn
    · exact le_rfl
    · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      apply div_le_div₀ (norm_nonneg _) _ (Real.rpow_pos_of_pos hnpos _)
        (Real.rpow_le_rpow_of_exponent_le hn1 hs)
      dsimp only [characterMangoldtCoefficient, f]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.character.norm_le_one _)
  calc
    ‖logDeriv χ.L s‖ = ‖LSeries (characterMangoldtCoefficient χ) s‖ := by
      rw [χ.mangoldt_LSeries_eq s (by linarith), logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ :=
      norm_tsum_le_tsum_norm hcs.norm
    _ ≤ C := hcs.norm.tsum_le_tsum hterm hsum.norm
    _ ≤ C + 1 := by linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterRightLogDerivativeBound
section M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedDivergence
namespace OAI
namespace Ostmann
open Complex Filter Set
open scoped Topology Classical
theorem PrimitiveComplexCharacter.gammaFactor_differentiableAt_pos
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ.character) s := by
  have hreg (z : ℂ) (hz : 0 < z.re) : ∀ k : ℕ, z / 2 ≠ -(k : ℂ) := by
    intro k hk
    have hh := congrArg Complex.re hk
    simp only [div_ofNat_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hc : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, hc])]
    exact gammaReal_differentiableAt s (hreg s hs)
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, hc])]
    exact (gammaReal_differentiableAt (s + 1)
      (hreg _ (by simpa using (show 0 < s.re + 1 by linarith)))).comp
      (f := fun u : ℂ => u + 1) s (differentiableAt_id.add_const (1 : ℂ))
theorem PrimitiveComplexCharacter.completed_logDeriv_eq_add
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.completed s = logDeriv χ.L s +
      logDeriv (DirichletCharacter.gammaFactor χ.character) s := by
  have hspos : 0 < s.re := by linarith
  have hne : DirichletCharacter.gammaFactor χ.character s ≠ 0 := by
    have hh := χ.gammaInverse_ne_zero s hspos
    intro hz
    apply hh
    simp [PrimitiveComplexCharacter.gammaInverse, hz]
  have he : χ.completed =ᶠ[𝓝 s] (fun z => χ.L z * DirichletCharacter.gammaFactor χ.character z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hspos] with z hz
    exact χ.completed_eq_L_mul_gamma z hz
  rw [(logDeriv_congr_nhds he).self_of_nhds]
  exact logDeriv_fun_mul s (χ.L_ne_zero_one_le_re s hs) hne
    (χ.L_analytic s).differentiableAt (χ.gammaFactor_differentiableAt_pos s hspos)
theorem completed_logDeriv_sample_re_tendsto (χ : PrimitiveComplexCharacter) :
    Tendsto (fun n => (logDeriv χ.completed (characterGammaSample χ n)).re) atTop atTop := by
  obtain ⟨C, hC, hbound⟩ := character_logDeriv_right_uniform_bound
  apply tendsto_atTop.2
  intro b
  have hh := (characterGamma_logDeriv_sample_re_tendsto χ).eventually_ge_atTop (b + C)
  filter_upwards [hh, eventually_ge_atTop 1] with n hn hn1
  have hs2 : 2 ≤ (characterGammaSample χ n).re := by
    have hb := characterGammaSample_re_lower χ n
    have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hb := hbound χ (characterGammaSample χ n) hs2
  have hr := (neg_le_abs ((logDeriv χ.L (characterGammaSample χ n)).re)).trans
    (abs_re_le_norm (logDeriv χ.L (characterGammaSample χ n)))
  rw [χ.completed_logDeriv_eq_add _ (by linarith), add_re]
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterCompletedDivergence
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZerosInfinite
namespace OAI
namespace Ostmann
open Complex Filter Set
open scoped Topology
theorem PrimitiveComplexCharacter.zeros_infinite (χ : PrimitiveComplexCharacter) :
    (complexCharacterZeros χ).Infinite := by
  intro hfinite
  obtain ⟨R, C, hR, hC, hbound⟩ := completed_logDeriv_bounded_of_finite_zeros χ hfinite
  have hg := (completed_logDeriv_sample_re_tendsto χ).eventually_ge_atTop (C + 1)
  have hr := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max R 2)
  obtain ⟨n, hn, hnR⟩ := (hg.and hr).exists
  have hsample := characterGammaSample_re_lower χ n
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnr : R ≤ (n : ℝ) := (le_max_left R 2).trans hnR
  have hb := hbound (characterGammaSample χ n) (by linarith)
  have hre := (le_abs_self ((logDeriv χ.completed (characterGammaSample χ n)).re)).trans
    (abs_re_le_norm (logDeriv χ.completed (characterGammaSample χ n)))
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZerosInfinite
section M_OAI_NumberTheory_Ostmann_Characters_CharacterFaithfulEnumeration
namespace OAI
namespace Ostmann
open Set
open scoped Classical
theorem characterZeroCopy_countable (χ : PrimitiveComplexCharacter) :
    Countable (CharacterZeroCopy χ) := by
  let : Countable (complexCharacterZeros χ) := χ.zeros_countable.to_subtype
  let f : CharacterZeroCopy χ → (complexCharacterZeros χ) × ℕ :=
    fun c => (⟨c.val.1, c.property.1⟩, c.val.2)
  apply Function.Injective.countable (f := f)
  intro x y h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z : (complexCharacterZeros χ) × ℕ => z.2) h)
theorem characterZeroCopy_infinite (χ : PrimitiveComplexCharacter) :
    Infinite (CharacterZeroCopy χ) := by
  let : Infinite (complexCharacterZeros χ) := χ.zeros_infinite.to_subtype
  let f : (complexCharacterZeros χ) → CharacterZeroCopy χ := fun z =>
    ⟨(z.val, 0), z.property, by
      have hh := (characterZeroOrder_pos_iff χ z.val).mpr z.property.2.2
      rwa [characterZeroOrder_eq_nat, Int.natCast_pos] at hh⟩
  apply Infinite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : CharacterZeroCopy χ => z.val.1) h
noncomputable def faithfulCharacterZeroEquiv (χ : PrimitiveComplexCharacter) :
    ℕ ≃ CharacterZeroCopy χ := by
  letI := characterZeroCopy_countable χ
  letI := characterZeroCopy_infinite χ
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ CharacterZeroCopy χ))
noncomputable def actualCharacterZeros (χ : PrimitiveComplexCharacter) :
    ComplexZeroEnumeration χ := characterZeroEnumeration χ (faithfulCharacterZeroEquiv χ)
theorem actualCharacterZeros_respectsMultiplicity (χ : PrimitiveComplexCharacter) :
    (actualCharacterZeros χ).RespectsMultiplicity :=
  characterZeroEnumeration_respectsMultiplicity χ (faithfulCharacterZeroEquiv χ)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterFaithfulEnumeration
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterComplexification
namespace OAI
namespace Ostmann
open scoped Classical
theorem PrimitiveRealCharacter.complex_factorsThrough_iff
    (χ : PrimitiveRealCharacter) (d : ℕ) :
    χ.complexCharacter.FactorsThrough d ↔ χ.character.FactorsThrough d := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  by_cases hd : d ∣ χ.modulus
  · rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd,
      DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    constructor <;> intro h x hx
    · have hh := h hx
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
      simpa [PrimitiveRealCharacter.complexCharacter] using hh
    · have hh := h hx
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
      simp [PrimitiveRealCharacter.complexCharacter, hh]
  · constructor <;> intro h <;> exact (hd h.dvd).elim
theorem PrimitiveRealCharacter.complex_conductor (χ : PrimitiveRealCharacter) :
    χ.complexCharacter.conductor = χ.character.conductor := by
  unfold DirichletCharacter.conductor
  congr 1
  ext d
  exact χ.complex_factorsThrough_iff d
noncomputable def PrimitiveRealCharacter.asComplex (χ : PrimitiveRealCharacter) :
    PrimitiveComplexCharacter where
  modulus := χ.modulus
  positive := χ.positive
  character := χ.complexCharacter
  primitive := by
    rw [DirichletCharacter.isPrimitive_def, χ.complex_conductor]
    exact χ.primitive
  nontrivial := (MulChar.ringHomComp_ne_one_iff Complex.ofReal_injective).mpr χ.nontrivial
@[simp] theorem PrimitiveRealCharacter.asComplex_L (χ : PrimitiveRealCharacter) :
    χ.asComplex.L = χ.L := rfl
noncomputable def realCharacterActualZeros (χ : PrimitiveRealCharacter) :
    ComplexZeroEnumeration χ.asComplex := actualCharacterZeros χ.asComplex
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterComplexification
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteInverseSquareDensity
namespace OAI
namespace Ostmann
open scoped Classical BigOperators
theorem finite_exp_three_halves_sum {ι : Type*} (S : Finset ι)
    (y : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hy : ∀ i ∈ S, 0 ≤ y i)
    (hc : ∀ t : ℝ, 0 ≤ t →
      ((S.filter (fun i => y i ≤ t)).card : ℝ) ≤ B * Real.exp ((3 / 2) * t)) :
    (∑ i ∈ S, Real.exp (-2 * y i)) ≤ B ^ (4 / 3 : ℝ) *
      ∑ j ∈ Finset.range S.card, ((j + 1 : ℕ) : ℝ) ^ (-4 / 3 : ℝ) := by
  revert hy hc
  refine Finset.strongInductionOn S ?_
  intro S ih hy hc
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := S.exists_max_image y hn
    have hf : S.filter (fun j => y j ≤ y i) = S := Finset.filter_eq_self.mpr hmax
    have hcard := hc (y i) (hy i hi)
    rw [hf] at hcard
    have hn0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hn
    have hm := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg (-((3 / 2) * y i)))
    have he : Real.exp ((3 / 2) * y i) * Real.exp (-((3 / 2) * y i)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_assoc, he, mul_one] at hm
    have hd : Real.exp (-((3 / 2) * y i)) ≤ B / S.card := by
      apply (le_div_iff₀ hn0).mpr
      simpa only [mul_comm] using hm
    have hpoint : Real.exp (-2 * y i) ≤ B ^ (4 / 3 : ℝ) * (S.card : ℝ) ^ (-4 / 3 : ℝ) := by
      have hh := Real.rpow_le_rpow (Real.exp_nonneg _) hd (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [← Real.exp_mul, Real.div_rpow hB hn0.le, div_eq_mul_inv] at hh
      convert hh using 1 <;> try with_reducible_and_instances rfl
      · congr 1; ring
      · rw [show (-4 / 3 : ℝ) = -(4 / 3) by ring, Real.rpow_neg hn0.le]
        rfl
    have hrest := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hy j (Finset.mem_of_mem_erase hj))
      (fun t ht => (show (((S.erase i).filter (fun j => y j ≤ t)).card : ℝ) ≤
        (S.filter (fun j => y j ≤ t)).card from by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
          (hc t ht))
    have hsize : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
    rw [← Finset.sum_erase_add S (fun i => Real.exp (-2 * y i)) hi]
    rw [← hsize, Finset.sum_range_succ, mul_add]
    exact add_le_add hrest (by simpa only [hsize] using hpoint)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.sum_empty, Finset.card_empty, Finset.range_zero, mul_zero, le_refl]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FiniteInverseSquareDensity
section M_OAI_NumberTheory_Ostmann_ZeroDensity_InverseSquareZeroSum
namespace OAI
namespace Ostmann
open scoped Classical BigOperators
private theorem zero_height_log_three_halves {ι : Type*} (S : Finset ι) (h : ι → ℝ)
    (Q K : ℝ) (hQ : 1 ≤ Q) (hK : 0 ≤ K) (hh : ∀ i ∈ S, 0 ≤ h i)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      ((S.filter (fun i => h i ≤ t)).card : ℝ) ≤ K * (t + 1) * Real.log (Q * (t + 2))) :
    ∀ s : ℝ, 0 ≤ s →
      ((S.filter (fun i => Real.log (1 + h i) ≤ s)).card : ℝ) ≤
        (2 * K * (Real.log Q + 5)) * Real.exp ((3 / 2) * s) := by
  intro s hs
  have hQp : 0 < Q := by linarith
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hhf : 1 ≤ Real.exp (s / 2) := Real.one_le_exp (by linarith)
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hsub : S.filter (fun i => Real.log (1 + h i) ≤ s) ⊆
      S.filter (fun i => h i ≤ Real.exp s) := by
    intro i hi
    obtain ⟨hiS, hi⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
    have hex := (Real.log_le_iff_le_exp (by linarith [hh i hiS] : 0 < 1 + h i)).mp hi
    linarith
  have hlog : Real.log (Q * (Real.exp s + 2)) ≤
      (Real.log Q + 5) * Real.exp (s / 2) := by
    rw [Real.log_mul hQp.ne' (by positivity : Real.exp s + 2 ≠ 0)]
    have hinside : Real.exp s + 2 ≤ 3 * Real.exp s := by linarith
    have hl := Real.log_le_log (by positivity : 0 < Real.exp s + 2) hinside
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hl
    have hl3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have hs' := Real.add_one_le_exp (s / 2)
    have hq := mul_le_mul_of_nonneg_left hhf (by linarith : 0 ≤ Real.log Q + 3)
    nlinarith
  have hl0 : 0 ≤ Real.log (Q * (Real.exp s + 2)) := Real.log_nonneg (by nlinarith)
  calc
    _ ≤ ((S.filter (fun i => h i ≤ Real.exp s)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ K * (Real.exp s + 1) * Real.log (Q * (Real.exp s + 2)) :=
      hcount (Real.exp s) (Real.exp_nonneg _)
    _ ≤ (K * (2 * Real.exp s)) * ((Real.log Q + 5) * Real.exp (s / 2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) hK
      · exact hlog
      · exact hl0
      · positivity
    _ = (2 * K * (Real.log Q + 5)) * Real.exp ((3 / 2) * s) := by
      rw [show (3 / 2 : ℝ) * s = s + s / 2 by ring, Real.exp_add]
      ring
theorem inverse_square_weights_summable {ι : Type*} (h : ι → ℝ)
    (Q K : ℝ) (hQ : 1 ≤ Q) (hK : 0 ≤ K) (hh : ∀ i, 0 ≤ h i)
    (hcount : ∀ (S : Finset ι) (t : ℝ), 0 ≤ t →
      ((S.filter (fun i => h i ≤ t)).card : ℝ) ≤ K * (t + 1) * Real.log (Q * (t + 2))) :
    Summable (fun i => ((1 + h i) ^ 2)⁻¹) := by
  let B := 2 * K * (Real.log Q + 5)
  let f : ℕ → ℝ := fun j => ((j + 1 : ℕ) : ℝ) ^ (-4 / 3 : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity [Real.log_nonneg hQ]
  have hf : Summable f := by
    have ht := (Real.summable_nat_rpow.mpr (by norm_num : (-4 / 3 : ℝ) < -1))
    simpa only [f, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr ht
  have he (i : ι) : Real.exp (-2 * Real.log (1 + h i)) = ((1 + h i) ^ 2)⁻¹ := by
    rw [show -2 * Real.log (1 + h i) = -(Real.log (1 + h i) + Real.log (1 + h i)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by linarith [hh i] : 0 < 1 + h i), pow_two]
  apply summable_of_sum_le (fun i => by positivity) (c := B ^ (4 / 3 : ℝ) * ∑' j, f j)
  intro S
  have hb := finite_exp_three_halves_sum S (fun i => Real.log (1 + h i)) B hB
    (fun i _ => Real.log_nonneg (by linarith [hh i]))
    (zero_height_log_three_halves S h Q K hQ hK (fun i _ => hh i) (hcount S))
  simp_rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum (Finset.range S.card) (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hB _))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_InverseSquareZeroSum
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroInverseSquare
namespace OAI
namespace Ostmann
open scoped Classical BigOperators
theorem character_zero_inverse_square_summable (χ : PrimitiveComplexCharacter) :
    Summable (fun i => ((1 + |((actualCharacterZeros χ).zeros i).im|) ^ 2)⁻¹) := by
  let Z := actualCharacterZeros χ
  let K : ℝ := 32 / Real.log (14 / 13)
  have hK : 0 ≤ K := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  apply inverse_square_weights_summable (fun i => |(Z.zeros i).im|) χ.modulus K hq hK
    (fun _ => abs_nonneg _)
  intro S t ht
  have hsub : S.filter (fun i => |(Z.zeros i).im| ≤ t) ⊆ Z.heightIndices t := by
    intro i hi
    exact (Z.mem_heightIndices t i).mpr (Finset.mem_filter.mp hi).2
  have hc := Z.count_bound_of_multiplicity (actualCharacterZeros_respectsMultiplicity χ) t ht
  rw [Z.count_zero_eq_card] at hc
  exact (show (((S.filter (fun i => |(Z.zeros i).im| ≤ t)).card : ℝ)) ≤
    (Z.heightIndices t).card from by exact_mod_cast Finset.card_le_card hsub).trans hc
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterZeroInverseSquare
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterZeroConvergence
namespace OAI
namespace Ostmann
theorem real_zero_kernel_square_bound (a y δ : ℝ) (hδ : 0 < δ)
    (ha : δ ≤ a) (ha2 : a ≤ 2) :
    realZeroKernel a y ≤ (8 + 4 * δ⁻¹) * ((1 + |y|) ^ 2)⁻¹ := by
  have ha0 : 0 < a := hδ.trans_le ha
  have hw : 0 < (1 + |y|) ^ 2 := sq_pos_of_pos (by positivity)
  by_cases hy : |y| ≤ 1
  · have hk := (realZeroKernel_le_inv (y := y) ha0).trans (inv_anti₀ hδ ha)
    have hwle : (1 + |y|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg y]
    have hwi : (1 / 4 : ℝ) ≤ ((1 + |y|) ^ 2)⁻¹ := by
      simpa using (inv_anti₀ hw hwle)
    have hm := mul_le_mul_of_nonneg_left hwi (by positivity : 0 ≤ 4 * δ⁻¹)
    have hn := mul_le_mul_of_nonneg_right (show 4 * δ⁻¹ ≤ 8 + 4 * δ⁻¹ by linarith)
      (inv_nonneg.mpr hw.le)
    nlinarith
  · have hy1 : 1 < |y| := lt_of_not_ge hy
    have hy2 : 0 < y ^ 2 := by nlinarith [sq_abs y]
    have hden : 0 < a ^ 2 + y ^ 2 := by positivity
    have hk : realZeroKernel a y ≤ 2 / y ^ 2 := by
      unfold realZeroKernel
      apply div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) ha2 hy2
      nlinarith [sq_nonneg a]
    have hwle : (1 + |y|) ^ 2 ≤ 4 * y ^ 2 := by nlinarith [sq_abs y]
    have hfrac : 2 / y ^ 2 ≤ 8 * ((1 + |y|) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hy2 hw]
      linarith
    exact (hk.trans hfrac).trans (mul_le_mul_of_nonneg_right (by have := inv_pos.mpr hδ; linarith)
      (inv_nonneg.mpr hw.le))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterZeroConvergence
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterReflection
namespace OAI
namespace Ostmann
open Complex
open scoped Classical
theorem PrimitiveRealCharacter.complex_inv_eq (χ : PrimitiveRealCharacter) :
    χ.complexCharacter⁻¹ = χ.complexCharacter := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  rw [← MulChar.star_eq_inv]
  ext x
  simp [PrimitiveRealCharacter.complexCharacter]
theorem PrimitiveRealCharacter.inverse_completed_eq (χ : PrimitiveRealCharacter) :
    χ.asComplex.inverse.completed = χ.asComplex.completed := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  funext s
  change DirichletCharacter.completedLFunction (χ.complexCharacter⁻¹) s =
    DirichletCharacter.completedLFunction χ.complexCharacter s
  rw [χ.complex_inv_eq]
theorem PrimitiveRealCharacter.inverse_L_eq (χ : PrimitiveRealCharacter) :
    χ.asComplex.inverse.L = χ.asComplex.L := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  funext s
  change DirichletCharacter.LFunction (χ.complexCharacter⁻¹) s =
    DirichletCharacter.LFunction χ.complexCharacter s
  rw [χ.complex_inv_eq]
theorem PrimitiveRealCharacter.completed_logDeriv_reflection
    (χ : PrimitiveRealCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.asComplex.completed (1 - s) =
      -Complex.log (χ.modulus : ℂ) - logDeriv χ.asComplex.completed s := by
  have hh := χ.asComplex.completed_logDeriv_reflection s hs
  rw [χ.inverse_completed_eq] at hh
  exact hh
theorem PrimitiveRealCharacter.zero_reflection_order (χ : PrimitiveRealCharacter)
    (z : ℂ) (hz : 0 < z.re) (hz1 : z.re < 1) :
    analyticOrderNatAt χ.L (1 - z) = analyticOrderNatAt χ.L z := by
  have hh := χ.asComplex.L_order_reflection z hz hz1
  rw [χ.inverse_L_eq] at hh
  exact congrArg ENat.toNat hh
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterReflection
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroReflectionPermutation
namespace OAI
namespace Ostmann
open scoped Classical
theorem PrimitiveRealCharacter.zero_reflection (χ : PrimitiveRealCharacter)
    (z : ℂ) (hz : z ∈ complexCharacterZeros χ.asComplex) :
    1 - z ∈ complexCharacterZeros χ.asComplex := by
  refine ⟨by simp only [Complex.sub_re, Complex.one_re]; linarith [hz.2.1],
    by simp only [Complex.sub_re, Complex.one_re]; linarith [hz.1], ?_⟩
  have hh := (characterZeroOrder_pos_iff χ.asComplex z).mpr hz.2.2
  rw [characterZeroOrder_eq_nat, Int.natCast_pos] at hh
  have hr := χ.zero_reflection_order z hz.1 hz.2.1
  apply (characterZeroOrder_pos_iff χ.asComplex (1 - z)).mp
  rw [characterZeroOrder_eq_nat, Int.natCast_pos]
  change 0 < analyticOrderNatAt χ.L (1 - z)
  rw [hr]
  exact hh
noncomputable def realZeroCopyReflection (χ : PrimitiveRealCharacter) :
    CharacterZeroCopy χ.asComplex ≃ CharacterZeroCopy χ.asComplex := by
  let f : CharacterZeroCopy χ.asComplex → CharacterZeroCopy χ.asComplex := fun c =>
    ⟨(1 - c.val.1, c.val.2), χ.zero_reflection c.val.1 c.property.1, by
      change c.val.2 < analyticOrderNatAt χ.L (1 - c.val.1)
      rw [χ.zero_reflection_order _ c.property.1.1 c.property.1.2.1]
      exact c.property.2⟩
  apply Function.Involutive.toPerm (f := f)
  intro c
  apply Subtype.ext
  apply Prod.ext
  · change 1 - (1 - c.val.1) = c.val.1
    ring
  · rfl
noncomputable def realZeroIndexReflection (χ : PrimitiveRealCharacter) : ℕ ≃ ℕ :=
  (faithfulCharacterZeroEquiv χ.asComplex).trans
    ((realZeroCopyReflection χ).trans (faithfulCharacterZeroEquiv χ.asComplex).symm)
theorem realZeroIndexReflection_zeros (χ : PrimitiveRealCharacter) (i : ℕ) :
    (realCharacterActualZeros χ).zeros (realZeroIndexReflection χ i) =
      1 - (realCharacterActualZeros χ).zeros i := by
  simp [realCharacterActualZeros, actualCharacterZeros, characterZeroEnumeration,
    realZeroIndexReflection, realZeroCopyReflection, Function.Involutive.toPerm]
  rfl
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroReflectionPermutation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterGammaRealBound
namespace OAI
namespace Ostmann
open Complex Set
open scoped Classical
theorem gammaReal_analyticAt_pos (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gammaℝ z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
  apply gammaReal_differentiableAt
  intro n hn
  have hh := congrArg Complex.re hn
  simp only [div_ofNat_re, neg_re, natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterGammaRealBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ShiftedRealHadamard
namespace OAI
namespace Ostmann
open Complex Filter
open scoped Topology BigOperators
theorem realZeroKernel_complex_sub (s ρ : ℂ) :
    ((s - ρ)⁻¹).re = realZeroKernel (s.re - ρ.re) (s.im - ρ.im) := by
  simp only [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    realZeroKernel, pow_two]
theorem inverse_square_shift_bound (y t : ℝ) :
    ((1 + |t - y|) ^ 2)⁻¹ ≤ (1 + |t|) ^ 2 * ((1 + |y|) ^ 2)⁻¹ := by
  have htri : |y| ≤ |t| + |t - y| := by
    have hh := abs_add_le (t - y) (-t)
    have he : t - y + -t = -y := by ring
    rw [he, abs_neg, abs_neg] at hh
    linarith
  have hb : 1 + |y| ≤ (1 + |t|) * (1 + |t - y|) := by
    nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (t - y))]
  have hs : (1 + |y|) ^ 2 ≤ (1 + |t|) ^ 2 * (1 + |t - y|) ^ 2 := by
    calc
      _ ≤ ((1 + |t|) * (1 + |t - y|)) ^ 2 := by gcongr
      _ = _ := by ring
  have hy : 0 < (1 + |y|) ^ 2 := by positivity
  have ht : 0 < (1 + |t - y|) ^ 2 := by positivity
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ ht hy]
  simpa using hs
noncomputable def shiftedRealCharacterZeroSum (χ : PrimitiveRealCharacter) (s : ℂ) : ℝ :=
  ∑' i, ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re
theorem shifted_real_zero_summable (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re) := by
  let Z := realCharacterActualZeros χ
  have hh := character_zero_inverse_square_summable χ.asComplex
  let C := 8 + 4 * (s.re - 1)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply Summable.of_nonneg_of_le
    (fun i => by rw [realZeroKernel_complex_sub]; exact realZeroKernel_nonneg (by linarith [(Z.in_strip i).2]))
    (fun i => ?_) (hh.mul_left (C * (1 + |s.im|) ^ 2))
  rw [realZeroKernel_complex_sub]
  calc
    _ ≤ C * ((1 + |s.im - (Z.zeros i).im|) ^ 2)⁻¹ :=
      real_zero_kernel_square_bound _ _ (s.re - 1) (by linarith)
        (by linarith [(Z.in_strip i).2]) (by linarith [(Z.in_strip i).1])
    _ ≤ C * ((1 + |s.im|) ^ 2 * ((1 + |(Z.zeros i).im|) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (inverse_square_shift_bound _ _) hC
    _ = _ := by dsimp [Z, realCharacterActualZeros]; ring
theorem shifted_completed_partial_real_limit (χ : PrimitiveRealCharacter) (s : ℂ)
    (hsum : Summable (fun i => ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re)) :
    Tendsto (fun n : ℕ => (completedZeroPartialFraction χ.asComplex ((n : ℝ) + 1) s).re)
      atTop (𝓝 (shiftedRealCharacterZeroSum χ s)) := by
  let Z := realCharacterActualZeros χ
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh := hsum.hasSum.comp (Z.tendsto_diskIndices.comp hn)
  unfold shiftedRealCharacterZeroSum
  convert hh using 1 <;> try with_reducible_and_instances rfl
  funext n
  rw [completedZeroPartialFraction_index_sum χ.asComplex (faithfulCharacterZeroEquiv χ.asComplex),
    Complex.re_sum]
  rfl
theorem shifted_real_zero_reflection (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((1 - s - (realCharacterActualZeros χ).zeros i)⁻¹).re) ∧
      shiftedRealCharacterZeroSum χ (1 - s) = -shiftedRealCharacterZeroSum χ s := by
  have he (i : ℕ) : ((1 - s - (realCharacterActualZeros χ).zeros i)⁻¹).re =
      -((s - (realCharacterActualZeros χ).zeros (realZeroIndexReflection χ i))⁻¹).re := by
    rw [realZeroIndexReflection_zeros]
    have ha : 1 - s - (realCharacterActualZeros χ).zeros i =
        -(s - (1 - (realCharacterActualZeros χ).zeros i)) := by ring
    rw [ha, inv_neg, Complex.neg_re]
  have hsum := shifted_real_zero_summable χ s hs hs2
  constructor
  · simpa only [he, Function.comp_def] using
      (hsum.comp_injective (realZeroIndexReflection χ).injective).neg
  · unfold shiftedRealCharacterZeroSum
    simp_rw [he]
    rw [tsum_neg]
    congr 1
    exact (realZeroIndexReflection χ).tsum_eq
      (fun i => ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re)
theorem shifted_real_hadamard_identity (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    shiftedRealCharacterZeroSum χ s = (logDeriv χ.asComplex.completed s).re +
      (1 / 2) * Real.log χ.modulus := by
  have hp := shifted_completed_partial_real_limit χ s (shifted_real_zero_summable χ s hs hs2)
  obtain ⟨hn, heq⟩ := shifted_real_zero_reflection χ s hs hs2
  have hm := shifted_completed_partial_real_limit χ (1 - s) hn
  have hc := completed_partial_fraction_difference_tendsto χ.asComplex (1 - s) s
    (χ.asComplex.completed_ne_zero_left _ (by simp; linarith))
    (χ.asComplex.completed_ne_zero_right _ hs.le)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hlim : shiftedRealCharacterZeroSum χ s - shiftedRealCharacterZeroSum χ (1 - s) =
      (logDeriv χ.asComplex.completed s - logDeriv χ.asComplex.completed (1 - s)).re := by
    apply tendsto_nhds_unique (hp.sub hm)
    simpa only [Function.comp_def, Complex.sub_re] using hr
  rw [heq, χ.completed_logDeriv_reflection s hs.le] at hlim
  simp only [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.norm_natCast] at hlim
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ShiftedRealHadamard
section M_OAI_NumberTheory_Ostmann_ZeroDensity_VonMangoldtLogarithmicBound
namespace OAI
namespace Ostmann
open Complex
theorem regularizedZeta_logDeriv_lower (s : ℂ) (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    -(logDeriv regularizedZeta s).re ≤
      48 * (Real.log (96 * (|s.im| + 2) ^ 2) +
        (Real.log (96 * (|s.im| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 + 1) := by
  have hh := zetaAtHeight_logDeriv_lower s.im s.re hs hs2
  have hcomp : logDeriv (zetaAtHeight s.im) ((s.re - 2 : ℝ) : ℂ) =
      logDeriv regularizedZeta s := by
    change logDeriv (regularizedZeta ∘ (fun z : ℂ => z + characterZeroCenter s.im)) _ = _
    rw [logDeriv_comp (g := fun z : ℂ => z + characterZeroCenter s.im)
      (regularizedZeta_analytic _).differentiableAt
      (differentiableAt_id.add_const _)]
    have he : ((s.re - 2 : ℝ) : ℂ) + characterZeroCenter s.im = s := by
      apply Complex.ext <;> simp [characterZeroCenter]
    convert congrArg (logDeriv regularizedZeta) he using 1 <;> try with_reducible_and_instances rfl
    simp
  rwa [hcomp] at hh
theorem exists_regularizedZeta_log_bound : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      -(logDeriv regularizedZeta s).re ≤ C * Real.log (|s.im| + 2) := by
  let D := 1 + Real.log 6 / Real.log (7 / 6 : ℝ)
  let E := Real.log 96 / Real.log 2 + 2
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  have h76 : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  have h96 : 0 < Real.log (96 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨48 * (D * E + 1 / Real.log 2), by positivity, ?_⟩
  intro s hs hs2
  let L := Real.log (|s.im| + 2)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    (show (2 : ℝ) ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
  have hone : 1 ≤ (1 / Real.log 2) * L := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ h2).mpr (by simpa using hL)
  have hconst : Real.log 96 ≤ (Real.log 96 / Real.log 2) * L := by
    have hh := mul_le_mul_of_nonneg_left hone h96.le
    convert hh using 1 <;> (try with_reducible_and_instances rfl) <;> ring
  have hlog : Real.log (96 * (|s.im| + 2) ^ 2) = Real.log 96 + 2 * L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rfl
  have he : Real.log (96 * (|s.im| + 2) ^ 2) ≤ E * L := by
    rw [hlog]
    dsimp [E]
    nlinarith
  have hh := regularizedZeta_logDeriv_lower s hs hs2
  have hm := mul_le_mul_of_nonneg_left he hD.le
  have hform : Real.log (96 * (|s.im| + 2) ^ 2) +
      (Real.log (96 * (|s.im| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 =
        D * Real.log (96 * (|s.im| + 2) ^ 2) := by dsimp [D]; ring
  rw [hform] at hh
  change _ ≤ 48 * (D * E + 1 / Real.log 2) * L
  nlinarith
theorem exists_vonMangoldt_logarithmic_upper : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s).re ≤
        realZeroKernel (s.re - 1) s.im + C * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedZeta_log_bound
  refine ⟨C, hC, ?_⟩
  intro s hs hs2
  have hh := hb s hs hs2
  rw [regularizedZeta_logDeriv s hs, Complex.add_re] at hh
  have he := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = _ at he
  rw [he, neg_div, Complex.neg_re]
  have hk : ((s - 1)⁻¹).re = realZeroKernel (s.re - 1) s.im := by
    simpa using realZeroKernel_complex_sub s 1
  rw [hk] at hh
  simp only [logDeriv_apply] at hh
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_VonMangoldtLogarithmicBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterConjugateZeros
namespace OAI
namespace Ostmann
open Complex Filter Set
open scoped Topology ComplexConjugate
theorem PrimitiveRealCharacter.L_conj_right (χ : PrimitiveRealCharacter)
    (s : ℂ) (hs : 1 < s.re) : χ.L (conj s) = conj (χ.L s) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  change DirichletCharacter.LFunction χ.complexCharacter (conj s) =
    conj (DirichletCharacter.LFunction χ.complexCharacter s)
  rw [χ.complexCharacter.LFunction_eq_LSeries (by simpa using hs),
    χ.complexCharacter.LFunction_eq_LSeries hs]
  change (∑' n, LSeries.term _ (conj s) n) = conj (∑' n, LSeries.term _ s n)
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have ha : (n : ℂ).arg ≠ Real.pi := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    rw [Complex.cpow_conj _ _ ha]
    simp [PrimitiveRealCharacter.complexCharacter]
theorem PrimitiveRealCharacter.L_conj (χ : PrimitiveRealCharacter) (s : ℂ) :
    χ.L (conj s) = conj (χ.L s) := by
  let g : ℂ → ℂ := conj ∘ χ.L ∘ conj
  have hd : Differentiable ℂ g := by
    intro z
    have hh := (χ.asComplex.L_analytic (conj z)).differentiableAt
    rw [PrimitiveRealCharacter.asComplex_L] at hh
    simpa only [g, Complex.conj_conj] using hh.conj_conj
  have hg : AnalyticOnNhd ℂ g univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hf : AnalyticOnNhd ℂ χ.L univ := fun z _ => χ.asComplex.L_analytic z
  have he : g =ᶠ[𝓝 (2 : ℂ)] χ.L := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    simp only [g, Function.comp_apply, χ.L_conj_right z hz, Complex.conj_conj]
  have heq : g = χ.L := hg.eq_of_eventuallyEq hf he
  have hh := congrFun heq s
  change conj (χ.L (conj s)) = χ.L s at hh
  simpa using congrArg conj hh
theorem actualCharacterZeros_complete (χ : PrimitiveComplexCharacter) (z : ℂ)
    (hz : z ∈ complexCharacterZeros χ) : ∃ i, (actualCharacterZeros χ).zeros i = z := by
  have hp : 0 < analyticOrderNatAt χ.L z := by
    have h := (characterZeroOrder_pos_iff χ z).mpr hz.2.2
    rwa [characterZeroOrder_eq_nat, Int.natCast_pos] at h
  let c : CharacterZeroCopy χ := ⟨(z, 0), hz, hp⟩
  refine ⟨(faithfulCharacterZeroEquiv χ).symm c, ?_⟩
  change ((faithfulCharacterZeroEquiv χ) ((faithfulCharacterZeroEquiv χ).symm c)).val.1 = z
  simp [c]
theorem realCharacterActualZeros_conjugate (χ : PrimitiveRealCharacter) (i : ℕ) :
    ∃ j, (realCharacterActualZeros χ).zeros j = conj ((realCharacterActualZeros χ).zeros i) := by
  apply actualCharacterZeros_complete χ.asComplex
  have hi := (realCharacterActualZeros χ).in_strip i
  refine ⟨by simpa using hi.1, by simpa using hi.2, ?_⟩
  change χ.L (conj ((realCharacterActualZeros χ).zeros i)) = 0
  have hz := (realCharacterActualZeros χ).actual_zero i
  change χ.L _ = 0 at hz
  rw [χ.L_conj, hz, map_zero]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterConjugateZeros
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ComplexCharacterConjugation
namespace OAI
namespace Ostmann
open Complex Filter Set
open scoped ComplexConjugate Topology
theorem iteratedDeriv_conjugation (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iteratedDeriv_succ, ih, deriv_conj_conj]
theorem analyticOrderAt_conjugation (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (z : ℂ) (hfinite : analyticOrderAt f (conj z) ≠ ⊤) :
    analyticOrderAt (conj ∘ f ∘ conj) z = analyticOrderAt f (conj z) := by
  have hd : Differentiable ℂ (conj ∘ f ∘ conj) := by
    intro w
    simpa only [Complex.conj_conj] using (hf (conj w)).differentiableAt.conj_conj
  have hg := hd.analyticAt z
  have hn : analyticOrderAt f (conj z) = (analyticOrderNatAt f (conj z) : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hfinite).symm
  rw [hn]
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mpr
  have hh := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf (conj z))).mp hn
  simp only [iteratedDeriv_conjugation, Function.comp_apply]
  constructor
  · intro k hk
    rw [hh.1 k hk, map_zero]
  · intro he
    apply hh.2
    have he' := congrArg conj he
    simpa only [Complex.conj_conj, map_zero] using he'
theorem PrimitiveComplexCharacter.inverse_L_conj_right (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 1 < s.re) : χ.inverse.L (conj s) = conj (χ.L s) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  change DirichletCharacter.LFunction (χ.character⁻¹) (conj s) =
    conj (DirichletCharacter.LFunction χ.character s)
  rw [(χ.character⁻¹).LFunction_eq_LSeries (by simpa using hs), χ.character.LFunction_eq_LSeries hs]
  change (∑' n, LSeries.term _ (conj s) n) = conj (∑' n, LSeries.term _ s n)
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have ha : (n : ℂ).arg ≠ Real.pi := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    rw [Complex.cpow_conj _ _ ha]
    simp only [map_div₀, map_natCast, ← MulChar.star_eq_inv, MulChar.star_apply, RCLike.star_def]
theorem PrimitiveComplexCharacter.inverse_L_eq_conjugate (χ : PrimitiveComplexCharacter) :
    χ.inverse.L = conj ∘ χ.L ∘ conj := by
  have hd : Differentiable ℂ (conj ∘ χ.L ∘ conj) := by
    intro z
    simpa only [Complex.conj_conj] using (χ.L_analytic (conj z)).differentiableAt.conj_conj
  have hg := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hf : AnalyticOnNhd ℂ χ.inverse.L univ := fun z _ => χ.inverse.L_analytic z
  apply hf.eq_of_eventuallyEq hg (z₀ := (2 : ℂ))
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  simpa only [Function.comp_apply, Complex.conj_conj] using
    χ.inverse_L_conj_right (conj z) (by simpa using hz)
theorem PrimitiveComplexCharacter.L_order_conjugate (χ : PrimitiveComplexCharacter) (z : ℂ) :
    analyticOrderAt χ.inverse.L (conj z) = analyticOrderAt χ.L z := by
  rw [χ.inverse_L_eq_conjugate, analyticOrderAt_conjugation χ.L χ.L_analytic]
  · simp
  · simpa using χ.L_order_ne_top z
theorem PrimitiveComplexCharacter.L_order_self_reflection (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : 0 < z.re) (hz1 : z.re < 1) :
    analyticOrderAt χ.L (1 - conj z) = analyticOrderAt χ.L z := by
  rw [χ.L_order_reflection (conj z) (by simpa using hz) (by simpa using hz1), χ.L_order_conjugate]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ComplexCharacterConjugation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedCharacterConjugation
namespace OAI
namespace Ostmann
open Complex Filter Set
open scoped ComplexConjugate Topology
theorem gammaReal_conjugate (s : ℂ) : Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  have hpi : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  simp only [Complex.Gammaℝ_def, map_mul]
  have hg : Complex.Gamma (conj s / 2) = conj (Complex.Gamma (s / 2)) := by
    simpa only [map_div₀, map_ofNat] using Complex.Gamma_conj (s / 2)
  rw [hg]
  have hh := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hpi
  simpa only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal] using
    congrArg (fun z : ℂ => z * conj (Complex.Gamma (s / 2))) hh
theorem character_even_inverse_iff {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (χ⁻¹).Even ↔ χ.Even := by
  change (χ⁻¹) (-1) = 1 ↔ χ (-1) = 1
  rw [← MulChar.star_eq_inv, MulChar.star_apply, RCLike.star_def]
  constructor
  · intro h
    have hh := congrArg conj h
    simpa only [Complex.conj_conj, map_one] using hh
  · intro h
    rw [h, map_one]
theorem PrimitiveComplexCharacter.gammaFactor_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    DirichletCharacter.gammaFactor χ.inverse.character (conj s) =
      conj (DirichletCharacter.gammaFactor χ.character s) := by
  change DirichletCharacter.gammaFactor (χ.character⁻¹) (conj s) = _
  by_cases he : χ.character.Even
  · simp only [DirichletCharacter.gammaFactor, (character_even_inverse_iff χ.character).mpr he,
      he, ite_true, gammaReal_conjugate]
  · have hi : ¬(χ.character⁻¹).Even := fun h => he ((character_even_inverse_iff χ.character).mp h)
    simpa only [DirichletCharacter.gammaFactor, he, hi, ite_false, map_add, map_one] using
      gammaReal_conjugate (s + 1)
theorem PrimitiveComplexCharacter.gammaInverse_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    χ.inverse.gammaInverse (conj s) = conj (χ.gammaInverse s) := by
  simp only [PrimitiveComplexCharacter.gammaInverse, χ.gammaFactor_inverse_conj, map_inv₀]
theorem PrimitiveComplexCharacter.completed_inverse_conj_right (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) : χ.inverse.completed (conj s) = conj (χ.completed s) := by
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hscne : conj s ≠ 0 := by intro h; apply hsne; simpa using congrArg conj h
  apply mul_right_cancel₀ (χ.inverse.gammaInverse_ne_zero (conj s) (by simpa using hs))
  calc
    _ = χ.inverse.L (conj s) := (χ.inverse.L_eq_completed_mul (conj s) hscne).symm
    _ = conj (χ.L s) := by
      have he := congrFun χ.inverse_L_eq_conjugate (conj s)
      simpa only [Function.comp_apply, Complex.conj_conj] using he
    _ = _ := by
      rw [χ.L_eq_completed_mul s hsne, map_mul, χ.gammaInverse_inverse_conj]
theorem PrimitiveComplexCharacter.inverse_completed_eq_conjugate (χ : PrimitiveComplexCharacter) :
    χ.inverse.completed = conj ∘ χ.completed ∘ conj := by
  have hd : Differentiable ℂ (conj ∘ χ.completed ∘ conj) := by
    intro z
    simpa only [Complex.conj_conj] using (χ.completed_analytic (conj z)).differentiableAt.conj_conj
  have hg := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hf : AnalyticOnNhd ℂ χ.inverse.completed univ := fun z _ => χ.inverse.completed_analytic z
  apply hf.eq_of_eventuallyEq hg (z₀ := (2 : ℂ))
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (0 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  simpa only [Function.comp_apply, Complex.conj_conj] using
    χ.completed_inverse_conj_right (conj z) (by simpa using hz)
theorem PrimitiveComplexCharacter.completed_logDeriv_self_reflection
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.completed (1 - conj s) =
      -Complex.log (χ.modulus : ℂ) - conj (logDeriv χ.completed s) := by
  rw [χ.completed_logDeriv_reflection (conj s) (by simpa using hs),
    χ.inverse_completed_eq_conjugate, logDeriv_apply, deriv_conj_conj]
  simp only [Function.comp_apply, Complex.conj_conj, logDeriv_apply, map_div₀]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedCharacterConjugation
section M_OAI_NumberTheory_Ostmann_Characters_CharacterSelfReflection
namespace OAI
namespace Ostmann
open Complex
open scoped ComplexConjugate Classical
theorem PrimitiveComplexCharacter.zero_self_reflection (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : z ∈ complexCharacterZeros χ) : 1 - conj z ∈ complexCharacterZeros χ := by
  refine ⟨by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith [hz.2.1],
    by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith [hz.1], ?_⟩
  have hn := (χ.L_analytic z).analyticOrderAt_ne_zero.mpr hz.2.2
  rw [← χ.L_order_self_reflection z hz.1 hz.2.1] at hn
  exact (χ.L_analytic (1 - conj z)).analyticOrderAt_ne_zero.mp hn
noncomputable def characterZeroCopySelfReflection (χ : PrimitiveComplexCharacter) :
    CharacterZeroCopy χ ≃ CharacterZeroCopy χ := by
  let f : CharacterZeroCopy χ → CharacterZeroCopy χ := fun c =>
    ⟨(1 - conj c.val.1, c.val.2), χ.zero_self_reflection c.val.1 c.property.1, by
      unfold analyticOrderNatAt
      rw [χ.L_order_self_reflection _ c.property.1.1 c.property.1.2.1]
      exact c.property.2⟩
  apply Function.Involutive.toPerm (f := f)
  intro c
  apply Subtype.ext
  apply Prod.ext
  · change 1 - conj (1 - conj c.val.1) = c.val.1
    simp
  · rfl
noncomputable def characterZeroIndexSelfReflection (χ : PrimitiveComplexCharacter) : ℕ ≃ ℕ :=
  (faithfulCharacterZeroEquiv χ).trans
    ((characterZeroCopySelfReflection χ).trans (faithfulCharacterZeroEquiv χ).symm)
theorem characterZeroIndexSelfReflection_zeros (χ : PrimitiveComplexCharacter) (i : ℕ) :
    (actualCharacterZeros χ).zeros (characterZeroIndexSelfReflection χ i) =
      1 - conj ((actualCharacterZeros χ).zeros i) := by
  simp [actualCharacterZeros, characterZeroEnumeration,
    characterZeroIndexSelfReflection, characterZeroCopySelfReflection, Function.Involutive.toPerm]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterSelfReflection
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ComplexCharacterHadamard
namespace OAI
namespace Ostmann
open Complex Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable def characterRealZeroSum (χ : PrimitiveComplexCharacter) (s : ℂ) : ℝ :=
  ∑' i, ((s - (actualCharacterZeros χ).zeros i)⁻¹).re
theorem character_real_zero_summable (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((s - (actualCharacterZeros χ).zeros i)⁻¹).re) := by
  let Z := actualCharacterZeros χ
  have hh := character_zero_inverse_square_summable χ
  let C := 8 + 4 * (s.re - 1)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply Summable.of_nonneg_of_le
    (fun i => by rw [realZeroKernel_complex_sub]; exact realZeroKernel_nonneg (by linarith [(Z.in_strip i).2]))
    (fun i => ?_) (hh.mul_left (C * (1 + |s.im|) ^ 2))
  rw [realZeroKernel_complex_sub]
  calc
    _ ≤ C * ((1 + |s.im - (Z.zeros i).im|) ^ 2)⁻¹ :=
      real_zero_kernel_square_bound _ _ (s.re - 1) (by linarith)
        (by linarith [(Z.in_strip i).2]) (by linarith [(Z.in_strip i).1])
    _ ≤ C * ((1 + |s.im|) ^ 2 * ((1 + |(Z.zeros i).im|) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (inverse_square_shift_bound _ _) hC
    _ = _ := by dsimp [Z]; ring
theorem character_completed_partial_real_limit (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hsum : Summable (fun i => ((s - (actualCharacterZeros χ).zeros i)⁻¹).re)) :
    Tendsto (fun n : ℕ => (completedZeroPartialFraction χ ((n : ℝ) + 1) s).re)
      atTop (𝓝 (characterRealZeroSum χ s)) := by
  let Z := actualCharacterZeros χ
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh := hsum.hasSum.comp (Z.tendsto_diskIndices.comp hn)
  unfold characterRealZeroSum
  convert hh using 1 <;> try with_reducible_and_instances rfl
  funext n
  rw [completedZeroPartialFraction_index_sum χ (faithfulCharacterZeroEquiv χ), Complex.re_sum]
  rfl
theorem character_real_zero_self_reflection (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((1 - conj s - (actualCharacterZeros χ).zeros i)⁻¹).re) ∧
      characterRealZeroSum χ (1 - conj s) = -characterRealZeroSum χ s := by
  have he (i : ℕ) : ((1 - conj s - (actualCharacterZeros χ).zeros i)⁻¹).re =
      -((s - (actualCharacterZeros χ).zeros (characterZeroIndexSelfReflection χ i))⁻¹).re := by
    rw [characterZeroIndexSelfReflection_zeros]
    have ha : s - (1 - conj ((actualCharacterZeros χ).zeros i)) =
        -conj (1 - conj s - (actualCharacterZeros χ).zeros i) := by simp; ring
    rw [ha, inv_neg, Complex.neg_re, neg_neg, ← map_inv₀, Complex.conj_re]
  have hsum := character_real_zero_summable χ s hs hs2
  constructor
  · simpa only [he, Function.comp_def] using
      (hsum.comp_injective (characterZeroIndexSelfReflection χ).injective).neg
  · unfold characterRealZeroSum
    simp_rw [he]
    rw [tsum_neg]
    congr 1
    exact (characterZeroIndexSelfReflection χ).tsum_eq
      (fun i => ((s - (actualCharacterZeros χ).zeros i)⁻¹).re)
theorem complex_character_hadamard_identity (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    characterRealZeroSum χ s = (logDeriv χ.completed s).re +
      (1 / 2) * Real.log χ.modulus := by
  have hp := character_completed_partial_real_limit χ s (character_real_zero_summable χ s hs hs2)
  obtain ⟨hn, heq⟩ := character_real_zero_self_reflection χ s hs hs2
  have hm := character_completed_partial_real_limit χ (1 - conj s) hn
  have hc := completed_partial_fraction_difference_tendsto χ (1 - conj s) s
    (χ.completed_ne_zero_left _ (by simp; linarith)) (χ.completed_ne_zero_right _ hs.le)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hlim : characterRealZeroSum χ s - characterRealZeroSum χ (1 - conj s) =
      (logDeriv χ.completed s - logDeriv χ.completed (1 - conj s)).re := by
    apply tendsto_nhds_unique (hp.sub hm)
    simpa only [Function.comp_def, Complex.sub_re] using hr
  rw [heq, χ.completed_logDeriv_self_reflection s hs.le] at hlim
  simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.log_re, Complex.norm_natCast] at hlim
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ComplexCharacterHadamard
section M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_Gamma_DigammaSeries
section
open Filter Topology Finset Nat
namespace Complex
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl
lemma sum_inv_natCast_add_one_real (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹ = ((harmonic n : ℚ) : ℝ) := by
  rw [harmonic]
  push_cast
  rfl
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf
lemma norm_inv_add_one_sub_inv_le' {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ 2 / (a * ((m : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hinv : ((m : ℝ) + 1)⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hinv2 : ‖z + m‖⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hnorm_zm
  calc ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖
      ≤ ‖((m : ℂ) + 1)⁻¹‖ + ‖(z + m)⁻¹‖ := norm_sub_le _ _
    _ = ((m : ℝ) + 1)⁻¹ + ‖z + m‖⁻¹ := by
        rw [norm_inv, norm_inv, norm_natCast_add_one]
    _ ≤ 2 / (a * ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv]
        linarith
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    have he : ∀ n, ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
      fun n => Finset.sum_range_sub' a n
    simp only [he]
    simpa using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2
lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + N := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  set u : ℕ → ℝ := fun i => ((i : ℝ) + N)⁻¹ with hu_def
  have h0 : Tendsto u atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hdiff : ∀ i : ℕ, u i - u (i + 1) = (((i : ℝ) + N) * ((i : ℝ) + 1 + N))⁻¹ := by
    intro i
    simp only [hu_def]
    have h1 : ((i : ℝ) + N) ≠ 0 := (hpos i).ne'
    have h2 : ((i : ℝ) + 1 + N) ≠ 0 := by
      have := hpos i
      intro h
      linarith
    push_cast
    rw [inv_sub_inv h1 h2]
    have e1 : (i : ℝ) + 1 + N - ((i : ℝ) + N) = 1 := by ring
    rw [e1, one_div]
  have hsumu : Summable (fun i : ℕ => u i - u (i + 1)) := by
    apply Summable.of_nonneg_of_le (f := fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) ?_ ?_
      summable_one_div_natCast_add_one_sq
    · intro i
      rw [hdiff i]
      positivity
    · intro i
      rw [hdiff i, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  have htel := hasSum_sub_succ_of_tendsto_zero h0 hsumu
  have hu0 : u 0 = (N : ℝ)⁻¹ := by
    simp only [hu_def]
    norm_num
  have hsumL : Summable (fun i : ℕ => 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq
  have hcomp : ∀ i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ u i - u (i + 1) := by
    intro i
    rw [hdiff i, ← one_div]
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 : (0 : ℝ) < ((i : ℝ) + N) * ((i : ℝ) + 1 + N) := by
      have := hpos i
      nlinarith
    push_cast
    apply one_div_le_one_div_of_le h4
    nlinarith
  calc ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2
      ≤ ∑' i : ℕ, (u i - u (i + 1)) := hsumL.tsum_le_tsum hcomp htel.summable
    _ = u 0 := htel.tsum_eq
    _ = (N : ℝ)⁻¹ := hu0
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ := by
    have hexp := hkey.cexp
    rw [hEq z₀ hz₀s] at hexp
    exact hexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hz₀
    simp only [neg_re, natCast_re] at hz₀
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv, mul_div_cancel_left₀ _ (Gamma_ne_zero hne)]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  have ht : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      = digamma z₀ + Real.eulerMascheroniConstant := by
    rw [hdig]
    ring
  exact ht ▸ hsm.hasSum
theorem hasSum_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (digamma z + Real.eulerMascheroniConstant) := by
  suffices h : HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) by
    have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        = fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ := by
      funext m
      rw [one_div, one_div, add_comm (m : ℂ) z]
    rw [e]
    exact h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℝ) < z.re :=
    ⟨⌈-z.re⌉₊ + 1, by have := Nat.le_ceil (-z.re); push_cast; linarith⟩
  induction N generalizing z with
  | zero =>
    apply hasSum_digamma_of_re_pos
    simpa using hN
  | succ N ih =>
    by_cases hcase : -(N : ℝ) < z.re
    · exact ih hz hcase
    ·
      have hz1 : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := by
        intro n hcon
        apply hz (n + 1)
        push_cast
        linear_combination hcon
      have hre1 : -(N : ℝ) < (z + 1).re := by
        rw [add_re, one_re]
        push_cast at hN
        linarith
      have hih := ih hz1 hre1
      rw [digamma_apply_add_one z hz] at hih
      have hzm : ∀ n : ℕ, z + (n : ℂ) ≠ 0 := fun n hcon => hz n (by linear_combination hcon)
      have hnorm_lb : ∀ n : ℕ, (n : ℝ) - ‖z‖ ≤ ‖z + n‖ := by
        intro n
        have h := norm_sub_norm_le (n : ℂ) (-z)
        rw [sub_neg_eq_add, norm_neg, norm_natCast] at h
        rw [show z + (n : ℂ) = (n : ℂ) + z from add_comm _ _]
        exact h
      have ha0 : Tendsto (fun n : ℕ => (z + (n : ℂ))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        apply Filter.Tendsto.inv_tendsto_atTop
        apply tendsto_atTop_mono hnorm_lb
        have h := tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop
        exact h.congr fun n => by ring
      have hts : Summable (fun n : ℕ => (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹) := by
        apply Summable.of_norm_bounded_eventually_nat
          (g := fun n : ℕ => 4 * (1 / ((n : ℝ) + 1) ^ 2))
          (summable_one_div_natCast_add_one_sq.mul_left _)
        filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖ + 1⌉₊] with n hn
        have hnR : 2 * ‖z‖ + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
        have hb1 : ((n : ℝ) + 1) / 2 ≤ ‖z + n‖ := le_trans (by linarith) (hnorm_lb n)
        have hb2 : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ := by
          refine le_trans ?_ (hnorm_lb (n + 1))
          push_cast
          linarith
        have hid : (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹
            = ((z + n) * (z + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
          have h1 := hzm n
          have h2 := hzm (n + 1)
          field_simp
          push_cast
          ring
        rw [hid, norm_inv, norm_mul,
          show (4 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)
            = ((((n : ℝ) + 1) / 2) * (((n : ℝ) + 1) / 2))⁻¹ by field_simp; ring]
        gcongr
      have htel := hasSum_sub_succ_of_tendsto_zero ha0 hts
      simp only [Nat.cast_zero, add_zero] at htel
      have hfin := hih.sub htel
      have e2 : (fun n : ℕ => (((n : ℂ) + 1)⁻¹ - (z + 1 + n)⁻¹)
            - ((z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹))
          = fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹ := by
        funext n
        push_cast
        ring
      rw [e2] at hfin
      convert! hfin using 1
      ring
theorem digamma_eq_tsum {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    digamma z = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) := by
  rw [(hasSum_digamma hz).tsum_eq]
  ring
theorem continuousOn_digamma_of_re_ge_norm_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn digamma ({z : ℂ | a ≤ z.re} ∩ {z : ℂ | ‖z‖ ≤ R}) := by
  set s : Set ℂ := {z : ℂ | a ≤ z.re} ∩ {z : ℂ | ‖z‖ ≤ R}
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hseries : ContinuousOn
      (fun z : ℂ => ∑' m : ℕ, (1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + z))) s := by
    refine continuousOn_tsum
      (f := fun m (z : ℂ) => 1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + z))
      (u := fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) ?hf hu ?hbound
    · intro m
      have hden : ContinuousOn (fun z : ℂ => ((m : ℂ) + z)⁻¹) s := by
        refine (continuousOn_const.add continuousOn_id).inv₀ ?_
        intro z hz hzero
        change (m : ℂ) + z = 0 at hzero
        have hza : a ≤ z.re := hz.1
        have hzpos : 0 < (((m : ℂ) + z) : ℂ).re := by
          rw [add_re, natCast_re]
          have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
          linarith [ha, hza, hm_nonneg]
        rw [hzero] at hzpos
        norm_num at hzpos
      simpa only [one_div] using continuousOn_const.fun_sub hden
    · intro m z hz
      have h := norm_inv_add_one_sub_inv_le ha ha1 hz.1 hz.2 m
      simpa [one_div, add_comm] using h
  exact (continuousOn_const.add hseries).congr fun z hz => by
    exact digamma_eq_tsum fun n hzn => by
      have hre := congrArg Complex.re hzn
      have hza : a ≤ z.re := hz.1
      have hzpos : 0 < z.re := lt_of_lt_of_le ha hz.1
      have hre' : z.re = -(n : ℝ) := by
        simpa using hre
      have hn : 0 ≤ (n : ℝ) := by positivity
      linarith
theorem continuousAt_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    ContinuousAt digamma z₀ := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := by
    rw [ha_def]
    exact lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := by
    rw [ha_def]
    exact min_le_right _ _
  have hcont := continuousOn_digamma_of_re_ge_norm_le (a := a) (R := R) ha ha1
  have hs_mem :
      ({z : ℂ | a ≤ z.re} ∩ {z : ℂ | ‖z‖ ≤ R}) ∈ 𝓝 z₀ := by
    have hopen : IsOpen ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hzopen : z₀ ∈ ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) := by
      constructor
      · have hale : a ≤ z₀.re / 2 := by
          rw [ha_def]
          exact min_le_left _ _
        exact lt_of_le_of_lt hale (by linarith)
      · rw [hR_def]
        exact lt_add_of_pos_right ‖z₀‖ (by norm_num : (0 : ℝ) < 1)
    exact mem_of_superset (hopen.mem_nhds hzopen) fun z hz => by
      have hleft : a < z.re := hz.1
      have hright : ‖z‖ < R := hz.2
      constructor
      · exact le_of_lt hleft
      · exact le_of_lt hright
  exact hcont.continuousAt hs_mem
theorem differentiableOn_digamma_of_re_gt_norm_lt {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    DifferentiableOn ℂ digamma ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) := by
  set s : Set ℂ := {z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hseries : DifferentiableOn ℂ
      (fun z : ℂ => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)) s := by
    refine (differentiableOn_const (-(Real.eulerMascheroniConstant : ℂ))).add ?_
    refine differentiableOn_tsum_of_summable_norm hu ?hterm hs_open ?hbound
    · intro m z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      have hden : z + (m : ℂ) ≠ 0 := by
        intro hzero
        have hza : a < z.re := hz.1
        have hpos : 0 < (z + (m : ℂ)).re := by
          rw [add_re, natCast_re]
          have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
          linarith [hza, hm_nonneg]
        rw [hzero] at hpos
        norm_num at hpos
      have hc : DifferentiableAt ℂ (fun _ : ℂ => (((m : ℂ) + 1)⁻¹ : ℂ)) z :=
        differentiableAt_const _
      have hinv : DifferentiableAt ℂ (fun w : ℂ => (w + (m : ℂ))⁻¹) z :=
        (differentiableAt_id.add_const (m : ℂ)).inv hden
      simpa [one_div, add_comm] using hc.sub hinv
    · intro m z hz
      exact norm_inv_add_one_sub_inv_le ha ha1 (le_of_lt hz.1) (le_of_lt hz.2) m
  refine hseries.congr fun z hz => ?_
  have hpoles : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n hzn
    have hre := congrArg Complex.re hzn
    simp only [neg_re, natCast_re] at hre
    have hzpos : 0 < z.re := lt_trans ha hz.1
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  rw [digamma_eq_tsum hpoles]
  congr 1
  apply tsum_congr
  intro n
  rw [one_div, one_div, add_comm z (n : ℂ)]
theorem differentiableAt_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    DifferentiableAt ℂ digamma z₀ := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := by
    rw [ha_def]
    exact lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := by
    rw [ha_def]
    exact min_le_right _ _
  have hdiff := differentiableOn_digamma_of_re_gt_norm_lt (a := a) (R := R) ha ha1
  have hs_mem :
      ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) ∈ 𝓝 z₀ := by
    have hopen : IsOpen ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hzopen : z₀ ∈ ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) := by
      constructor
      · have hale : a ≤ z₀.re / 2 := by
          rw [ha_def]
          exact min_le_left _ _
        exact lt_of_le_of_lt hale (by linarith)
      · rw [hR_def]
        exact lt_add_of_pos_right ‖z₀‖ (by norm_num : (0 : ℝ) < 1)
    exact hopen.mem_nhds hzopen
  exact hdiff.differentiableAt hs_mem
set_option maxHeartbeats 1000000 in
theorem exists_norm_digamma_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖digamma z‖ ≤ C * Real.log (|z.im| + 2) := by
  set c : ℝ := min a 1 with hc_def
  have hc : 0 < c := lt_min ha one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := |Real.eulerMascheroniConstant| + 2 / c + (|b| + 2) / c with hD_def
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D / Real.log 2 + 2 / c, ?_, fun z hza hzb => ?_⟩
  · have h1 : 0 ≤ D / Real.log 2 := div_nonneg hD0 hlog2.le
    have h2 : 0 < 2 / c := by positivity
    linarith
  have hre : 0 < z.re := lt_of_lt_of_le ha hza
  have hzc : c ≤ z.re := le_trans (min_le_left _ _) hza
  have hb0 : 0 < b := lt_of_lt_of_le hre hzb
  have hpoles : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n h
    rw [h] at hre
    simp only [neg_re, natCast_re] at hre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsum : HasSum (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) := by
    have h := hasSum_digamma hpoles
    have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        = fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ := by
      funext m
      rw [one_div, one_div, add_comm (m : ℂ) z]
    rwa [e] at h
  set N : ℕ := ⌈|z.im|⌉₊ + 1 with hN_def
  have him0 : (0 : ℝ) ≤ |z.im| := abs_nonneg _
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNim : |z.im| ≤ (N : ℝ) := by
    rw [hN_def]
    push_cast
    have := Nat.le_ceil |z.im|
    linarith
  have hNle : (N : ℝ) ≤ |z.im| + 2 := by
    rw [hN_def]
    push_cast
    have := Nat.ceil_lt_add_one him0
    linarith
  set L : ℝ := Real.log (|z.im| + 2) with hL_def
  have hL2 : Real.log 2 ≤ L := by
    rw [hL_def]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hmaj : Summable (fun m : ℕ => (‖z‖ + 1) / (c * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((‖z‖ + 1) / c)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hnormsum : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => norm_inv_add_one_sub_inv_le hc hc1 hzc (le_refl ‖z‖) n) hmaj
  have hhead : ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
      ≤ 2 / c + 2 / c * L := by
    calc ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
        ≤ ∑ n ∈ Finset.range N, 2 / (c * ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun n _ => norm_inv_add_one_sub_inv_le' hc hc1 hzc n
      _ = 2 / c * ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by rw [← div_div, div_eq_mul_inv]
      _ = 2 / c * ((harmonic N : ℚ) : ℝ) := by rw [sum_inv_natCast_add_one_real]
      _ ≤ 2 / c * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
      _ ≤ 2 / c * (1 + L) := by
          have h3 : Real.log N ≤ L := by
            rw [hL_def]
            exact Real.log_le_log hNpos hNle
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / c + 2 / c * L := by ring
  have hshift_norm : Summable (fun i : ℕ => ‖(((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹‖) :=
    (summable_nat_add_iff N).mpr hnormsum
  have hshift_maj : Summable (fun i : ℕ => (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2)) :=
    (summable_nat_add_iff N).mpr hmaj
  have htail : ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
      ≤ (b + 2) / c := by
    have hz_norm : ‖z‖ ≤ b + |z.im| := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
      have h2 : |z.re| = z.re := abs_of_pos hre
      linarith
    have hN_key : ‖z‖ + 1 ≤ (b + 2) * (N : ℝ) := by
      have h1 : b * 1 ≤ b * (N : ℝ) := mul_le_mul_of_nonneg_left hN1R hb0.le
      have h2 : (b + 2) * (N : ℝ) = b * N + 2 * N := by ring
      rw [h2]
      linarith
    calc ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
        ≤ ∑' i : ℕ, ‖(((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹‖ :=
          norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' i : ℕ, (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
          hshift_norm.tsum_le_tsum
            (fun i => norm_inv_add_one_sub_inv_le hc hc1 hzc (le_refl ‖z‖) (i + N)) hshift_maj
      _ = (‖z‖ + 1) / c * ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 := by
          rw [← tsum_mul_left]
          exact tsum_congr fun i => by rw [mul_one_div, div_div]
      _ ≤ (‖z‖ + 1) / c * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (tsum_one_div_natCast_add_add_one_sq_le hN1)
            (by positivity)
      _ = ((‖z‖ + 1) * (N : ℝ)⁻¹) / c := by ring
      _ ≤ (b + 2) / c := by
          have h2 : (‖z‖ + 1) * (N : ℝ)⁻¹ ≤ b + 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hNpos]
            linarith
          gcongr
  have hsplit : (∑ n ∈ Finset.range N, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹))
      + ∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)
      = ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) :=
    hsum.summable.sum_add_tsum_nat_add N
  have h5 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)‖
      ≤ (2 / c + 2 / c * L) + (b + 2) / c := by
    rw [← hsplit]
    refine le_trans (norm_add_le _ _) ?_
    exact _root_.add_le_add (le_trans (norm_sum_le _ _) hhead) htail
  have hdig_eq : digamma z = (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹))
      - (Real.eulerMascheroniConstant : ℂ) := by
    rw [hsum.tsum_eq]
    ring
  have h7 : ‖digamma z‖
      ≤ |Real.eulerMascheroniConstant| + ((2 / c + 2 / c * L) + (b + 2) / c) := by
    rw [hdig_eq]
    refine le_trans (norm_sub_le _ _) ?_
    have h8 : ‖((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ = |Real.eulerMascheroniConstant| := by
      rw [norm_real, Real.norm_eq_abs]
    rw [h8]
    linarith [h5]
  have habs : D ≤ D / Real.log 2 * L := by
    calc D = D / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ D / Real.log 2 * L :=
          mul_le_mul_of_nonneg_left hL2 (div_nonneg hD0 hlog2.le)
  have hb_abs : (b + 2) / c ≤ (|b| + 2) / c := by
    gcongr
    exact le_abs_self b
  have hexpand : (D / Real.log 2 + 2 / c) * L = D / Real.log 2 * L + 2 / c * L := by ring
  rw [hexpand]
  linarith [h7, habs, hb_abs]
theorem exists_norm_digamma_div_two_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖digamma (w / 2)‖ ≤ C * Real.log (|w.im| + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_digamma_le_log (a := a / 2) (b := b / 2) (by linarith)
  refine ⟨C, hC, fun w hwa hwb => ?_⟩
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hre2 : (w / 2).re = w.re / 2 := by rw [h2, div_ofReal_re]
  have him2 : (w / 2).im = w.im / 2 := by rw [h2, div_ofReal_im]
  have h := hbound (w / 2) (by rw [hre2]; linarith) (by rw [hre2]; linarith)
  refine le_trans h ?_
  have him_le : |(w / 2).im| + 2 ≤ |w.im| + 2 := by
    rw [him2, abs_div]
    have h4 : (0 : ℝ) ≤ |w.im| := abs_nonneg _
    have h5 : |(2 : ℝ)| = 2 := by norm_num
    rw [h5]
    linarith
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) him_le) hC.le
end Complex
end
end M_PrimeNumberTheoremAnd_Mathlib_Analysis_SpecialFunctions_Gamma_DigammaSeries
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LogarithmicGammaBound
namespace OAI
namespace Ostmann
open Complex
theorem gammaReal_logarithmic_bound : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ,
    1 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv Complex.Gammaℝ s‖ ≤ B * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, hb⟩ := Complex.exists_norm_digamma_div_two_le_log
    (a := 1) (b := 3) (by norm_num)
  let D := |Real.log Real.pi| / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C + D + 1, by positivity, ?_⟩
  intro s hs hs'
  have hregular : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hn
    have hh := congrArg Complex.re hn
    simp only [div_ofNat_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlogpos : 0 < Real.log (|s.im| + 2) := hlog2.trans_le hlog
  have hDlog : |Real.log Real.pi| ≤ D * Real.log (|s.im| + 2) := by
    have hm := mul_le_mul_of_nonneg_left hlog hD
    dsimp [D] at hm
    rwa [div_mul_cancel₀ _ hlog2.ne'] at hm
  have hpi : ‖Complex.log (Real.pi : ℂ)‖ = |Real.log Real.pi| := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
  rw [gammaReal_logDeriv s hregular, norm_div, norm_ofNat]
  have hh := (norm_sub_le (Complex.digamma (s / 2)) (Complex.log (Real.pi : ℂ))).trans
    (add_le_add (hb s hs hs') (le_refl _))
  rw [hpi] at hh
  change ‖Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)‖ / 2 ≤ _
  nlinarith
theorem characterGamma_logarithmic_bound : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ.character) s‖ ≤
        B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := gammaReal_logarithmic_bound
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs'
  by_cases he : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    exact hb s hs.le (by linarith)
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := s)
      (gammaReal_analyticAt_pos (s + 1) (by simp; linarith)).differentiableAt
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa using hb (s + 1) (by simp; linarith) (by simp; linarith)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LogarithmicGammaBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterHadamardBounds
namespace OAI
namespace Ostmann
open Complex
 theorem character_real_zero_sum_nonneg (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) : 0 ≤ characterRealZeroSum χ s := by
  apply tsum_nonneg
  intro i
  rw [realZeroKernel_complex_sub]
  exact realZeroKernel_nonneg (by linarith [((actualCharacterZeros χ).in_strip i).2])
theorem character_real_zero_term_le (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) (i : ℕ) :
    ((s - (actualCharacterZeros χ).zeros i)⁻¹).re ≤ characterRealZeroSum χ s := by
  exact (character_real_zero_summable χ s hs hs2).le_tsum i (fun j _ => by
    rw [realZeroKernel_complex_sub]
    exact realZeroKernel_nonneg (by linarith [((actualCharacterZeros χ).in_strip j).2]))
theorem exists_character_zero_sum_log_bound : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      characterRealZeroSum χ s ≤ (logDeriv χ.L s).re +
        (1 / 2) * Real.log χ.modulus + B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := characterGamma_logarithmic_bound
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs2
  rw [complex_character_hadamard_identity χ s hs hs2,
    χ.completed_logDeriv_eq_add s hs.le, Complex.add_re]
  have hh := (Complex.re_le_norm _).trans (hb χ s hs hs2)
  linarith
theorem exists_character_logDeriv_real_lower : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      -(1 / 2) * Real.log χ.modulus - B * Real.log (|s.im| + 2) ≤
        (logDeriv χ.L s).re := by
  obtain ⟨B, hB, hb⟩ := exists_character_zero_sum_log_bound
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs2
  have hh := hb χ s hs hs2
  have hn := character_real_zero_sum_nonneg χ s hs
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterHadamardBounds
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ImprimitiveEulerBound
namespace OAI
namespace Ostmann
open Complex Filter
open scoped BigOperators Topology
noncomputable def imprimitiveEulerFactor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (p : ℕ) (s : ℂ) : ℂ := 1 - χ p * (p : ℂ) ^ (-s)
noncomputable def imprimitiveEulerProduct {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (s : ℂ) : ℂ := ∏ p ∈ N.primeFactors, imprimitiveEulerFactor χ p s
theorem euler_tail_norm_le_half {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖χ p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ ‖(p : ℂ) ^ (-s)‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ = (p : ℝ) ^ (-s.re) := by rw [Complex.norm_natCast_cpow_of_pos hp.pos]; simp
    _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
theorem imprimitiveEulerFactor_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) : imprimitiveEulerFactor χ p s ≠ 0 := by
  intro h
  have hh := euler_tail_norm_le_half χ hp s hs
  have he : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hh
  norm_num at hh
theorem imprimitiveEulerFactor_hasDeriv {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) :
    HasDerivAt (imprimitiveEulerFactor χ p)
      ((χ p * (p : ℂ) ^ (-s)) * Complex.log (p : ℂ)) s := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh := (((hasDerivAt_id s).neg).const_cpow (.inl hn)).const_mul (χ p) |>.const_sub 1
  change HasDerivAt (fun x : ℂ => 1 - χ p * (p : ℂ) ^ (-x)) _ s
  convert hh using 1 <;> (try with_reducible_and_instances rfl) <;> (try dsimp)
  ring
theorem imprimitiveEulerFactor_logDeriv_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (imprimitiveEulerFactor χ p) s‖ ≤ Real.log p := by
  let u := χ p * (p : ℂ) ^ (-s)
  have hu : ‖u‖ ≤ 1 / 2 := euler_tail_norm_le_half χ hp s hs
  have hden : 0 < ‖1 - u‖ := norm_pos_iff.mpr (imprimitiveEulerFactor_ne_zero χ hp s hs)
  have hcomp : ‖u‖ ≤ ‖1 - u‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at hh
    linarith
  have hlog : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
  rw [logDeriv_apply, (imprimitiveEulerFactor_hasDeriv χ hp s).deriv, norm_div, norm_mul, hlog]
  apply (div_le_iff₀ hden).mpr
  change ‖u‖ * Real.log p ≤ Real.log p * ‖1 - u‖
  have hplog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  nlinarith [mul_le_mul_of_nonneg_right hcomp hplog]
theorem imprimitiveEulerProduct_logDeriv_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 0 < N) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (imprimitiveEulerProduct χ N) s‖ ≤ Real.log N := by
  have he : logDeriv (imprimitiveEulerProduct χ N) s =
      ∑ p ∈ N.primeFactors, logDeriv (imprimitiveEulerFactor χ p) s := by
    unfold imprimitiveEulerProduct
    rw [logDeriv_fun_prod]
    · intro p hp
      exact imprimitiveEulerFactor_ne_zero χ (Nat.prime_of_mem_primeFactors hp) s hs
    · intro p hp
      exact (imprimitiveEulerFactor_hasDeriv χ (Nat.prime_of_mem_primeFactors hp) s).differentiableAt
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun p hp =>
    imprimitiveEulerFactor_logDeriv_bound χ (Nat.prime_of_mem_primeFactors hp) s hs)).trans
  exact sum_log_prime_divisors_le _ hN (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => Nat.dvd_of_mem_primeFactors hp)
theorem logDeriv_changeLevel_bound {q N : ℕ} [NeZero q] [NeZero N]
    (χ : DirichletCharacter ℂ q) (hN : q ∣ N) (s : ℂ) (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hN χ)) s -
      logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ Real.log N := by
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hN χ) =ᶠ[𝓝 s]
      (DirichletCharacter.LFunction χ) * imprimitiveEulerProduct χ N := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact DirichletCharacter.LFunction_changeLevel hN χ (.inr (by intro h; simp [h] at hz))
  have hprod : imprimitiveEulerProduct χ N s ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun p hp => imprimitiveEulerFactor_ne_zero χ (Nat.prime_of_mem_primeFactors hp) s hs.le)
  have hprodD : DifferentiableAt ℂ (imprimitiveEulerProduct χ N) s :=
    DifferentiableAt.fun_finsetProd (fun p hp =>
      (imprimitiveEulerFactor_hasDeriv χ (Nat.prime_of_mem_primeFactors hp) s).differentiableAt)
  have hl := (logDeriv_congr_nhds he).self_of_nhds
  rw [logDeriv_mul_pi s (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (.inr (by intro h; simp [h] at hs)) hs.le) hprod
    (DirichletCharacter.differentiableAt_LFunction χ s (.inl (by intro h; simp [h] at hs))) hprodD] at hl
  rw [hl, add_sub_cancel_left]
  exact imprimitiveEulerProduct_logDeriv_bound χ N (NeZero.pos N) s hs.le
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ImprimitiveEulerBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_NonprincipalLogDerivative
namespace OAI
namespace Ostmann
open Complex
noncomputable def primitiveOfNonprincipal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : PrimitiveComplexCharacter where
  modulus := χ.conductor
  positive := Nat.pos_of_ne_zero χ.conductor_ne_zero
  character := χ.primitiveCharacter
  primitive := χ.primitiveCharacter_isPrimitive
  nontrivial := by
    intro he
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, he, DirichletCharacter.changeLevel_one]
theorem primitiveOfNonprincipal_logDeriv_difference {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction χ) s -
      logDeriv (primitiveOfNonprincipal χ hχ).L s‖ ≤ Real.log q := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hh := logDeriv_changeLevel_bound χ.primitiveCharacter χ.conductor_dvd_level s hs
  rw [χ.changeLevel_primitiveCharacter] at hh
  exact hh
theorem exists_nonprincipal_logDeriv_real_lower : ∃ B : ℝ, 0 < B ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
        -(3 / 2) * Real.log q - B * Real.log (|s.im| + 2) ≤
          (logDeriv (DirichletCharacter.LFunction χ) s).re := by
  obtain ⟨B, hB, hb⟩ := exists_character_logDeriv_real_lower
  refine ⟨B, hB, ?_⟩
  intro q _ χ hχ s hs hs2
  have hprimitive := hb (primitiveOfNonprincipal χ hχ) s hs hs2
  have herr := primitiveOfNonprincipal_logDeriv_difference χ hχ s hs
  have hre := Complex.re_le_norm (-(logDeriv (DirichletCharacter.LFunction χ) s -
    logDeriv (primitiveOfNonprincipal χ hχ).L s))
  rw [Complex.neg_re, Complex.sub_re, norm_neg] at hre
  have hlog : Real.log χ.conductor ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
  change -(1 / 2) * Real.log χ.conductor - B * Real.log (|s.im| + 2) ≤ _ at hprimitive
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_NonprincipalLogDerivative
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LowHeightArchimedean
namespace OAI
namespace Ostmann
open Complex Set
 theorem gammaReal_logDeriv_rectangle_bound : ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 → |z.im| ≤ 2 →
      ‖logDeriv Complex.Gammaℝ z‖ ≤ C := by
  let K : Set ℂ := Icc (1 : ℝ) 3 ×ℂ Icc (-2 : ℝ) 2
  have hc : ContinuousOn (logDeriv Complex.Gammaℝ) K := by
    intro z hz
    have hzpos : 0 < z.re := by have := hz.1.1; linarith
    have ha := gammaReal_analyticAt_pos z hzpos
    exact (ha.deriv.div ha (Complex.Gammaℝ_ne_zero_of_re_pos hzpos)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro z hz hz' hi
  exact (hC z ⟨⟨hz, hz'⟩, abs_le.mp hi⟩).trans (by linarith [le_abs_self C])
theorem characterGamma_low_height_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ.character) s‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := gammaReal_logDeriv_rectangle_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs' hi
  by_cases he : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    exact hb s hs.le (by linarith) hi
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := s)
      (gammaReal_analyticAt_pos (s + 1) (by simp; linarith)).differentiableAt
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa using hb (s + 1) (by simp; linarith) (by simp; linarith) (by simpa using hi)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LowHeightArchimedean
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LowHeightZeroBounds
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators
theorem shifted_real_zero_term_le (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) (i : ℕ) :
    ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re ≤ shiftedRealCharacterZeroSum χ s := by
  exact (shifted_real_zero_summable χ s hs hs2).le_tsum i (fun j _ => by
    rw [realZeroKernel_complex_sub]
    exact realZeroKernel_nonneg (by linarith [((realCharacterActualZeros χ).in_strip j).2]))
theorem shifted_real_zero_pair_le (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) (i j : ℕ) (hij : i ≠ j) :
    ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re +
      ((s - (realCharacterActualZeros χ).zeros j)⁻¹).re ≤ shiftedRealCharacterZeroSum χ s := by
  have hh := (shifted_real_zero_summable χ s hs hs2).sum_le_tsum {i,j} (fun k _ => by
    rw [realZeroKernel_complex_sub]
    exact realZeroKernel_nonneg (by linarith [((realCharacterActualZeros χ).in_strip k).2]))
  simpa only [Finset.sum_pair hij, shiftedRealCharacterZeroSum] using hh
theorem exists_low_height_zero_sum_error : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveRealCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      shiftedRealCharacterZeroSum χ s ≤ (logDeriv χ.L s).re +
        (1 / 2) * Real.log χ.modulus + C := by
  obtain ⟨C, hC, hb⟩ := characterGamma_low_height_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs2 hi
  rw [shifted_real_hadamard_identity χ s hs hs2,
    χ.asComplex.completed_logDeriv_eq_add s hs.le, PrimitiveRealCharacter.asComplex_L,
    Complex.add_re]
  have hh := (Complex.re_le_norm _).trans (hb χ.asComplex s hs hs2 hi)
  linarith
theorem exists_real_zero_sum_upper : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveRealCharacter) (s : ℝ), 1 < s → s ≤ 2 →
      shiftedRealCharacterZeroSum χ (s : ℂ) ≤ 1 / (s - 1) +
        (1 / 2) * Real.log χ.modulus + C := by
  obtain ⟨C, hC, hb⟩ := exists_low_height_zero_sum_error
  obtain ⟨D, hD, hd⟩ := exists_dirichlet_logDerivative_bound
  refine ⟨C + D, by positivity, ?_⟩
  intro χ s hs hs2
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hh := hb χ (s : ℂ) hs hs2 (by simp)
  have hnorm := hd χ.modulus χ.complexCharacter s hs hs2
  change ‖logDeriv χ.L (s : ℂ)‖ ≤ _ at hnorm
  have hre := (Complex.re_le_norm _).trans hnorm
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LowHeightZeroBounds
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterTrigonometric
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators
theorem real_character_unit_polynomial (a : ℝ) (ha : |a| ≤ 1) (u : ℂ)
    (hu : ‖u‖ = 1) : 0 ≤ 3 + 4 * a * u.re + (u * u).re := by
  have hsq := Complex.sq_norm u
  rw [hu] at hsq
  simp only [one_pow, Complex.normSq_apply] at hsq
  rw [Complex.mul_re]
  rcases le_total 0 u.re with hr | hr
  · have hm := mul_nonneg (show 0 ≤ a + 1 by linarith [(abs_le.mp ha).1]) hr
    nlinarith [sq_nonneg (u.re - 1)]
  · have hm := mul_nonneg (show 0 ≤ 1 - a by linarith [(abs_le.mp ha).2]) (neg_nonneg.mpr hr)
    nlinarith [sq_nonneg (u.re + 1)]
theorem LSeries_term_vertical (c : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) (σ t : ℝ) :
    LSeries.term c ((σ : ℂ) + (t : ℂ) * I) n =
      c n * ((n : ℝ) ^ (-σ) : ℝ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [show -((σ : ℂ) + (t : ℂ) * I) = (-(σ : ℝ) : ℂ) + (-(t : ℂ) * I) by ring,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  have hr : (n : ℂ) ^ (-(σ : ℂ)) = ((n : ℝ) ^ (-σ) : ℝ) := by
    simpa using (Complex.ofReal_cpow (Nat.cast_nonneg n) (-σ)).symm
  rw [hr]
  ring
theorem real_character_trigonometric_term_nonneg (χ : PrimitiveRealCharacter) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I) n).re +
      (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n).re := by
  by_cases hn : n = 0
  · subst n; simp
  let u : ℂ := (n : ℂ) ^ (-(t : ℂ) * I)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  have ha : |χ.character n| ≤ 1 := by simpa [Real.norm_eq_abs] using χ.character.norm_le_one n
  have hp := real_character_unit_polynomial (χ.character n) ha u hu
  have hb : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase : (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * I) = u * u := by
    rw [show -((2 * t : ℝ) : ℂ) * I = -(t : ℂ) * I + -(t : ℂ) * I by push_cast; ring]
    exact Complex.cpow_add _ _ (by exact_mod_cast hn)
  have hzero := LSeries_term_vertical (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) n hn σ 0
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one, add_zero] at hzero
  rw [hzero, LSeries_term_vertical _ n hn, LSeries_term_vertical _ n hn, hphase]
  simp only [PrimitiveRealCharacter.complexCharacter, MulChar.ringHomComp_apply,
    Complex.ofRealHom_eq_coe, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero]
  change 0 ≤ 3 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) +
    4 * (χ.character n * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * u.re) +
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (u * u).re
  convert mul_nonneg hb hp using 1 <;> try with_reducible_and_instances rfl
  ring
theorem real_character_trigonometric_sum_nonneg (χ : PrimitiveRealCharacter)
    (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I)).re +
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have h0 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have h1 := χ.complexCharacter.LSeriesSummable_twist_vonMangoldt
    (s := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  change LSeriesSummable (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ))
    ((σ : ℂ) + (t : ℂ) * I) at h1
  have h2 := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ)
  have hh := tsum_nonneg (L := SummationFilter.unconditional ℕ)
    (real_character_trigonometric_term_nonneg χ σ t)
  have h0r := (Complex.hasSum_re h0.hasSum).summable
  have h1r := (Complex.hasSum_re h1.hasSum).summable
  have h2r := (Complex.hasSum_re h2.hasSum).summable
  rw [Summable.tsum_add ((h0r.mul_left 3).add (h1r.mul_left 4)) h2r,
    Summable.tsum_add (h0r.mul_left 3) (h1r.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← Complex.re_tsum h0, ← Complex.re_tsum h1, ← Complex.re_tsum h2] at hh
  exact hh
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterTrigonometric
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ComplexCharacterTrigonometric
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators
theorem complex_character_polynomial_nonneg (v : ℂ) (hv : ‖v‖ ≤ 1) :
    0 ≤ 3 + 4 * v.re + (v * v).re := by
  have hsq := Complex.sq_norm v
  have hn := norm_nonneg v
  simp only [Complex.normSq_apply] at hsq
  rw [Complex.mul_re]
  nlinarith [sq_nonneg (v.re + 1)]
theorem complex_character_trigonometric_term_nonneg {q : ℕ}
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I) n).re +
      (LSeries.term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n).re := by
  by_cases hn : n = 0
  · subst n; simp
  let u : ℂ := (n : ℂ) ^ (-(t : ℂ) * I)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  have hv : ‖χ n * u‖ ≤ 1 := by simpa [norm_mul, hu] using χ.norm_le_one n
  have hp := complex_character_polynomial_nonneg (χ n * u) hv
  have hb : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase : (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * I) = u * u := by
    rw [show -((2 * t : ℝ) : ℂ) * I = -(t : ℂ) * I + -(t : ℂ) * I by push_cast; ring]
    exact Complex.cpow_add _ _ (by exact_mod_cast hn)
  have hzero := LSeries_term_vertical (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) n hn σ 0
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one, add_zero] at hzero
  rw [hzero, LSeries_term_vertical _ n hn, LSeries_term_vertical _ n hn, hphase]
  have hsquare : (χ ^ 2) n = χ n * χ n := by simp [pow_two]
  rw [hsquare]
  convert mul_nonneg hb hp using 1 <;> try with_reducible_and_instances rfl
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
theorem dirichlet_mangoldt_LSeries_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -logDeriv (DirichletCharacter.LFunction χ) s := by
  have he := χ.LSeries_twist_vonMangoldt_eq hs
  rw [← χ.deriv_LFunction_eq_deriv_LSeries hs, ← χ.LFunction_eq_LSeries hs] at he
  exact he.trans (neg_div _ _)
theorem complex_character_trigonometric_sum_nonneg {q : ℕ}
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I)).re +
      (LSeries (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have h0 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have h1 := χ.LSeriesSummable_twist_vonMangoldt
    (s := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  change LSeriesSummable (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
    ((σ : ℂ) + (t : ℂ) * I) at h1
  have h2 := (χ ^ 2).LSeriesSummable_twist_vonMangoldt
    (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ)
  change LSeriesSummable (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
    ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) at h2
  have hh := tsum_nonneg (L := SummationFilter.unconditional ℕ)
    (complex_character_trigonometric_term_nonneg χ σ t)
  have h0r := (Complex.hasSum_re h0.hasSum).summable
  have h1r := (Complex.hasSum_re h1.hasSum).summable
  have h2r := (Complex.hasSum_re h2.hasSum).summable
  rw [Summable.tsum_add ((h0r.mul_left 3).add (h1r.mul_left 4)) h2r,
    Summable.tsum_add (h0r.mul_left 3) (h1r.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← Complex.re_tsum h0, ← Complex.re_tsum h1, ← Complex.re_tsum h2] at hh
  exact hh
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ComplexCharacterTrigonometric
section M_OAI_NumberTheory_Ostmann_ZeroDensity_NonquadraticZeroBound
namespace OAI
namespace Ostmann
open Complex
theorem log_double_abs_height_le (t : ℝ) :
    Real.log (|2 * t| + 2) ≤ 2 * Real.log (|t| + 2) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have hl : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  calc
    Real.log (|2 * t| + 2) ≤ Real.log (2 * (|t| + 2)) := by
      apply Real.log_le_log (by positivity)
      rw [abs_mul]
      norm_num
      linarith
    _ = Real.log 2 + Real.log (|t| + 2) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 2 * Real.log (|t| + 2) := by linarith
theorem exists_nonquadratic_zero_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter), χ.character ^ 2 ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        4 * characterRealZeroSum χ ((σ : ℂ) + (t : ℂ) * I) ≤
          3 / (σ - 1) + C * (Real.log χ.modulus + Real.log (|t| + 2) + 1) := by
  obtain ⟨B, hB, hb⟩ := exists_nonprincipal_logDeriv_real_lower
  obtain ⟨G, hG, hg⟩ := exists_character_zero_sum_log_bound
  obtain ⟨V, hV, hv⟩ := exists_vonMangoldt_series_bound
  refine ⟨4 * G + 2 * B + 4 * V + 4, by positivity, ?_⟩
  intro χ hχ σ t hσ hσ2
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hp := complex_character_trigonometric_sum_nonneg χ.character σ t hσ
  rw [dirichlet_mangoldt_LSeries_eq _ _ (by simpa using hσ),
    dirichlet_mangoldt_LSeries_eq _ _ (by simpa using hσ), Complex.neg_re, Complex.neg_re] at hp
  have hh := hg χ ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ) (by simpa using hσ2)
  have hd := hb χ.modulus (χ.character ^ 2) hχ
    ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ) (by simpa using hσ2)
  have hvr := (Complex.re_le_norm _).trans (hv σ hσ hσ2)
  have hlog := log_double_abs_height_le t
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im,
    Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hh hd
  change 4 * characterRealZeroSum χ _ ≤ _
  change characterRealZeroSum χ _ ≤
    (logDeriv (DirichletCharacter.LFunction χ.character) _).re +
      (1 / 2) * Real.log χ.modulus + G * Real.log (|t| + 2) at hh
  have hBlog := mul_le_mul_of_nonneg_left hlog hB.le
  have hGq := mul_nonneg hG.le hq
  have hBq := mul_nonneg hB.le hq
  have hVq := mul_nonneg hV.le hq
  have hVt := mul_nonneg hV.le ht
  simp only [div_eq_mul_inv] at hvr ⊢
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_NonquadraticZeroBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRealShiftedBound
namespace OAI
namespace Ostmann
open Complex
theorem exists_full_height_real_shifted_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveRealCharacter) (σ t : ℝ), 1 < σ → σ ≤ 2 →
      4 * shiftedRealCharacterZeroSum χ ((σ : ℂ) + (t : ℂ) * I) ≤
        3 / (σ - 1) + realZeroKernel (σ - 1) (2 * t) +
          C * (Real.log χ.modulus + Real.log (|t| + 2) + 1) := by
  obtain ⟨G, hG, hg⟩ := exists_character_zero_sum_log_bound
  obtain ⟨V, hV, hv⟩ := exists_vonMangoldt_logarithmic_upper
  obtain ⟨R, hR, hr⟩ := exists_vonMangoldt_series_bound
  refine ⟨4 * G + 2 * V + 3 * R + 4, by positivity, ?_⟩
  intro χ σ t hσ hσ2
  have hzero := hg χ.asComplex ((σ : ℂ) + (t : ℂ) * I)
    (by simpa using hσ) (by simpa using hσ2)
  have hreal := (Complex.re_le_norm _).trans (hr σ hσ hσ2)
  have hdouble := hv ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)
    (by simpa using hσ) (by simpa using hσ2)
  have hp := real_character_trigonometric_sum_nonneg χ σ t hσ
  have he := χ.asComplex.mangoldt_LSeries_eq ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  change LSeries (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ)) _ = _ at he
  rw [PrimitiveRealCharacter.asComplex_L] at he
  rw [he, neg_div, Complex.neg_re] at hp
  change shiftedRealCharacterZeroSum χ _ ≤ (logDeriv χ.L _).re +
    (1 / 2) * Real.log χ.modulus + G * Real.log (|((σ : ℂ) + (t : ℂ) * I).im| + 2) at hzero
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, add_zero, sub_zero] at hdouble hzero
  have hlog := mul_le_mul_of_nonneg_left (log_double_abs_height_le t) hV.le
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hGq := mul_nonneg hG.le hq
  have hVq := mul_nonneg hV.le hq
  have hRq := mul_nonneg hR.le hq
  have hRt := mul_nonneg hR.le ht
  simp only [logDeriv_apply] at hzero
  simp only [div_eq_mul_inv] at hreal ⊢
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRealShiftedBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ZeroFreeNumerics
namespace OAI
namespace Ostmann
theorem real_zero_near_mass (δ a y : ℝ) (hδ : 0 < δ) (ha : δ ≤ a)
    (ha' : a ≤ (21 / 20) * δ) (hy : |y| ≤ δ / 2) :
    7 / 10 ≤ δ * realZeroKernel a y := by
  have ha0 : 0 < a := hδ.trans_le ha
  have hden : 0 < a ^ 2 + y ^ 2 := by positivity
  have hasq : a ^ 2 ≤ ((21 / 20) * δ) ^ 2 := by nlinarith
  have hysq : y ^ 2 ≤ (δ / 2) ^ 2 := by
    nlinarith [sq_abs y, abs_nonneg y]
  have had : δ ^ 2 ≤ δ * a := by nlinarith
  unfold realZeroKernel
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith [sq_pos_of_pos hδ]
theorem real_zero_double_height_mass (δ t : ℝ) (hδ : 0 < δ) (ht : δ / 2 ≤ |t|) :
    δ * realZeroKernel δ (2 * t) ≤ 1 / 2 := by
  have hden : 0 < δ ^ 2 + (2 * t) ^ 2 := by positivity
  have htsq : δ ^ 2 / 4 ≤ t ^ 2 := by nlinarith [sq_abs t]
  unfold realZeroKernel
  rw [← mul_div_assoc, div_le_iff₀ hden]
  nlinarith
theorem real_zero_shifted_mass (δ a : ℝ) (hδ : 0 < δ) (ha : δ ≤ a)
    (ha' : a ≤ (21 / 20) * δ) : 18 / 5 < δ * (4 / a) := by
  have ha0 : 0 < a := hδ.trans_le ha
  rw [← mul_div_assoc, lt_div_iff₀ ha0]
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ZeroFreeNumerics
section M_OAI_NumberTheory_Ostmann_ZeroDensity_LowHeightZeroExclusion
namespace OAI
namespace Ostmann
open Complex
open scoped ComplexConjugate
theorem near_axis_zero_indices_unique (χ : PrimitiveRealCharacter) (δ R : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : δ * R ≤ 1 / 10)
    (hupper : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + R)
    (i j : ℕ)
    (hi : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re)
    (hj : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re)
    (hiy : |((realCharacterActualZeros χ).zeros i).im| ≤ δ / 2)
    (hjy : |((realCharacterActualZeros χ).zeros j).im| ≤ δ / 2) : i = j := by
  by_contra hij
  have hpair := (shifted_real_zero_pair_le χ ((1 + δ : ℝ) : ℂ)
    (by simp; linarith) (by simp; linarith) i j hij).trans hupper
  rw [realZeroKernel_complex, realZeroKernel_complex] at hpair
  have hmi := real_zero_near_mass δ (1 + δ - ((realCharacterActualZeros χ).zeros i).re)
    _ hδ (by linarith [((realCharacterActualZeros χ).in_strip i).2]) (by linarith) hiy
  have hmj := real_zero_near_mass δ (1 + δ - ((realCharacterActualZeros χ).zeros j).re)
    _ hδ (by linarith [((realCharacterActualZeros χ).in_strip j).2]) (by linarith) hjy
  have hp := mul_le_mul_of_nonneg_left hpair hδ.le
  have he : δ * (1 / δ + R) = 1 + δ * R := by field_simp
  rw [he, mul_add] at hp
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_LowHeightZeroExclusion
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRealExclusion
namespace OAI
namespace Ostmann
open Complex
open scoped ComplexConjugate
theorem near_real_zero_small_ordinate (χ : PrimitiveRealCharacter) (δ S T : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : δ * S ≤ 1 / 10)
    (hupper : ∀ t : ℝ, |t| ≤ T →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + S)
    (i : ℕ) (hi : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re)
    (hiy : |((realCharacterActualZeros χ).zeros i).im| ≤ T) :
    |((realCharacterActualZeros χ).zeros i).im| < δ / 2 := by
  by_contra hy
  let ρ := (realCharacterActualZeros χ).zeros i
  let a : ℝ := 1 + δ - ρ.re
  let s : ℂ := ((1 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * I
  have ha : δ ≤ a := by dsimp [a, ρ]; linarith [((realCharacterActualZeros χ).in_strip i).2]
  have ha' : a ≤ (21 / 20) * δ := by dsimp [a, ρ]; linarith
  have hterm := shifted_real_zero_term_le χ s (by dsimp [s]; simp; linarith)
    (by dsimp [s]; simp; linarith) i
  have hdiff : s - (realCharacterActualZeros χ).zeros i = (a : ℂ) := by
    apply Complex.ext <;> simp [s, a, ρ]
  rw [hdiff, ← Complex.ofReal_inv, Complex.ofReal_re] at hterm
  have hb := (mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 4)).trans (hupper ρ.im hiy)
  have hp := mul_le_mul_of_nonneg_left hb hδ.le
  have he : δ * (3 / δ + realZeroKernel δ (2 * ρ.im) + S) =
      3 + δ * realZeroKernel δ (2 * ρ.im) + δ * S := by field_simp
  rw [he] at hp
  have hm := real_zero_shifted_mass δ a hδ ha ha'
  have hk := real_zero_double_height_mass δ ρ.im hδ (le_of_not_gt hy)
  simp only [div_eq_mul_inv] at hm
  linarith
theorem near_real_zeros_real_unique_height (χ : PrimitiveRealCharacter) (δ R S T : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : δ * R ≤ 1 / 10) (hS : δ * S ≤ 1 / 10)
    (hreal : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + R)
    (hshift : ∀ t : ℝ, |t| ≤ T →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + S) :
    (∀ i, 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re →
      |((realCharacterActualZeros χ).zeros i).im| ≤ T →
      ((realCharacterActualZeros χ).zeros i).im = 0) ∧
    (∀ i j, 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re →
      1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re →
      |((realCharacterActualZeros χ).zeros i).im| ≤ T →
      |((realCharacterActualZeros χ).zeros j).im| ≤ T → i = j) := by
  have hsmall := near_real_zero_small_ordinate χ δ S T hδ hδ1 hS hshift
  have huniq := near_axis_zero_indices_unique χ δ R hδ hδ1 hR hreal
  constructor
  · intro i hi hiy
    obtain ⟨j, hj⟩ := realCharacterActualZeros_conjugate χ i
    have hjre : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re := by simpa [hj] using hi
    have hjim : |((realCharacterActualZeros χ).zeros j).im| ≤ δ / 2 := by
      simpa [hj] using (hsmall i hi hiy).le
    have hij := huniq i j hi hjre (hsmall i hi hiy).le hjim
    rw [← hij] at hj
    have hh := congrArg Complex.im hj
    simp only [Complex.conj_im] at hh
    linarith
  · intro i j hi hj hiy hjy
    exact huniq i j hi hj (hsmall i hi hiy).le (hsmall j hj hjy).le
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRealExclusion
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRealRegion
namespace OAI
namespace Ostmann
open Complex
theorem exists_full_height_real_region : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveRealCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 2) + 1
      (∀ i, |((realCharacterActualZeros χ).zeros i).im| ≤ T →
        1 - c / H ≤ ((realCharacterActualZeros χ).zeros i).re →
        ((realCharacterActualZeros χ).zeros i).im = 0) ∧
      (∀ i j, |((realCharacterActualZeros χ).zeros i).im| ≤ T →
        |((realCharacterActualZeros χ).zeros j).im| ≤ T →
        1 - c / H ≤ ((realCharacterActualZeros χ).zeros i).re →
        1 - c / H ≤ ((realCharacterActualZeros χ).zeros j).re → i = j) := by
  obtain ⟨C, hC, hshift⟩ := exists_full_height_real_shifted_bound
  obtain ⟨R, hR, hreal⟩ := exists_real_zero_sum_upper
  let D := R + C + 4
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 / (2000 * D), by positivity, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 2) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  have hqH : Real.log χ.modulus ≤ H := by dsimp [H]; linarith
  let δ := 1 / (100 * D * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hDH : 1 ≤ D * H := by
    have hmul := mul_le_mul_of_nonneg_left hH hD.le
    dsimp [D] at *
    linarith
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hmass : δ * (D * H) = 1 / 100 := by dsimp [δ]; field_simp
  have hRE : (1 / 2) * Real.log χ.modulus + R ≤ D * H := by
    have hrh := mul_le_mul_of_nonneg_left hH hR.le
    have hch := mul_nonneg hC.le hHp.le
    dsimp [D]
    nlinarith
  have hCE : C * H ≤ D * H := by dsimp [D]; nlinarith [mul_nonneg hR.le hHp.le]
  have hRb : δ * ((1 / 2) * Real.log χ.modulus + R) ≤ 1 / 10 := by
    have hh := mul_le_mul_of_nonneg_left hRE hδ.le
    rw [hmass] at hh
    linarith
  have hCb : δ * (C * H) ≤ 1 / 10 := by
    have hh := mul_le_mul_of_nonneg_left hCE hδ.le
    rw [hmass] at hh
    linarith
  have hr : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤
      1 / δ + ((1 / 2) * Real.log χ.modulus + R) := by
    simpa only [add_sub_cancel_left, add_assoc] using
      hreal χ (1 + δ) (by linarith) (by linarith)
  have hs : ∀ t : ℝ, |t| ≤ T →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + C * H := by
    intro t htT
    have hh := hshift χ (1 + δ) t (by linarith) (by linarith)
    simp only [add_sub_cancel_left] at hh
    have hlog : Real.log (|t| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hm := mul_le_mul_of_nonneg_left hlog hC.le
    dsimp [H]
    linarith
  obtain ⟨ha, hu⟩ := near_real_zeros_real_unique_height χ δ
    ((1 / 2) * Real.log χ.modulus + R) (C * H) T hδ hδ1 hRb hCb hr hs
  have hcut : (1 / (2000 * D)) / H = δ / 20 := by
    dsimp [δ]
    field_simp
    ring
  constructor
  · intro i hi hnear
    apply ha i _ hi
    change 1 - (1 / (2000 * D)) / H ≤ _ at hnear
    rwa [hcut] at hnear
  · intro i j hi hj hnear hnear'
    apply hu i j _ _ hi hj
    · change 1 - (1 / (2000 * D)) / H ≤ _ at hnear
      rwa [hcut] at hnear
    · change 1 - (1 / (2000 * D)) / H ≤ _ at hnear'
      rwa [hcut] at hnear'
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRealRegion
section M_OAI_NumberTheory_Ostmann_ZeroDensity_NonquadraticZeroRegion
namespace OAI
namespace Ostmann
open Complex
theorem exists_nonquadratic_zero_free_region : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveComplexCharacter), χ.character ^ 2 ≠ 1 → ∀ i : ℕ,
      c / (Real.log χ.modulus + Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) + 1) ≤
        1 - ((actualCharacterZeros χ).zeros i).re := by
  obtain ⟨C, hC, hb⟩ := exists_nonquadratic_zero_sum_bound
  refine ⟨1 / (2000 * (C + 1)), by positivity, ?_⟩
  intro χ hχ i
  let ρ := (actualCharacterZeros χ).zeros i
  let H := Real.log χ.modulus + Real.log (|ρ.im| + 2) + 1
  let δ := 1 / (100 * (C + 1) * H)
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (|ρ.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hbudget : δ * (C * H) ≤ 1 / 100 := by
    dsimp [δ]
    have he : (1 / (100 * (C + 1) * H)) * (C * H) = C / (100 * (C + 1)) := by
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hcut : (1 / (2000 * (C + 1))) / H = δ / 20 := by
    dsimp [δ]
    field_simp
    ring
  rw [hcut]
  by_contra hnot
  have hnear : 1 - δ / 20 ≤ ρ.re := by dsimp [ρ]; linarith [lt_of_not_ge hnot]
  let a := 1 + δ - ρ.re
  let s : ℂ := ((1 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * I
  have ha : δ ≤ a := by dsimp [a]; linarith [((actualCharacterZeros χ).in_strip i).2]
  have ha' : a ≤ (21 / 20) * δ := by dsimp [a]; linarith
  have hterm := character_real_zero_term_le χ s (by dsimp [s]; simp; linarith)
    (by dsimp [s]; simp; linarith) i
  have hdiff : s - (actualCharacterZeros χ).zeros i = (a : ℂ) := by
    apply Complex.ext <;> simp [s, a, ρ]
  rw [hdiff, ← Complex.ofReal_inv, Complex.ofReal_re] at hterm
  have hupper := hb χ hχ (1 + δ) ρ.im (by linarith) (by linarith)
  have hup : 4 * characterRealZeroSum χ s ≤ 3 / δ + C * H := by
    simpa only [add_sub_cancel_left] using hupper
  have hp := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 4)).trans hup) hδ.le
  have he : δ * (3 / δ + C * H) = 3 + δ * (C * H) := by field_simp
  rw [he] at hp
  have hm := real_zero_shifted_mass δ a hδ ha ha'
  simp only [div_eq_mul_inv] at hm
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_NonquadraticZeroRegion
section M_OAI_NumberTheory_Ostmann_Quadratic_QuadraticCharacterReal
namespace OAI
namespace Ostmann
open Complex
theorem quadratic_character_im_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (x : ZMod q) : (χ x).im = 0 := by
  by_cases hx : IsUnit x
  · have hh := congrArg (fun ψ : DirichletCharacter ℂ q => ψ x) hχ
    have hs : χ x ^ 2 = 1 := by simpa only [pow_two, MulChar.mul_apply, MulChar.one_apply hx] using hh
    rcases (sq_eq_one_iff).mp hs with he | he <;> simp [he]
  · rw [χ.map_nonunit hx]
    rfl
noncomputable def realPartCharacter {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : ∀ x, (χ x).im = 0) : DirichletCharacter ℝ q where
  toFun x := (χ x).re
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [map_mul, Complex.mul_re, hχ, mul_zero, sub_zero]
  map_nonunit' := by intro x hx; simp [χ.map_nonunit hx]
theorem realPartCharacter_complexification {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : ∀ x, (χ x).im = 0) :
    (realPartCharacter χ hχ).ringHomComp Complex.ofRealHom = χ := by
  ext x
  apply Complex.ext
  · rfl
  · simpa only [MulChar.ringHomComp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im] using (hχ x).symm
theorem complexification_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) :
    DirichletCharacter.conductor (χ.ringHomComp Complex.ofRealHom) = χ.conductor := by
  have hf (d : ℕ) : DirichletCharacter.FactorsThrough
      (χ.ringHomComp Complex.ofRealHom) d ↔ χ.FactorsThrough d := by
    by_cases hd : d ∣ q
    · rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd,
        DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
      constructor <;> intro h x hx
      · have hh := h hx
        rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
        simpa using hh
      · have hh := h hx
        rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
        simp [hh]
    · exact ⟨fun h => (hd h.dvd).elim, fun h => (hd h.dvd).elim⟩
  unfold DirichletCharacter.conductor
  congr 1
  ext d
  exact hf d
noncomputable def PrimitiveComplexCharacter.asReal (χ : PrimitiveComplexCharacter)
    (hχ : χ.character ^ 2 = 1) : PrimitiveRealCharacter where
  modulus := χ.modulus
  positive := χ.positive
  character := realPartCharacter χ.character (quadratic_character_im_zero χ.character hχ)
  primitive := by
    let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    rw [DirichletCharacter.isPrimitive_def, ← complexification_conductor,
      realPartCharacter_complexification]
    exact χ.primitive
  nontrivial := by
    intro he
    apply χ.nontrivial
    rw [← realPartCharacter_complexification χ.character (quadratic_character_im_zero χ.character hχ), he]
    simp
@[simp] theorem PrimitiveComplexCharacter.asReal_asComplex (χ : PrimitiveComplexCharacter)
    (hχ : χ.character ^ 2 = 1) : (χ.asReal hχ).asComplex = χ := by
  cases χ
  dsimp only [asReal, PrimitiveRealCharacter.asComplex, PrimitiveRealCharacter.complexCharacter]
  congr
  exact realPartCharacter_complexification _ _
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Quadratic_QuadraticCharacterReal
section M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRegionComparison
namespace OAI
namespace Ostmann
noncomputable def PrimitiveRealZero.asRealCharacter (e : PrimitiveRealZero) : PrimitiveRealCharacter where
  modulus := e.modulus
  positive := e.positive
  character := e.character
  primitive := e.primitive
  nontrivial := e.nontrivial
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_FullHeightRegionComparison
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterNearZeroUnique
namespace OAI
namespace Ostmann
theorem character_near_zero_unique : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 2) + 1
      (∀ i : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
      (∀ i j : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        |((actualCharacterZeros χ).zeros j).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros j).re → i = j) := by
  obtain ⟨cn, hcn, hn⟩ := exists_nonquadratic_zero_free_region
  obtain ⟨cr, hcr, hr⟩ := exists_full_height_real_region
  let c := min (cn / 2) (cr / 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcnc : c < cn := by
    have hh := min_le_left (cn / 2) (cr / 2)
    dsimp [c]
    linarith
  have hcrc : c ≤ cr := by
    have hh := min_le_right (cn / 2) (cr / 2)
    dsimp [c]
    linarith
  refine ⟨c, hc, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 2) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hHp : 0 < H := by
    have ht : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    dsimp [H]
    linarith
  by_cases hsq : χ.character ^ 2 = 1
  · have hreal := hr (χ.asReal hsq) T hT
    dsimp only at hreal
    simp only [realCharacterActualZeros] at hreal
    rw [χ.asReal_asComplex hsq] at hreal
    have hcut : c / H ≤ cr / H := div_le_div_of_nonneg_right hcrc hHp.le
    constructor
    · intro i hi hnear
      refine ⟨hsq, ?_⟩
      apply hreal.1 i
      · exact hi
      · change 1 - cr / H ≤ _
        linarith
    · intro i j hi hj hni hnj
      apply hreal.2 i j
      · exact hi
      · exact hj
      · change 1 - cr / H ≤ _
        linarith
      · change 1 - cr / H ≤ _
        linarith
  · have hnone (i : ℕ) (hi : |((actualCharacterZeros χ).zeros i).im| ≤ T)
        (hnear : 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re) : False := by
      let V := Real.log χ.modulus + Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) + 1
      have hVp : 0 < V := by
        have ht : 0 ≤ Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) :=
          Real.log_nonneg (by linarith [abs_nonneg ((actualCharacterZeros χ).zeros i).im])
        dsimp [V]
        linarith
      have hVH : V ≤ H := by
        have hh := Real.log_le_log (by positivity : 0 < |((actualCharacterZeros χ).zeros i).im| + 2)
          (show |((actualCharacterZeros χ).zeros i).im| + 2 ≤ T + 2 by linarith)
        dsimp [V, H]
        linarith
      have hm : cn / H ≤ cn / V := div_le_div_of_nonneg_left hcn.le hVp hVH
      have hs : c / H < cn / H := (div_lt_div_iff_of_pos_right hHp).mpr hcnc
      have hz := hn χ hsq i
      change cn / V ≤ _ at hz
      linarith
    exact ⟨fun i hi hnear => (hnone i hi hnear).elim,
      fun i _ hi _ hnear _ => (hnone i hi hnear).elim⟩
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterNearZeroUnique
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterNearZeroSimple
namespace OAI
namespace Ostmann
open scoped Classical
theorem actual_character_zero_simple (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hunique : ∀ j : ℕ, (actualCharacterZeros χ).zeros j = (actualCharacterZeros χ).zeros i → j = i) :
    analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1 := by
  let Z := actualCharacterZeros χ
  let z := Z.zeros i
  let T := |z.im|
  have hz : z ∈ criticalZerosUpTo χ T := by
    apply mem_criticalZerosUpTo.mpr
    exact ⟨⟨(Z.in_strip i).1, (Z.in_strip i).2, Z.actual_zero i⟩, le_rfl⟩
  have hf := characterZeroEnumeration_fiber_card χ (faithfulCharacterZeroEquiv χ) T z hz
  change ((Z.heightIndices T).filter (fun j => Z.zeros j = z)).card = analyticOrderNatAt χ.L z at hf
  have hsingle : (Z.heightIndices T).filter (fun j => Z.zeros j = z) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hj
      exact hunique j hj.2
    · intro hj
      subst j
      exact ⟨(Z.mem_heightIndices T i).mpr le_rfl, rfl⟩
  rw [hsingle, Finset.card_singleton] at hf
  exact hf.symm
theorem character_near_zero_simple : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 2) + 1
      (∀ i : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
            analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1) ∧
      (∀ i j : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        |((actualCharacterZeros χ).zeros j).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros j).re → i = j) := by
  obtain ⟨c, hc, hdata⟩ := character_near_zero_unique
  refine ⟨c, hc, ?_⟩
  intro χ T hT
  obtain ⟨hreal, huniq⟩ := hdata χ T hT
  refine ⟨?_, huniq⟩
  intro i hi hnear
  obtain ⟨hsq, him⟩ := hreal i hi hnear
  refine ⟨hsq, him, actual_character_zero_simple χ i ?_⟩
  intro j hj
  apply huniq j i _ hi _ hnear
  · simpa only [hj] using hi
  · simpa only [hj] using hnear
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterNearZeroSimple
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszZeroSelection
namespace OAI
namespace Ostmann
open Complex Set
open scoped Interval
noncomputable def characterRieszZeroTerm (χ : PrimitiveComplexCharacter) (X : ℝ)
    (e : Option ℕ) : ℂ :=
  match e with
  | none => 0
  | some i => -rieszContourWeight X ((actualCharacterZeros χ).zeros i)
theorem character_zero_enumerated_of_re_pos (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 0 < s.re) (hz : χ.L s = 0) :
    ∃ i, (actualCharacterZeros χ).zeros i = s := by
  apply actualCharacterZeros_complete
  refine ⟨hs, ?_, hz⟩
  by_contra hn
  exact χ.L_ne_zero_one_le_re s (not_lt.mp hn) hz
theorem character_riesz_zero_selection (χ : PrimitiveComplexCharacter) (a T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hT : 0 < T)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → χ.L s ≠ 0)
    (hreal : ∀ i : ℕ, a ≤ ((actualCharacterZeros χ).zeros i).re →
      |((actualCharacterZeros χ).zeros i).im| ≤ T →
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
        analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1)
    (hunique : ∀ i j : ℕ, a ≤ ((actualCharacterZeros χ).zeros i).re →
      a ≤ ((actualCharacterZeros χ).zeros j).re →
      |((actualCharacterZeros χ).zeros i).im| ≤ T →
      |((actualCharacterZeros χ).zeros j).im| ≤ T → i = j) :
    ∃ e : Option ℕ,
      (∀ i : ℕ, e = some i → a < ((actualCharacterZeros χ).zeros i).re ∧
        χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
      (∀ i : ℕ, a ≤ ((actualCharacterZeros χ).zeros i).re →
        |((actualCharacterZeros χ).zeros i).im| ≤ T → e = some i) ∧
      ∀ X b : ℝ, 0 < X → 1 < b →
        rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s)
          a b (-T) T = I * (((2 * Real.pi : ℝ) : ℂ) * characterRieszZeroTerm χ X e) := by
  classical
  let Z := actualCharacterZeros χ
  by_cases hex : ∃ i : ℕ, a ≤ (Z.zeros i).re ∧ |(Z.zeros i).im| ≤ T
  · obtain ⟨i, hi, hit⟩ := hex
    obtain ⟨hsq, him, hm⟩ := hreal i hi hit
    change (Z.zeros i).im = 0 at him
    have hai : a < (Z.zeros i).re := by
      apply lt_of_le_of_ne hi
      intro he
      exact hleft (Z.zeros i) he.symm hit (Z.actual_zero i)
    refine ⟨some i, ?_, ?_, ?_⟩
    · intro j hj
      cases Option.some.inj hj
      exact ⟨hai, hsq, him⟩
    · intro j hj hjt
      rw [hunique j i hj hi hjt hit]
    · intro X b hX hb
      have hzeros (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc (-T) T) (hz : χ.L s = 0) :
          s = Z.zeros i := by
        have hab : a ≤ b := ha1.le.trans hb.le
        have hsr : a ≤ s.re := ((uIcc_of_le hab) ▸ hs.1).1
        have hst : |s.im| ≤ T := by
          apply abs_le.mpr
          simpa only [uIcc_of_le (by linarith : -T ≤ T), mem_preimage, mem_Icc] using hs.2
        obtain ⟨j, hj⟩ := character_zero_enumerated_of_re_pos χ s (ha.trans_le hsr) hz
        have hji := hunique j i (by simpa only [hj] using hsr) hi
          (by simpa only [hj] using hst) hit
        change Z.zeros j = s at hj
        simpa only [hji] using hj.symm
      have hr := rieszContour_single_zero_rectangle χ X hX a b (-T) T (Z.zeros i)
        ha hai ((Z.in_strip i).2.trans hb) (by simpa only [him] using neg_neg_of_pos hT)
        (by simpa only [him] using hT) hzeros
      rw [hm] at hr
      simp only [Nat.cast_one, one_mul] at hr
      rw [hr]
      simp only [characterRieszZeroTerm]
      push_cast
      ring
  · refine ⟨none, by simp, ?_, ?_⟩
    · intro i hi hit
      exact (hex ⟨i, hi, hit⟩).elim
    · intro X b hX hb
      have hab : a ≤ b := ha1.le.trans hb.le
      have hzero := rieszContour_rectangle_zero χ X hX a b (-T) T ha hab
      have hn (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc (-T) T) : χ.L s ≠ 0 := by
        intro hz
        have hsr : a ≤ s.re := ((uIcc_of_le hab) ▸ hs.1).1
        have hst : |s.im| ≤ T := by
          apply abs_le.mpr
          simpa only [uIcc_of_le (by linarith : -T ≤ T), mem_preimage, mem_Icc] using hs.2
        obtain ⟨i, hi⟩ := character_zero_enumerated_of_re_pos χ s (ha.trans_le hsr) hz
        change Z.zeros i = s at hi
        exact hex ⟨i, by simpa only [hi] using hsr, by simpa only [hi] using hst⟩
      rw [hzero hn]
      simp [characterRieszZeroTerm]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszZeroSelection
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ActualRealZeroIndices
namespace OAI
namespace Ostmann
open Complex
theorem PrimitiveRealZero.has_actual_index (e : PrimitiveRealZero) :
    ∃ i, (realCharacterActualZeros e.asRealCharacter).zeros i = (e.beta : ℂ) := by
  apply actualCharacterZeros_complete e.asRealCharacter.asComplex
  exact ⟨e.beta_pos, e.beta_lt_one, e.zero⟩
theorem PrimitiveRealZero.kernel_le_zero_sum (e : PrimitiveRealZero) (σ : ℝ)
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    1 / (σ - e.beta) ≤ shiftedRealCharacterZeroSum e.asRealCharacter (σ : ℂ) := by
  obtain ⟨i, hi⟩ := e.has_actual_index
  have hh := shifted_real_zero_term_le e.asRealCharacter (σ : ℂ) hσ hσ2 i
  rw [hi, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re] at hh
  simpa only [one_div] using hh
theorem PrimitiveRealZero.eq_of_character_beta {e f : PrimitiveRealZero}
    (hχ : e.asRealCharacter = f.asRealCharacter) (hβ : e.beta = f.beta) : e = f := by
  cases e
  cases f
  cases hχ
  cases hβ
  rfl
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ActualRealZeroIndices
section M_OAI_NumberTheory_Ostmann_Characters_PrimitiveCharacterLifts
namespace OAI
namespace Ostmann
theorem PrimitiveComplexCharacter.eq_of_changeLevel_eq (χ ψ : PrimitiveComplexCharacter)
    {N : ℕ} [NeZero N] (hχ : χ.modulus ∣ N) (hψ : ψ.modulus ∣ N)
    (he : DirichletCharacter.changeLevel hχ χ.character =
      DirichletCharacter.changeLevel hψ ψ.character) : χ = ψ := by
  have hm : χ.modulus = ψ.modulus := by
    have hh := congrArg DirichletCharacter.conductor he
    rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at hh
    exact χ.primitive.symm.trans (hh.trans ψ.primitive)
  cases χ with
  | mk q hq χ hprim hn =>
    cases ψ with
    | mk r hr ψ hprim' hn' =>
      dsimp only at hm hχ hψ he
      subst r
      have hc : χ = ψ := DirichletCharacter.changeLevel_injective hχ he
      subst ψ
      rfl
theorem PrimitiveRealCharacter.asComplex_injective :
    Function.Injective PrimitiveRealCharacter.asComplex := by
  intro χ ψ he
  have hm : χ.modulus = ψ.modulus := congrArg PrimitiveComplexCharacter.modulus he
  cases χ with
  | mk q hq χ hprim hn =>
    cases ψ with
    | mk r hr ψ hprim' hn' =>
      dsimp only at hm
      subst r
      have hc : χ = ψ := by
        let : NeZero q := ⟨hq.ne'⟩
        have hh := congrArg (fun η : PrimitiveComplexCharacter => fun n : ℕ => η.character n) he
        apply MulChar.ext
        intro x
        apply Complex.ofReal_injective
        have hv := congrFun hh (x : ZMod q).val
        change (χ (((x : ZMod q).val : ℕ) : ZMod q) : ℂ) =
          (ψ (((x : ZMod q).val : ℕ) : ZMod q) : ℂ) at hv
        simpa only [ZMod.natCast_zmod_val] using hv
      subst ψ
      rfl
theorem PrimitiveRealCharacter.lift_inverse_eq (χ : PrimitiveRealCharacter)
    {N : ℕ} (hχ : χ.modulus ∣ N) :
    (DirichletCharacter.changeLevel hχ χ.complexCharacter)⁻¹ =
      DirichletCharacter.changeLevel hχ χ.complexCharacter := by
  rw [← map_inv, χ.complex_inv_eq]
theorem distinct_real_lifts_product_nonprincipal (χ ψ : PrimitiveRealCharacter)
    (hne : χ ≠ ψ) {N : ℕ} [NeZero N] (hχ : χ.modulus ∣ N) (hψ : ψ.modulus ∣ N) :
    DirichletCharacter.changeLevel hχ χ.complexCharacter *
      DirichletCharacter.changeLevel hψ ψ.complexCharacter ≠ 1 := by
  intro he
  have heq := (eq_inv_iff_mul_eq_one.mpr he).trans (ψ.lift_inverse_eq hψ)
  have hc := χ.asComplex.eq_of_changeLevel_eq ψ.asComplex hχ hψ heq
  exact hne (PrimitiveRealCharacter.asComplex_injective hc)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_PrimitiveCharacterLifts
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterPairEuler
namespace OAI
namespace Ostmann
open Complex
open scoped BigOperators
theorem self_inverse_character_im_zero {N : ℕ} [NeZero N]
    (a : DirichletCharacter ℂ N) (ha : a⁻¹ = a) (n : ℕ) : (a n).im = 0 := by
  have hh : star a = a := (MulChar.star_eq_inv a).trans ha
  have hv := congrArg (fun χ : DirichletCharacter ℂ N => (χ n).im) hh
  simp at hv
  linarith
theorem real_character_pair_term_nonneg {N : ℕ} (a b : DirichletCharacter ℂ N)
    (ha : ∀ n : ℕ, (a n).im = 0) (hb : ∀ n : ℕ, (b n).im = 0) (σ : ℝ) (n : ℕ) :
    0 ≤ (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      (LSeries.term (fun n => a n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      (LSeries.term (fun n => b n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      (LSeries.term (fun n => (a * b) n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
  by_cases hn : n = 0
  · subst n; simp
  have h1 : 0 ≤ 1 + (a n).re := by linarith [(Complex.abs_re_le_norm (a n)).trans (a.norm_le_one n), neg_abs_le (a n).re]
  have h2 : 0 ≤ 1 + (b n).re := by linarith [(Complex.abs_re_le_norm (b n)).trans (b.norm_le_one n), neg_abs_le (b n).re]
  have hw : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have he (f : ℕ → ℂ) : LSeries.term f (σ : ℂ) n = f n * ((n : ℝ) ^ (-σ) : ℝ) := by
    simpa using LSeries_term_vertical f n hn σ 0
  rw [he, he, he, he]
  simp only [MulChar.mul_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ha, hb, mul_zero, zero_mul, sub_zero, add_zero]
  convert mul_nonneg hw (mul_nonneg h1 h2) using 1 <;> try with_reducible_and_instances rfl
  ring
theorem real_character_pair_sum_nonneg {N : ℕ} (a b : DirichletCharacter ℂ N)
    (ha : ∀ n : ℕ, (a n).im = 0) (hb : ∀ n : ℕ, (b n).im = 0) (σ : ℝ) (hσ : 1 < σ) :
    0 ≤ (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      (LSeries (fun n => a n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      (LSeries (fun n => b n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      (LSeries (fun n => (a * b) n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re := by
  have h0 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have h1 := a.LSeriesSummable_twist_vonMangoldt (s := (σ : ℂ)) hσ
  have h2 := b.LSeriesSummable_twist_vonMangoldt (s := (σ : ℂ)) hσ
  have h3 := (a * b).LSeriesSummable_twist_vonMangoldt (s := (σ : ℂ)) hσ
  change LSeriesSummable (fun n => a n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) at h1
  change LSeriesSummable (fun n => b n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) at h2
  change LSeriesSummable (fun n => (a * b) n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) at h3
  have hh := tsum_nonneg (L := SummationFilter.unconditional ℕ) (real_character_pair_term_nonneg a b ha hb σ)
  have h0r := (Complex.hasSum_re h0.hasSum).summable
  have h1r := (Complex.hasSum_re h1.hasSum).summable
  have h2r := (Complex.hasSum_re h2.hasSum).summable
  have h3r := (Complex.hasSum_re h3.hasSum).summable
  rw [Summable.tsum_add ((h0r.add h1r).add h2r) h3r,
    Summable.tsum_add (h0r.add h1r) h2r, Summable.tsum_add h0r h1r,
    ← Complex.re_tsum h0, ← Complex.re_tsum h1, ← Complex.re_tsum h2,
    ← Complex.re_tsum h3] at hh
  exact hh
theorem real_character_pair_logDeriv_le {N : ℕ} [NeZero N] (a b : DirichletCharacter ℂ N)
    (ha : a⁻¹ = a) (hb : b⁻¹ = b) (σ : ℝ) (hσ : 1 < σ) :
    (logDeriv (DirichletCharacter.LFunction a) (σ : ℂ)).re +
      (logDeriv (DirichletCharacter.LFunction b) (σ : ℂ)).re ≤
        (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re -
          (logDeriv (DirichletCharacter.LFunction (a * b)) (σ : ℂ)).re := by
  have hh := real_character_pair_sum_nonneg a b (self_inverse_character_im_zero a ha)
    (self_inverse_character_im_zero b hb) σ hσ
  rw [dirichlet_mangoldt_LSeries_eq a _ hσ, dirichlet_mangoldt_LSeries_eq b _ hσ,
    dirichlet_mangoldt_LSeries_eq (a * b) _ hσ, Complex.neg_re, Complex.neg_re, Complex.neg_re] at hh
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterPairEuler
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterPairZeroBound
namespace OAI
namespace Ostmann
open Complex
theorem exists_distinct_real_zero_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ ψ : PrimitiveRealCharacter), χ ≠ ψ → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      shiftedRealCharacterZeroSum χ (σ : ℂ) + shiftedRealCharacterZeroSum ψ (σ : ℂ) ≤
        1 / (σ - 1) + 4 * (Real.log χ.modulus + Real.log ψ.modulus) + C := by
  obtain ⟨B, hB, hb⟩ := exists_nonprincipal_logDeriv_real_lower
  obtain ⟨G, hG, hg⟩ := exists_low_height_zero_sum_error
  obtain ⟨R, hR, hr⟩ := exists_vonMangoldt_series_bound
  refine ⟨R + B * Real.log 2 + 2 * G, by positivity, ?_⟩
  intro χ ψ hne σ hσ hσ2
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  let : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
  let N := χ.modulus * ψ.modulus
  let : NeZero N := ⟨Nat.mul_ne_zero χ.positive.ne' ψ.positive.ne'⟩
  have hχN : χ.modulus ∣ N := Nat.dvd_mul_right _ _
  have hψN : ψ.modulus ∣ N := Nat.dvd_mul_left _ _
  let a := DirichletCharacter.changeLevel hχN χ.complexCharacter
  let b := DirichletCharacter.changeLevel hψN ψ.complexCharacter
  have hab : a * b ≠ 1 := distinct_real_lifts_product_nonprincipal χ ψ hne hχN hψN
  have hp := real_character_pair_logDeriv_le a b (χ.lift_inverse_eq hχN)
    (ψ.lift_inverse_eq hψN) σ hσ
  have hprod := hb N (a * b) hab (σ : ℂ) hσ hσ2
  simp only [Complex.ofReal_im, abs_zero, zero_add] at hprod
  have hvr := (Complex.re_le_norm _).trans (hr σ hσ hσ2)
  have hχdiff := logDeriv_changeLevel_bound χ.complexCharacter hχN (σ : ℂ) hσ
  have hψdiff := logDeriv_changeLevel_bound ψ.complexCharacter hψN (σ : ℂ) hσ
  have hχre := Complex.re_le_norm (-(logDeriv (DirichletCharacter.LFunction a) (σ : ℂ) - logDeriv χ.L (σ : ℂ)))
  have hψre := Complex.re_le_norm (-(logDeriv (DirichletCharacter.LFunction b) (σ : ℂ) - logDeriv ψ.L (σ : ℂ)))
  simp only [Complex.neg_re, Complex.sub_re, norm_neg] at hχre hψre
  have hx := hg χ (σ : ℂ) hσ hσ2 (by simp)
  have hy := hg ψ (σ : ℂ) hσ hσ2 (by simp)
  have hlog : Real.log N = Real.log χ.modulus + Real.log ψ.modulus := by
    rw [show (N : ℝ) = (χ.modulus : ℝ) * ψ.modulus by simp [N], Real.log_mul]
    · exact_mod_cast χ.positive.ne'
    · exact_mod_cast ψ.positive.ne'
  change ‖logDeriv (DirichletCharacter.LFunction a) (σ : ℂ) - logDeriv χ.L (σ : ℂ)‖ ≤ _ at hχdiff
  change ‖logDeriv (DirichletCharacter.LFunction b) (σ : ℂ) - logDeriv ψ.L (σ : ℂ)‖ ≤ _ at hψdiff
  rw [hlog] at hχdiff hψdiff hprod
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealCharacterPairZeroBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroPairExclusion
namespace OAI
namespace Ostmann
open Complex
theorem near_real_zero_inverse_mass (δ β : ℝ) (hδ : 0 < δ) (hβ : β < 1)
    (hnear : 1 - δ / 20 ≤ β) : 9 / 10 < δ * (1 / (1 + δ - β)) := by
  have hh := real_zero_shifted_mass δ (1 + δ - β) hδ (by linarith) (by linarith)
  simp only [div_eq_mul_inv] at hh ⊢
  nlinarith
theorem real_zero_pair_exclusion (e f : PrimitiveRealZero) (δ R S : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : δ * R ≤ 1 / 10) (hS : δ * S ≤ 1 / 10)
    (he : 1 - δ / 20 ≤ e.beta) (hf : 1 - δ / 20 ≤ f.beta)
    (hsingle : shiftedRealCharacterZeroSum e.asRealCharacter ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + R)
    (hpair : e.asRealCharacter ≠ f.asRealCharacter →
      shiftedRealCharacterZeroSum e.asRealCharacter ((1 + δ : ℝ) : ℂ) +
        shiftedRealCharacterZeroSum f.asRealCharacter ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + S) : e = f := by
  have hme := near_real_zero_inverse_mass δ e.beta hδ e.beta_lt_one he
  have hmf := near_real_zero_inverse_mass δ f.beta hδ f.beta_lt_one hf
  have heterm := e.kernel_le_zero_sum (1 + δ) (by linarith) (by linarith)
  have hfterm := f.kernel_le_zero_sum (1 + δ) (by linarith) (by linarith)
  have hcancel (C : ℝ) : δ * (1 / δ + C) = 1 + δ * C := by field_simp
  by_cases hχ : e.asRealCharacter = f.asRealCharacter
  · apply PrimitiveRealZero.eq_of_character_beta hχ
    by_contra hβ
    obtain ⟨i, hi⟩ := e.has_actual_index
    obtain ⟨j, hj⟩ := f.has_actual_index
    rw [← hχ] at hj
    have hij : i ≠ j := by
      intro hij
      apply hβ
      apply Complex.ofReal_injective
      rw [← hi, ← hj, hij]
    have hh := shifted_real_zero_pair_le e.asRealCharacter ((1 + δ : ℝ) : ℂ)
      (by simp; linarith) (by simp; linarith) i j hij
    rw [hi, hj, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re] at hh
    have hp := mul_le_mul_of_nonneg_left (hh.trans hsingle) hδ.le
    rw [hcancel] at hp
    simp only [one_div] at hme hmf
    nlinarith
  · have hh := (add_le_add heterm hfterm).trans (hpair hχ)
    have hp := mul_le_mul_of_nonneg_left hh hδ.le
    rw [hcancel] at hp
    nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RealZeroPairExclusion
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ActualPageUniqueness
namespace OAI
namespace Ostmann
open Complex
theorem exists_actual_page_uniqueness : ∃ κ : ℝ, 0 < κ ∧
    ∀ Q : ℕ, 2 ≤ Q → ∀ e f : PrimitiveRealZero,
      e.modulus ≤ Q → f.modulus ≤ Q →
      1 - κ / Real.log (4 * (Q : ℝ)) ≤ e.beta →
      1 - κ / Real.log (4 * (Q : ℝ)) ≤ f.beta → e = f := by
  obtain ⟨R, hR, hsingle⟩ := exists_real_zero_sum_upper
  obtain ⟨S, hS, hpair⟩ := exists_distinct_real_zero_sum_bound
  let D : ℝ := R + S + 10
  have hD : 0 < D := by dsimp [D]; positivity
  let κ : ℝ := 1 / (2000 * D)
  refine ⟨κ, by dsimp [κ]; positivity, ?_⟩
  intro Q hQ e f he hf hbe hbf
  let H : ℝ := Real.log (4 * (Q : ℝ))
  have hQr : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hH : 1 ≤ H := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 4 * (Q : ℝ))).mpr
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hHpos : 0 < H := by linarith
  have heLog : Real.log e.modulus ≤ H := by
    apply Real.log_le_log (by exact_mod_cast e.positive)
    have hh : (e.modulus : ℝ) ≤ Q := by exact_mod_cast he
    linarith
  have hfLog : Real.log f.modulus ≤ H := by
    apply Real.log_le_log (by exact_mod_cast f.positive)
    have hh : (f.modulus : ℝ) ≤ Q := by exact_mod_cast hf
    linarith
  let δ : ℝ := 1 / (100 * D * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity : 0 < 100 * D * H)).mpr
    have hh := mul_le_mul_of_nonneg_left hH hD.le
    dsimp [D] at *
    nlinarith
  have hRerr : δ * ((1 / 2) * Real.log e.modulus + R) ≤ 1 / 10 := by
    rw [show δ * ((1 / 2) * Real.log e.modulus + R) =
      ((1 / 2) * Real.log e.modulus + R) / (100 * D * H) by dsimp [δ]; ring]
    apply (div_le_iff₀ (by positivity : 0 < 100 * D * H)).mpr
    have hrh := mul_le_mul_of_nonneg_left hH hR.le
    have hsh := mul_nonneg hS.le hHpos.le
    dsimp [D]
    nlinarith
  have hSerr : δ * (4 * (Real.log e.modulus + Real.log f.modulus) + S) ≤ 1 / 10 := by
    rw [show δ * (4 * (Real.log e.modulus + Real.log f.modulus) + S) =
      (4 * (Real.log e.modulus + Real.log f.modulus) + S) / (100 * D * H) by
        dsimp [δ]; ring]
    apply (div_le_iff₀ (by positivity : 0 < 100 * D * H)).mpr
    have hsh := mul_le_mul_of_nonneg_left hH hS.le
    have hrh := mul_nonneg hR.le hHpos.le
    dsimp [D]
    nlinarith
  have hgap : κ / H = δ / 20 := by
    dsimp [κ, δ]
    field_simp
    ring
  apply real_zero_pair_exclusion e f δ
    ((1 / 2) * Real.log e.modulus + R)
    (4 * (Real.log e.modulus + Real.log f.modulus) + S)
    hδ hδ1 hRerr hSerr
  · change 1 - κ / H ≤ e.beta at hbe
    rwa [hgap] at hbe
  · change 1 - κ / H ≤ f.beta at hbf
    rwa [hgap] at hbf
  · simpa only [add_sub_cancel_left, add_assoc, PrimitiveRealZero.asRealCharacter] using
      hsingle e.asRealCharacter (1 + δ) (by linarith) (by linarith)
  · intro hne
    simpa only [add_sub_cancel_left, add_assoc, PrimitiveRealZero.asRealCharacter] using
      hpair e.asRealCharacter f.asRealCharacter hne (1 + δ) (by linarith) (by linarith)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ActualPageUniqueness
section M_OAI_NumberTheory_Ostmann_ZeroDensity_ActualLocalZeros
namespace OAI
namespace Ostmann
noncomputable def actualPageConstant : ℝ := Classical.choose exists_actual_page_uniqueness
theorem actualPageConstant_pos : 0 < actualPageConstant :=
  (Classical.choose_spec exists_actual_page_uniqueness).1
theorem actualPage_unique (Q : ℕ) (hQ : 2 ≤ Q) (e f : PrimitiveRealZero)
    (he : e.modulus ≤ Q) (hf : f.modulus ≤ Q)
    (hbe : 1 - actualPageConstant / Real.log (4 * (Q : ℝ)) ≤ e.beta)
    (hbf : 1 - actualPageConstant / Real.log (4 * (Q : ℝ)) ≤ f.beta) : e = f :=
  (Classical.choose_spec exists_actual_page_uniqueness).2 Q hQ e f he hf hbe hbf
noncomputable def actualLocalZero (q : ℕ) : Option PrimitiveRealZero := by
  classical
  exact if h : ∃ e : PrimitiveRealZero, e.modulus ∣ q ∧
      1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ e.beta then
    some (Classical.choose h) else none
theorem actualLocalZero_spec (q : ℕ) (e : PrimitiveRealZero)
    (he : actualLocalZero q = some e) :
    e.modulus ∣ q ∧ 1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ e.beta := by
  classical
  unfold actualLocalZero at he
  split at he
  next h =>
    have hh := Classical.choose_spec h
    have heq : Classical.choose h = e := Option.some.inj he
    rwa [heq] at hh
  next => simp at he
theorem actualLocalZero_complete (q : ℕ) (hq : 1 ≤ q) (e : PrimitiveRealZero)
    (he : e.modulus ∣ q)
    (hbe : 1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ e.beta) :
    actualLocalZero q = some e := by
  classical
  have hq2 : 2 ≤ q := by
    by_contra hn
    have hq1 : q = 1 := by omega
    have he1 : e.modulus = 1 := Nat.eq_one_of_dvd_one (hq1 ▸ he)
    exact e.modulus_ne_one he1
  unfold actualLocalZero
  rw [dite_eq_left ⟨e, he, hbe⟩]
  apply congrArg some
  have hh := Classical.choose_spec (show ∃ f : PrimitiveRealZero, f.modulus ∣ q ∧
      1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ f.beta from ⟨e, he, hbe⟩)
  exact actualPage_unique q hq2 _ e (Nat.le_of_dvd (by omega) hh.1)
    (Nat.le_of_dvd (by omega) he) hh.2 hbe
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_ActualLocalZeros
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterIndexedRealZero
namespace OAI
namespace Ostmann
noncomputable def indexedRealZero (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0) :
    PrimitiveRealZero where
  modulus := χ.modulus
  positive := χ.positive
  character := (χ.asReal hsq).character
  primitive := (χ.asReal hsq).primitive
  nontrivial := (χ.asReal hsq).nontrivial
  beta := ((actualCharacterZeros χ).zeros i).re
  beta_pos := ((actualCharacterZeros χ).in_strip i).1
  beta_lt_one := ((actualCharacterZeros χ).in_strip i).2
  zero := by
    change (χ.asReal hsq).asComplex.L (((actualCharacterZeros χ).zeros i).re : ℂ) = 0
    rw [χ.asReal_asComplex hsq]
    have he : (((actualCharacterZeros χ).zeros i).re : ℂ) = (actualCharacterZeros χ).zeros i := by
      apply Complex.ext <;> simp [him]
    rw [he]
    exact (actualCharacterZeros χ).actual_zero i
@[simp] theorem indexedRealZero_beta (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0) :
    (indexedRealZero χ i hsq him).beta = ((actualCharacterZeros χ).zeros i).re := rfl
@[simp] theorem indexedRealZero_character (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0) :
    (indexedRealZero χ i hsq him).asRealCharacter.asComplex = χ := χ.asReal_asComplex hsq
theorem indexedRealZero_canonical (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0)
    (q : ℕ) (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q)
    (hnear : 1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤
      ((actualCharacterZeros χ).zeros i).re) :
    actualLocalZero q = some (indexedRealZero χ i hsq him) :=
  actualLocalZero_complete q hq _ hdvd hnear
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterIndexedRealZero
section M_OAI_NumberTheory_Ostmann_ZeroDensity_OneZeroBoundaryCut
namespace OAI
namespace Ostmann
open Complex
theorem exists_two_point_cut (δ β : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 1 - 2 * δ ≤ a ∧ a ≤ 1 - δ ∧ δ / 2 ≤ |a - β| := by
  by_cases hβ : β ≤ 1 - 3 * δ / 2
  · refine ⟨1 - δ, by linarith, le_rfl, ?_⟩
    exact (show δ / 2 ≤ 1 - δ - β by linarith).trans (le_abs_self _)
  · refine ⟨1 - 2 * δ, le_rfl, by linarith, ?_⟩
    exact (show δ / 2 ≤ -(1 - 2 * δ - β) by linarith).trans (neg_le_abs _)
theorem one_zero_boundary_cut (Z : ℕ → ℂ) (δ T : ℝ)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 2 ≤ T)
    (hreal : ∀ i, |(Z i).im| ≤ T + 2 → 1 - 4 * δ ≤ (Z i).re → (Z i).im = 0)
    (hunique : ∀ i j, |(Z i).im| ≤ T + 2 → |(Z j).im| ≤ T + 2 →
      1 - 4 * δ ≤ (Z i).re → 1 - 4 * δ ≤ (Z j).re → i = j) :
    ∃ a : ℝ, 1 - 2 * δ ≤ a ∧ a ≤ 1 - δ ∧
      ∀ s : ℂ, ((s.re = a ∧ |s.im| ≤ T) ∨ (a ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| = T)) →
      ∀ i : ℕ, δ / 2 ≤ ‖s - Z i‖ := by
  classical
  have hcut : ∃ a : ℝ, 1 - 2 * δ ≤ a ∧ a ≤ 1 - δ ∧
      ∀ i, |(Z i).im| ≤ T + 2 → 1 - 4 * δ ≤ (Z i).re → δ / 2 ≤ |a - (Z i).re| := by
    by_cases hex : ∃ i, |(Z i).im| ≤ T + 2 ∧ 1 - 4 * δ ≤ (Z i).re
    · obtain ⟨i, hi, hni⟩ := hex
      obtain ⟨a, ha, ha', hagap⟩ := exists_two_point_cut δ (Z i).re hδ
      refine ⟨a, ha, ha', ?_⟩
      intro j hj hnj
      have he := hunique j i hj hi hnj hni
      simpa only [he] using hagap
    · refine ⟨1 - δ, by linarith, le_rfl, ?_⟩
      intro i hi hni
      exact (hex ⟨i, hi, hni⟩).elim
  obtain ⟨a, ha, ha', hasep⟩ := hcut
  refine ⟨a, ha, ha', ?_⟩
  intro s hs i
  have hsa : a ≤ s.re := by rcases hs with h | h <;> linarith [h.1]
  have hst : |s.im| ≤ T := by
    rcases hs with h | h
    · exact h.2
    · exact h.2.2.le
  by_cases hi : |(Z i).im| ≤ T + 2
  · by_cases hni : 1 - 4 * δ ≤ (Z i).re
    · rcases hs with hs | hs
      · have hg := hasep i hi hni
        have hn := Complex.abs_re_le_norm (s - Z i)
        simp only [Complex.sub_re, hs.1] at hn
        exact hg.trans hn
      · have him := hreal i hi hni
        have hn := Complex.abs_im_le_norm (s - Z i)
        rw [Complex.sub_im, him, sub_zero, hs.2.2] at hn
        linarith
    · have hn := Complex.re_le_norm (s - Z i)
      simp only [Complex.sub_re] at hn
      linarith
  · have htall := abs_add_le (s.im - (Z i).im) (-s.im)
    rw [show s.im - (Z i).im + -s.im = -(Z i).im by ring, abs_neg, abs_neg] at htall
    have hn := Complex.abs_im_le_norm (s - Z i)
    simp only [Complex.sub_im] at hn
    linarith [lt_of_not_ge hi]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_OneZeroBoundaryCut
section M_OAI_NumberTheory_Ostmann_Characters_CharacterResolventBound
namespace OAI
namespace Ostmann
open Complex
private theorem ratio_triangle_bound (U V D A δ : ℝ)
    (hU : 0 < U) (hV : 0 < V) (_hD : 0 ≤ D) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hsep : δ ≤ U) (hDA : D ≤ A) (htri : V ≤ U + D) :
    D / (U * V) ≤ A * (1 + A / δ) / V ^ 2 := by
  have hratio : V / U ≤ 1 + A / δ := by
    calc
      V / U ≤ (U + D) / U := div_le_div_of_nonneg_right htri hU.le
      _ = 1 + D / U := by rw [add_div, div_self hU.ne']
      _ ≤ 1 + A / U := by gcongr
      _ ≤ 1 + A / δ := by gcongr
  calc
    D / (U * V) = (D * (V / U)) / V ^ 2 := by field_simp
    _ ≤ (A * (1 + A / δ)) / V ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hDA hratio (div_nonneg hV.le hU.le) hA
theorem zero_resolvent_difference_bound (s w ρ : ℂ) (A δ : ℝ)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hsep : δ ≤ ‖s - ρ‖)
    (hshift : ‖w - s‖ ≤ A) (hre : 1 ≤ (w - ρ).re) :
    ‖(s - ρ)⁻¹ - (w - ρ)⁻¹‖ ≤
      A * (1 + A / δ) * ((w - ρ)⁻¹).re := by
  have hsp : 0 < ‖s - ρ‖ := hδ.trans_le hsep
  have hwp : 0 < ‖w - ρ‖ := by
    have hh := (Complex.re_le_norm (w - ρ))
    linarith
  have hsn : s - ρ ≠ 0 := norm_pos_iff.mp hsp
  have hwn : w - ρ ≠ 0 := norm_pos_iff.mp hwp
  have htri : ‖w - ρ‖ ≤ ‖s - ρ‖ + ‖w - s‖ := by
    have hh := norm_add_le (s - ρ) (w - s)
    rw [show s - ρ + (w - s) = w - ρ by ring] at hh
    exact hh
  have hkernel : 1 / ‖w - ρ‖ ^ 2 ≤ ((w - ρ)⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_right hre (sq_nonneg _)
  calc
    _ = ‖w - s‖ / (‖s - ρ‖ * ‖w - ρ‖) := by
      rw [inv_sub_inv hsn hwn, norm_div, norm_mul]
      congr 2
      ring
    _ ≤ A * (1 + A / δ) / ‖w - ρ‖ ^ 2 :=
      ratio_triangle_bound _ _ _ _ _ hsp hwp (norm_nonneg _) hA hδ hsep hshift htri
    _ = (A * (1 + A / δ)) * (1 / ‖w - ρ‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkernel (by positivity)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterResolventBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedLogDerivativeSeparated
namespace OAI
namespace Ostmann
open Complex Filter
open scoped BigOperators Topology
theorem completed_logDeriv_difference_bound (χ : PrimitiveComplexCharacter)
    (s w : ℂ) (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hw : w.re = 2) (hshift : ‖w - s‖ ≤ A)
    (hsep : ∀ i : ℕ, δ ≤ ‖s - (actualCharacterZeros χ).zeros i‖) :
    ‖logDeriv χ.completed s - logDeriv χ.completed w‖ ≤
      A * (1 + A / δ) * characterRealZeroSum χ w := by
  have hsne : χ.completed s ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := actualCharacterZeros_complete χ s ((χ.completed_zero_iff s).mp hz)
    have hh := hsep i
    rw [hi, sub_self, norm_zero] at hh
    linarith
  have hwne : χ.completed w ≠ 0 := χ.completed_ne_zero_right w (by linarith)
  have hsum := character_real_zero_summable χ w (by linarith) (by linarith)
  have hbound (n : ℕ) :
      ‖completedZeroPartialFraction χ ((n : ℝ) + 1) s -
        completedZeroPartialFraction χ ((n : ℝ) + 1) w‖ ≤
          A * (1 + A / δ) * characterRealZeroSum χ w := by
    rw [completedZeroPartialFraction_index_sum χ (faithfulCharacterZeroEquiv χ),
      completedZeroPartialFraction_index_sum χ (faithfulCharacterZeroEquiv χ),
      ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ (actualCharacterZeros χ).diskIndices ((n : ℝ) + 1),
          (A * (1 + A / δ)) * ((w - (actualCharacterZeros χ).zeros i)⁻¹).re := by
        apply Finset.sum_le_sum
        intro i _
        exact zero_resolvent_difference_bound s w _ A δ hA hδ (hsep i) hshift (by
          change 1 ≤ w.re - ((actualCharacterZeros χ).zeros i).re
          rw [hw]
          linarith [((actualCharacterZeros χ).in_strip i).2])
      _ ≤ A * (1 + A / δ) * characterRealZeroSum χ w := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.sum_le_tsum _ (fun i _ => by
          rw [realZeroKernel_complex_sub]
          exact realZeroKernel_nonneg (by linarith [((actualCharacterZeros χ).in_strip i).2]))
  have hlim := (completed_partial_fraction_difference_tendsto χ w s hwne hsne).norm
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CompletedLogDerivativeSeparated
section M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaHalfStripBound
namespace OAI
namespace Ostmann
open Complex
theorem gammaReal_logarithmic_half_strip : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ,
    1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv Complex.Gammaℝ s‖ ≤ B * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, hb⟩ := Complex.exists_norm_digamma_div_two_le_log
    (a := 1 / 2) (b := 3) (by norm_num)
  let D := |Real.log Real.pi| / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C + D + 1, by positivity, ?_⟩
  intro s hs hs'
  have hregular : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hn
    have hh := congrArg Complex.re hn
    simp only [div_ofNat_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlogpos : 0 < Real.log (|s.im| + 2) := hlog2.trans_le hlog
  have hDlog : |Real.log Real.pi| ≤ D * Real.log (|s.im| + 2) := by
    have hm := mul_le_mul_of_nonneg_left hlog hD
    dsimp [D] at hm
    rwa [div_mul_cancel₀ _ hlog2.ne'] at hm
  have hpi : ‖Complex.log (Real.pi : ℂ)‖ = |Real.log Real.pi| := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
  rw [gammaReal_logDeriv s hregular, norm_div, norm_ofNat]
  have hh := (norm_sub_le (Complex.digamma (s / 2)) (Complex.log (Real.pi : ℂ))).trans
    (add_le_add (hb s hs hs') (le_refl _))
  rw [hpi] at hh
  change ‖Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)‖ / 2 ≤ _
  nlinarith
theorem characterGamma_logarithmic_half_strip : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ.character) s‖ ≤
        B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := gammaReal_logarithmic_half_strip
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs'
  by_cases he : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    exact hb s hs (by linarith)
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := s)
      (gammaReal_analyticAt_pos (s + 1) (by simp; linarith)).differentiableAt
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa using hb (s + 1) (by simp; linarith) (by simp; linarith)
theorem characterGammaInverse_logarithmic_half_strip : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖logDeriv χ.gammaInverse s‖ ≤ B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := characterGamma_logarithmic_half_strip
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs2
  have he := logDeriv_fun_zpow (χ.gammaFactor_differentiableAt_pos s (by linarith)) (-1 : ℤ)
  have hi : logDeriv χ.gammaInverse s = -logDeriv (DirichletCharacter.gammaFactor χ.character) s := by
    rw [show χ.gammaInverse = (fun x => (DirichletCharacter.gammaFactor χ.character x)⁻¹) from rfl]
    simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] using he
  rw [hi, norm_neg]
  exact hb χ s hs hs2
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_GammaHalfStripBound
section M_OAI_NumberTheory_Ostmann_Characters_CharacterLogarithmicSeparation
namespace OAI
namespace Ostmann
open Complex
theorem character_logDeriv_logarithmic_separation : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ) (δ : ℝ),
      1 / 2 ≤ s.re → s.re ≤ 2 → 0 < δ →
      (∀ i : ℕ, δ ≤ ‖s - (actualCharacterZeros χ).zeros i‖) →
      ‖logDeriv χ.L s‖ ≤
        C * (Real.log χ.modulus + Real.log (|s.im| + 2) + 1) * (1 + δ⁻¹) := by
  obtain ⟨C0, hC0, hright⟩ := character_logDeriv_right_uniform_bound
  obtain ⟨B0, hB0, hzeros⟩ := exists_character_zero_sum_log_bound
  obtain ⟨B1, hB1, hgamma⟩ := characterGamma_logarithmic_half_strip
  obtain ⟨B2, hB2, hinv⟩ := characterGammaInverse_logarithmic_half_strip
  let D := C0 + B0 + B1 + B2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨5 * D, by positivity, ?_⟩
  intro χ s δ hs hs2 hδ hsep
  let w : ℂ := 2 + (s.im : ℂ) * I
  have hw : w.re = 2 := by simp [w]
  have hwi : w.im = s.im := by simp [w]
  have hshift : ‖w - s‖ ≤ 2 := by
    have he : w - s = ((2 - s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [w]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hdiff := completed_logDeriv_difference_bound χ s w 2 δ
    (by norm_num) hδ hw hshift hsep
  have hcne : χ.completed s ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := actualCharacterZeros_complete χ s ((χ.completed_zero_iff s).mp hz)
    have hh := hsep i
    rw [hi, sub_self, norm_zero] at hh
    linarith
  have hL : χ.L s ≠ 0 := by
    rw [χ.L_eq_completed_mul_all]
    exact mul_ne_zero hcne (χ.gammaInverse_ne_zero s (by linarith))
  have hcw := χ.completed_logDeriv_eq_add w (by linarith)
  have hls := χ.logDeriv_L_eq_completed_add s hL
  have hzsum := hzeros χ w (by linarith) (by linarith)
  have hr := hright χ w hw.ge
  have hgw := hgamma χ w (by linarith) (by linarith)
  have hgs := hinv χ s hs hs2
  rw [hwi] at hzsum hgw
  have hz : characterRealZeroSum χ w ≤
      C0 + (1 / 2) * Real.log χ.modulus + B0 * Real.log (|s.im| + 2) := by
    have hh := (Complex.re_le_norm (logDeriv χ.L w)).trans hr
    linarith
  have hbound : ‖logDeriv χ.L s‖ ≤
      (2 * (1 + 2 / δ)) *
        (C0 + (1 / 2) * Real.log χ.modulus + B0 * Real.log (|s.im| + 2)) +
          C0 + (B1 + B2) * Real.log (|s.im| + 2) := by
    have hc := norm_le_norm_sub_add (logDeriv χ.completed s) (logDeriv χ.completed w)
    have hwbound : ‖logDeriv χ.completed w‖ ≤ C0 + B1 * Real.log (|s.im| + 2) := by
      rw [hcw]
      exact (norm_add_le _ _).trans (add_le_add hr hgw)
    have hsbound : ‖logDeriv χ.L s‖ ≤ ‖logDeriv χ.completed s‖ +
        ‖logDeriv χ.gammaInverse s‖ := by rw [hls]; exact norm_add_le _ _
    have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    linarith
  let H := Real.log (|s.im| + 2)
  let L := Real.log χ.modulus + H + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hH : 0 ≤ H := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hD0 : C0 ≤ D := by dsimp [D]; linarith
  have hDhalf : 1 / 2 ≤ D := by dsimp [D]; linarith
  have hDB0 : B0 ≤ D := by dsimp [D]; linarith
  have hDB12 : B1 + B2 ≤ D := by dsimp [D]; linarith
  have hbase : C0 + (1 / 2) * Real.log χ.modulus + B0 * H ≤ D * L := by
    have h1 := mul_le_mul_of_nonneg_right hDhalf hq
    have h2 := mul_le_mul_of_nonneg_right hDB0 hH
    dsimp [L]
    nlinarith
  have hrest : C0 + (B1 + B2) * H ≤ D * L := by
    have hh := mul_le_mul_of_nonneg_right hDB12 hH
    have hnon := mul_nonneg hD.le hq
    dsimp [L]
    nlinarith
  have hcost : 2 * (1 + 2 / δ) ≤ 4 * (1 + δ⁻¹) := by
    simp only [div_eq_mul_inv]
    linarith
  have hrest' : D * L ≤ D * L * (1 + δ⁻¹) := by
    have hh := mul_nonneg (mul_nonneg hD.le hLpos.le) (inv_nonneg.mpr hδ.le)
    nlinarith
  calc
    _ ≤ (2 * (1 + 2 / δ)) * (C0 + (1 / 2) * Real.log χ.modulus + B0 * H) +
        (C0 + (B1 + B2) * H) := by simpa only [H, add_assoc] using hbound
    _ ≤ (2 * (1 + 2 / δ)) * (D * L) + D * L :=
      add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity)) hrest
    _ ≤ (4 * (1 + δ⁻¹)) * (D * L) + D * L * (1 + δ⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_right hcost (by positivity)) hrest'
    _ = _ := by dsimp [L, H]; ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterLogarithmicSeparation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszBoundary
namespace OAI
namespace Ostmann
open Complex
theorem character_riesz_boundary_data : ∃ c C : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ c ≤ actualPageConstant / 10 ∧ 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 4) + 1
      (∀ i : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T + 2 →
        1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
          analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1) ∧
      (∀ i j : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T + 2 →
        |((actualCharacterZeros χ).zeros j).im| ≤ T + 2 →
        1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros j).re → i = j) ∧
      ∃ a : ℝ, 1 - 2 * c / H ≤ a ∧ a ≤ 1 - c / H ∧
        ∀ s : ℂ, ((s.re = a ∧ |s.im| ≤ T) ∨
          (a ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| = T)) →
          χ.L s ≠ 0 ∧ ‖logDeriv χ.L s‖ ≤ C * H ^ 2 := by
  obtain ⟨c0, hc0, hnear⟩ := character_near_zero_simple
  obtain ⟨C0, hC0, hbound⟩ := character_logDeriv_logarithmic_separation
  let c := min (c0 / 4) (min (1 / 4) (actualPageConstant / 10))
  have hc : 0 < c := lt_min (by positivity) (lt_min (by norm_num)
    (div_pos actualPageConstant_pos (by norm_num)))
  have hc4 : c ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcp : c ≤ actualPageConstant / 10 := (min_le_right _ _).trans (min_le_right _ _)
  have hcc : 4 * c ≤ c0 := by
    have hh := min_le_left (c0 / 4) (min (1 / 4) (actualPageConstant / 10))
    dsimp [c]
    linarith
  refine ⟨c, C0 * (1 + 2 / c), hc, hc4, hcp, by positivity, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have htlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  let δ := c / H
  have hδ : 0 < δ := div_pos hc hHp
  have hδ4 : δ ≤ 1 / 4 := calc
    c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
    _ ≤ 1 / 4 := by simpa using hc4
  obtain ⟨hr, hu⟩ := hnear χ (T + 2) (by linarith)
  rw [show T + 2 + 2 = T + 4 by ring] at hr hu
  have hfrac : 4 * c / H ≤ c0 / H := div_le_div_of_nonneg_right hcc hHp.le
  have hr' (i : ℕ) (hi : |((actualCharacterZeros χ).zeros i).im| ≤ T + 2)
      (hn : 1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re) :
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
        analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1 := by
    apply hr i hi
    change 1 - c0 / H ≤ _
    linarith
  have hu' (i j : ℕ) (hi : |((actualCharacterZeros χ).zeros i).im| ≤ T + 2)
      (hj : |((actualCharacterZeros χ).zeros j).im| ≤ T + 2)
      (hni : 1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re)
      (hnj : 1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros j).re) : i = j := by
    apply hu i j hi hj <;> change 1 - c0 / H ≤ _ <;> linarith
  refine ⟨hr', hu', ?_⟩
  obtain ⟨a, ha, ha', hsep⟩ := one_zero_boundary_cut (actualCharacterZeros χ).zeros δ T
    hδ hδ4 hT (fun i hi hn => (hr' i hi (by simpa [δ, mul_div_assoc] using hn)).2.1)
    (fun i j hi hj hni hnj => hu' i j hi hj
      (by simpa [δ, mul_div_assoc] using hni) (by simpa [δ, mul_div_assoc] using hnj))
  refine ⟨a, by simpa [δ, mul_div_assoc] using ha, ha', ?_⟩
  intro s hs
  have hsa : a ≤ s.re := by
    rcases hs with hs | hs
    · exact hs.1.ge
    · exact hs.1
  have hs2 : s.re ≤ 2 := by
    rcases hs with hs | hs
    · rw [hs.1]; linarith
    · exact hs.2.1
  have hst : |s.im| ≤ T := by
    rcases hs with hs | hs
    · exact hs.2
    · exact hs.2.2.le
  have hspos : 1 / 2 ≤ s.re := by linarith
  have hdist := hsep s hs
  have hne : χ.L s ≠ 0 := by
    have hcn : χ.completed s ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := actualCharacterZeros_complete χ s ((χ.completed_zero_iff s).mp hz)
      have hh := hdist i
      rw [hi, sub_self, norm_zero] at hh
      linarith
    rw [χ.L_eq_completed_mul_all]
    exact mul_ne_zero hcn (χ.gammaInverse_ne_zero s (by linarith))
  refine ⟨hne, ?_⟩
  have hb := hbound χ s (δ / 2) hspos hs2 (by positivity) hdist
  have hlogs : Real.log χ.modulus + Real.log (|s.im| + 2) + 1 ≤ H := by
    have hh := Real.log_le_log (by positivity : 0 < |s.im| + 2)
      (show |s.im| + 2 ≤ T + 4 by linarith)
    dsimp [H]
    linarith
  have hinv : (δ / 2)⁻¹ = 2 * H / c := by dsimp [δ]; field_simp
  have hcost : 1 + (δ / 2)⁻¹ ≤ H * (1 + 2 / c) := by
    rw [hinv]
    calc
      1 + 2 * H / c ≤ H + 2 * H / c := add_le_add hH le_rfl
      _ = H * (1 + 2 / c) := by ring
  calc
    _ ≤ C0 * H * (H * (1 + 2 / c)) := hb.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hlogs hC0.le) hcost
        (by positivity) (by positivity))
    _ = _ := by ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszBoundary
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszDirichletIntegral
namespace OAI
namespace Ostmann
open Complex MeasureTheory
open scoped BigOperators
noncomputable def characterRieszMean (χ : PrimitiveComplexCharacter) (X : ℝ) : ℂ :=
  ∑' n : ℕ, characterMangoldtCoefficient χ n * rieszPrimeTest (n / X)
noncomputable def characterRieszVerticalTerm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n *
    rieszVerticalWeight X σ t
theorem characterRieszVerticalTerm_norm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (n : ℕ) (t : ℝ) :
    ‖characterRieszVerticalTerm χ X σ n t‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖ *
        ‖rieszVerticalWeight X σ t‖ := by
  rw [characterRieszVerticalTerm, norm_mul, characterMangoldt_riesz_term_norm]
theorem characterRieszVerticalTerm_integrable (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    Integrable (characterRieszVerticalTerm χ X σ n) := by
  apply ((rieszVerticalWeight_integrable X σ hX hσ).norm.const_mul
    ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖).mono'
  · exact ((characterMangoldt_riesz_term_continuous χ σ n).mul
      (rieszVerticalWeight_continuous X σ hX (by linarith))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => (characterRieszVerticalTerm_norm χ X σ n t).le)
theorem characterRieszVerticalTerm_summable_norm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n => ∫ t : ℝ, ‖characterRieszVerticalTerm χ X σ n t‖) := by
  have hsum : LSeriesSummable (characterMangoldtCoefficient χ) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by simpa using hσ)
  have hs := hsum.norm.mul_right (∫ t : ℝ, ‖rieszVerticalWeight X σ t‖)
  apply hs.congr
  intro n
  simp only [characterRieszVerticalTerm_norm, integral_const_mul]
theorem characterMangoldt_riesz_term_inversion (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, characterRieszVerticalTerm χ X σ n t) =
      characterMangoldtCoefficient χ n * rieszPrimeTest (n / X) := by
  by_cases hn : n = 0
  · subst n
    simp [characterRieszVerticalTerm, characterMangoldtCoefficient]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkernel (t : ℝ) : characterRieszVerticalTerm χ X σ n t =
      characterMangoldtCoefficient χ n *
        (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
          rieszMellinKernel (rieszMellinLine σ t) := by
    rw [characterRieszVerticalTerm, LSeries.term_of_ne_zero hn, rieszVerticalWeight,
      Complex.cpow_neg, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hnR.le hX.le, inv_div]
    push_cast
    ring
  simp_rw [hkernel, mul_assoc]
  rw [integral_const_mul]
  have hinv := rieszPrimeTest_mellin_inversion σ ((n : ℝ) / X) hσ (div_pos hnR hX)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
    (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
      rieszMellinKernel (rieszMellinLine σ t)) = _ at hinv
  rw [← hinv]
  ring
theorem characterRieszMean_eq_vertical_logDerivative (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 < σ) :
    characterRieszMean χ X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        (-logDeriv χ.L (rieszMellinLine σ t)) * rieszVerticalWeight X σ t := by
  unfold characterRieszMean
  calc
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, characterRieszVerticalTerm χ X σ n t :=
      tsum_congr (fun n => (characterMangoldt_riesz_term_inversion χ X σ hX hσ.le n).symm)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' n : ℕ, ∫ t : ℝ, characterRieszVerticalTerm χ X σ n t := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑' n : ℕ, characterRieszVerticalTerm χ X σ n t := by
      rw [integral_tsum_of_summable_integral_norm
        (characterRieszVerticalTerm_integrable χ X σ hX hσ.le)
        (characterRieszVerticalTerm_summable_norm χ X σ hσ)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [show (∑' n : ℕ, characterRieszVerticalTerm χ X σ n t) =
        LSeries (characterMangoldtCoefficient χ) (rieszMellinLine σ t) * rieszVerticalWeight X σ t from tsum_mul_right]
      rw [χ.mangoldt_LSeries_eq _ (by simpa using hσ)]
      simp only [logDeriv_apply, neg_div]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszDirichletIntegral
section M_OAI_NumberTheory_Ostmann_Characters_CharacterAbsoluteRightBound
namespace OAI
namespace Ostmann
open Complex LSeries
open scoped ComplexOrder
 theorem character_logDeriv_right_pole_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      ‖logDeriv χ.L s‖ ≤ 1 / (s.re - 1) + C := by
  obtain ⟨C, hC, hb⟩ := exists_vonMangoldt_series_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs2
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have ha : LSeriesSummable a (s.re : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ht : LSeriesSummable (characterMangoldtCoefficient χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character hs
  have hsame (n : ℕ) : ‖LSeries.term a s n‖ = ‖LSeries.term a (s.re : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  have hn (n : ℕ) : ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ ≤
      ‖LSeries.term a (s.re : ℂ) n‖ := by
    rw [← hsame n]
    apply LSeries.norm_term_le
    change ‖χ.character (n : ZMod χ.modulus) * a n‖ ≤ ‖a n‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.character.norm_le_one _)
  have hr (n : ℕ) : ‖LSeries.term a (s.re : ℂ) n‖ =
      (LSeries.term a (s.re : ℂ) n).re := by
    have hp : (0 : ℂ) ≤ a n := by
      change (0 : ℂ) ≤ (ArithmeticFunction.vonMangoldt n : ℂ)
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hh := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg hp s.re))
    simpa only [Complex.ofReal_re] using hh.symm
  calc
    _ = ‖LSeries (characterMangoldtCoefficient χ) s‖ := by
      rw [χ.mangoldt_LSeries_eq s hs, logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ := norm_tsum_le_tsum_norm ht.norm
    _ ≤ ∑' n, ‖LSeries.term a (s.re : ℂ) n‖ := ht.norm.tsum_le_tsum hn ha.norm
    _ = (LSeries a (s.re : ℂ)).re := by simp_rw [hr]; exact (Complex.re_tsum ha).symm
    _ ≤ ‖LSeries a (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ _ := hb s.re hs hs2
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterAbsoluteRightBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszTailEstimate
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
theorem rieszMellinKernel_im_bound (s : ℂ) (ht : 0 < |s.im|) :
    ‖rieszMellinKernel s‖ ≤ 1 / |s.im| ^ 2 := by
  have hs : 0 < ‖s‖ := ht.trans_le (Complex.abs_im_le_norm s)
  have hs1 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hprod : |s.im| ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [pow_two] using mul_le_mul (Complex.abs_im_le_norm s) hs1 ht.le (norm_nonneg s)
  rw [rieszMellinKernel, norm_div, norm_one, norm_mul]
  exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ht) hprod
noncomputable def rightRieszIntegrand (χ : PrimitiveComplexCharacter)
    (X σ t : ℝ) : ℂ :=
  -logDeriv χ.L (rieszMellinLine σ t) * rieszVerticalWeight X σ t
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszTailEstimate
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszLeftEstimate
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
noncomputable def rieszLineMajorant (t : ℝ) : ℝ := 9 * (1 + |t|) ^ (-(2 : ℝ))
theorem rieszLineMajorant_nonneg (t : ℝ) : 0 ≤ rieszLineMajorant t := by
  unfold rieszLineMajorant
  positivity
theorem rieszLineMajorant_integrable : Integrable rieszLineMajorant := by
  have hp : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (μ := volume) (E := ℝ)
      (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  change Integrable (fun t : ℝ => 9 * (1 + |t|) ^ (-(2 : ℝ)))
  simpa only [Real.norm_eq_abs] using hp.const_mul 9
theorem rieszMellinKernel_half_strip (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖rieszMellinKernel s‖ ≤ rieszLineMajorant s.im := by
  have h1 : 1 ≤ 2 * ‖s‖ := by linarith [Complex.re_le_norm s]
  have h2 : 1 ≤ 2 * ‖s + 1‖ := by
    have hh := Complex.re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re] at hh
    linarith
  have hsp : 0 < ‖s‖ := by linarith
  have hsp1 : 0 < ‖s + 1‖ := by linarith
  have ht1 := Complex.abs_im_le_norm s
  have ht2 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have ha : 0 < 1 + |s.im| := by positivity
  have hp : (1 + |s.im|) ^ 2 ≤ 9 * (‖s‖ * ‖s + 1‖) := by
    have hh := mul_le_mul (show 1 + |s.im| ≤ 3 * ‖s‖ by linarith)
      (show 1 + |s.im| ≤ 3 * ‖s + 1‖ by linarith) (by positivity) (by positivity)
    nlinarith
  rw [rieszMellinKernel, norm_div, norm_one, norm_mul, rieszLineMajorant,
    Real.rpow_neg (by positivity : 0 ≤ 1 + |s.im|), Real.rpow_two, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (sq_pos_of_pos ha)).mpr
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszLeftEstimate
section M_OAI_NumberTheory_Ostmann_ZeroDensity_WeightedRieszRectangle
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
theorem weightedRiesz_left_segment_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℂ → ℂ) (X a T M : ℝ), 0 < X → 1 / 2 ≤ a → 0 ≤ M →
      (∀ t ∈ Icc (-T) T, ‖f (rieszMellinLine a t)‖ ≤ M) →
      ‖∫ t in Icc (-T) T, f (rieszMellinLine a t) * rieszVerticalWeight X a t‖ ≤ K * M * X ^ a := by
  let J := ∫ t : ℝ, rieszLineMajorant t
  have hJ : 0 ≤ J := integral_nonneg rieszLineMajorant_nonneg
  refine ⟨J + 1, by linarith, ?_⟩
  intro f X a T M hX ha hM hb
  have hg : Integrable (fun t : ℝ => (M * X ^ a) * rieszLineMajorant t) :=
    rieszLineMajorant_integrable.const_mul _
  have hnorm : ‖∫ t in Icc (-T) T, f (rieszMellinLine a t) * rieszVerticalWeight X a t‖ ≤
      ∫ t in Icc (-T) T, (M * X ^ a) * rieszLineMajorant t := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hk := rieszMellinKernel_half_strip (rieszMellinLine a t) (by simpa using ha)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add] at hk
    rw [norm_mul, rieszVerticalWeight_norm X a t hX]
    have hh := mul_le_mul (hb t ht) (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le a))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hfull := setIntegral_le_integral hg
    (Filter.Eventually.of_forall (fun t => mul_nonneg (by positivity) (rieszLineMajorant_nonneg t)))
    (s := Icc (-T) T)
  simp only [integral_const_mul] at hnorm hfull
  apply (hnorm.trans hfull).trans
  dsimp only [J] at hJ ⊢
  nlinarith [mul_nonneg hM (Real.rpow_nonneg hX.le a)]
theorem weightedRiesz_horizontal_segment_bound (f : ℂ → ℂ)
    (X a b t M : ℝ) (hX : 1 ≤ X) (hab : a ≤ b) (ht : 0 < |t|) (hM : 0 ≤ M)
    (hb : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    ‖∫ σ in a..b, f ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (M * X ^ b / t ^ 2) * (b - a) := by
  have hXp : 0 < X := by linarith
  have hpoint : ∀ σ ∈ Ι a b,
      ‖f ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * X ^ b / t ^ 2 := by
    intro σ hσ
    have hσ' : σ ∈ Icc a b := by
      have hh := uIoc_subset_uIcc hσ
      rwa [uIcc_of_le hab] at hh
    have hk := rieszMellinKernel_im_bound ((σ : ℂ) + (t : ℂ) * I) (by simpa using ht)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, sq_abs] at hk
    have hx : X ^ σ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX hσ'.2
    rw [norm_mul, rieszContourWeight, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hXp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    have hh := mul_le_mul (hb σ hσ') (mul_le_mul hx hk (norm_nonneg _) (Real.rpow_nonneg hXp.le _))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hi
theorem rectangle_vertical_shift_residue_norm_bound (f : ℂ → ℂ) (a b c d : ℝ)
    (z : ℂ) (hzero : rectangleBoundaryIntegral f a b c d = I * z) :
    ‖(∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) - z‖ ≤
      ‖∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)‖ := by
  let R := ∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)
  let L := ∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)
  let U := ∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)
  let D := ∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)
  have he : I * (R - z) = I * L + U - D := by
    dsimp [rectangleBoundaryIntegral] at hzero
    dsimp [R, L, U, D]
    linear_combination hzero
  change ‖R - z‖ ≤ ‖L‖ + ‖U‖ + ‖D‖
  calc
    ‖R - z‖ = ‖I * (R - z)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖I * L + U - D‖ := by rw [he]
    _ ≤ ‖I * L + U‖ + ‖D‖ := norm_sub_le _ _
    _ ≤ (‖I * L‖ + ‖U‖) + ‖D‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [norm_mul, Complex.norm_I, one_mul]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_WeightedRieszRectangle
section M_OAI_NumberTheory_Ostmann_ZeroDensity_WeightedRieszTails
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
theorem inverse_square_tail_bound (f : ℝ → ℂ) (K T : ℝ) (hT : 0 < T)
    (hb : ∀ t > T, ‖f t‖ ≤ K / t ^ 2) :
    ‖∫ t in Ioi T, f t‖ ≤ K / T := by
  have hg : IntegrableOn (fun t : ℝ => K * t ^ (-(2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hn : ‖∫ t in Ioi T, f t‖ ≤ ∫ t in Ioi T, K * t ^ (-(2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := hT.trans ht
    simpa only [Real.rpow_neg hp.le, Real.rpow_two, div_eq_mul_inv] using hb t ht
  apply hn.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT]
  norm_num only [neg_add_cancel_left, neg_div_neg_eq, div_one, Real.rpow_neg_one]
  ring
theorem weightedRiesz_integrable (f : ℂ → ℂ) (X b M : ℝ) (hX : 0 < X) (hb : 1 ≤ b)
    (hc : Continuous (fun t : ℝ => f (rieszMellinLine b t)))
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine b t)‖ ≤ M) :
    Integrable (fun t => f (rieszMellinLine b t) * rieszVerticalWeight X b t) := by
  apply ((rieszVerticalWeight_integrable X b hX hb).norm.const_mul M).mono'
    ((hc.mul (rieszVerticalWeight_continuous X b hX (by linarith))).aestronglyMeasurable)
  filter_upwards with t
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)
theorem weightedRiesz_both_tails (f : ℂ → ℂ) (X b M T : ℝ)
    (hX : 0 < X) (hM : 0 ≤ M) (hT : 0 < T)
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine b t)‖ ≤ M) :
    ‖∫ t in Ioi T, f (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤ M * X ^ b / T ∧
    ‖∫ t in Iic (-T), f (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤ M * X ^ b / T := by
  have hpoint (t : ℝ) (ht : t ≠ 0) :
      ‖f (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤ M * X ^ b / t ^ 2 := by
    have hi : 0 < |(rieszMellinLine b t).im| := by
      simpa [rieszMellinLine] using abs_pos.mpr ht
    have hk := rieszMellinKernel_im_bound (rieszMellinLine b t) hi
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, sq_abs] at hk
    rw [norm_mul, rieszVerticalWeight_norm X b t hX]
    calc
      _ ≤ M * (X ^ b * (1 / t ^ 2)) :=
        mul_le_mul (hbound t) (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le _))
          (by positivity) hM
      _ = _ := by ring
  constructor
  · exact inverse_square_tail_bound _ (M * X ^ b) T hT
      (fun t ht => hpoint t (ne_of_gt (hT.trans ht)))
  · rw [← integral_comp_neg_Ioi T (fun t => f (rieszMellinLine b t) * rieszVerticalWeight X b t)]
    apply inverse_square_tail_bound _ (M * X ^ b) T hT
    intro t ht
    simpa only [neg_sq] using hpoint (-t) (neg_ne_zero.mpr (ne_of_gt (hT.trans ht)))
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_WeightedRieszTails
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszTruncation
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
theorem integral_three_parts (f : ℝ → ℂ) (hf : Integrable f) (T : ℝ) :
    (∫ t : ℝ, f t) = (∫ t in Iic (-T), f t) + (∫ t in -T..T, f t) +
      (∫ t in Ioi T, f t) := by
  have hfull := intervalIntegral.integral_Iic_add_Ioi (b := T) hf.integrableOn hf.integrableOn
  have hseg := intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T)
    hf.integrableOn hf.integrableOn
  linear_combination hseg - hfull
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszTruncation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszResidueTruncation
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
theorem riesz_residue_truncation (f : ℂ → ℂ) (X b M T : ℝ) (v : ℂ)
    (hX : 0 < X) (hb : 1 ≤ b) (hM : 0 ≤ M) (hT : 0 < T)
    (hc : Continuous (fun t : ℝ => f (rieszMellinLine b t)))
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine b t)‖ ≤ M) :
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, f (rieszMellinLine b t) * rieszVerticalWeight X b t) - v‖ ≤
      ‖(∫ t in -T..T, f (rieszMellinLine b t) * rieszVerticalWeight X b t) -
          ((2 * Real.pi : ℝ) : ℂ) * v‖ + 2 * M * X ^ b / T := by
  let F : ℝ → ℂ := fun t => f (rieszMellinLine b t) * rieszVerticalWeight X b t
  let τ : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let q : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hnorm : ‖τ‖ ≤ 1 := by
    dsimp [τ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hτ : τ * q = 1 := by
    dsimp [τ, q]
    norm_cast
    exact div_mul_cancel₀ 1 (by positivity : 2 * Real.pi ≠ 0)
  have hi : Integrable F := weightedRiesz_integrable f X b M hX hb hc hbound
  obtain ⟨hp, hn⟩ := weightedRiesz_both_tails f X b M T hX hM hT hbound
  have he : τ * (∫ t : ℝ, F t) - v = τ *
      ((∫ t in Iic (-T), F t) + ((∫ t in -T..T, F t) - q * v) + (∫ t in Ioi T, F t)) := by
    rw [integral_three_parts F hi T]
    linear_combination (congrArg (fun z : ℂ => z * v) hτ)
  change ‖τ * (∫ t : ℝ, F t) - v‖ ≤ ‖(∫ t in -T..T, F t) - q * v‖ + _
  rw [he, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
  have hh := (norm_add_le ((∫ t in Iic (-T), F t) + ((∫ t in -T..T, F t) - q * v))
    (∫ t in Ioi T, F t)).trans
    (add_le_add (norm_add_le (∫ t in Iic (-T), F t) ((∫ t in -T..T, F t) - q * v)) le_rfl)
  change ‖∫ t in Ioi T, F t‖ ≤ _ at hp
  change ‖∫ t in Iic (-T), F t‖ ≤ _ at hn
  calc
    _ ≤ ‖∫ t in Iic (-T), F t‖ + ‖(∫ t in -T..T, F t) - q * v‖ +
        ‖∫ t in Ioi T, F t‖ := hh
    _ ≤ M * X ^ b / T + ‖(∫ t in -T..T, F t) - q * v‖ + M * X ^ b / T :=
      add_le_add (add_le_add hn le_rfl) hp
    _ = _ := by ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszResidueTruncation
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszResidueBound
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
theorem character_logDeriv_right_continuous (χ : PrimitiveComplexCharacter)
    (b : ℝ) (hb : 1 < b) :
    Continuous (fun t : ℝ => -logDeriv χ.L (rieszMellinLine b t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn := χ.L_ne_zero_one_le_re (rieszMellinLine b t) (by simpa using hb.le)
  exact (((χ.L_analytic _).deriv.div (χ.L_analytic _) hn).neg.continuousAt).comp
    (rieszMellinLine_continuous b).continuousAt
theorem characterRieszMean_residue_rectangle_bound : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X a b T M : ℝ) (v : ℂ),
      1 ≤ X → 1 / 2 ≤ a → a ≤ b → 1 < b → b ≤ 2 → 0 < T → 0 ≤ M →
      rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s)
        a b (-T) T = I * (((2 * Real.pi : ℝ) : ℂ) * v) →
      (∀ s : ℂ, ((s.re = a ∧ |s.im| ≤ T) ∨
        (a ≤ s.re ∧ s.re ≤ b ∧ |s.im| = T)) → ‖logDeriv χ.L s‖ ≤ M) →
      ‖characterRieszMean χ X - v‖ ≤ K * M * X ^ a +
        2 * (M * X ^ b / T ^ 2) * (b - a) +
        2 * (1 / (b - 1) + C) * X ^ b / T := by
  obtain ⟨K, hK, hleft⟩ := weightedRiesz_left_segment_bound
  obtain ⟨C, hC, hright⟩ := character_logDeriv_right_pole_bound
  refine ⟨K, C, hK, hC, ?_⟩
  intro χ X a b T M v hX ha hab hb hb2 hT hM hres hedge
  have hXp : 0 < X := by linarith
  have hlow (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖-logDeriv χ.L (rieszMellinLine a t)‖ ≤ M := by
    rw [norm_neg]
    apply hedge
    left
    exact ⟨rieszMellinLine_re _ _, by simpa [rieszMellinLine] using abs_le.mpr ht⟩
  have he (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : |t| = T) :
      ‖-logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    rw [norm_neg]
    apply hedge
    right
    simpa using And.intro hσ.1 (And.intro hσ.2 ht)
  have hl := hleft (fun s => -logDeriv χ.L s) X a T M hXp ha hM hlow
  have hl' : ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ ≤ K * M * X ^ a := by
    simpa only [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
      integral_Icc_eq_integral_Ioc, rightRieszIntegrand] using hl
  have hu := weightedRiesz_horizontal_segment_bound (fun s => -logDeriv χ.L s)
    X a b T M hX hab (by simpa [abs_of_pos hT]) hM
    (fun σ hσ => he σ T hσ (abs_of_pos hT))
  have hd := weightedRiesz_horizontal_segment_bound (fun s => -logDeriv χ.L s)
    X a b (-T) M hX hab (by simpa [abs_neg, abs_of_pos hT]) hM
    (fun σ hσ => he σ (-T) hσ (by rw [abs_neg, abs_of_pos hT]))
  rw [neg_sq] at hd
  have hv := rectangle_vertical_shift_residue_norm_bound _ a b (-T) T _ hres
  have hrightBound (t : ℝ) : ‖-logDeriv χ.L (rieszMellinLine b t)‖ ≤ 1 / (b - 1) + C := by
    simpa only [norm_neg, rieszMellinLine_re] using hright χ (rieszMellinLine b t)
      (by simpa using hb) (by simpa using hb2)
  have ht := riesz_residue_truncation (fun s => -logDeriv χ.L s) X b
    (1 / (b - 1) + C) T v hXp hb.le (by positivity) hT
    (character_logDeriv_right_continuous χ b hb) hrightBound
  rw [← characterRieszMean_eq_vertical_logDerivative χ X b hXp hb] at ht
  change ‖(∫ t in -T..T, rightRieszIntegrand χ X b t) - _‖ ≤
    ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ + _ + _ at hv
  change ‖characterRieszMean χ X - v‖ ≤
    ‖(∫ t in -T..T, rightRieszIntegrand χ X b t) - ((2 * Real.pi : ℝ) : ℂ) * v‖ + _ at ht
  change ‖∫ σ in a..b, -logDeriv χ.L ((σ : ℂ) + (T : ℂ) * I) *
    rieszContourWeight X ((σ : ℂ) + (T : ℂ) * I)‖ ≤ _ at hu
  change ‖∫ σ in a..b, -logDeriv χ.L ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) *
    rieszContourWeight X ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ _ at hd
  change ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ ≤ _ at hl'
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszResidueBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszLocalBound
namespace OAI
namespace Ostmann
open Complex
theorem character_riesz_local_bound : ∃ c A B E : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ c ≤ actualPageConstant / 10 ∧ 0 < A ∧ 0 < B ∧ 0 < E ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 4) + 1
      ∃ e : Option ℕ,
        (∀ i, e = some i → 1 - 2 * c / H < ((actualCharacterZeros χ).zeros i).re ∧
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
        (∀ i, 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          |((actualCharacterZeros χ).zeros i).im| ≤ T → e = some i) ∧
        ∀ X b : ℝ, 1 ≤ X → 1 < b → b ≤ 2 →
          ‖characterRieszMean χ X - characterRieszZeroTerm χ X e‖ ≤
            A * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
              2 * (1 / (b - 1) + E) * X ^ b / T := by
  obtain ⟨c, C, hc, hc4, hcp, hC, hdata⟩ := character_riesz_boundary_data
  obtain ⟨K, E, hK, hE, hrect⟩ := characterRieszMean_residue_rectangle_bound
  refine ⟨c, K * C, 4 * C, E, hc, hc4, hcp, by positivity, by positivity, hE, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have htlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  have hδ : 0 < c / H := div_pos hc hHp
  have hδ4 : c / H ≤ 1 / 4 := calc
    c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
    _ ≤ 1 / 4 := by simpa using hc4
  obtain ⟨hr, hu, a, ha, ha', hedge⟩ := hdata χ T hT
  change 1 - 2 * c / H ≤ a at ha
  change a ≤ 1 - c / H at ha'
  have ha0 : 1 / 2 ≤ a := by rw [mul_div_assoc] at ha; linarith
  have ha1 : a < 1 := by linarith
  have hreal (i : ℕ) (hi : a ≤ ((actualCharacterZeros χ).zeros i).re)
      (hit : |((actualCharacterZeros χ).zeros i).im| ≤ T) :
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
        analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1 := by
    apply hr i (by linarith)
    change 1 - 4 * c / H ≤ _
    have hh : 0 ≤ c / H := hδ.le
    rw [mul_div_assoc] at ha ⊢
    linarith
  have huniq (i j : ℕ) (hi : a ≤ ((actualCharacterZeros χ).zeros i).re)
      (hj : a ≤ ((actualCharacterZeros χ).zeros j).re)
      (hit : |((actualCharacterZeros χ).zeros i).im| ≤ T)
      (hjt : |((actualCharacterZeros χ).zeros j).im| ≤ T) : i = j := by
    apply hu i j (by linarith) (by linarith)
    · change 1 - 4 * c / H ≤ _
      rw [mul_div_assoc] at ha ⊢
      linarith
    · change 1 - 4 * c / H ≤ _
      rw [mul_div_assoc] at ha ⊢
      linarith
  obtain ⟨e, he, hecomplete, heres⟩ := character_riesz_zero_selection χ a T
    (by linarith) ha1 (by linarith) (fun s hs ht => (hedge s (.inl ⟨hs, ht⟩)).1)
    hreal huniq
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hai, hsq, him⟩ := he i hi
    exact ⟨ha.trans_lt hai, hsq, him⟩
  · intro i hi hit
    exact hecomplete i (ha'.trans hi) hit
  · intro X b hX hb hb2
    have hab : a ≤ b := ha1.le.trans hb.le
    have hbound (s : ℂ) (hs : (s.re = a ∧ |s.im| ≤ T) ∨
        (a ≤ s.re ∧ s.re ≤ b ∧ |s.im| = T)) : ‖logDeriv χ.L s‖ ≤ C * H ^ 2 := by
      apply (hedge s _).2
      rcases hs with hs | hs
      · exact .inl hs
      · exact .inr ⟨hs.1, hs.2.1.trans hb2, hs.2.2⟩
    have hh := hrect χ X a b T (C * H ^ 2) (characterRieszZeroTerm χ X e)
      hX ha0 hab hb hb2 (by linarith) (by positivity)
      (heres X b (by linarith) hb) hbound
    have hx : X ^ a ≤ X ^ (1 - c / H) := Real.rpow_le_rpow_of_exponent_le hX ha'
    have hfirst := mul_le_mul_of_nonneg_left hx (show 0 ≤ K * (C * H ^ 2) by positivity)
    have hlen : b - a ≤ 2 := by linarith
    have hsecond := mul_le_mul_of_nonneg_left hlen
      (show 0 ≤ 2 * (C * H ^ 2 * X ^ b / T ^ 2) by positivity)
    calc
      _ ≤ K * (C * H ^ 2) * X ^ a +
          2 * (C * H ^ 2 * X ^ b / T ^ 2) * (b - a) +
          2 * (1 / (b - 1) + E) * X ^ b / T := hh
      _ ≤ K * (C * H ^ 2) * X ^ (1 - c / H) +
          2 * (C * H ^ 2 * X ^ b / T ^ 2) * 2 +
          2 * (1 / (b - 1) + E) * X ^ b / T := by linarith
      _ = _ := by ring
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszLocalBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszExponentialParameters
namespace OAI
namespace Ostmann
open Filter Asymptotics
theorem riesz_polynomial_absorption (C d : ℝ) (hd : 0 < d) :
    ∀ᶠ y : ℝ in atTop, C * (y ^ 2 + 1) ≤ Real.exp (d * y) := by
  have hp := (isLittleO_pow_exp_pos_mul_atTop 2 hd).const_mul_left C
  have hc := (isLittleO_pow_exp_pos_mul_atTop 0 hd).const_mul_left C
  have hb := (hp.add hc).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb] with y hy
  have hh := (le_abs_self (C * y ^ 2 + C)).trans (by
    simpa only [pow_zero, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), one_mul] using hy)
  nlinarith
theorem riesz_exponential_error (c A B E : ℝ) (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∀ᶠ y : ℝ in atTop, ∀ H : ℝ, 0 < H → H ≤ 3 * y →
      A * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 - c / H) +
        B * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 +
        2 * (1 / ((1 + 1 / y ^ 2) - 1) + E) *
          (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
        3 * Real.exp (y ^ 2 - (c / 6) * y) := by
  let d := c / 6
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 2 * d ≤ 1 := by dsimp [d]; linarith
  have hp1 := riesz_polynomial_absorption (9 * A) d hd
  have hp2 := riesz_polynomial_absorption (9 * B * Real.exp 1) d hd
  have hp3 := riesz_polynomial_absorption (2 * (1 + E) * Real.exp 1) d hd
  filter_upwards [hp1, hp2, hp3, eventually_ge_atTop (1 : ℝ)] with y hyA hyB hyE hy1
  intro H hH hHy
  have hy0 : 0 < y := by linarith
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
  have hH2 : H ^ 2 ≤ 9 * y ^ 2 := by nlinarith
  have h1 : A * H ^ 2 ≤ Real.exp (d * y) := by
    apply le_trans _ hyA
    nlinarith [mul_le_mul_of_nonneg_left hH2 hA]
  have h2 : B * H ^ 2 * Real.exp 1 ≤ Real.exp (d * y) := by
    apply le_trans _ hyB
    have he := Real.exp_pos (1 : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hH2 (mul_nonneg hB he.le)]
  have h3 : 2 * (y ^ 2 + E) * Real.exp 1 ≤ Real.exp (d * y) := by
    apply le_trans _ hyE
    have he := Real.exp_pos (1 : ℝ)
    nlinarith [mul_nonneg hE (sq_nonneg y),
      mul_nonneg (mul_nonneg hE (sq_nonneg y)) he.le]
  have hrpow (r : ℝ) : (Real.exp (y ^ 2)) ^ r = Real.exp (y ^ 2 * r) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hr : (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) =
      Real.exp (y ^ 2) * Real.exp 1 := by
    rw [hrpow, show y ^ 2 * (1 + 1 / y ^ 2) = y ^ 2 + 1 by field_simp,
      Real.exp_add]
  have hgap : y ^ 2 * (1 - c / H) ≤ y ^ 2 - 2 * d * y := by
    have hh : c * y / 3 ≤ c / H * y ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hHy (show 0 ≤ c * y by positivity)
      rw [show c / H * y ^ 2 = c * y ^ 2 / H by ring]
      apply (le_div_iff₀ hH).mpr
      nlinarith
    dsimp [d]
    nlinarith
  have ht1 : A * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 - c / H) ≤
      Real.exp (y ^ 2 - d * y) := by
    rw [hrpow]
    calc
      _ ≤ Real.exp (d * y) * Real.exp (y ^ 2 - 2 * d * y) :=
        mul_le_mul h1 (Real.exp_le_exp.mpr hgap) (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ht2 : B * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 ≤
      Real.exp (y ^ 2 - d * y) := by
    rw [hr, ← Real.exp_nat_mul]
    calc
      _ = (B * H ^ 2 * Real.exp 1) * Real.exp (y ^ 2 - 2 * y) := by
        rw [Real.exp_sub]; ring_nf
      _ ≤ Real.exp (d * y) * Real.exp (y ^ 2 - 2 * y) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have ht3 : 2 * (1 / ((1 + 1 / y ^ 2) - 1) + E) *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
      Real.exp (y ^ 2 - d * y) := by
    rw [hr, show 1 / ((1 + 1 / y ^ 2) - 1) = y ^ 2 by field_simp; ring]
    calc
      _ = (2 * (y ^ 2 + E) * Real.exp 1) * Real.exp (y ^ 2 - y) := by
        rw [Real.exp_sub]; ring
      _ ≤ Real.exp (d * y) * Real.exp (y ^ 2 - y) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  dsimp [d] at ht1 ht2 ht3
  linarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_RieszExponentialParameters
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszLocalDecay
namespace OAI
namespace Ostmann
open Filter
theorem character_riesz_height_log_bound (χ : PrimitiveComplexCharacter) (y : ℝ)
    (hy : 5 ≤ y) (hχ : (χ.modulus : ℝ) ≤ Real.exp y) :
    0 < Real.log χ.modulus + Real.log (Real.exp y + 4) + 1 ∧
      Real.log χ.modulus + Real.log (Real.exp y + 4) + 1 ≤ 3 * y := by
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (Real.exp y + 4) := Real.log_nonneg (by linarith [Real.exp_pos y])
  refine ⟨by linarith, ?_⟩
  have hqy : Real.log χ.modulus ≤ y := by
    simpa only [Real.log_exp] using Real.log_le_log (by exact_mod_cast χ.positive) hχ
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hty : Real.log (Real.exp y + 4) ≤ Real.log 2 + y := by
    calc
      _ ≤ Real.log (2 * Real.exp y) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterRieszLocalDecay
section M_OAI_NumberTheory_Ostmann_Characters_CharacterPageComparison
namespace OAI
namespace Ostmann
open Complex
theorem local_page_fraction (χ : PrimitiveComplexCharacter) (q : ℕ) (T c : ℝ)
    (hq : 1 ≤ q) (hqT : (q : ℝ) ≤ T) (hT : 2 ≤ T)
    (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10) :
    2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) ≤
      actualPageConstant / Real.log (4 * (q : ℝ)) := by
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  let L := Real.log (4 * (q : ℝ))
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hlogq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hlogT : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  have hLp : 0 < L := Real.log_pos (by linarith)
  have hlog : Real.log (q : ℝ) ≤ Real.log (T + 4) := Real.log_le_log hqp (by linarith)
  have hL : L ≤ 4 * H := by
    have he : L = Real.log 4 + Real.log (q : ℝ) := by
      dsimp [L]
      rw [Real.log_mul (by norm_num) hqp.ne']
    rw [he]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    dsimp [H] at hH ⊢
    linarith
  change 2 * c / H ≤ actualPageConstant / L
  apply (div_le_div_iff₀ hHp hLp).mpr
  have hm := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * c)
  have hc8 : 8 * c ≤ actualPageConstant := by linarith [actualPageConstant_pos]
  have hh := mul_le_mul_of_nonneg_right hc8 hHp.le
  nlinarith
theorem selected_riesz_zero_canonical (χ : PrimitiveComplexCharacter) (q i : ℕ)
    (T c : ℝ) (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q) (hqT : (q : ℝ) ≤ T)
    (hT : 2 ≤ T) (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0)
    (hbeta : 1 - 2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) <
      ((actualCharacterZeros χ).zeros i).re) :
    actualLocalZero q = some (indexedRealZero χ i hsq him) := by
  apply indexedRealZero_canonical χ i hsq him q hq hdvd
  have hh := local_page_fraction χ q T c hq hqT hT hc hcp
  linarith
noncomputable def canonicalCharacterRieszTerm (χ : PrimitiveComplexCharacter)
    (q : ℕ) (X : ℝ) : ℂ := by
  classical
  exact match actualLocalZero q with
  | none => 0
  | some e => if e.asRealCharacter.asComplex = χ then
      -rieszContourWeight X (e.beta : ℂ) else 0
theorem selected_riesz_term_eq_canonical (χ : PrimitiveComplexCharacter) (q i : ℕ)
    (T c X : ℝ) (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q) (hqT : (q : ℝ) ≤ T)
    (hT : 2 ≤ T) (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0)
    (hbeta : 1 - 2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) <
      ((actualCharacterZeros χ).zeros i).re) :
    characterRieszZeroTerm χ X (some i) = canonicalCharacterRieszTerm χ q X := by
  have he := selected_riesz_zero_canonical χ q i T c hq hdvd hqT hT hc hcp hsq him hbeta
  have hz : (((actualCharacterZeros χ).zeros i).re : ℂ) = (actualCharacterZeros χ).zeros i := by
    apply Complex.ext <;> simp [him]
  simp only [canonicalCharacterRieszTerm, he, indexedRealZero_character, ↓reduceIte,
    indexedRealZero_beta, hz, characterRieszZeroTerm]
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_Characters_CharacterPageComparison
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CanonicalRieszKernelBound
namespace OAI
namespace Ostmann
open Complex
noncomputable def pageRieszKernelNorm (q : ℕ) : ℝ :=
  ‖rieszMellinKernel (pageBeta (actualLocalZero q) : ℂ)‖
theorem page_beta_half_for_large_modulus : ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
    1 / 2 ≤ pageBeta (actualLocalZero q) := by
  let N := ⌈Real.exp (2 * actualPageConstant)⌉₊ + 1
  refine ⟨N, ?_⟩
  intro q hq
  have hqpos : 1 ≤ q := by dsimp [N] at hq; omega
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have he : Real.exp (2 * actualPageConstant) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (2 * actualPageConstant)⌉₊ ≤ q by dsimp [N] at hq; omega))
  have hL : 2 * actualPageConstant ≤ Real.log (4 * (q : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith : 0 < 4 * (q : ℝ))).mpr (he.trans (by linarith))
  have hLp : 0 < Real.log (4 * (q : ℝ)) := Real.log_pos (by linarith)
  have hfrac : actualPageConstant / Real.log (4 * (q : ℝ)) ≤ 1 / 2 :=
    (div_le_iff₀ hLp).mpr (by linarith)
  cases heq : actualLocalZero q with
  | none => norm_num [pageBeta]
  | some e =>
    have hb := (actualLocalZero_spec q e heq).2
    change 1 / 2 ≤ e.beta
    linarith
theorem canonical_riesz_kernel_bound : ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, pageRieszKernelNorm q ≤ C := by
  classical
  obtain ⟨N, hN⟩ := page_beta_half_for_large_modulus
  let S := ∑ q ∈ Finset.range N, pageRieszKernelNorm q
  have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => norm_nonneg _)
  refine ⟨10 + S, by positivity, ?_⟩
  intro q
  by_cases hq : N ≤ q
  · have hh := rieszMellinKernel_half_strip (pageBeta (actualLocalZero q) : ℂ)
      (by simpa using hN q hq)
    have hk : pageRieszKernelNorm q ≤ 9 := by
      simpa [pageRieszKernelNorm, rieszLineMajorant] using hh
    linarith
  · have hs : pageRieszKernelNorm q ≤ S := Finset.single_le_sum (f := pageRieszKernelNorm) (a := q)
      (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hq))
    linarith
theorem canonicalCharacterRieszTerm_norm_bound (χ : PrimitiveComplexCharacter)
    (q : ℕ) (X C : ℝ) (hX : 0 < X) (hC : 0 ≤ C)
    (hbound : pageRieszKernelNorm q ≤ C) :
    ‖canonicalCharacterRieszTerm χ q X‖ ≤ C * X ^ pageBeta (actualLocalZero q) := by
  classical
  cases he : actualLocalZero q with
  | none => simp only [canonicalCharacterRieszTerm, he, norm_zero, pageBeta]; positivity
  | some e =>
    by_cases hc : e.asRealCharacter.asComplex = χ
    · simp only [canonicalCharacterRieszTerm, he, hc, ↓reduceIte, norm_neg,
        rieszContourWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
        Complex.ofReal_re, pageBeta]
      have hh : ‖rieszMellinKernel (e.beta : ℂ)‖ ≤ C := by
        simpa only [pageRieszKernelNorm, he, pageBeta] using hbound
      nlinarith [Real.rpow_pos_of_pos hX e.beta]
    · simp only [canonicalCharacterRieszTerm, he, hc, ↓reduceIte, norm_zero, pageBeta]
      positivity
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CanonicalRieszKernelBound
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterCanonicalRieszComparison
namespace OAI
namespace Ostmann
open Complex
theorem character_riesz_term_comparison (χ : PrimitiveComplexCharacter) (q : ℕ)
    (T c X C : ℝ) (e : Option ℕ)
    (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q) (hqT : (q : ℝ) ≤ T) (hT : 2 ≤ T)
    (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10) (hX : 1 ≤ X) (hC : 0 ≤ C)
    (hkernel : pageRieszKernelNorm q ≤ C)
    (he : ∀ i, e = some i →
      1 - 2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) <
        ((actualCharacterZeros χ).zeros i).re ∧
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0)
    (hec : ∀ i, 1 - c / (Real.log χ.modulus + Real.log (T + 4) + 1) ≤
      ((actualCharacterZeros χ).zeros i).re →
      |((actualCharacterZeros χ).zeros i).im| ≤ T → e = some i) :
    ‖characterRieszZeroTerm χ X e - canonicalCharacterRieszTerm χ q X‖ ≤
      C * X ^ (1 - c / (Real.log χ.modulus + Real.log (T + 4) + 1)) := by
  classical
  have hXp : 0 < X := by linarith
  cases e with
  | some i =>
    obtain ⟨hbeta, hsq, him⟩ := he i rfl
    rw [selected_riesz_term_eq_canonical χ q i T c X hq hdvd hqT hT hc hcp hsq him hbeta,
      sub_self, norm_zero]
    positivity
  | none =>
    simp only [characterRieszZeroTerm, zero_sub, norm_neg]
    cases hpage : actualLocalZero q with
    | none => simp only [canonicalCharacterRieszTerm, hpage, norm_zero]; positivity
    | some r =>
      by_cases hχ : r.asRealCharacter.asComplex = χ
      · have hzero : χ.L (r.beta : ℂ) = 0 := by
          rw [← hχ]
          exact r.zero
        obtain ⟨i, hi⟩ := character_zero_enumerated_of_re_pos χ (r.beta : ℂ)
          (by simpa using r.beta_pos) hzero
        have hβ : r.beta < 1 - c / (Real.log χ.modulus + Real.log (T + 4) + 1) := by
          by_contra hn
          have hh := hec i (by simpa only [hi, Complex.ofReal_re] using not_lt.mp hn)
            (by simp only [hi, Complex.ofReal_im, abs_zero]; linarith)
          cases hh
        have hh := canonicalCharacterRieszTerm_norm_bound χ q X C hXp hC hkernel
        have hp : pageBeta (actualLocalZero q) = r.beta := by simp only [hpage, pageBeta]
        rw [hp] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX hβ.le) hC)
      · simp only [canonicalCharacterRieszTerm, hpage, hχ, ↓reduceIte, norm_zero]
        positivity
theorem character_riesz_canonical_bound : ∃ c A B E : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ 0 < A ∧ 0 < B ∧ 0 < E ∧
    ∀ (q : ℕ) (χ : PrimitiveComplexCharacter) (T X b : ℝ),
      1 ≤ q → χ.modulus ∣ q → (q : ℝ) ≤ T → 2 ≤ T → 1 ≤ X → 1 < b → b ≤ 2 →
      let H := Real.log χ.modulus + Real.log (T + 4) + 1
      ‖characterRieszMean χ X - canonicalCharacterRieszTerm χ q X‖ ≤
        A * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
          2 * (1 / (b - 1) + E) * X ^ b / T := by
  obtain ⟨c, A, B, E, hc, hc4, hcp, hA, hB, hE, hbound⟩ := character_riesz_local_bound
  obtain ⟨C, hC, hkernel⟩ := canonical_riesz_kernel_bound
  refine ⟨c, A + C, B, E, hc, hc4, by positivity, hB, hE, ?_⟩
  intro q χ T X b hq hdvd hqT hT hX hb hb2
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  have hqlog : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hTlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  obtain ⟨e, he, hec, hr⟩ := hbound χ T hT
  have hlocal := hr X b hX hb hb2
  have hd := character_riesz_term_comparison χ q T c X C e hq hdvd hqT hT hc hcp hX hC.le
    (hkernel q) he hec
  have ht := norm_sub_le_norm_sub_add_norm_sub (characterRieszMean χ X)
    (characterRieszZeroTerm χ X e) (canonicalCharacterRieszTerm χ q X)
  have hsq : 1 ≤ H ^ 2 := by nlinarith
  have hx : 0 ≤ X ^ (1 - c / H) := Real.rpow_nonneg (by linarith) _
  have hcost : C * X ^ (1 - c / H) ≤ C * H ^ 2 * X ^ (1 - c / H) := by
    have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le hx)
    convert hh using 1 <;> (try with_reducible_and_instances rfl) <;> ring
  change ‖characterRieszMean χ X - canonicalCharacterRieszTerm χ q X‖ ≤
    (A + C) * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
      2 * (1 / (b - 1) + E) * X ^ b / T
  change ‖characterRieszMean χ X - characterRieszZeroTerm χ X e‖ ≤
    A * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
      2 * (1 / (b - 1) + E) * X ^ b / T at hlocal
  change ‖characterRieszZeroTerm χ X e - canonicalCharacterRieszTerm χ q X‖ ≤
    C * X ^ (1 - c / H) at hd
  nlinarith
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterCanonicalRieszComparison
section M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterCanonicalRieszDecay
namespace OAI
namespace Ostmann
open Filter
theorem character_riesz_canonical_decay : ∃ d : ℝ, 0 < d ∧
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp y →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ∣ q →
        ‖characterRieszMean χ (Real.exp (y ^ 2)) -
            canonicalCharacterRieszTerm χ q (Real.exp (y ^ 2))‖ ≤
          3 * Real.exp (y ^ 2 - d * y) := by
  obtain ⟨c, A, B, E, hc, hc4, hA, hB, hE, hbound⟩ := character_riesz_canonical_bound
  refine ⟨c / 6, by positivity, ?_⟩
  filter_upwards [riesz_exponential_error c A B E hc hc4 hA.le hB.le hE.le,
    eventually_ge_atTop (5 : ℝ)] with y hy hy5
  intro q hq hqy χ hdvd
  have hy0 : 0 < y := by linarith
  have hT : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hb1 : 1 < 1 + 1 / y ^ 2 := by
    have hh : 0 < 1 / y ^ 2 := by positivity
    linarith
  have hb2 : 1 + 1 / y ^ 2 ≤ 2 := by
    have hys : 1 ≤ y ^ 2 := by nlinarith
    have hh : 1 / y ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hys
    linarith
  have hr := hbound q χ (Real.exp y) (Real.exp (y ^ 2)) (1 + 1 / y ^ 2)
    hq hdvd hqy hT (Real.one_le_exp (sq_nonneg y)) hb1 hb2
  have hχq : (χ.modulus : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) hdvd
  have hχ : (χ.modulus : ℝ) ≤ Real.exp y := hχq.trans hqy
  obtain ⟨hH, hHy⟩ := character_riesz_height_log_bound χ y hy5 hχ
  exact hr.trans (hy _ hH hHy)
theorem character_riesz_canonical_sqrt_decay : ∃ d : ℝ, 0 < d ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ∣ q →
        ‖characterRieszMean χ X - canonicalCharacterRieszTerm χ q X‖ ≤
          3 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  obtain ⟨d, hd, h⟩ := character_riesz_canonical_decay
  refine ⟨d, hd, ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hx : 0 < X := by linarith
  have heq : Real.exp ((Real.sqrt (Real.log X)) ^ 2) = X := by
    rw [Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx]
  intro q hq hqX χ hχ
  have hh := hX q hq hqX χ hχ
  dsimp only [Function.comp_apply] at hh
  rw [heq, Real.exp_sub, Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx] at hh
  simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, neg_mul] using hh
end Ostmann
end OAI
end M_OAI_NumberTheory_Ostmann_ZeroDensity_CharacterCanonicalRieszDecay
namespace H1Port
open Real
lemma rpow_succ_diff_bounds {β X h : ℝ} (hβ0 : 0 < β) (hX : 0 < X) (hh : 0 < h) :
    (β + 1) * X ^ β * h ≤ (X + h) ^ (β + 1) - X ^ (β + 1) ∧
      (X + h) ^ (β + 1) - X ^ (β + 1) ≤ (β + 1) * (X + h) ^ β * h := by
  have hXh : 0 < X + h := by linarith
  have hp : (1 : ℝ) ≤ β + 1 := by linarith
  constructor
  ·
    have hb := one_add_mul_self_le_rpow_one_add (s := h / X) (by
      have : 0 ≤ h / X := by positivity
      linarith) hp
    have hsplit : (X + h) ^ (β + 1) = X ^ (β + 1) * (1 + h / X) ^ (β + 1) := by
      rw [← mul_rpow hX.le (by positivity)]
      congr 1
      field_simp
    have hXp : X ^ (β + 1) = X ^ β * X := by
      rw [rpow_add hX, rpow_one]
    rw [hsplit]
    have hpos : 0 ≤ X ^ (β + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hb hpos
    have he : X ^ (β + 1) * (1 + (β + 1) * (h / X)) = X ^ (β + 1) + (β + 1) * X ^ β * h := by
      rw [hXp]; field_simp
    linarith
  ·
    have hs : -1 ≤ -(h / (X + h)) := by
      have : h / (X + h) ≤ 1 := (div_le_one hXh).mpr (by linarith)
      linarith
    have hb := one_add_mul_self_le_rpow_one_add hs hp
    have hsplit : X ^ (β + 1) = (X + h) ^ (β + 1) * (1 + -(h / (X + h))) ^ (β + 1) := by
      rw [← mul_rpow hXh.le]
      · congr 1
        field_simp
        ring
      · have : h / (X + h) ≤ 1 := (div_le_one hXh).mpr (by linarith)
        linarith
    have hXp : (X + h) ^ (β + 1) = (X + h) ^ β * (X + h) := by
      rw [rpow_add hXh, rpow_one]
    have hpos : 0 ≤ (X + h) ^ (β + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hb hpos
    have he : (X + h) ^ (β + 1) * (1 + (β + 1) * -(h / (X + h))) =
        (X + h) ^ (β + 1) - (β + 1) * (X + h) ^ β * h := by
      rw [hXp]; field_simp; ring
    linarith
lemma rpow_diff_le {β X h : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hX : 0 < X) (hh : 0 ≤ h) :
    (X + h) ^ β - X ^ β ≤ β * h * X ^ (β - 1) := by
  have hb := rpow_one_add_le_one_add_mul_self (s := h / X) (by
    have : 0 ≤ h / X := by positivity
    linarith) hβ0 hβ1
  have hsplit : (X + h) ^ β = X ^ β * (1 + h / X) ^ β := by
    rw [← mul_rpow hX.le (by positivity)]
    congr 1
    field_simp
  have hXm : X ^ β = X ^ (β - 1) * X := by
    rw [← rpow_add_one hX.ne']; ring_nf
  rw [hsplit]
  have hpos : 0 ≤ X ^ β := by positivity
  have := mul_le_mul_of_nonneg_left hb hpos
  have he : X ^ β * (1 + β * (h / X)) = X ^ β + β * h * X ^ (β - 1) := by
    rw [hXm]; field_simp
  linarith
theorem mainTerm_diff_quotient {β X h : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hX : 1 ≤ X)
    (hh : 0 < h) :
    |((X + h) ^ (β + 1) - X ^ (β + 1)) / (β * (β + 1) * h) - X ^ β / β| ≤ h := by
  have hX0 : 0 < X := by linarith
  obtain ⟨hlo, hhi⟩ := rpow_succ_diff_bounds hβ0 hX0 hh
  have hden : 0 < β * (β + 1) * h := by positivity
  have hcon := rpow_diff_le hβ0.le hβ1 hX0 hh.le
  have hXm : X ^ (β - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have q_lo : X ^ β / β ≤ ((X + h) ^ (β + 1) - X ^ (β + 1)) / (β * (β + 1) * h) := by
    rw [div_le_div_iff₀ hβ0 hden]
    nlinarith [hlo]
  have q_hi : ((X + h) ^ (β + 1) - X ^ (β + 1)) / (β * (β + 1) * h) ≤ (X + h) ^ β / β := by
    rw [div_le_div_iff₀ hden hβ0]
    nlinarith [hhi]
  have gap : (X + h) ^ β / β - X ^ β / β ≤ h := by
    rw [← sub_div, div_le_iff₀ hβ0]
    nlinarith [hcon, hXm, mul_le_mul_of_nonneg_left hXm (show 0 ≤ β * h by positivity)]
  rw [abs_le]
  constructor <;> linarith
end H1Port
namespace H1Port
open Finset Real
noncomputable def sharpSum (c : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ range (⌊x⌋₊ + 1), c n
noncomputable def intSum (c : ℕ → ℂ) (Y : ℝ) : ℂ :=
  ∑ n ∈ range (⌊Y⌋₊ + 1), c n * ((Y : ℂ) - n)
lemma intSum_diff (c : ℕ → ℂ) {X h : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) :
    intSum c (X + h) - intSum c X - (h : ℂ) * sharpSum c X =
      ∑ n ∈ Ico (⌊X⌋₊ + 1) (⌊X + h⌋₊ + 1), c n * (((X + h : ℝ) : ℂ) - n) := by
  have hle : ⌊X⌋₊ + 1 ≤ ⌊X + h⌋₊ + 1 := by
    have := Nat.floor_le_floor (show X ≤ X + h by linarith)
    omega
  unfold intSum sharpSum
  rw [← sum_range_add_sum_Ico _ hle, mul_sum]
  have : ∀ n ∈ range (⌊X⌋₊ + 1),
      c n * (((X + h : ℝ) : ℂ) - n) - c n * ((X : ℂ) - n) - (h : ℂ) * c n = 0 := by
    intro n _
    push_cast
    ring
  rw [show ∀ (A B C D : ℂ), A + B - C - D = (A - C - D) + B by intros; ring]
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_eq_zero this, zero_add]
lemma card_Ico_floor_le {X h : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) :
    ((Ico (⌊X⌋₊ + 1) (⌊X + h⌋₊ + 1)).card : ℝ) ≤ h + 1 := by
  rw [Nat.card_Ico]
  have h1 : (⌊X + h⌋₊ : ℝ) ≤ X + h := Nat.floor_le (by linarith)
  have h2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hle : ⌊X⌋₊ ≤ ⌊X + h⌋₊ := Nat.floor_le_floor (by linarith)
  have : ((⌊X + h⌋₊ + 1 - (⌊X⌋₊ + 1) : ℕ) : ℝ) = (⌊X + h⌋₊ : ℝ) - ⌊X⌋₊ := by
    rw [show ⌊X + h⌋₊ + 1 - (⌊X⌋₊ + 1) = ⌊X + h⌋₊ - ⌊X⌋₊ by omega]
    exact Nat.cast_sub hle
  rw [this]
  linarith
lemma intSum_diff_norm_le (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ Real.log n) {X h : ℝ}
    (hX : 1 ≤ X) (hh : 0 ≤ h) :
    ‖intSum c (X + h) - intSum c X - (h : ℂ) * sharpSum c X‖ ≤
      h * (h + 1) * Real.log (X + h) := by
  have hX0 : 0 ≤ X := by linarith
  rw [intSum_diff c hX0 hh]
  have hlogpos : 0 ≤ Real.log (X + h) := Real.log_nonneg (by linarith)
  calc
    _ ≤ ∑ n ∈ Ico (⌊X⌋₊ + 1) (⌊X + h⌋₊ + 1), ‖c n * (((X + h : ℝ) : ℂ) - n)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Ico (⌊X⌋₊ + 1) (⌊X + h⌋₊ + 1), h * Real.log (X + h) := by
      apply sum_le_sum
      intro n hn
      rw [mem_Ico] at hn
      have hnX : X < n := by
        have := Nat.lt_floor_add_one X
        have : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1
        push_cast at this
        linarith
      have hnXh : (n : ℝ) ≤ X + h := by
        have h' : n ≤ ⌊X + h⌋₊ := by omega
        exact (Nat.le_floor_iff (by linarith)).mp h'
      have hn1 : (1 : ℝ) ≤ n := by linarith
      rw [norm_mul]
      have hw : ‖(((X + h : ℝ) : ℂ) - n)‖ ≤ h := by
        rw [show (((X + h : ℝ) : ℂ) - n) = ((X + h - n : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hcn : ‖c n‖ ≤ Real.log (X + h) :=
        (hc n).trans (Real.log_le_log (by linarith) hnXh)
      calc
        ‖c n‖ * ‖(((X + h : ℝ) : ℂ) - n)‖ ≤ Real.log (X + h) * h :=
          mul_le_mul hcn hw (norm_nonneg _) hlogpos
        _ = h * Real.log (X + h) := by ring
    _ = (Ico (⌊X⌋₊ + 1) (⌊X + h⌋₊ + 1)).card * (h * Real.log (X + h)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (h * Real.log (X + h)) :=
      mul_le_mul_of_nonneg_right (card_Ico_floor_le hX0 hh) (by positivity)
    _ = h * (h + 1) * Real.log (X + h) := by ring
end H1Port
namespace H1Port
open Finset Real ArithmeticFunction OAI.Ostmann
noncomputable def pack (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) : PrimitiveComplexCharacter :=
  ⟨q, Nat.pos_of_ne_zero (NeZero.ne q), χ, hp, hn⟩
lemma coeff_norm_le_log (P : PrimitiveComplexCharacter) (n : ℕ) :
    ‖characterMangoldtCoefficient P n‖ ≤ Real.log n := by
  unfold characterMangoldtCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  calc
    ‖P.character (n : ZMod P.modulus)‖ * Λ n ≤ 1 * Λ n :=
      mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) vonMangoldt_nonneg
    _ ≤ Real.log n := by rw [one_mul]; exact vonMangoldt_le_log
lemma mul_rieszMean_eq_intSum (P : PrimitiveComplexCharacter) {Y : ℝ} (hY : 0 < Y) :
    (Y : ℂ) * characterRieszMean P Y = intSum (characterMangoldtCoefficient P) Y := by
  unfold characterRieszMean intSum
  have hzero : ∀ n ∉ range (⌊Y⌋₊ + 1),
      characterMangoldtCoefficient P n * rieszPrimeTest (n / Y) = 0 := by
    intro n hn
    rw [mem_range, not_lt] at hn
    have hnY : Y < n := by
      have := Nat.lt_floor_add_one Y
      have h' : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h'
      linarith
    have : max (1 - (n : ℝ) / Y) 0 = 0 := by
      apply max_eq_right
      rw [sub_nonpos, one_le_div hY]
      exact hnY.le
    simp [rieszPrimeTest, this]
  rw [tsum_eq_sum hzero, mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  have hnY : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (by omega)
  have : max (1 - (n : ℝ) / Y) 0 = 1 - n / Y := by
    apply max_eq_left
    rw [sub_nonneg, div_le_one hY]
    exact hnY
  simp only [rieszPrimeTest, this]
  push_cast
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hc : (Y : ℂ) * ((n : ℂ) / Y) = n := mul_div_cancel₀ _ hY'
  linear_combination -(characterMangoldtCoefficient P n) * hc
lemma real_character_sq {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℝ m) : ψ ^ 2 = 1 := by
  ext a
  rw [MulChar.one_apply_coe, pow_two, MulChar.mul_apply]
  have hk : 0 < Fintype.card (ZMod m)ˣ := Fintype.card_pos
  have hpow : (ψ a) ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have habs : |ψ a| = 1 := by
    have h1 : |ψ a| ^ Fintype.card (ZMod m)ˣ = 1 := by rw [← abs_pow, hpow, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk.ne').mp h1
  have : ψ a * ψ a = |ψ a| * |ψ a| := (abs_mul_abs_self _).symm
  rw [this, habs, one_mul]
end H1Port
namespace H1Port
open Finset Real ArithmeticFunction OAI.Ostmann
lemma unsmooth_bound (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ Real.log n) (A : ℝ → ℂ) (m : ℂ)
    {X h E : ℝ} (hX : 1 ≤ X) (hh : 0 < h)
    (h1 : ‖intSum c X - A X‖ ≤ E) (h2 : ‖intSum c (X + h) - A (X + h)‖ ≤ E)
    (hm : ‖(A (X + h) - A X) / h - m‖ ≤ h) :
    ‖sharpSum c X - m‖ ≤ 2 * E / h + (h + 1) * Real.log (X + h) + h := by
  have hD := intSum_diff_norm_le c hc hX hh.le
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have key : sharpSum c X - (A (X + h) - A X) / h =
      ((intSum c (X + h) - A (X + h)) - (intSum c X - A X) -
        (intSum c (X + h) - intSum c X - (h : ℂ) * sharpSum c X)) / h := by
    field_simp
    ring
  have hfirst : ‖sharpSum c X - (A (X + h) - A X) / h‖ ≤
      2 * E / h + (h + 1) * Real.log (X + h) := by
    rw [key, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, div_le_iff₀ hh]
    have hn := norm_sub_le ((intSum c (X + h) - A (X + h)) - (intSum c X - A X))
      (intSum c (X + h) - intSum c X - (h : ℂ) * sharpSum c X)
    have hn2 := norm_sub_le (intSum c (X + h) - A (X + h)) (intSum c X - A X)
    have he : (2 * E / h + (h + 1) * Real.log (X + h)) * h =
        2 * E + h * (h + 1) * Real.log (X + h) := by
      field_simp
    rw [he]
    linarith
  calc
    ‖sharpSum c X - m‖ = ‖(sharpSum c X - (A (X + h) - A X) / h) +
        ((A (X + h) - A X) / h - m)‖ := by ring_nf
    _ ≤ ‖sharpSum c X - (A (X + h) - A X) / h‖ + ‖(A (X + h) - A X) / h - m‖ :=
      norm_add_le _ _
    _ ≤ _ := by linarith
lemma mul_rieszContourWeight {Y β : ℝ} (hY : 0 < Y) (_hβ : 0 < β) :
    (Y : ℂ) * rieszContourWeight Y (β : ℂ) = ((Y ^ (β + 1) / (β * (β + 1)) : ℝ) : ℂ) := by
  unfold rieszContourWeight rieszMellinKernel
  rw [← Complex.ofReal_cpow hY.le, Real.rpow_add_one hY.ne']
  push_cast
  ring
lemma exceptional_quotient {β X h : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hX : 1 ≤ X) (hh : 0 < h) :
    ‖((-((X + h : ℝ) : ℂ) * rieszContourWeight (X + h) (β : ℂ)) -
        (-(X : ℂ) * rieszContourWeight X (β : ℂ))) / h - (-((X ^ β / β : ℝ) : ℂ))‖ ≤ h := by
  have hX0 : 0 < X := by linarith
  have hXh : 0 < X + h := by linarith
  rw [neg_mul, neg_mul, mul_rieszContourWeight hXh hβ0, mul_rieszContourWeight hX0 hβ0]
  have hq := mainTerm_diff_quotient hβ0 hβ1 hX hh
  have : ((-((((X + h) ^ (β + 1) / (β * (β + 1)) : ℝ)) : ℂ) -
      -(((X ^ (β + 1) / (β * (β + 1)) : ℝ) : ℂ))) / (h : ℂ) - -((X ^ β / β : ℝ) : ℂ)) =
      ((-(((X + h) ^ (β + 1) - X ^ (β + 1)) / (β * (β + 1) * h) - X ^ β / β) : ℝ) : ℂ) := by
    have hβ' : β * (β + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  exact hq
lemma exceptional_facts {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) (e : PrimitiveRealZero)
    (heq : e.asRealCharacter.asComplex = pack q χ hp hn) :
    χ ^ 2 = 1 ∧ χ.LFunction (e.beta : ℂ) = 0 := by
  obtain ⟨m, hm, ψ, hψp, hψn, β, hb0, hb1, hz⟩ := e
  simp only [PrimitiveRealZero.asRealCharacter, PrimitiveRealCharacter.asComplex, pack,
    PrimitiveRealCharacter.complexCharacter, PrimitiveComplexCharacter.mk.injEq] at heq
  obtain ⟨rfl, h2⟩ := heq
  first
    | (subst h2)
    | (have hχ := eq_of_heq h2; subst hχ)
    | skip
  refine ⟨?_, hz⟩
  have h1 : (ψ.ringHomComp Complex.ofRealHom) ^ 2 = 1 := by
    rw [MulChar.ringHomComp_pow, real_character_sq ψ]
    ext a
    simp
  exact h1
end H1Port
namespace H1Port
open Real Filter
lemma error_total {d x y u : ℝ} (_hd : 0 < d) (hx : 2 ≤ x) (hy : Real.log x = y ^ 2)
    (hu : u = Real.exp (-(d / 2) * y)) (hu2 : u ≤ 1 / 2) (hh1 : 1 ≤ x * u) :
    2 * (3 * (x + x * u) ^ 2 * Real.exp (-d * y)) / (x * u) +
        (x * u + 1) * Real.log (x + x * u) + x * u ≤ x * u * (25 + 4 * y ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hxu : 0 < x * u := by positivity
  have hexp : Real.exp (-d * y) = u ^ 2 := by
    rw [hu, sq, ← Real.exp_add]; ring_nf
  have hsum : x + x * u ≤ 2 * x := by nlinarith
  have t1 : 2 * (3 * (x + x * u) ^ 2 * Real.exp (-d * y)) / (x * u) ≤ 24 * (x * u) := by
    rw [hexp, div_le_iff₀ hxu]
    have hsq : (x + x * u) ^ 2 ≤ (2 * x) ^ 2 := by
      have : 0 ≤ x + x * u := by positivity
      exact pow_le_pow_left₀ this hsum 2
    nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_right hsq (show 0 ≤ u ^ 2 by positivity)]
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx : Real.log (x + x * u) ≤ 2 * y ^ 2 := by
    calc
      Real.log (x + x * u) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hsum
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 2 * Real.log x := by linarith
      _ = 2 * y ^ 2 := by rw [hy]
  have hlogpos : 0 ≤ Real.log (x + x * u) := Real.log_nonneg (by nlinarith)
  have t2 : (x * u + 1) * Real.log (x + x * u) ≤ (x * u) * (4 * y ^ 2) := by
    have h2 : x * u + 1 ≤ 2 * (x * u) := by linarith
    calc
      (x * u + 1) * Real.log (x + x * u) ≤ (2 * (x * u)) * (2 * y ^ 2) :=
        mul_le_mul h2 hlogx hlogpos (by positivity)
      _ = (x * u) * (4 * y ^ 2) := by ring
  nlinarith [t1, t2]
lemma eventually_poly_le_exp {d : ℝ} (hd : 0 < d) :
    ∀ᶠ y : ℝ in atTop, 25 + 4 * y ^ 2 ≤ Real.exp ((d / 4) * y) := by
  filter_upwards [eventually_ge_atTop (max 1 (29 * 384 / d ^ 3))] with y hy
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hyK : 29 * 384 / d ^ 3 ≤ y := (le_max_right _ _).trans hy
  have ht : 0 ≤ (d / 4) * y := by positivity
  have he := Real.pow_div_factorial_le_exp ((d / 4) * y) ht 3
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at he
  have hd3 : 0 < d ^ 3 := by positivity
  have hcube : 29 * 384 ≤ d ^ 3 * y := by
    have := mul_le_mul_of_nonneg_left hyK hd3.le
    rwa [mul_div_cancel₀ _ hd3.ne'] at this
  have hpoly : 25 + 4 * y ^ 2 ≤ 29 * y ^ 2 := by nlinarith
  have : 29 * y ^ 2 ≤ ((d / 4) * y) ^ 3 / 6 := by
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have : ((d / 4) * y) ^ 3 / 6 = (d ^ 3 * y) * y ^ 2 / 384 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hcube hy2]
  linarith
lemma eventually_exp_le_half {c b : ℝ} (hb : 0 < b) :
    ∀ᶠ y : ℝ in atTop, Real.exp (c * y) ≤ b * Real.exp (y ^ 2 / 2) := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |c| + 2 * |Real.log b| + 1))] with y hy
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hyK : 2 * |c| + 2 * |Real.log b| + 1 ≤ y := (le_max_right _ _).trans hy
  rw [← Real.exp_log hb, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc := le_abs_self c
  have hl := neg_abs_le (Real.log b)
  nlinarith [abs_nonneg c, abs_nonneg (Real.log b)]
end H1Port
namespace H1Port
open Filter Finset Real ArithmeticFunction OAI.Ostmann
open scoped Topology
def H1 : Prop := ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, [NeZero q] →
  (q:ℝ)≤exp (sqrt (log x)/2) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ≠1 →
  let S := ‖∑ n ∈ range (⌊x⌋₊+1), χ (n:ZMod q)*(Λ n:ℂ)‖
  S ≤ C*x*exp (-c*sqrt (log x)) ∨
    ∃ β : ℝ, χ^2=1 ∧ χ.LFunction (β:ℂ)=0 ∧ S ≤ C*x*exp (-c*sqrt (log x)) + 2*x^β
lemma canonical_cases (P : PrimitiveComplexCharacter) (q : ℕ) :
    (∀ Y, canonicalCharacterRieszTerm P q Y = 0) ∨
    ∃ e : PrimitiveRealZero, actualLocalZero q = some e ∧ e.asRealCharacter.asComplex = P ∧
      ∀ Y, canonicalCharacterRieszTerm P q Y = -rieszContourWeight Y (e.beta : ℂ) := by
  classical
  rcases h : actualLocalZero q with _ | e
  · left
    intro Y
    simp [canonicalCharacterRieszTerm, h]
  · by_cases he : e.asRealCharacter.asComplex = P
    · right
      exact ⟨e, rfl, he, fun Y => by simp [canonicalCharacterRieszTerm, h, he]⟩
    · left
      intro Y
      simp [canonicalCharacterRieszTerm, h, he]
lemma small_beta_bound (N : ℕ) :
    ∃ b0 : ℝ, 0 < b0 ∧ ∀ q < N, b0 ≤ pageBeta (actualLocalZero q) := by
  induction N with
  | zero => exact ⟨1, one_pos, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
  | succ N ih =>
    obtain ⟨b, hb, hbN⟩ := ih
    refine ⟨min b (pageBeta (actualLocalZero N)), lt_min hb (pageBeta_pos _), ?_⟩
    intro q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · exact (min_le_left _ _).trans (hbN q hq)
    · exact min_le_right _ _
theorem h1 : H1 := by
  obtain ⟨d, hd, hA⟩ := character_riesz_canonical_sqrt_decay
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hA
  obtain ⟨N, hN⟩ := page_beta_half_for_large_modulus
  obtain ⟨b0, hb0, hb0N⟩ := small_beta_bound N
  set c := d / 4 with hcdef
  refine ⟨c, 2, by positivity, by norm_num, ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (max 2 X0),
    ht.eventually (eventually_poly_le_exp hd),
    ht.eventually (eventually_exp_le_half (c := c) hb0),
    ht.eventually (eventually_ge_atTop (max (2 * Real.log 2 / d) (d / 2)))]
    with x hx hpoly hhalf hybig
  intro q _ hqx χ hp hn
  simp only [Function.comp_apply] at hpoly hhalf hybig
  set y := Real.sqrt (Real.log x) with hydef
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxX0 : X0 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x = y ^ 2 := (Real.sq_sqrt (Real.log_nonneg (by linarith))).symm
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hxexp : x = Real.exp (y ^ 2) := by rw [← hlogx, Real.exp_log hx0]
  set u := Real.exp (-(d / 2) * y) with hudef
  have hu0 : 0 < u := Real.exp_pos _
  have hy1 : 2 * Real.log 2 / d ≤ y := (le_max_left _ _).trans hybig
  have hy2 : d / 2 ≤ y := (le_max_right _ _).trans hybig
  have hu2 : u ≤ 1 / 2 := by
    have hl : Real.log 2 ≤ (d / 2) * y := by
      have := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ d / 2 by positivity)
      have he : d / 2 * (2 * Real.log 2 / d) = Real.log 2 := by field_simp
      linarith
    calc
      u ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hh1 : 1 ≤ x * u := by
    rw [hxexp, hudef, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  set h := x * u with hhdef
  have hh : 0 < h := by positivity
  set P := pack q χ hp hn with hPdef
  set cP := characterMangoldtCoefficient P with hcPdef
  set E := 3 * (x + h) ^ 2 * Real.exp (-d * y) with hEdef
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqY : ∀ Y, x ≤ Y → (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log Y)) := by
    intro Y hY
    have hs : y ≤ Real.sqrt (Real.log Y) := Real.sqrt_le_sqrt (Real.log_le_log hx0 hY)
    exact hqx.trans (Real.exp_le_exp.mpr (by linarith))
  have hRK : ∀ Y, x ≤ Y → Y ≤ x + h →
      ‖intSum cP Y - (Y : ℂ) * canonicalCharacterRieszTerm P q Y‖ ≤ E := by
    intro Y hY1 hY2
    have hYp : 0 < Y := by linarith
    have hb := hX0 Y (hxX0.trans hY1) q hq1 (hqY Y hY1) P (dvd_refl q)
    rw [← mul_rieszMean_eq_intSum P hYp, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hYp]
    have hs : y ≤ Real.sqrt (Real.log Y) := Real.sqrt_le_sqrt (Real.log_le_log hx0 hY1)
    have he : Real.exp (-d * Real.sqrt (Real.log Y)) ≤ Real.exp (-d * y) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      Y * ‖characterRieszMean P Y - canonicalCharacterRieszTerm P q Y‖ ≤
          Y * (3 * Y * Real.exp (-d * Real.sqrt (Real.log Y))) :=
        mul_le_mul_of_nonneg_left hb hYp.le
      _ = 3 * Y ^ 2 * Real.exp (-d * Real.sqrt (Real.log Y)) := by ring
      _ ≤ 3 * (x + h) ^ 2 * Real.exp (-d * y) := by
        have hY2' : Y ^ 2 ≤ (x + h) ^ 2 := pow_le_pow_left₀ hYp.le hY2 2
        apply mul_le_mul _ he (Real.exp_nonneg _) (by positivity)
        linarith
  have hbudget := error_total hd hx2 hlogx hudef hu2 hh1
  have hcap : x * u * (25 + 4 * y ^ 2) ≤ x * Real.exp (-c * y) := by
    have hpe : u * (25 + 4 * y ^ 2) ≤ Real.exp (-c * y) := by
      calc
        u * (25 + 4 * y ^ 2) ≤ u * Real.exp ((d / 4) * y) :=
          mul_le_mul_of_nonneg_left hpoly hu0.le
        _ = Real.exp (-c * y) := by
          rw [hudef, ← Real.exp_add, hcdef]; ring_nf
    calc
      x * u * (25 + 4 * y ^ 2) = x * (u * (25 + 4 * y ^ 2)) := by ring
      _ ≤ x * Real.exp (-c * y) := mul_le_mul_of_nonneg_left hpe hx0.le
  have key : ∀ (A : ℝ → ℂ) (m : ℂ), (∀ Y, A Y = (Y : ℂ) * canonicalCharacterRieszTerm P q Y) →
      ‖(A (x + h) - A x) / h - m‖ ≤ h → ‖sharpSum cP x - m‖ ≤ x * Real.exp (-c * y) := by
    intro A m hAdef hm
    have hub := unsmooth_bound cP (coeff_norm_le_log P) A m (E := E) (by linarith) hh
      (by rw [hAdef]; exact hRK x le_rfl (by linarith))
      (by rw [hAdef]; exact_mod_cast hRK (x + h) (by linarith) le_rfl) hm
    have : 2 * E / h + (h + 1) * Real.log (x + h) + h ≤ x * u * (25 + 4 * y ^ 2) := hbudget
    linarith
  have hS : ∑ n ∈ range (⌊x⌋₊ + 1), χ (n : ZMod q) * (Λ n : ℂ) = sharpSum cP x := rfl
  have hexpos : 0 ≤ x * Real.exp (-c * y) := by positivity
  have h2x : 2 * x * Real.exp (-c * y) = 2 * (x * Real.exp (-c * y)) := by ring
  show ‖∑ n ∈ range (⌊x⌋₊ + 1), χ (n : ZMod q) * (Λ n : ℂ)‖ ≤ 2 * x * Real.exp (-c * y) ∨
    ∃ β : ℝ, χ ^ 2 = 1 ∧ χ.LFunction (β : ℂ) = 0 ∧
      ‖∑ n ∈ range (⌊x⌋₊ + 1), χ (n : ZMod q) * (Λ n : ℂ)‖ ≤
        2 * x * Real.exp (-c * y) + 2 * x ^ β
  rw [hS]
  rcases canonical_cases P q with hK | ⟨e, he, heq, hK⟩
  ·
    left
    have hb := key (fun _ => 0) 0 (fun Y => by simp [hK]) (by simp; exact hh.le)
    rw [sub_zero] at hb
    linarith
  ·
    have hb := key (fun Y => -(Y : ℂ) * rieszContourWeight Y (e.beta : ℂ))
      (-((x ^ e.beta / e.beta : ℝ) : ℂ)) (fun Y => by rw [hK]; ring)
      (exceptional_quotient e.beta_pos e.beta_lt_one.le (by linarith) hh)
    have hSle : ‖sharpSum cP x‖ ≤ x * Real.exp (-c * y) + x ^ e.beta / e.beta := by
      have htri := norm_sub_le (sharpSum cP x - -((x ^ e.beta / e.beta : ℝ) : ℂ))
        (((x ^ e.beta / e.beta : ℝ) : ℂ))
      rw [sub_neg_eq_add, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by have := e.beta_pos; positivity)] at htri
      rw [sub_neg_eq_add] at hb
      linarith
    by_cases hβ : 1 / 2 ≤ e.beta
    · right
      obtain ⟨hsq, hL⟩ := exceptional_facts χ hp hn e heq
      refine ⟨e.beta, hsq, hL, ?_⟩
      have hxb : 0 ≤ x ^ e.beta := by positivity
      have hdiv : x ^ e.beta / e.beta ≤ 2 * x ^ e.beta := by
        rw [div_le_iff₀ e.beta_pos]
        nlinarith
      linarith
    · left
      have hβlt : e.beta < 1 / 2 := lt_of_not_ge hβ
      have hqN : q < N := by
        by_contra hge
        have := hN q (not_lt.mp hge)
        rw [he, pageBeta] at this
        linarith
      have hb0β : b0 ≤ e.beta := by
        have := hb0N q hqN
        rwa [he, pageBeta] at this
      have hpow : x ^ e.beta ≤ Real.exp (y ^ 2 / 2) := by
        calc
          x ^ e.beta ≤ x ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hβlt.le
          _ = Real.exp (y ^ 2 / 2) := by
            rw [Real.rpow_def_of_pos hx0, hlogx]; ring_nf
      have hsmall : x ^ e.beta / e.beta ≤ x * Real.exp (-c * y) := by
        have h1 : x ^ e.beta / e.beta ≤ Real.exp (y ^ 2 / 2) / b0 := by
          apply div_le_div₀ (Real.exp_nonneg _) hpow hb0 hb0β
        have h2 : Real.exp (y ^ 2 / 2) / b0 ≤ x * Real.exp (-c * y) := by
          rw [div_le_iff₀ hb0]
          have hm := mul_le_mul_of_nonneg_right hhalf (Real.exp_nonneg (y ^ 2 / 2 - c * y))
          have e1 : Real.exp (c * y) * Real.exp (y ^ 2 / 2 - c * y) = Real.exp (y ^ 2 / 2) := by
            rw [← Real.exp_add]; ring_nf
          have e2 : b0 * Real.exp (y ^ 2 / 2) * Real.exp (y ^ 2 / 2 - c * y) =
              x * Real.exp (-c * y) * b0 := by
            calc
              b0 * Real.exp (y ^ 2 / 2) * Real.exp (y ^ 2 / 2 - c * y) =
                  b0 * Real.exp (y ^ 2 / 2 + (y ^ 2 / 2 - c * y)) := by
                rw [mul_assoc, ← Real.exp_add]
              _ = b0 * Real.exp (y ^ 2 + -c * y) := by ring_nf
              _ = Real.exp (y ^ 2) * Real.exp (-c * y) * b0 := by rw [Real.exp_add]; ring
              _ = x * Real.exp (-c * y) * b0 := by rw [← hxexp]
          linarith
        exact h1.trans h2
      linarith
end H1Port

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H1_R1_H2_R1_H1_R1.H1 := by
  exact H1Port.h1
