import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reduction of the zero-side Montgomery–Taylor Gram frame (`R1.H1.R1.H2`)

We split `riemannZeta.distinct_prop_lt.R1.H1.R1.H2` into three self-contained components:

1. `H1`: Pure 1D Fourier / Poisson / Montgomery–Taylor window kernel bounds for `φ_D`
   (conjugation symmetry, Poisson `ℓ²` column norm `≤ 1`, and uniform 3×3 Gram kernel
   approximation to `K` modulo the off-grid defect `δ`). Contains no zeta zeros.
2. `H2`: Off-grid defect sum bound `∑_{z ∈ S} δ(z.im) ≤ ε * N(T, 2T)` on simple
   critical-line zeros in `(T, 2T]`.
3. `H3`: Zero-side matrix trace lower bound `(1 - ε) * N(T, 2T) ≤ tr(A_Z)`.

The reduction proves inline: the `z ↦ 1 - star z` reflection and multiplicity invariance
of `nontrivialZeros riemannZeta` (adapted from Anthropic's `zeta23/ZetaReflect.lean`,
Apache-2.0), the explicit block decomposition `V * Vᵀ + Q = A_Z`, Sylvester inertia
`posIndex(Q) ≤ |M_on| + |A_off|`, the exact clipped-multiplicity counting identity,
and the 3×3 Gram aggregation.
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1

open ZetaZeros Filter Classical Matrix MeasureTheory
open scoped BigOperators Topology ComplexConjugate

/-- Pure 1D Fourier and Poisson properties of the Montgomery–Taylor window `φ_D`:
conjugation symmetry, unit column norm bound, and uniform kernel approximation to `K`
modulo the off-grid defect. -/
def H1 : Prop :=
  let K := fun x : ℝ =>
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  ∀ ε > 0, ∃ l0 ∈ Set.Ioo (0 : ℝ) 1, ∀ l ∈ Set.Ioo l0 1, ∀ᶠ T : ℝ in atTop,
    let L := l * Real.log (T / (2 * Real.pi))
    let d := ⌊L * T / (2 * Real.pi)⌋₊
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
        (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    (∀ z k, u (1 - star z) k = star (u z k)) ∧
    (∀ γ : ℝ, ∑ k : Fin d, (u (1 / 2 + Complex.I * γ) k).re ^ 2 ≤ 1) ∧
    ∀ γ1 γ2 : ℝ, |γ1 - γ2| * (Real.log T / (2 * Real.pi)) ≤ 100 →
      K ((γ1 - γ2) * (Real.log T / (2 * Real.pi))) ^ 2 / 4 ≤
        (∑ k : Fin d, (u (1 / 2 + Complex.I * γ1) k).re * (u (1 / 2 + Complex.I * γ2) k).re) ^ 2 +
        ((1 - ∑ k : Fin d, (u (1 / 2 + Complex.I * γ1) k).re ^ 2) +
         (1 - ∑ k : Fin d, (u (1 / 2 + Complex.I * γ2) k).re ^ 2)) / 2 + ε

/-- Off-grid defect sum bound for simple critical-line zeros in `(T, 2T]`. -/
def H2 : Prop :=
  ∀ ε > 0, ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
    let m := analyticOrderNatAt riemannZeta
    let S := Z.filter fun z => z.re = 1 / 2 ∧ m z = 1
    let L := l * Real.log (T / (2 * Real.pi))
    let d := ⌊L * T / (2 * Real.pi)⌋₊
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
        (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    ∑ z ∈ S, (1 - ∑ k : Fin d, (u z k).re ^ 2) ≤ ε * N riemannZeta T (2 * T)

/-- Zero-side matrix trace lower bound on `(T, 2T]`. -/
def H3 : Prop :=
  ∀ ε > 0, ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
    let m := analyticOrderNatAt riemannZeta
    let L := l * Real.log (T / (2 * Real.pi))
    let d := ⌊L * T / (2 * Real.pi)⌋₊
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
        (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    (1 - ε) * N riemannZeta T (2 * T) ≤
      ∑ k : Fin d, (∑ z ∈ Z, (m z : ℂ) * u z k * u z k).re

/- ### Reflection and multiplicity invariance of `nontrivialZeros riemannZeta` -/

lemma tendsto_conj_nhds (w : ℂ) :
    Tendsto (fun z : ℂ => conj z) (nhds (conj w)) (nhds w) := by
  have h := Complex.continuous_conj.tendsto (conj w)
  rwa [Complex.conj_conj] at h

lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rwa [Complex.conj_conj] at h2

lemma analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have h1 : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by
        simpa [smul_eq_mul] using congrArg conj hz
      rw [h1]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj, smul_eq_mul]
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Eventually.of_forall fun u => by simp)
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

lemma analyticOrderAt_zeta_conj (w : ℂ) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    refine Eventually.of_forall fun z => ?_
    have h := congrArg conj (riemannZeta_conj z)
    simp only [Complex.conj_conj] at h
    exact h
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

lemma analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  let Efac : ℂ → ℂ := fun s =>
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩
  have hEne : Efac w ≠ 0 := by
    have hwne : ∀ m : ℕ, w ≠ -m := fun m h => by
      rw [h] at h0; simp at h0; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2 : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
        linear_combination (2 : ℂ) * hk
      have hw_eq : w = ((2 * k + 1 : ℤ) : ℂ) := by
        have h3 := mul_left_cancel₀ hπ h2
        rw [h3]; push_cast; ring
      rw [hw_eq, Complex.intCast_re] at h0 h1
      have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
      have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
      omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow)
      (Complex.Gamma_ne_zero hwne)) hcos
  have hEan : AnalyticAt ℂ Efac w := by
    have ha1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) w := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards with z
      exact differentiableAt_id.neg.const_cpow (Or.inl h2pi)
    have ha2 : AnalyticAt ℂ Complex.Gamma w := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds h0] with z hz
      refine Complex.differentiableAt_Gamma z fun m h => ?_
      rw [h] at hz; simp at hz; linarith [Nat.cast_nonneg (α := ℝ) m]
    have ha3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w :=
      (Complex.differentiable_cos.analyticAt _).comp ((analyticAt_const.mul analyticAt_id).div_const)
    exact ((analyticAt_const.mul ha1).mul ha2).mul ha3
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ fun z : ℂ => 1 - z) =ᶠ[nhds w] (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := fun n h => by
      rw [h] at hz; simp at hz; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hzne1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    rw [deriv_const_sub]; simp
  have hζw : AnalyticAt ℂ riemannZeta w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hne1 : w ≠ 1 := fun h => by rw [h] at h1; simp at h1
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    exact differentiableAt_riemannZeta (by simpa using hz)
  have hEord : analyticOrderAt Efac w = 0 := hEan.analyticOrderAt_eq_zero.mpr hEne
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ fun z : ℂ => 1 - z) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := analyticOrderAt_mul hEan hζw
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]

lemma reflect_mem_nontrivialZeros {T1 T2 : ℝ} {z : ℂ}
    (hz : z ∈ nontrivialZeros riemannZeta T1 T2) :
    1 - star z ∈ nontrivialZeros riemannZeta T1 T2 := by
  obtain ⟨h0, hre0, hre1, him0, him1⟩ := hz
  have hzne : ∀ n : ℕ, z ≠ -n := fun n h => by
    rw [h] at hre0; simp at hre0; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hzne1 : z ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hstar : 1 - star z = conj (1 - z) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstar, riemannZeta_conj, riemannZeta_one_sub hzne hzne1, h0]; simp
  · simp; linarith
  · simp; linarith
  · simp; exact him0
  · simp; exact him1

lemma mult_reflect_eq {z : ℂ} (hre0 : 0 < z.re) (hre1 : z.re < 1) :
    analyticOrderNatAt riemannZeta (1 - star z) = analyticOrderNatAt riemannZeta z := by
  have hstar : 1 - star z = conj (1 - z) := by simp
  unfold analyticOrderNatAt
  rw [hstar, analyticOrderAt_zeta_conj, analyticOrderAt_zeta_one_sub hre0 hre1]

lemma one_le_mult_of_nontrivialZero {T1 T2 : ℝ} {z : ℂ}
    (hz : z ∈ nontrivialZeros riemannZeta T1 T2) :
    1 ≤ analyticOrderNatAt riemannZeta z := by
  obtain ⟨h0, _, hre1, _, _⟩ := hz
  have hne1 : z ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    exact (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (differentiableAt_riemannZeta (by simpa using hs)).differentiableWithinAt)
      isOpen_compl_singleton
  have hntop : analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro htop
    have hzero := hζ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn
      (by simpa using hne1) (analyticOrderAt_eq_top.mp htop)
    have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have := congrArg Complex.re h; norm_num at this
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) (hzero h2mem)
  have hnz : analyticOrderAt riemannZeta z ≠ 0 := by
    intro hord0
    have hζz : AnalyticAt ℂ riemannZeta z := hζ z (by simpa using hne1)
    exact (hζz.analyticOrderAt_eq_zero.mp hord0) h0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hntop
  have hn0 : n ≠ 0 := fun h => hnz (by rw [← hn, h]; rfl)
  unfold analyticOrderNatAt
  rw [← hn, ENat.toNat_natCast]
  omega

/- ### Sylvester positive-index bound via kernel dimension -/

lemma posIndex_block_le {d : ℕ} {α β : Type*} (s1 : Finset α) (s2 : Finset β)
    (w1 : α → ℝ) (v1 : α → Fin d → ℝ) (_hw1 : ∀ a ∈ s1, 0 ≤ w1 a)
    (w2 : β → ℝ) (x2 y2 : β → Fin d → ℝ) (hw2 : ∀ b ∈ s2, 0 ≤ w2 b)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsHermitian)
    (hQeq : ∀ j k, Q j k =
      (∑ a ∈ s1, w1 a * v1 a j * v1 a k) +
      (∑ b ∈ s2, w2 b * (x2 b j * x2 b k - y2 b j * y2 b k))) :
    (Finset.univ.filter fun j => 0 < hQ.eigenvalues j).card ≤ s1.card + s2.card := by
  let Spos := Finset.univ.filter fun j => 0 < hQ.eigenvalues j
  by_contra hlt
  push Not at hlt
  let uvec : (Spos → ℝ) → Fin d → ℝ := fun c k =>
    ∑ j : Spos, c j * (hQ.eigenvectorBasis j.1) k
  let L : (Spos → ℝ) →ₗ[ℝ] (s1 → ℝ) × (s2 → ℝ) :=
    { toFun := fun c => (fun a => ∑ k, v1 a.1 k * uvec c k, fun b => ∑ k, x2 b.1 k * uvec c k)
      map_add' := fun c1 c2 => by
        ext a
        · simp [uvec, add_mul, Finset.sum_add_distrib, mul_add]
        · simp [uvec, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r c => by
        ext a
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, uvec]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, uvec]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
  have hdim : Module.finrank ℝ ((s1 → ℝ) × (s2 → ℝ)) < Module.finrank ℝ (Spos → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hlt
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hdim (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : ∃ c : Spos → ℝ, c ≠ 0 ∧ L c = 0 := by
    by_contra hall
    push Not at hall
    apply hnotinj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    exact hall c hc0 hc
  obtain ⟨c, hc0, hLc⟩ := hker
  have hvu : ∀ a : s1, ∑ k, v1 a.1 k * uvec c k = 0 := fun a =>
    congrFun (congrArg Prod.fst hLc) a
  have hxu : ∀ b : s2, ∑ k, x2 b.1 k * uvec c k = 0 := fun b =>
    congrFun (congrArg Prod.snd hLc) b
  -- Upper bound: uᵀ Q u ≤ 0
  have hle : dotProduct (uvec c) (Q *ᵥ uvec c) ≤ 0 := by
    have hquad_gen : ∀ (z : Fin d → ℝ),
        dotProduct z (Q *ᵥ z) =
        (∑ a ∈ s1, w1 a * (∑ k, v1 a k * z k) ^ 2) +
        (∑ b ∈ s2, w2 b * ((∑ k, x2 b k * z k) ^ 2 - (∑ k, y2 b k * z k) ^ 2)) := by
      intro z
      have hq : ∀ (v : Fin d → ℝ),
          ∑ j, ∑ k, z j * (v j * v k) * z k = (∑ k, v k * z k) ^ 2 := by
        intro v
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [dotProduct, Matrix.mulVec]
      trans ∑ j, ∑ k, z j * Q j k * z k
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · simp_rw [hQeq, mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · calc ∑ j, ∑ k, z j * (∑ a ∈ s1, w1 a * v1 a j * v1 a k) * z k
              = ∑ j, ∑ k, ∑ a ∈ s1, w1 a * (z j * (v1 a j * v1 a k) * z k) := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => by ring
            _ = ∑ a ∈ s1, w1 a * ∑ j, ∑ k, z j * (v1 a j * v1 a k) * z k := by
                  trans ∑ j, ∑ a ∈ s1, ∑ k, w1 a * (z j * (v1 a j * v1 a k) * z k)
                  · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
            _ = ∑ a ∈ s1, w1 a * (∑ k, v1 a k * z k) ^ 2 := by
                  refine Finset.sum_congr rfl fun a _ => by rw [hq]
        · calc ∑ j, ∑ k, z j * (∑ b ∈ s2, w2 b * (x2 b j * x2 b k - y2 b j * y2 b k)) * z k
              = ∑ j, ∑ k, ∑ b ∈ s2, w2 b *
                  (z j * (x2 b j * x2 b k) * z k - z j * (y2 b j * y2 b k) * z k) := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b _ => by ring
            _ = ∑ b ∈ s2, w2 b *
                  ((∑ j, ∑ k, z j * (x2 b j * x2 b k) * z k) -
                   (∑ j, ∑ k, z j * (y2 b j * y2 b k) * z k)) := by
                  trans ∑ j, ∑ b ∈ s2, ∑ k, w2 b *
                      (z j * (x2 b j * x2 b k) * z k - z j * (y2 b j * y2 b k) * z k)
                  · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    simp_rw [mul_sub, Finset.sum_sub_distrib]
                    rw [Finset.mul_sum, Finset.mul_sum]
                    congr 1 <;> refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
            _ = ∑ b ∈ s2, w2 b * ((∑ k, x2 b k * z k) ^ 2 - (∑ k, y2 b k * z k) ^ 2) := by
                  refine Finset.sum_congr rfl fun b _ => by rw [hq, hq]
    rw [hquad_gen (uvec c)]
    have h1zero : ∑ a ∈ s1, w1 a * (∑ k, v1 a k * uvec c k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [hvu ⟨a, ha⟩]; ring
    rw [h1zero, zero_add]
    refine Finset.sum_nonpos fun b hb => ?_
    rw [hxu ⟨b, hb⟩]
    have hw := hw2 b hb
    nlinarith [sq_nonneg (∑ k, y2 b k * uvec c k)]
  -- Lower bound: uᵀ Q u = ∑ j ∈ Spos, λ_j c_j² > 0
  have hgt : 0 < dotProduct (uvec c) (Q *ᵥ uvec c) := by
    have hQu : Q *ᵥ uvec c = fun k => ∑ j : Spos, (c j * hQ.eigenvalues j.1) * (hQ.eigenvectorBasis j.1) k := by
      funext k
      have hu_eq : uvec c = ∑ j : Spos, c j • (hQ.eigenvectorBasis j.1 : Fin d → ℝ) := by
        funext i; simp [uvec]
      rw [hu_eq, Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heig := congrFun (hQ.mulVec_eigenvectorBasis j.1) k
      simp only [Pi.smul_apply, smul_eq_mul] at heig
      rw [heig]; ring
    have hortho : ∀ i j : Spos,
        dotProduct (hQ.eigenvectorBasis i.1 : Fin d → ℝ) (hQ.eigenvectorBasis j.1 : Fin d → ℝ) =
        if i = j then 1 else 0 := by
      intro i j
      have ho := hQ.eigenvectorBasis.orthonormal
      have hinner : inner ℝ (hQ.eigenvectorBasis i.1) (hQ.eigenvectorBasis j.1) =
          if i = j then (1 : ℝ) else 0 := by
        by_cases hij : i = j
        · subst hij; simp [ho.1]
        · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          simp [hij, ho.2 hne]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simp only [star_trivial] at hinner
      rw [dotProduct_comm] at hinner
      exact hinner
    have hspec : dotProduct (uvec c) (Q *ᵥ uvec c) = ∑ j : Spos, hQ.eigenvalues j.1 * c j ^ 2 := by
      rw [hQu]
      calc dotProduct (uvec c) (fun k => ∑ j : Spos, (c j * hQ.eigenvalues j.1) * (hQ.eigenvectorBasis j.1) k)
          = ∑ i : Spos, ∑ j : Spos, c i * (c j * hQ.eigenvalues j.1) *
              dotProduct (hQ.eigenvectorBasis i.1 : Fin d → ℝ) (hQ.eigenvectorBasis j.1 : Fin d → ℝ) := by
              simp only [dotProduct, uvec]
              trans ∑ k, ∑ i : Spos, ∑ j : Spos,
                  c i * (c j * hQ.eigenvalues j.1) * ((hQ.eigenvectorBasis i.1) k * (hQ.eigenvectorBasis j.1) k)
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
        _ = ∑ i : Spos, ∑ j : Spos,
              if i = j then c i * (c j * hQ.eigenvalues j.1) else 0 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hortho i j]; split_ifs <;> ring
        _ = ∑ j : Spos, hQ.eigenvalues j.1 * c j ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_ite_eq Finset.univ i]
              simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [hspec]
    have ⟨j0, hj0⟩ : ∃ j0 : Spos, c j0 ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    have hlam_pos : 0 < hQ.eigenvalues j0.1 := (Finset.mem_filter.mp j0.2).2
    have hterm_pos : 0 < hQ.eigenvalues j0.1 * c j0 ^ 2 := mul_pos hlam_pos (sq_pos_of_ne_zero hj0)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Finset.mem_filter.mp j.2).2.le (sq_nonneg _))
      ⟨j0, Finset.mem_univ j0, hterm_pos⟩
  linarith

theorem main : H1 → H2 → H3 → OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1.H2 := by
  intro hFour hDef hTr
  dsimp only [OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1.H2]
  intro ε hε
  obtain ⟨l0, ⟨hl0_pos, hl0_lt⟩, hF⟩ := hFour (ε / 6) (by linarith)
  refine ⟨l0, hl0_pos, hl0_lt, fun l hl0 hl1 => ?_⟩
  have hlIoo : l ∈ Set.Ioo l0 1 := ⟨hl0, hl1⟩
  have hl01 : l ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl0_pos.trans hl0, hl1⟩
  filter_upwards [hF l hlIoo, hDef (ε / 2) (by linarith) l hl01, hTr (ε / 4) (by linarith) l hl01,
    eventually_gt_atTop (1 : ℝ)] with T hFT hDT hTrT hT1
  intro Z hZ
  have hDT' := hDT Z hZ
  have hTrT' := hTrT Z hZ
  dsimp only at hFT hDT' hTrT' ⊢
  obtain ⟨hConj, hNorm, hKer⟩ := hFT
  let m := analyticOrderNatAt riemannZeta
  let S := Z.filter fun z => z.re = 1 / 2 ∧ m z = 1
  let Mon := Z.filter fun z => z.re = 1 / 2 ∧ m z ≠ 1
  let Aoff := Z.filter fun z => 1 / 2 < z.re
  let Boff := Z.filter fun z => z.re < 1 / 2
  let L := l * Real.log (T / (2 * Real.pi))
  let d := ⌊L * T / (2 * Real.pi)⌋₊
  let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
    Real.smoothTransition (L / 2 - |t|)
  let u := fun (z : ℂ) (k : Fin d) =>
    (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * (t : ℂ))) /
      (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
  have hZ_refl : ∀ z ∈ Z, 1 - star z ∈ Z := fun z hz => by
    have hmem : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rwa [← hZ]
    rw [← Finset.mem_coe, hZ]
    exact reflect_mem_nontrivialZeros hmem
  have hZ_mrefl : ∀ z ∈ Z, m (1 - star z) = m z := fun z hz => by
    have hmem : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rwa [← hZ]
    exact mult_reflect_eq hmem.2.1 hmem.2.2.1
  have hZ_m1 : ∀ z ∈ Z, 1 ≤ m z := fun z hz => by
    have hmem : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rwa [← hZ]
    exact one_le_mult_of_nontrivialZero hmem
  have hN_eq : (N riemannZeta T (2 * T) : ℝ) = ∑ z ∈ Z, (m z : ℝ) := by
    have hN : N riemannZeta T (2 * T) = ∑ z ∈ Z, m z := by
      unfold N Complex.zeroCountOn
      rw [← hZ, finsum_mem_coe_finset]
    rw [hN]; push_cast; rfl
  have hN_nonneg : (0 : ℝ) ≤ (N riemannZeta T (2 * T) : ℝ) := Nat.cast_nonneg _
  have hu_real : ∀ z : ℂ, z.re = 1 / 2 → ∀ k : Fin d, u z k = ((u z k).re : ℂ) := by
    intro z hre k
    have hz_eq : 1 - star z = z := by
      apply Complex.ext <;> simp [hre]; norm_num
    have hc : star (u z k) = u z k := by
      rw [← hConj z k, hz_eq]
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  have hz_half : ∀ z : ℂ, z.re = 1 / 2 → z = 1 / 2 + Complex.I * (z.im : ℂ) := by
    intro z hre
    apply Complex.ext <;> simp [hre]
  -- Partition of Z into S ⊔ Mon ⊔ Aoff ⊔ Boff, and bijection Aoff ≃ Boff via z ↦ 1 - star z
  have hPart : ∀ f : ℂ → ℝ,
      ∑ z ∈ Z, f z = (∑ z ∈ S, f z) + (∑ z ∈ Mon, f z) +
        (∑ z ∈ Aoff, (f z + f (1 - star z))) := by
    intro f
    have hOn : Z.filter (fun z => z.re = 1 / 2) = S ∪ Mon := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union, S, Mon]; tauto
    have hOn_disj : Disjoint S Mon := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, S, Mon] at hz1 hz2; exact hz2.2.2 hz1.2.2
    have hOff : Z.filter (fun z => ¬ z.re = 1 / 2) = Aoff ∪ Boff := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union, Aoff, Boff]
      constructor
      · rintro ⟨hz, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl ⟨hz, h⟩
      · rintro (⟨hz, h⟩ | ⟨hz, h⟩) <;> exact ⟨hz, by linarith⟩
    have hOff_disj : Disjoint Aoff Boff := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, Aoff, Boff] at hz1 hz2; linarith
    have hBoff_eq : ∑ z ∈ Boff, f z = ∑ z ∈ Aoff, f (1 - star z) := by
      symm
      refine Finset.sum_bij (fun z _ => 1 - star z) ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Aoff, Boff] at hz ⊢
        exact ⟨hZ_refl z hz.1, by simp; linarith⟩
      · intro z1 _ z2 _ h
        have h1 : star z1 = star z2 := by linear_combination -h
        exact star_injective h1
      · intro w hw
        simp only [Finset.mem_filter, Aoff, Boff] at hw ⊢
        refine ⟨1 - star w, ⟨hZ_refl w hw.1, by simp; linarith⟩, ?_⟩
        simp
      · intro z _; rfl
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun z => z.re = 1 / 2),
      hOn, Finset.sum_union hOn_disj, hOff, Finset.sum_union hOff_disj,
      hBoff_eq, ← Finset.sum_add_distrib, add_assoc]
  -- Construct e, b, V, Q
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let b : ℕ := Mon.card + Aoff.card
  let V : Matrix (Fin d) (Fin S.card) ℝ := Matrix.of fun k c => (u (e c : ℂ) k).re
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j k =>
    (∑ z ∈ Mon, (m z : ℝ) * (u z j).re * (u z k).re) +
    (∑ z ∈ Aoff, (2 * (m z : ℝ)) * ((u z j).re * (u z k).re - (u z j).im * (u z k).im))
  have hQ : Q.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Q]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => by ring
    · refine Finset.sum_congr rfl fun z _ => by ring
  refine ⟨b, V, Q, hQ, e, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) posIndex Q ≤ b
    exact posIndex_block_le Mon Aoff (fun z => (m z : ℝ)) (fun z k => (u z k).re)
      (fun _ _ => Nat.cast_nonneg _) (fun z => 2 * (m z : ℝ))
      (fun z k => (u z k).re) (fun z k => (u z k).im) (fun _ _ => by positivity) Q hQ
      (fun j k => rfl)
  · -- (2) column norm bound ∀ c, ∑ k, V k c ^ 2 ≤ 1
    intro c
    have hre : ((e c : ℂ)).re = 1 / 2 := (Finset.mem_filter.mp (e c).2).2.1
    have hzeq := hz_half (e c : ℂ) hre
    simpa only [V, Matrix.of_apply, ← hzeq] using hNorm (e c : ℂ).im
  · -- (3) (V * Vᵀ + Q) j k = (∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re
    intro j k
    have hReSum : (∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re =
        ∑ z ∈ Z, ((m z : ℂ) * u z j * u z k).re := Complex.re_sum _ _
    rw [hReSum, hPart (fun z => ((m z : ℂ) * u z j * u z k).re)]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, V, Q]
    rw [← add_assoc]
    congr 1
    · congr 1
      · rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcS := Finset.mem_filter.mp (e c).2
        have hm1 : m (e c : ℂ) = 1 := hcS.2.2
        rw [hm1, hu_real _ hcS.2.1 j, hu_real _ hcS.2.1 k]
        simp
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hre := (Finset.mem_filter.mp hz).2.1
        rw [hu_real z hre j, hu_real z hre k]
        simp [mul_assoc]
    · refine Finset.sum_congr rfl fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hCj : u (1 - star z) j = star (u z j) := hConj z j
      have hCk : u (1 - star z) k = star (u z k) := hConj z k
      rw [hZ_mrefl z hzZ, hCj, hCk]
      simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  · -- (4) clipped diagonal trace lower bound
    have hCount : (∑ z ∈ Z, max (2 * (m z : ℝ)) (4 * m z - 4)) +
        2 * (S.card : ℝ) + 4 * (b : ℝ) ≤ 4 * (N riemannZeta T (2 * T) : ℝ) := by
      rw [hN_eq, hPart (fun z => max (2 * (m z : ℝ)) (4 * m z - 4)),
        hPart (fun z => (m z : ℝ))]
      have hb_cast : (b : ℝ) = (Mon.card : ℝ) + (Aoff.card : ℝ) := by
        simp [b]
      rw [hb_cast]
      have hS_term : (∑ z ∈ S, max (2 * (m z : ℝ)) (4 * m z - 4)) + 2 * (S.card : ℝ) =
          4 * ∑ z ∈ S, (m z : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hm1 : m z = 1 := (Finset.mem_filter.mp hz).2.2
        rw [hm1]; norm_num
      have hMon_term : (∑ z ∈ Mon, max (2 * (m z : ℝ)) (4 * m z - 4)) + 4 * (Mon.card : ℝ) =
          4 * ∑ z ∈ Mon, (m z : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hmf := Finset.mem_filter.mp hz
        have hm1 : 1 ≤ m z := hZ_m1 z hmf.1
        have hne1 : m z ≠ 1 := hmf.2.2
        have hm2 : (2 : ℝ) ≤ (m z : ℝ) := by exact_mod_cast (show 2 ≤ m z by omega)
        have hmax : max (2 * (m z : ℝ)) (4 * (m z : ℝ) - 4) = 4 * (m z : ℝ) - 4 :=
          max_eq_right (by linarith)
        rw [hmax]; ring
      have hOff_term : (∑ z ∈ Aoff, (max (2 * (m z : ℝ)) (4 * m z - 4) +
            max (2 * (m (1 - star z) : ℝ)) (4 * m (1 - star z) - 4))) + 4 * (Aoff.card : ℝ) ≤
          4 * ∑ z ∈ Aoff, ((m z : ℝ) + (m (1 - star z) : ℝ)) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z hz => ?_
        have hzZ := (Finset.mem_filter.mp hz).1
        rw [hZ_mrefl z hzZ]
        have hm1 : (1 : ℝ) ≤ (m z : ℝ) := by exact_mod_cast hZ_m1 z hzZ
        rcases le_or_gt (2 * (m z : ℝ)) (4 * (m z : ℝ) - 4) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h.le]; linarith
      linarith
    have hVtr : (V * Vᵀ).trace ≤ (S.card : ℝ) := by
      calc (V * Vᵀ).trace
          = ∑ k : Fin d, ∑ c : Fin S.card, V k c ^ 2 := by
              simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
        _ = ∑ c : Fin S.card, ∑ k : Fin d, V k c ^ 2 := Finset.sum_comm
        _ ≤ ∑ _c : Fin S.card, (1 : ℝ) := by
              refine Finset.sum_le_sum fun c _ => ?_
              have hre : ((e c : ℂ)).re = 1 / 2 := (Finset.mem_filter.mp (e c).2).2.1
              have hzeq := hz_half (e c : ℂ) hre
              simpa only [V, Matrix.of_apply, ← hzeq] using hNorm (e c : ℂ).im
        _ = (S.card : ℝ) := by simp
    have hA_tr : (V * Vᵀ).trace + Q.trace =
        ∑ k : Fin d, (∑ z ∈ Z, (m z : ℂ) * u z k * u z k).re := by
      rw [← Matrix.trace_add]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hReSum : (∑ z ∈ Z, (m z : ℂ) * u z k * u z k).re =
          ∑ z ∈ Z, ((m z : ℂ) * u z k * u z k).re := Complex.re_sum _ _
      rw [hReSum, hPart (fun z => ((m z : ℂ) * u z k * u z k).re)]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, V, Q]
      rw [← add_assoc]
      congr 1
      · congr 1
        · rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hcS := Finset.mem_filter.mp (e c).2
          have hm1 : m (e c : ℂ) = 1 := hcS.2.2
          rw [hm1, hu_real _ hcS.2.1 k]
          simp
        · refine Finset.sum_congr rfl fun z hz => ?_
          have hre := (Finset.mem_filter.mp hz).2.1
          rw [hu_real z hre k]
          simp [mul_assoc]
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hzZ := (Finset.mem_filter.mp hz).1
        have hCk : u (1 - star z) k = star (u z k) := hConj z k
        rw [hZ_mrefl z hzZ, hCk]
        simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
    linarith [hCount, hVtr, hA_tr, hTrT']
  · -- (5) 3×3 Gram approximation to K
    intro n idx hInj hClose
    let s : ℝ := Real.log T / (2 * Real.pi)
    let δ : Fin S.card → ℝ := fun c => 1 - ∑ k : Fin d, V k c ^ 2
    have hδ_nonneg : ∀ c : Fin S.card, 0 ≤ δ c := by
      intro c
      have hre : ((e c : ℂ)).re = 1 / 2 := (Finset.mem_filter.mp (e c).2).2.1
      have hzeq := hz_half (e c : ℂ) hre
      have h1 : ∑ k : Fin d, V k c ^ 2 ≤ 1 := by
        simpa only [V, Matrix.of_apply, ← hzeq] using hNorm (e c : ℂ).im
      linarith
    have hpair : ∀ (i : Fin n) (a b' : Fin 3),
        ((Real.sinc (Real.pi * ((e (idx i a) : ℂ).im * s - (e (idx i b') : ℂ).im * s) - 1 / Real.sqrt 2) +
          Real.sinc (Real.pi * ((e (idx i a) : ℂ).im * s - (e (idx i b') : ℂ).im * s) + 1 / Real.sqrt 2)) /
            (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2 / 4 ≤
        ((Vᵀ * V) (idx i a) (idx i b')) ^ 2 + (δ (idx i a) + δ (idx i b')) / 2 + ε / 6 := by
      intro i a b'
      have ha_re : ((e (idx i a) : ℂ)).re = 1 / 2 := (Finset.mem_filter.mp (e (idx i a)).2).2.1
      have hb_re : ((e (idx i b') : ℂ)).re = 1 / 2 := (Finset.mem_filter.mp (e (idx i b')).2).2.1
      have ha_eq := hz_half (e (idx i a) : ℂ) ha_re
      have hb_eq := hz_half (e (idx i b') : ℂ) hb_re
      have hcl : |((e (idx i a) : ℂ)).im - ((e (idx i b') : ℂ)).im| * s ≤ 100 := by
        have hs0 : 0 ≤ s := div_nonneg (Real.log_nonneg hT1.le) (by positivity)
        have h1 := hClose i a b'
        rw [← sub_mul, abs_mul, abs_of_nonneg hs0] at h1
        exact h1
      have hK := hKer ((e (idx i a) : ℂ)).im ((e (idx i b') : ℂ)).im hcl
      have hsub : ((e (idx i a) : ℂ)).im * s - ((e (idx i b') : ℂ)).im * s =
          (((e (idx i a) : ℂ)).im - ((e (idx i b') : ℂ)).im) * s := (sub_mul _ _ _).symm
      rw [hsub]
      simpa only [V, δ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← ha_eq, ← hb_eq] using hK
    have hsum_triples :
        (∑ i : Fin n,
          (((Real.sinc (Real.pi * ((e (idx i 0) : ℂ).im * s - (e (idx i 1) : ℂ).im * s) - 1 / Real.sqrt 2) +
             Real.sinc (Real.pi * ((e (idx i 0) : ℂ).im * s - (e (idx i 1) : ℂ).im * s) + 1 / Real.sqrt 2)) /
               (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2 +
           ((Real.sinc (Real.pi * ((e (idx i 1) : ℂ).im * s - (e (idx i 2) : ℂ).im * s) - 1 / Real.sqrt 2) +
             Real.sinc (Real.pi * ((e (idx i 1) : ℂ).im * s - (e (idx i 2) : ℂ).im * s) + 1 / Real.sqrt 2)) /
               (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2 +
           ((Real.sinc (Real.pi * ((e (idx i 0) : ℂ).im * s - (e (idx i 2) : ℂ).im * s) - 1 / Real.sqrt 2) +
             Real.sinc (Real.pi * ((e (idx i 0) : ℂ).im * s - (e (idx i 2) : ℂ).im * s) + 1 / Real.sqrt 2)) /
               (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2)) / 4 ≤
        (∑ i : Fin n,
          (((Vᵀ * V) (idx i 0) (idx i 1)) ^ 2 +
           ((Vᵀ * V) (idx i 1) (idx i 2)) ^ 2 +
           ((Vᵀ * V) (idx i 0) (idx i 2)) ^ 2)) +
        (∑ i : Fin n, (δ (idx i 0) + δ (idx i 1) + δ (idx i 2))) +
        (n : ℝ) * (ε / 2) := by
      rw [Finset.sum_div]
      have hcardn : (n : ℝ) * (ε / 2) = ∑ _i : Fin n, (ε / 2) := by simp
      rw [hcardn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h01 := hpair i 0 1
      have h12 := hpair i 1 2
      have h02 := hpair i 0 2
      linarith
    have hδ_sum : (∑ i : Fin n, (δ (idx i 0) + δ (idx i 1) + δ (idx i 2))) ≤
        ∑ c : Fin S.card, δ c := by
      have hprod : ∑ i : Fin n, (δ (idx i 0) + δ (idx i 1) + δ (idx i 2)) =
          ∑ p : Fin n × Fin 3, δ (idx p.1 p.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_three]
      rw [hprod]
      let f : Fin n × Fin 3 ↪ Fin S.card := ⟨fun p => idx p.1 p.2, hInj⟩
      calc ∑ p : Fin n × Fin 3, δ (idx p.1 p.2)
          = ∑ c ∈ Finset.univ.map f, δ c := (Finset.sum_map Finset.univ f δ).symm
        _ ≤ ∑ c ∈ Finset.univ, δ c :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hδ_nonneg c)
    have hδ_S : ∑ c : Fin S.card, δ c = ∑ z ∈ S, (1 - ∑ k : Fin d, (u z k).re ^ 2) := by
      rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
      rfl
    have hn_le_N : (n : ℝ) ≤ (N riemannZeta T (2 * T) : ℝ) := by
      have h3n : 3 * n ≤ S.card := by
        have h := Fintype.card_le_of_injective (fun p : Fin n × Fin 3 => idx p.1 p.2) hInj
        simp only [Fintype.card_prod, Fintype.card_fin] at h
        change n * 3 ≤ S.card at h
        omega
      have hSN : S.card ≤ N riemannZeta T (2 * T) := by
        have hN : N riemannZeta T (2 * T) = ∑ z ∈ Z, m z := by
          unfold N Complex.zeroCountOn
          rw [← hZ, finsum_mem_coe_finset]
        rw [hN]
        calc S.card = ∑ _z ∈ S, 1 := by simp
          _ ≤ ∑ z ∈ S, m z := Finset.sum_le_sum fun z hz => hZ_m1 z (Finset.mem_filter.mp hz).1
          _ ≤ ∑ z ∈ Z, m z := Finset.sum_le_sum_of_subset (Finset.filter_subset _ Z)
      exact_mod_cast (show n ≤ N riemannZeta T (2 * T) by omega)
    have hεn : (n : ℝ) * (ε / 2) ≤ (ε / 2) * (N riemannZeta T (2 * T) : ℝ) := by
      nlinarith
    linarith [hsum_triples, hδ_sum, hδ_S, hDT', hεn]

end OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1
