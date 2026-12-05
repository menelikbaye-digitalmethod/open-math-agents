import FormalConjectures.Paper.RiemannZetaZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Distinct zeros of primitive Dirichlet L-functions via the Montgomery–Taylor window

Reduces `DirichletCharacter.distinct_prop_lt` (beating the Montgomery–Taylor distinct-zero
proportion `(3 - c_MT⁻¹) / 2` for every individual primitive Dirichlet character `χ`) to two
genuinely analytic inputs:

1. `H1`: The dyadic Montgomery–Taylor energy budget for `L(s, χ)` retaining disjoint three-point
   blocks in the simple critical-line Gram matrix, with slope-four diagonal clipping (extending
   Anthropic's `zeta23` Theorem B / `ThmDE` and D'Souza / Knausgård's pinching & clipping method
   to individual primitive characters).
2. `H2`: Coarse dyadic Riemann–von Mangoldt lower bound for `N(L(·, χ), T, 2T)`.

The finite-packing step for the Montgomery–Taylor cosine kernel (no L-function data; following
the zero-set / compactness argument of `ainta/zeta-simple-zeros`, MIT) is proved in full directly
inside this reduction rather than left as an extra hypothesis.
-/

namespace OMA.R_DirichletCharacter_distinct_prop_lt_R1

open ZetaZeros Filter Classical Set
open scoped BigOperators Topology

/-- Dyadic Montgomery–Taylor energy budget for primitive Dirichlet L-functions with disjoint
three-point blocks in the simple critical-line Gram matrix and slope-four diagonal clipping. -/
def H1 : Prop :=
  let K := fun x : ℝ =>
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) →
    let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
    let S := Z.filter fun z => z.re = 1 / 2 ∧ m z = 1
    let Y := S.image fun z => z.im * (Real.log T / (2 * Real.pi))
    ∀ (n : ℕ) (x : Fin n → Fin 3 → ℝ),
      (∀ i j, x i j ∈ Y) → Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) →
      (∀ i j k, |x i j - x i k| ≤ 100) →
      (∑ z ∈ Z, max (2 * (m z : ℝ)) (4 * m z - 4)) - S.card +
        (∑ i, ((K (x i 0 - x i 1)) ^ 2 + (K (x i 1 - x i 2)) ^ 2 +
          (K (x i 0 - x i 2)) ^ 2)) / 4 ≤
        (montgomeryTaylorConst⁻¹ + ε) * N (DirichletCharacter.LFunction χ) T (2 * T)

/-- Coarse dyadic Riemann–von Mangoldt lower bound for primitive Dirichlet L-functions. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ B : ℝ, ∀ᶠ T : ℝ in atTop,
    B ≤ N (DirichletCharacter.LFunction χ) T (2 * T) ∧
    T * (Real.log T / (2 * Real.pi)) ≤ 3 / 2 * N (DirichletCharacter.LFunction χ) T (2 * T)

/- ### Finiteness of nontrivial zeros of primitive `L(s, χ)` in `(T, 2T]` -/

lemma finite_window_LFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite := by
  by_cases h1 : χ = 1
  · have hM1 : M = 1 := by
      have hc := hχ
      rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst hM1
    have hEq : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    rw [hEq]
    apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
    intro z ⟨hz0, hr0, hr1, hi0, hi1⟩
    refine ⟨?_, hz0⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
    linarith
  · have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction h1
    have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have h2ne : DirichletCharacter.LFunction χ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) (by norm_num)
    have hloc : ∀ z : ℂ, ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0}).Finite := by
      intro z
      rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hcod
      · exact absurd (hzero (mem_univ (2 : ℂ))) h2ne
      · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
        obtain ⟨t, ht, hfin⟩ := hcod z (mem_univ z)
        refine ⟨t, ht, hfin.subset ?_⟩
        rintro s ⟨hst, hs0⟩
        exact ⟨hst, mem_univ s, by simpa using hs0⟩
    set Kbox : Set ℂ := (Icc (0 : ℝ) 1) ×ℂ (Icc T (2 * T))
    have hKc : IsCompact Kbox := isCompact_Icc.reProdIm isCompact_Icc
    choose t ht hfin using hloc
    obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
    have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0})).Finite :=
      I.finite_toSet.biUnion fun z _ => hfin z
    refine hfinU.subset ?_
    rintro ρ ⟨hρ0, hr0, hr1, hi0, hi1⟩
    have hρK : ρ ∈ Kbox := ⟨⟨hr0.le, hr1.le⟩, ⟨hi0.le, hi1⟩⟩
    obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
    exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ0⟩

/- ### Self-contained finite packing for the Montgomery–Taylor kernel -/

lemma c_bounds : 0 < (1 / Real.sqrt 2 : ℝ) ∧ (1 / Real.sqrt 2 : ℝ) < Real.pi / 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hlt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hs).2 hs1
  exact ⟨by positivity, by linarith [Real.pi_gt_three]⟩

lemma sinc_mul (t : ℝ) : Real.sinc t * t = Real.sin t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero ht, div_mul_cancel₀ _ ht]

lemma zero_tan {x : ℝ}
    (hx : (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2)) = 0) :
    Real.pi * x ≠ 0 ∧ Real.cos (Real.pi * x) ≠ 0 ∧
      Real.tan (Real.pi * x) = ((1 / Real.sqrt 2) * Real.tan (1 / Real.sqrt 2)) / (Real.pi * x) := by
  set c : ℝ := 1 / Real.sqrt 2
  have hc0 : 0 < c := c_bounds.1
  have hcp : c < Real.pi / 2 := c_bounds.2
  have hcos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hcp⟩
  have hsinc : 0 < Real.sinc c := by
    rw [Real.sinc_of_ne_zero hc0.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith [Real.pi_pos])) hc0
  have hbeta : 0 < c * Real.tan c := mul_pos hc0 (Real.tan_pos_of_pos_of_lt_pi_div_two hc0 hcp)
  have hsum : Real.sinc (Real.pi * x - c) + Real.sinc (Real.pi * x + c) = 0 :=
    (div_eq_zero_iff.mp hx).resolve_right (by positivity)
  have hp : Real.sin (Real.pi * x - c) * (Real.pi * x + c) +
      Real.sin (Real.pi * x + c) * (Real.pi * x - c) = 0 := by
    calc _ = (Real.sinc (Real.pi * x - c) + Real.sinc (Real.pi * x + c)) *
          (Real.pi * x - c) * (Real.pi * x + c) := by
            rw [← sinc_mul (Real.pi * x - c), ← sinc_mul (Real.pi * x + c)]
            ring
      _ = 0 := by rw [hsum]; ring
  have he : (Real.pi * x) * Real.sin (Real.pi * x) * Real.cos c =
      c * Real.cos (Real.pi * x) * Real.sin c := by
    rw [Real.sin_sub, Real.sin_add] at hp; nlinarith
  have heq : (Real.pi * x) * Real.sin (Real.pi * x) = (c * Real.tan c) * Real.cos (Real.pi * x) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']; nlinarith
  have ht : Real.pi * x ≠ 0 := by
    intro h; rw [h, Real.sin_zero, Real.cos_zero] at heq; nlinarith
  have hcx : Real.cos (Real.pi * x) ≠ 0 := by
    intro h
    have hs0 : Real.sin (Real.pi * x) = 0 := by
      have : (Real.pi * x) * Real.sin (Real.pi * x) = 0 := by simpa [h] using heq
      exact (mul_eq_zero.mp this).resolve_left ht
    have := Real.sin_sq_add_cos_sq (Real.pi * x); simp [h, hs0] at this
  refine ⟨ht, hcx, ?_⟩
  rw [Real.tan_eq_sin_div_cos]
  apply (div_eq_div_iff hcx ht).2
  nlinarith

lemma no_three_zeros (x y : ℝ) :
    let K := fun t : ℝ =>
      (Real.sinc (Real.pi * t - 1 / Real.sqrt 2) + Real.sinc (Real.pi * t + 1 / Real.sqrt 2)) /
        (2 * Real.sinc (1 / Real.sqrt 2))
    ¬ (K x = 0 ∧ K y = 0 ∧ K (x + y) = 0) := by
  dsimp only
  rintro ⟨hx, hy, hz⟩
  obtain ⟨ht, hct, htan⟩ := zero_tan hx
  obtain ⟨hs, hcs, hsan⟩ := zero_tan hy
  obtain ⟨hu, hcu, huan⟩ := zero_tan hz
  rw [mul_add] at hu hcu huan
  set t : ℝ := Real.pi * x
  set s : ℝ := Real.pi * y
  set b : ℝ := (1 / Real.sqrt 2) * Real.tan (1 / Real.sqrt 2)
  have hb : 0 < b := mul_pos c_bounds.1 (Real.tan_pos_of_pos_of_lt_pi_div_two c_bounds.1 c_bounds.2)
  have hadd : Real.tan t + Real.tan s =
      Real.tan (t + s) * (1 - Real.tan t * Real.tan s) := by
    simp only [Real.tan_eq_sin_div_cos]
    field_simp [hct, hcs, hcu]
    rw [Real.sin_add, Real.cos_add]
  rw [htan, hsan, huan] at hadd
  have hpoly : b * (t ^ 2 + t * s + s ^ 2 + b ^ 2) = 0 := by
    field_simp [ht, hs, hu] at hadd
    nlinarith [hadd]
  have hzq := (mul_eq_zero.mp hpoly).resolve_left hb.ne'
  nlinarith [sq_nonneg (t + s), sq_nonneg t, sq_nonneg s, sq_pos_of_pos hb]

lemma uniform_energy :
    let K := fun t : ℝ =>
      (Real.sinc (Real.pi * t - 1 / Real.sqrt 2) + Real.sinc (Real.pi * t + 1 / Real.sqrt 2)) /
        (2 * Real.sinc (1 / Real.sqrt 2))
    ∃ η : ℝ, 0 < η ∧ ∀ u v w : ℝ, |u - v| ≤ 100 → |v - w| ≤ 100 →
      η ≤ K (u - v) ^ 2 + K (v - w) ^ 2 + K (u - w) ^ 2 := by
  dsimp only
  let K : ℝ → ℝ := fun t =>
    (Real.sinc (Real.pi * t - 1 / Real.sqrt 2) + Real.sinc (Real.pi * t + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  have hK : Continuous K :=
    ((Real.continuous_sinc.comp ((continuous_const.mul continuous_id).sub continuous_const)).add
      (Real.continuous_sinc.comp ((continuous_const.mul continuous_id).add continuous_const))).div_const _
  let E : ℝ × ℝ → ℝ := fun p => K p.1 ^ 2 + K p.2 ^ 2 + K (p.1 + p.2) ^ 2
  have hE : Continuous E :=
    (((hK.comp continuous_fst).pow 2).add ((hK.comp continuous_snd).pow 2)).add
      ((hK.comp (continuous_fst.add continuous_snd)).pow 2)
  have hEpos : ∀ p : ℝ × ℝ, 0 < E p := by
    intro p
    by_contra h
    have hle : K p.1 ^ 2 + K p.2 ^ 2 + K (p.1 + p.2) ^ 2 ≤ 0 := le_of_not_gt h
    exact no_three_zeros p.1 p.2 ⟨by nlinarith [sq_nonneg (K p.1), sq_nonneg (K p.2), sq_nonneg (K (p.1 + p.2))],
      by nlinarith [sq_nonneg (K p.1), sq_nonneg (K p.2), sq_nonneg (K (p.1 + p.2))],
      by nlinarith [sq_nonneg (K p.1), sq_nonneg (K p.2), sq_nonneg (K (p.1 + p.2))]⟩
  obtain ⟨η, hη, hbound⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
      (f := E) (s := Icc (-100 : ℝ) 100 ×ˢ Icc (-100 : ℝ) 100) hE.continuousOn (fun p _ => hEpos p)
  refine ⟨η, hη, fun u v w huv hvw => ?_⟩
  have hb := hbound (u - v, v - w) ⟨abs_le.mp huv, abs_le.mp hvw⟩
  dsimp only [E, K] at hb
  have he : u - v + (v - w) = u - w := by ring
  simpa only [he] using hb

set_option maxHeartbeats 800000 in
lemma group_fibers {X B : Type*} [Fintype X] [Fintype B] (f : X → B) :
    ∃ (n : ℕ) (q : Fin n → Fin 3 → X),
      Function.Injective (fun p : Fin n × Fin 3 => q p.1 p.2) ∧
      (∀ i j k, f (q i j) = f (q i k)) ∧
      Fintype.card X ≤ 3 * n + 2 * Fintype.card B := by
  classical
  let C : B → Type _ := fun b => {x : X // f x = b}
  let I := (b : B) × Fin (Fintype.card (C b) / 3)
  let pick (i : I) (j : Fin 3) : C i.1 :=
    (Fintype.equivFin (C i.1)).symm ⟨3 * i.2.val + j.val, by have := i.2.isLt; have := j.isLt; omega⟩
  let q (i : I) (j : Fin 3) : X := (pick i j).val
  have hf (i : I) (j : Fin 3) : f (q i j) = i.1 := (pick i j).property
  have hq : Function.Injective (fun p : I × Fin 3 => q p.1 p.2) := by
    rintro ⟨⟨b, i⟩, j⟩ ⟨⟨b', i'⟩, j'⟩ h
    have hb : b = b' := (hf ⟨b, i⟩ j).symm.trans ((congrArg f h).trans (hf ⟨b', i'⟩ j'))
    subst b'
    have hv := congrArg (fun z => ((Fintype.equivFin (C b)) z).val) (Subtype.ext h : pick ⟨b, i⟩ j = pick ⟨b, i'⟩ j')
    simp only [pick, Equiv.apply_symm_apply] at hv
    have hi : i = i' := Fin.ext (by omega)
    have hj : j = j' := Fin.ext (by omega)
    subst i'; subst j'; rfl
  have hcount : Fintype.card X ≤ 3 * Fintype.card I + 2 * Fintype.card B := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp only [I, Fintype.card_sigma, Fintype.card_fin, Finset.mul_sum]
    calc ∑ b, Fintype.card (C b) ≤ ∑ b, (3 * (Fintype.card (C b) / 3) + 2) :=
          Finset.sum_le_sum fun b _ => by omega
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  refine ⟨Fintype.card I, fun i j => q ((Fintype.equivFin I).symm i) j, ?_, fun i j k => (hf _ _).trans (hf _ _).symm, hcount⟩
  intro p p' he
  have he' : ((Fintype.equivFin I).symm p.1, p.2) = ((Fintype.equivFin I).symm p'.1, p'.2) := hq he
  exact Prod.ext (by simpa using congrArg (fun z : I × Fin 3 => (Fintype.equivFin I) z.1) he')
    (congrArg (fun z : I × Fin 3 => z.2) he')

lemma pack_interval (Y : Finset ℝ) (a : ℝ) (hm : 100 ≤ Y.card)
    (hY : ∀ y ∈ Y, a ≤ y ∧ y ≤ a + 4 * Y.card) :
    ∃ (n : ℕ) (x : Fin n → Fin 3 → ℝ),
      (∀ i j, x i j ∈ Y) ∧ Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) ∧
      (∀ i j k, |x i j - x i k| ≤ 100) ∧ Y.card ≤ 4 * n := by
  classical
  let B := Y.card / 25 + 1
  have htop : (4 : ℝ) * Y.card < 100 * (B : ℝ) := by exact_mod_cast (show 4 * Y.card < 100 * B by dsimp [B]; omega)
  let bucket (y : Y) : Fin B := ⟨⌊((y : ℝ) - a) / 100⌋₊, by
    apply (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hY y y.property).1) (by norm_num : (0 : ℝ) ≤ 100))).2
    have hy := (hY y y.property).2
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 100)).2
    nlinarith⟩
  obtain ⟨n, q, hq, hb, hcount⟩ := group_fibers bucket
  refine ⟨n, fun i j => (q i j).val, fun i j => (q i j).property, fun p p' he => hq (Subtype.ext he), ?_, ?_⟩
  · intro i j k
    have he : ⌊((q i j : ℝ) - a) / 100⌋₊ = ⌊((q i k : ℝ) - a) / 100⌋₊ := congrArg Fin.val (hb i j k)
    have hjlo := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hY (q i j) (q i j).property).1) (by norm_num : (0 : ℝ) ≤ 100))
    have hklo := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hY (q i k) (q i k).property).1) (by norm_num : (0 : ℝ) ≤ 100))
    have hjhi := Nat.lt_floor_add_one (((q i j : ℝ) - a) / 100)
    have hkhi := Nat.lt_floor_add_one (((q i k : ℝ) - a) / 100)
    rw [he] at hjlo hjhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [Fintype.card_coe, Fintype.card_fin] at hcount
    dsimp [B] at hcount
    omega

lemma packing_bound :
    let K := fun x : ℝ =>
      (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
        (2 * Real.sinc (1 / Real.sqrt 2))
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℕ, ∀ (Y : Finset ℝ) (a : ℝ), M ≤ Y.card →
      (∀ y ∈ Y, a ≤ y ∧ y ≤ a + 4 * Y.card) →
      ∃ (n : ℕ) (x : Fin n → Fin 3 → ℝ),
        (∀ i j, x i j ∈ Y) ∧ Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) ∧
        (∀ i j k, |x i j - x i k| ≤ 100) ∧
        b * Y.card ≤ (∑ i, (K (x i 0 - x i 1) ^ 2 + K (x i 1 - x i 2) ^ 2 + K (x i 0 - x i 2) ^ 2)) / 4 := by
  dsimp only
  obtain ⟨η, hη, henergy⟩ := uniform_energy
  refine ⟨η / 16, by positivity, 100, fun Y a hm hY => ?_⟩
  obtain ⟨n, x, hx, hi, hd, hn⟩ := pack_interval Y a hm hY
  refine ⟨n, x, hx, hi, hd, ?_⟩
  have hs : (n : ℝ) * η ≤ ∑ i,
      (((Real.sinc (Real.pi * (x i 0 - x i 1) - 1 / Real.sqrt 2) +
          Real.sinc (Real.pi * (x i 0 - x i 1) + 1 / Real.sqrt 2)) /
          (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2 +
       ((Real.sinc (Real.pi * (x i 1 - x i 2) - 1 / Real.sqrt 2) +
          Real.sinc (Real.pi * (x i 1 - x i 2) + 1 / Real.sqrt 2)) /
          (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2 +
       ((Real.sinc (Real.pi * (x i 0 - x i 2) - 1 / Real.sqrt 2) +
          Real.sinc (Real.pi * (x i 0 - x i 2) + 1 / Real.sqrt 2)) /
          (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2) := by
    calc (n : ℝ) * η = ∑ _i : Fin n, η := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => henergy _ _ _ (hd i 0 1) (hd i 1 2)
  have hn' : (Y.card : ℝ) ≤ 4 * n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hn' hη.le
  nlinarith

lemma clipped_counts {α : Type*} (Z : Finset α) (m : α → ℕ) (mark : α → Prop)
    [DecidablePred mark] (hm : ∀ z ∈ Z, mark z → m z = 1) :
    2 * (∑ z ∈ Z, (m z : ℝ)) ≤ ∑ z ∈ Z, max (2 * (m z : ℝ)) (4 * m z - 4) ∧
    3 * (∑ z ∈ Z, (m z : ℝ)) - 2 * Z.card + (Z.filter mark).card ≤
      ∑ z ∈ Z, max (2 * (m z : ℝ)) (4 * m z - 4) := by
  classical
  constructor
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z _ => le_max_left _ _
  · have key := Finset.sum_le_sum (s := Z)
      (f := fun z => 3 * (m z : ℝ) - 2 + (if mark z then (1 : ℝ) else 0))
      (g := fun z => max (2 * (m z : ℝ)) (4 * m z - 4)) (by
        intro z hz; by_cases h : mark z
        · norm_num [h, hm z hz h]
        · simp only [h, if_false, add_zero]
          linarith [le_max_left (2 * (m z : ℝ)) (4 * m z - 4),
            le_max_right (2 * (m z : ℝ)) (4 * m z - 4)])
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, mul_comm (↑Z.card : ℝ) 2] using key

lemma inv_constant_bound : montgomeryTaylorConst⁻¹ ≤ (3 : ℝ) / 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ht := Real.lt_tan c_bounds.1 c_bounds.2
  have hp : 0 < Real.tan (1 / Real.sqrt 2) := lt_trans (by positivity) ht
  unfold montgomeryTaylorConst
  rw [inv_div]
  apply (div_le_iff₀ (mul_pos hs hp)).2
  have hmul := (div_lt_iff₀ hs).mp ht
  field_simp
  nlinarith [show Real.sqrt 2 ≤ 2 * Real.tan (1 / Real.sqrt 2) by
    nlinarith [mul_lt_mul_of_pos_right hmul hs,
      mul_eq_zero_of_left (sub_eq_zero.mpr hs2) (Real.tan (1 / Real.sqrt 2))]]

theorem main : H1 → H2 → type_of% @DirichletCharacter.distinct_prop_lt := by
  classical
  intro budget density M _ χ hχ
  obtain ⟨b, hb, M0, pack⟩ := packing_bound
  let ε := min (1 / 10 : ℝ) (b / 10)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hsmall : ε ≤ 1 / 10 := min_le_left _ _
  have hgain : ε ≤ b / 10 := min_le_right _ _
  let c := (3 - montgomeryTaylorConst⁻¹) / 2 + b / 10
  have eventual : ∀ᶠ T : ℝ in atTop,
      c * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ Nd (DirichletCharacter.LFunction χ) T (2 * T) := by
    filter_upwards [budget M χ hχ ε hε, density M χ hχ (3 * M0), eventually_gt_atTop (1 : ℝ)] with T hE hD hT
    let Z := (finite_window_LFunction χ hχ (show 0 < T by linarith)).toFinset
    have hZ : (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) :=
      Set.Finite.coe_toFinset _
    let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
    let S := Z.filter fun z => z.re = 1 / 2 ∧ m z = 1
    let L := Real.log T / (2 * Real.pi)
    let Y := S.image fun z => z.im * L
    let W : ℝ := N (DirichletCharacter.LFunction χ) T (2 * T)
    have hW : (∑ z ∈ Z, (m z : ℝ)) = W := by
      dsimp only [W, N, Complex.zeroCountOn, m]
      rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
    have hNd : Nd (DirichletCharacter.LFunction χ) T (2 * T) = Z.card := by simp [Nd, ← hZ]
    have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
    have hYS : Y.card = S.card := by
      apply Finset.card_image_of_injOn
      intro z hz w hw he
      apply Complex.ext
      · exact (Finset.mem_filter.mp hz).2.1.trans (Finset.mem_filter.mp hw).2.1.symm
      · exact mul_right_cancel₀ hL.ne' he
    obtain ⟨hbase, hcount⟩ := clipped_counts Z m (fun z => z.re = 1 / 2 ∧ m z = 1) (fun _ _ h => h.2)
    rw [hW] at hbase hcount
    change 3 * W - 2 * Z.card + S.card ≤ _ at hcount
    have src := hE Z hZ
    have empty := src 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun p => Fin.elim0 p.1) (fun i => Fin.elim0 i)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div, add_zero] at empty
    change _ - (S.card : ℝ) ≤ (montgomeryTaylorConst⁻¹ + ε) * W at empty
    have hW0 : 0 ≤ W := Nat.cast_nonneg _
    have hscale := mul_le_mul_of_nonneg_right (add_le_add inv_constant_bound hsmall) hW0
    have hS : 2 / 5 * W ≤ S.card := by linarith
    have hM : (3 : ℝ) * M0 ≤ W := hD.1
    have hsize : M0 ≤ Y.card := by
      rw [hYS]
      exact_mod_cast (show (M0 : ℝ) ≤ S.card by linarith [Nat.cast_nonneg (α := ℝ) M0])
    obtain ⟨n, x, hx, hi, hd, hk⟩ := pack Y (T * L) hsize (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hzZ : z ∈ (Z : Set ℂ) := (Finset.mem_filter.mp hz).1
      rw [hZ] at hzZ
      obtain ⟨_, _, _, hlo, hhi⟩ := hzZ
      have hlen : T * L ≤ 3 / 2 * W := hD.2
      rw [hYS]
      exact ⟨mul_le_mul_of_nonneg_right hlo.le hL.le, by linarith [mul_le_mul_of_nonneg_right hhi hL.le]⟩)
    have hfull := src n x hx hi hd
    rw [hYS] at hk
    have hbonus := mul_le_mul_of_nonneg_left hS hb.le
    have herr := mul_le_mul_of_nonneg_right hgain hW0
    rw [hNd]
    change c * W ≤ (Z.card : ℝ)
    dsimp only [c]
    change _ - (S.card : ℝ) + _ ≤ (montgomeryTaylorConst⁻¹ + ε) * W at hfull
    linarith
  refine ⟨c, by dsimp [c]; linarith,
    fun T => if c * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
      Nd (DirichletCharacter.LFunction χ) T (2 * T) then 0 else c, ?_, ?_⟩
  · apply (Asymptotics.isLittleO_one_iff ℝ).2
    apply tendsto_const_nhds.congr'
    filter_upwards [eventual] with T h using (if_pos h).symm
  · intro T _
    dsimp only
    split_ifs with h
    · simpa using h
    · simp

end OMA.R_DirichletCharacter_distinct_prop_lt_R1
