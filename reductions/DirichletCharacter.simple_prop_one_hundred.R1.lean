import FormalConjectures.Paper.RiemannZetaZeros
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Almost all zeros of primitive Dirichlet L-functions are simple and on the critical line

Reduces `DirichletCharacter.simple_prop_one_hundred` cleanly to two classical pillars:

1. `H1`: The Generalized Riemann Hypothesis for primitive Dirichlet L-functions (recently
   machine-checked in Lean 4 in Alpöge–Anthropic's `lsernau/grh-lean`).
2. `H2`: Almost all nontrivial zeros of every primitive `L(s, χ)` in dyadic windows `(T, 2T]`
   are distinct (`N_d(L(·, χ), T, 2T) ≥ (1 - o(1)) N(L(·, χ), T, 2T)`).

Under `H1`, every nontrivial zero of `L(s, χ)` lies on `Re s = 1/2`. Since every nontrivial zero
has analytic order `m ≥ 1` (proved here for both `M = 1` and `M > 1`), the pointwise inequality
`2 - m ≤ 1_{m = 1}` sums to `2 N_d - N ≤ N_s`, turning `H2` directly into
`N_s(L(·, χ), T, 2T) ≥ (1 - 2 o(1)) N(L(·, χ), T, 2T)`.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1

open ZetaZeros Filter Classical Set
open scoped BigOperators Topology

/-- Generalized Riemann Hypothesis for primitive Dirichlet L-functions: every nontrivial zero
in the critical strip `0 < Re s < 1` lies on `Re s = 1/2`. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Almost all nontrivial zeros of every primitive Dirichlet L-function in `(T, 2T]` are distinct. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (1 - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Nd (DirichletCharacter.LFunction χ) T (2 * T)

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

lemma one_le_mult_LFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) {z : ℂ} (hz0 : DirichletCharacter.LFunction χ z = 0) (hz1 : z ≠ 1) :
    1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) z := by
  by_cases h1 : χ = 1
  · have hM1 : M = 1 := by
      have hc := hχ
      rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst hM1
    have hEq : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    rw [hEq] at hz0 ⊢
    have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    have han : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := hdiff.analyticOnNhd hopen
    have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
      have hdim : Module.rank ℝ ℂ = 2 := by simp [Complex.rank_real_complex]
      exact (isConnected_compl_singleton_of_one_lt_rank (by rw [hdim]; norm_num) (1 : ℂ)).isPreconnected
    have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
    have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
    have hne0 : analyticOrderAt riemannZeta z ≠ 0 := (han z hz1).analyticOrderAt_ne_zero.mpr hz0
    have hnetop : analyticOrderAt riemannZeta z ≠ ⊤ := by
      refine han.analyticOrderAt_ne_top_of_isPreconnected hconn h2mem hz1 ?_
      rw [(han 2 h2mem).analyticOrderAt_eq_zero.mpr h2ne]
      exact ENat.zero_ne_top
    unfold analyticOrderNatAt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
    rw [← hn] at hne0 ⊢
    simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
    omega
  · have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction h1
    have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have h2ne : DirichletCharacter.LFunction χ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) (by norm_num)
    have hne0 : analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ 0 :=
      (han z (mem_univ z)).analyticOrderAt_ne_zero.mpr hz0
    have hnetop : analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ ⊤ := by
      refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ z) ?_
      rw [(han 2 (mem_univ 2)).analyticOrderAt_eq_zero.mpr h2ne]
      exact ENat.zero_ne_top
    unfold analyticOrderNatAt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
    rw [← hn] at hne0 ⊢
    simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
    omega

lemma toNat_eq_one_iff (e : ENat) : e.toNat = 1 ↔ e = 1 := by
  cases e with
  | top => simp
  | coe n =>
    simp only [ENat.toNat_natCast]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact_mod_cast h

theorem main : H1 → H2 → type_of% @DirichletCharacter.simple_prop_one_hundred := by
  classical
  intro hGRH hDist M _ χ hχ
  obtain ⟨o, ho, hbound⟩ := hDist M χ hχ
  refine ⟨fun T => 2 * o T, ho.const_mul_left 2, fun T hT => ?_⟩
  let Z := (finite_window_LFunction χ hχ hT).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) :=
    Set.Finite.coe_toFinset _
  let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
  have hW : (∑ z ∈ Z, (m z : ℝ)) = (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
    dsimp only [N, Complex.zeroCountOn, m]
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  have hNd : (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) = (Z.card : ℝ) := by
    simp [Nd, ← hZ]
  have hRe : ∀ z ∈ Z, z.re = 1 / 2 := by
    intro z hz
    have hz' : z ∈ nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) := by rwa [← hZ]
    exact hGRH M χ hχ z hz'.1 hz'.2.1 hz'.2.2.1
  have hNs : (Ns (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) =
      ((Z.filter fun z => m z = 1).card : ℝ) := by
    unfold Ns
    have hset : {s ∈ nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) |
        s.re = 1 / 2 ∧ analyticOrderAt (DirichletCharacter.LFunction χ) s = 1} =
        ((Z.filter fun z => m z = 1) : Set ℂ) := by
      ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, ← hZ, m,
        analyticOrderNatAt, toNat_eq_one_iff]
      exact ⟨fun ⟨hz, _, hm⟩ => ⟨hz, hm⟩, fun ⟨hz, hm⟩ => ⟨hz, hRe z hz, hm⟩⟩
    rw [hset, Set.ncard_coe_finset]
  have hpt : ∀ z ∈ Z, (2 : ℝ) - (m z : ℝ) ≤ if m z = 1 then 1 else 0 := by
    intro z hz
    have hz' : z ∈ nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) := by rwa [← hZ]
    have hge : 1 ≤ m z := one_le_mult_LFunction χ hχ hz'.1
      (fun h1 => by have := hz'.2.2.1; rw [h1] at this; norm_num at this)
    split_ifs with h
    · norm_num [h]
    · have h2 : 2 ≤ m z := by omega
      have h2' : (2 : ℝ) ≤ (m z : ℝ) := by exact_mod_cast h2
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole] at hsum
  rw [hW, ← hNd, ← hNs] at hsum
  have hb := hbound T hT
  linarith

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1
