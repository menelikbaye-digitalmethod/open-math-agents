import FormalConjectures.Paper.RiemannZetaZeros
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Almost all zeros of `ζ` are simple and on the critical line

Reduces `riemannZeta.simple_prop_one_hundred` cleanly to two classical pillars:

1. `H1`: The Riemann Hypothesis (`RiemannHypothesis`, recently machine-checked in Lean 4 in
   Alpöge–Anthropic's `lsernau/grh-lean`).
2. `H2`: Almost all nontrivial zeros of `ζ` are distinct (`N_d(T, 2T) ≥ (1 - o(1)) N(T, 2T)`,
   which itself reduces to Montgomery's pair correlation estimate via merged reduction #9303).

Under `H1`, every nontrivial zero lies on `Re s = 1/2`. Since every nontrivial zero has
multiplicity `m ≥ 1`, the pointwise bound `2 - m ≤ 1_{m = 1}` sums to `2 N_d - N ≤ N_s`,
turning `H2` directly into `N_s(T, 2T) ≥ (1 - 2 o(1)) N(T, 2T)`.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1

open ZetaZeros Filter Classical Set
open scoped BigOperators Topology

/-- The Riemann Hypothesis, placing all nontrivial zeros of `ζ` on `Re s = 1/2`. -/
def H1 : Prop := RiemannHypothesis

/-- Almost all nontrivial zeros of `ζ` in dyadic windows `(T, 2T]` are distinct. -/
def H2 : Prop :=
  ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (1 - o T) * N riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T)

lemma finite_window {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros riemannZeta T (2 * T)).Finite := by
  apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
  intro z ⟨hz0, hr0, hr1, hi0, hi1⟩
  refine ⟨?_, hz0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
  linarith

lemma one_le_mult_zeta {z : ℂ} (hz0 : riemannZeta z = 0) (hz1 : z ≠ 1) :
    1 ≤ analyticOrderNatAt riemannZeta z := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  have han : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := hdiff.analyticOnNhd hopen
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
    have hdim : Module.rank ℝ ℂ = 2 := by simp [Complex.rank_real_complex]
    exact (isConnected_compl_singleton_of_one_lt_rank (by rw [hdim]; norm_num) (1 : ℂ)).isPreconnected
  have hzmem : z ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := hz1
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hne0 : analyticOrderAt riemannZeta z ≠ 0 := (han z hzmem).analyticOrderAt_ne_zero.mpr hz0
  have hnetop : analyticOrderAt riemannZeta z ≠ ⊤ := by
    refine han.analyticOrderAt_ne_top_of_isPreconnected hconn h2mem hzmem ?_
    rw [(han 2 h2mem).analyticOrderAt_eq_zero.mpr h2ne]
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

theorem main : H1 → H2 → type_of% @riemannZeta.simple_prop_one_hundred := by
  classical
  intro hRH hDist
  obtain ⟨o, ho, hbound⟩ := hDist
  refine ⟨fun T => 2 * o T, ho.const_mul_left 2, fun T hT => ?_⟩
  let Z := (finite_window hT).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) := Set.Finite.coe_toFinset _
  let m := analyticOrderNatAt riemannZeta
  have hW : (∑ z ∈ Z, (m z : ℝ)) = (N riemannZeta T (2 * T) : ℝ) := by
    dsimp only [N, Complex.zeroCountOn, m]
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  have hNd : (Nd riemannZeta T (2 * T) : ℝ) = (Z.card : ℝ) := by
    simp [Nd, ← hZ]
  have hRe : ∀ z ∈ Z, z.re = 1 / 2 := by
    intro z hz
    have hz' : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rwa [← hZ]
    obtain ⟨hz0, hr0, hr1, _, _⟩ := hz'
    apply hRH z hz0
    · rintro ⟨n, rfl⟩
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
        Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat] at hr0
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro h1; rw [h1] at hr1; norm_num at hr1
  have hNs : (Ns riemannZeta T (2 * T) : ℝ) = ((Z.filter fun z => m z = 1).card : ℝ) := by
    unfold Ns
    have hset : {s ∈ nontrivialZeros riemannZeta T (2 * T) |
        s.re = 1 / 2 ∧ analyticOrderAt riemannZeta s = 1} =
        ((Z.filter fun z => m z = 1) : Set ℂ) := by
      ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, ← hZ, m,
        analyticOrderNatAt, toNat_eq_one_iff]
      exact ⟨fun ⟨hz, _, hm⟩ => ⟨hz, hm⟩, fun ⟨hz, hm⟩ => ⟨hz, hRe z hz, hm⟩⟩
    rw [hset, Set.ncard_coe_finset]
  have hpt : ∀ z ∈ Z, (2 : ℝ) - (m z : ℝ) ≤ if m z = 1 then 1 else 0 := by
    intro z hz
    have hz' : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rwa [← hZ]
    have hge : 1 ≤ m z := one_le_mult_zeta hz'.1 (fun h1 => by have := hz'.2.2.1; rw [h1] at this; norm_num at this)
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

end OMA.R_riemannZeta_simple_prop_one_hundred_R1
