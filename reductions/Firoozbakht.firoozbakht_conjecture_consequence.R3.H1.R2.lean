import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3
import Mathlib

/-! Dusart's inequality from four statements, each of which the files below it prove in parts.

* `H1`: the sign data from height 14 to 200 and the prime-counting bound under the Riemann hypothesis up to
  height 15000000 (the explicit-formula side); and the second-order condition at the 54 listed points
  between 200 and 15000000.
* `H2`: the Riemann-Siegel formula with one and with two correction terms.
* `H3`: Turing's bound for the integral of the error of the zero count and the sign data in the window from
  15000000 to 15000040; and the punctured block of the low part, from 200 to 2573599/256 (indices 0 to 10126).
* `H4`: the punctured block from 2573599/256 to 15000000 (indices 10126 to 32672085).

`top_main` is Turing's method: the sign data from 200 to 15000000 (32672085 sample points with alternating
certified signs) give at least as many zeros on the critical line as Turing's bound allows in all, so every zero
up to height 15000000 is one of them (`za_of_sign`, `sign_of_bulk`). `upper_main` gives those sign data from the
54 listed points and the two punctured blocks (`exc_convert`, `prs_concat`). `main` puts the two together.

The lemmas after `sign_of_bulk` and before `top_main`, and all the text between `top_main` and `upper_main`, are
not used by `main`: they are here for the files below this one, which all import it. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2

open Real

/-- The sign data from 14 to 200, with: the Riemann hypothesis up to height 15000000 with no zero up to height 14
implies Dusart's inequality from 5393 on; and the second-order condition at the 54 listed points. -/
def H1 : Prop := ((∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
 ∀ i : ℕ, i ≤ 79 →
 0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re) ∧
 ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
 ρ.re = 1/2 ∧ 14 < |ρ.im|) →
 (∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting))) ∧ (∀ x ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0), (1123536353/65536,0), (1397553207/65536,0), (1442842539/65536,0), (2174444078/65536,0), (3340100132/65536,0), (3753487557/65536,0), (4137760980/65536,1), (4369815019/65536,0), (4701087896/65536,1), (5175693019/65536,0), (11340511992/65536,0), (11944496940/65536,0), (12928219121/65536,1), (14345845616/65536,1), (15336531657/65536,0), (17699392611/65536,0), (17904020094/65536,0), (19837767230/65536,0), (23833553621/65536,0), (26334209232/65536,0), (28943962788/65536,0), (29723251861/65536,0), (30174276844/65536,0), (33519363625/65536,1), (36381453443/65536,1), (39317888998/65536,1), (42288804199/65536,0), (43471241858/65536,1), (46661894387/65536,1), (51370990014/65536,0), (71713562846/65536,0), (98356801923/65536,0), (116607733318/65536,1), (128566820535/65536,0), (139238140956/65536,0), (141547776041/65536,1), (145368634861/65536,1), (153159454435/65536,0), (173734927542/65536,0), (243875898855/65536,0), (282907932640/65536,1), (317328186931/65536,0), (322862455311/65536,0), (429480431297/65536,1), (615002592015/65536,0), (747905162454/65536,1)] : List (ℚ × ℕ)),
 let t : ℝ := ((x.1 : ℚ) : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^x.2 *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
 / (96*π^2*a))))

/-- The Riemann-Siegel formula with one correction term and with two. -/
def H2 : Prop := (∀ t : ℝ, 200 ≤ t →
 cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)) ≠ 0 →
 |(completedRiemannZeta (1/2 + t*Complex.I)).re / ‖Complex.Gammaℝ (1/2 + t*Complex.I)‖
 - (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊√(t/(2*π))⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) *
 (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2 - (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) - 1/16))
 / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))))| ≤ 5 * t^(-(3/4:ℝ))) ∧
 (∀ t : ℝ, 1000 ≤ t →
 cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)) ≠ 0 →
 |(completedRiemannZeta (1/2 + t*Complex.I)).re / ‖Complex.Gammaℝ (1/2 + t*Complex.I)‖
 - (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊√(t/(2*π))⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) *
 (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2 - (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) - 1/16))
 / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q))
 (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) / (96*π^2*√(t/(2*π)))))| ≤ 20 * t^(-(5/4:ℝ)))

/-- Turing's bound and the sign data in the window from 15000000 to 15000040; and the punctured block of the low
part, from 200 to 2573599/256. -/
def H3 : Prop := ((∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
 |∫ t in t₁..t₂,
 ((∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
 - ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1))| ≤ 3 + 1/5 * log t₂) ∧
 (∃ (m : ℕ) (τ : ℕ → ℚ), (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = 15000000 ∧
 τ m ≤ 15000040 ∧
 (∀ i : ℕ, i ≤ m →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(32672085+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))) ∧
 (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i))) ∧ (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 10126 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 10126 = 2573599/256 ∧
 ∀ i : ℕ, i < 10126 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (0+i) % 2) ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0)] : List (ℚ × ℕ)))

/-- The punctured block from 2573599/256 to 15000000. -/
def H4 : Prop := ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 32661959 → τ i < τ (i+1)) ∧ τ 0 = 2573599/256 ∧
 τ 32661959 = 15000000 ∧
 ∀ i : ℕ, i < 32661959 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(10126+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (10126+i) % 2) ∈ ([(1123536353/65536,0), (1397553207/65536,0), (1442842539/65536,0), (2174444078/65536,0), (3340100132/65536,0), (3753487557/65536,0), (4137760980/65536,1), (4369815019/65536,0), (4701087896/65536,1), (5175693019/65536,0), (11340511992/65536,0), (11944496940/65536,0), (12928219121/65536,1), (14345845616/65536,1), (15336531657/65536,0), (17699392611/65536,0), (17904020094/65536,0), (19837767230/65536,0), (23833553621/65536,0), (26334209232/65536,0), (28943962788/65536,0), (29723251861/65536,0), (30174276844/65536,0), (33519363625/65536,1), (36381453443/65536,1), (39317888998/65536,1), (42288804199/65536,0), (43471241858/65536,1), (46661894387/65536,1), (51370990014/65536,0), (71713562846/65536,0), (98356801923/65536,0), (116607733318/65536,1), (128566820535/65536,0), (139238140956/65536,0), (141547776041/65536,1), (145368634861/65536,1), (153159454435/65536,0), (173734927542/65536,0), (243875898855/65536,0), (282907932640/65536,1), (317328186931/65536,0), (322862455311/65536,0), (429480431297/65536,1), (615002592015/65536,0), (747905162454/65536,1)] : List (ℚ × ℕ))

/- Conjugation symmetry of the completed zeta function. `gammaR_conj` and `xi_conj_of_re_pos` are
taken from proofs/OeisA38098.conjecture1.R1.H2.R1.H1.lean (Apache-2.0); `xi_eq_zeta_mul` is the
first step of that file's conjugation lemma factored out, and the opening of `zeta_zero_strip`
follows its lemma `vhu`. That file's source notice, exactly as it stands there:
-- Backlund's argument as formalised in Garald1/RSBounds (Apache-2.0) and calr3/ternary-goldbach
-- (Apache-2.0), pruned to the declarations the proof uses and ported to this Mathlib.
-/

lemma gammaR_conj (s : ℂ) :
    Complex.Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Complex.Gammaℝ s) := by
  have hpi : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hpi
  rw [Complex.conj_ofReal] at h
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj, ← h]
  congr 2 <;> simp [map_div₀, map_neg, map_ofNat]

lemma xi_eq_zeta_mul {z : ℂ} (hz : 0 < z.re) :
    completedRiemannZeta z = riemannZeta z * Complex.Gammaℝ z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [riemannZeta_def_of_ne_zero hz0]
  exact (div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hz)).symm

lemma xi_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (completedRiemannZeta s) := by
  have hcs : 0 < ((starRingEnd ℂ) s).re := by rwa [Complex.conj_re]
  rw [xi_eq_zeta_mul hcs, xi_eq_zeta_mul hs, map_mul, riemannZeta_conj, gammaR_conj]

/-- The completed zeta function is real on the critical line. -/
lemma xi_im (t : ℝ) : (completedRiemannZeta (1/2 + t*Complex.I)).im = 0 := by
  have hs : 0 < ((1/2 : ℂ) + t*Complex.I).re := by norm_num
  have h1 := xi_conj_of_re_pos hs
  have h2 : (starRingEnd ℂ) ((1/2 : ℂ) + t*Complex.I) = 1 - ((1/2 : ℂ) + t*Complex.I) := by
    apply Complex.ext <;> simp; norm_num
  rw [h2, completedRiemannZeta_one_sub] at h1
  exact Complex.conj_eq_iff_im.mp h1.symm

/-- A real zero of the real part on the critical line is a zero of zeta. -/
lemma zeta_zero_of_re_xi {t : ℝ} (h : (completedRiemannZeta (1/2 + t*Complex.I)).re = 0) :
    riemannZeta (1/2 + t*Complex.I) = 0 := by
  have hs : 0 < ((1/2 : ℂ) + t*Complex.I).re := by norm_num
  have h0 : completedRiemannZeta (1/2 + t*Complex.I) = 0 := Complex.ext h (xi_im t)
  rw [xi_eq_zeta_mul hs] at h0
  exact (mul_eq_zero.mp h0).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hs)

lemma continuous_re_xi :
    Continuous (fun t : ℝ => (completedRiemannZeta (1/2 + t*Complex.I)).re) := by
  refine Complex.continuous_re.comp ?_
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h0 : ((1/2 : ℂ) + t*Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h1 : ((1/2 : ℂ) + t*Complex.I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (f := fun t : ℝ => (1/2 : ℂ) + t*Complex.I)
    (differentiableAt_completedZeta h0 h1).continuousAt (by fun_prop)

/-- A zero of zeta off the real axis lies in the open critical strip. -/
lemma zeta_zero_strip {ρ : ℂ} (hz : riemannZeta ρ = 0) (him : ρ.im ≠ 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hρ0 : ρ ≠ 0 := by intro h; apply him; simp [h]
  have hG : Complex.Gammaℝ ρ ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    apply him
    rw [hm]
    simp
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hG
  constructor
  · by_contra hre
    have h1 : 1 ≤ (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have h2 : completedRiemannZeta (1 - ρ) = 0 := by rw [completedRiemannZeta_one_sub]; exact hΛ
    rw [xi_eq_zeta_mul (by linarith)] at h2
    exact riemannZeta_ne_zero_of_one_le_re h1
      ((mul_eq_zero.mp h2).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)))
  · by_contra hre
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hre) hz

/-- Zeta does not vanish identically near any point other than 1. -/
lemma zeta_not_locally_zero {x : ℂ} (hx : x ≠ 1) : ¬ ∀ᶠ z in nhds x, riemannZeta z = 0 := by
  intro h
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
    (show x ∈ ({1}ᶜ : Set ℂ) from hx) h
  have h3 : riemannZeta 2 = 0 := h2 (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h3

lemma zeta_zeros_finite (t : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ t}.Finite := by
  by_contra hinf
  have hinf' : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ t}.Infinite := hinf
  have hK : IsCompact ((Set.Icc (0:ℝ) 1) ×ℂ (Set.Icc (0:ℝ) t)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hsub : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ t} ⊆
      ((Set.Icc (0:ℝ) 1) ×ℂ (Set.Icc (0:ℝ) t)) := by
    rintro ρ ⟨hz, h0, ht⟩
    have := zeta_zero_strip hz h0.ne'
    exact ⟨⟨this.1.le, this.2.le⟩, ⟨h0.le, ht⟩⟩
  obtain ⟨x, -, hx⟩ := hinf'.exists_accPt_of_subset_isCompact hK hsub
  rw [accPt_iff_frequently_nhdsNE] at hx
  have hfreq : ∃ᶠ y in nhdsWithin x {x}ᶜ, riemannZeta y = 0 := hx.mono fun y hy => hy.1
  by_cases hx1 : x = 1
  · subst hx1
    exact hfreq (riemannZeta_eventually_ne_zero_nhds_one.filter_mono nhdsWithin_le_nhds)
  · rcases (analyticOn_riemannZeta x hx1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact zeta_not_locally_zero hx1 h
    · exact hfreq h

lemma one_le_order_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (h1 : ρ ≠ 1) :
    (1:ℝ) ≤ ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
  have han := analyticOn_riemannZeta ρ h1
  have h0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [Ne, han.analyticOrderAt_eq_zero]; exact not_not.mpr hz
  have htop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]; exact zeta_not_locally_zero h1
  have : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := by
    rw [Ne, ENat.toNat_eq_zero]; tauto
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

lemma summable_count (t : ℝ) :
    Summable (fun ρ : ℂ => if 0 < ρ.im ∧ ρ.im ≤ t then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) := by
  apply summable_of_hasFiniteSupport
  refine (zeta_zeros_finite t).subset ?_
  intro ρ hρ
  rw [Function.mem_support] at hρ
  by_cases hi : 0 < ρ.im ∧ ρ.im ≤ t
  · refine ⟨?_, hi.1, hi.2⟩
    by_contra hz
    apply hρ
    rw [if_pos hi]
    have h1 : ρ ≠ 1 := by intro h; rw [h] at hi; simp at hi
    rw [(analyticOn_riemannZeta ρ h1).analyticOrderAt_eq_zero.mpr hz]
    simp
  · exact absurd (if_neg hi) hρ

/-- The counting sum is at least the number of listed distinct zeros. -/
lemma count_le (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ i < n, riemannZeta (z i) = 0 ∧ 0 < (z i).im)
    (hinj : ∀ i < n, ∀ j < n, z i = z j → i = j) (t : ℝ) :
    ∑ i ∈ Finset.range n, (if (z i).im ≤ t then (1:ℝ) else 0) ≤
      ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0 := by
  classical
  have hinj' : Set.InjOn z (Finset.range n : Set ℕ) := by
    intro i hi j hj h
    exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  have h1 : ∑ i ∈ Finset.range n, (if (z i).im ≤ t then (1:ℝ) else 0) =
      ∑ ρ ∈ (Finset.range n).image z, (if ρ.im ≤ t then (1:ℝ) else 0) :=
    (Finset.sum_image (f := fun ρ : ℂ => if ρ.im ≤ t then (1:ℝ) else 0) hinj').symm
  rw [h1]
  refine le_trans (Finset.sum_le_sum ?_)
    ((summable_count t).sum_le_tsum ((Finset.range n).image z) ?_)
  · intro ρ hρ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
    have hzi := hz i (Finset.mem_range.mp hi)
    by_cases ht : (z i).im ≤ t
    · rw [if_pos ht, if_pos ⟨hzi.2, ht⟩]
      refine one_le_order_of_zero hzi.1 ?_
      intro h; rw [h] at hzi; simp at hzi
    · rw [if_neg ht, if_neg (fun h => ht h.2)]
  · intro ρ _
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

lemma count_mono : Monotone (fun t : ℝ => ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) := by
  intro s t hst
  refine (summable_count s).tsum_le_tsum (fun ρ => ?_) (summable_count t)
  by_cases hs : 0 < ρ.im ∧ ρ.im ≤ s
  · rw [if_pos hs, if_pos ⟨hs.1, hs.2.trans hst⟩]
  · rw [if_neg hs]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

/-- Bound for one term of the alternating series for `(1 - 2^(1-s)) ζ(s)`. -/
lemma eta_term_bound {s : ℂ} {δ R : ℝ} (hδ : 0 < δ) (hs : δ < s.re) (hR : ‖s‖ < R) (k : ℕ) :
    ‖((2*k+1 : ℕ) : ℂ)^(-s) - ((2*k+1+1 : ℕ) : ℂ)^(-s)‖ ≤ R * ((k:ℝ)+1)^(-(1+δ)) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have h' : s.re = 0 := by rw [neg_eq_zero.mp h]; simp
    linarith
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hderiv : ∀ x ∈ Set.Icc ((2*k+1:ℕ):ℝ) ((2*k+1+1:ℕ):ℝ),
      HasDerivWithinAt (fun y : ℝ => (y:ℂ)^(-s)) (-s * (x:ℂ)^(-s-1))
        (Set.Icc ((2*k+1:ℕ):ℝ) ((2*k+1+1:ℕ):ℝ)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have := hx.1
      push_cast at this
      linarith
    exact (hasDerivAt_ofReal_cpow_const hx0 hs0).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc ((2*k+1:ℕ):ℝ) ((2*k+1+1:ℕ):ℝ),
      ‖-s * (x:ℂ)^(-s-1)‖ ≤ R * ((k:ℝ)+1)^(-(1+δ)) := by
    intro x hx
    have hx1 : (k:ℝ)+1 ≤ x := by
      have := hx.1
      push_cast at this
      linarith
    have hxpos : 0 < x := by linarith
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : (-s - 1).re = -(1 + s.re) := by simp; ring
    rw [hre]
    have h1 : x^(-(1+s.re)) ≤ ((k:ℝ)+1)^(-(1+δ)) :=
      calc x^(-(1+s.re)) ≤ ((k:ℝ)+1)^(-(1+s.re)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hx1 (by linarith)
        _ ≤ ((k:ℝ)+1)^(-(1+δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact mul_le_mul hR.le h1 (Real.rpow_nonneg hxpos.le _) (by linarith [norm_nonneg s])
  have hle : ((2*k+1:ℕ):ℝ) ≤ ((2*k+1+1:ℕ):ℝ) := by push_cast; linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc _ _) (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
  have hone : ‖((2*k+1+1:ℕ):ℝ) - ((2*k+1:ℕ):ℝ)‖ = 1 := by push_cast; norm_num
  rw [hone, mul_one] at key
  rw [norm_sub_rev]
  simpa using key

/-- Zeta has no zero on the real segment `(0, 1)`: there
`(1 - 2^(1-s)) ζ(s) = ∑ ((2k+1)^(-s) - (2k+2)^(-s))` and the right side is positive. -/
lemma zeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta (σ : ℂ) ≠ 0 := by
  intro hzero
  have hUo : IsOpen ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hUc : Convex ℝ ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) :=
    (convex_halfSpace_re_gt _).inter (convex_ball _ _)
  have hsum : Summable (fun k : ℕ => 3 * ((k:ℝ)+1)^(-(1+σ/2))) := by
    have h := (Real.summable_nat_rpow (p := -(1+σ/2))).mpr (by linarith)
    have h' := ((summable_nat_add_iff 1).mpr h).mul_left 3
    refine h'.congr fun k => ?_
    push_cast
    rfl
  have hcd : ∀ k : ℕ, DifferentiableOn ℂ
      (fun s : ℂ => ((2*k+1 : ℕ) : ℂ)^(-s) - ((2*k+1+1 : ℕ) : ℂ)^(-s))
      ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) := by
    intro k
    have ha : ((2*k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hb : ((2*k+1+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine DifferentiableOn.sub ?_ ?_
    · exact fun s _ => (DifferentiableAt.const_cpow (by fun_prop) (Or.inl ha)).differentiableWithinAt
    · exact fun s _ => (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hb)).differentiableWithinAt
  have hbd : ∀ (k : ℕ) (s : ℂ), s ∈ ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) →
      ‖((2*k+1 : ℕ) : ℂ)^(-s) - ((2*k+1+1 : ℕ) : ℂ)^(-s)‖ ≤ 3 * ((k:ℝ)+1)^(-(1+σ/2)) :=
    fun k s hs => eta_term_bound (by linarith) hs.1 (by simpa using hs.2) k
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hsum hcd hUo hbd
  have hF : AnalyticOnNhd ℂ
      (fun s : ℂ => (s - 1) * ∑' k : ℕ, (((2*k+1 : ℕ) : ℂ)^(-s) - ((2*k+1+1 : ℕ) : ℂ)^(-s)))
      ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) :=
    (DifferentiableOn.mul (by fun_prop) hdiff).analyticOnNhd hUo
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (1 - (2:ℂ)^(1 - s)) * riemannZeta₁ s)
      ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    refine DifferentiableOn.mul ?_ differentiable_riemannZeta₁.differentiableOn
    exact fun s _ => (DifferentiableAt.const_sub
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by norm_num))) 1).differentiableWithinAt
  have h2U : (2:ℂ) ∈ ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) := by
    refine ⟨?_, ?_⟩
    · change σ/2 < (2:ℂ).re
      rw [Complex.re_ofNat]; linarith
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_ofNat]; norm_num
  have hσU : (σ:ℂ) ∈ ({s : ℂ | σ/2 < s.re} ∩ Metric.ball (0:ℂ) 3) := by
    refine ⟨?_, ?_⟩
    · change σ/2 < (σ:ℂ).re
      rw [Complex.ofReal_re]; linarith
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos h0]; linarith
  have hev : (fun s : ℂ => (s - 1) * ∑' k : ℕ,
        (((2*k+1 : ℕ) : ℂ)^(-s) - ((2*k+1+1 : ℕ) : ℂ)^(-s))) =ᶠ[nhds 2]
      (fun s : ℂ => (1 - (2:ℂ)^(1 - s)) * riemannZeta₁ s) := by
    have hmem : {s : ℂ | 1 < s.re} ∈ nhds (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with s hs
    have hs' : (1:ℝ) < s.re := hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs'; simp at hs'
    have hf : Summable (fun n : ℕ => ((n+1 : ℕ) : ℂ)^(-s)) := by
      have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs')
      refine h.congr fun n => ?_
      rw [Complex.cpow_neg, one_div]
    have hζ : riemannZeta s = ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^(-s) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
      refine tsum_congr fun n => ?_
      rw [Complex.cpow_neg, one_div]
      push_cast
      rfl
    have he : Summable (fun k : ℕ => ((2*k+1 : ℕ) : ℂ)^(-s)) :=
      hf.comp_injective (i := fun k : ℕ => 2*k) (fun a b h => by simpa using h)
    have ho : Summable (fun k : ℕ => ((2*k+1+1 : ℕ) : ℂ)^(-s)) :=
      hf.comp_injective (i := fun k : ℕ => 2*k+1) (fun a b h => by simpa using h)
    have hsplit := tsum_even_add_odd (f := fun n : ℕ => ((n+1 : ℕ) : ℂ)^(-s)) he ho
    have hodd : ∑' k : ℕ, ((2*k+1+1 : ℕ) : ℂ)^(-s) = (2:ℂ)^(-s) * riemannZeta s := by
      rw [hζ, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [show ((2*k+1+1 : ℕ) : ℂ) = ((2:ℕ):ℂ) * ((k+1 : ℕ) : ℂ) by push_cast; ring,
        Complex.natCast_mul_natCast_cpow]
      norm_num
    have htwo : (2:ℂ)^(1 - s) = 2 * (2:ℂ)^(-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    have hev' : ∑' k : ℕ, ((2*k+1 : ℕ) : ℂ)^(-s) =
        riemannZeta s - (2:ℂ)^(-s) * riemannZeta s := by
      rw [← hodd, hζ, ← hsplit]; ring
    rw [he.tsum_sub ho, hodd, hev', htwo, riemannZeta_eq_inv_sub_mul hs1]
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
    ring
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG hUc.isPreconnected h2U hev hσU
  simp only at heq
  have hσ1 : (σ:ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hz1 : riemannZeta₁ (σ:ℂ) = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hσ1] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (sub_ne_zero.mpr hσ1))
  rw [hz1, mul_zero] at heq
  have htsum : ∑' k : ℕ, (((2*k+1 : ℕ) : ℂ)^(-(σ:ℂ)) - ((2*k+1+1 : ℕ) : ℂ)^(-(σ:ℂ))) = 0 :=
    (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hσ1)
  have hreal : ∀ k : ℕ, (((2*k+1 : ℕ) : ℂ)^(-(σ:ℂ)) - ((2*k+1+1 : ℕ) : ℂ)^(-(σ:ℂ))) =
      (((((2*k+1 : ℕ) : ℝ)^(-σ) - ((2*k+1+1 : ℕ) : ℝ)^(-σ) : ℝ)) : ℂ) := by
    intro k
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hpos : ∀ k : ℕ, 0 < ((2*k+1 : ℕ) : ℝ)^(-σ) - ((2*k+1+1 : ℕ) : ℝ)^(-σ) := by
    intro k
    have : ((2*k+1+1 : ℕ) : ℝ)^(-σ) < ((2*k+1 : ℕ) : ℝ)^(-σ) :=
      Real.rpow_lt_rpow_of_neg (by exact_mod_cast Nat.succ_pos _)
        (by exact_mod_cast Nat.lt_succ_self _) (by linarith)
    linarith
  have hrs : Summable (fun k : ℕ => ((2*k+1 : ℕ) : ℝ)^(-σ) - ((2*k+1+1 : ℕ) : ℝ)^(-σ)) := by
    refine Summable.of_nonneg_of_le (fun k => (hpos k).le) (fun k => ?_) hsum
    have := hbd k (σ:ℂ) hσU
    rw [hreal k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k)] at this
    exact this
  have hlt := hrs.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)
  have hc : ((∑' k : ℕ, (((2*k+1 : ℕ) : ℝ)^(-σ) - ((2*k+1+1 : ℕ) : ℝ)^(-σ)) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_tsum, ← htsum]
    exact tsum_congr fun k => (hreal k).symm
  exact hlt.ne' (by exact_mod_cast hc)

/- Sign changes and the integral step of Turing's argument. -/

lemma sign_transfer {x r m : ℝ} (j : ℕ) (h1 : |x - r| ≤ m) (h2 : m < (-1:ℝ)^j * r) :
    0 < (-1:ℝ)^j * x := by
  have h3 := abs_le.mp h1
  rcases neg_one_pow_eq_or ℝ j with h | h
  · rw [h] at h2 ⊢; linarith [h3.1, h3.2]
  · rw [h] at h2 ⊢; linarith [h3.1, h3.2]

lemma exists_zero_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : f a * f b < 0) : ∃ c, a < c ∧ c < b ∧ f c = 0 := by
  rcases le_or_gt (f a) 0 with ha | ha
  · have hb : 0 < f b := pos_of_mul_neg_right h ha
    have ha' : f a < 0 := lt_of_le_of_ne ha (by rintro h0; simp [h0] at h)
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab.le hf.continuousOn ⟨ha', hb⟩
    exact ⟨c, hc.1, hc.2, hc0⟩
  · have hb : f b < 0 := neg_of_mul_neg_right h ha.le
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb, ha⟩
    exact ⟨c, hc.1, hc.2, hc0⟩

/-- A sequence that increases strictly at each step below `n` is strictly increasing up to `n`. -/
lemma lt_of_succ_lt {α : Type} [Preorder α] {u : ℕ → α} {n : ℕ} (h : ∀ i < n, u i < u (i+1))
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) : u i < u j := by
  induction j, hij using Nat.le_induction with
  | base => exact h i hj
  | succ k hk ih => exact (ih (by omega)).trans (h k hj)

lemma le_of_succ_lt {α : Type} [Preorder α] {u : ℕ → α} {n : ℕ} (h : ∀ i < n, u i < u (i+1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : u i ≤ u j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (lt_of_succ_lt h hlt hj).le

/-- At a positive rational height the denominator of the Riemann-Siegel correction term does not
vanish, because `π` is irrational. -/
lemma cos_ne_zero_of_rat (q : ℚ) (hq : 0 < q) :
    cos (2*π*(√((q:ℝ)/(2*π)) - ⌊√((q:ℝ)/(2*π))⌋₊)) ≠ 0 := by
  intro h
  have hπ : 0 < π := Real.pi_pos
  have h1 : 2*π*(√((q:ℝ)/(2*π)) - ⌊√((q:ℝ)/(2*π))⌋₊) =
      2*π*√((q:ℝ)/(2*π)) - (⌊√((q:ℝ)/(2*π))⌋₊ : ℝ) * (2*π) := by ring
  rw [h1, Real.cos_sub_nat_mul_two_pi, Real.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2 : √((q:ℝ)/(2*π)) = (2*(k:ℝ)+1)/4 := by
    have : 2*π*√((q:ℝ)/(2*π)) = π * ((2*(k:ℝ)+1)/2) := by rw [hk]; ring
    have h3 : 2*√((q:ℝ)/(2*π)) = (2*(k:ℝ)+1)/2 := by
      apply mul_left_cancel₀ hπ.ne'
      linarith
    linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h3 : (q:ℝ)/(2*π) = ((2*(k:ℝ)+1)/4)^2 := by
    rw [← h2, Real.sq_sqrt (by positivity)]
  have hodd : (2*(k:ℝ)+1) ≠ 0 := by
    intro h0
    have : (2*k+1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have h4 : π = ((8*q/(2*(k:ℚ)+1)^2 : ℚ) : ℝ) := by
    push_cast
    field_simp at h3 ⊢
    linarith
  exact irrational_pi.ne_rat _ h4

/-- Alternating signs at the points of an increasing sequence give a zero in each gap. -/
lemma alt_zeros {f : ℝ → ℝ} (hf : Continuous f) {σ : ℕ → ℝ} {n : ℕ}
    (hσ : ∀ i < n, σ i < σ (i+1)) (hs : ∀ i ≤ n, 0 < (-1:ℝ)^(i+1) * f (σ i)) :
    ∃ γ : ℕ → ℝ, ∀ i < n, σ i < γ i ∧ γ i < σ (i+1) ∧ f (γ i) = 0 := by
  have h : ∀ i, ∃ c, i < n → (σ i < c ∧ c < σ (i+1) ∧ f c = 0) := by
    intro i
    by_cases hi : i < n
    · have h1 := hs i hi.le
      have h2 := hs (i+1) hi
      have hprod : f (σ i) * f (σ (i+1)) < 0 := by
        have h3 := mul_pos h1 h2
        have h4 : ((-1:ℝ)^(i+1))^2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have e : (-1:ℝ)^(i+1) * f (σ i) * ((-1:ℝ)^(i+1+1) * f (σ (i+1))) =
            -(f (σ i) * f (σ (i+1))) := by
          rw [pow_succ (-1:ℝ) (i+1)]
          linear_combination (-(f (σ i) * f (σ (i+1)))) * h4
        linarith
      obtain ⟨c, hc⟩ := exists_zero_between hf (hσ i hi) hprod
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose γ hγ using h
  exact ⟨γ, hγ⟩

lemma integral_step_ge {A B a : ℝ} (h1 : A ≤ a) (h2 : a ≤ B) :
    B - a ≤ ∫ t in A..B, (if a ≤ t then (1:ℝ) else 0) := by
  have hmono : Monotone (fun t : ℝ => if a ≤ t then (1:ℝ) else 0) := by
    intro s t hst
    by_cases hs : a ≤ s
    · simp [hs, hs.trans hst]
    · simp only [hs, if_false]; split_ifs <;> norm_num
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun t : ℝ => if a ≤ t then (1:ℝ) else 0)
      MeasureTheory.volume x y := fun x y => hmono.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint A a) (hint a B)]
  have h3 : 0 ≤ ∫ t in A..a, (if a ≤ t then (1:ℝ) else 0) :=
    intervalIntegral.integral_nonneg h1 (fun t _ => by split_ifs <;> norm_num)
  have h4 : ∫ t in a..B, (if a ≤ t then (1:ℝ) else 0) = B - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le h2] at ht
      simp [ht.1]
  linarith

/-- If a monotone function `N` is at least `c` plus the number of marked points up to `t` on
`[A, B]`, its integral against a continuous comparison function is bounded below. -/
lemma turing_lower {N M : ℝ → ℝ} {A B c : ℝ} (hAB : A ≤ B) (hN : Monotone N)
    (hM : ContinuousOn M (Set.Icc A B)) (d : ℕ) (a : ℕ → ℝ)
    (ha : ∀ k < d, A ≤ a k ∧ a k ≤ B)
    (hstep : ∀ t ∈ Set.Icc A B,
      c + ∑ k ∈ Finset.range d, (if a k ≤ t then (1:ℝ) else 0) ≤ N t) :
    (B - A) * c + ∑ k ∈ Finset.range d, (B - a k) - ∫ t in A..B, M t ≤
      ∫ t in A..B, (N t - M t) := by
  have hMi : IntervalIntegrable M MeasureTheory.volume A B :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hAB])
  have hNi : IntervalIntegrable N MeasureTheory.volume A B := hN.intervalIntegrable
  rw [intervalIntegral.integral_sub hNi hMi]
  have hmono : ∀ k : ℕ, Monotone (fun t : ℝ => if a k ≤ t then (1:ℝ) else 0) := by
    intro k s t hst
    by_cases hs : a k ≤ s
    · simp [hs, hs.trans hst]
    · simp only [hs, if_false]; split_ifs <;> norm_num
  have hki : ∀ k ∈ Finset.range d, IntervalIntegrable
      (fun t : ℝ => if a k ≤ t then (1:ℝ) else 0) MeasureTheory.volume A B :=
    fun k _ => (hmono k).intervalIntegrable
  have hsi : IntervalIntegrable
      (fun t : ℝ => ∑ k ∈ Finset.range d, (if a k ≤ t then (1:ℝ) else 0))
      MeasureTheory.volume A B := by
    apply Monotone.intervalIntegrable
    intro x y hxy
    exact Finset.sum_le_sum fun k _ => hmono k hxy
  have hstepi : IntervalIntegrable
      (fun t : ℝ => c + ∑ k ∈ Finset.range d, (if a k ≤ t then (1:ℝ) else 0))
      MeasureTheory.volume A B := intervalIntegrable_const.add hsi
  have h1 := intervalIntegral.integral_mono_on hAB hstepi hNi hstep
  have h2 : (B - A) * c + ∑ k ∈ Finset.range d, (B - a k) ≤
      ∫ t in A..B, (c + ∑ k ∈ Finset.range d, (if a k ≤ t then (1:ℝ) else 0)) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hsi,
      intervalIntegral.integral_const, intervalIntegral.integral_finsetSum hki]
    simp only [smul_eq_mul]
    exact add_le_add le_rfl (Finset.sum_le_sum fun k hk =>
      integral_step_ge (ha k (Finset.mem_range.mp hk)).1 (ha k (Finset.mem_range.mp hk)).2)
  linarith

/-- Turing's method: the Riemann hypothesis up to height 15000000, with no zero up to height
14, from the Riemann-Siegel formula, Turing's bound, the sign data above height 200 (SIGN) and
the sign data below it. -/
lemma za_of_sign (h1 : ((∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
 ∀ i : ℕ, i ≤ 79 →
 0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re) ∧
 ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
 ρ.re = 1/2 ∧ 14 < |ρ.im|) →
 (∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting)))) (hRS12 : H2)
    (h3 : ((∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
 |∫ t in t₁..t₂,
 ((∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
 - ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1))| ≤ 3 + 1/5 * log t₂) ∧
 (∃ (m : ℕ) (τ : ℕ → ℚ), (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = 15000000 ∧
 τ m ≤ 15000040 ∧
 (∀ i : ℕ, i ≤ m →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(32672085+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))) ∧
 (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i))))
    (hSIGN : ∃ (K₀ K : ℕ) (τ : ℕ → ℚ), K₀ ≤ K ∧ (∀ i : ℕ, i < K → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
      τ K₀ = 15000000 ∧ τ K ≤ 15000040 ∧
      (∀ i : ℕ, i ≤ K →
        let t : ℝ := (τ i : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^i *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
        ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^i *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a))))) ∧
      3 + 1/5 * log 15000040 <
        40 * (80 + (K₀:ℝ)) + ∑ i ∈ Finset.Icc (K₀+1) K, ((15000040:ℝ) - (τ i : ℝ))
          - ∫ t in (15000000:ℝ)..15000040, ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1)) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
    ρ.re = 1/2 ∧ 14 < |ρ.im| := by
  have hLOW := h1.1
  have hTU := h3.1
  obtain ⟨hRS, hRS2⟩ := hRS12
  obtain ⟨K₀, K, τ, hK, hτ, hτ0, hτA, hτK, hsign, hturing⟩ := hSIGN
  obtain ⟨τ', hτ', hτ'0, hτ'79, hlow⟩ := hLOW
  -- signs of the completed zeta function at the points of SIGN, through RS
  have hS : ∀ j ≤ K, 0 < (-1:ℝ)^j * (completedRiemannZeta (1/2 + ((τ j : ℚ) : ℝ)*Complex.I)).re := by
    intro j hj
    have h200q : (200:ℚ) ≤ τ j := by
      have : τ 0 ≤ τ j := le_of_succ_lt hτ (Nat.zero_le j) hj
      rwa [hτ0] at this
    have h200 : (200:ℝ) ≤ ((τ j : ℚ) : ℝ) := by exact_mod_cast h200q
    have hcos := cos_ne_zero_of_rat (τ j) (by linarith)
    have hG : 0 < ‖Complex.Gammaℝ (1/2 + ((τ j : ℚ) : ℝ)*Complex.I)‖ :=
      norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
    rcases hsign j hj with hlt | ⟨h1000, hlt⟩
    · have h2 := mul_pos (sign_transfer j (hRS ((τ j : ℚ) : ℝ) h200 hcos) hlt) hG
      rwa [mul_assoc, div_mul_cancel₀ _ hG.ne'] at h2
    · have h2 := mul_pos (sign_transfer j (hRS2 ((τ j : ℚ) : ℝ) h1000 hcos) hlt) hG
      rwa [mul_assoc, div_mul_cancel₀ _ hG.ne'] at h2
  -- one sequence of sample points from 14 to the end of the window
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → ℝ, σ = fun i : ℕ => if i < 79 then ((τ' i : ℚ) : ℝ)
      else ((τ (i - 79) : ℚ) : ℝ) := ⟨_, rfl⟩
  have hσlo : ∀ i < 79, σ i = ((τ' i : ℚ) : ℝ) := by
    intro i hi; rw [hσdef]; simp only [hi, if_true]
  have hσhi : ∀ i, 79 ≤ i → σ i = ((τ (i - 79) : ℚ) : ℝ) := by
    intro i hi; rw [hσdef]; simp only [show ¬ i < 79 by omega, if_false]
  have hσstep : ∀ i < 79 + K, σ i < σ (i+1) := by
    intro i hi
    by_cases hi' : i + 1 < 79
    · rw [hσlo i (by omega), hσlo (i+1) hi']
      exact_mod_cast hτ' (Nat.lt_succ_self i)
    · by_cases hi2 : i < 79
      · have hi3 : i + 1 = 79 := by omega
        rw [hσlo i hi2, hσhi (i+1) (by omega), hi3, Nat.sub_self]
        have h1 : τ' i < τ' 79 := hτ' hi2
        rw [hτ'79, ← hτ0] at h1
        exact_mod_cast h1
      · rw [hσhi i (by omega), hσhi (i+1) (by omega),
          show i + 1 - 79 = (i - 79) + 1 by omega]
        exact_mod_cast hτ (i - 79) (by omega)
  have hσle : ∀ {i j : ℕ}, i ≤ j → j ≤ 79 + K → σ i ≤ σ j :=
    fun hij hj => le_of_succ_lt hσstep hij hj
  have hσsign : ∀ i ≤ 79 + K, 0 < (-1:ℝ)^(i+1) *
      (completedRiemannZeta (1/2 + (σ i : ℝ)*Complex.I)).re := by
    intro i hi
    by_cases hi' : i < 79
    · rw [hσlo i hi']
      exact hlow i hi'.le
    · rw [hσhi i (by omega)]
      have h1 := hS (i - 79) (by omega)
      have h2 : (-1:ℝ)^(i+1) = (-1:ℝ)^(i - 79) := by
        have : i + 1 = (i - 79) + 2 * 40 := by omega
        rw [this, pow_add, pow_mul]; norm_num
      rwa [h2]
  obtain ⟨γ, hγ⟩ := alt_zeros continuous_re_xi hσstep hσsign
  have hσ0 : σ 0 = 14 := by
    rw [hσlo 0 (by norm_num), hτ'0]; norm_num
  have hσm : σ (79 + K₀) = 15000000 := by
    rw [hσhi _ (by omega), Nat.add_sub_cancel_left, hτA]; norm_num
  have hσw : ∀ k : ℕ, σ (79 + K₀ + k + 1) = ((τ (K₀ + 1 + k) : ℚ) : ℝ) := by
    intro k
    rw [hσhi _ (by omega), show 79 + K₀ + k + 1 - 79 = K₀ + 1 + k by omega]
  have hγ14 : ∀ i < 79 + K, 14 < γ i := by
    intro i hi
    have h1 := (hγ i hi).1
    have h2 := hσle (Nat.zero_le i) hi.le
    rw [hσ0] at h2
    exact lt_of_le_of_lt h2 h1
  have hγmono : ∀ i < 79 + K, ∀ j < 79 + K, i < j → γ i < γ j := by
    intro i hi j hj hij
    have h1 := (hγ i hi).2.1
    have h2 := (hγ j hj).1
    have h3 := hσle (show i + 1 ≤ j from hij) hj.le
    exact (lt_of_lt_of_le h1 h3).trans h2
  have hzero : ∀ i < 79 + K, riemannZeta (1/2 + (γ i : ℂ) * Complex.I) = 0 :=
    fun i hi => zeta_zero_of_re_xi (hγ i hi).2.2
  -- Turing's argument: every zero with ordinate in (0, A] is one of the first 79 + K₀
  have hclaim : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → ρ.im ≤ 15000000 →
      ∃ i < 79 + K₀, ρ = 1/2 + (γ i : ℂ) * Complex.I := by
    intro ρ hρz hρ0 hρA
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hwdef⟩ : ∃ w : ℕ → ℂ, w = fun i : ℕ => if i < 79 + K then
        (1/2 + (γ i : ℂ) * Complex.I) else ρ := ⟨_, rfl⟩
    have hw1 : ∀ i < 79 + K, w i = 1/2 + (γ i : ℂ) * Complex.I := by
      intro i hi; rw [hwdef]; simp only [hi, if_true]
    have hw2 : w (79 + K) = ρ := by
      rw [hwdef]; simp only [lt_irrefl, if_false]
    have hwim : ∀ i < 79 + K, (w i).im = γ i := by
      intro i hi
      rw [hw1 i hi]; simp
    have hwz : ∀ i < 79 + K + 1, riemannZeta (w i) = 0 ∧ 0 < (w i).im := by
      intro i hi
      by_cases hi' : i < 79 + K
      · refine ⟨?_, ?_⟩
        · rw [hw1 i hi']; exact hzero i hi'
        · rw [hwim i hi']; linarith [hγ14 i hi']
      · have : i = 79 + K := by omega
        rw [this, hw2]; exact ⟨hρz, hρ0⟩
    have hne : ∀ i < 79 + K, w i ≠ ρ := by
      intro i hi h
      by_cases hi' : i < 79 + K₀
      · exact hcon i hi' (by rw [← h, hw1 i hi])
      · have h1 := (hγ i hi).1
        have h2 := hσle (show 79 + K₀ ≤ i by omega) hi.le
        rw [hσm] at h2
        have h3 : ρ.im = γ i := by rw [← h, hwim i hi]
        linarith
    have hinj : ∀ i < 79 + K + 1, ∀ j < 79 + K + 1, w i = w j → i = j := by
      intro i hi j hj h
      by_cases hi' : i < 79 + K
      · by_cases hj' : j < 79 + K
        · have h1 : γ i = γ j := by rw [← hwim i hi', ← hwim j hj', h]
          rcases lt_trichotomy i j with hlt | heq | hgt
          · exact absurd h1 (hγmono i hi' j hj' hlt).ne
          · exact heq
          · exact absurd h1 (hγmono j hj' i hi' hgt).ne'
        · have : j = 79 + K := by omega
          rw [this, hw2] at h
          exact absurd h (hne i hi')
      · have hi2 : i = 79 + K := by omega
        by_cases hj' : j < 79 + K
        · rw [hi2, hw2] at h
          exact absurd h.symm (hne j hj')
        · omega
    have hstep : ∀ t ∈ Set.Icc (15000000:ℝ) 15000040,
        (80 + (K₀:ℝ)) + ∑ k ∈ Finset.range (K - K₀),
          (if ((τ (K₀ + 1 + k) : ℚ) : ℝ) ≤ t then (1:ℝ) else 0) ≤
        ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0 := by
      intro t ht
      refine le_trans ?_ (count_le (79 + K + 1) w hwz hinj t)
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (show 79 + K₀ ≤ 79 + K by omega),
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_left]
      have p1 : ∑ i ∈ Finset.range (79 + K₀), (if (w i).im ≤ t then (1:ℝ) else 0) =
          79 + (K₀:ℝ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
        · simp
        · intro i hi
          have hi' : i < 79 + K₀ := Finset.mem_range.mp hi
          have hi'' : i < 79 + K := by omega
          have h1 := (hγ i hi'').2.1
          have h2 := hσle (show i + 1 ≤ 79 + K₀ from hi') (by omega)
          rw [hσm] at h2
          rw [hwim i hi'', if_pos (by linarith [ht.1])]
      have p2 : ∑ k ∈ Finset.range (K - K₀),
          (if ((τ (K₀ + 1 + k) : ℚ) : ℝ) ≤ t then (1:ℝ) else 0) ≤
          ∑ k ∈ Finset.range (K - K₀), (if (w (79 + K₀ + k)).im ≤ t then (1:ℝ) else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : 79 + K₀ + k < 79 + K := by have := Finset.mem_range.mp hk; omega
        have h1 := (hγ _ hk').2.1
        rw [hσw k] at h1
        rw [hwim _ hk']
        by_cases hle : ((τ (K₀ + 1 + k) : ℚ) : ℝ) ≤ t
        · rw [if_pos hle, if_pos (by linarith)]
        · rw [if_neg hle]; split_ifs <;> norm_num
      have p3 : (if (w (79 + K)).im ≤ t then (1:ℝ) else 0) = 1 := by
        rw [hw2, if_pos (by linarith [ht.1])]
      rw [p1, p3]
      linarith
    have hM : ContinuousOn (fun t : ℝ => (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1)
        (Set.Icc (15000000:ℝ) 15000040) := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hπ : 0 < π := Real.pi_pos
      apply ContinuousAt.continuousWithinAt
      have h1 : ContinuousAt (fun t : ℝ => log (t/(2*π))) t :=
        (Real.continuousAt_log (by positivity)).comp (by fun_prop)
      have h2 : ContinuousAt (fun t : ℝ => 1/(48*t)) t :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      fun_prop
    have ha : ∀ k < K - K₀, (15000000:ℝ) ≤ ((τ (K₀ + 1 + k) : ℚ) : ℝ) ∧
        ((τ (K₀ + 1 + k) : ℚ) : ℝ) ≤ 15000040 := by
      intro k hk
      have h1 : τ K₀ ≤ τ (K₀ + 1 + k) := le_of_succ_lt hτ (by omega) (by omega)
      have h2 : τ (K₀ + 1 + k) ≤ τ K := le_of_succ_lt hτ (by omega) (by omega)
      rw [hτA] at h1
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.trans hτK⟩
    have hlow := turing_lower (c := 80 + (K₀:ℝ)) (by norm_num) count_mono hM (K - K₀)
      (fun k => ((τ (K₀ + 1 + k) : ℚ) : ℝ)) ha hstep
    have hup := (abs_le.mp (hTU 15000000 15000040 (by norm_num) (by norm_num))).2
    have hsum : ∑ i ∈ Finset.Icc (K₀+1) K, ((15000040:ℝ) - (τ i : ℝ)) =
        ∑ k ∈ Finset.range (K - K₀), ((15000040:ℝ) - ((τ (K₀ + 1 + k) : ℚ) : ℝ)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_add_right]
    rw [hsum] at hturing
    have e : ((15000040:ℝ) - 15000000) = 40 := by norm_num
    rw [e] at hlow
    linarith
  -- the three cases for the sign of the imaginary part
  intro ρ hz hre0 hre1 him
  rcases lt_trichotomy ρ.im 0 with hneg | h0 | hpos
  · have hz' : riemannZeta ((starRingEnd ℂ) ρ) = 0 := by rw [riemannZeta_conj, hz, map_zero]
    have him' : ((starRingEnd ℂ) ρ).im = -ρ.im := Complex.conj_im ρ
    rw [abs_of_neg hneg] at him ⊢
    obtain ⟨i, hi, h⟩ := hclaim _ hz' (by rw [him']; linarith) (by rw [him']; exact him)
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_re] at h1
    rw [him'] at h2
    have h3 := hγ14 i (by omega)
    refine ⟨?_, ?_⟩
    · rw [h1]; simp
    · rw [h2]; simpa using h3
  · exfalso
    have hρ : ρ = ((ρ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [hρ] at hz
    exact zeta_ne_zero_of_real hre0 hre1 hz
  · rw [abs_of_pos hpos] at him ⊢
    obtain ⟨i, hi, h⟩ := hclaim ρ hz hpos him
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    have h3 := hγ14 i (by omega)
    refine ⟨?_, ?_⟩
    · rw [h1]; simp
    · rw [h2]; simpa using h3

/-- Two sequences that agree at a junction, joined. -/
lemma glue (τ₁ τ₂ : ℕ → ℚ) (n : ℕ) (h : τ₁ n = τ₂ 0) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i ≤ n → τ i = τ₁ i) ∧ (∀ j : ℕ, τ (n + j) = τ₂ j) := by
  refine ⟨fun i => if i ≤ n then τ₁ i else τ₂ (i - n), ?_, ?_⟩
  · intro i hi
    simp only [hi, if_true]
  · intro j
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.add_zero, le_refl, if_true, h]
    · simp only [show ¬ (n + j ≤ n) by omega, if_false, Nat.add_sub_cancel_left]

/-- Concatenation of two half-open blocks; the second starts where the first ends and its index
continues the index of the first. -/
lemma blk_concat {P : ℚ → ℕ → Prop} {a b c : ℚ} {s n m : ℕ}
    (h1 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n = b ∧
      ∀ i : ℕ, i < n → P (τ i) (s+i))
    (h2 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = b ∧ τ m = c ∧
      ∀ i : ℕ, i < m → P (τ i) (s+n+i)) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n+m → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ (n+m) = c ∧
      ∀ i : ℕ, i < n+m → P (τ i) (s+i) := by
  obtain ⟨τ₁, hm1, h1a, h1b, hp1⟩ := h1
  obtain ⟨τ₂, hm2, h2b, h2c, hp2⟩ := h2
  obtain ⟨τ, hl, hr⟩ := glue τ₁ τ₂ n (h1b.trans h2b.symm)
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hin : i < n
    · rw [hl i hin.le, hl (i+1) hin]
      exact hm1 i hin
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hin)
      rw [Nat.add_assoc, hr j, hr (j+1)]
      exact hm2 j (by omega)
  · rw [hl 0 (Nat.zero_le n)]; exact h1a
  · rw [hr m]; exact h2c
  · intro i hi
    by_cases hin : i < n
    · rw [hl i hin.le]
      exact hp1 i hin
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hin)
      rw [hr j, ← Nat.add_assoc]
      exact hp2 j (by omega)

/-- The trapezoid rule overestimates the integral of a convex function. -/
lemma integral_le_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hc : ContinuousOn f (Set.Icc a b)) :
    ∫ t in a..b, f t ≤ (b - a) * (f a + f b) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hchord : ∀ t ∈ Set.Icc a b, f t ≤ f a + (f b - f a) / (b - a) * (t - a) := by
    intro t ht
    have h := hf.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
      (show 0 ≤ (b - t)/(b - a) from div_nonneg (by linarith [ht.2]) hba.le)
      (show 0 ≤ (t - a)/(b - a) from div_nonneg (by linarith [ht.1]) hba.le)
      (by field_simp; ring)
    have e : ((b - t)/(b - a)) • a + ((t - a)/(b - a)) • b = t := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e] at h
    simp only [smul_eq_mul] at h
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have hF : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => f a * t + (f b - f a) / (b - a) * (t*t/2 - a*t))
        (f a + (f b - f a) / (b - a) * (x - a)) x := by
    intro x _
    have h0 : HasDerivAt (fun t : ℝ => f a * t + (f b - f a) / (b - a) * (t*t/2 - a*t))
        (f a * 1 + (f b - f a) / (b - a) * ((1 * x + x * 1)/2 - a * 1)) x :=
      ((hasDerivAt_id' x).const_mul (f a)).add
        (((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).sub
          ((hasDerivAt_id' x).const_mul a)).const_mul ((f b - f a) / (b - a)))
    exact h0.congr_deriv (by ring)
  have hci : IntervalIntegrable (fun t : ℝ => f a + (f b - f a) / (b - a) * (t - a))
      MeasureTheory.volume a b := Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : ∫ t in a..b, f t ≤ ∫ t in a..b, (f a + (f b - f a) / (b - a) * (t - a)) :=
    intervalIntegral.integral_mono_on hab.le
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab.le])) hci hchord
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- The smooth zero count is convex on the positive axis. -/
lemma smooth_convex : ConvexOn ℝ (Set.Ioi (0:ℝ))
    (fun t : ℝ => (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1) := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun t : ℝ => t * log t) :=
    Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have h2 : ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun t : ℝ => t ^ (-1:ℤ)) := convexOn_zpow (-1)
  have h3 : ConvexOn ℝ (Set.Ioi (0:ℝ))
      (fun t : ℝ => (-(log (2*π) + 1)/(2*π)) * t + (1 - 1/8)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination (-(1 - 1/8 : ℝ)) * hab
  have h4 := ((h1.smul (show (0:ℝ) ≤ 1/(2*π) by positivity)).add
    (h2.smul (show (0:ℝ) ≤ 1/(48*π) by positivity))).add h3
  refine h4.congr ?_
  intro t ht
  have ht0 : (0:ℝ) < t := ht
  simp only [Pi.add_apply, smul_eq_mul, zpow_neg, zpow_one]
  rw [Real.log_div ht0.ne' (by positivity)]
  field_simp
  ring

lemma smooth_continuousOn : ContinuousOn
    (fun t : ℝ => (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1) (Set.Ioi (0:ℝ)) := by
  intro t ht
  have ht0 : (0:ℝ) < t := ht
  have hπ : 0 < π := Real.pi_pos
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun t : ℝ => log (t/(2*π))) t :=
    (Real.continuousAt_log (by positivity)).comp (by fun_prop)
  have h2 : ContinuousAt (fun t : ℝ => 1/(48*t)) t :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  fun_prop

lemma log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ log (1 - x) ∧
    log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0] at h
  have h' := abs_le.mp h
  constructor <;> linarith [h'.1, h'.2]

lemma log_A_le : log 15000000 ≤ 16523560767/1000000000 := by
  have h1 : (15000000:ℝ) = 2^24 * (1 - 27769/262144) := by norm_num
  have h2 := (log_one_sub_bounds (x := 27769/262144) (by norm_num) (by norm_num) 8).2
  have h3 := Real.log_two_lt_d9
  rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num [Finset.sum_range_succ] at h2 h3 ⊢
  linarith

lemma log_B_le : log 15000040 ≤ 8261781717/500000000 := by
  have h1 : (15000040:ℝ) = 2^24 * (1 - 222147/2097152) := by norm_num
  have h2 := (log_one_sub_bounds (x := 222147/2097152) (by norm_num) (by norm_num) 8).2
  have h3 := Real.log_two_lt_d9
  rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num [Finset.sum_range_succ] at h2 h3 ⊢
  linarith

lemma pi_ge : (314159265/100000000:ℝ) ≤ π := by
  have h := Real.pi_gt_d20
  norm_num at h ⊢
  linarith

lemma log_pi_ge : 1144729881/1000000000 ≤ log π := by
  have h1 : log (314159265/100000000) ≤ log π := Real.log_le_log (by norm_num) pi_ge
  have h2 : (314159265/100000000:ℝ) = 2^2 * (1 - 17168147/80000000) := by norm_num
  have h3 := (log_one_sub_bounds (x := 17168147/80000000) (by norm_num) (by norm_num) 12).1
  have h4 := Real.log_two_gt_d9
  rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h1
  norm_num [Finset.sum_range_succ] at h3 h4 h1 ⊢
  linarith

/-- SMOOTH: the trapezoid value of the smooth zero count on the window, against the located
count. The logarithms are bounded through `log 2` and the series of `log (1 - x)`. -/
lemma smooth : 3 + 1/5 * log 15000040 +
      20 * (((15000000/2*log (15000000/(2*π)) - 15000000/2 - π/8 + 1/(48*15000000))/π + 1) +
            ((15000040/2*log (15000040/(2*π)) - 15000040/2 - π/8 + 1/(48*15000040))/π + 1))
      < 40 * (80 + 32672085) + 1852 := by
  have hπ := pi_ge
  have hπpos : 0 < π := Real.pi_pos
  have hA := log_A_le
  have hB := log_B_le
  have hP := log_pi_ge
  have h2 := Real.log_two_gt_d9
  have hlA : log (15000000/(2*π)) ≤ 146856837057/10000000000 := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hπpos.ne']
    norm_num at h2 ⊢
    linarith
  have hlB : log (15000040/(2*π)) ≤ 146856863727/10000000000 := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hπpos.ne']
    norm_num at h2 ⊢
    linarith
  have hnA : 15000000/2*log (15000000/(2*π)) - 15000000/2 - π/8 + 1/(48*15000000) ≤
      (1026426275/10) := by
    norm_num at hπ ⊢
    linarith
  have hnB : 15000040/2*log (15000040/(2*π)) - 15000040/2 - π/8 + 1/(48*15000040) ≤
      (1026429212/10) := by
    norm_num at hπ ⊢
    linarith
  have hdA : (15000000/2*log (15000000/(2*π)) - 15000000/2 - π/8 + 1/(48*15000000))/π ≤
      (1026426275/10)/(314159265/100000000) :=
    div_le_div₀ (by norm_num) hnA (by norm_num) hπ
  have hdB : (15000040/2*log (15000040/(2*π)) - 15000040/2 - π/8 + 1/(48*15000040))/π ≤
      (1026429212/10)/(314159265/100000000) :=
    div_le_div₀ (by norm_num) hnB (by norm_num) hπ
  norm_num at hdA hdB hB ⊢
  linarith

/-- SIGN from BULK, TAIL and SMOOTH: the two sequences are joined at 15000000, and the
integral of the smooth count over the window is bounded by its trapezoid value. -/
lemma sign_of_bulk (h3 : ((∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
 |∫ t in t₁..t₂,
 ((∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
 - ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1))| ≤ 3 + 1/5 * log t₂) ∧
 (∃ (m : ℕ) (τ : ℕ → ℚ), (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = 15000000 ∧
 τ m ≤ 15000040 ∧
 (∀ i : ℕ, i ≤ m →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(32672085+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))) ∧
 (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i))))
    (hB : (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 32672085 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 32672085 = 15000000 ∧
 ∀ i : ℕ, i < 32672085 →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
 ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
 / (96*π^2*a)))))) :
    ∃ (K₀ K : ℕ) (τ : ℕ → ℚ), K₀ ≤ K ∧ (∀ i : ℕ, i < K → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
      τ K₀ = 15000000 ∧ τ K ≤ 15000040 ∧
      (∀ i : ℕ, i ≤ K →
        let t : ℝ := (τ i : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^i *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
        ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^i *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a))))) ∧
      3 + 1/5 * log 15000040 <
        40 * (80 + (K₀:ℝ)) + ∑ i ∈ Finset.Icc (K₀+1) K, ((15000040:ℝ) - (τ i : ℝ))
          - ∫ t in (15000000:ℝ)..15000040, ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1) := by
  have hT := h3.2
  have hS := smooth
  obtain ⟨τ₁, hm1, h1a, h1b, hp1⟩ := hB
  obtain ⟨m, τ₂, hm2, h2a, h2b, hp2, hW⟩ := hT
  obtain ⟨τ, hl, hr⟩ := glue τ₁ τ₂ 32672085 (h1b.trans h2a.symm)
  refine ⟨32672085, 32672085 + m, τ, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hin : i < 32672085
    · rw [hl i hin.le, hl (i+1) hin]
      exact hm1 i hin
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hin)
      rw [Nat.add_assoc, hr j, hr (j+1)]
      exact hm2 j (by omega)
  · rw [hl 0 (Nat.zero_le _)]; exact h1a
  · rw [hl _ le_rfl]; exact h1b
  · rw [hr m]; exact h2b
  · intro i hi
    by_cases hin : i < 32672085
    · rw [hl i hin.le]
      have := hp1 i hin
      rwa [Nat.zero_add] at this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hin)
      rw [hr j]
      exact Or.inl (hp2 j (by omega))
  · have hsum : ∑ i ∈ Finset.Icc (32672085+1) (32672085+m), ((15000040:ℝ) - (τ i : ℝ)) =
        ∑ i ∈ Finset.Icc 1 m, ((15000040:ℝ) - (τ₂ i : ℝ)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show 32672085 + m + 1 - (32672085 + 1) = m + 1 - 1 by omega]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_assoc, hr (1 + k)]
    have hW' : (1852:ℝ) ≤ ∑ i ∈ Finset.Icc 1 m, ((15000040:ℝ) - (τ₂ i : ℝ)) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hW
      push_cast at h
      exact h
    have hsub : Set.Icc (15000000:ℝ) 15000040 ⊆ Set.Ioi 0 := fun t ht =>
      lt_of_lt_of_le (by norm_num) ht.1
    have htrap := integral_le_trapezoid (by norm_num)
      (smooth_convex.subset hsub (convex_Icc _ _)) (smooth_continuousOn.mono hsub)
    obtain ⟨MA, hMA⟩ : ∃ x : ℝ, x = (15000000/2*log (15000000/(2*π)) - 15000000/2 - π/8
      + 1/(48*15000000))/π + 1 := ⟨_, rfl⟩
    obtain ⟨MB, hMB⟩ : ∃ x : ℝ, x = (15000040/2*log (15000040/(2*π)) - 15000040/2 - π/8
      + 1/(48*15000040))/π + 1 := ⟨_, rfl⟩
    have hS' : 3 + 1/5 * log 15000040 + 20 * (MA + MB) < 40 * (80 + 32672085) + 1852 := by
      rw [hMA, hMB]; exact hS
    have htrap' : ∫ t in (15000000:ℝ)..15000040,
        ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1) ≤
        (15000040 - 15000000) * (MA + MB) / 2 := by
      rw [hMA, hMB]; exact htrap
    rw [hsum]
    have e : ((32672085:ℕ):ℝ) = 32672085 := by norm_num
    rw [e]
    linarith

/- Lemmas for the files below `H4`: concatenation of blocks of sample points. -/

/-- A punctured block stays one when its list grows. -/
lemma pblk_weaken {Q : ℚ → ℕ → Prop} {L L' : List (ℚ × ℕ)} (hL : ∀ x ∈ L, x ∈ L')
    {a b : ℚ} {s n : ℕ}
    (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n = b ∧
      ∀ i : ℕ, i < n → Q (τ i) (s+i) ∨ (τ i, (s+i) % 2) ∈ L) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n = b ∧
      ∀ i : ℕ, i < n → Q (τ i) (s+i) ∨ (τ i, (s+i) % 2) ∈ L' := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := h
  exact ⟨τ, h1, h2, h3, fun i hi => (h4 i hi).imp_right (hL _)⟩

/-- Concatenation of two punctured blocks; the lists are concatenated. -/
lemma pblk_concat {Q : ℚ → ℕ → Prop} {L₁ L₂ : List (ℚ × ℕ)} {a b c : ℚ} {s n m : ℕ}
    (h1 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n = b ∧
      ∀ i : ℕ, i < n → Q (τ i) (s+i) ∨ (τ i, (s+i) % 2) ∈ L₁)
    (h2 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = b ∧ τ m = c ∧
      ∀ i : ℕ, i < m → Q (τ i) (s+n+i) ∨ (τ i, (s+n+i) % 2) ∈ L₂) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n+m → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ (n+m) = c ∧
      ∀ i : ℕ, i < n+m → Q (τ i) (s+i) ∨ (τ i, (s+i) % 2) ∈ L₁ ++ L₂ :=
  blk_concat (P := fun q j => Q q j ∨ (q, j % 2) ∈ L₁ ++ L₂)
    (pblk_weaken (fun _ hx => List.mem_append_left _ hx) h1)
    (pblk_weaken (fun _ hx => List.mem_append_right _ hx) h2)

/-- `pblk_concat` for the condition of the first Riemann-Siegel approximant. -/
lemma prs_concat {L₁ L₂ : List (ℚ × ℕ)} {a b c : ℚ} {s n m : ℕ}
    (h1 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ n = b ∧
      ∀ i : ℕ, i < n →
        (let t : ℝ := (τ i : ℝ)
         let a : ℝ := √(t/(2*π))
         let p : ℝ := a - ⌊a⌋₊
         5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
        ∨ (τ i, (s+i) % 2) ∈ L₁)
    (h2 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = b ∧
      τ m = c ∧
      ∀ i : ℕ, i < m →
        (let t : ℝ := (τ i : ℝ)
         let a : ℝ := √(t/(2*π))
         let p : ℝ := a - ⌊a⌋₊
         5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+n+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
        ∨ (τ i, (s+n+i) % 2) ∈ L₂) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n+m → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ (n+m) = c ∧
      ∀ i : ℕ, i < n+m →
        (let t : ℝ := (τ i : ℝ)
         let a : ℝ := √(t/(2*π))
         let p : ℝ := a - ⌊a⌋₊
         5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
        ∨ (τ i, (s+i) % 2) ∈ (L₁ ++ L₂) :=
  pblk_concat (Q := fun q j =>
   (let t : ℝ := (q : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^j *
         (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
             cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
          + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))) h1 h2

/-- `blk_concat` for the condition of SIGN. -/
lemma srs_concat {a b c : ℚ} {s n m : ℕ}
    (h1 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ n = b ∧
      ∀ i : ℕ, i < n →
        let t : ℝ := (τ i : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
        ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a)))))
    (h2 : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = b ∧
      τ m = c ∧
      ∀ i : ℕ, i < m →
        let t : ℝ := (τ i : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+n+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
        ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(s+n+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a))))) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n+m → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ (n+m) = c ∧
      ∀ i : ℕ, i < n+m →
        let t : ℝ := (τ i : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
        ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a)))) :=
  blk_concat (P := fun q j =>
   let t : ℝ := (q : ℝ)
       let a : ℝ := √(t/(2*π))
       let p : ℝ := a - ⌊a⌋₊
       5 * t^(-(3/4:ℝ)) < (-1:ℝ)^j *
         (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
             cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
          + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
       ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^j *
         (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
             cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
          + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
              - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                  / (96*π^2*a))))) h1 h2

/-- A punctured block with the empty list is a block with the condition of SIGN. -/
lemma s_of_p_nil {a b : ℚ} {s n : ℕ}
    (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ n = b ∧
      ∀ i : ℕ, i < n →
        (let t : ℝ := (τ i : ℝ)
         let a : ℝ := √(t/(2*π))
         let p : ℝ := a - ⌊a⌋₊
         5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
        ∨ (τ i, (s+i) % 2) ∈ ([] : List (ℚ × ℕ))) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ n = b ∧
      ∀ i : ℕ, i < n →
        let t : ℝ := (τ i : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
        ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a)))) := by
  obtain ⟨τ, hm, h0, hn, hc⟩ := h
  refine ⟨τ, hm, h0, hn, fun i hi => ?_⟩
  rcases hc i hi with h | h
  · exact Or.inl h
  · exact absurd h (by simp)

/-- A punctured block and the second-order condition at the points of its list give a block with
the condition of SIGN. -/
lemma exc_convert {L : List (ℚ × ℕ)} {a b : ℚ} {s n : ℕ}
    (hE : ∀ x ∈ L,
      let t : ℝ := ((x.1 : ℚ) : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^x.2 *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a))))
    (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ n = b ∧
      ∀ i : ℕ, i < n →
        (let t : ℝ := (τ i : ℝ)
         let a : ℝ := √(t/(2*π))
         let p : ℝ := a - ⌊a⌋₊
         5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
        ∨ (τ i, (s+i) % 2) ∈ L) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
      τ n = b ∧
      ∀ i : ℕ, i < n →
        let t : ℝ := (τ i : ℝ)
        let a : ℝ := √(t/(2*π))
        let p : ℝ := a - ⌊a⌋₊
        5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
        ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(s+i) *
          (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
                   / (96*π^2*a)))) := by
  obtain ⟨τ, hm, h0, hn, hc⟩ := h
  refine ⟨τ, hm, h0, hn, fun i hi => ?_⟩
  rcases hc i hi with h | h
  · exact Or.inl h
  · right
    obtain ⟨h5, h6⟩ := hE _ h
    refine ⟨h5, ?_⟩
    rwa [← neg_one_pow_eq_pow_mod_two] at h6

/- The closed form of the third derivative in the second-order approximant, where the cosine in
its denominator does not vanish (`Psi3.iteratedDeriv_three_Psi`, `…_poly`), and a bound for it. -/

namespace Psi3

open Real

lemma iteratedDeriv_three {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

/- ### Differentiation steps for abstract functions -/

lemma hasDerivAt_div_pow {A c : ℝ → ℝ} {A' c' q : ℝ} (m : ℕ) (hA : HasDerivAt A A' q)
    (hc : HasDerivAt c c' q) (h0 : c q ≠ 0) :
    HasDerivAt (fun x => A x / c x ^ (m+1)) ((A' * c q - (m+1) * c' * A q) / c q ^ (m+2)) q := by
  have h := hA.fun_div (hc.fun_pow (m+1)) (pow_ne_zero _ h0)
  refine h.congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

lemma step0 {u v c s w : ℝ → ℝ} {q : ℝ}
    (hu : HasDerivAt u (-(2*π*w q) * v q) q) (hc : HasDerivAt c (-(2*π) * s q) q) (h0 : c q ≠ 0) :
    HasDerivAt (fun x => u x / c x)
      (2*π*(s q * u q - w q * (c q * v q)) / c q ^ 2) q := by
  have h := hu.fun_div hc h0
  exact h.congr_deriv (by ring)

lemma num1 {u v c s w : ℝ → ℝ} {q : ℝ}
    (hu : HasDerivAt u (-(2*π*w q) * v q) q) (hv : HasDerivAt v (2*π*w q * u q) q)
    (hc : HasDerivAt c (-(2*π) * s q) q) (hs : HasDerivAt s (2*π * c q) q)
    (hw : HasDerivAt w 2 q) :
    HasDerivAt (fun x => 2*π*(s x * u x - w x * (c x * v x)))
      (2*π*(2*π*(1 - w q^2) * (c q * u q) - 2*(c q * v q))) q := by
  have h := ((hs.fun_mul hu).fun_sub (hw.fun_mul (hc.fun_mul hv))).const_mul (2*π)
  exact h.congr_deriv (by ring)

lemma step1 {u v c s w : ℝ → ℝ} {q : ℝ}
    (hu : HasDerivAt u (-(2*π*w q) * v q) q) (hv : HasDerivAt v (2*π*w q * u q) q)
    (hc : HasDerivAt c (-(2*π) * s q) q) (hs : HasDerivAt s (2*π * c q) q)
    (hw : HasDerivAt w 2 q) (h0 : c q ≠ 0) :
    HasDerivAt (fun x => 2*π*(s x * u x - w x * (c x * v x)) / c x ^ 2)
      (2*π*(2*π*(1 - w q^2) * (c q^2 * u q) - 2*(c q^2 * v q) + 4*π*(s q^2 * u q)
        - 4*π*(w q * (s q * (c q * v q)))) / c q ^ 3) q := by
  have h := hasDerivAt_div_pow 1 (num1 hu hv hc hs hw) hc h0
  refine h.congr_deriv ?_
  push_cast
  ring

lemma num2 {u v c s w : ℝ → ℝ} {q : ℝ}
    (hu : HasDerivAt u (-(2*π*w q) * v q) q) (hv : HasDerivAt v (2*π*w q * u q) q)
    (hc : HasDerivAt c (-(2*π) * s q) q) (hs : HasDerivAt s (2*π * c q) q)
    (hw : HasDerivAt w 2 q) :
    HasDerivAt (fun x => 2*π*(2*π*(1 - w x^2) * (c x^2 * u x) - 2*(c x^2 * v x) + 4*π*(s x^2 * u x)
        - 4*π*(w x * (s x * (c x * v x)))))
      (8*π^2*c q*(2*π*s q - 3*w q*c q)*u q + 8*π^3*w q*c q^2*(w q^2 - 3)*v q) q := by
  have t1 := (((hasDerivAt_const q (1:ℝ)).fun_sub (hw.fun_pow 2)).const_mul (2*π)).fun_mul
    ((hc.fun_pow 2).fun_mul hu)
  have t2 := ((hc.fun_pow 2).fun_mul hv).const_mul 2
  have t3 := ((hs.fun_pow 2).fun_mul hu).const_mul (4*π)
  have t4 := (hw.fun_mul (hs.fun_mul (hc.fun_mul hv))).const_mul (4*π)
  have h := (((t1.fun_sub t2).fun_add t3).fun_sub t4).const_mul (2*π)
  refine h.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  ring

lemma step2 {u v c s w : ℝ → ℝ} {q : ℝ}
    (hu : HasDerivAt u (-(2*π*w q) * v q) q) (hv : HasDerivAt v (2*π*w q * u q) q)
    (hc : HasDerivAt c (-(2*π) * s q) q) (hs : HasDerivAt s (2*π * c q) q)
    (hw : HasDerivAt w 2 q) (h0 : c q ≠ 0) :
    HasDerivAt (fun x => 2*π*(2*π*(1 - w x^2) * (c x^2 * u x) - 2*(c x^2 * v x) + 4*π*(s x^2 * u x)
        - 4*π*(w x * (s x * (c x * v x)))) / c x ^ 3)
      (8*π^2*(u q*(π*s q*(c q^2*(5 - 3*w q^2) + 6*s q^2) - 3*c q^3*w q)
        + v q*c q*(π*w q*(c q^2*(w q^2 - 3) - 6*s q^2) - 3*c q*s q)) / c q ^ 4) q := by
  have h := hasDerivAt_div_pow 2 (num2 hu hv hc hs hw) hc h0
  refine h.congr_deriv ?_
  push_cast
  ring

/- ### The concrete functions -/

lemma hasDerivAt_theta (q : ℝ) :
    HasDerivAt (fun x : ℝ => 2*π*(x^2 - x - 1/16)) (2*π*(2*q - 1)) q := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 q := hasDerivAt_id' q
  have h := (((hid.fun_pow 2).fun_sub hid).fun_sub (hasDerivAt_const q (1/16:ℝ))).const_mul (2*π)
  refine h.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  ring

lemma hasDerivAt_u (q : ℝ) :
    HasDerivAt (fun x : ℝ => cos (2*π*(x^2 - x - 1/16)))
      (-(2*π*(2*q - 1)) * sin (2*π*(q^2 - q - 1/16))) q :=
  (hasDerivAt_theta q).cos.congr_deriv (by ring)

lemma hasDerivAt_v (q : ℝ) :
    HasDerivAt (fun x : ℝ => sin (2*π*(x^2 - x - 1/16)))
      (2*π*(2*q - 1) * cos (2*π*(q^2 - q - 1/16))) q :=
  (hasDerivAt_theta q).sin.congr_deriv (by ring)

lemma hasDerivAt_phi (q : ℝ) : HasDerivAt (fun x : ℝ => 2*π*x) (2*π) q := by
  have h := (hasDerivAt_id' q).const_mul (2*π)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_c (q : ℝ) :
    HasDerivAt (fun x : ℝ => cos (2*π*x)) (-(2*π) * sin (2*π*q)) q :=
  (hasDerivAt_phi q).cos.congr_deriv (by ring)

lemma hasDerivAt_s (q : ℝ) :
    HasDerivAt (fun x : ℝ => sin (2*π*x)) (2*π * cos (2*π*q)) q :=
  (hasDerivAt_phi q).sin.congr_deriv (by ring)

lemma hasDerivAt_w (q : ℝ) : HasDerivAt (fun x : ℝ => 2*x - 1) 2 q := by
  have h := ((hasDerivAt_id' q).const_mul (2:ℝ)).fun_sub (hasDerivAt_const q (1:ℝ))
  exact h.congr_deriv (by ring)

/-- First derivative of `Psi`. -/
lemma hasDerivAt_Psi (q : ℝ) (h0 : cos (2*π*q) ≠ 0) :
    HasDerivAt (fun x : ℝ => cos (2*π*(x^2 - x - 1/16)) / cos (2*π*x))
      (2*π*(sin (2*π*q) * cos (2*π*(q^2 - q - 1/16))
        - (2*q - 1) * (cos (2*π*q) * sin (2*π*(q^2 - q - 1/16)))) / cos (2*π*q) ^ 2) q :=
  step0 (w := fun x : ℝ => 2*x - 1) (v := fun x : ℝ => sin (2*π*(x^2 - x - 1/16)))
    (s := fun x : ℝ => sin (2*π*x)) (hasDerivAt_u q) (hasDerivAt_c q) h0

/-- Derivative of the closed form of `Psi'`: the closed form of `Psi''`. -/
lemma hasDerivAt_Psi1 (q : ℝ) (h0 : cos (2*π*q) ≠ 0) :
    HasDerivAt (fun x : ℝ => 2*π*(sin (2*π*x) * cos (2*π*(x^2 - x - 1/16))
        - (2*x - 1) * (cos (2*π*x) * sin (2*π*(x^2 - x - 1/16)))) / cos (2*π*x) ^ 2)
      (2*π*(2*π*(1 - (2*q - 1)^2) * (cos (2*π*q)^2 * cos (2*π*(q^2 - q - 1/16)))
        - 2*(cos (2*π*q)^2 * sin (2*π*(q^2 - q - 1/16)))
        + 4*π*(sin (2*π*q)^2 * cos (2*π*(q^2 - q - 1/16)))
        - 4*π*((2*q - 1) * (sin (2*π*q) * (cos (2*π*q) * sin (2*π*(q^2 - q - 1/16)))))) / cos (2*π*q) ^ 3) q :=
  step1 (hasDerivAt_u q) (hasDerivAt_v q) (hasDerivAt_c q) (hasDerivAt_s q) (hasDerivAt_w q) h0

/-- Derivative of the closed form of `Psi''`: the closed form of `Psi'''`. -/
lemma hasDerivAt_Psi2 (q : ℝ) (h0 : cos (2*π*q) ≠ 0) :
    HasDerivAt (fun x : ℝ => 2*π*(2*π*(1 - (2*x - 1)^2) * (cos (2*π*x)^2 * cos (2*π*(x^2 - x - 1/16)))
        - 2*(cos (2*π*x)^2 * sin (2*π*(x^2 - x - 1/16)))
        + 4*π*(sin (2*π*x)^2 * cos (2*π*(x^2 - x - 1/16)))
        - 4*π*((2*x - 1) * (sin (2*π*x) * (cos (2*π*x) * sin (2*π*(x^2 - x - 1/16)))))) / cos (2*π*x) ^ 3)
      (8*π^2*(cos (2*π*(q^2 - q - 1/16))
            * (π*sin (2*π*q)*(cos (2*π*q)^2*(5 - 3*(2*q - 1)^2) + 6*sin (2*π*q)^2)
                - 3*cos (2*π*q)^3*(2*q - 1))
          + sin (2*π*(q^2 - q - 1/16))*cos (2*π*q)
            * (π*(2*q - 1)*(cos (2*π*q)^2*((2*q - 1)^2 - 3) - 6*sin (2*π*q)^2)
                - 3*cos (2*π*q)*sin (2*π*q))) / cos (2*π*q) ^ 4) q :=
  step2 (hasDerivAt_u q) (hasDerivAt_v q) (hasDerivAt_c q) (hasDerivAt_s q) (hasDerivAt_w q) h0

/- ### The closed form -/

/-- The third derivative of `Psi` at a point where `cos (2 π p) ≠ 0`. -/
lemma iteratedDeriv_three_Psi (p : ℝ) (hp : cos (2*π*p) ≠ 0) :
    iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
      = 8*π^2*(cos (2*π*(p^2 - p - 1/16))
            * (π*sin (2*π*p)*(cos (2*π*p)^2*(5 - 3*(2*p - 1)^2) + 6*sin (2*π*p)^2)
                - 3*cos (2*π*p)^3*(2*p - 1))
          + sin (2*π*(p^2 - p - 1/16))*cos (2*π*p)
            * (π*(2*p - 1)*(cos (2*π*p)^2*((2*p - 1)^2 - 3) - 6*sin (2*π*p)^2)
                - 3*cos (2*π*p)*sin (2*π*p))) / cos (2*π*p) ^ 4 := by
  have hcont : ContinuousAt (fun q : ℝ => cos (2*π*q)) p := by fun_prop
  have hev : ∀ᶠ q in nhds p, cos (2*π*q) ≠ 0 := hcont.eventually_ne hp
  have h1 : deriv (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q))
      =ᶠ[nhds p] (fun x : ℝ => 2*π*(sin (2*π*x) * cos (2*π*(x^2 - x - 1/16))
        - (2*x - 1) * (cos (2*π*x) * sin (2*π*(x^2 - x - 1/16)))) / cos (2*π*x) ^ 2) := by
    filter_upwards [hev] with q hq using (hasDerivAt_Psi q hq).deriv
  have h2 : deriv (deriv (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)))
      =ᶠ[nhds p] (fun x : ℝ => 2*π*(2*π*(1 - (2*x - 1)^2) * (cos (2*π*x)^2 * cos (2*π*(x^2 - x - 1/16)))
        - 2*(cos (2*π*x)^2 * sin (2*π*(x^2 - x - 1/16)))
        + 4*π*(sin (2*π*x)^2 * cos (2*π*(x^2 - x - 1/16)))
        - 4*π*((2*x - 1) * (sin (2*π*x) * (cos (2*π*x) * sin (2*π*(x^2 - x - 1/16)))))) / cos (2*π*x) ^ 3) := by
    refine h1.deriv.trans ?_
    filter_upwards [hev] with q hq using (hasDerivAt_Psi1 q hq).deriv
  have h3 := h2.deriv_eq.trans (hasDerivAt_Psi2 p hp).deriv
  rw [iteratedDeriv_three]
  exact h3

/-- The same value through the four numbers `u v c s`: ring operations and one division. -/
lemma iteratedDeriv_three_Psi_poly (p u v c s : ℝ)
    (hu : u = cos (2*π*(p^2 - p - 1/16))) (hv : v = sin (2*π*(p^2 - p - 1/16)))
    (hc : c = cos (2*π*p)) (hs : s = sin (2*π*p)) (h0 : c ≠ 0) :
    iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
      = 8*π^2*(u*(π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2) - 3*c^3*(2*p - 1))
          + v*c*(π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2) - 3*c*s)) / c ^ 4 := by
  subst hu hv hc hs
  exact iteratedDeriv_three_Psi p h0

/- ### Size of the numerator -/

/-- The numerator polynomial is at most `8 π² (12 π + 6)` in absolute value. -/
lemma abs_poly_le (p u v c s : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hcs : c^2 + s^2 ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |8*π^2*(u*(π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2) - 3*c^3*(2*p - 1))
          + v*c*(π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2) - 3*c*s))|
      ≤ 8*π^2*(12*π + 6) := by
  have hπ := Real.pi_pos
  have hw : |2*p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw2 : (2*p - 1)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hw
  have hc : |c| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg s]
  have hs : |s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg c]
  have hT : |c^2*(5 - 3*(2*p - 1)^2) + 6*s^2| ≤ 6 := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg c, sq_nonneg s, sq_nonneg (2*p - 1),
        mul_nonneg (sq_nonneg c) (sq_nonneg (2*p - 1)),
        mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hw2)]
  have hT2 : |c^2*((2*p - 1)^2 - 3) - 6*s^2| ≤ 6 := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg c, sq_nonneg s, sq_nonneg (2*p - 1),
        mul_nonneg (sq_nonneg c) (sq_nonneg (2*p - 1)),
        mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hw2)]
  have hX : |π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2) - 3*c^3*(2*p - 1)| ≤ 6*π + 3 := by
    have e1 : |π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2)| ≤ π*1*6 := by
      rw [abs_mul, abs_mul, abs_of_pos hπ]
      gcongr
    have e2 : |3*c^3*(2*p - 1)| ≤ 3*1^3*1 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      gcongr
    have e3 := abs_sub (π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2)) (3*c^3*(2*p - 1))
    linarith
  have hY : |c*(π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2) - 3*c*s)| ≤ 6*π + 3 := by
    have e1 : |π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2)| ≤ π*1*6 := by
      rw [abs_mul, abs_mul, abs_of_pos hπ]
      gcongr
    have e2 : |3*c*s| ≤ 3*1*1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      gcongr
    have e3 := abs_sub (π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2)) (3*c*s)
    rw [abs_mul]
    calc |c| * |π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2) - 3*c*s|
        ≤ 1 * (6*π + 3) := by
          apply mul_le_mul hc (by linarith) (abs_nonneg _) zero_le_one
      _ = 6*π + 3 := one_mul _
  have hXu : |u*(π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2) - 3*c^3*(2*p - 1))| ≤ 6*π + 3 := by
    rw [abs_mul]
    calc |u| * |π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2) - 3*c^3*(2*p - 1)|
        ≤ 1 * (6*π + 3) := mul_le_mul hu hX (abs_nonneg _) zero_le_one
      _ = 6*π + 3 := one_mul _
  have hYv : |v*c*(π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2) - 3*c*s)| ≤ 6*π + 3 := by
    rw [mul_assoc, abs_mul]
    calc |v| * |c*(π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2) - 3*c*s)|
        ≤ 1 * (6*π + 3) := mul_le_mul hv hY (abs_nonneg _) zero_le_one
      _ = 6*π + 3 := one_mul _
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 8*π^2)]
  have hsum := abs_add_le (u*(π*s*(c^2*(5 - 3*(2*p - 1)^2) + 6*s^2) - 3*c^3*(2*p - 1)))
    (v*c*(π*(2*p - 1)*(c^2*((2*p - 1)^2 - 3) - 6*s^2) - 3*c*s))
  have h8 : (0:ℝ) ≤ 8*π^2 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h8

lemma eight_pi_sq_mul_le : 8*π^2*(12*π + 6) ≤ 3451 := by
  have h1 : π ≤ 3.1416 := Real.pi_lt_d4.le
  have h0 := Real.pi_pos
  have h2 : π^2 ≤ 3.1416^2 := by nlinarith
  have h3 : 8*π^2*(12*π + 6) ≤ 8*3.1416^2*(12*3.1416 + 6) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  refine h3.trans ?_
  norm_num

/-- A bound for the third derivative on `[0,1]`, for error budgeting. -/
lemma abs_iteratedDeriv_three_Psi_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : cos (2*π*p) ≠ 0) :
    |iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p|
      ≤ 3451 / |cos (2*π*p)| ^ 4 := by
  rw [iteratedDeriv_three_Psi p hp, abs_div, abs_pow]
  have hpos : 0 < |cos (2*π*p)| ^ 4 := pow_pos (abs_pos.mpr hp) 4
  apply div_le_div_of_nonneg_right _ hpos.le
  refine le_trans ?_ eight_pi_sq_mul_le
  exact abs_poly_le p _ _ _ _ (abs_cos_le_one _) (abs_sin_le_one _)
    (by rw [add_comm]; exact (sin_sq_add_cos_sq _).le) hp0 hp1

end Psi3

/-- Dusart's inequality from the explicit-formula side, the Riemann-Siegel formula, Turing's bound with the
window above 15000000, and the sign data from 200 to 15000000. -/
theorem top_main : ((∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
 ∀ i : ℕ, i ≤ 79 →
 0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re) ∧
 ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
 ρ.re = 1/2 ∧ 14 < |ρ.im|) →
 (∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting))) →
    H2 →
    ((∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
 |∫ t in t₁..t₂,
 ((∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
 - ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1))| ≤ 3 + 1/5 * log t₂) ∧
 (∃ (m : ℕ) (τ : ℕ → ℚ), (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = 15000000 ∧
 τ m ≤ 15000040 ∧
 (∀ i : ℕ, i ≤ m →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(32672085+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))) ∧
 (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i))) →
    (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 32672085 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 32672085 = 15000000 ∧
 ∀ i : ℕ, i < 32672085 →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
 ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
 / (96*π^2*a))))) →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H1 := by
  intro h1 h2 h3 h4
  exact h1.2 (za_of_sign h1 h2 h3 (sign_of_bulk h3 h4))

-- Packed lanes: packing, lane arithmetic and the back end of a batch block.
namespace Lane
open Finset
theorem land_split {n a b : ℕ} (A B : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
  (a+2^n*A)&&&(b+2^n*B) = (a&&&b)+2^n*(A&&&B) := by
 have hab : a&&&b < 2^n := Nat.and_lt_two_pow a hb
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_and, add_comm a, add_comm b, add_comm (a&&&b),
  Nat.testBit_two_pow_mul_add A ha, Nat.testBit_two_pow_mul_add B hb,
  Nat.testBit_two_pow_mul_add (A&&&B) hab]
 split_ifs <;> simp [Nat.testBit_and]
theorem parity_flip_true {n : ℕ} {b : Bool} (h : ((n%2 == 0) == b) = true) :
  (((n+1)%2 == 0) == b) = false := by
 rcases Nat.mod_two_eq_zero_or_one n with h3 | h3 <;> cases b <;> simp_all <;> omega
theorem parity_flip_false {n : ℕ} {b : Bool} (h : ((n%2 == 0) == b) = false) :
  (((n+1)%2 == 0) == b) = true := by
 rcases Nat.mod_two_eq_zero_or_one n with h3 | h3 <;> cases b <;> simp_all <;> omega
theorem ediv_frac (a d : ℤ) (hd : 0 < d) :
  |((a/d : ℤ) : ℝ)-(a : ℝ)/d| ≤ 1 := by
 have h1 : d*(a/d) ≤ a := Int.mul_ediv_self_le (by omega)
 have h2 : a < d*(a/d)+d := Int.lt_mul_ediv_self_add hd
 have hd' : (0 : ℝ) < d := by exact_mod_cast hd
 have h1' : (d : ℝ)*((a/d : ℤ) : ℝ) ≤ a := by exact_mod_cast h1
 have h2' : (a : ℝ) < d*((a/d : ℤ) : ℝ)+d := by exact_mod_cast h2
 have hq : (a : ℝ) = (a : ℝ)/d*d := by field_simp
 generalize (a : ℝ)/d = q at hq ⊢
 rw [hq] at h1' h2'
 have h3 : ((a/d : ℤ) : ℝ) ≤ q := by nlinarith
 have h4 : q < ((a/d : ℤ) : ℝ)+1 := by nlinarith
 rw [abs_le]
 constructor <;> linarith
theorem norm_le_of_abs_le {z : ℂ} {r : ℝ} (h1 : |z.re| ≤ r) (h2 : |z.im| ≤ r) : ‖z‖ ≤ 3/2*r := by
 have hr : 0 ≤ r := (abs_nonneg _).trans h1
 have hsq : ‖z‖ ^ 2 = z.re*z.re+z.im*z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
 have h3 : z.re*z.re ≤ r*r := by
  have := abs_mul_abs_self z.re
  nlinarith [abs_nonneg z.re]
 have h4 : z.im*z.im ≤ r*r := by
  have := abs_mul_abs_self z.im
  nlinarith [abs_nonneg z.im]
 by_contra h
 push Not at h
 nlinarith [norm_nonneg z]
theorem rpow_neg_three_quarters_le {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (h : 1 ≤ c^4*t^3) :
  t^(-(3/4 : ℝ)) ≤ c := by
 have hy : 0 ≤ t^(-(3/4 : ℝ)) := Real.rpow_nonneg ht.le _
 have h4 : (t^(-(3/4 : ℝ)))^4 = (t^3)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have : (-(3/4 : ℝ))*((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Real.rpow_neg ht.le, Real.rpow_natCast]
 have h5 : (t^(-(3/4 : ℝ)))^4 ≤ c^4 := by
  rw [h4, inv_le_iff_one_le_mul₀ (by positivity)]
  exact h
 by_contra hlt
 push Not at hlt
 have := pow_lt_pow_left₀ hlt hc.le (by norm_num : (4 : ℕ) ≠ 0)
 linarith
theorem rpow_neg_quarter_le {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (h : 2*Real.pi ≤ d^4*t) :
  (t/(2*Real.pi))^(-(1/4 : ℝ)) ≤ d := by
 have hpi := Real.pi_pos
 have hx : 0 < t/(2*Real.pi) := by positivity
 have hy : 0 ≤ (t/(2*Real.pi))^(-(1/4 : ℝ)) := Real.rpow_nonneg hx.le _
 have h4 : ((t/(2*Real.pi))^(-(1/4 : ℝ)))^4 = (t/(2*Real.pi))⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have : (-(1/4 : ℝ))*((4 : ℕ) : ℝ) = -1 := by push_cast; ring
  rw [this, Real.rpow_neg hx.le, Real.rpow_one]
 have h5 : ((t/(2*Real.pi))^(-(1/4 : ℝ)))^4 ≤ d^4 := by
  rw [h4, inv_div, div_le_iff₀ ht]
  exact h
 by_contra hlt
 push Not at hlt
 have := pow_lt_pow_left₀ hlt hd.le (by norm_num : (4 : ℕ) ≠ 0)
 linarith
theorem rolle_card : ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
  ∀ (s : Finset ℝ) (a b : ℝ), (∀ y ∈ s, a ≤ y ∧ y ≤ b ∧ g y = 0) → n+1 ≤ s.card →
  ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧ iteratedDeriv n g ξ = 0 := by
 intro n
 induction n with
 | zero =>
  intro g _ s a b hs hc
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact ⟨y, (hs y hy).1, (hs y hy).2.1, by rw [iteratedDeriv_zero]; exact (hs y hy).2.2⟩
 | succ n ih =>
  intro g hg s a b hs hc
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcont : Continuous g := hg.continuous
  have hg' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have key : ∀ y : ℝ, ∃ c : ℝ, y ∈ s.erase (s.max' hne) →
    y < c ∧ deriv g c = 0 ∧ c ≤ b ∧ ∀ y' ∈ s, y < y' → c < y' := by
   intro y
   by_cases hy : y ∈ s.erase (s.max' hne)
   ·
    have hys : y ∈ s := Finset.mem_of_mem_erase hy
    have hlt : y < s.max' hne :=
     lt_of_le_of_ne (Finset.le_max' s y hys) (Finset.ne_of_mem_erase hy)
    have hT : (s.filter (fun z => y < z)).Nonempty :=
     ⟨s.max' hne, Finset.mem_filter.mpr ⟨Finset.max'_mem s hne, hlt⟩⟩
    obtain ⟨hzs, hyz⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hT)
    obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_zero hyz hcont.continuousOn
     (by rw [(hs y hys).2.2, (hs _ hzs).2.2])
    refine ⟨c, fun _ => ⟨hc1.1, hc2, le_trans hc1.2.le (hs _ hzs).2.1, fun y' hy' hyy' => ?_⟩⟩
    exact lt_of_lt_of_le hc1.2 (Finset.min'_le _ y' (Finset.mem_filter.mpr ⟨hy', hyy'⟩))
   ·
    exact ⟨0, fun h => absurd h hy⟩
  choose z hz using key
  have hinj : Set.InjOn z (s.erase (s.max' hne) : Set ℝ) := by
   intro y hy y' hy' hzz
   have hy1 := Finset.mem_coe.mp hy
   have hy2 := Finset.mem_coe.mp hy'
   by_contra hne'
   rcases lt_or_gt_of_ne hne' with h | h
   ·
    have h1 := (hz y hy1).2.2.2 y' (Finset.mem_of_mem_erase hy2) h
    have h2 := (hz y' hy2).1
    linarith
   ·
    have h1 := (hz y' hy2).2.2.2 y (Finset.mem_of_mem_erase hy1) h
    have h2 := (hz y hy1).1
    linarith
  obtain ⟨ξ, h1, h2, h3⟩ := ih (deriv g) hg' ((s.erase (s.max' hne)).image z) a b
   (by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    have h := hz y hy
    exact ⟨le_trans (hs y (Finset.mem_of_mem_erase hy)).1 h.1.le, h.2.2.1, h.2.1⟩)
   (by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.max'_mem s hne)]
    omega)
  exact ⟨ξ, h1, h2, by rw [iteratedDeriv_succ']; exact h3⟩
theorem iteratedDeriv_poly (P : Polynomial ℝ) : ∀ n : ℕ,
  iteratedDeriv n (fun t => P.eval t) = fun t => (Polynomial.derivative^[n] P).eval t := by
 intro n
 induction n generalizing P with
 | zero => rw [iteratedDeriv_zero]; rfl
 | succ n ih =>
  have h : deriv (fun t => P.eval t) = fun t => (Polynomial.derivative P).eval t :=
   funext (fun t => P.deriv)
  rw [iteratedDeriv_succ', h, ih, Function.iterate_succ_apply]
theorem iterate_derivative_monic {W : Polynomial ℝ} (hW : W.Monic) :
  Polynomial.derivative^[W.natDegree] W = Polynomial.C (W.natDegree.factorial : ℝ) := by
 ext m
 rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·
  rw [zero_add, if_pos rfl, Nat.descFactorial_self, hW.coeff_natDegree, nsmul_eq_mul, mul_one]
 ·
  rw [if_neg hm.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
theorem iteratedDeriv_re_const_mul {F : ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (u : ℂ) :
  ∀ m : ℕ, iteratedDeriv m (fun t => (u*F t).re) = fun t => (u*iteratedDeriv m F t).re := by
 intro m
 induction m with
 | zero => simp [iteratedDeriv_zero]
 | succ m ih =>
  rw [iteratedDeriv_succ, ih]
  funext t
  have hd : DifferentiableAt ℝ (iteratedDeriv m F) t :=
   (hF.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)).differentiableAt
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hd.hasDerivAt).const_mul u)
  rw [iteratedDeriv_succ]
  exact h.deriv
theorem node_prod_le {L : ℕ} {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
  |∏ q ∈ range (2*L), (d-((L : ℝ)-q))| ≤ ∏ k ∈ range L, ((k : ℝ)+1/2)^2 := by
 rw [abs_prod, two_mul, prod_range_add]
 have e1 : ∏ q ∈ range L, |d-((L : ℝ)-q)| = ∏ k ∈ range L, ((k : ℝ)+1-d) := by
  rw [← prod_range_reflect]
  refine prod_congr rfl (fun q hq => ?_)
  have hq' := mem_range.mp hq
  have hc : ((L-1-q : ℕ) : ℝ) = (L : ℝ)-1-q := by
   rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [hc, abs_of_nonpos (by
   have : (q : ℝ)+1 ≤ L := by exact_mod_cast hq'
   linarith)]
  ring
 have e2 : ∏ q ∈ range L, |d-((L : ℝ)-((L+q : ℕ) : ℝ))| = ∏ k ∈ range L, (d+(k : ℝ)) := by
  refine prod_congr rfl (fun q _ => ?_)
  have : d-((L : ℝ)-((L+q : ℕ) : ℝ)) = d+q := by push_cast; ring
  rw [this, abs_of_nonneg (by positivity)]
 rw [e1, e2, ← prod_mul_distrib]
 refine prod_le_prod (fun k _ => mul_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  (by positivity)) (fun k _ => ?_)
 nlinarith [sq_nonneg (d-1/2), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
theorem sum_range_mul' (W J : ℕ) (f : ℕ → ℕ) :
  ∑ i ∈ range (W*J), f i = ∑ j ∈ range J, ∑ m ∈ range W, f (W*j+m) := by
 induction J with
 | zero => simp
 | succ J ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
theorem testBit_range_mask {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
  (2^b-2^a).testBit i = decide (a ≤ i ∧ i < b) := by
 have e : 2^b-2^a = 2^a*(2^(b-a)-1) := by
  rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab]
 rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
 by_cases h1 : a ≤ i
 ·
  by_cases h2 : i < b
  ·
   have h3 : i-a < b-a := by omega
   simp [h1, h2, h3]
  ·
   have h3 : ¬ i-a < b-a := by omega
   simp [h1, h2, h3]
 ·
  simp [h1]
theorem fine_lt {W R SLOT i i' r r' : ℕ} (hW : 0 < W) (hS : 0 < SLOT) (hr : r < R)
  (hi : i%W = SLOT*r) (hi' : i'%W = SLOT*r') (h : i < i') :
  i/W*R+i%W/SLOT < i'/W*R+i'%W/SLOT := by
 rw [hi, hi', Nat.mul_div_cancel_left _ hS, Nat.mul_div_cancel_left _ hS]
 have h1 : i/W ≤ i'/W := Nat.div_le_div_right h.le
 have e1 := Nat.div_add_mod i W
 have e2 := Nat.div_add_mod i' W
 rcases Nat.lt_or_ge (i/W) (i'/W) with h2 | h2
 ·
  have h3 : (i/W+1)*R ≤ i'/W*R := Nat.mul_le_mul_right R h2
  rw [Nat.add_mul, one_mul] at h3
  omega
 ·
  have h3 : i/W = i'/W := le_antisymm h1 h2
  rw [h3] at e1
  have h4 : SLOT*r < SLOT*r' := by omega
  have h5 : r < r' := Nat.lt_of_mul_lt_mul_left h4
  rw [h3]
  omega
theorem fn_add (a b : ℕ) : Nat.add a b = a+b := rfl
theorem fn_sub (a b : ℕ) : Nat.sub a b = a-b := rfl
theorem fn_mul (a b : ℕ) : Nat.mul a b = a*b := rfl
theorem fn_mod (a b : ℕ) : Nat.mod a b = a%b := rfl
theorem fn_land (a b : ℕ) : Nat.land a b = a&&&b := rfl
theorem fn_shr (a b : ℕ) : Nat.shiftRight a b = a>>>b := rfl
theorem fn_shl (a b : ℕ) : Nat.shiftLeft a b = a*2^b := Nat.shiftLeft_eq a b
theorem add_eq_lor : ∀ (a b : ℕ), a&&&b = 0 → a+b = a ||| b := by
 intro a
 induction a using Nat.strong_induction_on with
 | _ a ih =>
  intro b h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  ·
   simp
  ·
   have h1 : (a/2)&&&(b/2) = 0 := by
    rw [← Nat.and_div_two, h]
   have ih' := ih (a/2) (Nat.div_lt_self ha (by norm_num)) (b/2) h1
   have h2 : ¬ (a%2 = 1 ∧ b%2 = 1) := by
    intro hh
    have : (a&&&b)%2 = 1 := Nat.and_mod_two_eq_one.mpr hh
    rw [h] at this; omega
   have h3 : (a ||| b)/2 = a/2 ||| b/2 := Nat.or_div_two
   have h4 : (a ||| b)%2 = 1 ↔ a%2 = 1 ∨ b%2 = 1 := Nat.or_mod_two_eq_one
   omega
theorem bytes_of_const {c m : ℕ} (hc : c < 2^64) (h : ∀ k < 8, c/2^(8*k)%2^8 = m)
  (k : ℕ) : c/2^(8*k)%2^8 = if k < 8 then m else 0 := by
 split_ifs with hk
 ·
  exact h k hk
 ·
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))),
   Nat.zero_mod]
theorem byte_pop : ∀ b < 256,
  (((b-(b/2^1&&&85))&&&51)+((b-(b/2^1&&&85))/2^2&&&51))%2^4 ≤ 4 ∧
  (((b-(b/2^1&&&85))&&&51)+((b-(b/2^1&&&85))/2^2&&&51))/2^4 ≤ 4 ∧
  (((b-(b/2^1&&&85))&&&51)+((b-(b/2^1&&&85))/2^2&&&51))%2^4
   + (((b-(b/2^1&&&85))&&&51)+((b-(b/2^1&&&85))/2^2&&&51))/2^4
   = (if b.testBit 0 = true then 1 else 0)+(if b.testBit 1 = true then 1 else 0)
    + (if b.testBit 2 = true then 1 else 0)+(if b.testBit 3 = true then 1 else 0)
    + (if b.testBit 4 = true then 1 else 0)+(if b.testBit 5 = true then 1 else 0)
    + (if b.testBit 6 = true then 1 else 0)+(if b.testBit 7 = true then 1 else 0) := by
 decide +kernel
theorem nib_land : ∀ z < 256, ∀ e < 5, z%2^4 ≤ 4 → z/2^4 ≤ 4 →
  (z+(z/2^4+2^(8-4)*e))&&&15 = z%2^4+z/2^4 ∧
  z+(z/2^4+2^(8-4)*e) < 2^8 := by
 decide +kernel
theorem bool_alt (p q l1 l2 : Bool) (h : ¬ (p = true ∧ q = true)) :
  (if ((q && l1) || (p && l2)) = true then 1 else 0 : ℕ)
   = (if q = true ∧ l1 = true then 1 else 0)+(if p = true ∧ l2 = true then 1 else 0) := by
 cases p <;> cases q <;> cases l1 <;> cases l2 <;> simp at h ⊢
theorem testBit_lor_one (X pos i : ℕ) (h : (X ||| 1<<<pos).testBit i = true) :
  X.testBit i = true ∨ i = pos := by
 rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
 simp only [Bool.or_eq_true, decide_eq_true_eq] at h
 rcases h with h | h
 ·
  exact Or.inl h
 ·
  exact Or.inr h.symm
theorem testBit_top {w e : ℕ} (hw : 0 < w) (he : e < 2^w) :
  e.testBit (w-1) = decide (2^(w-1) ≤ e) := by
 have h2 : 2^w = 2*2^(w-1) := by
  rw [← pow_succ']; congr 1; omega
 have hp : 0 < 2^(w-1) := by positivity
 rw [Nat.testBit_eq_decide_div_mod_eq]
 by_cases h : 2^(w-1) ≤ e
 ·
  have : e/2^(w-1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  simp [this, h]
 ·
  have : e/2^(w-1) = 0 := Nat.div_eq_of_lt (by omega)
  simp [this, h]
theorem fn_shl' (a b : ℕ) : Nat.shiftLeft a b = a<<<b := rfl
theorem scale_lane {FP FT : ℕ} {xs : ℤ} {gM E : ℝ}
  (h : |(xs : ℝ)-2^FP*gM| ≤ 2^FP*E) :
  |((2^FT*xs : ℤ) : ℝ)-2^(FP+FT)*gM| ≤ 2^(FP+FT)*E := by
 have e : ((2^FT*xs : ℤ) : ℝ)-2^(FP+FT)*gM = 2^FT*((xs : ℝ)-2^FP*gM) := by
  push_cast; ring
 rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^FT), pow_add]
 have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2^FT)
 linarith only [this]
theorem decided_index {W RS posA posB j q : ℕ} (hRS : RS ≤ W) (hq : q < RS)
  (hA : posA%W < RS) (hB : posB%W < RS) (h1 : posA ≤ W*j+q) (h2 : W*j+q ≤ posB) :
  posA/W*RS+posA%W ≤ j*RS+q ∧ j*RS+q ≤ posB/W*RS+posB%W := by
 have hW : 0 < W := by omega
 have eA := Nat.div_add_mod posA W
 have eB := Nat.div_add_mod posB W
 have hmA := Nat.mod_lt posA hW
 have hmB := Nat.mod_lt posB hW
 generalize posA/W = jA at eA ⊢
 generalize posA%W = qA at eA hA hmA ⊢
 generalize posB/W = jB at eB ⊢
 generalize posB%W = qB at eB hB hmB ⊢
 subst eA eB
 constructor
 ·
  have hj : jA ≤ j := by
   by_contra hc
   have : W*(j+1) ≤ W*jA := Nat.mul_le_mul_left W (by omega)
   rw [Nat.mul_succ] at this
   omega
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  ·
   omega
  ·
   have : (jA+1)*RS ≤ j*RS := Nat.mul_le_mul_right RS hlt
   rw [Nat.succ_mul] at this
   omega
 ·
  have hj : j ≤ jB := by
   by_contra hc
   have : W*(jB+1) ≤ W*j := Nat.mul_le_mul_left W (by omega)
   rw [Nat.mul_succ] at this
   omega
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  ·
   omega
  ·
   have : (j+1)*RS ≤ jB*RS := Nat.mul_le_mul_right RS hlt
   rw [Nat.succ_mul] at this
   omega
theorem land_add_mul {n X Qn : ℕ} (T : ℕ) (hQ : Qn < 2^n) : (X+2^n*T)&&&Qn = X&&&Qn := by
 have hX : X = X%2^n+2^n*(X/2^n) := (Nat.mod_add_div X (2^n)).symm
 have hlt : X%2^n < 2^n := Nat.mod_lt _ (by positivity)
 have h1 : X+2^n*T = X%2^n+2^n*(X/2^n+T) := by
  nth_rewrite 1 [hX]; ring
 have h2 := land_split (X/2^n+T) 0 hlt hQ
 have h3 := land_split (X/2^n) 0 hlt hQ
 rw [Nat.mul_zero, Nat.add_zero, Nat.and_zero, Nat.mul_zero, Nat.add_zero] at h2 h3
 rw [h1, h2]
 nth_rewrite 2 [hX]
 rw [h3]
theorem land_split' {n N a b : ℕ} (hN : 2^n = N) (A B : ℕ) (ha : a < N) (hb : b < N) :
  (a+N*A)&&&(b+N*B) = (a&&&b)+N*(A&&&B) := by
 subst hN; exact land_split A B ha hb
theorem land_high_mask {w f x : ℕ} (hf : f ≤ w) (hx : x < 2^w) :
  x&&&(2^w-2^f) = x/2^f*2^f := by
 have hw : 2^w = 2^f*2^(w-f) := by rw [← pow_add, Nat.add_sub_cancel' hf]
 have hpf : 0 < 2^f := by positivity
 have h1 : x = x%2^f+2^f*(x/2^f) := (Nat.mod_add_div x (2^f)).symm
 have h2 : 2^w-2^f = 0+2^f*(2^(w-f)-1) := by
  rw [zero_add, Nat.mul_sub, mul_one, ← hw]
 have h3 : x/2^f < 2^(w-f) := by
  rw [Nat.div_lt_iff_lt_mul hpf, mul_comm, ← hw]; exact hx
 nth_rewrite 1 [h1]
 rw [h2, land_split _ _ (Nat.mod_lt _ hpf) hpf, Nat.and_zero, zero_add,
  Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h3, mul_comm]
theorem norm_real_pair_le {p q r : ℝ} (hp : |p| ≤ r) (hq : |q| ≤ r) :
  ‖(p : ℂ)+(q : ℂ)*Complex.I‖ ≤ 3/2*r :=
 norm_le_of_abs_le (by simpa using hp) (by simpa using hq)
theorem points_block {C : ℚ → ℕ → Prop} {t₀ h : ℚ} (hh : 0 < h) {W RS n s posA posB : ℕ}
  {sA : Bool} (hW : 0 < W) (hsA : sA = decide (s%2 = 0)) (hBs : posB%W < RS) {f : ℕ → ℕ}
  (hf0 : f 0 = posA) (hinc : ∀ k < n, f k < f (k+1)) (hle : ∀ k ≤ n, f k ≤ posB)
  (hslot : ∀ k ≤ n, f k%W < RS)
  (hcls : ∀ k ≤ n, if (k%2 == 0) == sA
   then ∀ i, i%2 = 0 → C (t₀+h*((f k/W*RS+f k%W : ℕ) : ℚ)) i
   else ∀ i, i%2 = 1 → C (t₀+h*((f k/W*RS+f k%W : ℕ) : ℚ)) i) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧
   τ 0 = t₀+h*((posA/W*RS+posA%W : ℕ) : ℚ) ∧
   τ n ≤ t₀+h*((posB/W*RS+posB%W : ℕ) : ℚ) ∧
   ∀ i : ℕ, i ≤ n → C (τ i) (s+i) := by
 have hlt : ∀ {p p' : ℕ}, p%W < RS → p < p' → p/W*RS+p%W < p'/W*RS+p'%W := by
  intro p p' hp hpp
  have := fine_lt hW one_pos hp (one_mul _).symm (one_mul _).symm hpp
  rwa [Nat.div_one, Nat.div_one] at this
 refine ⟨fun k => t₀+h*((f k/W*RS+f k%W : ℕ) : ℚ), fun i hi => ?_, by beta_reduce; rw [hf0], ?_,
  fun k hk => ?_⟩
 ·
  have := hlt (hslot i (by omega)) (hinc i hi)
  have hq : ((f i/W*RS+f i%W : ℕ) : ℚ) < ((f (i+1)/W*RS+f (i+1)%W : ℕ) : ℚ) := by
   exact_mod_cast this
  beta_reduce
  linarith only [mul_lt_mul_of_pos_left hq hh]
 ·
  beta_reduce
  rcases (hle n le_rfl).eq_or_lt with e | e
  ·
   rw [e]
  ·
   have := hlt (hslot n le_rfl) e
   have hq : ((f n/W*RS+f n%W : ℕ) : ℚ) ≤ ((posB/W*RS+posB%W : ℕ) : ℚ) := by
    exact_mod_cast this.le
   linarith only [mul_le_mul_of_nonneg_left hq hh.le]
 ·
  have hc := hcls k hk
  subst hsA
  rcases Nat.mod_two_eq_zero_or_one s with h1 | h1 <;>
   rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
  ·
   rw [if_pos (by simp [h1, h2])] at hc; exact hc _ (by omega)
  ·
   rw [if_neg (by simp [h1, h2])] at hc; exact hc _ (by omega)
  ·
   rw [if_neg (by simp [h1, h2])] at hc; exact hc _ (by omega)
  ·
   rw [if_pos (by simp [h1, h2])] at hc; exact hc _ (by omega)
theorem decided_height {W RS posA posB j q : ℕ} (t₀ h : ℚ) (hRS : RS ≤ W) (hq : q < RS)
  (hA : posA%W < RS) (hB : posB%W < RS) (h1 : posA ≤ W*j+q) (h2 : W*j+q ≤ posB) :
  ∃ k : ℕ, k ≤ posB/W*RS+posB%W-(posA/W*RS+posA%W) ∧
   t₀+h*((j*RS+q : ℕ) : ℚ)
    = t₀+h*((posA/W*RS+posA%W : ℕ) : ℚ)+(k : ℚ)*h := by
 obtain ⟨ha, hb⟩ := decided_index hRS hq hA hB h1 h2
 refine ⟨j*RS+q-(posA/W*RS+posA%W), Nat.sub_le_sub_right hb _, ?_⟩
 rw [Nat.cast_sub ha]
 ring
theorem land_add_mul' {n N X Qn : ℕ} (hN : 2^n = N) (T : ℕ) (hQ : Qn < N) :
  (X+N*T)&&&Qn = X&&&Qn := by
 subst hN; exact land_add_mul T hQ
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
include pack_def in
theorem pack_zero (w : ℕ) (x : ℕ → ℕ) : pack w 0 x = 0 := by simp [pack_def]
include pack_def in
theorem pack_succ (w J : ℕ) (x : ℕ → ℕ) :
  pack w (J+1) x = pack w J x+x J*2^(w*J) := by
 simp [pack_def, sum_range_succ]
include pack_def in
theorem pack_succ' (w J : ℕ) (x : ℕ → ℕ) :
  pack w (J+1) x = x 0+2^w*pack w J (fun j => x (j+1)) := by
 simp only [pack_def]
 rw [sum_range_succ', mul_sum, add_comm]
 congr 1
 ·
  simp
 ·
  refine sum_congr rfl (fun j _ => ?_)
  rw [Nat.mul_add, pow_add]; ring
include pack_def in
theorem pack_congr {w J : ℕ} {x y : ℕ → ℕ} (h : ∀ j < J, x j = y j) : pack w J x = pack w J y := by
 simp only [pack_def]
 exact sum_congr rfl (fun j hj => by rw [h j (mem_range.mp hj)])
include pack_def in
theorem pack_extend {w J J' : ℕ} (h : J ≤ J') (x : ℕ → ℕ) :
  pack w J x = pack w J' (fun j => if j < J then x j else 0) := by
 obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
 simp only [pack_def]
 rw [sum_range_add]
 have h1 : ∑ j ∈ range J, (if j < J then x j else 0)*2^(w*j) = ∑ j ∈ range J, x j*2^(w*j) :=
  sum_congr rfl (fun j hj => by rw [if_pos (mem_range.mp hj)])
 have h2 : ∑ j ∈ range d, (if J+j < J then x (J+j) else 0)*2^(w*(J+j)) = 0 :=
  sum_eq_zero (fun j _ => by rw [if_neg (by omega), zero_mul])
 rw [h1, h2, add_zero]
include pack_def in
theorem pack_add (w J : ℕ) (x y : ℕ → ℕ) :
  pack w J x+pack w J y = pack w J (fun j => x j+y j) := by
 simp only [pack_def]
 rw [← sum_add_distrib]
 exact sum_congr rfl (fun j _ => by ring)
include pack_def in
theorem pack_mul (w J a : ℕ) (x : ℕ → ℕ) : a*pack w J x = pack w J (fun j => a*x j) := by
 simp only [pack_def]
 rw [mul_sum]
 exact sum_congr rfl (fun j _ => by ring)
include pack_def in
theorem pack_shiftLeft (w J m : ℕ) (x : ℕ → ℕ) :
  pack w J x<<<(w*m) = pack w (m+J) (fun j => if j < m then 0 else x (j-m)) := by
 rw [Nat.shiftLeft_eq]
 simp only [pack_def]
 rw [sum_range_add, sum_mul]
 have h1 : ∑ j ∈ range m, (if j < m then 0 else x (j-m))*2^(w*j) = 0 :=
  sum_eq_zero (fun j hj => by rw [if_pos (mem_range.mp hj), zero_mul])
 rw [h1, zero_add]
 refine sum_congr rfl (fun j _ => ?_)
 beta_reduce
 rw [if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_add, pow_add]
 ring
include pack_def in
theorem pack_const_zero (w J : ℕ) : pack w J (fun _ => 0) = 0 := by simp [pack_def]
include pack_def in
theorem pack_regroup (w m J : ℕ) (d : ℕ → ℕ) :
  pack (w*m) J (fun j => pack w m (fun k => d (m*j+k))) = pack w (m*J) d := by
 simp only [pack_def]
 rw [sum_range_mul' m J]
 refine sum_congr rfl (fun j _ => ?_)
 rw [sum_mul]
 refine sum_congr rfl (fun k _ => ?_)
 rw [mul_assoc, ← pow_add]
 congr 2
 ring
include pack_def in
theorem pack_lt {w J : ℕ} {x : ℕ → ℕ} (hx : ∀ j < J, x j < 2^w) : pack w J x < 2^(w*J) := by
 induction J with
 | zero => simp [pack_def]
 | succ J ih =>
  rw [pack_succ pack_def]
  have h1 := ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
  have h2 : x J+1 ≤ 2^w := hx J (Nat.lt_succ_self J)
  have h3 : 2^(w*(J+1)) = 2^w*2^(w*J) := by
   rw [Nat.mul_succ, pow_add]; ring
  rw [h3]
  have h4 := Nat.mul_le_mul_right (2^(w*J)) h2
  nlinarith
include pack_def in
theorem pack_sub {w J : ℕ} {x y : ℕ → ℕ} (h : ∀ j < J, y j ≤ x j) :
  pack w J x-pack w J y = pack w J (fun j => x j-y j) := by
 have e : pack w J x = pack w J (fun j => x j-y j)+pack w J y := by
  rw [pack_add pack_def]
  exact pack_congr pack_def (fun j hj => (Nat.sub_add_cancel (h j hj)).symm)
 rw [e, Nat.add_sub_cancel]
include pack_def in
theorem pack_land {w J : ℕ} {x y : ℕ → ℕ} (hx : ∀ j < J, x j < 2^w) (hy : ∀ j < J, y j < 2^w) :
  pack w J x&&&pack w J y = pack w J (fun j => x j&&&y j) := by
 induction J generalizing x y with
 | zero => simp [pack_zero pack_def]
 | succ J ih =>
  rw [pack_succ' pack_def w J x, pack_succ' pack_def w J y, pack_succ' pack_def w J (fun j => x j&&&y j),
   land_split _ _ (hx 0 (Nat.succ_pos J)) (hy 0 (Nat.succ_pos J)),
   ih (fun j hj => hx (j+1) (Nat.succ_lt_succ hj)) (fun j hj => hy (j+1) (Nat.succ_lt_succ hj))]
include pack_def in
theorem pack_mod {w : ℕ} (J : ℕ) (x : ℕ → ℕ) :
  pack w J x%(2^w-1) = (∑ j ∈ range J, x j)%(2^w-1) := by
 have h1 : 2^w ≡ 1 [MOD 2^w-1] := by
  have h : 2^w = (2^w-1)+1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  unfold Nat.ModEq
  nth_rewrite 1 [h]
  rw [Nat.add_mod_left]
 have key : pack w J x ≡ ∑ j ∈ range J, x j [MOD 2^w-1] := by
  induction J with
  | zero => simp [pack_zero pack_def]; rfl
  | succ J ih =>
   rw [pack_succ pack_def, sum_range_succ]
   refine Nat.ModEq.add ih ?_
   have h2 : 2^(w*J) ≡ 1 [MOD 2^w-1] := by
    rw [pow_mul]; simpa using h1.pow J
   simpa using (Nat.ModEq.refl (x J)).mul h2
 exact key
include pack_def in
theorem pack_split (w m n : ℕ) (x : ℕ → ℕ) :
  pack w (m+n) x = pack w m x+2^(w*m)*pack w n (fun j => x (m+j)) := by
 induction n with
 | zero => rw [pack_zero pack_def, mul_zero, add_zero, add_zero]
 | succ n ih =>
  rw [← add_assoc, pack_succ pack_def, ih, pack_succ pack_def, Nat.mul_add w m n, pow_add]; ring
include pack_def in
theorem pack_shr {w f : ℕ} (hf : f ≤ w) : ∀ (J : ℕ) (x : ℕ → ℕ), (∀ j < J, x j < 2^w) →
  pack w J x>>>f
   = pack w J (fun j => x j/2^f
     + 2^(w-f)*(if j+1 < J then x (j+1)%2^f else 0)) := by
 intro J
 induction J with
 | zero => intro x _; rw [pack_zero pack_def, pack_zero pack_def, Nat.zero_shiftRight]
 | succ J ih =>
  intro x hx
  have hw : 2^w = 2^f*2^(w-f) := by rw [← pow_add, Nat.add_sub_cancel' hf]
  have hpf : 0 < 2^f := by positivity
  have ih' := ih (fun j => x (j+1)) (fun j hj => hx (j+1) (Nat.succ_lt_succ hj))
  have hP : pack w J (fun j => x (j+1))%2^f
    = if 0+1 < J+1 then x (0+1)%2^f else 0 := by
   rcases J with _ | J
   ·
    rw [pack_zero pack_def]; simp
   ·
    rw [pack_succ' pack_def, hw, mul_assoc, Nat.add_mul_mod_self_left, if_pos (by omega)]
  have e1 := pack_succ' pack_def w J x
  have e2 := pack_succ' pack_def w J (fun j => x j/2^f
   + 2^(w-f)*(if j+1 < J+1 then x (j+1)%2^f else 0))
  beta_reduce at e2
  have e3 : pack w J (fun j => x (j+1)/2^f
     + 2^(w-f)*(if j+1+1 < J+1 then x (j+1+1)%2^f else 0))
    = pack w J (fun j => x (j+1))>>>f := by
   rw [ih']
   exact pack_congr pack_def (fun j _ => by simp only [Nat.add_lt_add_iff_right])
  rw [e1, e2, e3, ← hP, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  generalize pack w J (fun j => x (j+1)) = P
  have h3 : 2^(w-f)*P = 2^(w-f)*(P%2^f)+2^f*2^(w-f)*(P/2^f) := by
   conv_lhs => rw [← Nat.mod_add_div P (2^f)]
   ring
  rw [hw, mul_assoc, Nat.add_mul_div_left _ _ hpf, h3]
  ring
include pack_def in
theorem thr_shift {W L J TP : ℕ} {tp : ℕ → ℕ} (hTP : TP = pack W J tp) :
  Nat.shiftLeft TP (Nat.mul L W)
   = pack W (J+2*L) (fun i => if i < L+J then (if i < L then 0 else tp (i-L)) else 0) := by
 rw [hTP]
 show pack W J tp<<<(L*W) = _
 rw [mul_comm L W, pack_shiftLeft pack_def, pack_extend pack_def (by omega : L+J ≤ J+2*L)]
include pack_def in
theorem pack_shiftRight_lanes {w m : ℕ} (n : ℕ) {x : ℕ → ℕ} (hx : ∀ j < m, x j < 2^w) :
  pack w (m+n) x>>>(w*m) = pack w n (fun j => x (m+j)) := by
 rw [pack_split pack_def, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
  Nat.div_eq_of_lt (pack_lt pack_def hx), zero_add]
include pack_def in
theorem pack_mod_lanes {w m : ℕ} (n : ℕ) {x : ℕ → ℕ} (hx : ∀ j < m, x j < 2^w) :
  pack w (m+n) x%2^(w*m) = pack w m x := by
 rw [pack_split pack_def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt pack_def hx)]
include pack_def lane_def in
theorem lane_pack {w J : ℕ} {x : ℕ → ℕ} (hx : ∀ j < J, x j < 2^w) {j : ℕ} (hj : j < J) :
  lane w (pack w J x) j = x j := by
 induction J with
 | zero => omega
 | succ J ih =>
  have hlt := pack_lt pack_def (fun i hi => hx i (Nat.lt_succ_of_lt hi))
  rw [pack_succ pack_def]
  simp only [lane_def]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjJ | rfl
  ·
   have e : x J*2^(w*J) = 2^(w*j)*(2^w*(x J*2^(w*(J-j-1)))) := by
    have : w*J = w*j+(w+w*(J-j-1)) := by
     have : J = j+(1+(J-j-1)) := by omega
     nth_rewrite 1 [this]; ring
    rw [this, pow_add, pow_add]; ring
   rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
   have h := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi)) hjJ
   rw [lane_def] at h
   exact h
  ·
   rw [mul_comm (x j), Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
   exact Nat.mod_eq_of_lt (hx j (Nat.lt_succ_self j))
include pack_def lane_def in
theorem pack_lane {w J X : ℕ} (hX : X < 2^(w*J)) : pack w J (lane w X) = X := by
 induction J generalizing X with
 | zero =>
  simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at hX
  simp [pack_def, hX]
 | succ J ih =>
  rw [pack_succ' pack_def]
  have h1 : lane w X 0 = X%2^w := by simp [lane_def]
  have h2 : ∀ j, lane w X (j+1) = lane w (X/2^w) j := by
   intro j
   simp only [lane_def]
   rw [Nat.div_div_eq_div_mul, Nat.mul_succ, pow_add, mul_comm (2^w)]
  have h3 : X/2^w < 2^(w*J) := by
   rw [Nat.div_lt_iff_lt_mul (by positivity)]
   have : 2^(w*(J+1)) = 2^(w*J)*2^w := by rw [Nat.mul_succ, pow_add]
   rwa [this] at hX
  rw [h1, pack_congr pack_def (fun j _ => h2 j), ih h3]
  exact Nat.mod_add_div X (2^w)
include pack_def lane_def in
theorem testBit_pack {w J : ℕ} {x : ℕ → ℕ} (hx : ∀ j < J, x j < 2^w) {i b : ℕ} (hi : i < J)
  (hb : b < w) : (pack w J x).testBit (w*i+b) = (x i).testBit b := by
 have h := lane_pack pack_def lane_def hx hi
 rw [lane_def] at h
 rw [← h, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hb, Bool.true_and,
  add_comm]
end
section
variable {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
include lane_def in
theorem lane_lt {w : ℕ} (X j : ℕ) : lane w X j < 2^w := by
 rw [lane_def]; exact Nat.mod_lt _ (by positivity)
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
include pack_def ones_def in
theorem ones_eq {w : ℕ} (hw : 0 < w) (J : ℕ) : ones w J = (2^(w*J)-1)/(2^w-1) := by
 have h2 : 2 ≤ 2^w := by
  calc
   2 = 2^1 := by norm_num
   _ ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
 have key : (2^w-1)*ones w J = 2^(w*J)-1 := by
  induction J with
  | zero => simp [ones_def, pack_def]
  | succ J ih =>
   simp only [ones_def] at ih ⊢
   rw [pack_succ pack_def, Nat.mul_add, ih, one_mul, Nat.mul_succ, pow_add, Nat.sub_one_mul]
   have h3 : 1 ≤ 2^(w*J) := Nat.one_le_two_pow
   have h4 : 2^(w*J) ≤ 2^w*2^(w*J) := Nat.le_mul_of_pos_left _ (by positivity)
   rw [mul_comm (2^(w*J)) (2^w)]
   omega
 rw [← key, Nat.mul_div_cancel_left _ (by omega)]
include pack_def ones_def in
theorem ones_succ' (w J : ℕ) : ones w (J+1) = 1+2^w*ones w J := by
 rw [ones_def, ones_def, pack_succ' pack_def]
include pack_def ones_def in
theorem const_mul_ones (w J c : ℕ) : c*ones w J = pack w J (fun _ => c) := by
 rw [ones_def, pack_mul pack_def]
 exact pack_congr pack_def (fun j _ => by rw [mul_one])
include pack_def ones_def in
theorem pack_shiftRight_mask {w J f : ℕ} (hf : f ≤ w) {x : ℕ → ℕ} (hx : ∀ j < J, x j < 2^w) :
  (pack w J x>>>f)&&&((2^(w-f)-1)*ones w J) = pack w J (fun j => x j/2^f) := by
 induction J generalizing x with
 | zero => simp [pack_zero pack_def, ones_def]
 | succ J ih =>
  have hw : 2^w = 2^f*2^(w-f) := by rw [← pow_add, Nat.add_sub_cancel' hf]
  have hpf : 0 < 2^f := by positivity
  have hpw : 0 < 2^(w-f) := by positivity
  have ha := hx 0 (Nat.succ_pos J)
  have hih := ih (fun j hj => hx (j+1) (Nat.succ_lt_succ hj))
  rw [pack_succ' pack_def w J x, pack_succ' pack_def w J (fun j => x j/2^f), ones_succ' pack_def ones_def, Nat.mul_add, mul_one,
   Nat.shiftRight_eq_div_pow] at *
  generalize pack w J (fun j => x (j+1)) = A at hih ⊢
  have e1 : (x 0+2^w*A)/2^f
    = (x 0/2^f+2^(w-f)*(A%2^f))+2^w*(A/2^f) := by
   have h1 : x 0+2^w*A = x 0+2^f*(2^(w-f)*A) := by rw [hw]; ring
   rw [h1, Nat.add_mul_div_left _ _ hpf]
   have h2 : A = 2^f*(A/2^f)+A%2^f := (Nat.div_add_mod A (2^f)).symm
   nth_rewrite 1 [h2]
   rw [hw]; ring
  have hc : x 0/2^f+2^(w-f)*(A%2^f) < 2^w := by
   have h1 : x 0/2^f < 2^(w-f) := by
    rw [Nat.div_lt_iff_lt_mul hpf, mul_comm, ← hw]; exact ha
   have h2 : A%2^f+1 ≤ 2^f := Nat.mod_lt _ hpf
   have h3 := Nat.mul_le_mul_left (2^(w-f)) h2
   rw [hw]
   nlinarith
  have hμ : 2^(w-f)-1 < 2^w := by
   have : 2^(w-f) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le w f)
   omega
  have e2 : (2^(w-f)-1)*(2^w*ones w J) = 2^w*((2^(w-f)-1)*ones w J) := by ring
  rw [e1, e2, land_split _ _ hc hμ, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
   Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul hpf, mul_comm, ← hw]; exact ha)]
  rw [hih]
include pack_def ones_def in
theorem land_ones {W : ℕ} (hW : 0 < W) : ∀ (J X : ℕ),
  X&&&ones W J = pack W J (fun j => X/2^(W*j)%2) := by
 intro J
 induction J with
 | zero => intro X; rw [ones_def, pack_zero pack_def, pack_zero pack_def, Nat.and_zero]
 | succ J ih =>
  intro X
  have h1 : (1 : ℕ) < 2^W := Nat.one_lt_two_pow (by omega)
  have h2 : X%2^W < 2^W := Nat.mod_lt _ (by positivity)
  have h3 : X%2^W%2 = X%2 :=
   Nat.mod_mod_of_dvd X (dvd_pow_self 2 (by omega))
  rw [ones_succ' pack_def ones_def, pack_succ' pack_def]
  nth_rewrite 1 [← Nat.mod_add_div X (2^W)]
  rw [land_split _ _ h2 h1, ih (X/2^W), Nat.and_one_is_mod, h3, Nat.mul_zero, pow_zero,
   Nat.div_one]
  congr 2
  refine pack_congr pack_def (fun j _ => ?_)
  rw [Nat.div_div_eq_div_mul, Nat.mul_succ, pow_add, mul_comm (2^W)]
include pack_def ones_def in
theorem ones_testBit {W : ℕ} (hW : 0 < W) : ∀ (J j : ℕ), j < J → (ones W J).testBit (W*j) = true := by
 intro J
 induction J with
 | zero => intro j hj; omega
 | succ J ih =>
  intro j hj
  have h1 : (1 : ℕ) < 2^W := Nat.one_lt_two_pow (by omega)
  rw [ones_succ' pack_def ones_def, add_comm, Nat.testBit_two_pow_mul_add _ h1]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  ·
   rw [Nat.mul_zero, if_pos hW]; rfl
  ·
   rw [if_neg (not_lt.mpr (Nat.le_mul_of_pos_right W hj0)), ← Nat.mul_sub_one]
   exact ih (j-1) (by omega)
include pack_def ones_def in
theorem pack_shr_land {w J f : ℕ} (hf : f ≤ w) {x c : ℕ → ℕ} (hx : ∀ j < J, x j < 2^w)
  (hc : ∀ j < J, c j < 2^(w-f)) :
  (pack w J x>>>f)&&&pack w J c = pack w J (fun j => x j/2^f&&&c j) := by
 have hle : 2^(w-f) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le w f)
 have hc' : ∀ j < J, c j < 2^w := fun j hj => lt_of_lt_of_le (hc j hj) hle
 have hm : ∀ j < J, (fun _ : ℕ => 2^(w-f)-1) j < 2^w := by
  intro j _
  have : 0 < 2^(w-f) := by positivity
  beta_reduce
  omega
 have e : pack w J c = ((2^(w-f)-1)*ones w J)&&&pack w J c := by
  rw [const_mul_ones pack_def ones_def, pack_land pack_def hm hc']
  exact pack_congr pack_def (fun j hj => by
   rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hc j hj)])
 rw [e, ← Nat.and_assoc, pack_shiftRight_mask pack_def ones_def hf hx,
  pack_land pack_def (fun j hj => lt_of_le_of_lt (Nat.div_le_self _ _) (hx j hj)) hc']
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
include pack_def bits_def in
theorem bits_succ (w J : ℕ) (p : ℕ → Bool) :
  bits w (J+1) p = bits w J p+(if p J then 1 else 0)*2^(w*J) := by
 rw [bits_def, bits_def, pack_succ pack_def]
include pack_def bits_def in
theorem bits_lt {w : ℕ} (hw : 0 < w) (J : ℕ) (p : ℕ → Bool) : bits w J p < 2^(w*J) := by
 rw [bits_def]
 refine pack_lt pack_def (fun j _ => ?_)
 have : 1 < 2^w := Nat.one_lt_two_pow (by omega)
 split_ifs <;> omega
include pack_def bits_def in
theorem testBit_bits_one (n : ℕ) (c : ℕ → Bool) (i : ℕ) :
  (bits 1 n c).testBit i = (decide (i < n) && c i) := by
 induction n with
 | zero => rw [bits_def, pack_zero pack_def]; simp
 | succ n ih =>
  have hB : bits 1 n c < 2^n := by simpa using bits_lt pack_def bits_def one_pos n c
  have hb0 : (if c n = true then 1 else 0 : ℕ).testBit 0 = c n := by cases c n <;> simp
  have hbk : ∀ k, k ≠ 0 → (if c n = true then 1 else 0 : ℕ).testBit k = false := by
   intro k hk
   have h1 : ¬ (Nat.testBit 1 k = true) :=
    fun h => hk (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
   cases c n
   ·
    simp
   ·
    simpa using h1
  rw [bits_succ pack_def bits_def, one_mul, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ hB]
  by_cases h1 : i < n
  ·
   rw [if_pos h1, ih]; simp [h1, Nat.lt_succ_of_lt h1]
  ·
   rw [if_neg h1]
   rcases Nat.lt_or_ge i (n+1) with h2 | h2
   ·
    have : i = n := by omega
    subst this
    rw [Nat.sub_self, hb0]; simp
   ·
    have h4 : ¬ i < n+1 := by omega
    rw [hbk _ (by omega)]; simp [h4]
include pack_def bits_def in
theorem testBit_bits_imp {W : ℕ} (hW : 0 < W) (c : ℕ → Bool) : ∀ (J m : ℕ),
  (bits W J c).testBit m = true → m%W = 0 ∧ m/W < J ∧ c (m/W) = true := by
 intro J
 induction J with
 | zero => intro m h; rw [bits_def, pack_zero pack_def] at h; simp at h
 | succ J ih =>
  intro m h
  have hB : bits W J c < 2^(W*J) := bits_lt pack_def bits_def hW J c
  rw [bits_succ pack_def bits_def, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ hB] at h
  by_cases h1 : m < W*J
  ·
   rw [if_pos h1] at h
   obtain ⟨a1, a2, a3⟩ := ih m h
   exact ⟨a1, Nat.lt_succ_of_lt a2, a3⟩
  ·
   rw [if_neg h1] at h
   have hc : c J = true := by
    cases hcJ : c J
    ·
     rw [hcJ] at h; simp at h
    ·
     rfl
   rw [hc] at h
   have h0 : m-W*J = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp (by simpa using h)
   have hm : m = W*J := by omega
   subst hm
   exact ⟨Nat.mul_mod_right W J, by rw [Nat.mul_div_cancel_left _ hW]; exact Nat.lt_succ_self J,
    by rw [Nat.mul_div_cancel_left _ hW]; exact hc⟩
include pack_def bits_def in
theorem testBit_bits_shift {W s : ℕ} (hW : 0 < W) (c : ℕ → Bool) (J i : ℕ)
  (h : (bits W J c<<<s).testBit i = true) : ∃ j < J, i = W*j+s ∧ c j = true := by
 rw [Nat.testBit_shiftLeft] at h
 simp only [Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨a1, a2, a3⟩ := testBit_bits_imp pack_def bits_def hW c J (i-s) h.2
 refine ⟨(i-s)/W, a2, ?_, a3⟩
 have := Nat.div_add_mod (i-s) W
 omega
include pack_def bits_def in
theorem disjoint_slot {W SLOT r J X : ℕ} (hW : 0 < W) (hr : SLOT*r < W) (c : ℕ → Bool)
  (hX : ∀ i, X.testBit i = true → i%W ≠ SLOT*r) : X&&&(bits W J c<<<(SLOT*r)) = 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.zero_testBit, Nat.testBit_and]
 cases h1 : X.testBit i
 ·
  rfl
 ·
  cases h2 : (bits W J c<<<(SLOT*r)).testBit i
  ·
   rfl
  ·
   obtain ⟨j, _, hj, _⟩ := testBit_bits_shift pack_def bits_def hW c J i h2
   exfalso
   apply hX i h1
   rw [hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
include pack_def bits_def lastIs_zero lastIs_succ in
theorem borrow_aux {w : ℕ} (hw : 0 < w) {p q : ℕ → Bool} (J : ℕ)
  (hpq : ∀ j < J, ¬ (p j = true ∧ q j = true)) :
  (bits w J q < bits w J p ↔ lastIs p q J = true) ∧
  (bits w J q+2^(w*J)-bits w J p)&&&bits w J q
   = bits w J (fun j => q j && !lastIs p q j) := by
 induction J with
 | zero => simp [bits_def, pack_zero pack_def, lastIs_zero]
 | succ J ih =>
  obtain ⟨ihA, ihB⟩ := ih (fun j hj => hpq j (Nat.lt_succ_of_lt hj))
  have hP := bits_lt pack_def bits_def hw J p
  have hQ := bits_lt pack_def bits_def hw J q
  have hN : 2^(w*(J+1)) = 2^(w*J)*2^w := by rw [Nat.mul_succ, pow_add]
  have hW : 2^w = 2*2^(w-1) := by
   rw [← pow_succ']; congr 1; omega
  have hNpos : 0 < 2^(w*J) := by positivity
  have hWpos : 0 < 2^(w-1) := by positivity
  have hJ := hpq J (Nat.lt_succ_self J)
  rw [bits_succ pack_def bits_def w J p, bits_succ pack_def bits_def w J q, bits_succ pack_def bits_def w J (fun j => q j && !lastIs p q j), hN]
  generalize bits w J p = P at *
  generalize bits w J q = Q at *
  generalize hNdef : 2^(w*J) = N at *
  generalize hVdef : 2^(w-1) = V at *
  rw [hW]
  cases hp : p J <;> cases hq : q J
  ·
   simp only [lastIs_succ, hp, hq, Bool.false_eq_true, if_false, zero_mul, add_zero, Bool.false_and]
   refine ⟨ihA, ?_⟩
   have e : Q+N*(2*V)-P = (Q+N-P)+N*(2*V-1) := by
    have : N*(2*V) = N+N*(2*V-1) := by
     have h1 : 2*V = 1+(2*V-1) := by omega
     nth_rewrite 1 [h1]; ring
    omega
   rw [e, land_add_mul' hNdef _ hQ]
   exact ihB
  ·
   simp only [lastIs_succ, hp, hq, Bool.false_eq_true, if_false, if_true, zero_mul, add_zero, one_mul,
    Bool.true_and]
   refine ⟨⟨fun h => by omega, fun h => by simp at h⟩, ?_⟩
   by_cases hβ : Q < P
   ·
    have hl : lastIs p q J = true := ihA.mp hβ
    simp only [hl, Bool.not_true, Bool.false_eq_true, if_false, zero_mul, add_zero]
    have e1 : Q+N+N*(2*V)-P = (Q+N-P)+N*(2*V) := by omega
    have hlt : Q+N-P < N := by omega
    have h := land_split' hNdef (2*V) 1 hlt hQ
    have h2 : (2*V)&&&1 = 0 := by rw [Nat.and_one_is_mod]; omega
    rw [Nat.mul_one] at h
    rw [e1, h, h2, Nat.mul_zero, Nat.add_zero]
    exact ihB
   ·
    have hl : lastIs p q J = false := by
     cases h : lastIs p q J
     ·
      rfl
     ·
      exact absurd (ihA.mpr h) hβ
    simp only [hl, Bool.not_false, if_true, one_mul]
    have e1 : Q+N+N*(2*V)-P = (Q-P)+N*(1+2*V) := by
     have : N*(1+2*V) = N+N*(2*V) := by ring
     omega
    have e2 : Q+N-P = (Q-P)+N*1 := by omega
    have hlt : Q-P < N := by omega
    have h := land_split' hNdef (1+2*V) 1 hlt hQ
    have h2 : (1+2*V)&&&1 = 1 := by rw [Nat.and_one_is_mod]; omega
    have h3 := land_add_mul' (X := Q-P) hNdef 1 hQ
    rw [← e2, ihB] at h3
    rw [Nat.mul_one] at h
    rw [e1, h, h2, Nat.mul_one, ← h3]
  ·
   simp only [lastIs_succ, hp, hq, Bool.false_eq_true, if_false, if_true, zero_mul, add_zero, one_mul,
    Bool.false_and]
   refine ⟨⟨fun _ => trivial, fun _ => by omega⟩, ?_⟩
   have e : Q+N*(2*V)-(P+N) = (Q+N-P)+N*(2*V-2) := by
    have : N*(2*V) = N+N+N*(2*V-2) := by
     have h1 : 2*V = 2+(2*V-2) := by omega
     nth_rewrite 1 [h1]; ring
    omega
   rw [e, land_add_mul' hNdef _ hQ]
   exact ihB
  ·
   exact absurd ⟨hp, hq⟩ hJ
include pack_def bits_def lastIs_zero lastIs_succ in
theorem bits_borrow {w J : ℕ} (hw : 0 < w) {p q : ℕ → Bool} (hpq : ∀ j < J, ¬ (p j ∧ q j)) :
  (bits w J q+2^(w*J)-bits w J p)&&&bits w J q
   = bits w J (fun j => q j && !lastIs p q j) :=
 (borrow_aux pack_def bits_def lastIs_zero lastIs_succ hw J hpq).2
end
section
variable {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
include lastIs_zero lastIs_succ altCount_def in
theorem altCount_succ (p q : ℕ → Bool) (J : ℕ) :
  altCount p q (J+1) = altCount p q J
   + (if q J = true ∧ lastIs p q J = true then 1 else 0)
   + (if p J = true ∧ lastIs q p J = true then 1 else 0) := by
 simp only [altCount_def]
 rw [range_add_one, filter_insert, filter_insert]
 have h1 : J ∉ (range J).filter (fun j => q j = true ∧ lastIs p q j = true) := by
  simp
 have h2 : J ∉ (range J).filter (fun j => p j = true ∧ lastIs q p j = true) := by
  simp
 split_ifs <;> simp [card_insert_of_notMem, h1, h2] <;> omega
end
section
variable {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
include lastIs_zero lastIs_succ in
theorem lastIs_false_of_first {p q : ℕ → Bool} {j0 : ℕ}
  (hfirst : ∀ i < j0, p i = false ∧ q i = false) : ∀ j ≤ j0, lastIs p q j = false := by
 intro j
 induction j with
 | zero => intro _; exact lastIs_zero p q
 | succ j ih =>
  intro hj
  have h := hfirst j (by omega)
  simp [lastIs_succ, h.1, h.2, ih (by omega)]
end
section
variable {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
include lastIs_zero lastIs_succ altCount_def in
theorem altCount_first {p q : ℕ → Bool} {j0 : ℕ}
  (hfirst : ∀ i < j0, p i = false ∧ q i = false) : altCount p q (j0+1) = 0 := by
 have hfirst' : ∀ i < j0, q i = false ∧ p i = false := fun i hi => ⟨(hfirst i hi).2, (hfirst i hi).1⟩
 simp only [altCount_def]
 rw [Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero, filter_eq_empty_iff, filter_eq_empty_iff]
 constructor
 ·
  intro j hj h
  rw [lastIs_false_of_first lastIs_zero lastIs_succ hfirst j (by have := mem_range.mp hj; omega)] at h
  exact absurd h.2 (by simp)
 ·
  intro j hj h
  rw [lastIs_false_of_first lastIs_zero lastIs_succ hfirst' j (by have := mem_range.mp hj; omega)] at h
  exact absurd h.2 (by simp)
include lastIs_zero lastIs_succ altCount_def in
theorem alt_exists_aux {p q : ℕ → Bool} {j0 : ℕ} (h0 : p j0 = true ∨ q j0 = true)
  (hfirst : ∀ i < j0, p i = false ∧ q i = false) (J : ℕ) (hJ : j0+1 ≤ J)
  (hpq : ∀ j < J, ¬ (p j ∧ q j)) :
  ∃ f : ℕ → ℕ, f 0 = j0 ∧ (∀ i < altCount p q J, f i < f (i+1)) ∧
   (∀ i ≤ altCount p q J, f i < J) ∧
   (∀ i ≤ altCount p q J, (if (i%2 == 0) == p j0 then p (f i) else q (f i)) = true) ∧
   lastIs p q J = p (f (altCount p q J)) ∧ lastIs q p J = q (f (altCount p q J)) := by
 induction J, hJ using Nat.le_induction with
 | base =>
  have hd := hpq j0 (Nat.lt_succ_self j0)
  have hfirst' : ∀ i < j0, q i = false ∧ p i = false :=
   fun i hi => ⟨(hfirst i hi).2, (hfirst i hi).1⟩
  refine ⟨fun _ => j0, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
   rw [altCount_first lastIs_zero lastIs_succ altCount_def hfirst]; intro i hi; omega
  ·
   intro i _; exact Nat.lt_succ_self j0
  ·
   intro i hi
   rw [altCount_first lastIs_zero lastIs_succ altCount_def hfirst] at hi
   have : i = 0 := by omega
   subst this
   rcases h0 with h | h
   ·
    simp [h]
   ·
    have hp : p j0 = false := by
     cases hp : p j0
     ·
      rfl
     ·
      exact absurd ⟨hp, h⟩ hd
    simp [h, hp]
  ·
   have hl := lastIs_false_of_first lastIs_zero lastIs_succ hfirst j0 le_rfl
   rcases h0 with h | h
   ·
    simp [lastIs_succ, h]
   ·
    have hp : p j0 = false := by
     cases hp : p j0
     ·
      rfl
     ·
      exact absurd ⟨hp, h⟩ hd
    simp [lastIs_succ, h, hp]
  ·
   have hl := lastIs_false_of_first lastIs_zero lastIs_succ hfirst' j0 le_rfl
   rcases h0 with h | h
   ·
    have hq : q j0 = false := by
     cases hq : q j0
     ·
      rfl
     ·
      exact absurd ⟨h, hq⟩ hd
    simp [lastIs_succ, h, hq]
   ·
    simp [lastIs_succ, h]
 | succ J hJ ih =>
  obtain ⟨f, hf0, hinc, hlt, hcls, hlp, hlq⟩ := ih (fun j hj => hpq j (Nat.lt_succ_of_lt hj))
  have hdJ := hpq J (Nat.lt_succ_self J)
  have hda := hpq (f (altCount p q J)) (Nat.lt_succ_of_lt (hlt _ le_rfl))
  have hca := hcls (altCount p q J) le_rfl
  rw [altCount_succ lastIs_zero lastIs_succ altCount_def]
  cases hp : p J <;> cases hq : q J
  ·
   simp only [hp, hq, Bool.false_eq_true, false_and, if_false, add_zero]
   refine ⟨f, hf0, hinc, fun i hi => Nat.lt_succ_of_lt (hlt i hi), hcls, ?_, ?_⟩
   ·
    simp [lastIs_succ, hp, hq, hlp]
   ·
    simp [lastIs_succ, hp, hq, hlq]
  ·
   cases hl : lastIs p q J
   ·
    simp only [hp, hq, hl, Bool.false_eq_true, false_and, and_false, if_false, add_zero]
    have hpa : p (f (altCount p q J)) = false := by rw [← hlp, hl]
    have hqa : q (f (altCount p q J)) = true := by
     by_cases hc : ((altCount p q J%2 == 0) == p j0) = true
     ·
      rw [if_pos hc, hpa] at hca; exact absurd hca (by simp)
     ·
      rw [if_neg hc] at hca; exact hca
    refine ⟨f, hf0, hinc, fun i hi => Nat.lt_succ_of_lt (hlt i hi), hcls, ?_, ?_⟩
    ·
     simp [lastIs_succ, hp, hq, hpa]
    ·
     simp [lastIs_succ, hp, hq, hqa]
   ·
    simp only [hp, hq, hl, Bool.false_eq_true, false_and, and_self, if_true, if_false, add_zero]
    have hpa : p (f (altCount p q J)) = true := by rw [← hlp, hl]
    have hqa : q (f (altCount p q J)) = false := by
     cases h : q (f (altCount p q J))
     ·
      rfl
     ·
      exact absurd ⟨hpa, h⟩ hda
    have hc : ((altCount p q J%2 == 0) == p j0) = true := by
     by_cases hc : ((altCount p q J%2 == 0) == p j0) = true
     ·
      exact hc
     ·
      rw [if_neg hc, hqa] at hca; exact absurd hca (by simp)
    refine ⟨Function.update f (altCount p q J+1) J, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
     rw [Function.update_of_ne (by omega)]; exact hf0
    ·
     intro i hi
     rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
     ·
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hinc i h
     ·
      subst h
      rw [Function.update_self, Function.update_of_ne (by omega)]
      exact hlt _ le_rfl
    ·
     intro i hi
     by_cases h : i = altCount p q J+1
     ·
      subst h; rw [Function.update_self]; exact Nat.lt_succ_self J
     ·
      rw [Function.update_of_ne h]; exact Nat.lt_succ_of_lt (hlt i (by omega))
    ·
     intro i hi
     by_cases h : i = altCount p q J+1
     ·
      subst h
      rw [Function.update_self, hp, hq]
      have h2 : (((altCount p q J+1)%2 == 0) == p j0) = false := parity_flip_true hc
      rw [h2]; rfl
     ·
      rw [Function.update_of_ne h]; exact hcls i (by omega)
    ·
     rw [Function.update_self]; simp [lastIs_succ, hp, hq]
    ·
     rw [Function.update_self]; simp [lastIs_succ, hp, hq]
  ·
   cases hl : lastIs q p J
   ·
    simp only [hp, hq, hl, Bool.false_eq_true, false_and, and_false, if_false, add_zero]
    have hqa : q (f (altCount p q J)) = false := by rw [← hlq, hl]
    have hpa : p (f (altCount p q J)) = true := by
     by_cases hc : ((altCount p q J%2 == 0) == p j0) = true
     ·
      rw [if_pos hc] at hca; exact hca
     ·
      rw [if_neg hc, hqa] at hca; exact absurd hca (by simp)
    refine ⟨f, hf0, hinc, fun i hi => Nat.lt_succ_of_lt (hlt i hi), hcls, ?_, ?_⟩
    ·
     simp [lastIs_succ, hp, hq, hpa]
    ·
     simp [lastIs_succ, hp, hq, hqa]
   ·
    simp only [hp, hq, hl, Bool.false_eq_true, false_and, and_self, if_true, if_false, add_zero,
     zero_add]
    have hqa : q (f (altCount p q J)) = true := by rw [← hlq, hl]
    have hpa : p (f (altCount p q J)) = false := by
     cases h : p (f (altCount p q J))
     ·
      rfl
     ·
      exact absurd ⟨h, hqa⟩ hda
    have hc : ((altCount p q J%2 == 0) == p j0) = false := by
     by_cases hc : ((altCount p q J%2 == 0) == p j0) = true
     ·
      rw [if_pos hc, hpa] at hca; exact absurd hca (by simp)
     ·
      exact Bool.eq_false_iff.mpr hc
    refine ⟨Function.update f (altCount p q J+1) J, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
     rw [Function.update_of_ne (by omega)]; exact hf0
    ·
     intro i hi
     rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
     ·
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hinc i h
     ·
      subst h
      rw [Function.update_self, Function.update_of_ne (by omega)]
      exact hlt _ le_rfl
    ·
     intro i hi
     by_cases h : i = altCount p q J+1
     ·
      subst h; rw [Function.update_self]; exact Nat.lt_succ_self J
     ·
      rw [Function.update_of_ne h]; exact Nat.lt_succ_of_lt (hlt i (by omega))
    ·
     intro i hi
     by_cases h : i = altCount p q J+1
     ·
      subst h
      rw [Function.update_self, hp, hq]
      have h2 : (((altCount p q J+1)%2 == 0) == p j0) = true := parity_flip_false hc
      rw [h2]; rfl
     ·
      rw [Function.update_of_ne h]; exact hcls i (by omega)
    ·
     rw [Function.update_self]; simp [lastIs_succ, hp, hq]
    ·
     rw [Function.update_self]; simp [lastIs_succ, hp, hq]
  ·
   exact absurd ⟨hp, hq⟩ hdJ
include lastIs_zero lastIs_succ altCount_def in
theorem alt_exists {p q : ℕ → Bool} {J j0 : ℕ} (hpq : ∀ j < J, ¬ (p j ∧ q j)) (hj0 : j0 < J)
  (h0 : p j0 = true ∨ q j0 = true) (hfirst : ∀ i < j0, p i = false ∧ q i = false) :
  ∃ f : ℕ → ℕ, f 0 = j0 ∧ (∀ i < altCount p q J, f i < f (i+1)) ∧
   (∀ i ≤ altCount p q J, f i < J) ∧
   ∀ i ≤ altCount p q J, (if (i%2 == 0) == p j0 then p (f i) else q (f i)) = true := by
 obtain ⟨f, h1, h2, h3, h4, -, -⟩ := alt_exists_aux lastIs_zero lastIs_succ altCount_def h0 hfirst J hj0 hpq
 exact ⟨f, h1, h2, h3, h4⟩
include lastIs_zero lastIs_succ altCount_def in
theorem positions_of_count {N posA posB n : ℕ} {sA : Bool} {P Q : ℕ} (hAB : posA ≤ posB)
  (hB : posB < N) (hdis : P&&&Q = 0)
  (hbit : (sA = true → P.testBit posA = true) ∧ (sA = false → Q.testBit posA = true))
  (hcnt : altCount (fun i => (P&&&(2^(posB+1)-2^posA)).testBit i)
   (fun i => (Q&&&(2^(posB+1)-2^posA)).testBit i) N = n) :
  ∃ f : ℕ → ℕ, f 0 = posA ∧ (∀ k < n, f k < f (k+1)) ∧ (∀ k ≤ n, posA ≤ f k ∧ f k ≤ posB) ∧
   ∀ k ≤ n, (if (k%2 == 0) == sA then P.testBit (f k) else Q.testBit (f k)) = true := by
 have tb : ∀ X i : ℕ, (X&&&(2^(posB+1)-2^posA)).testBit i
   = (X.testBit i && decide (posA ≤ i ∧ i < posB+1)) := by
  intro X i
  rw [Nat.testBit_and, testBit_range_mask (by omega)]
 have hsub : ∀ X i : ℕ, (X&&&(2^(posB+1)-2^posA)).testBit i = true →
   X.testBit i = true ∧ posA ≤ i ∧ i ≤ posB := by
  intro X i h
  rw [tb] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, by omega⟩
 have hpq : ∀ i < N, ¬ ((fun i => (P&&&(2^(posB+1)-2^posA)).testBit i) i = true ∧
   (fun i => (Q&&&(2^(posB+1)-2^posA)).testBit i) i = true) := by
  intro i _ h
  have h1 := (hsub P i h.1).1
  have h2 := (hsub Q i h.2).1
  have h0 : (P&&&Q).testBit i = false := by rw [hdis]; simp
  rw [Nat.testBit_and, h1, h2] at h0
  exact absurd h0 (by simp)
 have hin : ∀ X : ℕ, X.testBit posA = true →
   (X&&&(2^(posB+1)-2^posA)).testBit posA = true := by
  intro X h
  rw [tb, h]
  have : posA ≤ posA ∧ posA < posB+1 := ⟨le_rfl, by omega⟩
  simp [this]
 have hfirst : ∀ i < posA, (fun i => (P&&&(2^(posB+1)-2^posA)).testBit i) i = false ∧
   (fun i => (Q&&&(2^(posB+1)-2^posA)).testBit i) i = false := by
  intro i hi
  have : ¬ (posA ≤ i ∧ i < posB+1) := by omega
  constructor <;> · beta_reduce; rw [tb, decide_eq_false this, Bool.and_false]
 have hcls : (P&&&(2^(posB+1)-2^posA)).testBit posA = sA ∧
   ((P&&&(2^(posB+1)-2^posA)).testBit posA = true ∨
    (Q&&&(2^(posB+1)-2^posA)).testBit posA = true) := by
  cases sA
  ·
   have hq := hin Q (hbit.2 rfl)
   refine ⟨?_, Or.inr hq⟩
   by_contra hne
   have hp : (P&&&(2^(posB+1)-2^posA)).testBit posA = true := by
    cases h : (P&&&(2^(posB+1)-2^posA)).testBit posA
    ·
     exact absurd h hne
    ·
     rfl
   exact hpq posA (by omega) ⟨hp, hq⟩
  ·
   have hp := hin P (hbit.1 rfl)
   exact ⟨hp, Or.inl hp⟩
 obtain ⟨f, hf0, hinc, hfl, hfc⟩ := alt_exists lastIs_zero lastIs_succ altCount_def (J := N) (j0 := posA) hpq (by omega) hcls.2 hfirst
 rw [hcnt] at hinc hfl hfc
 refine ⟨f, hf0, hinc, fun k hk => ?_, fun k hk => ?_⟩
 ·
  have h := hfc k hk
  beta_reduce at h
  rw [hcls.1] at h
  split_ifs at h with hc'
  ·
   exact (hsub P _ h).2
  ·
   exact (hsub Q _ h).2
 ·
  have h := hfc k hk
  beta_reduce at h
  rw [hcls.1] at h
  split_ifs at h with hc'
  ·
   rw [if_pos hc']; exact (hsub P _ h).1
  ·
   rw [if_neg hc']; exact (hsub Q _ h).1
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
include conv_def in
theorem conv_succ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ) :
  conv J (M+1) x y p
   = conv J M x y p+(if M ≤ p ∧ p-M < J then x (p-M)*y M else 0) := by
 simp only [conv_def]; rw [sum_range_succ]
include conv_def in
theorem conv_eq_zero {J M : ℕ} (x y : ℕ → ℕ) {p : ℕ} (h : J+M ≤ p+1) : conv J M x y p = 0 := by
 simp only [conv_def]
 refine sum_eq_zero (fun q hq => if_neg ?_)
 have := mem_range.mp hq
 omega
include conv_def in
theorem conv_interior {J M : ℕ} (x y : ℕ → ℕ) {p : ℕ} (h1 : M ≤ p+1) (h2 : p < J) :
  conv J M x y p = ∑ q ∈ range M, x (p-q)*y q := by
 simp only [conv_def]
 refine sum_congr rfl (fun q hq => if_pos ?_)
 have := mem_range.mp hq
 omega
include conv_def in
theorem conv_le {J M B : ℕ} {x : ℕ → ℕ} (y : ℕ → ℕ) (hx : ∀ j < J, x j ≤ B) (p : ℕ) :
  conv J M x y p ≤ B * ∑ q ∈ range M, y q := by
 simp only [conv_def]
 rw [mul_sum]
 refine sum_le_sum (fun q _ => ?_)
 split_ifs with h
 ·
  exact Nat.mul_le_mul_right _ (hx _ h.2)
 ·
  exact Nat.zero_le _
include pack_def conv_def in
theorem pack_mul_pack (w J M : ℕ) (x y : ℕ → ℕ) :
  pack w J x*pack w M y = pack w (J+M) (conv J M x y) := by
 induction M with
 | zero =>
  rw [pack_zero pack_def, mul_zero]
  exact ((pack_congr pack_def (y := fun _ => 0) (fun p _ => by simp [conv_def])).trans
   (pack_const_zero pack_def w (J+0))).symm
 | succ M ih =>
  have e1 := pack_shiftLeft pack_def w J M (fun j => y M*x j)
  rw [← pack_mul pack_def, Nat.shiftLeft_eq] at e1
  beta_reduce at e1
  have e2 : pack w J x*(y M*2^(w*M)) = y M*pack w J x*2^(w*M) := by ring
  rw [pack_succ pack_def, mul_add, ih, e2, e1, pack_extend pack_def (Nat.le_succ (J+M)),
   pack_extend pack_def (J := M+J) (J' := J+M+1) (by omega), pack_add pack_def]
  refine pack_congr pack_def (fun p hp => ?_)
  beta_reduce
  rw [conv_succ conv_def]
  by_cases h1 : p < J+M
  ·
   rw [if_pos h1, if_pos (by omega)]
   by_cases h2 : p < M
   ·
    rw [if_pos h2, if_neg (by omega)]
   ·
    rw [if_neg h2, if_pos (by omega), mul_comm]
  ·
   rw [if_neg h1, if_neg (by omega), if_neg (by omega), conv_eq_zero conv_def x y (by omega)]
end
section
variable {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
include lagW_def in
theorem eval_basis_eq (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ) :
  (Lagrange.basis (range n) v i).eval x = lagW n v x i := by
 rw [lagW_def]
 unfold Lagrange.basis Lagrange.basisDivisor
 rw [Polynomial.eval_prod]
 refine prod_congr rfl (fun j _ => ?_)
 simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
 rw [div_eq_inv_mul]
include lagW_def in
theorem lagrange_real {n : ℕ} {v : ℕ → ℝ} (hv : Set.InjOn v (range n : Finset ℕ)) {a b x : ℝ}
  (hab : ∀ i < n, a ≤ v i ∧ v i ≤ b) (hx : a ≤ x ∧ x ≤ b) {g : ℝ → ℝ}
  (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
  ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧ g x - ∑ i ∈ range n, g (v i)*lagW n v x i
   = iteratedDeriv n g ξ/n.factorial * ∏ i ∈ range n, (x-v i) := by
 set P := Lagrange.interpolate (range n) v (fun i => g (v i)) with hP
 set W := Lagrange.nodal (range n) v with hW
 have hPx : ∀ t, P.eval t = ∑ i ∈ range n, g (v i)*lagW n v t i := by
  intro t
  rw [hP, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_basis_eq lagW_def]
 have hWx : W.eval x = ∏ i ∈ range n, (x-v i) := Lagrange.eval_nodal
 rw [← hPx, ← hWx]
 by_cases hnode : ∃ i < n, x = v i
 ·
  obtain ⟨i, hi, rfl⟩ := hnode
  refine ⟨v i, hx.1, hx.2, ?_⟩
  rw [hP, Lagrange.eval_interpolate_at_node _ hv (mem_range.mpr hi), hW,
   Lagrange.eval_nodal_at_node (mem_range.mpr hi), sub_self, mul_zero]
 ·
  push Not at hnode
  have hW0 : W.eval x ≠ 0 :=
   Lagrange.eval_nodal_not_at_node (fun i hi => hnode i (mem_range.mp hi))
  set c := (g x-P.eval x)/W.eval x with hc
  set Q := P+Polynomial.C c*W with hQ
  have hQc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => Q.eval t) := by
   simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) Q ((⊤ : ℕ∞) : WithTop ℕ∞)
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g-fun t => Q.eval t) := hg.sub hQc
  have hcard : n+1 ≤ (insert x ((range n).image v)).card := by
   rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hv, card_range]
   intro hmem
   obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hmem
   exact hnode i (mem_range.mp hi) hix.symm
  obtain ⟨ξ, h1, h2, h3⟩ := rolle_card n _ hh (insert x ((range n).image v)) a b
   (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    ·
     refine ⟨hx.1, hx.2, ?_⟩
     rw [Pi.sub_apply, hQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hc]
     field_simp
     ring
    ·
     obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
     refine ⟨(hab i (mem_range.mp hi)).1, (hab i (mem_range.mp hi)).2, ?_⟩
     rw [Pi.sub_apply, hQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hP,
      Lagrange.eval_interpolate_at_node _ hv hi, hW, Lagrange.eval_nodal_at_node hi]
     ring) hcard
  refine ⟨ξ, h1, h2, ?_⟩
  have hdeg : Polynomial.derivative^[n] P = 0 := by
   apply Polynomial.iterate_derivative_eq_zero_of_degree_lt
   have := Lagrange.degree_interpolate_lt (r := fun i => g (v i)) hv
   rwa [card_range] at this
  have hnat : W.natDegree = n := by rw [hW, Lagrange.natDegree_nodal, card_range]
  have hmon := iterate_derivative_monic (Lagrange.nodal_monic (s := range n) (v := v))
  rw [← hW, hnat] at hmon
  have hnt : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
   exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  rw [iteratedDeriv_sub (hg.contDiffAt.of_le hnt) (hQc.contDiffAt.of_le hnt),
   iteratedDeriv_poly, hQ, iterate_map_add, Polynomial.iterate_derivative_C_mul,
   hdeg, hmon, zero_add] at h3
  beta_reduce at h3
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C] at h3
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have h4 : c = iteratedDeriv n g ξ/n.factorial := by
   field_simp
   linarith
  rw [← h4, hc]
  field_simp
include lagW_def in
theorem lagrange_complex {n : ℕ} {v : ℕ → ℝ} (hv : Set.InjOn v (range n : Finset ℕ)) {a b x : ℝ}
  (hab : ∀ i < n, a ≤ v i ∧ v i ≤ b) (hx : a ≤ x ∧ x ≤ b) {F : ℝ → ℂ}
  (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) {M : ℝ}
  (hM : ∀ ξ, a ≤ ξ → ξ ≤ b → ‖iteratedDeriv n F ξ‖ ≤ M) :
  ‖F x - ∑ i ∈ range n, F (v i)*(lagW n v x i : ℂ)‖
   ≤ M/n.factorial * |∏ i ∈ range n, (x-v i)| := by
 have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx.1 hx.2)
 set e := F x - ∑ i ∈ range n, F (v i)*(lagW n v x i : ℂ) with he
 by_cases h0 : e = 0
 ·
  rw [h0, norm_zero]; positivity
 ·
  have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  set u : ℂ := (starRingEnd ℂ) e/(‖e‖ : ℂ) with hu
  have hun : ‖u‖ = 1 := by
   rw [hu, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hne]
  have hue : u*e = (‖e‖ : ℂ) := by
   rw [hu, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (by exact_mod_cast hne)]
   norm_cast
   ring
  have hgc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (u*F t).re) :=
   Complex.reCLM.contDiff.comp (contDiff_const.mul hF)
  obtain ⟨ξ, h1, h2, h3⟩ := lagrange_real lagW_def hv hab hx hgc
  have hl : (u*F x).re - ∑ i ∈ range n, (u*F (v i)).re*lagW n v x i = ‖e‖ := by
   have : (u*e).re = ‖e‖ := by rw [hue, Complex.ofReal_re]
   rw [← this, he, mul_sub, Complex.sub_re, mul_sum, Complex.re_sum]
   congr 1
   refine sum_congr rfl (fun i _ => ?_)
   rw [← mul_assoc, Complex.re_mul_ofReal]
  rw [hl, iteratedDeriv_re_const_mul hF u] at h3
  beta_reduce at h3
  have h4 : |(u*iteratedDeriv n F ξ).re| ≤ M := by
   refine (Complex.abs_re_le_norm _).trans ?_
   rw [norm_mul, hun, one_mul]
   exact hM ξ h1 h2
  have hf : (0 : ℝ) < n.factorial := by positivity
  calc
   ‖e‖ = |(u*iteratedDeriv n F ξ).re/n.factorial * ∏ i ∈ range n, (x-v i)| := by
    rw [← h3, abs_of_nonneg (norm_nonneg _)]
   _ = |(u*iteratedDeriv n F ξ).re| / n.factorial * |∏ i ∈ range n, (x-v i)| := by
    rw [abs_mul, abs_div, abs_of_pos hf]
   _ ≤ M/n.factorial * |∏ i ∈ range n, (x-v i)| := by gcongr
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
include pack_def lane_def bits_def in
theorem bits_one_testBit {n X : ℕ} (hX : X < 2^n) : bits 1 n (fun i => X.testBit i) = X := by
 rw [bits_def]
 refine (pack_congr pack_def (fun i _ => ?_)).trans (pack_lane pack_def lane_def (w := 1) (by rwa [one_mul]))
 rw [lane_def, Nat.testBit_eq_decide_div_mod_eq, one_mul, pow_one]
 rcases Nat.mod_two_eq_zero_or_one (X/2^i) with h | h <;> simp [h]
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
include pack_def lane_def ones_def in
theorem const_bytes {w8 J c : ℕ} (hc : c < 2^(8*w8)) :
  ones (8*w8) J*c = pack 8 (w8*J) (fun i => c/2^(8*(i%w8))%2^8) := by
 rw [mul_comm, const_mul_ones pack_def ones_def, ← pack_regroup pack_def 8 w8 J]
 refine pack_congr pack_def (fun j _ => ?_)
 refine (pack_lane pack_def lane_def hc).symm.trans (pack_congr pack_def (fun k hk => ?_))
 rw [lane_def, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
include pack_def lane_def ones_def in
theorem swar_bytes {w8 J : ℕ} (hw8 : 8 ≤ w8) {b : ℕ → ℕ} (hb : ∀ i, b i < 2^8)
  (hb0 : ∀ i, ¬ i%w8 < 8 → b i = 0) :
  ∃ c : ℕ → ℕ, (∀ i, c i ≤ 8) ∧ (∀ i, ¬ i%w8 < 8 → c i = 0) ∧
   (∀ i, c i = ∑ k ∈ range 8, if (b i).testBit k = true then 1 else 0) ∧
   ∀ v1 v2 : ℕ,
    v1 = pack 8 (w8*J) b-((pack 8 (w8*J) b>>>1)&&&(ones (8*w8) J*0x5555555555555555)) →
    v2 = (v1&&&(ones (8*w8) J*0x3333333333333333))
     + ((v1>>>2)&&&(ones (8*w8) J*0x3333333333333333)) →
    (v2+v2>>>4)&&&(ones (8*w8) J*0x0F0F0F0F0F0F0F0F) = pack 8 (w8*J) c := by
 have h64 : (2 : ℕ)^64 ≤ 2^(8*w8) := Nat.pow_le_pow_right (by norm_num) (by omega)
 have hM55 : ones (8*w8) J*0x5555555555555555
   = pack 8 (w8*J) (fun i => if i%w8 < 8 then 85 else 0) := by
  rw [const_bytes pack_def lane_def ones_def (lt_of_lt_of_le (by norm_num) h64)]
  exact pack_congr pack_def (fun i _ => bytes_of_const (by norm_num) (by decide +kernel) _)
 have hM33 : ones (8*w8) J*0x3333333333333333
   = pack 8 (w8*J) (fun i => if i%w8 < 8 then 51 else 0) := by
  rw [const_bytes pack_def lane_def ones_def (lt_of_lt_of_le (by norm_num) h64)]
  exact pack_congr pack_def (fun i _ => bytes_of_const (by norm_num) (by decide +kernel) _)
 have hM0F : ones (8*w8) J*0x0F0F0F0F0F0F0F0F
   = pack 8 (w8*J) (fun i => if i%w8 < 8 then 15 else 0) := by
  rw [const_bytes pack_def lane_def ones_def (lt_of_lt_of_le (by norm_num) h64)]
  exact pack_congr pack_def (fun i _ => bytes_of_const (by norm_num) (by decide +kernel) _)
 obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ, ∀ i, y i = b i-(b i/2^1&&&(if i%w8 < 8 then 85 else 0)) :=
  ⟨_, fun _ => rfl⟩
 obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ, ∀ i, z i = (y i&&&(if i%w8 < 8 then 51 else 0))
   + (y i/2^2&&&(if i%w8 < 8 then 51 else 0)) := ⟨_, fun _ => rfl⟩
 have hy8 : ∀ i, y i < 2^8 := fun i => by rw [hy]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hb i)
 have key : ∀ i, z i%2^4 ≤ 4 ∧ z i/2^4 ≤ 4 ∧
   z i%2^4+z i/2^4 = ∑ k ∈ range 8, (if (b i).testBit k = true then 1 else 0) ∧
   (¬ i%w8 < 8 → z i = 0) := by
  intro i
  by_cases hi : i%w8 < 8
  ·
   have h := byte_pop (b i) (hb i)
   rw [hz, hy, if_pos hi, if_pos hi]
   refine ⟨h.1, h.2.1, ?_, fun h' => absurd hi h'⟩
   rw [h.2.2]
   simp only [sum_range_succ, sum_range_zero, zero_add]
  ·
   have hz0 : z i = 0 := by rw [hz, hy, if_neg hi, hb0 i hi]; simp
   rw [hz0, hb0 i hi]
   exact ⟨by norm_num, by norm_num, by simp, fun _ => rfl⟩
 have hz8 : ∀ i, z i < 2^8 := by
  intro i
  have h1 := (key i).1
  have h2 := (key i).2.1
  have h3 := Nat.div_add_mod (z i) (2^4)
  norm_num at h1 h2 h3 ⊢
  omega
 refine ⟨fun i => z i%2^4+z i/2^4, fun i => ?_, fun i hi => ?_, fun i => (key i).2.2.1, ?_⟩
 ·
  have h1 := (key i).1
  have h2 := (key i).2.1
  beta_reduce
  omega
 ·
  beta_reduce
  rw [(key i).2.2.2 hi]
  norm_num
 ·
  intro v1 v2 e1 e2
  have hv1 : v1 = pack 8 (w8*J) y := by
   rw [e1, hM55, pack_shr_land pack_def ones_def (by norm_num) (fun j _ => hb j)
    (fun j _ => by beta_reduce; split_ifs <;> norm_num),
    pack_sub pack_def (fun j _ => le_trans Nat.and_le_left (Nat.div_le_self _ _))]
   exact pack_congr pack_def (fun j _ => (hy j).symm)
  have hm51 : ∀ j < w8*J, (fun i => if i%w8 < 8 then 51 else 0) j < 2^8 :=
   fun j _ => by beta_reduce; split_ifs <;> norm_num
  have hv2 : v2 = pack 8 (w8*J) z := by
   rw [e2, hv1, hM33, pack_land pack_def (fun j _ => hy8 j) hm51,
    pack_shr_land pack_def ones_def (by norm_num) (fun j _ => hy8 j)
     (fun j _ => by beta_reduce; split_ifs <;> norm_num), pack_add pack_def]
   exact pack_congr pack_def (fun j _ => (hz j).symm)
  have hnx : ∀ j, (if j+1 < w8*J then z (j+1)%2^4 else 0) < 5 := by
   intro j
   split_ifs
   ·
    have := (key (j+1)).1
    omega
   ·
    norm_num
  rw [hv2, pack_shr pack_def (by norm_num) (w8*J) z (fun j _ => hz8 j), pack_add pack_def, hM0F,
   pack_land pack_def (fun j _ => (nib_land (z j) (hz8 j) _ (hnx j) (key j).1 (key j).2.1).2)
    (fun j _ => by beta_reduce; split_ifs <;> norm_num)]
  refine pack_congr pack_def (fun j _ => ?_)
  beta_reduce
  by_cases hj : j%w8 < 8
  ·
   rw [if_pos hj]
   exact (nib_land (z j) (hz8 j) _ (hnx j) (key j).1 (key j).2.1).1
  ·
   rw [if_neg hj, Nat.and_zero, (key j).2.2.2 hj]
   norm_num
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
include pack_def ones_def bits_def in
theorem land_ones_bits {W : ℕ} (hW : 0 < W) (J X : ℕ) :
  X&&&ones W J = bits W J (fun j => X.testBit (W*j)) := by
 rw [land_ones pack_def ones_def hW, bits_def]
 refine pack_congr pack_def (fun j _ => ?_)
 rw [Nat.testBit_eq_decide_div_mod_eq]
 rcases Nat.mod_two_eq_zero_or_one (X/2^(W*j)) with h | h <;> simp [h]
include pack_def ones_def bits_def in
theorem land_bits_of_eq {W : ℕ} (hW : 0 < W) {J A X : ℕ} (h : A = X&&&ones W J) :
  A = bits W J (fun j => A.testBit (W*j)) := by
 have e := land_ones_bits pack_def ones_def bits_def hW J (X&&&ones W J)
 rw [Nat.and_assoc, Nat.and_self] at e
 rw [h]
 exact e
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
include pack_def lane_def ones_def conv_def in
theorem swar_collect {w8 J : ℕ} (hw8 : 8 ≤ w8) (hJ : J < 2^20) {c : ℕ → ℕ} (hc : ∀ i, c i ≤ 8)
  (hc0 : ∀ i, ¬ i%w8 < 8 → c i = 0) {t : ℕ}
  (ht : t = ((pack 8 (w8*J) c*0x01010101)>>>24&&&(ones (8*w8) J*0xFF000000FF))
   % (2^(8*w8)-1)) :
  (t&&&4294967295)+t>>>32 = ∑ i ∈ range (w8*J), c i := by
 have h64 : (2 : ℕ)^64 ≤ 2^(8*w8) := Nat.pow_le_pow_right (by norm_num) (by omega)
 have h1 : (0x01010101 : ℕ) = pack 8 4 (fun _ => 1) := by
  simp only [pack_def, sum_range_succ, sum_range_zero]
  norm_num
 have hd32 : ∀ p, conv (w8*J) 4 c (fun _ => 1) p ≤ 32 :=
  fun p => (conv_le conv_def (fun _ => 1) (fun j _ => hc j) p).trans (by simp)
 have hMFF : ones (8*w8) J*0xFF000000FF
   = pack 8 (w8*J) (fun i => if i%w8 = 0 ∨ i%w8 = 4 then 255 else 0) := by
  rw [const_bytes pack_def lane_def ones_def (lt_of_lt_of_le (by norm_num) h64)]
  refine pack_congr pack_def (fun i _ => ?_)
  beta_reduce
  by_cases hk : i%w8 < 8
  ·
   exact (by decide +kernel : ∀ k < 8, 0xFF000000FF/2^(8*k)%2^8
    = if k = 0 ∨ k = 4 then 255 else 0) _ hk
  ·
   rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by norm_num : (0xFF000000FF : ℕ) < 2^64)
    (Nat.pow_le_pow_right (by norm_num) (by omega))), Nat.zero_mod, if_neg (by omega)]
 obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ, ∀ i, e i = if i%w8 = 0 ∨ i%w8 = 4
   then conv (w8*J) 4 c (fun _ => 1) (3+i) else 0 := ⟨_, fun _ => rfl⟩
 have e4 : (pack 8 (w8*J) c*0x01010101)>>>24&&&(ones (8*w8) J*0xFF000000FF)
   = pack 8 (w8*J) e := by
  rw [h1, pack_mul_pack pack_def conv_def, show w8*J+4 = 3+(w8*J+1) by omega,
   show (24 : ℕ) = 8*3 from rfl,
   pack_shiftRight_lanes pack_def (w8*J+1) (fun j _ => lt_of_le_of_lt (hd32 j) (by norm_num)), hMFF,
   pack_extend pack_def (Nat.le_succ (w8*J)) (fun i => if i%w8 = 0 ∨ i%w8 = 4 then 255 else 0),
   pack_land pack_def (fun j _ => lt_of_le_of_lt (hd32 _) (by norm_num))
    (fun j _ => by beta_reduce; split_ifs <;> norm_num),
   pack_succ pack_def, if_neg (lt_irrefl _), Nat.and_zero, zero_mul, add_zero]
  refine pack_congr pack_def (fun i hi => ?_)
  beta_reduce
  rw [if_pos hi, he]
  split_ifs
  ·
   show _&&&(2^8-1) = _
   rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (hd32 _) (by norm_num))]
  ·
   rw [Nat.and_zero]
 obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℕ, ∀ j, lo j = ∑ q ∈ range 4, c (w8*j+q) := ⟨_, fun _ => rfl⟩
 obtain ⟨hi, hhi⟩ : ∃ hi : ℕ → ℕ, ∀ j, hi j = ∑ q ∈ range 4, c (w8*j+(4+q)) :=
  ⟨_, fun _ => rfl⟩
 have hlo32 : ∀ j, lo j ≤ 32 := fun j => by
  rw [hlo]; exact (sum_le_sum (fun q _ => hc _)).trans (by simp)
 have hhi32 : ∀ j, hi j ≤ 32 := fun j => by
  rw [hhi]; exact (sum_le_sum (fun q _ => hc _)).trans (by simp)
 have hE : ∀ j < J, pack 8 w8 (fun k => e (w8*j+k)) = lo j+hi j*4294967296 := by
  intro j hj
  have hjJ : w8*j+w8 ≤ w8*J := by
   have := Nat.mul_le_mul_left w8 (Nat.succ_le_of_lt hj)
   rwa [Nat.mul_succ] at this
  have hcv : ∀ a, a+4 ≤ w8 → conv (w8*J) 4 c (fun _ => 1) (3+(w8*j+a))
    = ∑ q ∈ range 4, c (w8*j+(a+q)) := by
   intro a ha
   rw [conv_interior conv_def c (fun _ => 1) (by omega) (by omega),
    ← sum_range_reflect (fun q => c (w8*j+(a+q))) 4]
   refine sum_congr rfl (fun q hq => ?_)
   have := mem_range.mp hq
   rw [mul_one]
   congr 1
   omega
  rw [pack_def, sum_eq_add 0 4 (by norm_num)
   (fun k hk hne => by
    have := mem_range.mp hk
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt this, if_neg (by omega), zero_mul])
   (fun h => absurd (mem_range.mpr (by omega)) h) (fun h => absurd (mem_range.mpr (by omega)) h),
   he, he, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
   Nat.mod_eq_of_lt (by omega), if_pos (Or.inl rfl), if_pos (Or.inr rfl), hcv 0 (by omega),
   hcv 4 (by omega), hlo, hhi]
  simp only [zero_add]
  norm_num
 have hsum : ∑ j ∈ range J, pack 8 w8 (fun k => e (w8*j+k))
   = ∑ j ∈ range J, lo j+(∑ j ∈ range J, hi j)*4294967296 := by
  rw [sum_congr rfl (fun j hj => hE j (mem_range.mp hj)), sum_add_distrib, sum_mul]
 have hA : ∑ j ∈ range J, lo j ≤ 32*J := by
  refine (sum_le_sum (fun j _ => hlo32 j)).trans ?_
  rw [sum_const, card_range, smul_eq_mul, mul_comm]
 have hB : ∑ j ∈ range J, hi j ≤ 32*J := by
  refine (sum_le_sum (fun j _ => hhi32 j)).trans ?_
  rw [sum_const, card_range, smul_eq_mul, mul_comm]
 have ht' : t = ∑ j ∈ range J, lo j+(∑ j ∈ range J, hi j)*4294967296 := by
  rw [ht, e4, ← pack_regroup pack_def 8 w8 J, pack_mod pack_def, hsum]
  apply Nat.mod_eq_of_lt
  norm_num at hJ h64 ⊢
  omega
 have h32 : (4294967296 : ℕ) = 2^32 := by norm_num
 have hAlt : ∑ j ∈ range J, lo j < 2^32 := by
  norm_num at hJ ⊢
  omega
 have e5 : (t&&&4294967295)+t>>>32 = ∑ j ∈ range J, lo j + ∑ j ∈ range J, hi j := by
  show (t&&&(2^32-1))+t>>>32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, ht', h32,
   Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hAlt,
   Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hAlt, zero_add]
 rw [e5, ← sum_add_distrib, sum_range_mul' w8 J c]
 refine sum_congr rfl (fun j _ => ?_)
 have hw : w8 = 8+(w8-8) := by omega
 have hz : ∑ x ∈ range (w8-8), c (w8*j+(8+x)) = 0 := by
  refine sum_eq_zero (fun x hx => hc0 _ ?_)
  have := mem_range.mp hx
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega
 have h8 : ∑ m ∈ range w8, c (w8*j+m) = ∑ m ∈ range 8, c (w8*j+m) := by
  rw [show range w8 = range (8+(w8-8)) by rw [← hw], sum_range_add, hz, add_zero]
 rw [h8, hlo, hhi, show (8 : ℕ) = 4+4 from rfl, sum_range_add]
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_pcL : Nat → Nat → Nat → Nat}
 (bb_pcL_def : ∀ (W oJ V : Nat), bb_pcL W oJ V = (fun (v1 : Nat) => (fun (v2 : Nat) => (fun (t : Nat) => Nat.add (Nat.land t 4294967295) (Nat.shiftRight t 32)) (bb_lsum W (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add v2 (Nat.shiftRight v2 4)) (Nat.mul oJ 0x0F0F0F0F0F0F0F0F)) 0x01010101) 24) (Nat.mul oJ 0xFF000000FF)))) (Nat.add (Nat.land v1 (Nat.mul oJ 0x3333333333333333)) (Nat.land (Nat.shiftRight v1 2) (Nat.mul oJ 0x3333333333333333)))) (Nat.sub V (Nat.land (Nat.shiftRight V 1) (Nat.mul oJ 0x5555555555555555))))
 {bb_altB : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_altB_def : ∀ (W oJ P1 Q1 S : Nat), bb_altB W oJ P1 Q1 S = bb_pcL W oJ (Nat.add (Nat.sub Q1 (Nat.land (Nat.sub (Nat.add Q1 S) P1) Q1)) (Nat.sub P1 (Nat.land (Nat.sub (Nat.add P1 S) Q1) P1))))
include pack_def lane_def ones_def conv_def bb_lsum_def bb_pcL_def in
theorem pcL_pack {w8 J : ℕ} (hw8 : 8 ≤ w8) (hJ : J < 2^20) {b : ℕ → ℕ} (hb : ∀ i, b i < 2^8)
  (hb0 : ∀ i, ¬ i%w8 < 8 → b i = 0) :
  bb_pcL (8*w8) (ones (8*w8) J) (pack 8 (w8*J) b)
   = ∑ i ∈ range (w8*J), ∑ k ∈ range 8, if (b i).testBit k = true then 1 else 0 := by
 obtain ⟨c, hc8, hc0, hcs, hS⟩ := swar_bytes pack_def lane_def ones_def (J := J) hw8 hb hb0
 rw [bb_pcL_def]
 simp only [fn_land, fn_shr, fn_sub, fn_add, fn_mul, fn_mod, fn_shl, one_mul, bb_lsum_def]
 rw [hS _ _ rfl rfl, swar_collect pack_def lane_def ones_def conv_def hw8 hJ hc8 hc0 rfl]
 exact sum_congr rfl (fun i _ => hcs i)
include pack_def lane_def ones_def conv_def bb_lsum_def bb_pcL_def in
theorem pcL_eq {W w8 J V : ℕ} (hW : W = 8*w8) (hw8 : 8 ≤ w8) (hJ : J < 2^20)
  (hV : V < 2^(W*J)) (hs : ∀ t, V.testBit t = true → t%W < 64) :
  bb_pcL W (ones W J) V = ((range (W*J)).filter (fun t => V.testBit t = true)).card := by
 subst hW
 have hV' : V < 2^(8*(w8*J)) := by rwa [← mul_assoc]
 have hVb := pack_lane pack_def lane_def (w := 8) (J := w8*J) hV'
 have hbit : ∀ i k, k < 8 → (lane 8 V i).testBit k = V.testBit (8*i+k) := by
  intro i k hk
  rw [lane_def, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hk,
   Bool.true_and, add_comm]
 have hb0 : ∀ i, ¬ i%w8 < 8 → lane 8 V i = 0 := by
  intro i hi
  by_contra hne
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hne
  have hk8 : k < 8 := by
   by_contra h
   rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt lane_def V i)
    (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hk
   exact absurd hk (by simp)
  rw [hbit i k hk8] at hk
  have h1 := hs _ hk
  have e : 8*i+k = 8*w8*(i/w8)+(8*(i%w8)+k) := by
   have := Nat.div_add_mod i w8
   rw [mul_assoc]
   omega
  have h2 := Nat.mod_lt i (by omega : 0 < w8)
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1
  omega
 have h := pcL_pack pack_def lane_def ones_def conv_def bb_lsum_def bb_pcL_def (J := J) hw8 hJ (fun i => lane_lt lane_def V i) hb0
 rw [hVb] at h
 rw [h, card_filter, mul_assoc, sum_range_mul' 8 (w8*J)]
 exact sum_congr rfl (fun i _ => sum_congr rfl (fun k hk => by rw [hbit i k (mem_range.mp hk)]))
include pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_lsum_def bb_pcL_def bb_altB_def in
theorem altB_eq {W w8 J : ℕ} (hW : W = 8*w8) (hw8 : 8 ≤ w8) (hJ : J < 2^20) {P Q : ℕ}
  (hP : P < 2^(W*J)) (hQ : Q < 2^(W*J)) (hPQ : P&&&Q = 0)
  (hsP : ∀ i, P.testBit i = true → i%W < 64) (hsQ : ∀ i, Q.testBit i = true → i%W < 64) :
  bb_altB W (ones W J) P Q (2^(W*J))
   = altCount (fun i => P.testBit i) (fun i => Q.testBit i) (W*J) := by
 have hpq : ∀ i < W*J, ¬ ((fun i => P.testBit i) i = true ∧ (fun i => Q.testBit i) i = true) := by
  intro i _ h
  have h0 : (P&&&Q).testBit i = false := by rw [hPQ]; simp
  have h1 : P.testBit i = true := h.1
  have h2 : Q.testBit i = true := h.2
  rw [Nat.testBit_and, h1, h2] at h0
  exact absurd h0 (by simp)
 have hqp : ∀ i < W*J, ¬ ((fun i => Q.testBit i) i = true ∧ (fun i => P.testBit i) i = true) :=
  fun i hi h => hpq i hi ⟨h.2, h.1⟩
 have b1 := bits_borrow pack_def bits_def lastIs_zero lastIs_succ (w := 1) (J := W*J) one_pos hpq
 have b2 := bits_borrow pack_def bits_def lastIs_zero lastIs_succ (w := 1) (J := W*J) one_pos hqp
 rw [bits_one_testBit pack_def lane_def bits_def hP, bits_one_testBit pack_def lane_def bits_def hQ, one_mul] at b1 b2
 have s1 : Q-bits 1 (W*J) (fun j => Q.testBit j && !lastIs (fun i => P.testBit i)
    (fun i => Q.testBit i) j)
   = bits 1 (W*J) (fun j => Q.testBit j && lastIs (fun i => P.testBit i)
    (fun i => Q.testBit i) j) := by
  nth_rewrite 1 [← bits_one_testBit pack_def lane_def bits_def hQ]
  rw [bits_def, bits_def, bits_def, pack_sub pack_def (fun j _ => by
   cases Q.testBit j <;> cases lastIs (fun i => P.testBit i) (fun i => Q.testBit i) j <;> simp)]
  exact pack_congr pack_def (fun j _ => by
   cases Q.testBit j <;> cases lastIs (fun i => P.testBit i) (fun i => Q.testBit i) j <;> simp)
 have s2 : P-bits 1 (W*J) (fun j => P.testBit j && !lastIs (fun i => Q.testBit i)
    (fun i => P.testBit i) j)
   = bits 1 (W*J) (fun j => P.testBit j && lastIs (fun i => Q.testBit i)
    (fun i => P.testBit i) j) := by
  nth_rewrite 1 [← bits_one_testBit pack_def lane_def bits_def hP]
  rw [bits_def, bits_def, bits_def, pack_sub pack_def (fun j _ => by
   cases P.testBit j <;> cases lastIs (fun i => Q.testBit i) (fun i => P.testBit i) j <;> simp)]
  exact pack_congr pack_def (fun j _ => by
   cases P.testBit j <;> cases lastIs (fun i => Q.testBit i) (fun i => P.testBit i) j <;> simp)
 have s3 : bits 1 (W*J) (fun j => Q.testBit j && lastIs (fun i => P.testBit i)
    (fun i => Q.testBit i) j)
   + bits 1 (W*J) (fun j => P.testBit j && lastIs (fun i => Q.testBit i)
    (fun i => P.testBit i) j)
   = bits 1 (W*J) (fun j => (Q.testBit j && lastIs (fun i => P.testBit i)
     (fun i => Q.testBit i) j) || (P.testBit j && lastIs (fun i => Q.testBit i)
     (fun i => P.testBit i) j)) := by
  rw [bits_def, bits_def, bits_def, pack_add pack_def]
  refine pack_congr pack_def (fun j hj => ?_)
  have := hpq j hj
  beta_reduce at this ⊢
  cases hp : P.testBit j <;> cases hq : Q.testBit j <;>
   cases lastIs (fun i => P.testBit i) (fun i => Q.testBit i) j <;>
   cases lastIs (fun i => Q.testBit i) (fun i => P.testBit i) j <;> simp [hp, hq] at this ⊢
 rw [bb_altB_def]
 simp only [fn_land, fn_sub, fn_add]
 rw [b1, b2, s1, s2, s3, pcL_eq pack_def lane_def ones_def conv_def bb_lsum_def bb_pcL_def hW hw8 hJ (by simpa using bits_lt pack_def bits_def one_pos (W*J) _)
  (fun t ht => by
   rw [testBit_bits_one pack_def bits_def] at ht
   simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
   rcases ht.2 with h | h
   ·
    exact hsQ t h.1
   ·
    exact hsP t h.1),
  altCount_def, card_filter, card_filter, card_filter, ← sum_add_distrib]
 refine sum_congr rfl (fun i hi => ?_)
 rw [testBit_bits_one pack_def bits_def, decide_eq_true (mem_range.mp hi), Bool.true_and]
 exact bool_alt _ _ _ _ (hpq i (mem_range.mp hi))
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
include pack_def ones_def bb_onesN_def in
theorem bb_onesN_eq {W : ℕ} (hW : 0 < W) (n : ℕ) : bb_onesN W n = ones W n := by
 rw [bb_onesN_def, ones_eq pack_def ones_def hW]
 show (1<<<(n*W)-1)/(1<<<W-1) = _
 rw [Nat.one_shiftLeft, Nat.one_shiftLeft, mul_comm n W]
end
section
variable {bb_force : Nat → (Nat → Bool) → Bool}
 (bb_force_def : ∀ (q : Nat) (g : Nat → Bool), bb_force q g = Nat.rec (motive := fun _ => Bool) (g 0) (fun m _ => g (Nat.succ m)) q)
include bb_force_def in
theorem bb_force_eq (q : ℕ) (g : ℕ → Bool) : bb_force q g = g q := by
 rw [bb_force_def]
 cases q <;> rfl
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_pcL : Nat → Nat → Nat → Nat}
 (bb_pcL_def : ∀ (W oJ V : Nat), bb_pcL W oJ V = (fun (v1 : Nat) => (fun (v2 : Nat) => (fun (t : Nat) => Nat.add (Nat.land t 4294967295) (Nat.shiftRight t 32)) (bb_lsum W (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add v2 (Nat.shiftRight v2 4)) (Nat.mul oJ 0x0F0F0F0F0F0F0F0F)) 0x01010101) 24) (Nat.mul oJ 0xFF000000FF)))) (Nat.add (Nat.land v1 (Nat.mul oJ 0x3333333333333333)) (Nat.land (Nat.shiftRight v1 2) (Nat.mul oJ 0x3333333333333333)))) (Nat.sub V (Nat.land (Nat.shiftRight V 1) (Nat.mul oJ 0x5555555555555555))))
 {bb_altB : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_altB_def : ∀ (W oJ P1 Q1 S : Nat), bb_altB W oJ P1 Q1 S = bb_pcL W oJ (Nat.add (Nat.sub Q1 (Nat.land (Nat.sub (Nat.add Q1 S) P1) Q1)) (Nat.sub P1 (Nat.land (Nat.sub (Nat.add P1 S) Q1) P1))))
 {bb_fin : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Bool → Bool}
 (bb_fin_def : ∀ (W L J oJ posA posB n : Nat) (sA : Bool) (P Q : Nat) (ok : Bool), bb_fin W L J oJ posA posB n sA P Q ok = and ok (and (Nat.beq (bb_altB W oJ (Nat.land P (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.land Q (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.shiftLeft 1 (Nat.mul J W))) n) (and (and (Nat.beq (Nat.land (Nat.shiftRight (Bool.rec (motive := fun _ => Nat) Q P sA) posA) 1) 1) (Nat.beq (Nat.land P Q) 0)) (and (Nat.ble (Nat.mul (Nat.sub L 1) W) posA) (Nat.ble (Nat.succ posB) (Nat.mul (Nat.sub J L) W))))))
include pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_lsum_def bb_pcL_def bb_altB_def bb_fin_def in
theorem bb_fin_positions {W w8 L J posA posB n : ℕ} {sA ok : Bool} {P Q : ℕ} (hW : W = 8*w8)
  (hw8 : 8 ≤ w8) (hJ : J < 2^20) (hAB : posA ≤ posB)
  (hsP : ok = true → ∀ i, P.testBit i = true → i%W < 64)
  (hsQ : ok = true → ∀ i, Q.testBit i = true → i%W < 64)
  (hfin : bb_fin W L J (ones W J) posA posB n sA P Q ok = true) :
  ok = true ∧ (L-1)*W ≤ posA ∧ posB < (J-L)*W ∧
  ∃ f : ℕ → ℕ, f 0 = posA ∧ (∀ k < n, f k < f (k+1)) ∧ (∀ k ≤ n, posA ≤ f k ∧ f k ≤ posB) ∧
   ∀ k ≤ n, (if (k%2 == 0) == sA then P.testBit (f k) else Q.testBit (f k)) = true := by
 rw [bb_fin_def] at hfin
 simp only [Bool.and_eq_true] at hfin
 obtain ⟨hok, halt, ⟨hbit, hdis⟩, hlo, hhi⟩ := hfin
 have halt' := Nat.eq_of_beq_eq_true halt
 have hbit' := Nat.eq_of_beq_eq_true hbit
 have hdis' : P&&&Q = 0 := Nat.eq_of_beq_eq_true hdis
 have hlo' : (L-1)*W ≤ posA := Nat.le_of_ble_eq_true hlo
 have hhi' : posB+1 ≤ (J-L)*W := Nat.le_of_ble_eq_true hhi
 have hBN : posB < W*J := by
  have := Nat.mul_le_mul_right W (Nat.sub_le J L)
  rw [mul_comm J W] at this
  omega
 have hrng : Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA) = 2^(posB+1)-2^posA := by
  show 2<<<posB-1<<<posA = _
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft, pow_succ, mul_comm]
 have hS2 : Nat.shiftLeft 1 (Nat.mul J W) = 2^(W*J) := by
  show 1<<<(J*W) = _
  rw [Nat.one_shiftLeft, mul_comm]
 rw [hrng, hS2] at halt'
 simp only [Nat.land_eq] at halt'
 have tb : ∀ X i : ℕ, (X&&&(2^(posB+1)-2^posA)).testBit i
   = (X.testBit i && decide (posA ≤ i ∧ i < posB+1)) := by
  intro X i
  rw [Nat.testBit_and, testBit_range_mask (by omega)]
 have hlt : ∀ X : ℕ, X&&&(2^(posB+1)-2^posA) < 2^(W*J) := by
  intro X
  refine Nat.lt_pow_two_of_testBit _ (fun i hi => ?_)
  have : ¬ (posA ≤ i ∧ i < posB+1) := by omega
  rw [tb, decide_eq_false this, Bool.and_false]
 have hsl : ∀ X : ℕ, (∀ i, X.testBit i = true → i%W < 64) →
   ∀ i, (X&&&(2^(posB+1)-2^posA)).testBit i = true → i%W < 64 := by
  intro X hX i h
  rw [tb] at h
  simp only [Bool.and_eq_true] at h
  exact hX i h.1
 have hdis1 : (P&&&(2^(posB+1)-2^posA))&&&(Q&&&(2^(posB+1)-2^posA)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h0 : (P&&&Q).testBit i = false := by rw [hdis']; simp
  rw [Nat.testBit_and] at h0
  rw [Nat.testBit_and, tb, tb, Nat.zero_testBit]
  cases hp : P.testBit i
  ·
   rw [Bool.false_and, Bool.false_and]
  ·
   cases hq : Q.testBit i
   ·
    rw [Bool.false_and, Bool.and_false]
   ·
    rw [hp, hq] at h0; exact absurd h0 (by simp)
 rw [altB_eq pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_lsum_def bb_pcL_def bb_altB_def hW hw8 hJ (hlt P) (hlt Q) hdis1 (hsl P (hsP hok)) (hsl Q (hsQ hok))] at halt'
 have hX : ∀ X : ℕ, Nat.land (Nat.shiftRight X posA) 1 = 1 → X.testBit posA = true := by
  intro X h
  have h' : (X>>>posA)&&&1 = 1 := h
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h'
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp [h']
 refine ⟨hok, hlo', by omega, positions_of_count lastIs_zero lastIs_succ altCount_def hAB hBN hdis' ⟨fun h => ?_, fun h => ?_⟩ halt'⟩
 ·
  subst h; exact hX P hbit'
 ·
  subst h; exact hX Q hbit'
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {bb_force : Nat → (Nat → Bool) → Bool}
 (bb_force_def : ∀ (q : Nat) (g : Nat → Bool), bb_force q g = Nat.rec (motive := fun _ => Bool) (g 0) (fun m _ => g (Nat.succ m)) q)
 {bb_bitP : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitP_def : ∀ (W L oJ o2 D TPs : Nat), bb_bitP W L oJ o2 D TPs = Nat.land (Nat.shiftRight (Nat.sub (Nat.add D (Nat.mul (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft 1 (Nat.sub W 3))) o2)) TPs) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_bitQ : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitQ_def : ∀ (W L oJ o2 D TNs : Nat), bb_bitQ W L oJ o2 D TNs = Nat.land (Nat.shiftRight (Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.sub W 1)) (Nat.shiftLeft 1 (Nat.sub W 2))) (Nat.shiftLeft 1 (Nat.sub W 3))) o2) TNs) D) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_offs : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool}
 (bb_offs_def : ∀ (W L ST oJ o2 TPs TNs : Nat) (bulk : Nat → Nat), bb_offs W L ST oJ o2 TPs TNs bulk = Nat.rec (fun Pa Qa f => f Pa Qa) (fun r' ih Pa Qa f => bb_force (Nat.mul ST (Nat.succ r')) (fun q => ih (Nat.add Pa (Nat.shiftLeft (bb_bitP W L oJ o2 (bulk q) TPs) q)) (Nat.add Qa (Nat.shiftLeft (bb_bitQ W L oJ o2 (bulk q) TNs) q)) f)))
include pack_def ones_def bits_def bb_force_def bb_bitP_def bb_bitQ_def bb_offs_def in
theorem bb_offs_spec {W L ST J o2 TPs TNs : ℕ} (hW : 0 < W) (hS : 0 < ST) (bulk : ℕ → ℕ) :
  ∀ (m : ℕ), (∀ r, 1 ≤ r → r ≤ m → ST*r < W) → ∀ (Pa Qa : ℕ) (f : ℕ → ℕ → Bool),
  (∀ i, Pa.testBit i = true → ∀ r, 1 ≤ r → r ≤ m → i%W ≠ ST*r) →
  (∀ i, Qa.testBit i = true → ∀ r, 1 ≤ r → r ≤ m → i%W ≠ ST*r) →
  ∃ Pa' Qa', bb_offs W L ST (ones W J) o2 TPs TNs bulk m Pa Qa f = f Pa' Qa' ∧
   (∀ i, Pa'.testBit i = true → Pa.testBit i = true ∨ ∃ r, 1 ≤ r ∧ r ≤ m ∧ ∃ j < J,
    i = W*j+ST*r ∧
     (bb_bitP W L (ones W J) o2 (bulk (ST*r)) TPs).testBit (W*j) = true) ∧
   (∀ i, Qa'.testBit i = true → Qa.testBit i = true ∨ ∃ r, 1 ≤ r ∧ r ≤ m ∧ ∃ j < J,
    i = W*j+ST*r ∧
     (bb_bitQ W L (ones W J) o2 (bulk (ST*r)) TNs).testBit (W*j) = true) := by
 intro m
 induction m with
 | zero =>
  intro _ Pa Qa f _ _
  refine ⟨Pa, Qa, ?_, fun i hi => Or.inl hi, fun i hi => Or.inl hi⟩
  rw [bb_offs_def]
  rfl
 | succ m ih =>
  intro hR Pa Qa f hPa hQa
  have hs : bb_offs W L ST (ones W J) o2 TPs TNs bulk (m+1) Pa Qa f
    = bb_offs W L ST (ones W J) o2 TPs TNs bulk m
      (Pa+bb_bitP W L (ones W J) o2 (bulk (ST*(m+1))) TPs<<<(ST*(m+1)))
      (Qa+bb_bitQ W L (ones W J) o2 (bulk (ST*(m+1))) TNs<<<(ST*(m+1))) f := by
   rw [bb_offs_def]
   exact bb_force_eq bb_force_def _ _
  have hr := hR (m+1) (by omega) le_rfl
  have eP := land_bits_of_eq pack_def ones_def bits_def hW (J := J) (bb_bitP_def W L (ones W J) o2 (bulk (ST*(m+1))) TPs)
  have eQ := land_bits_of_eq pack_def ones_def bits_def hW (J := J) (bb_bitQ_def W L (ones W J) o2 (bulk (ST*(m+1))) TNs)
  have hslot : ∀ j : ℕ, (W*j+ST*(m+1))%W = ST*(m+1) := by
   intro j
   rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hne : ∀ r, r ≤ m → ST*(m+1) ≠ ST*r := by
   intro r hr' h
   have := Nat.eq_of_mul_eq_mul_left hS h
   omega
  have dP : Pa&&&(bb_bitP W L (ones W J) o2 (bulk (ST*(m+1))) TPs<<<(ST*(m+1))) = 0 := by
   rw [eP]
   exact disjoint_slot pack_def bits_def hW hr _ (fun i hi => hPa i hi (m+1) (by omega) le_rfl)
  have dQ : Qa&&&(bb_bitQ W L (ones W J) o2 (bulk (ST*(m+1))) TNs<<<(ST*(m+1))) = 0 := by
   rw [eQ]
   exact disjoint_slot pack_def bits_def hW hr _ (fun i hi => hQa i hi (m+1) (by omega) le_rfl)
  have bP : ∀ i, (Pa+bb_bitP W L (ones W J) o2 (bulk (ST*(m+1))) TPs<<<(ST*(m+1))).testBit i
    = true → Pa.testBit i = true ∨ ∃ j < J, i = W*j+ST*(m+1) ∧
     (bb_bitP W L (ones W J) o2 (bulk (ST*(m+1))) TPs).testBit (W*j) = true := by
   intro i hi
   rw [add_eq_lor _ _ dP, Nat.testBit_or, Bool.or_eq_true] at hi
   rcases hi with h | h
   ·
    exact Or.inl h
   ·
    rw [eP] at h
    exact Or.inr (testBit_bits_shift pack_def bits_def hW _ J i h)
  have bQ : ∀ i, (Qa+bb_bitQ W L (ones W J) o2 (bulk (ST*(m+1))) TNs<<<(ST*(m+1))).testBit i
    = true → Qa.testBit i = true ∨ ∃ j < J, i = W*j+ST*(m+1) ∧
     (bb_bitQ W L (ones W J) o2 (bulk (ST*(m+1))) TNs).testBit (W*j) = true := by
   intro i hi
   rw [add_eq_lor _ _ dQ, Nat.testBit_or, Bool.or_eq_true] at hi
   rcases hi with h | h
   ·
    exact Or.inl h
   ·
    rw [eQ] at h
    exact Or.inr (testBit_bits_shift pack_def bits_def hW _ J i h)
  obtain ⟨P2, Q2, e2, h2p, h2q⟩ := ih (fun r h1 h2 => hR r h1 (by omega)) _ _ f
   (by
    intro i hi r hr1 hr2
    rcases bP i hi with h' | ⟨j, _, hj, _⟩
    ·
     exact hPa i h' r hr1 (by omega)
    ·
     rw [hj, hslot j]; exact hne r hr2)
   (by
    intro i hi r hr1 hr2
    rcases bQ i hi with h' | ⟨j, _, hj, _⟩
    ·
     exact hQa i h' r hr1 (by omega)
    ·
     rw [hj, hslot j]; exact hne r hr2)
  refine ⟨P2, Q2, by rw [hs, e2], fun i hi => ?_, fun i hi => ?_⟩
  ·
   rcases h2p i hi with h' | ⟨r, hr1, hr2, hr⟩
   ·
    rcases bP i h' with h'' | h''
    ·
     exact Or.inl h''
    ·
     exact Or.inr ⟨m+1, by omega, le_rfl, h''⟩
   ·
    exact Or.inr ⟨r, hr1, by omega, hr⟩
  ·
   rcases h2q i hi with h' | ⟨r, hr1, hr2, hr⟩
   ·
    rcases bQ i h' with h'' | h''
    ·
     exact Or.inl h''
    ·
     exact Or.inr ⟨m+1, by omega, le_rfl, h''⟩
   ·
    exact Or.inr ⟨r, hr1, by omega, hr⟩
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lane : Nat → Nat → Nat → Nat}
 (bb_lane_def : ∀ (W V j : Nat), bb_lane W V j = Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_force : Nat → (Nat → Bool) → Bool}
 (bb_force_def : ∀ (q : Nat) (g : Nat → Bool), bb_force q g = Nat.rec (motive := fun _ => Bool) (g 0) (fun m _ => g (Nat.succ m)) q)
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {bb_mCp : Nat → Nat → Nat}
 (bb_mCp_def : ∀ (W L : Nat), bb_mCp W L = Nat.add (bb_cls4 W L 0 true) (bb_cls4 W L 2 false))
 {bb_mCn : Nat → Nat → Nat}
 (bb_mCn_def : ∀ (W L : Nat), bb_mCn W L = Nat.add (bb_cls4 W L 2 true) (bb_cls4 W L 0 false))
 {bb_mSp : Nat → Nat → Nat}
 (bb_mSp_def : ∀ (W L : Nat), bb_mSp W L = Nat.add (bb_cls4 W L 3 true) (bb_cls4 W L 1 false))
 {bb_mSn : Nat → Nat → Nat}
 (bb_mSn_def : ∀ (W L : Nat), bb_mSn W L = Nat.add (bb_cls4 W L 1 true) (bb_cls4 W L 3 false))
 {bb_ctv : Nat → Nat → Nat}
 (bb_ctv_def : ∀ (ctab r : Nat), bb_ctv ctab r = Nat.land (Nat.shiftRight ctab (Nat.mul 64 r)) 18446744073709551615)
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {bb_tapR : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapR_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapR W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab r) (bb_ctv ctab (Nat.sub RS r)) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)))
 {bb_tapI : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapI_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapI W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab (Nat.sub RS r)) (bb_ctv ctab r) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)))
 {bb_refRe : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_refRe_def : ∀ (W o2 Bc SX SY X Y TR TI : Nat), bb_refRe W o2 Bc SX SY X Y TR TI = Nat.sub (Nat.add (Nat.add (Nat.mul X TR) SY) (Nat.mul (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.mul Bc (bb_lsum W TI))) (Nat.mul Bc (bb_lsum W TR))) o2)) (Nat.add (Nat.mul Y TI) SX))
 {bb_bitP : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitP_def : ∀ (W L oJ o2 D TPs : Nat), bb_bitP W L oJ o2 D TPs = Nat.land (Nat.shiftRight (Nat.sub (Nat.add D (Nat.mul (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft 1 (Nat.sub W 3))) o2)) TPs) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_bitQ : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitQ_def : ∀ (W L oJ o2 D TNs : Nat), bb_bitQ W L oJ o2 D TNs = Nat.land (Nat.shiftRight (Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.sub W 1)) (Nat.shiftLeft 1 (Nat.sub W 2))) (Nat.shiftLeft 1 (Nat.sub W 3))) o2) TNs) D) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_sf : Nat → Nat → Nat → Nat}
 (bb_sf_def : ∀ (seg i f : Nat), bb_sf seg i f = Nat.land (Nat.shiftRight seg (Nat.add (Nat.mul 384 i) (Nat.mul 128 f))) 340282366920938463463374607431768211455)
 {bb_glow : Nat → Nat → Nat → Nat}
 (bb_glow_def : ∀ (W J G : Nat), bb_glow W J G = Nat.sub (Nat.add (Nat.land G (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W)) 1)) (Nat.land (Nat.shiftRight G W) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.sub J 1) W)) (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W))))) (bb_onesN W (Nat.sub J 1)))
 {bb_had : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_had_def : ∀ (W seg f : Nat), bb_had W seg f = Nat.rec (fun i A => Nat.mul (bb_sf seg i f) A) (fun d ih i A => (fun (k : Nat) => Nat.add (ih (Nat.mul 2 i) (Nat.land A (Nat.sub (Nat.shiftLeft 1 k) 1))) (Nat.shiftLeft (ih (Nat.succ (Nat.mul 2 i)) (Nat.shiftRight A k)) k)) (Nat.mul (Nat.sub (bb_sf seg (Nat.shiftLeft (Nat.succ (Nat.mul 2 i)) d) 0) (bb_sf seg (Nat.shiftLeft i (Nat.succ d)) 0)) W)))
 {bb_thrV : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat}
 (bb_thrV_def : ∀ (W SQ seg f OFFv Glo : Nat) (neg : Bool), bb_thrV W SQ seg f OFFv Glo neg = Bool.rec (motive := fun _ => Nat) (Nat.add OFFv (bb_had W seg f SQ 0 Glo)) (Nat.sub OFFv (bb_had W seg f SQ 0 Glo)) neg)
 {bb_pj : Nat → Nat}
 (bb_pj_def : ∀ (e : Nat), bb_pj e = Nat.land e 1048575)
 {bb_pq : Nat → Nat}
 (bb_pq_def : ∀ (e : Nat), bb_pq e = Nat.land (Nat.shiftRight e 20) 63)
 {bb_ps : Nat → Nat}
 (bb_ps_def : ∀ (e : Nat), bb_ps e = Nat.land (Nat.shiftRight e 26) 1)
 {bb_pk : Nat → Nat}
 (bb_pk_def : ∀ (e : Nat), bb_pk e = Nat.land (Nat.shiftRight e 27) 1)
 {bb_win : Nat → Nat → Nat → Nat → Nat}
 (bb_win_def : ∀ (W L V j : Nat), bb_win W L V j = Nat.land (Nat.shiftRight V (Nat.mul (Nat.sub (Nat.succ j) L) W)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)) 1))
 {bb_dotL : Nat → Nat → Nat → Nat → Nat}
 (bb_dotL_def : ∀ (W L A T : Nat), bb_dotL W L A T = bb_lane W (Nat.mul A T) (Nat.sub (Nat.mul 2 L) 1))
 {bb_spCmp : Nat → Bool → Nat → Nat → Nat → Nat → Bool}
 (bb_spCmp_def : ∀ (W : Nat) (sg : Bool) (s1 s2 tpl tnl : Nat), bb_spCmp W sg s1 s2 tpl tnl = Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.add s1 tnl) (Nat.add s2 (Nat.shiftLeft 1 (Nat.sub W 3)))) (Nat.ble (Nat.add s2 tpl) (Nat.add s1 (Nat.shiftLeft 1 (Nat.sub W 3)))) sg)
 {bb_spVal : Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_spVal_def : ∀ (W FT L Bc : Nat) (sg : Bool) (wx wy TR TI tpl tnl : Nat), bb_spVal W FT L Bc sg wx wy TR TI tpl tnl = bb_spCmp W sg (Nat.add (Nat.add (bb_dotL W L wx TR) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wy))) (Nat.mul Bc (bb_lsum W TI))) (Nat.add (Nat.add (bb_dotL W L wy TI) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wx))) (Nat.mul Bc (bb_lsum W TR))) tpl tnl)
 {bb_sp1 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Bool → ((Nat → Nat → Bool → Bool)) → Bool}
 (bb_sp1_def : ∀ (W FT FC L RS Bc ctab X Y TP TN e : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool) (Pa Qa : Nat) (ok : Bool) (f : (Nat → Nat → Bool → Bool)), bb_sp1 W FT FC L RS Bc ctab X Y TP TN e bulk single Pa Qa ok f = bb_force (bb_pq e) (fun q => (fun (b : Bool) (pos : Nat) => Bool.rec (motive := fun _ => Bool) (f Pa (Nat.lor Qa pos) (and ok b)) (f (Nat.lor Pa pos) Qa (and ok b)) (Nat.beq (bb_ps e) 1)) (and (Nat.ble (Nat.succ q) RS) (Bool.rec (motive := fun _ => Bool) (and (Nat.ble 1 q) (bb_spVal W FT L Bc (Nat.beq (bb_ps e) 1) (bb_win W L X (bb_pj e)) (bb_win W L Y (bb_pj e)) (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q) (bb_lane W TP (bb_pj e)) (bb_lane W TN (bb_pj e)))) (single (bb_pj e) q (Nat.beq (bb_ps e) 1) (bb_lane W (bulk q) (Nat.add (bb_pj e) L))) (Nat.beq (bb_pk e) 1))) (Nat.shiftLeft 1 (Nat.add (Nat.mul (bb_pj e) W) q))))
 {bb_sps : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Bool) → Bool}
 (bb_sps_def : ∀ (W FT FC L RS Bc ctab X Y TP TN plist : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool), bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single = Nat.rec (fun Pa Qa ok f => f Pa Qa ok) (fun i ih Pa Qa ok f => bb_sp1 W FT FC L RS Bc ctab X Y TP TN (Nat.shiftRight plist (Nat.mul 32 i)) bulk single Pa Qa ok (fun P2 Q2 ok2 => ih P2 Q2 ok2 f)))
 {bb_pcL : Nat → Nat → Nat → Nat}
 (bb_pcL_def : ∀ (W oJ V : Nat), bb_pcL W oJ V = (fun (v1 : Nat) => (fun (v2 : Nat) => (fun (t : Nat) => Nat.add (Nat.land t 4294967295) (Nat.shiftRight t 32)) (bb_lsum W (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add v2 (Nat.shiftRight v2 4)) (Nat.mul oJ 0x0F0F0F0F0F0F0F0F)) 0x01010101) 24) (Nat.mul oJ 0xFF000000FF)))) (Nat.add (Nat.land v1 (Nat.mul oJ 0x3333333333333333)) (Nat.land (Nat.shiftRight v1 2) (Nat.mul oJ 0x3333333333333333)))) (Nat.sub V (Nat.land (Nat.shiftRight V 1) (Nat.mul oJ 0x5555555555555555))))
 {bb_altB : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_altB_def : ∀ (W oJ P1 Q1 S : Nat), bb_altB W oJ P1 Q1 S = bb_pcL W oJ (Nat.add (Nat.sub Q1 (Nat.land (Nat.sub (Nat.add Q1 S) P1) Q1)) (Nat.sub P1 (Nat.land (Nat.sub (Nat.add P1 S) Q1) P1))))
 {bb_fin : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Bool → Bool}
 (bb_fin_def : ∀ (W L J oJ posA posB n : Nat) (sA : Bool) (P Q : Nat) (ok : Bool), bb_fin W L J oJ posA posB n sA P Q ok = and ok (and (Nat.beq (bb_altB W oJ (Nat.land P (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.land Q (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.shiftLeft 1 (Nat.mul J W))) n) (and (and (Nat.beq (Nat.land (Nat.shiftRight (Bool.rec (motive := fun _ => Nat) Q P sA) posA) 1) 1) (Nat.beq (Nat.land P Q) 0)) (and (Nat.ble (Nat.mul (Nat.sub L 1) W) posA) (Nat.ble (Nat.succ posB) (Nat.mul (Nat.sub J L) W))))))
 {bb_bulkD : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulkD_def : ∀ (W FT FC L RS Bc ctab o2 SX SY X Y q : Nat), bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y q = bb_refRe W o2 Bc SX SY X Y (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q))
 {bb_offs : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool}
 (bb_offs_def : ∀ (W L ST oJ o2 TPs TNs : Nat) (bulk : Nat → Nat), bb_offs W L ST oJ o2 TPs TNs bulk = Nat.rec (fun Pa Qa f => f Pa Qa) (fun r' ih Pa Qa f => bb_force (Nat.mul ST (Nat.succ r')) (fun q => ih (Nat.add Pa (Nat.shiftLeft (bb_bitP W L oJ o2 (bulk q) TPs) q)) (Nat.add Qa (Nat.shiftLeft (bb_bitQ W L oJ o2 (bulk q) TNs) q)) f)))
 {bb_bulk0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulk0_def : ∀ (W FT L Bc oJ X : Nat), bb_bulk0 W FT L Bc oJ X = Nat.shiftLeft (Nat.add (Nat.shiftLeft X FT) (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft Bc FT)) oJ)) (Nat.mul L W))
 {bb_stage : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_stage_def : ∀ (W FT FC L J RS ST ctab Bc TP TN plist np posA posB n : Nat) (sA : Bool) (single : Nat → Nat → Bool → Nat → Bool) (oJ o2 SX SY X Y : Nat), bb_stage W FT FC L J RS ST ctab Bc TP TN plist np posA posB n sA single oJ o2 SX SY X Y = (fun (bulk : Nat → Nat) (TPs TNs : Nat) => bb_offs W L ST oJ o2 TPs TNs bulk (Nat.sub (Nat.div RS ST) 1) (bb_bitP W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TPs) (bb_bitQ W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TNs) (fun P Q => bb_sps W FT FC L RS Bc ctab X Y TP TN plist (fun q => Nat.rec (motive := fun _ => Nat) (bb_bulk0 W FT L Bc oJ X) (fun m _ => bulk (Nat.succ m)) q) single np P Q true (bb_fin W L J oJ posA posB n sA))) (bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y) (Nat.shiftLeft TP (Nat.mul L W)) (Nat.shiftLeft TN (Nat.mul L W)))
 {bb_backOK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool → (Nat → Nat → Bool → Nat → Bool) → Bool}
 (bb_backOK_def : ∀ (W FP FT FC L RS ST SQ J : Nat) (X Y G ctab seg OFF plist np posA posB n : Nat) (nP nN sA : Bool) (single : Nat → Nat → Bool → Nat → Bool), bb_backOK W FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n nP nN sA single = (fun (oJ o2 Glo : Nat) => bb_stage W FT FC L J RS ST ctab (Nat.shiftLeft 1 (Nat.add FP 8)) (bb_thrV W SQ seg 1 (Nat.mul OFF oJ) Glo nP) (bb_thrV W SQ seg 2 (Nat.mul OFF oJ) Glo nN) plist np posA posB n sA single oJ o2 (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L)))) (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L)))) X Y) (bb_onesN W J) (bb_onesN W (Nat.add J (Nat.mul 2 L))) (bb_glow W J G))
include bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def in
theorem bb_sp1_spec {W FT FC L RS Bc ctab X Y TP TN : ℕ} {bulk : ℕ → ℕ}
  {single : ℕ → ℕ → Bool → ℕ → Bool} {SP : ℕ → ℕ → Bool → Prop}
  (hSP : ∀ j q sg, q < RS →
   ((1 ≤ q ∧ bb_spVal W FT L Bc sg (bb_win W L X j) (bb_win W L Y j)
     (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q) (bb_lane W TP j)
     (bb_lane W TN j) = true) ∨ single j q sg (bb_lane W (bulk q) (j+L)) = true) → SP j q sg)
  (e Pa Qa : ℕ) (ok : Bool) (f : ℕ → ℕ → Bool → Bool) :
  ∃ Pa' Qa' ok', bb_sp1 W FT FC L RS Bc ctab X Y TP TN e bulk single Pa Qa ok f = f Pa' Qa' ok' ∧
   (ok' = true → ok = true) ∧
   (∀ i, Pa'.testBit i = true → Pa.testBit i = true ∨
    ∃ j q, i = j*W+q ∧ (ok' = true → SP j q true)) ∧
   (∀ i, Qa'.testBit i = true → Qa.testBit i = true ∨
    ∃ j q, i = j*W+q ∧ (ok' = true → SP j q false)) := by
 rw [bb_sp1_def, bb_force_eq bb_force_def]
 beta_reduce
 generalize Nat.beq (bb_ps e) 1 = sg
 generalize Nat.beq (bb_pk e) 1 = kd
 cases sg <;> cases kd
 ·
  refine ⟨Pa, Qa ||| 1<<<(bb_pj e*W+bb_pq e), _, rfl,
   fun h => ((Bool.and_eq_true _ _).mp h).1, fun i hi => Or.inl hi, fun i hi => ?_⟩
  rcases testBit_lor_one _ _ _ hi with h' | h'
  ·
   exact Or.inl h'
  ·
   refine Or.inr ⟨_, _, h', fun h => ?_⟩
   simp only [Bool.and_eq_true] at h
   exact hSP _ _ _ (Nat.le_of_ble_eq_true h.2.1) (Or.inl ⟨Nat.le_of_ble_eq_true h.2.2.1, h.2.2.2⟩)
 ·
  refine ⟨Pa, Qa ||| 1<<<(bb_pj e*W+bb_pq e), _, rfl,
   fun h => ((Bool.and_eq_true _ _).mp h).1, fun i hi => Or.inl hi, fun i hi => ?_⟩
  rcases testBit_lor_one _ _ _ hi with h' | h'
  ·
   exact Or.inl h'
  ·
   refine Or.inr ⟨_, _, h', fun h => ?_⟩
   simp only [Bool.and_eq_true] at h
   exact hSP _ _ _ (Nat.le_of_ble_eq_true h.2.1) (Or.inr h.2.2)
 ·
  refine ⟨Pa ||| 1<<<(bb_pj e*W+bb_pq e), Qa, _, rfl,
   fun h => ((Bool.and_eq_true _ _).mp h).1, fun i hi => ?_, fun i hi => Or.inl hi⟩
  rcases testBit_lor_one _ _ _ hi with h' | h'
  ·
   exact Or.inl h'
  ·
   refine Or.inr ⟨_, _, h', fun h => ?_⟩
   simp only [Bool.and_eq_true] at h
   exact hSP _ _ _ (Nat.le_of_ble_eq_true h.2.1) (Or.inl ⟨Nat.le_of_ble_eq_true h.2.2.1, h.2.2.2⟩)
 ·
  refine ⟨Pa ||| 1<<<(bb_pj e*W+bb_pq e), Qa, _, rfl,
   fun h => ((Bool.and_eq_true _ _).mp h).1, fun i hi => ?_, fun i hi => Or.inl hi⟩
  rcases testBit_lor_one _ _ _ hi with h' | h'
  ·
   exact Or.inl h'
  ·
   refine Or.inr ⟨_, _, h', fun h => ?_⟩
   simp only [Bool.and_eq_true] at h
   exact hSP _ _ _ (Nat.le_of_ble_eq_true h.2.1) (Or.inr h.2.2)
include bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def in
theorem bb_sps_spec {W FT FC L RS Bc ctab X Y TP TN plist : ℕ} {bulk : ℕ → ℕ}
  {single : ℕ → ℕ → Bool → ℕ → Bool} {SP : ℕ → ℕ → Bool → Prop}
  (hSP : ∀ j q sg, q < RS →
   ((1 ≤ q ∧ bb_spVal W FT L Bc sg (bb_win W L X j) (bb_win W L Y j)
     (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q) (bb_lane W TP j)
     (bb_lane W TN j) = true) ∨ single j q sg (bb_lane W (bulk q) (j+L)) = true) → SP j q sg) :
  ∀ (np Pa Qa : ℕ) (ok : Bool) (f : ℕ → ℕ → Bool → Bool),
  ∃ Pa' Qa' ok', bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single np Pa Qa ok f
    = f Pa' Qa' ok' ∧
   (ok' = true → ok = true) ∧
   (∀ i, Pa'.testBit i = true → Pa.testBit i = true ∨
    ∃ j q, i = j*W+q ∧ (ok' = true → SP j q true)) ∧
   (∀ i, Qa'.testBit i = true → Qa.testBit i = true ∨
    ∃ j q, i = j*W+q ∧ (ok' = true → SP j q false)) := by
 intro np
 induction np with
 | zero =>
  intro Pa Qa ok f
  refine ⟨Pa, Qa, ok, ?_, fun h => h, fun i hi => Or.inl hi, fun i hi => Or.inl hi⟩
  rw [bb_sps_def]
  rfl
 | succ np ih =>
  intro Pa Qa ok f
  have hs : bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single (np+1) Pa Qa ok f
    = bb_sp1 W FT FC L RS Bc ctab X Y TP TN (Nat.shiftRight plist (Nat.mul 32 np)) bulk single
      Pa Qa ok (fun P2 Q2 ok2 =>
       bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single np P2 Q2 ok2 f) := by
   rw [bb_sps_def]
  obtain ⟨P1, Q1, ok1, e1, h1, h1p, h1q⟩ := bb_sp1_spec bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def hSP (Nat.shiftRight plist (Nat.mul 32 np))
   Pa Qa ok (fun P2 Q2 ok2 =>
    bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single np P2 Q2 ok2 f)
  obtain ⟨P2, Q2, ok2, e2, h2, h2p, h2q⟩ := ih P1 Q1 ok1 f
  refine ⟨P2, Q2, ok2, by rw [hs, e1, e2], fun h => h1 (h2 h), fun i hi => ?_, fun i hi => ?_⟩
  ·
   rcases h2p i hi with h' | h'
   ·
    rcases h1p i h' with h'' | ⟨j, q, hj, hsg⟩
    ·
     exact Or.inl h''
    ·
     exact Or.inr ⟨j, q, hj, fun h => hsg (h2 h)⟩
   ·
    exact Or.inr h'
  ·
   rcases h2q i hi with h' | h'
   ·
    rcases h1q i h' with h'' | ⟨j, q, hj, hsg⟩
    ·
     exact Or.inl h''
    ·
     exact Or.inr ⟨j, q, hj, fun h => hsg (h2 h)⟩
   ·
    exact Or.inr h'
include pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bitP_def bb_bitQ_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def bb_pcL_def bb_altB_def bb_fin_def bb_bulkD_def bb_offs_def bb_bulk0_def bb_stage_def in
theorem stage_positions {W w8 FT FC L J RS ST ctab Bc TP TN plist np posA posB n o2 SX SY X Y : ℕ}
  {sA : Bool} {single : ℕ → ℕ → Bool → ℕ → Bool} (hW : W = 8*w8) (hw8 : 8 ≤ w8)
  (hJ : J < 2^20) (hRS0 : 0 < RS) (hRS : RS ≤ 64) (hST : 0 < ST) (hAB : posA ≤ posB)
  {bk : ℕ → ℕ} (hbk0 : bk 0 = bb_bulk0 W FT L Bc (ones W J) X)
  (hbk : ∀ m, bk (m+1) = bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y (m+1))
  {GP GQ : ℕ → Prop}
  (hgp : ∀ q < RS, ∀ j < J, posA ≤ W*j+q → W*j+q ≤ posB →
   (bb_bitP W L (ones W J) o2 (bk q) (Nat.shiftLeft TP (Nat.mul L W))).testBit (W*j) = true →
   GP (W*j+q))
  (hgq : ∀ q < RS, ∀ j < J, posA ≤ W*j+q → W*j+q ≤ posB →
   (bb_bitQ W L (ones W J) o2 (bk q) (Nat.shiftLeft TN (Nat.mul L W))).testBit (W*j) = true →
   GQ (W*j+q))
  (hsv : ∀ j q sg, q < RS → 1 ≤ q → posA ≤ j*W+q → j*W+q ≤ posB →
   bb_spVal W FT L Bc sg (bb_win W L X j) (bb_win W L Y j) (bb_tapR W FT FC L RS ctab q)
    (bb_tapI W FT FC L RS ctab q) (bb_lane W TP j) (bb_lane W TN j) = true →
   if sg = true then GP (j*W+q) else GQ (j*W+q))
  (hsi : ∀ j q sg, q < RS → posA ≤ j*W+q → j*W+q ≤ posB →
   single j q sg (bb_lane W (bk q) (j+L)) = true →
   if sg = true then GP (j*W+q) else GQ (j*W+q))
  (hst : bb_stage W FT FC L J RS ST ctab Bc TP TN plist np posA posB n sA single (ones W J) o2
   SX SY X Y = true) :
  (L-1)*W ≤ posA ∧ posB < (J-L)*W ∧
  ∃ f : ℕ → ℕ, f 0 = posA ∧ (∀ k < n, f k < f (k+1)) ∧ (∀ k ≤ n, posA ≤ f k ∧ f k ≤ posB) ∧
   (∀ k ≤ n, f k%W < RS) ∧ ∀ k ≤ n, if (k%2 == 0) == sA then GP (f k) else GQ (f k) := by
 have hW0 : 0 < W := by omega
 have hW64 : 64 ≤ W := by omega
 rw [bb_stage_def] at hst
 beta_reduce at hst
 have hbke : ∀ q, Nat.rec (motive := fun _ => ℕ) (bb_bulk0 W FT L Bc (ones W J) X)
   (fun m _ => bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y (Nat.succ m)) q = bk q := by
  intro q
  cases q with
  | zero => exact hbk0.symm
  | succ m => exact (hbk m).symm
 have hq : ∀ r, 1 ≤ r → r ≤ Nat.sub (Nat.div RS ST) 1 → ST*r < RS := by
  intro r h1 h2
  have h3 : r+1 ≤ RS/ST := by
   have : r ≤ RS/ST-1 := h2
   omega
  have h4 := Nat.mul_le_mul_left ST h3
  have h5 := Nat.mul_div_le RS ST
  rw [Nat.mul_succ] at h4
  omega
 have hmod : ∀ (j q : ℕ), q < RS → (W*j+q)%W = q ∧ (W*j+q)/W = j ∧
   (j*W+q)%W = q := by
  intro j q hq'
  have hqW : q < W := by omega
  refine ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqW], ?_,
   by rw [mul_comm j W, Nat.mul_add_mod, Nat.mod_eq_of_lt hqW]⟩
  rw [Nat.mul_add_div hW0, Nat.div_eq_of_lt hqW, add_zero]
 have e0P := land_bits_of_eq pack_def ones_def bits_def hW0 (J := J)
  (bb_bitP_def W L (ones W J) o2 (bb_bulk0 W FT L Bc (ones W J) X) (Nat.shiftLeft TP (Nat.mul L W)))
 have e0Q := land_bits_of_eq pack_def ones_def bits_def hW0 (J := J)
  (bb_bitQ_def W L (ones W J) o2 (bb_bulk0 W FT L Bc (ones W J) X) (Nat.shiftLeft TN (Nat.mul L W)))
 have hpos : ∀ r, 1 ≤ r → 0 ≠ ST*r := by
  intro r hr h
  have : 0 < ST*r := Nat.mul_pos hST (by omega)
  omega
 obtain ⟨P1, Q1, e1, h1p, h1q⟩ := bb_offs_spec pack_def ones_def bits_def bb_force_def bb_bitP_def bb_bitQ_def bb_offs_def (J := J) (L := L) (o2 := o2)
  (TPs := Nat.shiftLeft TP (Nat.mul L W)) (TNs := Nat.shiftLeft TN (Nat.mul L W)) hW0 hST
  (bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y) (Nat.sub (Nat.div RS ST) 1)
  (fun r h1 h2 => lt_of_lt_of_le (hq r h1 h2) (by omega))
  (bb_bitP W L (ones W J) o2 (bb_bulk0 W FT L Bc (ones W J) X) (Nat.shiftLeft TP (Nat.mul L W)))
  (bb_bitQ W L (ones W J) o2 (bb_bulk0 W FT L Bc (ones W J) X) (Nat.shiftLeft TN (Nat.mul L W)))
  (fun P Q => bb_sps W FT FC L RS Bc ctab X Y TP TN plist
   (fun q => Nat.rec (motive := fun _ => ℕ) (bb_bulk0 W FT L Bc (ones W J) X)
    (fun m _ => bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y (Nat.succ m)) q) single np P Q true
   (bb_fin W L J (ones W J) posA posB n sA))
  (by
   intro i hi r hr1 _
   rw [e0P] at hi
   rw [(testBit_bits_imp pack_def bits_def hW0 _ _ _ hi).1]
   exact hpos r hr1)
  (by
   intro i hi r hr1 _
   rw [e0Q] at hi
   rw [(testBit_bits_imp pack_def bits_def hW0 _ _ _ hi).1]
   exact hpos r hr1)
 rw [e1] at hst
 beta_reduce at hst
 obtain ⟨P2, Q2, ok2, e2, _, h2p, h2q⟩ := bb_sps_spec bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def (W := W) (FT := FT) (FC := FC) (L := L)
  (RS := RS) (Bc := Bc) (ctab := ctab) (X := X) (Y := Y) (TP := TP) (TN := TN) (plist := plist)
  (bulk := fun q => Nat.rec (motive := fun _ => ℕ) (bb_bulk0 W FT L Bc (ones W J) X)
   (fun m _ => bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y (Nat.succ m)) q) (single := single)
  (SP := fun j q sg => q < RS ∧ (posA ≤ j*W+q → j*W+q ≤ posB →
   if sg = true then GP (j*W+q) else GQ (j*W+q)))
  (by
   intro j q sg hq' h
   refine ⟨hq', fun ha hb => ?_⟩
   rcases h with ⟨h1, h2⟩ | h
   ·
    exact hsv j q sg hq' h1 ha hb h2
   ·
    rw [hbke q] at h
    exact hsi j q sg hq' ha hb h)
  np P1 Q1 true (bb_fin W L J (ones W J) posA posB n sA)
 rw [e2] at hst
 have bulkeq : ∀ r, 1 ≤ r → bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y (ST*r) = bk (ST*r) := by
  intro r hr
  have h1 : 0 < ST*r := Nat.mul_pos hST (by omega)
  have h2 : ST*r = (ST*r-1)+1 := by omega
  rw [h2]
  exact (hbk _).symm
 have hP2 : ok2 = true → ∀ i, P2.testBit i = true →
   i%W < RS ∧ (posA ≤ i → i ≤ posB → GP i) := by
  intro hok i hi
  rcases h2p i hi with h' | ⟨j, q, hj, hsp⟩
  ·
   rcases h1p i h' with h'' | ⟨r, hr1, hr2, j, hjJ, hj, hb⟩
   ·
    rw [e0P] at h''
    obtain ⟨a1, a2, a3⟩ := testBit_bits_imp pack_def bits_def hW0 _ _ _ h''
    have hi' : W*(i/W)+0 = i := by
     have := Nat.div_add_mod i W
     omega
    refine ⟨by omega, fun ha hb => ?_⟩
    have := hgp 0 hRS0 (i/W) a2 (by omega) (by omega) (by rw [hbk0]; exact a3)
    rwa [hi'] at this
   ·
    have hqr := hq r hr1 hr2
    rw [bulkeq r hr1] at hb
    rw [hj]
    exact ⟨by rw [(hmod j _ hqr).1]; exact hqr, fun ha hb' => hgp _ hqr j hjJ ha hb' hb⟩
  ·
   obtain ⟨hq', hg⟩ := hsp hok
   rw [hj]
   exact ⟨by rw [(hmod j q hq').2.2]; exact hq', fun ha hb => by simpa using hg ha hb⟩
 have hQ2 : ok2 = true → ∀ i, Q2.testBit i = true →
   i%W < RS ∧ (posA ≤ i → i ≤ posB → GQ i) := by
  intro hok i hi
  rcases h2q i hi with h' | ⟨j, q, hj, hsp⟩
  ·
   rcases h1q i h' with h'' | ⟨r, hr1, hr2, j, hjJ, hj, hb⟩
   ·
    rw [e0Q] at h''
    obtain ⟨a1, a2, a3⟩ := testBit_bits_imp pack_def bits_def hW0 _ _ _ h''
    have hi' : W*(i/W)+0 = i := by
     have := Nat.div_add_mod i W
     omega
    refine ⟨by omega, fun ha hb => ?_⟩
    have := hgq 0 hRS0 (i/W) a2 (by omega) (by omega) (by rw [hbk0]; exact a3)
    rwa [hi'] at this
   ·
    have hqr := hq r hr1 hr2
    rw [bulkeq r hr1] at hb
    rw [hj]
    exact ⟨by rw [(hmod j _ hqr).1]; exact hqr, fun ha hb' => hgq _ hqr j hjJ ha hb' hb⟩
  ·
   obtain ⟨hq', hg⟩ := hsp hok
   rw [hj]
   exact ⟨by rw [(hmod j q hq').2.2]; exact hq', fun ha hb => by simpa using hg ha hb⟩
 obtain ⟨hok, hlo, hhi, f, hf0, hinc, hrg, hcls⟩ := bb_fin_positions pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_lsum_def bb_pcL_def bb_altB_def bb_fin_def hW hw8 hJ hAB
  (fun h i hi => lt_of_lt_of_le (hP2 h i hi).1 hRS)
  (fun h i hi => lt_of_lt_of_le (hQ2 h i hi).1 hRS) hst
 refine ⟨hlo, hhi, f, hf0, hinc, hrg, fun k hk => ?_, fun k hk => ?_⟩
 ·
  have h := hcls k hk
  split_ifs at h
  ·
   exact (hP2 hok _ h).1
  ·
   exact (hQ2 hok _ h).1
 ·
  have h := hcls k hk
  split_ifs at h with hc
  ·
   rw [if_pos hc]; exact (hP2 hok _ h).2 (hrg k hk).1 (hrg k hk).2
  ·
   rw [if_neg hc]; exact (hQ2 hok _ h).2 (hrg k hk).1 (hrg k hk).2
include pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bitP_def bb_bitQ_def bb_sf_def bb_glow_def bb_had_def bb_thrV_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def bb_pcL_def bb_altB_def bb_fin_def bb_bulkD_def bb_offs_def bb_bulk0_def bb_stage_def bb_backOK_def in
theorem back_block {C : ℚ → ℕ → Prop} {t₀ h : ℚ} (hh : 0 < h)
  {W w8 FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n s : ℕ} {nP nN sA : Bool}
  {single : ℕ → ℕ → Bool → ℕ → Bool} (hW : W = 8*w8) (hw8 : 8 ≤ w8) (hJ : J < 2^20)
  (hRS0 : 0 < RS) (hRS : RS ≤ 64) (hST : 0 < ST) (hAB : posA ≤ posB)
  (hsA : sA = decide (s%2 = 0)) (hBs : posB%W < RS)
  {Bc TP TN o2 SX SY : ℕ} (hBc : Bc = Nat.shiftLeft 1 (Nat.add FP 8))
  (hTP : TP = bb_thrV W SQ seg 1 (Nat.mul OFF (ones W J)) (bb_glow W J G) nP)
  (hTN : TN = bb_thrV W SQ seg 2 (Nat.mul OFF (ones W J)) (bb_glow W J G) nN)
  (ho2 : o2 = bb_onesN W (Nat.add J (Nat.mul 2 L)))
  (hSX : SX = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L))))
  (hSY : SY = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L))))
  {bk : ℕ → ℕ} (hbk0 : bk 0 = bb_bulk0 W FT L Bc (ones W J) X)
  (hbk : ∀ m, bk (m+1) = bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y (m+1))
  (hgp : ∀ q < RS, ∀ j < J, posA ≤ W*j+q → W*j+q ≤ posB →
   (bb_bitP W L (ones W J) o2 (bk q) (Nat.shiftLeft TP (Nat.mul L W))).testBit (W*j) = true →
   ∀ i, i%2 = 0 → C (t₀+h*((j*RS+q : ℕ) : ℚ)) i)
  (hgq : ∀ q < RS, ∀ j < J, posA ≤ W*j+q → W*j+q ≤ posB →
   (bb_bitQ W L (ones W J) o2 (bk q) (Nat.shiftLeft TN (Nat.mul L W))).testBit (W*j) = true →
   ∀ i, i%2 = 1 → C (t₀+h*((j*RS+q : ℕ) : ℚ)) i)
  (hsv : ∀ j q sg, q < RS → 1 ≤ q → posA ≤ j*W+q → j*W+q ≤ posB →
   bb_spVal W FT L Bc sg (bb_win W L X j) (bb_win W L Y j) (bb_tapR W FT FC L RS ctab q)
    (bb_tapI W FT FC L RS ctab q) (bb_lane W TP j) (bb_lane W TN j) = true →
   ∀ i, i%2 = (if sg = true then 0 else 1) → C (t₀+h*((j*RS+q : ℕ) : ℚ)) i)
  (hsi : ∀ j q sg, q < RS → posA ≤ j*W+q → j*W+q ≤ posB →
   single j q sg (bb_lane W (bk q) (j+L)) = true →
   ∀ i, i%2 = (if sg = true then 0 else 1) → C (t₀+h*((j*RS+q : ℕ) : ℚ)) i)
  (hok : bb_backOK W FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n nP nN sA
   single = true) :
  (L-1)*W ≤ posA ∧ posB < (J-L)*W ∧
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧
   τ 0 = t₀+h*((posA/W*RS+posA%W : ℕ) : ℚ) ∧
   τ n ≤ t₀+h*((posB/W*RS+posB%W : ℕ) : ℚ) ∧
   ∀ i : ℕ, i ≤ n → C (τ i) (s+i) := by
 have hW0 : 0 < W := by omega
 have hmod : ∀ (j q : ℕ), q < RS → (W*j+q)%W = q ∧ (W*j+q)/W = j ∧
   (j*W+q)%W = q ∧ (j*W+q)/W = j := by
  intro j q hq'
  have hqW : q < W := by omega
  refine ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqW], ?_,
   by rw [mul_comm j W, Nat.mul_add_mod, Nat.mod_eq_of_lt hqW], ?_⟩
  ·
   rw [Nat.mul_add_div hW0, Nat.div_eq_of_lt hqW, add_zero]
  ·
   rw [mul_comm j W, Nat.mul_add_div hW0, Nat.div_eq_of_lt hqW, add_zero]
 have hst : bb_stage W FT FC L J RS ST ctab Bc TP TN plist np posA posB n sA single (ones W J) o2
   SX SY X Y = true := by
  rw [bb_backOK_def] at hok
  beta_reduce at hok
  rw [bb_onesN_eq pack_def ones_def bb_onesN_def hW0 J] at hok
  rw [hBc, hTP, hTN, ho2, hSX, hSY]
  exact hok
 obtain ⟨hlo, hhi, f, hf0, hinc, hrg, hsl, hcls⟩ := stage_positions pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bitP_def bb_bitQ_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def bb_pcL_def bb_altB_def bb_fin_def bb_bulkD_def bb_offs_def bb_bulk0_def bb_stage_def
  (GP := fun p => ∀ i, i%2 = 0 → C (t₀+h*((p/W*RS+p%W/1 : ℕ) : ℚ)) i)
  (GQ := fun p => ∀ i, i%2 = 1 → C (t₀+h*((p/W*RS+p%W/1 : ℕ) : ℚ)) i)
  hW hw8 hJ hRS0 hRS hST hAB hbk0 hbk
  (fun q hq j hj ha hb hbit => by
   beta_reduce
   rw [(hmod j q hq).1, (hmod j q hq).2.1, Nat.div_one]
   exact hgp q hq j hj ha hb hbit)
  (fun q hq j hj ha hb hbit => by
   beta_reduce
   rw [(hmod j q hq).1, (hmod j q hq).2.1, Nat.div_one]
   exact hgq q hq j hj ha hb hbit)
  (fun j q sg hq h1 ha hb hv => by
   have := hsv j q sg hq h1 ha hb hv
   cases sg
   ·
    rw [if_neg (by simp)]
    beta_reduce
    rw [(hmod j q hq).2.2.1, (hmod j q hq).2.2.2, Nat.div_one]
    exact fun i hi => this i (by simpa using hi)
   ·
    rw [if_pos rfl]
    beta_reduce
    rw [(hmod j q hq).2.2.1, (hmod j q hq).2.2.2, Nat.div_one]
    exact fun i hi => this i (by simpa using hi))
  (fun j q sg hq ha hb hv => by
   have := hsi j q sg hq ha hb hv
   cases sg
   ·
    rw [if_neg (by simp)]
    beta_reduce
    rw [(hmod j q hq).2.2.1, (hmod j q hq).2.2.2, Nat.div_one]
    exact fun i hi => this i (by simpa using hi)
   ·
    rw [if_pos rfl]
    beta_reduce
    rw [(hmod j q hq).2.2.1, (hmod j q hq).2.2.2, Nat.div_one]
    exact fun i hi => this i (by simpa using hi))
  hst
 exact ⟨hlo, hhi, points_block hh hW0 hsA hBs hf0 hinc (fun k hk => (hrg k hk).2) hsl
  (by simpa only [Nat.div_one] using hcls)⟩
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_bitP : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitP_def : ∀ (W L oJ o2 D TPs : Nat), bb_bitP W L oJ o2 D TPs = Nat.land (Nat.shiftRight (Nat.sub (Nat.add D (Nat.mul (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft 1 (Nat.sub W 3))) o2)) TPs) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
include pack_def lane_def ones_def bb_bitP_def in
theorem bitP_lane {W L J : ℕ} (hW : 0 < W) {d tp : ℕ → ℕ} {D TP : ℕ}
  (hD : D = pack W (J+2*L) d) (hTP : TP = pack W J tp)
  (hle : ∀ j < J, tp j ≤ d (j+L)+(2^(W-2)+2^(W-3)))
  (hlt : ∀ i < J+2*L, d i+(2^(W-2)+2^(W-3)) < 2^W) {j : ℕ} (hj : j < J) :
  (bb_bitP W L (ones W J) (ones W (J+2*L)) D (Nat.shiftLeft TP (Nat.mul L W))).testBit (W*j)
   = decide (2^(W-1) ≤ d (j+L)+(2^(W-2)+2^(W-3))-tp j) := by
 have hsub : ∀ i < J+2*L, (fun i => if i < L+J then (if i < L then 0 else tp (i-L)) else 0) i
   ≤ (fun i => d i+(2^(W-2)+2^(W-3))) i := by
  intro i _
  beta_reduce
  split_ifs with h1 h2
  ·
   exact Nat.zero_le _
  ·
   have := hle (i-L) (by omega)
   rwa [Nat.sub_add_cancel (by omega)] at this
  ·
   exact Nat.zero_le _
 have epos : W-1+L*W+W*j = W*(j+L)+(W-1) := by ring
 rw [bb_bitP_def, thr_shift pack_def hTP, hD]
 simp only [fn_add, fn_sub, fn_mul, fn_land, fn_shr, fn_shl', Nat.one_shiftLeft]
 rw [const_mul_ones pack_def ones_def, pack_add pack_def, pack_sub pack_def hsub, Nat.testBit_and, ones_testBit pack_def ones_def hW J j hj,
  Bool.and_true, Nat.testBit_shiftRight, epos,
  testBit_pack pack_def lane_def (fun i hi => lt_of_le_of_lt (Nat.sub_le _ _) (hlt i hi)) (by omega) (by omega),
  testBit_top hW (lt_of_le_of_lt (Nat.sub_le _ _) (hlt _ (by omega)))]
 beta_reduce
 rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel]
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_bitQ : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitQ_def : ∀ (W L oJ o2 D TNs : Nat), bb_bitQ W L oJ o2 D TNs = Nat.land (Nat.shiftRight (Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.sub W 1)) (Nat.shiftLeft 1 (Nat.sub W 2))) (Nat.shiftLeft 1 (Nat.sub W 3))) o2) TNs) D) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
include pack_def lane_def ones_def bb_bitQ_def in
theorem bitQ_lane {W L J : ℕ} (hW : 3 ≤ W) {d tn : ℕ → ℕ} {D TN : ℕ}
  (hD : D = pack W (J+2*L) d) (hTN : TN = pack W J tn)
  (hle : ∀ j < J, tn j+d (j+L) ≤ 2^(W-1)+2^(W-2)+2^(W-3))
  (hlt : ∀ i < J+2*L, d i ≤ 2^(W-1)+2^(W-2)+2^(W-3)) {j : ℕ} (hj : j < J) :
  (bb_bitQ W L (ones W J) (ones W (J+2*L)) D (Nat.shiftLeft TN (Nat.mul L W))).testBit (W*j)
   = decide (2^(W-1) ≤ 2^(W-1)+2^(W-2)+2^(W-3)-tn j-d (j+L)) := by
 have hC : 2^(W-1)+2^(W-2)+2^(W-3) < 2^W := by
  have h1 : 2^W = 2*2^(W-1) := by rw [← pow_succ']; congr 1; omega
  have h2 : 2^(W-1) = 2*2^(W-2) := by rw [← pow_succ']; congr 1; omega
  have h3 : 2^(W-2) = 2*2^(W-3) := by rw [← pow_succ']; congr 1; omega
  have h4 : 0 < 2^(W-3) := by positivity
  omega
 have hs1 : ∀ i < J+2*L, (fun i => if i < L+J then (if i < L then 0 else tn (i-L)) else 0) i
   ≤ (fun _ : ℕ => 2^(W-1)+2^(W-2)+2^(W-3)) i := by
  intro i _
  beta_reduce
  split_ifs with h1 h2
  ·
   exact Nat.zero_le _
  ·
   have := hle (i-L) (by omega)
   omega
  ·
   exact Nat.zero_le _
 have hs2 : ∀ i < J+2*L, d i ≤ (fun i => (fun _ : ℕ => 2^(W-1)+2^(W-2)+2^(W-3)) i
   - (fun i => if i < L+J then (if i < L then 0 else tn (i-L)) else 0) i) i := by
  intro i hi
  beta_reduce
  split_ifs with h1 h2
  ·
   exact hlt i hi
  ·
   have := hle (i-L) (by omega)
   rw [Nat.sub_add_cancel (by omega)] at this
   omega
  ·
   exact hlt i hi
 have epos : W-1+L*W+W*j = W*(j+L)+(W-1) := by ring
 rw [bb_bitQ_def, thr_shift pack_def hTN, hD]
 simp only [fn_add, fn_sub, fn_mul, fn_land, fn_shr, fn_shl', Nat.one_shiftLeft]
 rw [const_mul_ones pack_def ones_def, pack_sub pack_def hs1, pack_sub pack_def hs2, Nat.testBit_and, ones_testBit pack_def ones_def (by omega) J j hj,
  Bool.and_true, Nat.testBit_shiftRight, epos,
  testBit_pack pack_def lane_def (fun i _ => lt_of_le_of_lt (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hC)
   (by omega) (by omega),
  testBit_top (by omega) (lt_of_le_of_lt (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hC)]
 beta_reduce
 rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel]
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_bulk0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulk0_def : ∀ (W FT L Bc oJ X : Nat), bb_bulk0 W FT L Bc oJ X = Nat.shiftLeft (Nat.add (Nat.shiftLeft X FT) (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft Bc FT)) oJ)) (Nat.mul L W))
include pack_def ones_def bb_bulk0_def in
theorem bulk0_pack (W FT L Bc J : ℕ) (x : ℕ → ℕ) :
  bb_bulk0 W FT L Bc (ones W J) (pack W J x)
   = pack W (J+2*L) (fun i => if i < L+J then
    (if i < L then 0 else 2^FT*x (i-L)+(2^(W-2)-Bc*2^FT)) else 0) := by
 rw [bb_bulk0_def]
 simp only [fn_add, fn_sub, fn_mul, fn_shl', Nat.one_shiftLeft]
 rw [Nat.shiftLeft_eq (pack W J x), mul_comm (pack W J x), pack_mul pack_def, Nat.shiftLeft_eq Bc,
  const_mul_ones pack_def ones_def, pack_add pack_def, mul_comm L W, pack_shiftLeft pack_def, pack_extend pack_def (by omega : L+J ≤ J+2*L)]
end
-- Back end, thresholds: the Gaussian vector.
namespace Front
lemma tbl_poly (a0 a1 a2 a3 a4 x : ℝ) :
  HasDerivAt (fun τ : ℝ => a0+a1*τ+a2*τ^2+a3*τ^3+a4*τ^4)
   (a1+2*a2*x+3*a3*x^2+4*a4*x^3) x := by
 have hid:=hasDerivAt_id' x
 have h:=((((hid.const_mul a1).const_add a0).fun_add ((hid.fun_pow 2).const_mul a2)).fun_add
  ((hid.fun_pow 3).const_mul a3)).fun_add ((hid.fun_pow 4).const_mul a4)
 refine h.congr_deriv ?_
 norm_num
 ring
lemma tbl_he2 {y : ℝ} (hy : 0 ≤ y) : |Real.exp (-y)*(2*y-1)| ≤ 1 := by
 have h:=Real.quadratic_le_exp_of_nonneg hy
 have hp:=Real.exp_pos y
 rw [Real.exp_neg,inv_mul_eq_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
 constructor<;>nlinarith [sq_nonneg (y-1)]
lemma tbl_poly3 (a1 a2 a3 a4 x : ℝ) :
  HasDerivAt (fun τ : ℝ => a1+2*a2*τ+3*a3*τ^2+4*a4*τ^3)
   (2*a2+6*a3*x+12*a4*x^2) x := by
 have h:=tbl_poly a1 (2*a2) (3*a3) (4*a4) 0 x
 rw [show (fun τ:ℝ=>a1+2*a2*τ+3*a3*τ^2+4*a4*τ^3+0*τ^4)
  = fun τ=>a1+2*a2*τ+3*a3*τ^2+4*a4*τ^3 by funext τ;ring] at h
 exact h.congr_deriv (by ring)
section
variable {g : ℝ → ℝ}
 {a : ℝ}
 {c : ℝ}

lemma tbl_rolle {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x) {a b : ℝ} (hab : a < b)
  (ha : g a = 0) (hb : g b = 0) : ∃ c, a < c ∧ c < b ∧ g' c = 0 := by
 obtain ⟨c,hc,h0⟩:=exists_hasDerivAt_eq_zero hab
  (fun x _=>(h x).continuousAt.continuousWithinAt) (ha.trans hb.symm) (fun x _=>h x)
 exact ⟨c,hc.1,hc.2,h0⟩
end
lemma tbl_chord {f f1 f2 : ℝ → ℝ} (h0 : ∀ x, HasDerivAt f (f1 x) x)
  (h1 : ∀ x, HasDerivAt f1 (f2 x) x) {M t : ℝ} (hM : ∀ ξ, |f2 ξ| ≤ M) (ht0 : 0 ≤ t)
  (ht1 : t ≤ 1) : |f t-((1-t)*f 0+t*f 1)| ≤ M/8 := by
 have hM0:0≤M:=(abs_nonneg _).trans (hM 0)
 rcases eq_or_lt_of_le ht0 with rfl | ht0
 ·
  norm_num;linarith
 rcases eq_or_lt_of_le ht1 with rfl | ht1
 ·
  norm_num;linarith
 have hd:0<t*(1-t):=mul_pos ht0 (sub_pos.mpr ht1)
 obtain ⟨K,hK⟩:∃ K:ℝ,K*(t*(1-t))=f t-((1-t)*f 0+t*f 1) :=
  ⟨_,div_mul_cancel₀ _ hd.ne'⟩
 have hg:=fun x=>(h0 x).fun_sub (tbl_poly (f 0) (f 1-f 0+K) (-K) 0 0 x)
 obtain ⟨c1,a1,b1,e1⟩:=tbl_rolle hg ht0 (by ring) (by linear_combination -hK)
 obtain ⟨c2,a2,b2,e2⟩:=tbl_rolle hg ht1 (by linear_combination -hK) (by ring)
 obtain ⟨ξ,-,-,hξ⟩:=tbl_rolle (g':=fun x=>f2 x+2*K)
  (fun x=>((h1 x).fun_sub (tbl_poly3 _ _ _ _ x)).congr_deriv (by ring)) (b1.trans a2) e1 e2
 have hK':K= -f2 ξ/2:=by linarith
 have hw:t*(1-t)≤1/4:=by nlinarith [sq_nonneg (t-1/2)]
 rw [←hK,hK',abs_mul,abs_div,abs_neg,abs_of_pos hd,abs_two]
 exact (mul_le_mul (by linarith [hM ξ]) hw hd.le (by positivity)).trans_eq (by ring:M/2*(1/4)=M/8)
section
variable {a : ℝ}
 {c : ℝ}

theorem gauss_chord {a c x₀ t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
  |Real.exp (-(a*(x₀+t-c)^2/2))
    - ((1-t)*Real.exp (-(a*(x₀-c)^2/2))+t*Real.exp (-(a*(x₀+1-c)^2/2)))|
   ≤ a/8 := by
 have hq:∀ x:ℝ,HasDerivAt (fun τ:ℝ=>x₀+τ-c) 1 x:=fun x=>by
  simpa using ((hasDerivAt_id' x).const_add x₀).sub_const c
 have d0:∀ x:ℝ,HasDerivAt (fun τ:ℝ=>Real.exp (-(a*(x₀+τ-c)^2/2)))
   (Real.exp (-(a*(x₀+x-c)^2/2))*-(a*(x₀+x-c))) x:=fun x=>by
  refine ((((hq x).fun_pow 2).const_mul a).div_const 2).fun_neg.exp.congr_deriv ?_
  norm_num
  ring
 have key:=tbl_chord d0
  (f2:=fun τ=>Real.exp (-(a*(x₀+τ-c)^2/2))*(a^2*(x₀+τ-c)^2-a))
  (fun x=>by
   refine ((d0 x).fun_mul ((hq x).const_mul a).fun_neg).congr_deriv ?_
   ring)
  (M:=a) (t:=t)
  (fun ξ=>by
   have hy:0≤a*(x₀+ξ-c)^2/2:=by positivity
   rw [show Real.exp (-(a*(x₀+ξ-c)^2/2))*(a^2*(x₀+ξ-c)^2-a)
     = a*(Real.exp (-(a*(x₀+ξ-c)^2/2))*(2*(a*(x₀+ξ-c)^2/2)-1))
     by ring,abs_mul,abs_of_nonneg ha]
   exact (mul_le_mul_of_nonneg_left (tbl_he2 hy) ha).trans_eq (mul_one a))
  ht0 ht1
 simpa only [add_zero] using key
theorem gauss_ratio {a c x x' D : ℝ} (ha : 0 ≤ a) (h : |x-x'| ≤ 1) (hD : |x+x'-2*c| ≤ D) :
  Real.exp (-(a*(x-c)^2/2))
   ≤ Real.exp (-(a*(x'-c)^2/2))*Real.exp (a*D/2) := by
 rw [←Real.exp_add]
 have h1:(x'-x)*(x+x'-2*c)≤1*D :=
  (le_abs_self _).trans (by
   rw [abs_mul,abs_sub_comm];exact mul_le_mul h hD (abs_nonneg _) zero_le_one)
 exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 ha])
end
end Front
namespace BackThr
open Finset Real
theorem gauss_end_ge {ag : ℝ} {J : ℕ} (haJ : ag*(J : ℝ)^2 ≤ 23/10*Real.pi^2) :
  (1 : ℝ)/18 ≤ Real.exp (-(ag*((J : ℝ)/2)^2/2)) := by
 have h3:Real.exp 2.84*Real.exp 0.16=Real.exp 1^3:=by
  rw [←Real.exp_add,←Real.exp_nat_mul];norm_num
 have h4:=pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le three_ne_zero
 have h5:Real.exp 2.84≤18:=by nlinarith [Real.exp_pos 2.84,Real.add_one_le_exp (0.16:ℝ)]
 refine le_trans ?_ (Real.exp_le_exp.mpr (?_:-(2.84:ℝ)≤_))
 ·
  rw [Real.exp_neg,one_div];exact inv_anti₀ (Real.exp_pos _) h5
 ·
  nlinarith [Real.pi_pos,Real.pi_lt_d4]
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_glow : Nat → Nat → Nat → Nat}
 (bb_glow_def : ∀ (W J G : Nat), bb_glow W J G = Nat.sub (Nat.add (Nat.land G (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W)) 1)) (Nat.land (Nat.shiftRight G W) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.sub J 1) W)) (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W))))) (bb_onesN W (Nat.sub J 1)))

include pack_def bb_onesN_def bb_glow_def in
theorem glow_pack {W J G : ℕ} {gl : ℕ → ℕ} (hW : 0 < W) (hJ : 0 < J) (hG : G = pack W J gl)
  (hgl : ∀ j < J, 1 ≤ gl j ∧ gl j < 2^W) :
  bb_glow W J G = pack W J (fun j => if j+1 < J then (if j < J/2 then gl j else gl (j+1))-1 else 0) := by
 rw [bb_glow_def,bb_onesN_def]
 show ((G&&&((1<<<(J/2*W))-1))+((G>>>W)&&&((1<<<((J-1)*W))-(1<<<(J/2*W)))))
  - ((1<<<((J-1)*W))-1)/((1<<<W)-1)=_
 simp only [Nat.one_shiftLeft]
 obtain ⟨n,rfl⟩:∃ n,J=n+1:=⟨J-1,by omega⟩
 obtain ⟨d,hd⟩:∃ d,n=(n+1)/2+d:=⟨n-(n+1)/2,by omega⟩
 generalize (n+1)/2=h at hd ⊢
 subst hd
 have hfit:∀ j<h+d+1,gl j<2^W:=fun j hj=>(hgl j hj).2
 rw [Nat.add_sub_cancel,mul_comm h W,mul_comm (h+d) W,hG,
  ←Lane.ones_eq pack_def (ones:=fun w J=>pack w J fun _=>1) (fun _ _=>rfl) hW,
  Nat.and_two_pow_sub_one_eq_mod,
  show h+d+1=h+(d+1) by ring,Lane.pack_mod_lanes pack_def (d+1) (fun j hj=>hfit j (by omega)),
  show h+(d+1)=1+(h+d) by ring]
 have e1:=Lane.pack_shiftRight_lanes pack_def (m:=1) (h+d) (x:=gl)
  (fun j hj=>hfit j (by omega))
 rw [mul_one] at e1
 rw [e1,Lane.land_high_mask (Nat.mul_le_mul_left W (Nat.le_add_right h d))
   (Lane.pack_lt pack_def (fun j hj=>hfit (1+j) (by omega))),
  ←Nat.shiftRight_eq_div_pow,
  Lane.pack_shiftRight_lanes pack_def d (fun j hj=>hfit (1+j) (by omega))]
 have e2:pack W h gl+pack W d (fun j=>gl (1+(h+j)))*2^(W*h)
   = pack W (h+d) (fun j=>if j<h then gl j else gl (j+1)):=by
  rw [Lane.pack_split pack_def,mul_comm]
  congr 1
  ·
   exact Lane.pack_congr pack_def (fun j hj=>(if_pos hj).symm)
  ·
   congr 1
   exact Lane.pack_congr pack_def (fun j _=>by rw [if_neg (by omega)];congr 1;ring)
 rw [e2,Lane.pack_sub pack_def (fun j hj=>by
   split_ifs
   ·
    exact (hgl j (by omega)).1
   ·
    exact (hgl (j+1) (by omega)).1),
  show 1+(h+d)=h+d+1 by ring,Lane.pack_succ pack_def,if_neg (lt_irrefl _),zero_mul,
  add_zero]
 exact Lane.pack_congr pack_def (fun j hj=>(if_pos (by omega)).symm)
end
section
variable {c : ℝ}

lemma glo_core {c x : ℝ} {J j : ℕ} {gl : ℕ → ℕ} (hc : 2*c = J) (hj : j+1 < J)
  (hgl1 : ∀ i < J, 1 ≤ gl i) (hjx : (j : ℝ) ≤ x) (hxj : x ≤ j+1) :
  ∃ k < J, ((((if j < J/2 then gl j else gl (j+1))-1) : ℕ) : ℝ) = (gl k : ℝ)-1
   ∧ (x-c)^2 ≤ ((k : ℝ)-c)^2 ∧ |x-k| ≤ 1 ∧ |x+k-2*c| ≤ J := by
 have hJ:((j:ℝ)+1)+1≤J:=by exact_mod_cast hj
 have hj0:(0:ℝ)≤j:=Nat.cast_nonneg j
 by_cases hlt:j<J/2
 ·
  have h2:2*((j:ℝ)+1)≤J:=by exact_mod_cast (by omega:2*(j+1)≤J)
  refine ⟨j,by omega,by rw [if_pos hlt,Nat.cast_pred (hgl1 j (by omega))],by nlinarith,?_,?_⟩ <;>
   rw [abs_le]<;>constructor<;>linarith
 ·
  have h2:(J:ℝ)≤2*(j:ℝ)+1:=by exact_mod_cast (by omega:J≤2*j+1)
  refine ⟨j+1,hj,by rw [if_neg hlt,Nat.cast_pred (hgl1 (j+1) hj)],?_,?_,?_⟩<;>push_cast
  ·
   nlinarith
  all_goals rw [abs_le];constructor<;>linarith
theorem gl_chord {ag c s eG : ℝ} {FD J j : ℕ} {gl : ℕ → ℕ} (hag : 0 ≤ ag) (hj : j+1 < J)
  (hgl : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(ag*((i : ℝ)-c)^2/2))| ≤ eG)
  (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
  |2^FD*Real.exp (-(ag*(((j : ℝ)+s)-c)^2/2))-((1-s)*(gl j : ℝ)+s*(gl (j+1) : ℝ))| ≤ 2^FD*(ag/8)+eG := by
 have h1:=abs_le.mp (hgl j (by omega))
 have h2:=hgl (j+1) hj
 have h3:=abs_le.mp (Front.gauss_chord (c:=c) (x₀:=j) hag hs0 hs1)
 have hS:(0:ℝ)≤2^FD:=by positivity
 have h1s:=sub_nonneg.mpr hs1
 push_cast [abs_le] at h2
 rw [abs_le]
 constructor<;>linarith [mul_le_mul_of_nonneg_left h1.1 h1s,mul_le_mul_of_nonneg_left h1.2 h1s,
  mul_le_mul_of_nonneg_left h2.1 hs0,mul_le_mul_of_nonneg_left h2.2 hs0,
  mul_le_mul_of_nonneg_left h3.1 hS,mul_le_mul_of_nonneg_left h3.2 hS]
theorem gl_ge {ag c eG : ℝ} {FD J i : ℕ} {gl : ℕ → ℕ} (hag : 0 ≤ ag) (hc : 2*c = J) (hi : i < J)
  (hgl : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(ag*((i : ℝ)-c)^2/2))| ≤ eG) :
  2^FD*Real.exp (-(ag*((J : ℝ)/2)^2/2))-eG ≤ gl i := by
 have h1:=(abs_le.mp (hgl i hi)).1
 have hi0:(0:ℝ)≤ i:=Nat.cast_nonneg i
 have hiJ:(i:ℝ)≤J:=by exact_mod_cast hi.le
 have h2:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
  rw [←hc]
  nlinarith [mul_nonneg hag (mul_nonneg hi0 (sub_nonneg.mpr (hiJ.trans_eq hc.symm)))] :
  -(ag*((J:ℝ)/2)^2/2)≤ -(ag*((i:ℝ)-c)^2/2))) (by positivity:(0:ℝ)≤2^FD)
 linarith only [h1,h2]
theorem glo_le {ag c x eG : ℝ} {FD J j : ℕ} {gl : ℕ → ℕ} (hag : 0 ≤ ag) (hc : 2*c = J) (hj : j+1 < J)
  (hgl : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(ag*((i : ℝ)-c)^2/2))| ≤ eG) (hgl1 : ∀ i < J, 1 ≤ gl i)
  (hjx : (j : ℝ) ≤ x) (hxj : x ≤ j+1) :
  ((((if j < J/2 then gl j else gl (j+1))-1) : ℕ) : ℝ) ≤ 2^FD*Real.exp (-(ag*(x-c)^2/2))+(eG-1) := by
 obtain ⟨k,hk,e1,e2,-,-⟩:=glo_core hc hj hgl1 hjx hxj
 linarith only [(abs_le.mp (hgl k hk)).2,e1,mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hag) zero_le_two))) (by positivity:(0:ℝ)≤2^FD)]
theorem glo_ge {ag c x eG ρ : ℝ} {FD J j : ℕ} {gl : ℕ → ℕ} (hag : 0 ≤ ag) (hc : 2*c = J) (hj : j+1 < J)
  (hρ : Real.exp (ag*J/2) ≤ ρ)
  (hgl : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(ag*((i : ℝ)-c)^2/2))| ≤ eG) (hgl1 : ∀ i < J, 1 ≤ gl i)
  (hjx : (j : ℝ) ≤ x) (hxj : x ≤ j+1) :
  2^FD*Real.exp (-(ag*(x-c)^2/2)) ≤ ρ*(((((if j < J/2 then gl j else gl (j+1))-1) : ℕ) : ℝ)+eG+1) := by
 obtain ⟨k,hk,e1,-,e3,e4⟩:=glo_core hc hj hgl1 hjx hxj
 have h1:=neg_le_sub_iff_le_add.mp (abs_le.mp (hgl k hk)).1
 have hS:(0:ℝ)≤2^FD:=by positivity
 rw [e1]
 linarith only [mul_le_mul_of_nonneg_left (Front.gauss_ratio hag e3 e4) hS,
  mul_le_mul h1 hρ (Real.exp_pos _).le ((mul_nonneg hS (Real.exp_pos _).le).trans h1)]
end
section
variable {g : ℝ → ℝ}

theorem scale_sub {θ Sc g eG : ℝ} {FD μ glo δ : ℕ} (hSc : 0 < Sc) (hg : 0 < g)
  (hglo : (glo : ℝ) ≤ 2^FD*g+(eG-1)) (hθ : (μ : ℝ)*2^FD ≤ -θ*Sc)
  (hδ : (μ : ℝ)*(eG-1) ≤ δ) :
  θ*(Sc*g) ≤ (((δ : ℤ)-((μ*glo : ℕ) : ℤ) : ℤ) : ℝ) := by
 have h1:=mul_le_mul_of_nonneg_right hθ hg.le
 have h2:=mul_le_mul_of_nonneg_left hglo (Nat.cast_nonneg μ)
 push_cast
 nlinarith only [h1,h2,hδ]
theorem scale_add {θ Sc g eG ρ : ℝ} {FD μ glo δ : ℕ} (hSc : 0 < Sc) (hg : 0 < g) (hρ : 0 < ρ)
  (hgup : 2^FD*g ≤ ρ*((glo : ℝ)+eG+1)) (hθ : θ*Sc*ρ ≤ (μ : ℝ)*2^FD)
  (hδ : (μ : ℝ)*(eG+1) ≤ δ) :
  θ*(Sc*g) ≤ ((((μ*glo : ℕ) : ℤ)+(δ : ℤ) : ℤ) : ℝ) := by
 push_cast
 have hS:(0:ℝ)<2^FD:=by positivity
 rcases le_or_gt θ 0 with h0 | h0
 ·
  exact (mul_nonpos_of_nonpos_of_nonneg h0 (mul_pos hSc hg).le).trans (by positivity)
 ·
  have hP:=nonneg_of_mul_nonneg_right ((mul_pos hS hg).le.trans hgup) hρ
  exact le_of_mul_le_mul_left (by
   nlinarith only [mul_le_mul_of_nonneg_left hgup (mul_pos h0 hSc).le,
    mul_le_mul_of_nonneg_right hθ hP,hδ,hS]) hS
end
end BackThr
-- Back end, thresholds: segments, margin and the two threshold lanes.
namespace BackThr
open Finset Real
theorem seg_frac {t T0 H x a b πl πu : ℝ} {N s s' j : ℕ} (hN : ⌊√(t/(2*π))⌋₊ = N) (ht0 : 0 < t)
  (hπl : πl ≤ π) (hπu : π ≤ πu) (hH : 0 < H) (ht : t = T0+H*x) (hsj : s ≤ j) (hjs : j+1 ≤ s')
  (hjx : (j : ℝ) ≤ x) (hxj : x < j+1) (hb0 : 0 ≤ b)
  (ha : a ≤ 0 ∨ 2*πu*((N : ℝ)+a)^2 ≤ T0+H*s)
  (hb : 1 ≤ b ∨ T0+H*s' ≤ 2*πl*((N : ℝ)+b)^2) :
  a ≤ √(t/(2*π)) - ⌊√(t/(2*π))⌋₊ ∧ √(t/(2*π)) - ⌊√(t/(2*π))⌋₊ < b := by
 have hπ := Real.pi_pos
 have h0 := Real.sqrt_nonneg (t/(2*π))
 rw [hN]
 have hN1 : (N : ℝ) ≤ √(t/(2*π)) := hN ▸ Nat.floor_le h0
 have hN2 : √(t/(2*π)) < (N : ℝ)+1 := hN ▸ Nat.lt_floor_add_one _
 constructor
 ·
  rcases ha with ha | ha
  ·
   linarith only [ha, hN1]
  ·
   have h1 : (s : ℝ) ≤ x := le_trans (by exact_mod_cast hsj) hjx
   have h2 : ((N : ℝ)+a)^2 ≤ t/(2*π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [ha, ht, mul_le_mul_of_nonneg_left h1 hH.le,
     mul_le_mul_of_nonneg_right hπu (sq_nonneg ((N : ℝ)+a))]
   linarith only [Real.le_sqrt_of_sq_le h2]
 ·
  rcases hb with hb | hb
  ·
   linarith only [hb, hN2]
  ·
   have h1 : x < (s' : ℝ) := lt_of_lt_of_le hxj (by exact_mod_cast hjs)
   have h2 : t/(2*π) < ((N : ℝ)+b)^2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hb, ht, mul_lt_mul_of_pos_left h1 hH,
     mul_le_mul_of_nonneg_right hπl (sq_nonneg ((N : ℝ)+b))]
   have h3 := Real.sqrt_lt_sqrt (by positivity) h2
   rw [Real.sqrt_sq (by positivity)] at h3
   linarith only [h3]
theorem tau_le {t T0 H x πl τ : ℝ} {N s j : ℕ} (hN : ⌊√(t/(2*π))⌋₊ = N) (ht : t = T0+H*x)
  (hH : 0 < H) (hjx : (j : ℝ) ≤ x) (hsj : s ≤ j) (hπl : πl ≤ π) (hτ : 0 < τ)
  (hτt : τ ≤ T0+H*s ∨ τ ≤ 2*πl*(N : ℝ)^2) : τ ≤ t := by
 have hπ := Real.pi_pos
 rcases hτt with h | h
 ·
  have hsx : (s : ℝ) ≤ x := le_trans (by exact_mod_cast hsj) hjx
  linarith only [h, ht, mul_le_mul_of_nonneg_left hsx hH.le]
 ·
  rcases Nat.eq_zero_or_pos N with h0 | h0
  ·
   rw [h0] at h; norm_num at h; linarith only [h, hτ]
  ·
   have hfl := Nat.floor_le (Real.sqrt_nonneg (t/(2*π)))
   rw [hN] at hfl
   have h3 := (Real.le_sqrt' (by exact_mod_cast h0)).mp hfl
   rw [le_div_iff₀ (by positivity)] at h3
   linarith only [h, h3, mul_le_mul_of_nonneg_right hπl (sq_nonneg (N : ℝ))]
theorem same_lt {t τ cM cl LO b : ℝ} {N : ℕ} (hN : ⌊√(t/(2*π))⌋₊ = N) (hτ : 0 < τ) (hτt : τ ≤ t) (hcM : 0 < cM) (h1 : 1 ≤ cM^4*τ^3)
  (h2 : cl^2*((N : ℝ)+b) ≤ 1) (hLO : 0 < LO)
  (hp : √(t/(2*π)) - ⌊√(t/(2*π))⌋₊ < b) :
  5*t^(-(3/4 : ℝ))-LO*(t/(2*π))^(-(1/4 : ℝ)) < 5*cM-LO*cl := by
 have hπ := Real.pi_pos
 have ht : 0 < t := lt_of_lt_of_le hτ hτt
 have hx : 0 < t/(2*π) := by positivity
 have a1 := Lane.rpow_neg_three_quarters_le ht hcM
  (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτt 3) (by positivity)))
 have hr : √(t/(2*π)) < (N : ℝ)+b := by rw [hN] at hp; linarith only [hp]
 have hr0 : 0 < √(t/(2*π)) := Real.sqrt_pos.mpr hx
 have hy : 0 ≤ (t/(2*π))^(-(1/4 : ℝ)) := Real.rpow_nonneg hx.le _
 have h4 : ((t/(2*π))^(-(1/4 : ℝ)))^(4 : ℕ) = (√(t/(2*π))^(2 : ℕ))⁻¹ := by
  rw [Real.sq_sqrt hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have : (-(1/4 : ℝ))*((4 : ℕ) : ℝ) = -1 := by push_cast; ring
  rw [this, Real.rpow_neg hx.le, Real.rpow_one]
 have a2 : cl < (t/(2*π))^(-(1/4 : ℝ)) := by
  by_contra hle
  have h5 := pow_le_pow_left₀ hy (not_lt.mp hle) 4
  rw [h4, inv_le_iff_one_le_mul₀ (by positivity)] at h5
  have hz : 0 ≤ cl^(2 : ℕ) := sq_nonneg cl
  have h7 : 1 ≤ cl^(2 : ℕ) * √(t/(2*π)) := by
   by_contra h
   have h8 := mul_nonneg hz hr0.le
   nlinarith only [h5, h8, not_le.mp h]
  have h8 : 0 < cl^(2 : ℕ) := by
   rcases hz.eq_or_lt with h | h
   ·
    rw [← h, zero_mul] at h7; linarith only [h7]
   ·
    exact h
  linarith only [h7, h2, mul_lt_mul_of_pos_left hr h8]
 linarith only [a1, mul_lt_mul_of_pos_left a2 hLO]
theorem opp_le {t τ cM ch HI a : ℝ} {N : ℕ} (hN : ⌊√(t/(2*π))⌋₊ = N) (hτ : 0 < τ) (hτt : τ ≤ t) (hcM : 0 < cM) (h1 : 1 ≤ cM^4*τ^3)
  (hch : 0 < ch) (h2 : 1 ≤ ch^2*((N : ℝ)+a)) (hHI : 0 ≤ HI)
  (hp : a ≤ √(t/(2*π)) - ⌊√(t/(2*π))⌋₊) :
  5*t^(-(3/4 : ℝ))+HI*(t/(2*π))^(-(1/4 : ℝ)) ≤ 5*cM+HI*ch := by
 have hπ := Real.pi_pos
 have ht : 0 < t := lt_of_lt_of_le hτ hτt
 have hx : 0 < t/(2*π) := by positivity
 have a1 := Lane.rpow_neg_three_quarters_le ht hcM
  (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτt 3) (by positivity)))
 have hr : (N : ℝ)+a ≤ √(t/(2*π)) := by rw [hN] at hp; linarith only [hp]
 have hz : 0 < ch^(2 : ℕ) := by positivity
 have h3 : 1 ≤ ch^(2 : ℕ) * √(t/(2*π)) := h2.trans (mul_le_mul_of_nonneg_left hr hz.le)
 have h4 : t = 2*π * √(t/(2*π))^(2 : ℕ) := by rw [Real.sq_sqrt hx.le]; field_simp
 have h5 : 1 ≤ (ch^(2 : ℕ) * √(t/(2*π)))^(2 : ℕ) := one_le_pow₀ h3
 have a2 := Lane.rpow_neg_quarter_le ht hch (by
  rw [h4]
  linarith only [mul_le_mul_of_nonneg_left h5 hπ.le])
 linarith only [a1, mul_le_mul_of_nonneg_left a2 hHI]
theorem thr_same {t T0 H x b πl τ cM cl LO Sc E0 E1 M eG ag c : ℝ}
  {N s s' j FD J W OFF μ δ tp : ℕ} {u : ℤ} {gl : ℕ → ℕ}
  (hN : ⌊√(t/(2*π))⌋₊ = N) (ht : t = T0+H*x) (hH : 0 < H) (hjx : (j : ℝ) ≤ x) (hxj : x < j+1)
  (hsj : s ≤ j) (hjs : j+1 ≤ s') (hπl : πl ≤ π) (hb0 : 0 ≤ b)
  (hb : 1 ≤ b ∨ T0+H*s' ≤ 2*πl*((N : ℝ)+b)^2)
  (hLO0 : 0 < LO)
  (hτ : 0 < τ) (hτt : τ ≤ T0+H*s ∨ τ ≤ 2*πl*(N : ℝ)^2) (hcM : 0 < cM) (h1 : 1 ≤ cM^4*τ^3)
  (h2 : cl^2*((N : ℝ)+b) ≤ 1)
  (hSc : 0 < Sc) (hμ : 2*((μ : ℝ)*2^FD) ≤ (LO*cl-5*cM-2*E1)*Sc)
  (hag : 0 ≤ ag) (hc : 2*c = J) (hj : j+1 < J)
  (hgl : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(ag*((i : ℝ)-c)^2/2))| ≤ eG) (hgl1 : ∀ i < J, 1 ≤ gl i)
  (hδ : (μ : ℝ)*(eG-1) ≤ δ) (hE : Sc*E0+δ ≤ (OFF : ℝ)-2^(W-3))
  (htp : (tp : ℤ) = (OFF : ℤ)-((μ*((if j < J/2 then gl j else gl (j+1))-1) : ℕ) : ℤ))
  (hu : |(u : ℝ)-Sc*(Real.exp (-(ag*(x-c)^2/2))*M)| ≤ Sc*(E0+E1*Real.exp (-(ag*(x-c)^2/2))))
  (hbit : (tp : ℤ)-2^(W-3) ≤ u) :
  5*t^(-(3/4 : ℝ))-LO*(t/(2*π))^(-(1/4 : ℝ)) < 2*M := by
 have hτt' := tau_le hN ht hH hjx hsj hπl hτ hτt
 have hpb := (seg_frac (a := 0) hN (hτ.trans_le hτt') hπl le_rfl hH ht hsj hjs hjx hxj hb0 (Or.inl le_rfl) hb).2
 have hlt := same_lt hN hτ hτt' hcM h1 h2 hLO0 hpb
 obtain ⟨glo, hgd⟩ : ∃ glo : ℕ, glo = (if j < J/2 then gl j else gl (j+1))-1 := ⟨_, rfl⟩
 rw [← hgd] at htp
 have hg : 0 < Real.exp (-(ag*(x-c)^2/2)) := Real.exp_pos _
 have hglo := glo_le hag hc hj hgl hgl1 hjx hxj.le
 rw [← hgd] at hglo
 have hθ := scale_sub (θ := -((μ : ℝ)*2^FD)/Sc) hSc hg hglo
  (by rw [← neg_div, neg_neg, div_mul_cancel₀ _ hSc.ne']) hδ
 have h1r : (tp : ℝ) = (OFF : ℝ)-((μ*glo : ℕ) : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) htp
 have h2r : (tp : ℝ)-2^(W-3) ≤ (u : ℝ) := by exact_mod_cast (Int.cast_le (R := ℝ)).mpr hbit
 have h3r : (((δ : ℤ)-((μ*glo : ℕ) : ℤ) : ℤ) : ℝ) = (δ : ℝ)-((μ*glo : ℕ) : ℝ) := by push_cast; ring
 rw [h3r] at hθ
 have hSg : 0 < Sc*Real.exp (-(ag*(x-c)^2/2)) := mul_pos hSc hg
 have h5 : -((μ : ℝ)*2^FD)/Sc ≤ M+E1 := by
  refine le_of_mul_le_mul_right ?_ hSg
  linarith only [hθ, h1r, h2r, (abs_le.mp hu).2, hE]
 have h6 : 5*cM-LO*cl+2*E1 ≤ 2*(-((μ : ℝ)*2^FD)/Sc) := by
  refine le_of_mul_le_mul_right ?_ hSc
  rw [mul_assoc, div_mul_cancel₀ _ hSc.ne']
  linarith only [hμ]
 linarith only [hlt, h5, h6]
theorem thr_opp {t T0 H x a πl πu τ cM ch HI Sc E0 E1 M eG ag c ρ : ℝ}
  {N s s' j FD J W OFF μ δ tp : ℕ} {u : ℤ} {gl : ℕ → ℕ}
  (hN : ⌊√(t/(2*π))⌋₊ = N) (ht : t = T0+H*x) (hH : 0 < H) (hjx : (j : ℝ) ≤ x) (hxj : x < j+1)
  (hsj : s ≤ j) (hjs : j+1 ≤ s') (hπl : πl ≤ π) (hπu : π ≤ πu)
  (ha : a ≤ 0 ∨ 2*πu*((N : ℝ)+a)^2 ≤ T0+H*s)
  (hHI0 : 0 ≤ HI)
  (hτ : 0 < τ) (hτt : τ ≤ T0+H*s ∨ τ ≤ 2*πl*(N : ℝ)^2) (hcM : 0 < cM) (h1 : 1 ≤ cM^4*τ^3)
  (hch : 0 < ch) (h2 : 1 ≤ ch^2*((N : ℝ)+a))
  (hSc : 0 < Sc) (hρ : Real.exp (ag*J/2) ≤ ρ)
  (hμ : (5*cM+HI*ch+2*E1)*Sc*ρ < 2*((μ : ℝ)*2^FD))
  (hag : 0 ≤ ag) (hc : 2*c = J) (hj : j+1 < J)
  (hgl : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(ag*((i : ℝ)-c)^2/2))| ≤ eG) (hgl1 : ∀ i < J, 1 ≤ gl i)
  (hδ : (μ : ℝ)*(eG+1) ≤ δ) (hE : Sc*E0+δ ≤ (OFF : ℝ)-2^(W-3))
  (htp : (tp : ℤ) = (OFF : ℤ)+((μ*((if j < J/2 then gl j else gl (j+1))-1) : ℕ) : ℤ))
  (hu : |(u : ℝ)-Sc*(Real.exp (-(ag*(x-c)^2/2))*M)| ≤ Sc*(E0+E1*Real.exp (-(ag*(x-c)^2/2))))
  (hbit : (tp : ℤ)-2^(W-3) ≤ u) :
  5*t^(-(3/4 : ℝ))+HI*(t/(2*π))^(-(1/4 : ℝ)) < 2*M := by
 have hτt' := tau_le hN ht hH hjx hsj hπl hτ hτt
 have hap := (seg_frac (b := 1) hN (hτ.trans_le hτt') hπl hπu hH ht hsj hjs hjx hxj zero_le_one ha
  (Or.inl le_rfl)).1
 have hle := opp_le hN hτ hτt' hcM h1 hch h2 hHI0 hap
 obtain ⟨glo, hgd⟩ : ∃ glo : ℕ, glo = (if j < J/2 then gl j else gl (j+1))-1 := ⟨_, rfl⟩
 rw [← hgd] at htp
 have hg : 0 < Real.exp (-(ag*(x-c)^2/2)) := Real.exp_pos _
 have hρ0 : 0 < ρ := (Real.exp_pos _).trans_le hρ
 have hgup := glo_ge hag hc hj hρ hgl hgl1 hjx hxj.le
 rw [← hgd] at hgup
 have hSρ : 0 < Sc*ρ := mul_pos hSc hρ0
 have hθ := scale_add (θ := (μ : ℝ)*2^FD/(Sc*ρ)) hSc hg hρ0 hgup
  (by rw [mul_assoc, div_mul_cancel₀ _ hSρ.ne']) hδ
 have h1r : (tp : ℝ) = (OFF : ℝ)+((μ*glo : ℕ) : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) htp
 have h2r : (tp : ℝ)-2^(W-3) ≤ (u : ℝ) := by exact_mod_cast (Int.cast_le (R := ℝ)).mpr hbit
 have h3r : ((((μ*glo : ℕ) : ℤ)+(δ : ℤ) : ℤ) : ℝ) = ((μ*glo : ℕ) : ℝ)+(δ : ℝ) := by push_cast; ring
 rw [h3r] at hθ
 have hSg : 0 < Sc*Real.exp (-(ag*(x-c)^2/2)) := mul_pos hSc hg
 have h5 : (μ : ℝ)*2^FD/(Sc*ρ) ≤ M+E1 := by
  refine le_of_mul_le_mul_right ?_ hSg
  linarith only [hθ, h1r, h2r, (abs_le.mp hu).2, hE]
 have h6 : 5*cM+HI*ch+2*E1 < 2*((μ : ℝ)*2^FD/(Sc*ρ)) := by
  refine lt_of_mul_lt_mul_right ?_ hSρ.le
  rw [mul_assoc 2, div_mul_cancel₀ _ hSρ.ne']
  linarith only [hμ]
 linarith only [hle, h5, h6]
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_sf : Nat → Nat → Nat → Nat}
 {bb_had : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_had_def : ∀ (W seg f : Nat), bb_had W seg f = Nat.rec (fun i A => Nat.mul (bb_sf seg i f) A) (fun d ih i A => (fun (k : Nat) => Nat.add (ih (Nat.mul 2 i) (Nat.land A (Nat.sub (Nat.shiftLeft 1 k) 1))) (Nat.shiftLeft (ih (Nat.succ (Nat.mul 2 i)) (Nat.shiftRight A k)) k)) (Nat.mul (Nat.sub (bb_sf seg (Nat.shiftLeft (Nat.succ (Nat.mul 2 i)) d) 0) (bb_sf seg (Nat.shiftLeft i (Nat.succ d)) 0)) W)))
 {bb_thrV : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat}
 (bb_thrV_def : ∀ (W SQ seg f OFFv Glo : Nat) (neg : Bool), bb_thrV W SQ seg f OFFv Glo neg = Bool.rec (motive := fun _ => Nat) (Nat.add OFFv (bb_had W seg f SQ 0 Glo)) (Nat.sub OFFv (bb_had W seg f SQ 0 Glo)) neg)
include pack_def ones_def bb_had_def bb_thrV_def in
theorem thrV_pack {W SQ J seg f OFF Glo Bm : ℕ} {neg : Bool} {glo : ℕ → ℕ} (hGlo : Glo = pack W J glo)
  (hglo : ∀ j < J, glo j < 2^W) (hs0 : bb_sf seg 0 0 = 0)
  (hmono : ∀ k < 2^SQ, bb_sf seg k 0 ≤ bb_sf seg (k+1) 0)
  (hB : ∀ k < 2^SQ, ∀ j < J, bb_sf seg k f*glo j ≤ Bm) (hfit : OFF+Bm < 2^W)
  (hsub : neg = true → Bm ≤ OFF) :
  ∃ tp : ℕ → ℕ, bb_thrV W SQ seg f (Nat.mul OFF (ones W J)) Glo neg = pack W J tp ∧
   (∀ j < J, tp j < 2^W) ∧
   (∀ j < J, tp j ≤ OFF+Bm) ∧
   (∀ j < J, OFF ≤ tp j+Bm) ∧
   ∀ j < J, ∀ k < 2^SQ, bb_sf seg k 0 ≤ j → j < bb_sf seg (k+1) 0 →
    (tp j : ℤ) = (OFF : ℤ)+(if neg = true then -1 else 1)*((bb_sf seg k f*glo j : ℕ) : ℤ) := by
 have hz : ∀ i A, bb_had W seg f 0 i A = bb_sf seg i f*A := fun i A => by rw [bb_had_def]; rfl
 have hsc : ∀ d i A, bb_had W seg f (d+1) i A =
   (fun c => bb_had W seg f d (2*i) (A%2^c)+bb_had W seg f d (2*i+1) (A/2^c)*2^c)
    ((bb_sf seg ((2*i+1)*2^d) 0-bb_sf seg (i*2^(d+1)) 0)*W) := fun d i A => by
  rw [bb_had_def]
  simp only [Lane.fn_add, Lane.fn_mul, Lane.fn_sub, Lane.fn_land, Lane.fn_shr, Lane.fn_shl,
   Nat.succ_eq_add_one, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
 have hmono' : ∀ k k', k ≤ k' → k' ≤ 2^SQ → bb_sf seg k 0 ≤ bb_sf seg k' 0 := by
  intro k k' hkk
  induction k', hkk using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k' hkk ih => exact fun h => (ih (by omega)).trans (hmono k' (by omega))
 have tree : ∀ (d i n : ℕ) (a : ℕ → ℕ), (i+1)*2^d ≤ 2^SQ → (∀ j < n, a j < 2^W) →
   ∃ m : ℕ → ℕ, bb_had W seg f d i (pack W n a) = pack W n (fun j => m j*a j) ∧
    (∀ j < n, ∃ k, i*2^d ≤ k ∧ k < (i+1)*2^d ∧ m j = bb_sf seg k f) ∧
    ∀ j < n, ∀ k, i*2^d ≤ k → k < (i+1)*2^d →
     bb_sf seg k 0 ≤ bb_sf seg (i*2^d) 0+j →
     (k+1 < (i+1)*2^d → bb_sf seg (i*2^d) 0+j < bb_sf seg (k+1) 0) →
     m j = bb_sf seg k f := by
  intro d
  induction d with
  | zero =>
   intro i n a _ _
   refine ⟨fun _ => bb_sf seg i f, ?_, fun j _ => ⟨i, by omega, by omega, rfl⟩, fun j _ k h1 h2 _ _ => ?_⟩
   ·
    rw [hz]; exact Lane.pack_mul pack_def W n _ a
   ·
    have : k = i := by omega
    rw [this]
  | succ d ih =>
   intro i n a hK ha
   have hP : 0 < 2^d := by positivity
   have e1 : i*2^(d+1) = 2*i*2^d := by ring
   have e2 : (i+1)*2^(d+1) = (2*i+1+1)*2^d := by ring
   have e3 : (2*i+1)*2^d = 2*i*2^d+2^d := by ring
   have e4 : (2*i+1+1)*2^d = 2*i*2^d+2*2^d := by ring
   have hb0 : bb_sf seg (i*2^(d+1)) 0 = bb_sf seg (2*i*2^d) 0 := by rw [e1]
   have hs01 : bb_sf seg (2*i*2^d) 0 ≤ bb_sf seg ((2*i+1)*2^d) 0 :=
    hmono' _ _ (by omega) (by omega)
   obtain ⟨c, hc⟩ : ∃ c, c = bb_sf seg ((2*i+1)*2^d) 0-bb_sf seg (i*2^(d+1)) 0 := ⟨_, rfl⟩
   have hc' : bb_sf seg ((2*i+1)*2^d) 0 = bb_sf seg (2*i*2^d) 0+c := by omega
   have ha' : ∀ j, (if j < n then a j else 0) < 2^W := fun j => by
    split_ifs with h
    ·
     exact ha j h
    ·
     positivity
   obtain ⟨m1, q1, r1, s1⟩ := ih (2*i) c (fun j => if j < n then a j else 0) (by omega) (fun j _ => ha' j)
   obtain ⟨m2, q2, r2, s2⟩ := ih (2*i+1) n (fun j => if c+j < n then a (c+j) else 0) (by omega)
    (fun j _ => ha' (c+j))
   refine ⟨fun j => if j < c then m1 j else m2 (j-c), ?_, fun j hj => ?_, fun j hj k h1 h2 h3 h4 => ?_⟩
   ·
    rw [hsc]
    beta_reduce
    rw [← hc, Lane.pack_extend pack_def (Nat.le_add_left n c) a,
     Lane.pack_extend pack_def (Nat.le_add_left n c) (fun j => (if j < c then m1 j else m2 (j-c))*a j),
     Lane.pack_split pack_def W c n, Lane.pack_split pack_def W c n, mul_comm c W,
     Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Lane.pack_lt pack_def (fun j _ => ha' j)),
     Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Lane.pack_lt pack_def (fun j _ => ha' j)),
     zero_add, q1, q2, mul_comm (pack W n _) (2^(W*c))]
    congr 1
    ·
     exact Lane.pack_congr pack_def (fun j hj => by simp only [if_pos hj]; split_ifs <;> simp)
    ·
     congr 1
     exact Lane.pack_congr pack_def (fun j _ => by
      simp only [if_neg (by omega : ¬ c+j < c), Nat.add_sub_cancel_left]; split_ifs <;> simp)
   ·
    beta_reduce
    split_ifs with h
    ·
     obtain ⟨k, h1, h2, e⟩ := r1 j h
     exact ⟨k, by omega, by omega, e⟩
    ·
     obtain ⟨k, h1, h2, e⟩ := r2 (j-c) (by omega)
     exact ⟨k, by omega, by omega, e⟩
   ·
    beta_reduce
    split_ifs with h
    ·
     have hk : k < (2*i+1)*2^d := by
      by_contra hk
      have := hmono' ((2*i+1)*2^d) k (by omega) (by omega)
      omega
     exact s1 j h k (by omega) hk (by omega) (fun h5 => by have := h4 (by omega); omega)
    ·
     have hk : (2*i+1)*2^d ≤ k := by
      by_contra hk
      have h5 := h4 (by omega)
      have := hmono' (k+1) ((2*i+1)*2^d) (by omega) (by omega)
      omega
     exact s2 (j-c) (by omega) k hk (by omega) (by omega) (fun h5 => by have := h4 (by omega); omega)
 obtain ⟨m, hm, hr, hs⟩ := tree SQ 0 J glo (by omega) hglo
 have hml : ∀ j < J, m j*glo j ≤ Bm := fun j hj => by
  obtain ⟨k, _, hk, e⟩ := hr j hj
  rw [e]; exact hB k (by omega) j hj
 have hmk : ∀ j < J, ∀ k < 2^SQ, bb_sf seg k 0 ≤ j → j < bb_sf seg (k+1) 0 → m j = bb_sf seg k f :=
  fun j hj k hk h1 h2 => hs j hj k (by omega) (by omega) (by rw [Nat.zero_mul, hs0]; omega)
   (fun _ => by rw [Nat.zero_mul, hs0]; omega)
 rw [bb_thrV_def, hGlo, hm]
 rcases neg with _ | _
 ·
  refine ⟨fun j => OFF+m j*glo j, ?_, fun j hj => by have := hml j hj; show OFF+m j*glo j < 2^W; omega,
   fun j hj => by have := hml j hj; show OFF+m j*glo j ≤ OFF+Bm; omega,
   fun j hj => by show OFF ≤ OFF+m j*glo j+Bm; omega,
   fun j hj k hk h1 h2 => ?_⟩
  ·
   show OFF*ones W J+pack W J (fun j => m j*glo j) = _
   rw [Lane.const_mul_ones pack_def ones_def, Lane.pack_add pack_def]
  ·
   show ((OFF+m j*glo j : ℕ) : ℤ) = _
   rw [hmk j hj k hk h1 h2]; push_cast; simp
 ·
  have hle : ∀ j < J, m j*glo j ≤ OFF := fun j hj => (hml j hj).trans (hsub rfl)
  refine ⟨fun j => OFF-m j*glo j, ?_, fun j hj => by show OFF-m j*glo j < 2^W; omega,
   fun j hj => by show OFF-m j*glo j ≤ OFF+Bm; omega,
   fun j hj => by have := hml j hj; show OFF ≤ OFF-m j*glo j+Bm; omega,
   fun j hj k hk h1 h2 => ?_⟩
  ·
   show OFF*ones W J-pack W J (fun j => m j*glo j) = _
   rw [Lane.const_mul_ones pack_def ones_def, Lane.pack_sub pack_def hle]
  ·
   have := hle j hj
   show ((OFF-m j*glo j : ℕ) : ℤ) = _
   rw [hmk j hj k hk h1 h2] at this ⊢
   push_cast [Nat.cast_sub this]; simp; ring
end
section
variable {bb_sf : Nat → Nat → Nat → Nat}
theorem seg_cover {SQ seg j : ℕ} (hs0 : bb_sf seg 0 0 = 0) (hj : j < bb_sf seg (2^SQ) 0) :
  ∃ k < 2^SQ, bb_sf seg k 0 ≤ j ∧ j < bb_sf seg (k+1) 0 := by
 by_contra hc
 have h : ∀ k ≤ 2^SQ, bb_sf seg k 0 ≤ j := by
  intro k
  induction k with
  | zero => exact fun _ => by rw [hs0]; exact Nat.zero_le j
  | succ k ih =>
   intro hk
   by_contra h1
   exact hc ⟨k, by omega, ih (by omega), by omega⟩
 exact absurd (h _ le_rfl) (by omega)
end
end BackThr
-- Back end, thresholds: the entry point's checks of the segment table.
namespace BackThr
open Finset Real
section
variable {be_segChk2 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_segChk2_def : ∀ (N sh j0 m s0 s1 lo cl ch M ms mo er rh hiT : Nat), be_segChk2 N sh j0 m s0 s1 lo cl ch M ms mo er rh hiT = and (Nat.ble s0 s1) (and (or (Nat.beq m 0) (Nat.ble (Nat.mul 314159265358979323847 (Nat.mul (Nat.sub (Nat.add (Nat.mul 64 N) m) 1) (Nat.sub (Nat.add (Nat.mul 64 N) m) 1))) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) 800000000000000000000))) (and (or (Nat.beq m 63) (Nat.ble (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s1) 112) sh) 800000000000000000000) (Nat.mul 314159265358979323846 (Nat.mul (Nat.succ (Nat.add (Nat.mul 64 N) m)) (Nat.succ (Nat.add (Nat.mul 64 N) m)))))) (and (Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.shiftLeft 625 184) (Nat.mul (Nat.mul (Nat.mul M M) (Nat.mul M M)) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh))))) (Nat.ble (Nat.mul (Nat.shiftLeft 625 160) 1000000000000000000000000000000000000000000000000000000000000) (Nat.mul (Nat.mul (Nat.mul M M) (Nat.mul M M)) (Nat.mul (Nat.mul 628318530717958647692 (Nat.mul N N)) (Nat.mul (Nat.mul 628318530717958647692 (Nat.mul N N)) (Nat.mul 628318530717958647692 (Nat.mul N N)))))) (Nat.beq m 0)) (and (Nat.ble (Nat.mul (Nat.mul cl cl) (Nat.succ (Nat.add (Nat.mul 64 N) m))) 77371252455336267181195264) (and (Nat.ble 77371252455336267181195264 (Nat.mul (Nat.mul ch ch) (Nat.add (Nat.mul 64 N) (Nat.sub m 1)))) (and (Nat.ble 1 lo) (and (Nat.ble (Nat.add (Nat.add (Nat.shiftLeft ms 9) M) (Nat.mul 2 er)) (Nat.shiftRight (Nat.mul cl lo) 40)) (and (Nat.ble (Nat.succ (Nat.mul (Nat.add (Nat.add M (Nat.succ hiT)) (Nat.mul 2 er)) rh)) (Nat.shiftLeft mo 49)) (and (Nat.ble ms 536870912) (Nat.ble mo 536870912)))))))))))
include be_segChk2_def in
theorem segChk2_real {N sh j0 m s0 s1 lo hi cl ch M ms mo er rh : ℕ}
  (h : be_segChk2 N sh j0 m s0 s1 lo cl ch M ms mo er rh (ch*hi/2^40) = true) :
  s0 ≤ s1 ∧ ms ≤ 2^29 ∧ mo ≤ 2^29 ∧
  (((m-1 : ℕ) : ℝ)/64 ≤ 0 ∨ 2*(314159265358979323847/100000000000000000000) *
   ((N : ℝ)+((m-1 : ℕ) : ℝ)/64)^2 ≤ (112*(j0 : ℝ)+sh)/256+7/16*s0) ∧
  (1 ≤ ((m : ℝ)+1)/64 ∨ (112*(j0 : ℝ)+sh)/256+7/16*s1 ≤
   2*(314159265358979323846/100000000000000000000)*((N : ℝ)+((m : ℝ)+1)/64)^2) ∧
  (∃ τ : ℝ, 0 < τ ∧ (τ ≤ (112*(j0 : ℝ)+sh)/256+7/16*s0 ∨
   τ ≤ 2*(314159265358979323846/100000000000000000000)*(N : ℝ)^2) ∧
   1 ≤ ((M : ℝ)/(5*2^40))^4*τ^3) ∧
  0 < (M : ℝ)/(5*2^40) ∧
  ((cl : ℝ)/2^40)^2*((N : ℝ)+((m : ℝ)+1)/64) ≤ 1 ∧
  0 < (ch : ℝ)/2^40 ∧ 1 ≤ ((ch : ℝ)/2^40)^2*((N : ℝ)+((m-1 : ℕ) : ℝ)/64) ∧
  0 < (lo : ℝ)/2^40 ∧
  2*((ms : ℝ)*2^40) ≤ ((lo : ℝ)/2^40*((cl : ℝ)/2^40)-5*((M : ℝ)/(5*2^40)) -
   2*((er : ℝ)/2^40))*2^72 ∧
  (5*((M : ℝ)/(5*2^40))+(hi : ℝ)/2^40*((ch : ℝ)/2^40)+2*((er : ℝ)/2^40))*2^72 *
   ((rh : ℝ)/2^40) < 2*((mo : ℝ)*2^40) := by
 rw [be_segChk2_def] at h
 simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Lane.fn_add, Lane.fn_sub, Lane.fn_mul,
  Lane.fn_shl, Lane.fn_shr, Nat.succ_eq_add_one, Nat.shiftRight_eq_div_pow, Nat.succ_le_iff] at h
 obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h
 have p40 : (2 : ℝ)^40 = 1099511627776 := by norm_num
 have p72 : (2 : ℝ)^72 = 4722366482869645213696 := by norm_num
 have hNa : ((64*N+(m-1) : ℕ) : ℝ) = 64*((N : ℝ)+((m-1 : ℕ) : ℝ)/64) := by push_cast; ring
 have hNb : ((64*N+m+1 : ℕ) : ℝ) = 64*((N : ℝ)+((m : ℝ)+1)/64) := by push_cast; ring
 have hX : ∀ s : ℕ, (((j0+s)*112+sh : ℕ) : ℝ) = 256*((112*(j0 : ℝ)+sh)/256+7/16*s) := fun s => by
  push_cast; ring
 have hb : ∀ k : ℕ, 0 < k → Nat.beq k 0 = false := fun k hk => by
  cases k with
  | zero => omega
  | succ k => rfl
 have hM : 0 < M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  ·
   rcases Nat.eq_zero_or_pos m with rfl | hm
   ·
    simp at c4
   ·
    rw [hb m hm] at c4; simp at c4
  ·
   exact hM
 have hMr : (0 : ℝ) < M := by exact_mod_cast hM
 have hch : (0 : ℝ) < ch := by
  rcases Nat.eq_zero_or_pos ch with rfl | h
  ·
   simp at c6
  ·
   exact_mod_cast h
 have c5r : (cl : ℝ)*cl*(64*((N : ℝ)+((m : ℝ)+1)/64)) ≤ 77371252455336267181195264 := by
  rw [← hNb]; exact_mod_cast c5
 have c6r : (77371252455336267181195264 : ℝ) ≤ ch*ch*(64*((N : ℝ)+((m-1 : ℕ) : ℝ)/64)) := by
  rw [← hNa]; exact_mod_cast Nat.succ_le_of_lt c6
 have c8r : ((ms : ℝ)*2^9+M+2*er)*2^40 ≤ cl*lo := by
  exact_mod_cast (Nat.mul_le_mul_right _ c8).trans (Nat.div_mul_le_self _ _)
 have c9r : ((M : ℝ)+((ch*hi/2^40 : ℕ)+1)+2*er)*rh+1 ≤ mo*2^49 := by
  exact_mod_cast Nat.succ_le_of_lt c9
 have q9 : (ch : ℝ)*hi*rh ≤ (((ch*hi/2^40 : ℕ) : ℝ)+1)*2^40*rh := by
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg rh)
  exact_mod_cast le_of_le_of_eq (Nat.lt_mul_div_succ (ch*hi) (by positivity : 0 < 2^40)).le (Nat.mul_comm _ _)
 refine ⟨c1, c10, c11, ?_, ?_, ?_, by positivity, ?_, by positivity, ?_, by positivity, ?_, ?_⟩
 ·
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
   left; simp
  ·
   right
   have c2' := c2.resolve_left hm.ne'
   rw [show 64*N+m-1 = 64*N+(m-1) by omega] at c2'
   have c2r : (314159265358979323847 : ℝ)*(64*((N : ℝ)+((m-1 : ℕ) : ℝ)/64) *
     (64*((N : ℝ)+((m-1 : ℕ) : ℝ)/64))) ≤
     256*((112*(j0 : ℝ)+sh)/256+7/16*s0)*800000000000000000000 := by
    rw [← hNa, ← hX]; exact_mod_cast c2'
   linarith only [c2r]
 ·
  by_cases hm : m = 63
  ·
   left; rw [hm]; norm_num
  ·
   right
   have c3r : 256*((112*(j0 : ℝ)+sh)/256+7/16*s1)*800000000000000000000 ≤
     (314159265358979323846 : ℝ)*(64*((N : ℝ)+((m : ℝ)+1)/64) *
      (64*((N : ℝ)+((m : ℝ)+1)/64))) := by
    rw [← hNb, ← hX]; exact_mod_cast c3.resolve_left hm
   linarith only [c3r]
 ·
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
   have c4' : 625*2^160*1000000000000000000000000000000000000000000000000000000000000 ≤
     M*M*(M*M)*(628318530717958647692*(N*N)*(628318530717958647692*(N*N) *
      (628318530717958647692*(N*N)))) := by simpa using c4
   have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    ·
     simp at c4'
    ·
     exact h
   have hNr : (0 : ℝ) < N := by exact_mod_cast hN
   have c4r : (625*2^160*1000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤
     M*M*(M*M)*(628318530717958647692*(N*N)*(628318530717958647692*(N*N) *
      (628318530717958647692*(N*N)))) := by exact_mod_cast c4'
   refine ⟨2*(314159265358979323846/100000000000000000000)*(N : ℝ)^2, by positivity, Or.inr le_rfl, ?_⟩
   have e : ((M : ℝ)/(5*2^40))^4*(2*(314159265358979323846/100000000000000000000)*(N : ℝ)^2)^3 =
     M*M*(M*M)*(628318530717958647692*(N*N)*(628318530717958647692*(N*N) *
      (628318530717958647692*(N*N)))) /
      (625*2^160*1000000000000000000000000000000000000000000000000000000000000) := by
    field_simp; ring
   rw [e, le_div_iff₀ (by positivity)]
   linarith only [c4r]
  ·
   have c4' : 625*2^184 ≤ M*M*(M*M)*(((j0+s0)*112+sh)*(((j0+s0)*112+sh) *
     ((j0+s0)*112+sh))) := by
    rw [hb m hm] at c4; simpa using c4
   have hX0 : 0 < (j0+s0)*112+sh := by
    rcases Nat.eq_zero_or_pos ((j0+s0)*112+sh) with h0 | h
    ·
     rw [h0] at c4'; simp at c4'
    ·
     exact h
   have hτ : (0 : ℝ) < (112*(j0 : ℝ)+sh)/256+7/16*s0 := by
    have : (0 : ℝ) < (((j0+s0)*112+sh : ℕ) : ℝ) := by exact_mod_cast hX0
    rw [hX] at this; linarith only [this]
   have c4r : (625*2^184 : ℝ) ≤ M*M*(M*M) *
     (256*((112*(j0 : ℝ)+sh)/256+7/16*s0)*(256*((112*(j0 : ℝ)+sh)/256+7/16*s0) *
      (256*((112*(j0 : ℝ)+sh)/256+7/16*s0)))) := by
    rw [← hX]; exact_mod_cast c4'
   refine ⟨_, hτ, Or.inl le_rfl, ?_⟩
   generalize (112*(j0 : ℝ)+sh)/256+7/16*s0 = τ at hτ c4r ⊢
   have e : ((M : ℝ)/(5*2^40))^4*τ^3 =
     M*M*(M*M)*(256*τ*(256*τ*(256*τ)))/(625*2^184) := by
    field_simp; ring
   rw [e, le_div_iff₀ (by positivity)]
   linarith only [c4r]
 ·
  have e : ((cl : ℝ)/2^40)^2*((N : ℝ)+((m : ℝ)+1)/64) =
    cl*cl*(64*((N : ℝ)+((m : ℝ)+1)/64))/77371252455336267181195264 := by
   rw [p40]; ring
  rw [e, div_le_one (by norm_num)]; exact c5r
 ·
  have e : ((ch : ℝ)/2^40)^2*((N : ℝ)+((m-1 : ℕ) : ℝ)/64) =
    ch*ch*(64*((N : ℝ)+((m-1 : ℕ) : ℝ)/64))/77371252455336267181195264 := by
   rw [p40]; ring
  rw [e, one_le_div (by norm_num)]; exact c6r
 ·
  rw [p40, p72]; rw [p40] at c8r
  linarith only [c8r]
 ·
  rw [p40, p72]; rw [p40] at q9
  linarith only [c9r, q9]
end
section
variable {bb_sf : Nat → Nat → Nat → Nat}
 {be_fld : Nat → Nat → Nat}
 {be_m40 : Nat → Nat}
 {be_segLo : Nat → Nat → Nat}
 {be_segHi : Nat → Nat → Nat}
 {be_segChk2 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 {be_segChk1 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_segChk1_def : ∀ (N sh j0 seg PT DT er rh m : Nat) (odd : Bool), be_segChk1 N sh j0 seg PT DT er rh m odd = be_segChk2 N sh j0 m (bb_sf seg m 0) (bb_sf seg (Nat.succ m) 0) (be_segLo PT m) (be_fld DT (Nat.succ m)) (Nat.succ (be_fld DT (Nat.sub m 1))) (be_m40 (Nat.succ (be_fld DT (Nat.sub m 1)))) (Bool.rec (motive := fun _ => Nat) (bb_sf seg m 2) (bb_sf seg m 1) odd) (Bool.rec (motive := fun _ => Nat) (bb_sf seg m 1) (bb_sf seg m 2) odd) er rh (Nat.shiftRight (Nat.mul (Nat.succ (be_fld DT (Nat.sub m 1))) (be_segHi PT m)) 40))
 {be_segChk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_segChk_def : ∀ (N sh j0 J seg PT DT er rh : Nat), be_segChk N sh j0 J seg PT DT er rh = and (Nat.beq (bb_sf seg 0 0) 0) (and (Nat.beq (bb_sf seg 64 0) J) (Nat.rec (motive := fun _ => Bool) true (fun m ih => and ih (be_segChk1 N sh j0 seg PT DT er rh m (Nat.beq (Nat.mod N 2) 1))) 64)))
include be_segChk_def be_segChk1_def in
theorem segChk_all {N sh j0 J seg PT DT er rh : ℕ} (h : be_segChk N sh j0 J seg PT DT er rh = true) :
  bb_sf seg 0 0 = 0 ∧ bb_sf seg 64 0 = J ∧ ∀ m < 64,
   be_segChk2 N sh j0 m (bb_sf seg m 0) (bb_sf seg (m+1) 0) (be_segLo PT m) (be_fld DT (m+1))
    (be_fld DT (m-1)+1) (be_m40 (be_fld DT (m-1)+1))
    (bb_sf seg m (if N%2 = 1 then 1 else 2)) (bb_sf seg m (if N%2 = 1 then 2 else 1)) er rh
    ((be_fld DT (m-1)+1)*be_segHi PT m/2^40) = true := by
 rw [be_segChk_def] at h
 simp only [Bool.and_eq_true, Nat.beq_eq] at h
 obtain ⟨h0, hJ, hr⟩ := h
 have all : ∀ (f : ℕ → Bool) (n : ℕ),
   Nat.rec (motive := fun _ => Bool) true (fun m ih => and ih (f m)) n = true → ∀ m < n, f m = true := by
  intro f n
  induction n with
  | zero => exact fun _ m hm => absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
   intro h m hm
   have h' : (Nat.rec (motive := fun _ => Bool) true (fun m ih => and ih (f m)) n && f n) = true := h
   rw [Bool.and_eq_true] at h'
   rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h1 | rfl
   ·
    exact ih h'.1 m h1
   ·
    exact h'.2
 refine ⟨h0, hJ, fun m hm => ?_⟩
 have hm' := all (fun m => be_segChk1 N sh j0 seg PT DT er rh m (Nat.beq (Nat.mod N 2) 1)) 64 hr m hm
 beta_reduce at hm'
 rw [be_segChk1_def] at hm'
 rcases Nat.mod_two_eq_zero_or_one N with hN | hN
 ·
  rw [show Nat.mod N 2 = 0 from hN] at hm'
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [Lane.fn_shr, Lane.fn_mul, Lane.fn_sub, Nat.succ_eq_add_one, Nat.shiftRight_eq_div_pow] at hm'
  exact hm'
 ·
  rw [show Nat.mod N 2 = 1 from hN] at hm'
  rw [if_pos hN, if_pos hN]
  simp only [Lane.fn_shr, Lane.fn_mul, Lane.fn_sub, Nat.succ_eq_add_one, Nat.shiftRight_eq_div_pow] at hm'
  exact hm'
end
section
variable {be_nmin : Nat → Nat → Nat}
 (be_nmin_def : ∀ (a b : Nat), be_nmin a b = Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b))
 {be_nmax : Nat → Nat → Nat}
 (be_nmax_def : ∀ (a b : Nat), be_nmax a b = Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b))
 {be_psiL : Nat → Nat → Nat}
 {be_psiH : Nat → Nat → Nat}
 {be_segLo : Nat → Nat → Nat}
 (be_segLo_def : ∀ (PT m : Nat), be_segLo PT m = be_nmin (be_psiL PT (Nat.sub m 1)) (be_nmin (be_psiL PT m) (be_psiL PT (Nat.succ m))))
 {be_segHi : Nat → Nat → Nat}
 (be_segHi_def : ∀ (PT m : Nat), be_segHi PT m = be_nmax (be_psiH PT (Nat.sub m 1)) (be_nmax (be_psiH PT m) (be_psiH PT (Nat.succ m))))
include be_segLo_def be_segHi_def be_nmin_def be_nmax_def in
theorem seg_psi {PT m i : ℕ} (h1 : m ≤ i+1) (h2 : i ≤ m+1) :
  be_segLo PT m ≤ be_psiL PT i ∧ be_psiH PT i ≤ be_segHi PT m := by
 have hmin : ∀ a b : ℕ, be_nmin a b ≤ a ∧ be_nmin a b ≤ b := fun a b => by
  rw [be_nmin_def]
  cases h : Nat.ble a b with
  | false => exact ⟨(Nat.lt_of_not_le (fun hc => by rw [Nat.ble_eq_true_of_le hc] at h; cases h)).le, le_rfl⟩
  | true => exact ⟨le_rfl, Nat.le_of_ble_eq_true h⟩
 have hmax : ∀ a b : ℕ, a ≤ be_nmax a b ∧ b ≤ be_nmax a b := fun a b => by
  rw [be_nmax_def]
  cases h : Nat.ble a b with
  | false => exact ⟨le_rfl, (Nat.lt_of_not_le (fun hc => by rw [Nat.ble_eq_true_of_le hc] at h; cases h)).le⟩
  | true => exact ⟨Nat.le_of_ble_eq_true h, le_rfl⟩
 rw [be_segLo_def, be_segHi_def]
 rcases (by omega : i = m-1 ∨ i = m ∨ i = m+1) with rfl | rfl | rfl
 ·
  exact ⟨(hmin _ _).1, (hmax _ _).1⟩
 ·
  exact ⟨(hmin _ _).2.trans (hmin _ _).1, (hmax _ _).1.trans (hmax _ _).2⟩
 ·
  exact ⟨(hmin _ _).2.trans (hmin _ _).2, (hmax _ _).2.trans (hmax _ _).2⟩
end
section
variable {bb_sf : Nat → Nat → Nat → Nat}
 {be_fitOK : Nat → Nat → Nat → Bool}
 (be_fitOK_def : ∀ (off seg posB : Nat), be_fitOK off seg posB = and (Nat.ble (Nat.add off 1180591620717411303424) 39614081257132168796771975168) (Nat.ble (Nat.succ (Nat.div posB 96)) (bb_sf seg 64 0)))
include be_fitOK_def in
theorem fit_sound {off seg posB : ℕ} (h : be_fitOK off seg posB = true) :
  off+2^70 ≤ 2^95 ∧ posB/96 < bb_sf seg 64 0 := by
 rw [be_fitOK_def] at h
 simp only [Bool.and_eq_true, Nat.ble_eq, Lane.fn_add, Nat.succ_le_iff] at h
 exact ⟨by norm_num; exact h.1, h.2⟩
end
end BackThr
end Lane

-- Back end: single lanes.
namespace Single
open Finset
theorem lane_bounds {u b A0 A1 glo ghi P K L H B : ℕ} {v : ℤ} {gS y M : ℝ}
  (hu : (u : ℤ) = v+b) (hv : K * |(v : ℝ)-y| ≤ K*A0+A1*(P*gS))
  (hgS : 0 < P*gS) (hg1 : (glo : ℝ) ≤ gS) (hg2 : gS ≤ ghi) (hP : 0 < P)
  (hM : 281474976710656*M*(P*gS) = K*y)
  (c1 : (L+A1)*(P*glo)+K*(b+A0) ≤ K*u+B*(P*glo))
  (c2 : (L+A1)*(P*ghi)+K*(b+A0) ≤ K*u+B*(P*ghi))
  (c3 : K*(u+A0)+(B+A1)*(P*glo) ≤ H*(P*glo)+K*b)
  (c4 : K*(u+A0)+(B+A1)*(P*ghi) ≤ H*(P*ghi)+K*b) :
  (L : ℝ)-B ≤ 281474976710656*M ∧ 281474976710656*M ≤ (H : ℝ)-B := by
 have hPr : (0 : ℝ) ≤ P := Nat.cast_nonneg P
 have hur : (u : ℝ) = v+b := by exact_mod_cast hu
 have r1 : ((L : ℝ)+A1)*(P*glo)+K*(b+A0) ≤ K*u+B*(P*glo) := by exact_mod_cast c1
 have r2 : ((L : ℝ)+A1)*(P*ghi)+K*(b+A0) ≤ K*u+B*(P*ghi) := by exact_mod_cast c2
 have r3 : (K : ℝ)*(u+A0)+(B+A1)*(P*glo) ≤ H*(P*glo)+K*b := by exact_mod_cast c3
 have r4 : (K : ℝ)*(u+A0)+(B+A1)*(P*ghi) ≤ H*(P*ghi)+K*b := by exact_mod_cast c4
 have hv := abs_le.mp (show |(K : ℝ)*((v : ℝ)-y)| ≤ K*A0+A1*(P*gS) by
  rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg K)])
 have p1 := mul_le_mul_of_nonneg_left hg1 hPr
 have p2 := mul_le_mul_of_nonneg_left hg2 hPr
 rw [hur] at r1 r2 r3 r4
 constructor <;> refine le_of_mul_le_mul_right ?_ hgS <;> rw [hM]
 ·
  rcases le_total 0 ((L : ℝ)+A1-B) with hd | hd
  ·
   linarith only [mul_le_mul_of_nonneg_left p2 hd, r2, hv.2]
  ·
   linarith only [mul_le_mul_of_nonpos_left p1 hd, r1, hv.2]
 ·
  rcases le_total 0 ((H : ℝ)-B-A1) with hd | hd
  ·
   linarith only [mul_le_mul_of_nonneg_left p1 hd, r3, hv.1]
  ·
   linarith only [mul_le_mul_of_nonpos_left p2 hd, r4, hv.1]
theorem hsi_single {fin : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool}
  (fin_ok : ∀ {T D N L H B : ℕ} {sg : Bool} {sum : ℝ}, 0 < T → 0 < D →
   fin T D N L H B sg = true → (L : ℝ)-B ≤ 281474976710656*sum →
   281474976710656*sum ≤ (H : ℝ)-B →
   ⌊√((T : ℝ)/D/(2*Real.pi))⌋₊ = N ∧
   5*((T : ℝ)/D)^(-(3/4 : ℝ)) < (if sg then 1 else -1) *
     (2*sum+(-1)^(N+1)*((T : ℝ)/D/(2*Real.pi))^(-(1/4 : ℝ)) *
      (Real.cos (2*Real.pi*((√((T : ℝ)/D/(2*Real.pi))-N)^2
        - (√((T : ℝ)/D/(2*Real.pi))-N)-1/16))
       / Real.cos (2*Real.pi*(√((T : ℝ)/D/(2*Real.pi))-N)))))
  {single : ℕ → ℕ → Bool → ℕ → Bool} {gl : ℕ → ℕ} {Lf Hf Bf : ℕ → ℕ → ℕ → ℕ}
  {Tf : ℕ → ℕ → ℕ} {RS N DEN A0 A1 CH P K b W FP FT FD L J posA posB : ℕ}
  (single_def : ∀ (j q : ℕ) (sg : Bool) (u : ℕ), single j q sg u =
   (Nat.ble ((Lf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)-CH))+K*(b+A0))
      (K*u+Bf j q u*(P*((RS-q)*gl j+q*gl (j+1)-CH))) &&
    (Nat.ble ((Lf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)+CH))+K*(b+A0))
      (K*u+Bf j q u*(P*((RS-q)*gl j+q*gl (j+1)+CH))) &&
    (Nat.ble (K*(u+A0)+(Bf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)-CH)))
      (Hf j q u*(P*((RS-q)*gl j+q*gl (j+1)-CH))+K*b) &&
    (Nat.ble (K*(u+A0)+(Bf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)+CH)))
      (Hf j q u*(P*((RS-q)*gl j+q*gl (j+1)+CH))+K*b) &&
     fin (Tf j q) DEN N (Lf j q u) (Hf j q u) (Bf j q u) sg)))))
  {C : ℚ → ℕ → Prop} {t₀ h : ℚ} {a c eG E0 E1 : ℝ} {lane : ℕ → ℕ → ℕ → ℕ} {bk : ℕ → ℕ}
  (hC : ∀ (τ : ℚ) (i : ℕ), (5*(τ : ℝ)^(-(3/4 : ℝ)) < (-1 : ℝ)^i *
   (2 * ∑ n ∈ Icc 1 ⌊√((τ : ℝ)/(2*Real.pi))⌋₊,
      Real.cos ((τ : ℝ)/2*Real.log ((τ : ℝ)/(2*Real.pi))-(τ : ℝ)/2-Real.pi/8
       + 1/(48*(τ : ℝ))-(τ : ℝ)*Real.log n) / √(n : ℝ)
    + (-1)^(⌊√((τ : ℝ)/(2*Real.pi))⌋₊ + 1)*((τ : ℝ)/(2*Real.pi))^(-(1/4 : ℝ)) *
      (Real.cos (2*Real.pi*((√((τ : ℝ)/(2*Real.pi)) - ⌊√((τ : ℝ)/(2*Real.pi))⌋₊)^2
        - (√((τ : ℝ)/(2*Real.pi)) - ⌊√((τ : ℝ)/(2*Real.pi))⌋₊)-1/16))
       / Real.cos (2*Real.pi*(√((τ : ℝ)/(2*Real.pi))
        - ⌊√((τ : ℝ)/(2*Real.pi))⌋₊))))) → C τ i)
  (ha : 0 ≤ a) (hRS : 0 < RS) (hDEN : 0 < DEN)
  (hT : ∀ j q, q < RS → 0 < Tf j q ∧ t₀+h*((j*RS+q : ℕ) : ℚ) = (Tf j q : ℚ)/DEN)
  (hP : P = 2^(FP+FT)) (hK : K = RS*2^(FD+48)) (hb : b = 2^(W-2))
  (hRW : RS ≤ W) (hL : 1 ≤ L) (hA : (L-1)*W ≤ posA) (hB : posB < (J-L)*W)
  (hG : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(a*((i : ℝ)-c)^2/2))| ≤ eG)
  (hCH : RS*(2^FD*(a/8)+eG) ≤ CH)
  (hE0 : 2^(FP+FT)*E0 ≤ A0) (hE1 : 281474976710656*E1 ≤ A1)
  (hval : ∀ j q, q < RS → L ≤ j+1 → j+L < J →
   ∀ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) →
   ∃ v : ℤ, (lane W (bk q) (j+L) : ℤ) = v+2^(W-2) ∧
     |(v : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
      ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
       - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
      ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)))) :
  ∀ j q sg, q < RS → posA ≤ j*W+q → j*W+q ≤ posB →
   single j q sg (lane W (bk q) (j+L)) = true →
   ∀ i, i%2 = (if sg = true then 0 else 1) → C (t₀+h*((j*RS+q : ℕ) : ℚ)) i := by
 intro j q sg hq hA' hBq hs i hi
 have hj : j < J-L :=
  Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ q) (lt_of_le_of_lt hBq hB))
 obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) := ⟨_, rfl⟩
 have hjL : L ≤ j+1 := by
  have h1 : (L-1)*W < (j+1)*W := by
   calc
     (L-1)*W ≤ j*W+q := hA.trans hA'
     _ < j*W+W := by omega
     _ = (j+1)*W := by ring
  have := Nat.lt_of_mul_lt_mul_right h1
  omega
 obtain ⟨v, hu, hv⟩ := hval j q hq hjL (by omega) t ht
 rw [single_def] at hs
 simp only [Bool.and_eq_true, Nat.ble_eq] at hs
 obtain ⟨c1, c2, c3, c4, hf⟩ := hs
 have hR : (0 : ℝ) < RS := by exact_mod_cast hRS
 have hqR : (q : ℝ) ≤ RS := by exact_mod_cast hq.le
 have hch := Lane.BackThr.gl_chord (c := c) (FD := FD) ha (show j+1 < J by omega) hG
  (div_nonneg (Nat.cast_nonneg q) hR.le) ((div_le_one hR).mpr hqR)
 obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) := ⟨_, rfl⟩
 obtain ⟨M, hMs⟩ : ∃ M : ℝ, M = ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))
   - t/2-Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ) := ⟨_, rfl⟩
 rw [← hX] at hv hch
 rw [← hMs] at hv
 have hX0 : 0 < X := hX ▸ Real.exp_pos _
 have h2 : (0 : ℝ) < 2^FD := by positivity
 have hgS : (0 : ℝ) < RS*(2^FD*X) := mul_pos hR (mul_pos h2 hX0)
 have hPr : (P : ℝ) = 2^(FP+FT) := by rw [hP]; push_cast; rfl
 have hPp : (0 : ℝ) < P := by rw [hPr]; positivity
 have hKr : (K : ℝ) = RS*2^FD*281474976710656 := by rw [hK]; push_cast; ring
 have key : |RS*(2^FD*X)-(((RS : ℝ)-q)*gl j+q*gl (j+1))| ≤ CH := by
  have e : RS*(2^FD*X)-(((RS : ℝ)-q)*gl j+q*gl (j+1))
     = RS*(2^FD*X-((1-(q : ℝ)/RS)*gl j+(q : ℝ)/RS*gl (j+1))) := by
   field_simp
  rw [e, abs_mul, abs_of_pos hR]
  exact (mul_le_mul_of_nonneg_left hch hR.le).trans hCH
 obtain ⟨k1, k2⟩ := abs_le.mp key
 have g1 : (((RS-q)*gl j+q*gl (j+1)-CH : ℕ) : ℝ) ≤ RS*(2^FD*X) := by
  rcases le_total CH ((RS-q)*gl j+q*gl (j+1)) with hc | hc
  ·
   rw [Nat.cast_sub hc]; push_cast [Nat.cast_sub hq.le]; linarith only [k1]
  ·
   rw [Nat.sub_eq_zero_of_le hc, Nat.cast_zero]; exact hgS.le
 have g2 : RS*(2^FD*X) ≤ (((RS-q)*gl j+q*gl (j+1)+CH : ℕ) : ℝ) := by
  push_cast [Nat.cast_sub hq.le]; linarith only [k2]
 have hb' : (lane W (bk q) (j+L) : ℤ) = v+(b : ℕ) := by rw [hu, hb]; push_cast; rfl
 have hlb := lane_bounds (M := M) (y := 2^(FP+FT)*(X*M)) hb'
  (by
   have t1 := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
   have t2 := mul_le_mul_of_nonneg_left hE0 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
   have t3 := mul_le_mul_of_nonneg_right hE1 (mul_pos hPp hgS).le
   rw [hPr] at t3
   rw [hKr] at t1 t2 ⊢
   rw [hPr]
   linarith only [t1, t2, t3])
  (mul_pos hPp hgS) g1 g2 (by rw [hP]; positivity) (by rw [hPr, hKr]; ring) c1 c2 c3 c4
 have htT : t = (Tf j q : ℝ)/DEN := by rw [ht, (hT j q hq).2]; push_cast; rfl
 obtain ⟨hN, hfin⟩ := fin_ok (hT j q hq).1 hDEN hf hlb.1 hlb.2
 rw [← htT] at hN hfin
 refine hC _ i ?_
 rw [← ht, hN, ← hMs]
 cases sg with
 | true =>
  rw [if_pos rfl] at hi
  rw [Even.neg_one_pow (Nat.even_iff.mpr hi)]
  simpa using hfin
 | false =>
  rw [if_neg (by simp)] at hi
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr hi)]
  simpa using hfin
end Single

-- Natural-number evaluation of the scalar functions.
namespace NxS
open Real
theorem nat_div_bounds (a d : ℕ) (hd : 0 < d) :
  ((a/d : ℕ) : ℝ) ≤ (a : ℝ)/d ∧ (a : ℝ)/d < ((a/d : ℕ) : ℝ)+1 := by
 have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
 constructor
 ·
  rw [le_div_iff₀ hd']
  exact_mod_cast Nat.div_mul_le_self a d
 ·
  rw [div_lt_iff₀ hd']
  have h : a < a/d*d+d := Nat.lt_div_mul_add hd
  have h' : (a : ℝ) < ((a/d : ℕ) : ℝ)*d+d := by exact_mod_cast h
  linarith
theorem exp_sum_re (z : ℝ) (m : ℕ) :
  (∑ k ∈ Finset.range (2*m), ((z : ℂ)*Complex.I)^k/(k.factorial : ℂ)).re
   = ∑ i ∈ Finset.range m, (-1)^i*z^(2*i)/(2*i).factorial := by
 induction m with
 | zero => simp
 | succ m ih =>
  have e1 : ((z : ℂ)*Complex.I)^(2*m)/((2*m).factorial : ℂ)
    = (((-1)^m*z^(2*m)/(2*m).factorial : ℝ) : ℂ) := by
   rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; push_cast; ring
  have e2 : ((z : ℂ)*Complex.I)^(2*m+1)/((2*m+1).factorial : ℂ)
    = (((-1)^m*z^(2*m+1)/(2*m+1).factorial : ℝ) : ℂ)*Complex.I := by
   rw [pow_succ, mul_pow, pow_mul Complex.I, Complex.I_sq]; push_cast; ring
  rw [show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ _ m,
   Finset.sum_range_succ _ (2*m+1), Finset.sum_range_succ _ (2*m), Complex.add_re,
   Complex.add_re, ih, e1, e2, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
   add_zero]
theorem hstep {S : ℕ} (hS : 0 < S) {W q k : ℕ} (hk : 0 < k) {w x ew ex : ℝ}
  (hW : |w*S-W| ≤ ew) (hq : |x*S-q| ≤ ex) (hWS : W ≤ S) (hqS : q ≤ S)
  (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
  |(1-w*x/k)*S-((S-W*q/(k*S) : ℕ) : ℝ)| ≤ (ew+ex)/k+1 ∧
   S-W*q/(k*S) ≤ S ∧ 0 ≤ 1-w*x/k ∧ 1-w*x/k ≤ 1 := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have hWS' : (W : ℝ) ≤ S := by exact_mod_cast hWS
 have hwx0 : 0 ≤ w*x := mul_nonneg hw0 hx0
 have hwx1 : w*x ≤ 1 := mul_le_one₀ hw1 hx0 hx1
 have hr0 : 0 ≤ w*x/k := div_nonneg hwx0 hk'.le
 have hr1 : w*x/k ≤ w*x := div_le_self hwx0 hk1
 have hF : W*q/(k*S) ≤ S := by
  apply Nat.div_le_of_le_mul
  calc
   W*q ≤ S*S := Nat.mul_le_mul hWS hqS
   _ ≤ k*S*S := Nat.mul_le_mul_right S (Nat.le_mul_of_pos_left S hk)
 refine ⟨?_, Nat.sub_le _ _, by linarith, by linarith⟩
 rw [Nat.cast_sub hF]
 obtain ⟨f1, f2⟩ := nat_div_bounds (W*q) (k*S) (Nat.mul_pos hk hS)
 push_cast at f1 f2
 have h1 : |(W : ℝ)*q-(w*S)*(x*S)| ≤ S*ex+S*ew := by
  have e : (W : ℝ)*q-(w*S)*(x*S) = W*(q-x*S)+(x*S)*(W-w*S) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  apply add_le_add
  ·
   apply mul_le_mul _ _ (abs_nonneg _) hS'.le
   ·
    rw [abs_of_nonneg (Nat.cast_nonneg W)]; exact hWS'
   ·
    rw [abs_sub_comm]; exact hq
  ·
   apply mul_le_mul _ _ (abs_nonneg _) hS'.le
   ·
    rw [abs_of_nonneg (mul_nonneg hx0 hS'.le)]; exact mul_le_of_le_one_left hS'.le hx1
   ·
    rw [abs_sub_comm]; exact hW
 have h2 : |(W : ℝ)*q/(k*S)-w*x*S/k| ≤ (ew+ex)/k := by
  have e : (W : ℝ)*q/(k*S)-w*x*S/k = ((W : ℝ)*q-(w*S)*(x*S))/(k*S) := by
   field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hk' hS'), div_le_div_iff₀ (mul_pos hk' hS') hk']
  calc
   |(W : ℝ)*q-w*S*(x*S)| * k ≤ (S*ex+S*ew)*k :=
     mul_le_mul_of_nonneg_right h1 hk'.le
   _ = (ew+ex)*(k*S) := by ring
 have h3 := abs_le.mp h2
 have e0 : (1-w*x/(k : ℝ))*S = S-w*x*S/k := by ring
 rw [e0, abs_le]
 constructor <;> linarith [h3.1, h3.2]
theorem sq_div {S Z : ℕ} (hS : 0 < S) {z e : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hZS : Z ≤ S)
  (hZ : |z*S-Z| ≤ e) : |z^2*S-((Z*Z/S : ℕ) : ℝ)| ≤ 2*e+1 := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have hZS' : (Z : ℝ) ≤ S := by exact_mod_cast hZS
 have he : 0 ≤ e := (abs_nonneg _).trans hZ
 have hzS : z*S ≤ S := mul_le_of_le_one_left hS'.le hz1
 have hzS0 : 0 ≤ z*S := mul_nonneg hz0 hS'.le
 have h1 : |(Z : ℝ)*Z-(z*S)*(z*S)| ≤ e*(2*S) := by
  have e1 : (Z : ℝ)*Z-(z*S)*(z*S) = (Z-z*S)*(Z+z*S) := by ring
  rw [e1, abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) he
  ·
   rw [abs_sub_comm]; exact hZ
  ·
   rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg Z) hzS0)]; linarith
 have h2 : |(Z : ℝ)*Z/S-z^2*S| ≤ 2*e := by
  have e2 : (Z : ℝ)*Z/S-z^2*S = ((Z : ℝ)*Z-(z*S)*(z*S))/S := by
   field_simp
  rw [e2, abs_div, abs_of_pos hS', div_le_iff₀ hS']
  calc
   |(Z : ℝ)*Z-z*S*(z*S)| ≤ e*(2*S) := h1
   _ = 2*e*S := by ring
 obtain ⟨f1, f2⟩ := nat_div_bounds (Z*Z) S hS
 push_cast at f1 f2
 have h3 := abs_le.mp h2
 rw [abs_le]
 constructor <;> linarith [h3.1, h3.2]
theorem tri_scale {S a p c e1 e2 : ℝ} (hS : 0 ≤ S) (h1 : |p*S-a| ≤ e1) (h2 : |c-p| ≤ e2) :
  |a-S*c| ≤ e1+S*e2 := by
 have e : a-S*c = -(p*S-a) + -(S*(c-p)) := by ring
 rw [e]
 refine (abs_add_le _ _).trans ?_
 rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg hS]
 exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hS)
theorem fSq_spec {S Sh : ℕ} (hS : S = 2*Sh) (hSh : 0 < Sh) {d : ℕ} {δ e : ℝ} (hδ0 : 0 ≤ δ)
  (hδ1 : δ ≤ 1) (hd : |(d : ℝ)-S*δ| ≤ e) :
  |((d*d/Sh : ℕ) : ℝ)-S*(2*δ^2)| ≤ 4*e+2*e^2/S+1 := by
 have hSh' : (0 : ℝ) < Sh := by exact_mod_cast hSh
 have hSr : (S : ℝ) = 2*Sh := by exact_mod_cast hS
 have hS' : (0 : ℝ) < S := by linarith
 have he : 0 ≤ e := (abs_nonneg _).trans hd
 obtain ⟨f1, f2⟩ := nat_div_bounds (d*d) Sh hSh
 push_cast at f1 f2
 have hd' := abs_le.mp hd
 have hdn : (0 : ℝ) ≤ d := by positivity
 have h1 : |(d : ℝ)*d-(S*δ)*(S*δ)| ≤ e*(2*S+e) := by
  have e1 : (d : ℝ)*d-(S*δ)*(S*δ) = (d-S*δ)*(d+S*δ) := by ring
  rw [e1, abs_mul]
  apply mul_le_mul hd _ (abs_nonneg _) he
  rw [abs_of_nonneg (by positivity)]
  have := mul_le_of_le_one_right hS'.le hδ1
  linarith [hd'.2]
 have h2 : |(d : ℝ)*d/Sh-S*(2*δ^2)| ≤ 4*e+2*e^2/S := by
  have e2 : (d : ℝ)*d/Sh-S*(2*δ^2) = ((d : ℝ)*d-(S*δ)*(S*δ))*(2/S) := by
   rw [hSr]; field_simp
  have e3 : 4*e+2*e^2/S = e*(2*S+e)*(2/(S : ℝ)) := by
   field_simp <;> ring
  rw [e2, e3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2/S)]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)
 have h3 := abs_le.mp h2
 rw [abs_le]
 constructor <;> linarith [h3.1, h3.2]
theorem fAbs_cast (S b : ℕ) : (((b-S)+(S-b) : ℕ) : ℝ) = |(b : ℝ)-S| := by
 rcases le_total b S with h | h
 ·
  rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
   have : (b : ℝ) ≤ S := by exact_mod_cast h
   linarith)]
  ring
 ·
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
   have : (S : ℝ) ≤ b := by exact_mod_cast h
   linarith)]
theorem abs_step {S b : ℕ} {c e : ℝ} (h : |(b : ℝ)-S*(1+c)| ≤ e) :
  |(((b-S)+(S-b) : ℕ) : ℝ)-S*(|c|)| ≤ e := by
 rw [fAbs_cast]
 have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
 have h1 : (S : ℝ) * |c| = |(S : ℝ)*c| := by rw [abs_mul, abs_of_nonneg hS]
 rw [h1]
 refine (abs_abs_sub_abs_le _ _).trans ?_
 have e1 : (b : ℝ)-S-S*c = b-S*(1+c) := by ring
 rw [e1]
 exact h
theorem dbl_step {S Sh : ℕ} (hS : S = 2*Sh) (hSh : 0 < Sh) {b : ℕ} {y e : ℝ}
  (h : |(b : ℝ)-S*(1+cos y)| ≤ e) :
  |((((b-S)+(S-b))*((b-S)+(S-b))/Sh : ℕ) : ℝ)-S*(1+cos (2*y))|
   ≤ 4*e+2*e^2/S+1 := by
 have h1 := fSq_spec hS hSh (abs_nonneg _) (Real.abs_cos_le_one y) (abs_step h)
 have e2 : (2 : ℝ) * |cos y| ^ 2 = 1+cos (2*y) := by
  rw [sq_abs, Real.cos_sq y]; ring
 rwa [e2] at h1
theorem cos_taylor_bound' {z : ℝ} (hz : |z| ≤ 1) (m : ℕ) (hm : 0 < m) :
  |cos z - ∑ i ∈ Finset.range m, (-1)^i*z^(2*i)/(2*i).factorial|
   ≤ |z| ^ (2*m)*(2/(2*m).factorial) := by
 have hn : 0 < 2*m := by omega
 have hw1 : ‖(z : ℂ)*Complex.I‖ ≤ 1 := by simpa using hz
 have b1 := Complex.exp_bound hw1 hn
 rw [show ‖(z : ℂ)*Complex.I‖ = |z| by simp] at b1
 have hK : ((2*m).succ : ℝ)*(((2*m).factorial : ℝ)*((2*m : ℕ) : ℝ))⁻¹
   ≤ 2/(2*m).factorial := by
  have hf : (0 : ℝ) < (2*m).factorial := by positivity
  have hm' : (1 : ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast hn
  rw [mul_inv, ← mul_assoc, div_eq_mul_inv, mul_comm _ ((2*m).factorial : ℝ)⁻¹,
   mul_assoc, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hf.le)
  rw [Nat.succ_eq_add_one, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  push_cast
  push_cast at hm'
  linarith
 rw [← exp_sum_re, ← Complex.exp_ofReal_mul_I_re, ← Complex.sub_re]
 exact (Complex.abs_re_le_norm _).trans (b1.trans (mul_le_mul_of_nonneg_left hK (by positivity)))
theorem horner_cos (z : ℝ) :
  1-z^2*(1-z^2*(1-z^2*(1-z^2*(1-z^2*(1-z^2*1/(132 : ℕ))
   / (90 : ℕ))/(56 : ℕ))/(30 : ℕ))/(12 : ℕ))/(2 : ℕ)
  = ∑ i ∈ Finset.range 7, (-1)^i*z^(2*i)/(2*i).factorial := by
 simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
 push_cast
 ring
section Cos
variable {fH : ℕ → ℕ → ℕ → ℕ} (fH_def : ∀ w q kS, fH w q kS = 281474976710656-w*q/kS)
include fH_def
theorem hstep' {W q k kS : ℕ} (hk : 0 < k) (hkS : kS = k*281474976710656) {w x ew ex : ℝ}
  (hW : |w*(281474976710656 : ℕ)-W| ≤ ew) (hq : |x*(281474976710656 : ℕ)-q| ≤ ex)
  (hWS : W ≤ 281474976710656) (hqS : q ≤ 281474976710656)
  (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
  |(1-w*x/k)*(281474976710656 : ℕ)-(fH W q kS : ℝ)| ≤ (ew+ex)/k+1 ∧
   fH W q kS ≤ 281474976710656 ∧ 0 ≤ 1-w*x/k ∧ 1-w*x/k ≤ 1 := by
 subst hkS
 rw [fH_def]
 exact hstep (by decide) hk hW hq hWS hqS hw0 hw1 hx0 hx1
variable {fZ fW fC : ℕ → ℕ}
 (fZ_def : ∀ u, fZ u = u*221069929750889/79228162514264337593543950336)
 (fW_def : ∀ z, fW z = z*z/281474976710656)
 (fC_def : ∀ w, fC w = fH w (fH w (fH w (fH w (fH w (fH w 281474976710656 37154696925806592)
  25332747903959040) 15762598695796736) 8444249301319680) 3377699720527872) 562949953421312)
include fZ_def fW_def fC_def
theorem fC_spec (u : ℕ) (hu : u < 79228162514264337593543950336) :
  |(fC (fW (fZ u)) : ℝ)-(281474976710656 : ℕ) *
   cos (π/4*(u/79228162514264337593543950336))| ≤ 225 := by
 have hπ1 := pi_gt_d20
 have hπ2 := pi_lt_d20
 have hu' : (u : ℝ) < 79228162514264337593543950336 := by exact_mod_cast hu
 have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
 set r : ℝ := u/79228162514264337593543950336 with hr
 have hr0 : 0 ≤ r := div_nonneg hu0 (by norm_num)
 have hr1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; exact hu'.le
 set z : ℝ := π/4*r with hz
 have hz0 : 0 ≤ z := mul_nonneg (by linarith) hr0
 have hzq : z ≤ π/4 := mul_le_of_le_one_right (by linarith) hr1
 have hz1 : z ≤ 7854/10000 := by linarith
 have hz1' : z ≤ 1 := by linarith
 obtain ⟨g1, g2⟩ := nat_div_bounds (u*221069929750889) 79228162514264337593543950336 (by decide)
 rw [← fZ_def] at g1 g2
 push_cast at g1 g2
 have hZ : |z*(281474976710656 : ℕ)-(fZ u : ℝ)| ≤ 2 := by
  have hc := mul_le_mul hr1 (abs_le.mpr ⟨by linarith, by linarith⟩ :
   |(221069929750889 : ℝ)-π/4*281474976710656| ≤ 1) (abs_nonneg _) zero_le_one
  rw [← abs_of_nonneg hr0, ← abs_mul] at hc
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  push_cast
  rw [abs_le]
  constructor <;> linarith
 have hZS : fZ u ≤ 281474976710656 := by
  rw [fZ_def]
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul hu.le (by decide)
 have hW := sq_div (by decide) hz0 hz1' hZS hZ
 rw [← fW_def] at hW
 have hWS : fW (fZ u) ≤ 281474976710656 := by
  rw [fW_def]
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul hZS hZS
 have hw0 : (0 : ℝ) ≤ z^2 := sq_nonneg z
 have hw1 : z^2 ≤ 1 := pow_le_one₀ hz0 hz1'
 have s0 : |(1 : ℝ)*(281474976710656 : ℕ)-((281474976710656 : ℕ) : ℝ)| ≤ 0 := by simp
 obtain ⟨t6, l6, a6, b6⟩ := hstep' fH_def (k := 132) (kS := 37154696925806592) (by decide) rfl
  hW s0 hWS le_rfl hw0 hw1 zero_le_one le_rfl
 obtain ⟨t5, l5, a5, b5⟩ := hstep' fH_def (k := 90) (kS := 25332747903959040) (by decide) rfl
  hW t6 hWS l6 hw0 hw1 a6 b6
 obtain ⟨t4, l4, a4, b4⟩ := hstep' fH_def (k := 56) (kS := 15762598695796736) (by decide) rfl
  hW t5 hWS l5 hw0 hw1 a5 b5
 obtain ⟨t3, l3, a3, b3⟩ := hstep' fH_def (k := 30) (kS := 8444249301319680) (by decide) rfl
  hW t4 hWS l4 hw0 hw1 a4 b4
 obtain ⟨t2, l2, a2, b2⟩ := hstep' fH_def (k := 12) (kS := 3377699720527872) (by decide) rfl
  hW t3 hWS l3 hw0 hw1 a3 b3
 obtain ⟨t1, -, -, -⟩ := hstep' fH_def (k := 2) (kS := 562949953421312) (by decide) rfl
  hW t2 hWS l2 hw0 hw1 a2 b2
 rw [← fC_def, horner_cos] at t1
 have hzabs : |z| ≤ 1 := by rw [abs_of_nonneg hz0]; exact hz1'
 have hpow : |z| ^ (2*7) ≤ 34/1000 := by
  rw [abs_of_nonneg hz0]
  calc
   z^(2*7) ≤ (7854/10000 : ℝ)^(2*7) := pow_le_pow_left₀ hz0 hz1 _
   _ ≤ 34/1000 := by norm_num
 have hrem : |cos z - ∑ i ∈ Finset.range 7, (-1)^i*z^(2*i)/(2*i).factorial|
   ≤ 34/1000*(2/(2*7).factorial) :=
  (cos_taylor_bound' hzabs 7 (by decide)).trans (mul_le_mul_of_nonneg_right hpow (by positivity))
 have hfac : ((2*7).factorial : ℝ) = 87178291200 := by
  have h14 : (2*7).factorial = 87178291200 := by rfl
  rw [h14]
  norm_num
 rw [hfac] at hrem
 refine (tri_scale (Nat.cast_nonneg _) t1 hrem).trans ?_
 push_cast
 norm_num
variable {fSq fAbs fcos : ℕ → ℕ} (fSq_def : ∀ d, fSq d = d*d/140737488355328)
 (fAbs_def : ∀ b, fAbs b = (b-281474976710656)+(281474976710656-b))
 (fcos_def : ∀ u, fcos u = fSq (fAbs (fSq (fAbs (fSq (fC (fW (fZ u))))))))
include fSq_def fAbs_def fcos_def
theorem fcos_spec (u : ℕ) (hu : u < 79228162514264337593543950336) :
  |(fcos u : ℝ)-281474976710656 *
   (1+Real.cos (2*Real.pi*(u/79228162514264337593543950336)))| ≤ 14500 := by
 have hc := fC_spec fH_def fZ_def fW_def fC_def u hu
 have hu0 : (0 : ℝ) ≤ u/79228162514264337593543950336 := div_nonneg (Nat.cast_nonneg u) (by norm_num)
 have hu1 : (u : ℝ)/79228162514264337593543950336 ≤ 1 := by
  rw [div_le_one (by norm_num)]; exact_mod_cast hu.le
 set z : ℝ := π/4*(u/79228162514264337593543950336) with hz
 have hπ := pi_pos
 have hz0 : 0 ≤ z := mul_nonneg (by linarith) hu0
 have hzq : z ≤ π/4 := mul_le_of_le_one_right (by linarith) hu1
 have hcz0 : 0 ≤ cos z :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
 have hSh : (281474976710656 : ℕ) = 2*140737488355328 := by decide
 have d1 := fSq_spec hSh (by decide) hcz0 (Real.cos_le_one z) hc
 have e1 : (2 : ℝ)*cos z^2 = 1+cos (2*z) := by rw [Real.cos_sq z]; ring
 rw [← fSq_def, e1] at d1
 have d1' : |(fSq (fC (fW (fZ u))) : ℝ)-(281474976710656 : ℕ)*(1+cos (2*z))| ≤ 902 :=
  d1.trans (by push_cast; norm_num)
 have d2 := dbl_step hSh (by decide) d1'
 rw [← fAbs_def, ← fSq_def] at d2
 have d2' : |(fSq (fAbs (fSq (fC (fW (fZ u))))) : ℝ)
   - (281474976710656 : ℕ)*(1+cos (2*(2*z)))| ≤ 3610 :=
  d2.trans (by push_cast; norm_num)
 have d3 := dbl_step hSh (by decide) d2'
 rw [← fAbs_def, ← fSq_def, ← fcos_def] at d3
 have e8 : 2*(2*(2*z)) = 2*π*(u/79228162514264337593543950336) := by
  rw [hz]; ring
 rw [e8] at d3
 refine (le_of_eq ?_).trans (d3.trans ?_)
 ·
  push_cast; rfl
 ·
  push_cast
  norm_num
end Cos
theorem rpow_neg_quarter {x : ℝ} (hx : 0 ≤ x) : x^(-(1/4 : ℝ)) = (√(√x))⁻¹ := by
 rw [Real.rpow_neg hx, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
 norm_num
theorem rpow_neg_three_quarters {t : ℝ} (ht : 0 < t) :
  t^(-(3/4 : ℝ)) = (√t * √(√t))⁻¹ := by
 rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
  ← Real.rpow_add ht]
 norm_num
theorem sqrt_cert {S y e A R : ℝ} (hS : 0 < S) (hy : 1 ≤ y) (he : 0 ≤ e) (heS : e ≤ S)
  (hA : |A-y*S| ≤ e) (hR : 1 ≤ R) (h1 : (R-1)*(R-1) ≤ A*S)
  (h2 : A*S < (R+1)*(R+1)) : |R - √y*S| ≤ e+1 := by
 have hA' := abs_le.mp hA
 have hsy : 1 ≤ √y := Real.one_le_sqrt.mpr hy
 have hsq : √y * √y = y := Real.mul_self_sqrt (by linarith)
 set r : ℝ := √y*S with hr
 have hrS : S ≤ r := le_mul_of_one_le_left hS.le hsy
 have hr2 : r*r = y*S*S := by
  rw [hr]
  calc
   √y*S*(√y*S) = (√y * √y)*S*S := by ring
   _ = y*S*S := by rw [hsq]
 have h_eS : e*S ≤ e*r := mul_le_mul_of_nonneg_left hrS he
 have h_ee : e*e ≤ e*r := mul_le_mul_of_nonneg_left (heS.trans hrS) he
 have h_er : 0 ≤ e*r := mul_nonneg he (hS.le.trans hrS)
 have hAS1 : (y*S-e)*S ≤ A*S := mul_le_mul_of_nonneg_right (by linarith [hA'.1]) hS.le
 have hAS2 : A*S ≤ (y*S+e)*S := mul_le_mul_of_nonneg_right (by linarith [hA'.2]) hS.le
 rw [abs_le]
 constructor
 ·
  by_contra hcon
  rw [not_le] at hcon
  have h3 : R+1 ≤ r-e := by linarith
  have h4 : (R+1)*(R+1) ≤ (r-e)*(r-e) := mul_self_le_mul_self (by linarith) h3
  linarith
 ·
  by_contra hcon
  rw [not_le] at hcon
  have h3 : r+e < R-1 := by linarith
  have h4 : (r+e)*(r+e) < (R-1)*(R-1) := mul_self_lt_mul_self (by linarith) h3
  linarith [mul_nonneg he he]
theorem sqrt_nat {S X A : ℕ} (hS : 0 < S) {y e : ℝ} (hy : 1 ≤ y) (he : 0 ≤ e) (heS : e ≤ S)
  (hX : |(X : ℝ)-y*S| ≤ e) (hA1 : 1 ≤ A) (hA2 : (A-1)*(A-1) ≤ X*S)
  (hA3 : X*S < (A+1)*(A+1)) : |(A : ℝ) - √y*S| ≤ e+1 := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have c2 : ((A : ℝ)-1)*((A : ℝ)-1) ≤ (X : ℝ)*S := by
  have h' : (((A-1)*(A-1) : ℕ) : ℝ) ≤ ((X*S : ℕ) : ℝ) := by exact_mod_cast hA2
  rwa [Nat.cast_mul, Nat.cast_sub hA1, Nat.cast_mul, Nat.cast_one] at h'
 have c3 : (X : ℝ)*S < ((A : ℝ)+1)*((A : ℝ)+1) := by exact_mod_cast hA3
 exact sqrt_cert hS' hy he heS hX (by exact_mod_cast hA1) c2 c3
theorem x_ge_one {S X : ℕ} (hS : 0 < S) {x : ℝ} (hX : |(X : ℝ)-x*S| ≤ 9) (hXS : S+9 ≤ X) :
  1 ≤ x := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have h := (abs_le.mp hX).2
 have h2 : (S : ℝ)+9 ≤ X := by exact_mod_cast hXS
 have h3 : 1*(S : ℝ) ≤ x*S := by linarith
 exact le_of_mul_le_mul_right h3 hS'
theorem floor_stage {S A N : ℕ} (hS : 0 < S) {a : ℝ} (ha : 0 ≤ a) (hA : |(A : ℝ)-a*S| ≤ 10)
  (hN1 : N*S+10 ≤ A) (hN2 : A+10 < (N+1)*S) :
  ⌊a⌋₊ = N ∧ |((A-N*S : ℕ) : ℝ)-(a-N)*S| ≤ 10 ∧ 0 ≤ a-N ∧ a-N ≤ 1 ∧
   A-N*S < S := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have aA := abs_le.mp hA
 have n1 : (N : ℝ)*S+10 ≤ A := by exact_mod_cast hN1
 have n2 : (A : ℝ)+10 < ((N : ℝ)+1)*S := by exact_mod_cast hN2
 have hNa : (N : ℝ) ≤ a := le_of_mul_le_mul_right (by linarith) hS'
 have haN : a < (N : ℝ)+1 := lt_of_mul_lt_mul_right (by linarith) hS'.le
 have hNS : N*S ≤ A := Nat.le_of_add_right_le hN1
 have hPc : ((A-N*S : ℕ) : ℝ) = (A : ℝ)-N*S := by rw [Nat.cast_sub hNS, Nat.cast_mul]
 refine ⟨(Nat.floor_eq_iff ha).mpr ⟨hNa, haN⟩, ?_, by linarith, by linarith, ?_⟩
 ·
  have e : ((A-N*S : ℕ) : ℝ)-(a-N)*S = A-a*S := by rw [hPc]; ring
  rw [e]
  exact hA
 ·
  have h : ((A-N*S : ℕ) : ℝ) < S := by rw [hPc]; linarith
  exact_mod_cast h
theorem v2_stage {S C15 P : ℕ} (hS : 2 ≤ S) (h15 : 16*C15 = 15*S) {p : ℝ} (hp0 : 0 ≤ p)
  (hp1 : p ≤ 1) (hPS : P ≤ S) (hP : |(P : ℝ)-p*S| ≤ 10) :
  |((P*P/S+C15-P : ℕ) : ℝ)-(p^2-p-1/16+1)*S| ≤ 31 := by
 have hS0 : 0 < S := by omega
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS0
 have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
 have hQ := sq_div (e := 10) hS0 hp0 hp1 hPS (by rw [abs_sub_comm]; exact hP)
 obtain ⟨q1, q2⟩ := nat_div_bounds (P*P) S hS0
 push_cast at q1 q2
 have h15' : (16 : ℝ)*C15 = 15*S := by exact_mod_cast h15
 have hPS' : (P : ℝ) ≤ S := by exact_mod_cast hPS
 have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
 have hsq : -(S/4 : ℝ) ≤ (P : ℝ)*P/S-P := by
  have e : (P : ℝ)*P/S-P+S/4 = ((P : ℝ)-S/2)^2/S := by field_simp; ring
  have h0 : 0 ≤ ((P : ℝ)-S/2)^2/S := div_nonneg (sq_nonneg _) hS'.le
  linarith
 have hle : P ≤ P*P/S+C15 := by
  have h : (P : ℝ) ≤ ((P*P/S : ℕ) : ℝ)+C15 := by linarith
  exact_mod_cast h
 have hc : ((P*P/S+C15-P : ℕ) : ℝ) = ((P*P/S : ℕ) : ℝ)+C15-P := by
  rw [Nat.cast_sub hle, Nat.cast_add]
 have aQ := abs_le.mp hQ
 have aP := abs_le.mp hP
 rw [hc, abs_le]
 constructor <;> linarith
theorem cos_shift {S b : ℕ} (hS : 0 < S) {V v e d : ℝ}
  (h : |(b : ℝ)-S*(1+cos (2*π*(V/S)))| ≤ e) (hV : |V-v*S| ≤ d) :
  |(b : ℝ)-S*(1+cos (2*π*v))| ≤ e+7*d := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have hπ : 2*π ≤ 7 := by linarith [pi_lt_d2]
 have h2π : (0 : ℝ) ≤ 2*π := by linarith [pi_pos]
 have hd0 : 0 ≤ d := (abs_nonneg _).trans hV
 have hd : |cos (2*π*(V/S))-cos (2*π*v)|
   ≤ 2*π*(d/S) := by
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg h2π]
  apply mul_le_mul_of_nonneg_left _ h2π
  rw [show V/S-v = (V-v*S)/S by field_simp, abs_div, abs_of_pos hS']
  exact div_le_div_of_nonneg_right hV hS'.le
 have hd' : (S : ℝ) * |cos (2*π*(V/S))-cos (2*π*v)| ≤ 7*d := by
  calc
   (S : ℝ) * |cos (2*π*(V/S))-cos (2*π*v)|
    ≤ S*(2*π*(d/S)) := mul_le_mul_of_nonneg_left hd hS'.le
   _ = 2*π*d := by field_simp
   _ ≤ 7*d := mul_le_mul_of_nonneg_right hπ hd0
 have e1 : (b : ℝ)-S*(1+cos (2*π*v))
   = ((b : ℝ)-S*(1+cos (2*π*(V/S))))
    + S*(cos (2*π*(V/S))-cos (2*π*v)) := by ring
 rw [e1]
 refine (abs_add_le _ _).trans ?_
 rw [abs_mul, abs_of_pos hS']
 linarith
theorem cos_shift1 {S b : ℕ} (hS : 0 < S) {V v e d : ℝ}
  (h : |(b : ℝ)-S*(1+cos (2*π*(V/S)))| ≤ e) (hV : |V-(v+1)*S| ≤ d) :
  |(b : ℝ)-S*(1+cos (2*π*v))| ≤ e+7*d := by
 have h1 := cos_shift hS h hV
 rwa [mul_add (2*π) v 1, mul_one, cos_add_two_pi] at h1
theorem i2p_bound :
  |(54157620742477409023451113735280473968 : ℝ)/1208925819614629174706176
   - 281474976710656/(2*Real.pi)| ≤ 1/4194304 := by
 have h1 := pi_gt_d20
 have h2 := pi_lt_d20
 have hπ : (0 : ℝ) < 2*π := by positivity
 rw [abs_le]
 constructor
 ·
  rw [neg_le_sub_iff_le_add, div_le_iff₀ hπ]
  nlinarith
 ·
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hπ]
  nlinarith
theorem k3_bound : (1117055350605000 : ℝ) ≤ √(2*π) * √(√(2*π))*281474976710656 := by
 have h1 := pi_gt_d20
 have hg : (2506628274631/1000000000000 : ℝ) ≤ √(2*π) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith
 have hh : (1583233487086/1000000000000 : ℝ) ≤ √(√(2*π)) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ hg
  norm_num
 have hpos : (0 : ℝ) ≤ √(√(2*π)) := Real.sqrt_nonneg _
 have : (2506628274631/1000000000000 : ℝ)*(1583233487086/1000000000000)
   ≤ √(2*π) * √(√(2*π)) :=
  mul_le_mul hg hh (by norm_num) (Real.sqrt_nonneg _)
 nlinarith
theorem psi_bounds {S E b1 b2 : ℕ} (hS : 0 < S) {c1 c2 e1 e2 : ℝ}
  (hb1 : |(b1 : ℝ)-S*(1+c1)| ≤ e1) (hb2 : |(b2 : ℝ)-S*(1+c2)| ≤ e2)
  (he1 : e1 ≤ E) (he2 : e2 ≤ E)
  (hs : (S+E < b1 ∧ S+E < b2) ∨ (b1+E < S ∧ b2+E < S)) :
  ((((b2-S+(S-b2)-E)*S/(b1-S+(S-b1)+E) : ℕ) : ℝ) ≤ c2/c1*S) ∧
  (c2/c1*S ≤ (((b2-S+(S-b2)+E)*S/(b1-S+(S-b1)-E)+1 : ℕ) : ℝ)) := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 obtain ⟨y1l, y1u⟩ := abs_le.mp (abs_step hb1)
 obtain ⟨y2l, y2u⟩ := abs_le.mp (abs_step hb2)
 have hq : c2/c1 = |c2| / |c1| := by
  obtain ⟨a1, a1'⟩ := abs_le.mp hb1
  obtain ⟨a2, a2'⟩ := abs_le.mp hb2
  rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
  ·
   have s1' : (S : ℝ)+E < b1 := by exact_mod_cast s1
   have s2' : (S : ℝ)+E < b2 := by exact_mod_cast s2
   rw [abs_of_pos ((mul_pos_iff_of_pos_left hS').mp (by linarith : (0 : ℝ) < S*c2)),
    abs_of_pos ((mul_pos_iff_of_pos_left hS').mp (by linarith : (0 : ℝ) < S*c1))]
  ·
   have s1' : (b1 : ℝ)+E < S := by exact_mod_cast s1
   have s2' : (b2 : ℝ)+E < S := by exact_mod_cast s2
   rw [abs_of_neg (neg_of_mul_neg_right (by linarith : (S : ℝ)*c2 < 0) hS'.le),
    abs_of_neg (neg_of_mul_neg_right (by linarith : (S : ℝ)*c1 < 0) hS'.le), neg_div_neg_eq]
 have hd1n : E < b1-S+(S-b1) := by omega
 have hd2n : E < b2-S+(S-b2) := by omega
 set d1 : ℕ := b1-S+(S-b1) with hd1
 set d2 : ℕ := b2-S+(S-b2) with hd2
 have hd1p : (E : ℝ) < d1 := by exact_mod_cast hd1n
 have hy1 : 0 < (S : ℝ) * |c1| := by linarith
 obtain ⟨g1, -⟩ := nat_div_bounds ((d2-E)*S) (d1+E) (by omega)
 obtain ⟨-, g2⟩ := nat_div_bounds ((d2+E)*S) (d1-E) (by omega)
 rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hd2n.le] at g1
 rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hd1n.le] at g2
 have hquot : c2/c1*S = ((S : ℝ) * |c2|)*S/((S : ℝ) * |c1|) := by
  rw [hq]; field_simp
 have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
 rw [Nat.cast_add, Nat.cast_one]
 constructor
 ·
  refine g1.trans ?_
  rw [hquot, div_le_div_iff₀ (by linarith) hy1]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hS'.le) (by linarith) hy1.le
   (by positivity)
 ·
  refine le_trans ?_ g2.le
  rw [hquot, div_le_div_iff₀ hy1 (by linarith)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hS'.le) (by linarith) (by linarith)
   (by positivity)
theorem inv_bounds {S e R : ℕ} (hS : 0 < S) {s : ℝ} (hs : 1 ≤ s) (hR : |(R : ℝ)-s*S| ≤ e)
  (hRe : e < R) :
  (((S*S/(R+e) : ℕ) : ℝ) ≤ s⁻¹ * S) ∧ (s⁻¹ * S ≤ ((S*S/(R-e)+1 : ℕ) : ℝ)) := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have a := abs_le.mp hR
 have hR' : (e : ℝ) < R := by exact_mod_cast hRe
 obtain ⟨g1, -⟩ := nat_div_bounds (S*S) (R+e) (by omega)
 obtain ⟨-, g2⟩ := nat_div_bounds (S*S) (R-e) (by omega)
 rw [Nat.cast_sub hRe.le] at g2
 push_cast at g1 g2
 have hs0 : 0 < s := by linarith
 have e1 : s⁻¹ * S = (S : ℝ)*S/(s*S) := by
  field_simp
 have he0 : (0 : ℝ) ≤ e := by positivity
 rw [Nat.cast_add, Nat.cast_one]
 constructor
 ·
  refine g1.trans ?_
  rw [e1]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith [a.1]
 ·
  refine le_trans ?_ g2.le
  rw [e1]
  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
  linarith [a.2]
theorem prod_bounds {S ql qh pl ph : ℕ} (hS : 0 < S) {Q P : ℝ} (hQl : (ql : ℝ) ≤ Q)
  (hQu : Q ≤ (qh : ℝ)) (hPl : (pl : ℝ) ≤ P) (hPu : P ≤ (ph : ℝ)) :
  (((ql*pl/S : ℕ) : ℝ) ≤ Q*P/S) ∧ (Q*P/S ≤ ((qh*ph/S+1 : ℕ) : ℝ)) := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 obtain ⟨g1, -⟩ := nat_div_bounds (ql*pl) S hS
 obtain ⟨-, g2⟩ := nat_div_bounds (qh*ph) S hS
 push_cast at g1 g2
 have hQ0 : (0 : ℝ) ≤ Q := le_trans (by positivity) hQl
 have hP0 : (0 : ℝ) ≤ P := le_trans (by positivity) hPl
 rw [Nat.cast_add, Nat.cast_one]
 constructor
 ·
  refine g1.trans (div_le_div_of_nonneg_right ?_ hS'.le)
  exact mul_le_mul hQl hPl (by positivity) hQ0
 ·
  refine le_trans (div_le_div_of_nonneg_right ?_ hS'.le) g2.le
  exact mul_le_mul hQu hPu hP0 (by positivity)
theorem mar_bound {S K3 F A R : ℕ} (hS : 0 < S)
  (hK : (K3 : ℝ) ≤ √(2*π) * √(√(2*π))*S) (hK0 : 0 < K3)
  (hF : F = 5*S*S*S*S) {t : ℝ} (ht : 0 < t)
  (ha1 : 1 ≤ √(t/(2*π))) (hA : |(A : ℝ) - √(t/(2*π))*S| ≤ 10)
  (hR : |(R : ℝ) - √(√(t/(2*π)))*S| ≤ 11) (hA10 : 10 < A) (hR11 : 11 < R) :
  5*t^(-(3/4 : ℝ))*S ≤ ((F/(K3*((A-10)*(R-11)))+1 : ℕ) : ℝ) := by
 subst hF
 rw [Nat.cast_add, Nat.cast_one]
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 have h2π : (0 : ℝ) < 2*π := by linarith [pi_pos]
 set x : ℝ := t/(2*π) with hx
 set a : ℝ := √x with ha
 set s : ℝ := √a with hs
 set g : ℝ := √(2*π) with hg
 set h : ℝ := √g with hh
 have hg0 : 0 < g := Real.sqrt_pos.mpr h2π
 have hh0 : 0 < h := Real.sqrt_pos.mpr hg0
 have ha0 : 0 < a := by linarith
 have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr ha1
 have hs0 : 0 < s := by linarith
 have htx : t = 2*π*x := by rw [hx]; field_simp
 have hst : √t = g*a := by rw [htx, Real.sqrt_mul h2π.le]
 have hsst : √(√t) = h*s := by rw [hst, Real.sqrt_mul hg0.le]
 have hm : 5*t^(-(3/4 : ℝ))*S = 5*S/(g*a*(h*s)) := by
  rw [rpow_neg_three_quarters ht, hsst, hst]; field_simp
 have aA := abs_le.mp hA
 have aR := abs_le.mp hR
 have hA' : (10 : ℝ) < A := by exact_mod_cast hA10
 have hR' : (11 : ℝ) < R := by exact_mod_cast hR11
 have hK3' : (0 : ℝ) < K3 := by exact_mod_cast hK0
 obtain ⟨-, m2⟩ := nat_div_bounds (5*S*S*S*S) (K3*((A-10)*(R-11)))
  (Nat.mul_pos hK0 (Nat.mul_pos (Nat.sub_pos_of_lt hA10) (Nat.sub_pos_of_lt hR11)))
 push_cast [Nat.cast_sub hA10.le, Nat.cast_sub hR11.le] at m2
 refine le_trans ?_ m2.le
 rw [hm, div_le_div_iff₀ (by positivity) (mul_pos hK3' (mul_pos (by linarith) (by linarith)))]
 calc
  5*(S : ℝ)*((K3 : ℝ)*(((A : ℝ)-10)*((R : ℝ)-11)))
   ≤ 5*(S : ℝ)*((g*h*S)*((a*S)*(s*S))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hK (mul_le_mul (by linarith [aA.2])
     (by linarith [aR.2]) (by linarith) (by positivity))
     (mul_nonneg (by linarith) (by linarith)) (by positivity)) (by positivity)
  _ = 5*S*S*S*S*(g*a*(h*s)) := by ring
theorem final_cmp {S N L H B m cl ch : ℕ} {sg : Bool} (hS : 0 < S) {mar sum corr : ℝ}
  (hm : mar*S ≤ m) (hcl : (cl : ℝ) ≤ corr*S) (hch : corr*S ≤ ch)
  (hlo : (L : ℝ)-B ≤ S*sum) (hhi : S*sum ≤ (H : ℝ)-B)
  (hfinal : (sg = true ∧ N%2 = 1 ∧ m+2*B < 2*L+cl) ∨
   (sg = true ∧ N%2 ≠ 1 ∧ m+2*B+ch < 2*L) ∨
   (sg = false ∧ N%2 = 1 ∧ m+2*H+ch < 2*B) ∨
   (sg = false ∧ N%2 ≠ 1 ∧ m+2*H < 2*B+cl)) :
  mar < (if sg then 1 else -1)*(2*sum+(-1)^(N+1)*corr) := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 refine lt_of_mul_lt_mul_right ?_ hS'.le
 rcases hfinal with ⟨hsg, hpar, hc⟩ | ⟨hsg, hpar, hc⟩ | ⟨hsg, hpar, hc⟩ | ⟨hsg, hpar, hc⟩ <;>
  have hc' := (Nat.cast_lt (α := ℝ)).mpr hc <;> push_cast at hc' <;> subst hsg
 ·
  rw [(Nat.even_iff.mpr (by omega) : Even (N+1)).neg_one_pow, if_pos rfl]
  linarith
 ·
  rw [(Nat.odd_iff.mpr (by omega) : Odd (N+1)).neg_one_pow, if_pos rfl]
  linarith
 ·
  rw [(Nat.even_iff.mpr (by omega) : Even (N+1)).neg_one_pow, if_neg (by decide)]
  linarith
 ·
  rw [(Nat.odd_iff.mpr (by omega) : Odd (N+1)).neg_one_pow, if_neg (by decide)]
  linarith
theorem point_real {S C15 K3 F X A N R b1 b2 : ℕ} {t : ℝ}
  (hS : 100000 ≤ S) (h15 : 16*C15 = 15*S)
  (hK : (K3 : ℝ) ≤ √(2*π) * √(√(2*π))*S) (hK0 : 0 < K3)
  (hF : F = 5*S*S*S*S) (ht : 0 < t)
  (hX : |(X : ℝ)-t/(2*π)*S| ≤ 9) (hXS : S+9 ≤ X)
  (hA1 : 1 ≤ A) (hA2 : (A-1)*(A-1) ≤ X*S) (hA3 : X*S < (A+1)*(A+1))
  (hN1 : N*S+10 ≤ A) (hN2 : A+10 < (N+1)*S)
  (hb1 : |(b1 : ℝ)-S*(1+cos (2*π*(((A-N*S : ℕ) : ℝ)/S)))| ≤ 14500)
  (hb2 : |(b2 : ℝ)-S*(1+cos (2*π *
   ((((A-N*S)*(A-N*S)/S+C15-(A-N*S) : ℕ) : ℝ)/S)))| ≤ 14500)
  (hs : (S+15000 < b1 ∧ S+15000 < b2) ∨ (b1+15000 < S ∧ b2+15000 < S))
  (hR11 : 11 < R) (hR2 : (R-1)*(R-1) ≤ A*S) (hR3 : A*S < (R+1)*(R+1)) :
  ⌊√(t/(2*π))⌋₊ = N ∧
  5*t^(-(3/4 : ℝ))*S ≤ ((F/(K3*((A-10)*(R-11)))+1 : ℕ) : ℝ) ∧
  ∃ c : ℝ, c = (t/(2*π))^(-(1/4 : ℝ)) *
    (cos (2*π*((√(t/(2*π))-N)^2-(√(t/(2*π))-N)-1/16))
     / cos (2*π*(√(t/(2*π))-N))) ∧
   (((S*S/(R+11)*((b2-S+(S-b2)-15000)*S/(b1-S+(S-b1)+15000))/S
    : ℕ) : ℝ) ≤ c*S) ∧
   c*S ≤ ((((S*S/(R-11)+1)*((b2-S+(S-b2)+15000)*S
    / (b1-S+(S-b1)-15000)+1)/S+1 : ℕ) : ℝ)) := by
 have hS0 : 0 < S := by omega
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS0
 have hSr : (100000 : ℝ) ≤ S := by exact_mod_cast hS
 have h2π : (0 : ℝ) < 2*π := by linarith [pi_pos]
 have hx1 := x_ge_one hS0 hX hXS
 set a : ℝ := √(t/(2*π)) with ha
 have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr hx1
 have hAr : |(A : ℝ)-a*S| ≤ 10 :=
  (sqrt_nat hS0 hx1 (by norm_num) (by linarith) hX hA1 hA2 hA3).trans (by norm_num)
 obtain ⟨hfl, hP, hp0, hp1, hPS⟩ := floor_stage hS0 (by linarith) hAr hN1 hN2
 have hRr : |(R : ℝ) - √a*S| ≤ 11 :=
  (sqrt_nat hS0 ha1 (by norm_num) (by linarith) hAr (by omega) hR2 hR3).trans (by norm_num)
 obtain ⟨Pl, Pu⟩ := psi_bounds hS0 (cos_shift hS0 hb1 hP)
  (cos_shift1 hS0 hb2 (v2_stage (by omega) h15 hp0 hp1 hPS.le hP)) (by norm_num) (by norm_num) hs
 obtain ⟨Ql, Qu⟩ := inv_bounds hS0 (Real.one_le_sqrt.mpr ha1) (e := 11) (by simpa using hRr) hR11
 obtain ⟨Cl, Cu⟩ := prod_bounds hS0 Ql Qu Pl Pu
 have hcorr : ∀ c : ℝ, (t/(2*π))^(-(1/4 : ℝ))*c*S = (√a)⁻¹ * S*(c*S)/S :=
  fun c => by rw [rpow_neg_quarter (div_pos ht h2π).le, ← ha]; field_simp
 rw [← hcorr] at Cl Cu
 have hA10 : (10 : ℝ) < A := by linarith [(abs_le.mp hAr).1, le_mul_of_one_le_left hS'.le ha1]
 exact ⟨hfl, mar_bound hS0 hK hK0 hF ht ha1 hAr hRr (by exact_mod_cast hA10) hR11, _, rfl, Cl, Cu⟩
theorem cos_arg (P S : ℕ) (hS : 0 < S) : ((P*S : ℕ) : ℝ)/((S*S : ℕ) : ℝ) = (P : ℝ)/S := by
 have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
 push_cast
 field_simp
theorem pX_bound {T D : ℕ} (hD : 0 < D) (hT : T ≤ D*33554432) :
  |((T*54157620742477409023451113735280473968/(D*1208925819614629174706176) : ℕ) : ℝ)
   - (T : ℝ)/D/(2*π)*281474976710656| ≤ 9 := by
 have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
 have hT' : (T : ℝ) ≤ D*33554432 := by exact_mod_cast hT
 have hπ := pi_pos
 obtain ⟨g1, g2⟩ := nat_div_bounds (T*54157620742477409023451113735280473968)
  (D*1208925819614629174706176) (by positivity)
 push_cast at g1 g2
 have hb := abs_le.mp i2p_bound
 set r : ℝ := (54157620742477409023451113735280473968 : ℝ)/1208925819614629174706176
  - 281474976710656/(2*π) with hr
 have htd : (0 : ℝ) ≤ (T : ℝ)/D := by positivity
 have htd2 : (T : ℝ)/D ≤ 33554432 := by rw [div_le_iff₀ hD']; linarith
 have e : (T : ℝ)*54157620742477409023451113735280473968/(D*1208925819614629174706176)
   - (T : ℝ)/D/(2*π)*281474976710656 = (T : ℝ)/D*r := by
  rw [hr]; field_simp
 have hprod : |(T : ℝ)/D*r| ≤ 33554432*(1/4194304) := by
  rw [abs_mul, abs_of_nonneg htd]
  exact mul_le_mul htd2 i2p_bound (abs_nonneg _) (by norm_num)
 have hp := abs_le.mp hprod
 rw [← e] at hp
 rw [abs_le]
 constructor <;> linarith [hp.1, hp.2]
theorem p_lt {S A N : ℕ} (hN1 : N*S+10 ≤ A) (hN2 : A+10 < (N+1)*S) : A-N*S < S := by
 have h1 : A < N*S+S := by
  rw [← Nat.succ_mul]
  exact lt_of_le_of_lt (Nat.le_add_right A 10) hN2
 exact Nat.sub_lt_left_of_lt_add (Nat.le_of_add_right_le hN1) h1
theorem v2_lt {S C15 P : ℕ} (hS : 0 < S) (h15 : 16*C15 = 15*S) (hPS : P ≤ S) :
  P*P/S+C15-P < S := by
 have hq : P*P/S ≤ P := Nat.div_le_of_le_mul (Nat.mul_le_mul_right P hPS)
 omega
theorem cos_args {S : ℕ} (hS : 0 < S) {fcos : ℕ → ℕ} {E : ℝ}
  (fcos_ok : ∀ u : ℕ, u < S*S →
   |(fcos u : ℝ)-S*(1+cos (2*π*(u/((S*S : ℕ) : ℝ))))| ≤ E)
  {V : ℕ} (hV : V < S) :
  |(fcos (V*S) : ℝ)-S*(1+cos (2*π*((V : ℝ)/S)))| ≤ E := by
 have h := fcos_ok (V*S) (Nat.mul_lt_mul_of_pos_right hV hS)
 rwa [cos_arg V S hS] at h
theorem cond4 {sg : Bool} {N : ℕ} {a b c d : Bool}
  (h : cond sg (cond (Nat.beq (N%2) 1) a b) (cond (Nat.beq (N%2) 1) c d) = true) :
  (sg = true ∧ N%2 = 1 ∧ a = true) ∨ (sg = true ∧ N%2 ≠ 1 ∧ b = true) ∨
  (sg = false ∧ N%2 = 1 ∧ c = true) ∨ (sg = false ∧ N%2 ≠ 1 ∧ d = true) := by
 rcases Nat.mod_two_eq_zero_or_one N with h0 | h0 <;> rw [h0] at h ⊢ <;> cases sg
 ·
  exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide, h⟩))
 ·
  exact Or.inr (Or.inl ⟨rfl, by decide, h⟩)
 ·
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
 ·
  exact Or.inl ⟨rfl, rfl, h⟩
section Fin
variable {fcos fAbs : ℕ → ℕ} {nsq pX pU1 pU2 mHi : ℕ → ℕ → ℕ} {cLo cHi : ℕ → ℕ → ℕ → ℕ}
 {finCore : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool}
 {finB fin : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool}
 (fcos_ok : ∀ u : ℕ, u < 79228162514264337593543950336 →
  |(fcos u : ℝ)-281474976710656 *
   (1+Real.cos (2*Real.pi*(u/79228162514264337593543950336)))| ≤ 14500)
 (fAbs_def : ∀ b, fAbs b = (b-281474976710656)+(281474976710656-b))
 (pX_def : ∀ T D, pX T D =
  T*54157620742477409023451113735280473968/(D*1208925819614629174706176))
 (pU1_def : ∀ A N, pU1 A N = (A-N*281474976710656)*281474976710656)
 (pU2_def : ∀ A N, pU2 A N = ((A-N*281474976710656)*(A-N*281474976710656)
  / 281474976710656+263882790666240-(A-N*281474976710656))*281474976710656)
 (cLo_def : ∀ R d1 d2, cLo R d1 d2 = 281474976710656*281474976710656/(R+11)
  * ((d2-15000)*281474976710656/(d1+15000))/281474976710656)
 (cHi_def : ∀ R d1 d2, cHi R d1 d2 = (281474976710656*281474976710656/(R-11)+1)
  * ((d2+15000)*281474976710656/(d1-15000)+1)/281474976710656+1)
 (mHi_def : ∀ A R, mHi A R = 31385508676933403819178947116038332080511777222320172564480
  / (1117055350605000*((A-10)*(R-11)))+1)
 (finCore_def : ∀ X A R b1 b2 N L H B sg, finCore X A R b1 b2 N L H B sg =
  (Nat.ble (281474976710656+9) X && (Nat.ble 1 A &&
  (Nat.ble ((A-1)*(A-1)) (X*281474976710656) &&
  (Nat.blt (X*281474976710656) ((A+1)*(A+1)) &&
  (Nat.ble (N*281474976710656+10) A && (Nat.blt (A+10) ((N+1)*281474976710656) &&
  ((Nat.blt (281474976710656+15000) b1 && Nat.blt (281474976710656+15000) b2 ||
   Nat.blt (b1+15000) 281474976710656 && Nat.blt (b2+15000) 281474976710656) &&
  (Nat.blt 11 R && (Nat.ble ((R-1)*(R-1)) (A*281474976710656) &&
  (Nat.blt (A*281474976710656) ((R+1)*(R+1)) &&
  cond sg
   (cond (Nat.beq (N%2) 1)
    (Nat.blt (mHi A R+2*B) (2*L+cLo R (fAbs b1) (fAbs b2)))
    (Nat.blt (mHi A R+2*B+cHi R (fAbs b1) (fAbs b2)) (2*L)))
   (cond (Nat.beq (N%2) 1)
    (Nat.blt (mHi A R+2*H+cHi R (fAbs b1) (fAbs b2)) (2*B))
    (Nat.blt (mHi A R+2*H) (2*B+cLo R (fAbs b1) (fAbs b2)))))))))))))))
 (finB_def : ∀ X A N L H B sg, finB X A N L H B sg =
  finCore X A (nsq (A*281474976710656) ((A+281474976710656)/2))
   (fcos (pU1 A N)) (fcos (pU2 A N)) N L H B sg)
 (fin_def : ∀ T D N L H B sg, fin T D N L H B sg = (Nat.ble T (D*33554432) &&
  finB (pX T D) (nsq (pX T D*281474976710656) ((pX T D+281474976710656)/2)) N L H B sg))
include fcos_ok fAbs_def pX_def pU1_def pU2_def cLo_def cHi_def mHi_def finCore_def finB_def fin_def
theorem fin_sound {T D N L H B : ℕ} {sg : Bool} {sum : ℝ} (hT : 0 < T) (hD : 0 < D)
  (h : fin T D N L H B sg = true)
  (hlo : (L : ℝ)-B ≤ 281474976710656*sum) (hhi : 281474976710656*sum ≤ (H : ℝ)-B) :
  ⌊√((T : ℝ)/D/(2*Real.pi))⌋₊ = N ∧
  5*((T : ℝ)/D)^(-(3/4 : ℝ)) < (if sg then 1 else -1) *
   (2*sum+(-1)^(N+1)*((T : ℝ)/D/(2*Real.pi))^(-(1/4 : ℝ)) *
    (Real.cos (2*Real.pi*((√((T : ℝ)/D/(2*Real.pi))-N)^2
      - (√((T : ℝ)/D/(2*Real.pi))-N)-1/16))
     / Real.cos (2*Real.pi*(√((T : ℝ)/D/(2*Real.pi))-N)))) := by
 have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
 have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
 rw [fin_def, Bool.and_eq_true, finB_def, finCore_def] at h
 obtain ⟨hT25, h⟩ := h
 simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h hT25
 obtain ⟨hX, hA1, hA2, hA3, hN1, hN2, hsgn, hR11, hR2, hR3, hfinal⟩ := h
 have hXr : |(pX T D : ℝ)-(T : ℝ)/D/(2*π)*((281474976710656 : ℕ) : ℝ)| ≤ 9 := by
  rw [pX_def, Nat.cast_ofNat]
  exact pX_bound hD hT25
 have hMr : (79228162514264337593543950336 : ℝ)
   = ((281474976710656*281474976710656 : ℕ) : ℝ) := by norm_num
 have hSr : (281474976710656 : ℝ) = ((281474976710656 : ℕ) : ℝ) := by norm_num
 have ok' : ∀ u : ℕ, u < 281474976710656*281474976710656 →
   |(fcos u : ℝ)-((281474976710656 : ℕ) : ℝ)*(1+cos (2*π *
    (u/((281474976710656*281474976710656 : ℕ) : ℝ))))| ≤ 14500 := by
  intro u hu
  have h1 := fcos_ok u hu
  rwa [hMr, hSr] at h1
 have hPlt := p_lt hN1 hN2
 have hb1 := cos_args (by decide) ok' hPlt
 rw [← pU1_def] at hb1
 have hb2 := cos_args (by decide) ok' (v2_lt (C15 := 263882790666240) (by decide) (by decide) hPlt.le)
 rw [← pU2_def] at hb2
 have h4 := cond4 hfinal
 simp only [mHi_def, cLo_def, cHi_def, fAbs_def, Nat.blt_eq] at h4
 obtain ⟨hfl, hm, c, rfl, hcl, hch⟩ := point_real (K3 := 1117055350605000)
  (F := 31385508676933403819178947116038332080511777222320172564480) (by decide) (by decide)
  (by simpa using k3_bound) (by decide) (by decide) (div_pos hT' hD') hXr hX hA1 hA2 hA3 hN1 hN2
  hb1 hb2 hsgn hR11 hR2 hR3
 refine ⟨hfl, ?_⟩
 rw [mul_assoc ((-1 : ℝ)^(N+1))]
 exact final_cmp (by decide) hm hcl hch (by simpa using hlo) (by simpa using hhi) h4
end Fin
end NxS

-- Seeds of a batch block.
namespace OMA.Seeds
lemma nat_div_bounds (m q : ℕ) :
  (((m/2^q : ℕ) : ℝ) ≤ (m : ℝ)/2^q) ∧ ((m : ℝ)/2^q < ((m/2^q : ℕ) : ℝ)+1) := by
 have h1 := Nat.div_add_mod m (2^q)
 have h2 := Nat.mod_lt m (Nat.two_pow_pos q)
 have hQ : (0 : ℝ) < 2^q := by positivity
 have h3 : ((2^q*(m/2^q)+m%2^q : ℕ) : ℝ) = (m : ℝ) := by rw [h1]
 push_cast at h3
 have h4 : ((m%2^q : ℕ) : ℝ) < 2^q := by exact_mod_cast h2
 have h5 : (0 : ℝ) ≤ ((m%2^q : ℕ) : ℝ) := Nat.cast_nonneg _
 constructor
 ·
  rw [le_div_iff₀ hQ]; nlinarith
 ·
  rw [div_lt_iff₀ hQ]; nlinarith
lemma exp_I_re (x : ℝ) : (Complex.exp ((x : ℂ)*Complex.I)).re = Real.cos x := by
 rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
  Complex.ofReal_re, Complex.ofReal_im]
 ring
lemma exp_I_im (x : ℝ) : (Complex.exp ((x : ℂ)*Complex.I)).im = Real.sin x := by
 rw [Complex.exp_mul_I, Complex.add_im, Complex.mul_I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
  Complex.ofReal_re, Complex.ofReal_im]
 ring
lemma turn_close {x y E : ℝ} (h : ∃ k : ℤ, |x+k-y| ≤ E) :
  |Real.cos (2*Real.pi*x)-Real.cos (2*Real.pi*y)| ≤ 2*Real.pi*E ∧
  |Real.sin (2*Real.pi*x)-Real.sin (2*Real.pi*y)| ≤ 2*Real.pi*E := by
 obtain ⟨k, hk⟩ := h
 have hpi := Real.pi_pos
 have e : 2*Real.pi*(x+k) = 2*Real.pi*x+k*(2*Real.pi) := by ring
 have hc : Real.cos (2*Real.pi*x) = Real.cos (2*Real.pi*(x+k)) := by
  rw [e, Real.cos_add_int_mul_two_pi]
 have hs : Real.sin (2*Real.pi*x) = Real.sin (2*Real.pi*(x+k)) := by
  rw [e, Real.sin_add_int_mul_two_pi]
 have hd : |2*Real.pi*(x+k)-2*Real.pi*y| ≤ 2*Real.pi*E := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_left hk (by positivity)
 rw [hc, hs]
 exact ⟨(Real.abs_cos_sub_cos_le _ _).trans hd, (Real.abs_sin_sub_sin_le _ _).trans hd⟩
lemma div_bounds (m d : ℕ) (hd : 0 < d) :
  (((m/d : ℕ) : ℝ) ≤ (m : ℝ)/d) ∧ ((m : ℝ)/d < ((m/d : ℕ) : ℝ)+1) := by
 have h1 := Nat.div_add_mod m d
 have h2 := Nat.mod_lt m hd
 have hD : (0 : ℝ) < d := by exact_mod_cast hd
 have h3 : ((d*(m/d)+m%d : ℕ) : ℝ) = (m : ℝ) := by rw [h1]
 push_cast at h3
 have h4 : ((m%d : ℕ) : ℝ) < d := by exact_mod_cast h2
 have h5 : (0 : ℝ) ≤ ((m%d : ℕ) : ℝ) := Nat.cast_nonneg _
 constructor
 ·
  rw [le_div_iff₀ hD]; nlinarith
 ·
  rw [div_lt_iff₀ hD]; nlinarith
lemma tc_bounds {mc logh : ℕ} {tc : ℝ} (htc : tc = (mc : ℝ)/2^logh) (hlo : 2^(7+logh) ≤ mc)
  (hhi : mc ≤ 2^(25+logh)) : 128 ≤ tc ∧ tc ≤ 2^25 := by
 have hL0 : (0 : ℝ) < 2^logh := by positivity
 have h1 : (2 : ℝ)^(7+logh) ≤ (mc : ℝ) := by exact_mod_cast hlo
 have h2 : (mc : ℝ) ≤ 2^(25+logh) := by exact_mod_cast hhi
 rw [pow_add] at h1 h2
 rw [htc, le_div_iff₀ hL0, div_le_iff₀ hL0]
 norm_num at h1
 exact ⟨h1, h2⟩
lemma xy_num {fr : ℕ} {T0 G σ L : ℝ} (hfr : fr ≤ 40) (hT0 : 0 ≤ T0) (hT : T0 ≤ 2^25)
  (hG : |G| ≤ 10*T0+4) (hσ : σ ≤ T0/6) (hL : L ≤ 17/2) :
  1/2+2^fr*(505/2^80+2*Real.pi *
    ((1/2^52+(T0/2^67+5/2^96)/5 + |G| / 2^70)+1/2^52 +
     (σ+(T0/2^70+1/2^56))/2^80+L*(T0/2^70+1/2^56))) ≤ 5 := by
 have hpi := Real.pi_lt_d2
 have hpi0 := Real.pi_pos
 have h1 : T0/2^67 ≤ 2^25/2^67 := div_le_div_of_nonneg_right hT (by positivity)
 have h2 : |G| / 2^70 ≤ (10*2^25+4)/2^70 :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)
 have h3 : T0/2^70 ≤ 2^25/2^70 := div_le_div_of_nonneg_right hT (by positivity)
 have h30 : (0 : ℝ) ≤ T0/2^70 := div_nonneg hT0 (by norm_num)
 have h4 : (σ+(T0/2^70+1/2^56))/2^80 ≤ (2^25/6+(2^25/2^70+1/2^56))/2^80 :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)
 have c56' : (0 : ℝ) < 1/2^56 := by norm_num
 have h50 : (0 : ℝ) ≤ T0/2^70+1/2^56 := by linarith
 have h5 : L*(T0/2^70+1/2^56) ≤ 17/2*(2^25/2^70+1/2^56) :=
  mul_le_mul hL (by linarith) h50 (by norm_num)
 obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (1/2^52+(T0/2^67+5/2^96)/5 + |G| / 2^70)+1/2^52 +
   (σ+(T0/2^70+1/2^56))/2^80+L*(T0/2^70+1/2^56) := ⟨_, rfl⟩
 rw [← hS]
 have hSle : S ≤ 21/2^45 := by
  rw [hS]
  have e : (1/2^52+(2^25/2^67+5/2^96)/5+(10*2^25+4)/2^70)+1/2^52 +
    (2^25/6+(2^25/2^70+1/2^56))/2^80+17/2*(2^25/2^70+1/2^56)
     ≤ (21 : ℝ)/2^45 := by norm_num
  linarith
 have hpS : 2*Real.pi*S ≤ 2*(315/100)*(21/2^45) :=
  (mul_le_mul_of_nonneg_left hSle (by linarith only [hpi0])).trans
   (mul_le_mul_of_nonneg_right (by linarith only [hpi]) (by norm_num))
 have hpow : (2 : ℝ)^fr ≤ 2^40 := pow_le_pow_right₀ (by norm_num) hfr
 have hprod : (2 : ℝ)^fr*(505/2^80+2*Real.pi*S) ≤
   2^40*(505/2^80+2*(315/100)*(21/2^45)) :=
  (mul_le_mul_of_nonneg_left (by linarith only [hpS]) (by positivity)).trans
   (mul_le_mul_of_nonneg_right hpow (by norm_num))
 have hfin : (1 : ℝ)/2+2^40*(505/2^80+2*(315/100)*(21/2^45)) ≤ 5 := by norm_num
 linarith only [hprod, hfin]
lemma w_num {H x : ℝ} (hH0 : 0 ≤ H) (hH : H ≤ 4) (hx : |x| ≤ 11) :
  1/2^72+(1/2^66+1/2^80)*(H/(2*Real.pi)+(H/2^70+1/2^78)) +
   |x| * (H/2^70+1/2^78) ≤ 1/2^64 := by
 have hpi := Real.pi_gt_three
 have h1 : H/(2*Real.pi) ≤ 4/6 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
 have h2 : H/2^70 ≤ 4/2^70 := div_le_div_of_nonneg_right hH (by positivity)
 have h20 : (0 : ℝ) ≤ H/2^70 := div_nonneg hH0 (by positivity)
 have c78 : (0 : ℝ) < 1/2^78 := by norm_num
 have h3 : (1/2^66+1/2^80)*(H/(2*Real.pi)+(H/2^70+1/2^78)) ≤
   (1/2^66+1/2^80)*(4/6+(4/2^70+1/2^78)) :=
  mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
 have h4 : |x| * (H/2^70+1/2^78) ≤ 11*(4/2^70+1/2^78) :=
  mul_le_mul hx (by linarith) (by linarith) (by norm_num)
 have h5 : (1 : ℝ)/2^72+(1/2^66+1/2^80)*(4/6+(4/2^70+1/2^78)) +
   11*(4/2^70+1/2^78) ≤ 1/2^64 := by norm_num
 linarith
lemma ell_le {tc : ℝ} (h1 : 128 ≤ tc) (h2 : tc ≤ 2^25) : Real.log (tc/(2*Real.pi)) ≤ 20 := by
 have hpi := Real.pi_gt_three
 have h3 : tc/(2*Real.pi) ≤ 2^25 := by
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ)^25*1 ≤ 2^25*(2*Real.pi) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith
 have h4 := Real.log_le_log (by positivity) h3
 rw [Real.log_pow] at h4
 have h5 := Real.log_two_lt_d9
 push_cast at h4
 linarith
lemma two_le_ell {E ℓ : ℝ} (hE : |E-ℓ| ≤ 1/2^66) (hE2 : 5/2 ≤ E) : 2 ≤ ℓ := by
 have h1 := (abs_le.mp hE).2
 have h2 : (1 : ℝ)/2^66 ≤ 1/2 := by norm_num
 linarith
lemma log_n_bounds {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 4096) :
  0 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 17/2 := by
 have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
 have hn2 : (n : ℝ) ≤ 2^12 := by
  have : (n : ℝ) ≤ ((4096 : ℕ) : ℝ) := by exact_mod_cast h2
  norm_num at this ⊢; exact this
 have h3 := Real.log_le_log (by linarith) hn2
 rw [Real.log_pow] at h3
 have h4 := Real.log_two_lt_d9
 push_cast at h3
 exact ⟨Real.log_nonneg hn1, by linarith⟩
lemma G_abs {tc ℓ : ℝ} (h1 : 128 ≤ tc) (h2 : 2 ≤ ℓ) (h3 : ℓ ≤ 20) :
  |tc*ℓ/2-tc/2+1/(48*tc)| ≤ 10*tc+4 := by
 have hq : 1/(48*tc) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith
 have hq' : (0 : ℝ) ≤ 1/(48*tc) := by positivity
 have hTl : tc*ℓ ≤ tc*20 := mul_le_mul_of_nonneg_left h3 (by linarith)
 have hTl2 : tc*2 ≤ tc*ℓ := mul_le_mul_of_nonneg_left h2 (by linarith)
 rw [abs_le]
 constructor <;> linarith
lemma tau_abs {tc ℓ L : ℝ} {fsh : ℕ} (h1 : 128 ≤ tc) (h2 : 2 ≤ ℓ) (h3 : ℓ ≤ 20) (hL0 : 0 ≤ L) (hL : L ≤ 17/2)
  (hf : fsh ≤ 2^80) : |ℓ/2-1/(48*tc^2)+(fsh : ℝ)/2^80-L| ≤ 11 := by
 have hf0 : (0 : ℝ) ≤ (fsh : ℝ)/2^80 := by positivity
 have hf1 : (fsh : ℝ)/2^80 ≤ 1 := by
  rw [div_le_one (by positivity)]; exact_mod_cast hf
 have hq : 1/(48*tc^2) ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith
 have hq' : (0 : ℝ) ≤ 1/(48*tc^2) := by positivity
 rw [abs_le]
 constructor <;> linarith
lemma sigma_bounds {tc : ℝ} (h : 0 ≤ tc) : 0 ≤ tc/(2*Real.pi) ∧ tc/(2*Real.pi) ≤ tc/6 := by
 have hpi := Real.pi_gt_three
 exact ⟨by positivity, div_le_div_of_nonneg_left h (by norm_num) (by linarith)⟩
lemma H_bounds {hn logh : ℕ} {H : ℝ} (hH : H = (hn : ℝ)/2^logh) (h : hn ≤ 2^(2+logh)) :
  0 ≤ H ∧ H ≤ 4 := by
 have hL0 : (0 : ℝ) < 2^logh := by positivity
 have h1 : (hn : ℝ) ≤ 2^(2+logh) := by exact_mod_cast h
 rw [pow_add] at h1
 rw [hH]
 refine ⟨by positivity, ?_⟩
 rw [div_le_iff₀ hL0]
 linarith
lemma turn_arg (A T L : ℝ) : 2*Real.pi*(A/(2*Real.pi)-T/(2*Real.pi)*L) = A-T*L := by
 have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
 field_simp
lemma phase_lane (l s1 th0 sh P : ℕ) :
  ∃ k : ℤ, |((((th0+2^P-l*s1/2^sh%2^P)%2^P : ℕ) : ℝ))/2^P+k -
    ((th0 : ℝ)/2^P-(l : ℝ)*s1/2^(sh+P))| ≤ 1/2^P := by
 obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = l*s1/2^sh := ⟨_, rfl⟩
 obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = th0+2^P-Y%2^P := ⟨_, rfl⟩
 rw [← hY, ← hZ]
 have hP : (0 : ℝ) < 2^P := by positivity
 have hS : (0 : ℝ) < 2^sh := by positivity
 have hfp : Y%2^P < 2^P := Nat.mod_lt _ (Nat.two_pow_pos P)
 obtain ⟨a, ha⟩ : ∃ a : ℕ, a = Y/2^P := ⟨_, rfl⟩
 obtain ⟨b, hb'⟩ : ∃ b : ℕ, b = Z/2^P := ⟨_, rfl⟩
 obtain ⟨fy, hfy⟩ : ∃ fy : ℕ, fy = Y%2^P := ⟨_, rfl⟩
 obtain ⟨fz, hfz⟩ : ∃ fz : ℕ, fz = Z%2^P := ⟨_, rfl⟩
 have h1 := Nat.div_add_mod Y (2^P)
 have h2 := Nat.div_add_mod Z (2^P)
 rw [← ha, ← hfy] at h1
 rw [← hb', ← hfz] at h2
 rw [← hfy] at hZ hfp
 rw [← hfz]
 have h1r : ((2^P*a+fy : ℕ) : ℝ) = (Y : ℝ) := by rw [h1]
 have h2r : ((2^P*b+fz : ℕ) : ℝ) = (Z : ℝ) := by rw [h2]
 have hZr : (Z : ℝ) = (th0 : ℝ)+2^P-(fy : ℝ) := by
  rw [hZ, Nat.cast_sub (by omega)]; push_cast; ring
 push_cast at h1r h2r
 have hb := nat_div_bounds (l*s1) sh
 rw [← hY] at hb
 push_cast at hb
 obtain ⟨hb1, hb2⟩ := hb
 refine ⟨(b : ℤ)-(a : ℤ)-1, ?_⟩
 have hval : (fz : ℝ)/2^P+(((b : ℤ)-(a : ℤ)-1 : ℤ) : ℝ) =
   (th0 : ℝ)/2^P-(Y : ℝ)/2^P := by
  push_cast
  field_simp
  linarith
 rw [hval]
 have hd : (l : ℝ)*s1/2^(sh+P) = (l : ℝ)*s1/2^sh/2^P := by
  rw [pow_add, div_div]
 rw [hd, show (th0 : ℝ)/2^P-(Y : ℝ)/2^P-((th0 : ℝ)/2^P-(l : ℝ)*s1/2^sh/2^P)
   = ((l : ℝ)*s1/2^sh-Y)/2^P by ring, abs_div, abs_of_pos hP]
 apply div_le_div_of_nonneg_right _ hP.le
 rw [abs_le]
 constructor <;> linarith
lemma rphase_lane (x g1 sh P : ℕ) :
  ∃ k : ℤ, |(((x*g1/2^sh%2^P : ℕ) : ℝ))/2^P+k-(x : ℝ)*g1/2^(sh+P)|
   ≤ 1/2^P := by
 obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = x*g1/2^sh := ⟨_, rfl⟩
 rw [← hY]
 have hP : (0 : ℝ) < 2^P := by positivity
 obtain ⟨a, ha⟩ : ∃ a : ℕ, a = Y/2^P := ⟨_, rfl⟩
 obtain ⟨fy, hfy⟩ : ∃ fy : ℕ, fy = Y%2^P := ⟨_, rfl⟩
 have h1 := Nat.div_add_mod Y (2^P)
 rw [← ha, ← hfy] at h1
 rw [← hfy]
 have h1r : ((2^P*a+fy : ℕ) : ℝ) = (Y : ℝ) := by rw [h1]
 push_cast at h1r
 have hb := nat_div_bounds (x*g1) sh
 rw [← hY] at hb
 push_cast at hb
 obtain ⟨hb1, hb2⟩ := hb
 refine ⟨(a : ℤ), ?_⟩
 have hval : (fy : ℝ)/2^P+(((a : ℤ)) : ℝ) = (Y : ℝ)/2^P := by
  push_cast
  field_simp
  linarith
 rw [hval]
 have hd : (x : ℝ)*g1/2^(sh+P) = (x : ℝ)*g1/2^sh/2^P := by
  rw [pow_add, div_div]
 rw [hd, show (Y : ℝ)/2^P-(x : ℝ)*g1/2^sh/2^P = (Y-(x : ℝ)*g1/2^sh)/2^P by ring,
  abs_div, abs_of_pos hP]
 apply div_le_div_of_nonneg_right _ hP.le
 rw [abs_le]
 constructor <;> linarith
lemma quot_real {num den p : ℕ} {Q : ℝ} (hden : 0 < den) (hQ : (num : ℝ)/den = Q*2^p) :
  ((num/den : ℕ) : ℝ)/2^p ≤ Q ∧ Q-1/2^p < ((num/den : ℕ) : ℝ)/2^p := by
 have hb := div_bounds num den hden
 rw [hQ] at hb
 have hP : (0 : ℝ) < 2^p := by positivity
 refine ⟨by rw [div_le_iff₀ hP]; exact hb.1, ?_⟩
 rw [lt_div_iff₀ hP, sub_mul, one_div, inv_mul_cancel₀ hP.ne']
 linarith only [hb.2]
lemma shr_real {m s p : ℕ} {Q : ℝ} (hQ : (m : ℝ)/2^s = Q*2^p) :
  ((m>>>s : ℕ) : ℝ)/2^p ≤ Q ∧ Q-1/2^p < ((m>>>s : ℕ) : ℝ)/2^p := by
 rw [Nat.shiftRight_eq_div_pow]
 exact quot_real (Nat.two_pow_pos s) (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hQ)
lemma kln2_real {k ln2 : ℕ} (hk : k ≤ 40) (hln2 : |(ln2 : ℝ)/2^128-Real.log 2| ≤ 1/2^100) :
  |(((k*ln2)>>>32 : ℕ) : ℝ)/2^96-k*Real.log 2| ≤ 4/2^96 := by
 obtain ⟨e, he⟩ : ∃ e : ℝ, e = (ln2 : ℝ)/2^128-Real.log 2 := ⟨_, rfl⟩
 rw [← he] at hln2
 obtain ⟨h1, h2⟩ : (((k*ln2)>>>32 : ℕ) : ℝ)/2^96 ≤ (k : ℝ)*Real.log 2+k*e ∧
   (k : ℝ)*Real.log 2+k*e-(1 : ℝ)/(2 : ℝ)^96 < (((k*ln2)>>>32 : ℕ) : ℝ)/2^96 := by
  exact shr_real (by push_cast; rw [he]; field_simp; ring)
 have hke : |(k : ℝ)*e| ≤ 40*(1/2^100) := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul (by exact_mod_cast hk) hln2 (abs_nonneg _) (by norm_num)
 obtain ⟨h3, h4⟩ := abs_le.mp hke
 rw [abs_le]
 constructor <;> linarith only [h1, h2, h3, h4]
lemma sc_real {m inv2pi logh k p : ℕ} {h : ℝ} (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70)
  (hkp : k+p = 128) (hp : p ≤ 95) (hh : h = (m : ℝ)/2^logh) (hm : h ≤ 2^(95-p)) :
  (m*inv2pi)>>>(k+logh) < 2^96 ∧
  |(((m*inv2pi)>>>(k+logh) : ℕ) : ℝ)/2^p-h/(2*Real.pi)| ≤ h/2^70+1/2^p := by
 obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = (m*inv2pi)>>>(k+logh) := ⟨_, rfl⟩
 rw [← hY]
 obtain ⟨eI, heI⟩ : ∃ eI : ℝ, eI = (inv2pi : ℝ)/2^128-1/(2*Real.pi) := ⟨_, rfl⟩
 rw [← heI] at hI
 have hh0 : 0 ≤ h := by rw [hh]; positivity
 have hpi := Real.pi_gt_three
 have hinv : 1/(2*Real.pi) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hpi])
 have hP : (0 : ℝ) < 2^p := by positivity
 have e128 : (2 : ℝ)^128 = 2^k*2^p := by rw [← pow_add, hkp]
 have hb : (Y : ℝ)/2^p ≤ h/(2*Real.pi)+h*eI ∧
   h/(2*Real.pi)+h*eI-1/2^p < (Y : ℝ)/2^p := by
  rw [hY]
  exact shr_real (by push_cast; rw [hh, heI, e128, pow_add]; field_simp; ring)
 obtain ⟨hb1, hb2⟩ := hb
 have hTe : |h*eI| ≤ h/2^70 := by
  rw [abs_mul, abs_of_nonneg hh0]
  exact (mul_le_mul_of_nonneg_left hI hh0).trans (le_of_eq (by ring))
 obtain ⟨hTe1, hTe2⟩ := abs_le.mp hTe
 constructor
 ·
  have h1 : h/(2*Real.pi) ≤ h*(1/6) := by
   rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hh0
  have h2 : h/2^70 ≤ h*(1/6) := by
   rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hh0
  have h3 : (Y : ℝ) ≤ h*(1/3)*2^p := by
   rw [← div_le_iff₀ hP]; linarith only [hb1, hTe2, h1, h2]
  have h4 : h*(1/3)*2^p ≤ 2^(95-p)*(1/3)*2^p :=
   mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by norm_num)) hP.le
  have h5 : (2 : ℝ)^(95-p)*(1/3)*2^p = 2^95/3 := by
   rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hp]; ring
  have h6 : (Y : ℝ) < ((2^96 : ℕ) : ℝ) := by
   push_cast
   have h7 : (2 : ℝ)^95/3 < 2^96 := by norm_num
   linarith only [h3, h4, h5, h7]
  exact_mod_cast h6
 ·
  rw [abs_le]; constructor <;> linarith only [hb1, hb2, hTe1, hTe2]
section
variable {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)

include Row_def in
lemma Row_at {pw N V : ℕ} {v : ℕ → ℕ} (h : Row pw N V v) (j : ℕ) : fld V pw j = if j < N then v j else 0 :=
 (Row_def pw N V v).mp h j
include Row_def in
lemma Row_mk {pw N V : ℕ} {v : ℕ → ℕ} (h : ∀ j, fld V pw j = if j < N then v j else 0) : Row pw N V v :=
 (Row_def pw N V v).mpr h
include Row_def in
lemma Row_congr {pw N V : ℕ} {v u : ℕ → ℕ} (h : Row pw N V v) (hvu : ∀ j < N, v j = u j) :
  Row pw N V u := by
 refine Row_mk Row_def (fun j => ?_)
 rw [Row_at Row_def h j]
 split_ifs with hj
 ·
  exact hvu j hj
 ·
  rfl
end
section
variable {fld : ℕ → ℕ → ℕ → ℕ}
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)

include fld_def in
lemma fld_lt (x w j : ℕ) : fld x w j < 2^w := by
 rw [fld_def]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
include fld_def in
lemma fld_testBit (x w j i : ℕ) :
  (fld x w j).testBit i = (decide (i < w) && x.testBit (j*w+i)) := by
 simp only [fld_def]
 rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
include fld_def in
lemma fld_zero (x w : ℕ) : fld x w 0 = x%2^w := by
 simp only [fld_def]
 rw [Nat.zero_mul, Nat.shiftRight_zero]
include fld_def in
lemma fld_succ (x w j : ℕ) : fld x w (j+1) = fld (x/2^w) w j := by
 simp only [fld_def]
 rw [show (j+1)*w = w+j*w by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x w]
include fld_def in
lemma row_ext {pw A B : ℕ} (hpw : 0 < pw) (h : ∀ j, fld A pw j = fld B pw j) : A = B := by
 apply Nat.eq_of_testBit_eq
 intro i
 have h1 := fld_testBit fld_def A pw (i/pw) (i%pw)
 have h2 := fld_testBit fld_def B pw (i/pw) (i%pw)
 rw [decide_eq_true (Nat.mod_lt i hpw), Bool.true_and, Nat.div_add_mod' i pw] at h1 h2
 rw [← h1, ← h2, h]
end
section
variable {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)

include fld_def Row_def in
lemma Row_unique {pw N A B : ℕ} {v : ℕ → ℕ} (hpw : 0 < pw) (hA : Row pw N A v) (hB : Row pw N B v) :
  A = B :=
 row_ext fld_def hpw (fun j => by rw [Row_at Row_def hA j, Row_at Row_def hB j])
include fld_def Row_def in
lemma Row_lt {pw N V : ℕ} {v : ℕ → ℕ} (h : Row pw N V v) {j : ℕ} (hj : j < N) : v j < 2^pw := by
 have h1 := Row_at Row_def h j
 rw [if_pos hj] at h1
 rw [← h1]; exact fld_lt fld_def _ _ _
include fld_def Row_def in
lemma Row_truncate {pw : ℕ} (N tab : ℕ) : Row pw N (tab%2^(pw*N)) (fun j => fld tab pw j) := by
 refine Row_mk Row_def (fun j => ?_)
 apply Nat.eq_of_testBit_eq
 intro i
 rw [fld_testBit fld_def, Nat.testBit_mod_two_pow]
 by_cases hi : i < pw
 swap
 ·
  rw [decide_eq_false hi, Bool.false_and]
  split_ifs with hj
  ·
   rw [fld_testBit fld_def, decide_eq_false hi, Bool.false_and]
  ·
   rw [Nat.zero_testBit]
 rw [decide_eq_true hi, Bool.true_and]
 split_ifs with hj
 ·
  have h1 : j*pw+i < pw*N := by
   have h2 : (j+1)*pw ≤ N*pw := Nat.mul_le_mul_right pw (by omega)
   rw [Nat.add_mul, Nat.one_mul] at h2
   rw [Nat.mul_comm pw N]; omega
  rw [decide_eq_true h1, Bool.true_and, fld_testBit fld_def, decide_eq_true hi, Bool.true_and]
 ·
  have h1 : ¬ j*pw+i < pw*N := by
   have h2 : N*pw ≤ j*pw := Nat.mul_le_mul_right pw (by omega)
   rw [Nat.mul_comm pw N]; omega
  rw [decide_eq_false h1, Bool.false_and, Nat.zero_testBit]
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (pw N : ℕ) (v : ℕ → ℕ), pack pw N v = ∑ j ∈ Finset.range N, v j*2^(pw*j))

include pack_def in
lemma pack_succ' (pw N : ℕ) (v : ℕ → ℕ) :
  pack pw (N+1) v = v 0+2^pw*pack pw N (fun j => v (j+1)) := by
 simp only [pack_def]
 rw [Finset.sum_range_succ', Finset.mul_sum, Nat.mul_zero, pow_zero, Nat.mul_one, Nat.add_comm]
 congr 1
 apply Finset.sum_congr rfl
 intro j _
 rw [Nat.mul_add, Nat.mul_one, pow_add]
 ring
include pack_def in
lemma pack_add (pw N : ℕ) (a b : ℕ → ℕ) :
  pack pw N a+pack pw N b = pack pw N (fun j => a j+b j) := by
 simp only [pack_def]
 rw [← Finset.sum_add_distrib]
 exact Finset.sum_congr rfl (fun j _ => by ring)
include pack_def in
lemma pack_mul (pw N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
  pack pw N a*k = pack pw N (fun j => a j*k) := by
 simp only [pack_def]
 rw [Finset.sum_mul]
 exact Finset.sum_congr rfl (fun j _ => by ring)
include pack_def in
lemma pack_congr (pw N : ℕ) {a b : ℕ → ℕ} (h : ∀ j < N, a j = b j) : pack pw N a = pack pw N b := by
 simp only [pack_def]
 exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])
end
section
variable {ones : ℕ → ℕ → ℕ}
 {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (ones_def : ∀ pw N : ℕ, ones pw N = (1<<<(pw*N)-1)/(1<<<pw-1))
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)
 (pack_def : ∀ (pw N : ℕ) (v : ℕ → ℕ), pack pw N v = ∑ j ∈ Finset.range N, v j*2^(pw*j))

include fld_def Row_def pack_def in
lemma row_pack (pw : ℕ) : ∀ (N : ℕ) (v : ℕ → ℕ), (∀ j < N, v j < 2^pw) → Row pw N (pack pw N v) v := by
 intro N
 induction N with
 | zero =>
  intro v _
  refine Row_mk Row_def (fun j => ?_)
  rw [if_neg (Nat.not_lt_zero j)]
  simp only [pack_def, fld_def]
  rw [Finset.sum_range_zero, Nat.zero_shiftRight, Nat.zero_mod]
 | succ N ih =>
  intro v hv
  refine Row_mk Row_def (fun j => ?_)
  rw [pack_succ' pack_def]
  have h0 := hv 0 (Nat.succ_pos N)
  rcases j with _ | j
  ·
   rw [fld_zero fld_def, if_pos (Nat.succ_pos N), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  ·
   rw [fld_succ fld_def, Nat.add_mul_div_left _ _ (Nat.two_pow_pos pw), Nat.div_eq_of_lt h0, Nat.zero_add,
    Row_at Row_def (ih (fun j => v (j+1)) (fun j hj => hv (j+1) (by omega))) j]
   by_cases hj : j < N
   ·
    rw [if_pos hj, if_pos (by omega)]
   ·
    rw [if_neg hj, if_neg (by omega)]
include fld_def Row_def pack_def in
lemma Row_eq_pack {pw N V : ℕ} {v : ℕ → ℕ} (hpw : 0 < pw) (h : Row pw N V v) : V = pack pw N v :=
 Row_unique fld_def Row_def hpw h (row_pack fld_def Row_def pack_def pw N v (fun _ hj => Row_lt fld_def Row_def h hj))
include fld_def Row_def pack_def in
lemma Row_add {pw N A B : ℕ} {a b : ℕ → ℕ} (hpw : 0 < pw) (hA : Row pw N A a) (hB : Row pw N B b)
  (h : ∀ j < N, a j+b j < 2^pw) : Row pw N (A+B) (fun j => a j+b j) := by
 rw [Row_eq_pack fld_def Row_def pack_def hpw hA, Row_eq_pack fld_def Row_def pack_def hpw hB, pack_add pack_def]
 exact row_pack fld_def Row_def pack_def pw N _ h
include fld_def Row_def pack_def in
lemma Row_mulScalar {pw N A : ℕ} {a : ℕ → ℕ} (hpw : 0 < pw) (hA : Row pw N A a) (k : ℕ)
  (h : ∀ j < N, a j*k < 2^pw) : Row pw N (A*k) (fun j => a j*k) := by
 rw [Row_eq_pack fld_def Row_def pack_def hpw hA, pack_mul pack_def]
 exact row_pack fld_def Row_def pack_def pw N _ h
include fld_def Row_def pack_def in
lemma Row_sub {pw N A B : ℕ} {a b : ℕ → ℕ} (hpw : 0 < pw) (hA : Row pw N A a) (hB : Row pw N B b)
  (h : ∀ j < N, b j ≤ a j) : Row pw N (A-B) (fun j => a j-b j) := by
 have hsum : pack pw N (fun j => a j-b j)+pack pw N b = pack pw N a := by
  rw [pack_add pack_def]
  exact pack_congr pack_def pw N (fun j hj => Nat.sub_add_cancel (h j hj))
 rw [Row_eq_pack fld_def Row_def pack_def hpw hA, Row_eq_pack fld_def Row_def pack_def hpw hB, ← hsum, Nat.add_sub_cancel]
 exact row_pack fld_def Row_def pack_def pw N _ (fun j hj => lt_of_le_of_lt (Nat.sub_le _ _) (Row_lt fld_def Row_def hA hj))
include fld_def Row_def pack_def in
lemma Row_select {pw N W BV : ℕ} {w β : ℕ → ℕ} (hpw : 0 < pw) (hW : Row pw N W w)
  (hB : Row pw N BV β) (hβ : ∀ j < N, β j ≤ 1) :
  Row pw N (W&&&(BV*(2^pw-1))) (fun j => β j*w j) := by
 have hM : Row pw N (BV*(2^pw-1)) (fun j => β j*(2^pw-1)) :=
  Row_mulScalar fld_def Row_def pack_def hpw hB _ (fun j hj => by
   have h1 := hβ j hj
   have h2 : β j*(2^pw-1) ≤ 1*(2^pw-1) := Nat.mul_le_mul_right _ h1
   have h3 := Nat.two_pow_pos pw
   omega)
 refine Row_mk Row_def (fun j => ?_)
 have hand : fld (W&&&(BV*(2^pw-1))) pw j = fld W pw j&&&fld (BV*(2^pw-1)) pw j := by
  simp only [fld_def]
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
 rw [hand, Row_at Row_def hW j, Row_at Row_def hM j]
 split_ifs with hj
 ·
  show w j&&&(β j*(2^pw-1)) = β j*w j
  have h1 := hβ j hj
  have hw := Row_lt fld_def Row_def hW hj
  rcases Nat.eq_zero_or_pos (β j) with h0 | h0
  ·
   rw [h0, Nat.zero_mul, Nat.zero_mul, Nat.and_zero]
  ·
   have h1' : β j = 1 := by omega
   rw [h1', Nat.one_mul, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw]
 ·
  rw [Nat.and_zero]
include ones_def pack_def in
lemma ones_eq_pack {pw : ℕ} (hpw : 0 < pw) (N : ℕ) : ones pw N = pack pw N (fun _ => 1) := by
 have h2 : 2 ≤ 2^pw := by
  calc
   2 = 2^1 := by norm_num
   _ ≤ 2^pw := Nat.pow_le_pow_right (by norm_num) hpw
 have h := Nat.geomSum_eq h2 N
 rw [ones_def]
 rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, pow_mul, ← h, pack_def]
 exact Finset.sum_congr rfl (fun j _ => by rw [Nat.one_mul, pow_mul])
include ones_def fld_def Row_def pack_def in
lemma Row_onesRow {pw : ℕ} (hpw : 0 < pw) (N : ℕ) : Row pw N (ones pw N) (fun _ => 1) := by
 rw [ones_eq_pack ones_def pack_def hpw]
 exact row_pack fld_def Row_def pack_def pw N _ (fun _ _ => Nat.one_lt_two_pow (by omega))
include ones_def fld_def Row_def pack_def in
lemma Row_const {pw : ℕ} (hpw : 0 < pw) (N : ℕ) {k : ℕ} (hk : k < 2^pw) :
  Row pw N (ones pw N*k) (fun _ => k) :=
 Row_congr Row_def (Row_mulScalar fld_def Row_def pack_def hpw (Row_onesRow ones_def fld_def Row_def pack_def hpw N) k (fun _ _ => by rw [Nat.one_mul]; exact hk))
  (fun _ _ => Nat.one_mul k)
include ones_def fld_def Row_def pack_def in
lemma Row_shrMask {pw N A : ℕ} {a : ℕ → ℕ} (hpw : 0 < pw) (hA : Row pw N A a) (s m : ℕ)
  (h : m+s ≤ pw) :
  Row pw N ((A>>>s)&&&(ones pw N*(2^m-1))) (fun j => (a j/2^s)%2^m) := by
 have hmask : Row pw N (ones pw N*(2^m-1)) (fun _ => 2^m-1) :=
  Row_const ones_def fld_def Row_def pack_def hpw N (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)
   (Nat.pow_le_pow_right (by norm_num) (by omega)))
 refine Row_mk Row_def (fun j => ?_)
 apply Nat.eq_of_testBit_eq
 intro i
 rw [fld_testBit fld_def, Nat.testBit_and, Nat.testBit_shiftRight]
 by_cases hi : i < pw
 swap
 ·
  rw [decide_eq_false hi, Bool.false_and]
  split_ifs with hj
  ·
   rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega), Bool.false_and]
  ·
   rw [Nat.zero_testBit]
 have hm := fld_testBit fld_def (ones pw N*(2^m-1)) pw j i
 rw [decide_eq_true hi, Bool.true_and, Row_at Row_def hmask j] at hm
 rw [decide_eq_true hi, Bool.true_and, ← hm]
 split_ifs with hj
 ·
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases him : i < m
  ·
   have ha := fld_testBit fld_def A pw j (i+s)
   rw [decide_eq_true (by omega : i+s < pw), Bool.true_and, Row_at Row_def hA j, if_pos hj] at ha
   rw [decide_eq_true him, Bool.and_true, Bool.true_and, ha,
    show s+(j*pw+i) = j*pw+(i+s) by omega]
  ·
   rw [decide_eq_false him, Bool.and_false, Bool.false_and]
 ·
  rw [Nat.zero_testBit, Bool.and_false]
include ones_def fld_def Row_def pack_def in
lemma Row_bit {pw N F : ℕ} {f : ℕ → ℕ} (hpw : 0 < pw) (hF : Row pw N F f) (k : ℕ) (hk : k < pw) :
  Row pw N ((F>>>k)&&&ones pw N) (fun j => (f j/2^k)%2) := by
 have h := Row_shrMask ones_def fld_def Row_def pack_def hpw hF k 1 (by omega)
 rw [show (2 : ℕ)^1-1 = 1 from rfl, Nat.mul_one, pow_one] at h
 exact h
include ones_def fld_def Row_def pack_def in
lemma Row_mask {pw N A : ℕ} {a : ℕ → ℕ} (hpw : 0 < pw) (hA : Row pw N A a) (m : ℕ) (h : m ≤ pw) :
  Row pw N (A&&&(ones pw N*(2^m-1))) (fun j => a j%2^m) := by
 have h1 := Row_shrMask ones_def fld_def Row_def pack_def hpw hA 0 m (by omega)
 rw [Nat.shiftRight_zero] at h1
 exact Row_congr Row_def h1 (fun j _ => by rw [pow_zero, Nat.div_one])
include ones_def fld_def Row_def pack_def in
lemma phG_row {N LV th1 g1 : ℕ} {l : ℕ → ℕ} (hL : Row 192 N LV l) (hth1 : th1 < 2^96)
  (hle : ∀ j < N, l j ≤ th1) (hg1 : g1 < 2^96) :
  Row 192 N ((((ones 192 N*th1-LV)*g1)>>>86)&&&(ones 192 N*(2^72-1)))
   (fun j => (th1-l j)*g1/2^86%2^72) := by
 have hpw : 0 < 192 := by norm_num
 have h1 : Row 192 N (ones 192 N*th1) (fun _ => th1) :=
  Row_const ones_def fld_def Row_def pack_def hpw N (lt_trans hth1 (by norm_num))
 have h2 := Row_sub fld_def Row_def pack_def hpw h1 hL hle
 have h3 : Row 192 N ((ones 192 N*th1-LV)*g1) (fun j => (th1-l j)*g1) :=
  Row_mulScalar fld_def Row_def pack_def hpw h2 g1 (fun j _ => by
   have h := Nat.mul_lt_mul'' (lt_of_le_of_lt (Nat.sub_le th1 (l j)) hth1) hg1
   rw [← pow_add] at h; exact h)
 exact Row_shrMask ones_def fld_def Row_def pack_def hpw h3 86 72 (by norm_num)
include ones_def fld_def Row_def pack_def in
lemma phF_row {N LV s1 th0 : ℕ} {l : ℕ → ℕ} (hL : Row 192 N LV l) (hl : ∀ j < N, l j < 2^96)
  (hs1 : s1 < 2^96) (hth0 : th0 < 2^52) :
  Row 192 N (((ones 192 N*(th0+2^52))-(((LV*s1)>>>84)&&&(ones 192 N*(2^52-1)))) &&&
    (ones 192 N*(2^52-1)))
   (fun j => (th0+2^52-l j*s1/2^84%2^52)%2^52) := by
 have hpw : 0 < 192 := by norm_num
 have h1 : Row 192 N (LV*s1) (fun j => l j*s1) :=
  Row_mulScalar fld_def Row_def pack_def hpw hL s1 (fun j hj => by
   have h := Nat.mul_lt_mul'' (hl j hj) hs1
   rw [← pow_add] at h; exact h)
 have h2 := Row_shrMask ones_def fld_def Row_def pack_def hpw h1 84 52 (by norm_num)
 have h3 : Row 192 N (ones 192 N*(th0+2^52)) (fun _ => th0+2^52) :=
  Row_const ones_def fld_def Row_def pack_def hpw N (by
   have h : (2 : ℕ)^52+2^52 < 2^192 := by norm_num
   omega)
 have h4 := Row_sub fld_def Row_def pack_def hpw h3 h2 (fun j _ => by
  have h := Nat.mod_lt (l j*s1/2^84) (Nat.two_pow_pos 52)
  omega)
 exact Row_mask ones_def fld_def Row_def pack_def hpw h4 52 (by norm_num)
end
section
variable {lane : ℕ → ℕ → ℕ}
 {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 (lane_def : ∀ v i : ℕ, lane v i = (v>>>(192*i))&&&(1<<<192-1))
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)

include lane_def fld_def in
lemma lane_eq_fld (v i : ℕ) : lane v i = fld v 192 i := by
 rw [lane_def, fld_def]
 rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
include lane_def fld_def in
lemma table_lanes {tab N : ℕ}
  (htab : ∀ n, 1 ≤ n → n ≤ N →
   |((lane tab (n-1)%2^96 : ℕ) : ℝ)/2^80-Real.log (n : ℝ)| ≤ 1/2^80 ∧
   |((lane tab (n-1)/2^96 : ℕ) : ℝ)/2^80-1 / √(n : ℝ)| ≤ 1/2^80) :
  ∀ j < N,
   (lane tab j%2^96 < 2^96 ∧
    |((lane tab j%2^96 : ℕ) : ℝ)/2^80-Real.log ((j+1 : ℕ) : ℝ)| ≤ 1/2^80) ∧
   (lane tab j/2^96 < 2^96 ∧
    |((lane tab j/2^96 : ℕ) : ℝ)/2^80-1 / √((j+1 : ℕ) : ℝ)| ≤ 1/2^80) := by
 intro j hj
 have h := htab (j+1) (by omega) (by omega)
 rw [Nat.add_sub_cancel] at h
 refine ⟨⟨Nat.mod_lt _ (Nat.two_pow_pos 96), h.1⟩, ⟨?_, h.2⟩⟩
 rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 96), ← pow_add, lane_eq_fld lane_def fld_def]
 exact fld_lt fld_def _ _ _
include lane_def fld_def Row_def in
lemma Row_lane_eq {N V : ℕ} {v : ℕ → ℕ} (h : Row 192 N V v) {i : ℕ} (hi : i < N) : lane V i = v i := by
 rw [lane_eq_fld lane_def fld_def, Row_at Row_def h i, if_pos hi]
end
section
variable {ones : ℕ → ℕ → ℕ}
 {cD : ℕ → ℕ → ℕ → ℕ}
 {cS : ℕ → ℕ → ℕ → ℕ}
 {rstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ}
 {rotN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ → ℕ × ℕ}
 {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 {sstepC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {sstepS : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {StepOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
 {srotN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ}
 {sg : ℕ → ℕ → ℝ}
 {zc : ℕ → ℕ × ℕ → ℂ}
 {CV : ℕ → ℕ → ℕ → ℝ → Prop}
 (ones_def : ∀ pw N : ℕ, ones pw N = (1<<<(pw*N)-1)/(1<<<pw-1))
 (rstep_def : ∀ (q on lmask twoB full dq sq f k : ℕ) (st : ℕ × ℕ), rstep q on lmask twoB full dq sq f k st = (st.1+((f>>>k)&&&on)*(2*(dq+sq))-((((st.1*dq+st.2*sq)>>>q)&&&lmask)&&&(((f>>>k)&&&on)*full)), st.2+((((st.1*sq+(twoB-st.2)*dq)>>>q)&&&lmask)&&&(((f>>>k)&&&on)*full))-((f>>>k)&&&on)*(2*(dq+sq))))
 (rotN_zero : ∀ (q on lmask twoB full ds cw P f : ℕ) (st : ℕ × ℕ), rotN q on lmask twoB full ds cw P f st 0 = st)
 (rotN_succ : ∀ (q on lmask twoB full ds cw P f : ℕ) (st : ℕ × ℕ) (k : ℕ), rotN q on lmask twoB full ds cw P f st (k+1) = rstep q on lmask twoB full (cD ds cw (P-k)) (cS ds cw (P-k)) f k (rotN q on lmask twoB full ds cw P f st k))
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)
 (pack_def : ∀ (pw N : ℕ) (v : ℕ → ℕ), pack pw N v = ∑ j ∈ Finset.range N, v j*2^(pw*j))
 (sstepC_def : ∀ q dq sq β c s : ℕ, sstepC q dq sq β c s = c+β*(2*(dq+sq))-β*((c*dq+s*sq)/2^q))
 (sstepS_def : ∀ q dq sq β c s : ℕ, sstepS q dq sq β c s = s+β*((c*sq+(2^(q+2)-s)*dq)/2^q)-β*(2*(dq+sq)))
 (StepOK_def : ∀ q dq sq β c s : ℕ, StepOK q dq sq β c s ↔ (c ≤ 2^(q+2) ∧ s ≤ 2^(q+2) ∧ β*((c*dq+s*sq)/2^q) ≤ c+β*(2*(dq+sq)) ∧ β*(2*(dq+sq)) ≤ s+β*((c*sq+(2^(q+2)-s)*dq)/2^q)))
 (srotN_zero : ∀ q ds cw P f c0 s0 : ℕ, srotN q ds cw P f c0 s0 0 = (c0, s0))
 (srotN_succ : ∀ q ds cw P f c0 s0 k : ℕ, srotN q ds cw P f c0 s0 (k+1) = (sstepC q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2) (srotN q ds cw P f c0 s0 k).1 (srotN q ds cw P f c0 s0 k).2, sstepS q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2) (srotN q ds cw P f c0 s0 k).1 (srotN q ds cw P f c0 s0 k).2))
 (sg_def : ∀ q c : ℕ, sg q c = ((c : ℝ)-2^(q+1))/2^q)
 (zc_def : ∀ (q : ℕ) (p : ℕ × ℕ), zc q p = (⟨sg q p.1, sg q p.2⟩ : ℂ))
 (CV_def : ∀ (q dq sq : ℕ) (α : ℝ), CV q dq sq α ↔ (|(dq : ℝ)-2^q*(1-Real.cos α)| ≤ 1 ∧ |(sq : ℝ)-2^q*Real.sin α| ≤ 1 ∧ dq ≤ 2^(q+1) ∧ sq ≤ 2^q))

include ones_def rstep_def fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def in
lemma rstep_row {pw N q dq sq F k : ℕ} {st : ℕ × ℕ} {f c s : ℕ → ℕ} (hpw : 2*q+5 ≤ pw) (hk : k < pw)
  (hF : Row pw N F f) (hC : Row pw N st.1 c) (hS : Row pw N st.2 s)
  (hdq : dq ≤ 2^(q+1)) (hsq : sq ≤ 2^q)
  (hok : ∀ j < N, StepOK q dq sq (f j/2^k%2) (c j) (s j)) :
  Row pw N (rstep q (ones pw N) (ones pw N*(2^(pw-q)-1)) (ones pw N*2^(q+2))
    (2^pw-1) dq sq F k st).1
   (fun j => sstepC q dq sq (f j/2^k%2) (c j) (s j)) ∧
  Row pw N (rstep q (ones pw N) (ones pw N*(2^(pw-q)-1)) (ones pw N*2^(q+2))
    (2^pw-1) dq sq F k st).2
   (fun j => sstepS q dq sq (f j/2^k%2) (c j) (s j)) := by
 obtain ⟨C, S⟩ := st
 rw [rstep_def]
 simp only [sstepC_def, sstepS_def]
 have hok' := fun j hj => (StepOK_def _ _ _ _ _ _).mp (hok j hj)
 have hpw0 : 0 < pw := by omega
 obtain ⟨Qn, hQn⟩ : ∃ Qn, Qn = 2^q := ⟨_, rfl⟩
 have hQpos : 0 < Qn := hQn ▸ Nat.two_pow_pos q
 have e1 : 2^(q+1) = 2*Qn := by rw [pow_succ, hQn]; ring
 have e2 : 2^(q+2) = 4*Qn := by rw [pow_add, hQn]; ring
 have hbig : 32*(Qn*Qn) ≤ 2^pw := by
  have h1 : 2^(2*q+5) ≤ 2^pw := Nat.pow_le_pow_right (by norm_num) hpw
  have h2 : 2^(2*q+5) = 32*(Qn*Qn) := by
   rw [pow_add, show 2*q = q+q by ring, pow_add, hQn]; ring
  rw [h2] at h1; exact h1
 have hQQ : Qn ≤ Qn*Qn := Nat.le_mul_self Qn
 have e8 : 4*Qn*(2*Qn) = 8*(Qn*Qn) := by ring
 have e4 : 4*Qn*Qn = 4*(Qn*Qn) := by ring
 rw [e1] at hdq
 rw [← hQn] at hsq
 have hcb : ∀ j < N, c j ≤ 4*Qn := fun j hj => e2 ▸ (hok' j hj).1
 have hsb : ∀ j < N, s j ≤ 4*Qn := fun j hj => e2 ▸ (hok' j hj).2.1
 have hBV := Row_bit ones_def fld_def Row_def pack_def hpw0 hF k hk
 have hβ : ∀ j < N, f j/2^k%2 ≤ 1 := fun j _ => by omega
 have hkb : Row pw N (((F>>>k)&&&ones pw N)*(2*(dq+sq)))
   (fun j => f j/2^k%2*(2*(dq+sq))) :=
  Row_mulScalar fld_def Row_def pack_def hpw0 hBV _ (fun j hj => by
   have h1 : f j/2^k%2*(2*(dq+sq)) ≤ 1*(2*(dq+sq)) :=
    Nat.mul_le_mul_right _ (hβ j hj)
   omega)
 have hmul : ∀ {a b A B : ℕ}, a ≤ A → b ≤ B → a*b ≤ A*B := fun h1 h2 => Nat.mul_le_mul h1 h2
 have hCd : Row pw N (C*dq) (fun j => c j*dq) :=
  Row_mulScalar fld_def Row_def pack_def hpw0 hC dq (fun j hj => by
   have h1 := hmul (hcb j hj) hdq
   omega)
 have hSs : Row pw N (S*sq) (fun j => s j*sq) :=
  Row_mulScalar fld_def Row_def pack_def hpw0 hS sq (fun j hj => by
   have h1 := hmul (hsb j hj) hsq
   omega)
 have hCs : Row pw N (C*sq) (fun j => c j*sq) :=
  Row_mulScalar fld_def Row_def pack_def hpw0 hC sq (fun j hj => by
   have h1 := hmul (hcb j hj) hsq
   omega)
 have h2B : Row pw N (ones pw N*2^(q+2)) (fun _ => 2^(q+2)) :=
  Row_const ones_def fld_def Row_def pack_def hpw0 N (by rw [e2]; omega)
 have hNs : Row pw N (ones pw N*2^(q+2)-S) (fun j => 2^(q+2)-s j) :=
  Row_sub fld_def Row_def pack_def hpw0 h2B hS (fun j hj => (hok' j hj).2.1)
 have hNd : Row pw N ((ones pw N*2^(q+2)-S)*dq) (fun j => (2^(q+2)-s j)*dq) :=
  Row_mulScalar fld_def Row_def pack_def hpw0 hNs dq (fun j _ => by
   have h1 : 2^(q+2)-s j ≤ 4*Qn := by rw [e2]; omega
   have h3 := hmul h1 hdq
   omega)
 have hsum1 : Row pw N (C*dq+S*sq) (fun j => c j*dq+s j*sq) :=
  Row_add fld_def Row_def pack_def hpw0 hCd hSs (fun j hj => by
   have h1 := hmul (hcb j hj) hdq
   have h3 := hmul (hsb j hj) hsq
   omega)
 have hsum2 : Row pw N (C*sq+(ones pw N*2^(q+2)-S)*dq)
   (fun j => c j*sq+(2^(q+2)-s j)*dq) :=
  Row_add fld_def Row_def pack_def hpw0 hCs hNd (fun j hj => by
   have h1 := hmul (hcb j hj) hsq
   have h5 : 2^(q+2)-s j ≤ 4*Qn := by rw [e2]; omega
   have h3 := hmul h5 hdq
   omega)
 have hdivlt : ∀ x : ℕ, x < 2^pw → x/2^q%2^(pw-q) = x/2^q := by
  intro x hx
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← pow_add, Nat.sub_add_cancel (by omega)]
  exact hx
 have hw1 : Row pw N (((C*dq+S*sq)>>>q)&&&(ones pw N*(2^(pw-q)-1)))
   (fun j => (c j*dq+s j*sq)/2^q) :=
  Row_congr Row_def (Row_shrMask ones_def fld_def Row_def pack_def hpw0 hsum1 q (pw-q) (by omega)) (fun j hj => hdivlt _ (Row_lt fld_def Row_def hsum1 hj))
 have hw2 : Row pw N (((C*sq+(ones pw N*2^(q+2)-S)*dq)>>>q) &&&
   (ones pw N*(2^(pw-q)-1))) (fun j => (c j*sq+(2^(q+2)-s j)*dq)/2^q) :=
  Row_congr Row_def (Row_shrMask ones_def fld_def Row_def pack_def hpw0 hsum2 q (pw-q) (by omega)) (fun j hj => hdivlt _ (Row_lt fld_def Row_def hsum2 hj))
 have hsel1 := Row_select fld_def Row_def pack_def hpw0 hw1 hBV hβ
 have hsel2 := Row_select fld_def Row_def pack_def hpw0 hw2 hBV hβ
 constructor
 ·
  have hadd : Row pw N (C+((F>>>k)&&&ones pw N)*(2*(dq+sq)))
    (fun j => c j+f j/2^k%2*(2*(dq+sq))) :=
   Row_add fld_def Row_def pack_def hpw0 hC hkb (fun j hj => by
    have h1 : f j/2^k%2*(2*(dq+sq)) ≤ 1*(2*(dq+sq)) :=
     Nat.mul_le_mul_right _ (hβ j hj)
    have h2 := hcb j hj
    omega)
  exact Row_sub fld_def Row_def pack_def hpw0 hadd hsel1 (fun j hj => (hok' j hj).2.2.1)
 ·
  have hadd : Row pw N (S+((((C*sq+(ones pw N*2^(q+2)-S)*dq)>>>q) &&&
     (ones pw N*(2^(pw-q)-1)))&&&(((F>>>k)&&&ones pw N)*(2^pw-1))))
    (fun j => s j+f j/2^k%2*((c j*sq+(2^(q+2)-s j)*dq)/2^q)) :=
   Row_add fld_def Row_def pack_def hpw0 hS hsel2 (fun j hj => by
    have h1 : f j/2^k%2*((c j*sq+(2^(q+2)-s j)*dq)/2^q) ≤
      1*((c j*sq+(2^(q+2)-s j)*dq)/2^q) := Nat.mul_le_mul_right _ (hβ j hj)
    have h2 : (c j*sq+(2^(q+2)-s j)*dq)/2^q ≤ 12*Qn := by
     rw [← hQn]
     apply Nat.div_le_of_le_mul
     have h3 := hmul (hcb j hj) hsq
     have h5 : 2^(q+2)-s j ≤ 4*Qn := by rw [e2]; omega
     have h6 := hmul h5 hdq
     have h9 : Qn*(12*Qn) = 12*(Qn*Qn) := by ring
     omega
    have h4 := hsb j hj
    omega)
  exact Row_sub fld_def Row_def pack_def hpw0 hadd hkb (fun j hj => (hok' j hj).2.2.2)
include ones_def rstep_def rotN_zero rotN_succ fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ in
lemma rotN_row {pw N q ds cw P F C0 S0 : ℕ} {f c0 s0 : ℕ → ℕ} (hpw : 2*q+5 ≤ pw) (hP : P ≤ pw)
  (hF : Row pw N F f) (hC : Row pw N C0 c0) (hS : Row pw N S0 s0)
  (hds : ∀ b, 1 ≤ b → b ≤ P → cD ds cw b ≤ 2^(q+1) ∧ cS ds cw b ≤ 2^q) :
  ∀ m, m ≤ P →
   (∀ k < m, ∀ j < N, StepOK q (cD ds cw (P-k)) (cS ds cw (P-k)) (f j/2^k%2)
    (srotN q ds cw P (f j) (c0 j) (s0 j) k).1 (srotN q ds cw P (f j) (c0 j) (s0 j) k).2) →
   Row pw N (rotN q (ones pw N) (ones pw N*(2^(pw-q)-1)) (ones pw N*2^(q+2))
     (2^pw-1) ds cw P F (C0, S0) m).1
    (fun j => (srotN q ds cw P (f j) (c0 j) (s0 j) m).1) ∧
   Row pw N (rotN q (ones pw N) (ones pw N*(2^(pw-q)-1)) (ones pw N*2^(q+2))
     (2^pw-1) ds cw P F (C0, S0) m).2
    (fun j => (srotN q ds cw P (f j) (c0 j) (s0 j) m).2) := by
 intro m
 induction m with
 | zero =>
  intro _ _
  rw [rotN_zero]
  simp only [srotN_zero]
  exact ⟨hC, hS⟩
 | succ m ih =>
  intro hm hok
  obtain ⟨ihc, ihs⟩ := ih (by omega) (fun k hk j hj => hok k (by omega) j hj)
  have hcs := hds (P-m) (by omega) (by omega)
  rw [rotN_succ]
  simp only [srotN_succ]
  exact rstep_row ones_def rstep_def fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def hpw (by omega) hF ihc ihs hcs.1 hcs.2 (fun j hj => hok m (Nat.lt_succ_self m) j hj)
include sstepC_def sstepS_def StepOK_def sg_def zc_def CV_def in
lemma sstep_real {q dq sq c s : ℕ} {α : ℝ} (hq : 4 ≤ q) (hcv : CV q dq sq α)
  (hz : ‖zc q (c, s)‖ ≤ 5/4) (β : ℕ) (hβ : β ≤ 1) :
  StepOK q dq sq β c s ∧
  ‖zc q (sstepC q dq sq β c s, sstepS q dq sq β c s) -
    zc q (c, s)*Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I)‖ ≤ 7/2^q := by
 obtain ⟨hd, hs, hdn, hsn⟩ := (CV_def q dq sq α).mp hcv
 have hQ : (0 : ℝ) < 2^q := by positivity
 have hQ16 : (16 : ℝ) ≤ 2^q := by
  have h1 : (2 : ℝ)^4 ≤ 2^q := pow_le_pow_right₀ (by norm_num) hq
  norm_num at h1; exact h1
 have e1 : (2 : ℝ)^(q+1) = 2*2^q := by rw [pow_succ]; ring
 have e2 : (2 : ℝ)^(q+2) = 4*2^q := by rw [pow_add]; ring
 obtain ⟨Qr, hQr⟩ : ∃ Qr : ℝ, Qr = 2^q := ⟨_, rfl⟩
 rw [← hQr] at hQ hQ16 hd hs e1 e2
 obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sg q c := ⟨_, rfl⟩
 obtain ⟨v, hv⟩ : ∃ v : ℝ, v = sg q s := ⟨_, rfl⟩
 have hzuv : zc q (c, s) = ⟨u, v⟩ := by rw [hu, hv, zc_def]
 have hcr : (c : ℝ) = Qr*(u+2) := by
  rw [hu, sg_def, e1, ← hQr]; field_simp; ring
 have hsr : (s : ℝ) = Qr*(v+2) := by
  rw [hv, sg_def, e1, ← hQr]; field_simp; ring
 have hua : |u| ≤ 5/4 := by
  have h1 := Complex.abs_re_le_norm (zc q (c, s))
  rw [hzuv] at h1 hz
  exact h1.trans hz
 have hva : |v| ≤ 5/4 := by
  have h1 := Complex.abs_im_le_norm (zc q (c, s))
  rw [hzuv] at h1 hz
  exact h1.trans hz
 obtain ⟨hu1, hu2⟩ := abs_le.mp hua
 obtain ⟨hv1, hv2⟩ := abs_le.mp hva
 have h4 : ∀ (x : ℕ) (w : ℝ), (x : ℝ) = Qr*(w+2) → w ≤ 5/4 → x ≤ 2^(q+2) := by
  intro x w hx hw
  have h1 : (x : ℝ) ≤ ((2^(q+2) : ℕ) : ℝ) := by
   push_cast; rw [e2, hx]
   linarith only [mul_le_mul_of_nonneg_left (by linarith only [hw] : w+2 ≤ 4) hQ.le]
  exact_mod_cast h1
 have hc4 := h4 c u hcr hu2
 have hs4 := h4 s v hsr hv2
 rcases Nat.eq_zero_or_pos β with hβ0 | hβ0
 ·
  subst hβ0
  refine ⟨(StepOK_def _ _ _ _ _ _).mpr ⟨hc4, hs4, by simp, by simp⟩, ?_⟩
  have h1 : sstepC q dq sq 0 c s = c := by simp [sstepC_def]
  have h2 : sstepS q dq sq 0 c s = s := by simp [sstepS_def]
  rw [h1, h2]
  simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, sub_self,
   norm_zero]
  positivity
 have hβ1 : β = 1 := by omega
 subst hβ1
 obtain ⟨w1, hw1⟩ : ∃ w1 : ℕ, w1 = (c*dq+s*sq)/2^q := ⟨_, rfl⟩
 obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ, w2 = (c*sq+(2^(q+2)-s)*dq)/2^q := ⟨_, rfl⟩
 have hb1 := nat_div_bounds (c*dq+s*sq) q
 have hb2 := nat_div_bounds (c*sq+(2^(q+2)-s)*dq) q
 rw [← hw1] at hb1
 rw [← hw2] at hb2
 push_cast [Nat.cast_sub hs4] at hb1 hb2
 rw [← hQr] at hb1 hb2
 rw [e2] at hb2
 have hq1 : ((c : ℝ)*dq+s*sq)/Qr = u*dq+v*sq+2*(dq+sq) := by
  rw [hcr, hsr]; field_simp; ring
 have hq2 : ((c : ℝ)*sq+(4*Qr-s)*dq)/Qr = u*sq-v*dq+2*(dq+sq) := by
  rw [hcr, hsr]; field_simp; ring
 rw [hq1] at hb1
 rw [hq2] at hb2
 obtain ⟨hb1a, hb1b⟩ := hb1
 obtain ⟨hb2a, hb2b⟩ := hb2
 obtain ⟨ed, hed⟩ : ∃ ed : ℝ, ed = (dq : ℝ)-Qr*(1-Real.cos α) := ⟨_, rfl⟩
 obtain ⟨es, hes⟩ : ∃ es : ℝ, es = (sq : ℝ)-Qr*Real.sin α := ⟨_, rfl⟩
 rw [← hed] at hd
 rw [← hes] at hs
 obtain ⟨hd1, hd2⟩ := abs_le.mp hd
 obtain ⟨hs1, hs2⟩ := abs_le.mp hs
 have hdq : (dq : ℝ) = Qr*(1-Real.cos α)+ed := by rw [hed]; ring
 have hsq : (sq : ℝ) = Qr*Real.sin α+es := by rw [hes]; ring
 obtain ⟨U, hU⟩ : ∃ U : ℝ, U = u*Real.cos α-v*Real.sin α := ⟨_, rfl⟩
 obtain ⟨V, hV⟩ : ∃ V : ℝ, V = v*Real.cos α+u*Real.sin α := ⟨_, rfl⟩
 have hrot : zc q (c, s)*Complex.exp ((((1 : ℕ) : ℝ)*α : ℝ)*Complex.I) = ⟨U, V⟩ := by
  rw [hzuv, Nat.cast_one, one_mul]
  apply Complex.ext
  ·
   rw [Complex.mul_re, exp_I_re, exp_I_im, hU]
  ·
   rw [Complex.mul_im, exp_I_re, exp_I_im, hV]; ring
 have hUV : ‖(⟨U, V⟩ : ℂ)‖ ≤ 5/4 := by
  rw [← hrot, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz
 have hUa := (Complex.abs_re_le_norm (⟨U, V⟩ : ℂ)).trans hUV
 have hVa := (Complex.abs_im_le_norm (⟨U, V⟩ : ℂ)).trans hUV
 obtain ⟨hU1, hU2⟩ := abs_le.mp hUa
 obtain ⟨hV1, hV2⟩ := abs_le.mp hVa
 simp only at hU1 hU2 hV1 hV2
 have pm : ∀ a b : ℝ, |a| ≤ 5/4 → |b| ≤ 1 → -(5/4) ≤ a*b ∧ a*b ≤ 5/4 := fun a b ha hb =>
  abs_le.mp ((abs_mul a b).le.trans ((mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)))
 obtain ⟨p1a, p1b⟩ := pm u ed hua hd
 obtain ⟨p2a, p2b⟩ := pm v es hva hs
 obtain ⟨p3a, p3b⟩ := pm u es hua hs
 obtain ⟨p4a, p4b⟩ := pm v ed hva hd
 have k1 : u*dq+v*sq = Qr*(u-U)+(u*ed+v*es) := by rw [hdq, hsq, hU]; ring
 have k2 : u*sq-v*dq = Qr*(V-v)+(u*es-v*ed) := by rw [hdq, hsq, hV]; ring
 rw [k1] at hb1a hb1b
 rw [k2] at hb2a hb2b
 have hQU : Qr*(3/4) ≤ Qr*(U+2) := mul_le_mul_of_nonneg_left (by linarith only [hU1]) hQ.le
 have hQV : Qr*(3/4) ≤ Qr*(V+2) := mul_le_mul_of_nonneg_left (by linarith only [hV1]) hQ.le
 have hok3 : w1 ≤ c+2*(dq+sq) := by
  have h1 : (w1 : ℝ) ≤ ((c+2*(dq+sq) : ℕ) : ℝ) := by
   push_cast; rw [hcr]; linarith only [hb1a, hQU, p1b, p2b, hQ16]
  exact_mod_cast h1
 have hok4 : 2*(dq+sq) ≤ s+w2 := by
  have h1 : ((2*(dq+sq) : ℕ) : ℝ) ≤ ((s+w2 : ℕ) : ℝ) := by
   push_cast; rw [hsr]; linarith only [hb2b, hQV, p3a, p4b, hQ16]
  exact_mod_cast h1
 refine ⟨(StepOK_def _ _ _ _ _ _).mpr ⟨hc4, hs4, by rw [Nat.one_mul, Nat.one_mul, ← hw1]; exact hok3,
  by rw [Nat.one_mul, Nat.one_mul, ← hw2]; exact hok4⟩, ?_⟩
 have hc' : sstepC q dq sq 1 c s = c+2*(dq+sq)-w1 := by
  rw [sstepC_def, Nat.one_mul, Nat.one_mul, ← hw1]
 have hs' : sstepS q dq sq 1 c s = s+w2-2*(dq+sq) := by
  rw [sstepS_def, Nat.one_mul, Nat.one_mul, ← hw2]
 have hu' : sg q (sstepC q dq sq 1 c s) = u-((w1 : ℝ)-2*(dq+sq))/Qr := by
  rw [hc', sg_def, Nat.cast_sub hok3, e1, ← hQr]
  push_cast
  rw [hcr]; field_simp; ring
 have hv' : sg q (sstepS q dq sq 1 c s) = v+((w2 : ℝ)-2*(dq+sq))/Qr := by
  rw [hs', sg_def, Nat.cast_sub hok4, e1, ← hQr]
  push_cast
  rw [hsr]; field_simp; ring
 rw [hrot]
 have hdiff : zc q (sstepC q dq sq 1 c s, sstepS q dq sq 1 c s)-(⟨U, V⟩ : ℂ) =
   ⟨u-((w1 : ℝ)-2*(dq+sq))/Qr-U, v+((w2 : ℝ)-2*(dq+sq))/Qr-V⟩ := by
  rw [zc_def]
  apply Complex.ext
  ·
   rw [Complex.sub_re]; show sg q _-U = _; rw [hu']
  ·
   rw [Complex.sub_im]; show sg q _-V = _; rw [hv']
 rw [hdiff]
 refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
 simp only
 have hre : |u-((w1 : ℝ)-2*(dq+sq))/Qr-U| ≤ 7/2/Qr := by
  have hx : u-((w1 : ℝ)-2*(dq+sq))/Qr-U =
    (Qr*(u-U)-((w1 : ℝ)-2*(dq+sq)))/Qr := by field_simp; ring
  rw [hx, abs_div, abs_of_pos hQ]
  exact div_le_div_of_nonneg_right (abs_le.mpr
   ⟨by linarith only [hb1a, hb1b, p1a, p1b, p2a, p2b], by linarith only [hb1a, hb1b, p1a, p1b, p2a, p2b]⟩) hQ.le
 have him : |v+((w2 : ℝ)-2*(dq+sq))/Qr-V| ≤ 7/2/Qr := by
  have hx : v+((w2 : ℝ)-2*(dq+sq))/Qr-V =
    (((w2 : ℝ)-2*(dq+sq))-Qr*(V-v))/Qr := by field_simp; ring
  rw [hx, abs_div, abs_of_pos hQ]
  exact div_le_div_of_nonneg_right (abs_le.mpr
   ⟨by linarith only [hb2a, hb2b, p3a, p3b, p4a, p4b], by linarith only [hb2a, hb2b, p3a, p3b, p4a, p4b]⟩) hQ.le
 calc
  |u-((w1 : ℝ)-2*(dq+sq))/Qr-U| + |v+((w2 : ℝ)-2*(dq+sq))/Qr-V|
   ≤ 7/2/Qr+7/2/Qr := add_le_add hre him
  _ = 7/2^q := by rw [hQr]; ring
include sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ sg_def zc_def CV_def in
lemma srot_real {q ds cw P f c0 s0 : ℕ} (hq : 4 ≤ q)
  (hds : ∀ b, 1 ≤ b → b ≤ P → CV q (cD ds cw b) (cS ds cw b) (2*Real.pi/2^b))
  (h0 : ‖zc q (c0, s0)‖ ≤ 9/8) (hP : (7*P : ℝ) ≤ 2^q/8) :
  ∀ k, k ≤ P →
   (∀ i < k, StepOK q (cD ds cw (P-i)) (cS ds cw (P-i)) (f/2^i%2)
     (srotN q ds cw P f c0 s0 i).1 (srotN q ds cw P f c0 s0 i).2) ∧
   ‖zc q (srotN q ds cw P f c0 s0 k)-zc q (c0, s0) *
     Complex.exp (((2*Real.pi*((f%2^k : ℕ) : ℝ)/2^P : ℝ) : ℂ)*Complex.I)‖
    ≤ 7*k/2^q := by
 have hQ : (0 : ℝ) < 2^q := by positivity
 intro k
 induction k with
 | zero =>
  intro _
  refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
  rw [srotN_zero, pow_zero, Nat.mod_one]
  simp
 | succ k ih =>
  intro hk
  obtain ⟨ihok, ihn⟩ := ih (by omega)
  obtain ⟨zk, hzk⟩ : ∃ zk, zk = zc q (srotN q ds cw P f c0 s0 k) := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = zc q (c0, s0) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = 2*Real.pi*((f%2^k : ℕ) : ℝ)/2^P := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = f/2^k%2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2*Real.pi/2^(P-k) := ⟨_, rfl⟩
  rw [← hzk, ← hz0, ← hΦ] at ihn
  rw [← hz0] at h0
  have hkP : (7*(k : ℝ))/2^q ≤ 1/8 := by
   rw [div_le_iff₀ hQ]
   have h1 : (k : ℝ)+1 ≤ P := by exact_mod_cast hk
   linarith
  have hnk : ‖zk‖ ≤ 5/4 := by
   have h1 : ‖zk‖ - ‖z0*Complex.exp ((Φ : ℂ)*Complex.I)‖ ≤
     ‖zk-z0*Complex.exp ((Φ : ℂ)*Complex.I)‖ := norm_sub_norm_le _ _
   rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
   linarith
  have hstep := sstep_real sstepC_def sstepS_def StepOK_def sg_def zc_def CV_def (c := (srotN q ds cw P f c0 s0 k).1) (s := (srotN q ds cw P f c0 s0 k).2)
   hq (hds (P-k) (by omega) (by omega)) (by rw [hzk] at hnk; exact hnk) β (by omega)
  rw [← hα] at hstep
  obtain ⟨hok, hn1⟩ := hstep
  refine ⟨fun i hi => ?_, ?_⟩
  ·
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
   ·
    exact ihok i h
   ·
    rw [h, ← hβ]; exact hok
  ·
   have hang : 2*Real.pi*((f%2^(k+1) : ℕ) : ℝ)/2^P = Φ+(β : ℝ)*α := by
    rw [Nat.mod_pow_succ, hΦ, hα, hβ]
    push_cast
    have h2 : (2 : ℝ)^P = 2^k*2^(P-k) := by
     rw [← pow_add]; congr 1; omega
    rw [h2]; field_simp
   rw [hang, Complex.ofReal_add, add_mul, Complex.exp_add, srotN_succ, ← hβ, ← hz0]
   have hzk' : zc q ((srotN q ds cw P f c0 s0 k).1, (srotN q ds cw P f c0 s0 k).2) = zk := by
    rw [hzk]
   rw [hzk'] at hn1
   obtain ⟨zn, hzn⟩ : ∃ zn, zn = zc q
     (sstepC q (cD ds cw (P-k)) (cS ds cw (P-k)) β (srotN q ds cw P f c0 s0 k).1
       (srotN q ds cw P f c0 s0 k).2,
      sstepS q (cD ds cw (P-k)) (cS ds cw (P-k)) β (srotN q ds cw P f c0 s0 k).1
       (srotN q ds cw P f c0 s0 k).2) := ⟨_, rfl⟩
   rw [← hzn] at hn1 ⊢
   have hsplit : zn-z0*(Complex.exp ((Φ : ℂ)*Complex.I) *
      Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I)) =
     (zn-zk*Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I)) +
      (zk-z0*Complex.exp ((Φ : ℂ)*Complex.I)) *
       Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I) := by ring
   rw [hsplit]
   calc
    ‖(zn-zk*Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I)) +
      (zk-z0*Complex.exp ((Φ : ℂ)*Complex.I)) *
       Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I)‖
     ≤ ‖zn-zk*Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I)‖ +
      ‖(zk-z0*Complex.exp ((Φ : ℂ)*Complex.I)) *
       Complex.exp ((((β : ℝ)*α : ℝ) : ℂ)*Complex.I)‖ := norm_add_le _ _
    _ ≤ 7/2^q+7*k/2^q := by
      apply add_le_add hn1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ihn
    _ = 7*((k+1 : ℕ) : ℝ)/2^q := by push_cast; ring
include ones_def rstep_def rotN_zero rotN_succ fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ sg_def zc_def CV_def in
theorem rot_rows {pw N q ds cw P F C0 S0 : ℕ} {f c0 s0 : ℕ → ℕ} (hpw : 2*q+5 ≤ pw) (hP : P ≤ pw)
  (hq : 4 ≤ q) (hP7 : (7*P : ℝ) ≤ 2^q/8)
  (hF : Row pw N F f) (hC : Row pw N C0 c0) (hS : Row pw N S0 s0)
  (hds : ∀ b, 1 ≤ b → b ≤ P → CV q (cD ds cw b) (cS ds cw b) (2*Real.pi/2^b))
  (hf : ∀ j < N, f j < 2^P) (h0 : ∀ j < N, ‖zc q (c0 j, s0 j)‖ ≤ 9/8) :
  ∃ c s : ℕ → ℕ,
   Row pw N (rotN q (ones pw N) (ones pw N*(2^(pw-q)-1)) (ones pw N*2^(q+2))
    (2^pw-1) ds cw P F (C0, S0) P).1 c ∧
   Row pw N (rotN q (ones pw N) (ones pw N*(2^(pw-q)-1)) (ones pw N*2^(q+2))
    (2^pw-1) ds cw P F (C0, S0) P).2 s ∧
   ∀ j < N, ‖zc q (c j, s j)-zc q (c0 j, s0 j) *
    Complex.exp (((2*Real.pi*(f j : ℝ)/2^P : ℝ) : ℂ)*Complex.I)‖ ≤ 7*P/2^q := by
 refine ⟨fun j => (srotN q ds cw P (f j) (c0 j) (s0 j) P).1,
  fun j => (srotN q ds cw P (f j) (c0 j) (s0 j) P).2, ?_⟩
 have hsc : ∀ j < N, _ := fun j hj =>
  srot_real sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ sg_def zc_def CV_def (ds := ds) (cw := cw) (P := P) (f := f j) hq hds (h0 j hj) hP7 P le_rfl
 have hrow := rotN_row ones_def rstep_def rotN_zero rotN_succ fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ (cw := cw) hpw hP hF hC hS (fun b h1 h2 => ((CV_def _ _ _ _).mp (hds b h1 h2)).2.2)
  P le_rfl (fun k hk j hj => (hsc j hj).1 k hk)
 refine ⟨hrow.1, hrow.2, fun j hj => ?_⟩
 have h := (hsc j hj).2
 rw [Nat.mod_eq_of_lt (hf j hj)] at h
 exact h
end
section
variable {ones : ℕ → ℕ → ℕ}
 {roundRow : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (ones_def : ∀ pw N : ℕ, ones pw N = (1<<<(pw*N)-1)/(1<<<pw-1))
 (roundRow_def : ∀ q fr wd on v : ℕ, roundRow q fr wd on v = ((v+on*(1<<<(q-fr-1)))>>>(q-fr))&&&(on*(1<<<wd-1)))
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)
 (pack_def : ∀ (pw N : ℕ) (v : ℕ → ℕ), pack pw N v = ∑ j ∈ Finset.range N, v j*2^(pw*j))

include ones_def roundRow_def fld_def Row_def pack_def in
lemma roundRow_row {pw N q fr wd V : ℕ} {v : ℕ → ℕ} (hpw : 0 < pw) (hfr : fr < q)
  (hwd : wd+(q-fr) ≤ pw) (hV : Row pw N V v)
  (hv : ∀ j < N, v j+2^(q-fr-1) < 2^(wd+(q-fr))) :
  Row pw N (roundRow q fr wd (ones pw N) V) (fun j => (v j+2^(q-fr-1))/2^(q-fr)) := by
 have hlt : 2^(wd+(q-fr)) ≤ 2^pw := Nat.pow_le_pow_right (by norm_num) hwd
 have hh : 2^(q-fr-1) < 2^pw :=
  lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) hlt
 have hadd : Row pw N (V+ones pw N*2^(q-fr-1)) (fun j => v j+2^(q-fr-1)) :=
  Row_add fld_def Row_def pack_def hpw hV (Row_const ones_def fld_def Row_def pack_def hpw N hh) (fun j hj => lt_of_lt_of_le (hv j hj) hlt)
 have h := Row_congr Row_def (Row_shrMask ones_def fld_def Row_def pack_def hpw hadd (q-fr) wd hwd) (fun j hj => by
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
  exact hv j hj)
 have e : roundRow q fr wd (ones pw N) V =
   ((V+ones pw N*2^(q-fr-1))>>>(q-fr))&&&(ones pw N*(2^wd-1)) := by
  rw [roundRow_def, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
 rw [e]
 exact h
end
section
variable {sg : ℕ → ℕ → ℝ}
 (sg_def : ∀ q c : ℕ, sg q c = ((c : ℝ)-2^(q+1))/2^q)

include sg_def in
lemma round_real {q fr c : ℕ} (hfr : fr < q) :
  |(((c+2^(q-fr-1))/2^(q-fr) : ℕ) : ℝ)-2^(fr+1)-2^fr*sg q c| ≤ 1/2 := by
 obtain ⟨d, hd⟩ : ∃ d, d = q-fr-1 := ⟨_, rfl⟩
 have hq : q = fr+d+1 := by omega
 have e1 : q-fr = d+1 := by omega
 rw [← hd, e1]
 have hb := nat_div_bounds (c+2^d) (d+1)
 obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (c+2^d)/2^(d+1) := ⟨_, rfl⟩
 rw [← hr] at hb ⊢
 push_cast at hb
 have hD : (0 : ℝ) < 2^d := by positivity
 have hF : (0 : ℝ) < 2^fr := by positivity
 have p1 : (2 : ℝ)^(d+1) = 2*2^d := by rw [pow_succ]; ring
 have p2 : (2 : ℝ)^q = 2^fr*(2*2^d) := by rw [hq, pow_succ, pow_add]; ring
 have p3 : (2 : ℝ)^(q+1) = 2^(fr+1)*(2*2^d) := by
  rw [hq, pow_succ, pow_succ, pow_add, pow_succ]; ring
 have hsg : 2^fr*sg q c = (c : ℝ)/(2*2^d)-2^(fr+1) := by
  rw [sg_def, p2, p3]; field_simp
 rw [hsg]
 rw [p1] at hb
 obtain ⟨hb1, hb2⟩ := hb
 have hx : ((c : ℝ)+2^d)/(2*2^d) = (c : ℝ)/(2*2^d)+1/2 := by field_simp
 rw [hx] at hb1 hb2
 rw [abs_le]
 constructor <;> linarith
include sg_def in
lemma sg_bias (x : ℕ) : sg 80 (x+2^(80+1)) = (x : ℝ)/2^80 := by
 rw [sg_def]; push_cast; ring
end
section
variable {sg : ℕ → ℕ → ℝ}
 {zc : ℕ → ℕ × ℕ → ℂ}
 (sg_def : ∀ q c : ℕ, sg q c = ((c : ℝ)-2^(q+1))/2^q)
 (zc_def : ∀ (q : ℕ) (p : ℕ × ℕ), zc q p = (⟨sg q p.1, sg q p.2⟩ : ℂ))

include sg_def zc_def in
lemma rot_coords {q c s c0 : ℕ} {ψ ε : ℝ}
  (h : ‖zc q (c, s)-zc q (c0, 2^(q+1))*Complex.exp ((ψ : ℂ)*Complex.I)‖ ≤ ε) :
  |sg q c-sg q c0*Real.cos ψ| ≤ ε ∧ |sg q s-sg q c0*Real.sin ψ| ≤ ε := by
 have h0 : sg q (2^(q+1)) = 0 := by
  rw [sg_def]; push_cast; rw [sub_self, zero_div]
 have hz0 : zc q (c0, 2^(q+1)) = ⟨sg q c0, 0⟩ := by
  rw [zc_def, h0]
 rw [hz0] at h
 have hre := (Complex.abs_re_le_norm _).trans h
 have him := (Complex.abs_im_le_norm _).trans h
 rw [Complex.sub_re, Complex.mul_re, exp_I_re, exp_I_im] at hre
 rw [Complex.sub_im, Complex.mul_im, exp_I_re, exp_I_im] at him
 simp only [zc_def, zero_mul, sub_zero, add_zero] at hre him
 exact ⟨hre, him⟩
end
section
variable {ones : ℕ → ℕ → ℕ}
 {cD : ℕ → ℕ → ℕ → ℕ}
 {cS : ℕ → ℕ → ℕ → ℕ}
 {rstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ}
 {rotN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ → ℕ × ℕ}
 {roundRow : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {lane : ℕ → ℕ → ℕ}
 {rotRound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ}
 {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 {sstepC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {sstepS : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {StepOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
 {srotN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ}
 {sg : ℕ → ℕ → ℝ}
 {zc : ℕ → ℕ × ℕ → ℂ}
 {CV : ℕ → ℕ → ℕ → ℝ → Prop}
 (ones_def : ∀ pw N : ℕ, ones pw N = (1<<<(pw*N)-1)/(1<<<pw-1))
 (rstep_def : ∀ (q on lmask twoB full dq sq f k : ℕ) (st : ℕ × ℕ), rstep q on lmask twoB full dq sq f k st = (st.1+((f>>>k)&&&on)*(2*(dq+sq))-((((st.1*dq+st.2*sq)>>>q)&&&lmask)&&&(((f>>>k)&&&on)*full)), st.2+((((st.1*sq+(twoB-st.2)*dq)>>>q)&&&lmask)&&&(((f>>>k)&&&on)*full))-((f>>>k)&&&on)*(2*(dq+sq))))
 (rotN_zero : ∀ (q on lmask twoB full ds cw P f : ℕ) (st : ℕ × ℕ), rotN q on lmask twoB full ds cw P f st 0 = st)
 (rotN_succ : ∀ (q on lmask twoB full ds cw P f : ℕ) (st : ℕ × ℕ) (k : ℕ), rotN q on lmask twoB full ds cw P f st (k+1) = rstep q on lmask twoB full (cD ds cw (P-k)) (cS ds cw (P-k)) f k (rotN q on lmask twoB full ds cw P f st k))
 (roundRow_def : ∀ q fr wd on v : ℕ, roundRow q fr wd on v = ((v+on*(1<<<(q-fr-1)))>>>(q-fr))&&&(on*(1<<<wd-1)))
 (lane_def : ∀ v i : ℕ, lane v i = (v>>>(192*i))&&&(1<<<192-1))
 (rotRound_def : ∀ ds on fr P f start : ℕ, rotRound ds on fr P f start = (roundRow 80 fr (fr+2) on (rotN 80 on (on*(2^(192-80 : ℕ)-1)) (on*2^(80+2 : ℕ)) (2^(192 : ℕ)-1) ds 96 P f (start, on*2^(80+1 : ℕ)) P).1, roundRow 80 fr (fr+2) on (rotN 80 on (on*(2^(192-80 : ℕ)-1)) (on*2^(80+2 : ℕ)) (2^(192 : ℕ)-1) ds 96 P f (start, on*2^(80+1 : ℕ)) P).2))
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)
 (pack_def : ∀ (pw N : ℕ) (v : ℕ → ℕ), pack pw N v = ∑ j ∈ Finset.range N, v j*2^(pw*j))
 (sstepC_def : ∀ q dq sq β c s : ℕ, sstepC q dq sq β c s = c+β*(2*(dq+sq))-β*((c*dq+s*sq)/2^q))
 (sstepS_def : ∀ q dq sq β c s : ℕ, sstepS q dq sq β c s = s+β*((c*sq+(2^(q+2)-s)*dq)/2^q)-β*(2*(dq+sq)))
 (StepOK_def : ∀ q dq sq β c s : ℕ, StepOK q dq sq β c s ↔ (c ≤ 2^(q+2) ∧ s ≤ 2^(q+2) ∧ β*((c*dq+s*sq)/2^q) ≤ c+β*(2*(dq+sq)) ∧ β*(2*(dq+sq)) ≤ s+β*((c*sq+(2^(q+2)-s)*dq)/2^q)))
 (srotN_zero : ∀ q ds cw P f c0 s0 : ℕ, srotN q ds cw P f c0 s0 0 = (c0, s0))
 (srotN_succ : ∀ q ds cw P f c0 s0 k : ℕ, srotN q ds cw P f c0 s0 (k+1) = (sstepC q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2) (srotN q ds cw P f c0 s0 k).1 (srotN q ds cw P f c0 s0 k).2, sstepS q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2) (srotN q ds cw P f c0 s0 k).1 (srotN q ds cw P f c0 s0 k).2))
 (sg_def : ∀ q c : ℕ, sg q c = ((c : ℝ)-2^(q+1))/2^q)
 (zc_def : ∀ (q : ℕ) (p : ℕ × ℕ), zc q p = (⟨sg q p.1, sg q p.2⟩ : ℂ))
 (CV_def : ∀ (q dq sq : ℕ) (α : ℝ), CV q dq sq α ↔ (|(dq : ℝ)-2^q*(1-Real.cos α)| ≤ 1 ∧ |(sq : ℝ)-2^q*Real.sin α| ≤ 1 ∧ dq ≤ 2^(q+1) ∧ sq ≤ 2^q))

include ones_def rstep_def rotN_zero rotN_succ roundRow_def lane_def rotRound_def fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ sg_def zc_def CV_def in
theorem rot_round_lanes {N fr P ds F C0 : ℕ} {f c0 : ℕ → ℕ} (hfr : fr < 80) (hP : P ≤ 72)
  (hF : Row 192 N F f) (hf : ∀ j < N, f j < 2^P) (hC0 : Row 192 N C0 c0)
  (hc0 : ∀ j < N, |sg 80 (c0 j)| ≤ 9/8)
  (hds : ∀ b, 1 ≤ b → b ≤ 72 → CV 80 (cD ds 96 b) (cS ds 96 b) (2*Real.pi/2^b)) :
  ∀ j < N,
   |(lane (rotRound ds (ones 192 N) fr P F C0).1 j : ℝ)-2^(fr+1) -
     2^fr*(sg 80 (c0 j)*Real.cos (2*Real.pi*(f j : ℝ)/2^P))|
    ≤ 1/2+2^fr*(504/2^80) ∧
   |(lane (rotRound ds (ones 192 N) fr P F C0).2 j : ℝ)-2^(fr+1) -
     2^fr*(sg 80 (c0 j)*Real.sin (2*Real.pi*(f j : ℝ)/2^P))|
    ≤ 1/2+2^fr*(504/2^80) := by
 have hpw : 0 < 192 := by norm_num
 have hS0 : Row 192 N (ones 192 N*2^(80+1)) (fun _ => 2^(80+1)) :=
  Row_const ones_def fld_def Row_def pack_def hpw N (by norm_num)
 have hsg0 : sg 80 (2^(80+1)) = 0 := by rw [sg_def]; norm_num
 have h0 : ∀ j < N, ‖zc 80 (c0 j, 2^(80+1))‖ ≤ 9/8 := by
  intro j hj
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [zc_def]
  show |sg 80 (c0 j)| + |sg 80 (2^(80+1))| ≤ 9/8
  rw [hsg0, abs_zero, add_zero]; exact hc0 j hj
 have hP7 : (7*(P : ℝ)) ≤ 2^80/8 := by
  have h1 : (P : ℝ) ≤ 72 := by exact_mod_cast hP
  have h2 : (7*72 : ℝ) ≤ 2^80/8 := by norm_num
  linarith
 obtain ⟨c, s, hc, hs, hcs⟩ := rot_rows ones_def rstep_def rotN_zero rotN_succ fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ sg_def zc_def CV_def (pw := 192) (q := 80) (cw := 96) (P := P) (ds := ds)
  (by norm_num) (by omega) (by norm_num) hP7 hF hC0 hS0
  (fun b h1 h2 => hds b h1 (by omega)) hf h0
 have hco : ∀ j < N,
   |sg 80 (c j)-sg 80 (c0 j)*Real.cos (2*Real.pi*(f j : ℝ)/2^P)| ≤ 504/2^80 ∧
   |sg 80 (s j)-sg 80 (c0 j)*Real.sin (2*Real.pi*(f j : ℝ)/2^P)| ≤ 504/2^80 := by
  intro j hj
  have h1 : (7*(P : ℝ))/2^80 ≤ 504/2^80 := by
   apply div_le_div_of_nonneg_right _ (by positivity)
   have h1 : (P : ℝ) ≤ 72 := by exact_mod_cast hP
   linarith
  have h2 := rot_coords sg_def zc_def ((hcs j hj).trans h1)
  exact h2
 have hsz : ∀ x : ℕ, |sg 80 x| ≤ 5/4 → ∀ d : ℕ, d ≤ 79 → x+2^d < 2^82 := by
  intro x hx d hd
  have h1 : (x : ℝ) = 2^80*(sg 80 x+2) := by rw [sg_def]; field_simp; ring
  have h2 := (abs_le.mp hx).2
  have h3 : (x : ℝ) ≤ 2^80*(13/4) := by
   rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : (2 : ℕ)^d ≤ 2^79 := Nat.pow_le_pow_right (by norm_num) hd
  have h5 : ((x+2^d : ℕ) : ℝ) < ((2^82 : ℕ) : ℝ) := by
   have h6 : ((2^d : ℕ) : ℝ) ≤ ((2^79 : ℕ) : ℝ) := by exact_mod_cast h4
   push_cast at h6 ⊢
   have h7 : (2 : ℝ)^80*(13/4)+2^79 < 2^82 := by norm_num
   linarith
  exact_mod_cast h5
 have hbig : ∀ j < N, |sg 80 (c j)| ≤ 5/4 ∧ |sg 80 (s j)| ≤ 5/4 := by
  intro j hj
  obtain ⟨h1, h2⟩ := hco j hj
  have h3 := hc0 j hj
  have h4 : (504 : ℝ)/2^80 ≤ 1/8 := by norm_num
  have hb : ∀ x w : ℝ, |w| ≤ 1 → |x-sg 80 (c0 j)*w| ≤ 504/2^80 → |x| ≤ 5/4 := by
   intro x w hw hx
   have h5 : |sg 80 (c0 j)*w| ≤ 9/8 :=
    (abs_mul _ _).le.trans ((mul_le_mul h3 hw (abs_nonneg _) (by norm_num)).trans (by norm_num))
   have := abs_sub_abs_le_abs_sub x (sg 80 (c0 j)*w)
   linarith only [this, h5, hx, h4]
  exact ⟨hb _ _ (Real.abs_cos_le_one _) h1, hb _ _ (Real.abs_sin_le_one _) h2⟩
 have hw : fr+2+(80-fr) = 82 := by omega
 have hXc := roundRow_row ones_def roundRow_def fld_def Row_def pack_def (q := 80) (fr := fr) (wd := fr+2) hpw hfr (by omega) hc
  (fun j hj => by rw [hw]; exact hsz _ (hbig j hj).1 _ (by omega))
 have hXs := roundRow_row ones_def roundRow_def fld_def Row_def pack_def (q := 80) (fr := fr) (wd := fr+2) hpw hfr (by omega) hs
  (fun j hj => by rw [hw]; exact hsz _ (hbig j hj).2 _ (by omega))
 intro j hj
 rw [rotRound_def, Row_lane_eq lane_def fld_def Row_def hXc hj, Row_lane_eq lane_def fld_def Row_def hXs hj]
 obtain ⟨h1, h2⟩ := hco j hj
 have hr1 := round_real sg_def (q := 80) (fr := fr) (c := c j) hfr
 have hr2 := round_real sg_def (q := 80) (fr := fr) (c := s j) hfr
 have hF0 : (0 : ℝ) < 2^fr := by positivity
 have key : ∀ r x t : ℝ, |r-2^(fr+1)-2^fr*x| ≤ 1/2 → |x-t| ≤ 504/2^80 →
   |r-2^(fr+1)-2^fr*t| ≤ 1/2+2^fr*(504/2^80) := by
  intro r x t ha hb
  have h3 : r-2^(fr+1)-2^fr*t = (r-2^(fr+1)-2^fr*x)+2^fr*(x-t) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul, abs_of_pos hF0]
  exact mul_le_mul_of_nonneg_left hb hF0.le
 exact ⟨key _ _ _ hr1 h1, key _ _ _ hr2 h2⟩
include ones_def rstep_def rotN_zero rotN_succ roundRow_def lane_def rotRound_def fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ sg_def zc_def CV_def in
theorem seed_xy {N LV AV ds fr s1 th0 : ℕ} {l a : ℕ → ℕ} {σ θ e0 e1 : ℝ} (hfr : fr < 80)
  (hL : Row 192 N LV l) (hA : Row 192 N AV a)
  (hl : ∀ j < N, l j < 2^96 ∧ |(l j : ℝ)/2^80-Real.log ((j+1 : ℕ) : ℝ)| ≤ 1/2^80)
  (ha : ∀ j < N, a j < 2^96 ∧ |(a j : ℝ)/2^80-1 / √((j+1 : ℕ) : ℝ)| ≤ 1/2^80)
  (hds : ∀ b, 1 ≤ b → b ≤ 72 → CV 80 (cD ds 96 b) (cS ds 96 b) (2*Real.pi/2^b))
  (hs1 : s1 < 2^96) (hs1r : |(s1 : ℝ)/2^56-σ| ≤ e1) (hσ : 0 ≤ σ)
  (hth0 : th0 < 2^52) (hth0r : ∃ k : ℤ, |(th0 : ℝ)/2^52+k-θ| ≤ e0) :
  ∀ j < N,
   |(lane (rotRound ds (ones 192 N) fr 52
     (((ones 192 N*(th0+2^52))-(((LV*s1)>>>84)&&&(ones 192 N*(2^52-1)))) &&&
      (ones 192 N*(2^52-1)))
     (AV+ones 192 N*2^(80+1))).1 j : ℝ)-2^(fr+1)-2^fr *
     (Real.cos (2*Real.pi*(θ-σ*Real.log ((j+1 : ℕ) : ℝ))) / √((j+1 : ℕ) : ℝ))|
    ≤ 1/2+2^fr*(505/2^80+2*Real.pi *
      (e0+1/2^52+(σ+e1)/2^80+Real.log ((j+1 : ℕ) : ℝ)*e1)) ∧
   |(lane (rotRound ds (ones 192 N) fr 52
     (((ones 192 N*(th0+2^52))-(((LV*s1)>>>84)&&&(ones 192 N*(2^52-1)))) &&&
      (ones 192 N*(2^52-1)))
     (AV+ones 192 N*2^(80+1))).2 j : ℝ)-2^(fr+1)-2^fr *
     (Real.sin (2*Real.pi*(θ-σ*Real.log ((j+1 : ℕ) : ℝ))) / √((j+1 : ℕ) : ℝ))|
    ≤ 1/2+2^fr*(505/2^80+2*Real.pi *
      (e0+1/2^52+(σ+e1)/2^80+Real.log ((j+1 : ℕ) : ℝ)*e1)) := by
 have hpw : 0 < 192 := by norm_num
 have hF := phF_row ones_def fld_def Row_def pack_def hL (fun j hj => (hl j hj).1) hs1 hth0
 have hC0 : Row 192 N (AV+ones 192 N*2^(80+1)) (fun j => a j+2^(80+1)) :=
  Row_add fld_def Row_def pack_def hpw hA (Row_const ones_def fld_def Row_def pack_def hpw N (by norm_num)) (fun j hj => by
   have h1 := (ha j hj).1
   have h2 : (2 : ℕ)^96+2^(80+1) < 2^192 := by norm_num
   omega)
 have hn1 : ∀ j : ℕ, (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := fun j => by exact_mod_cast Nat.succ_pos j
 have hsq : ∀ j : ℕ, 0 < 1 / √((j+1 : ℕ) : ℝ) ∧ 1 / √((j+1 : ℕ) : ℝ) ≤ 1 := by
  intro j
  have h1 : (1 : ℝ) ≤ √((j+1 : ℕ) : ℝ) := by
   rw [show (1 : ℝ) = √1 by rw [Real.sqrt_one]]; exact Real.sqrt_le_sqrt (hn1 j)
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h1⟩
 have hc0 : ∀ j < N, |sg 80 (a j+2^(80+1))| ≤ 9/8 := by
  intro j hj
  rw [sg_bias sg_def]
  have h1 := abs_le.mp (ha j hj).2
  have h2 := hsq j
  have h3 : (1 : ℝ)/2^80 ≤ 1/8 := by norm_num
  rw [abs_le]; constructor <;> linarith
 intro j hj
 have hrr := rot_round_lanes ones_def rstep_def rotN_zero rotN_succ roundRow_def lane_def rotRound_def fld_def Row_def pack_def sstepC_def sstepS_def StepOK_def srotN_zero srotN_succ sg_def zc_def CV_def (fr := fr) (P := 52) hfr (by norm_num) hF
  (fun j _ => Nat.mod_lt _ (Nat.two_pow_pos 52)) hC0 hc0 hds j hj
 rw [sg_bias sg_def] at hrr
 obtain ⟨hx, hy⟩ := hrr
 obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((j+1 : ℕ) : ℝ) := ⟨_, rfl⟩
 rw [← hn]
 have hn1' : 1 ≤ n := hn ▸ hn1 j
 have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1'
 obtain ⟨hsq0, hsq1⟩ := hsq j
 rw [← hn] at hsq0 hsq1
 obtain ⟨hl1, hl2⟩ := hl j hj
 obtain ⟨ha1, ha2⟩ := ha j hj
 rw [← hn] at hl2 ha2
 obtain ⟨f, hf⟩ : ∃ f : ℕ, f = (th0+2^52-l j*s1/2^84%2^52)%2^52 := ⟨_, rfl⟩
 rw [← hf] at hx hy
 have he1 : 0 ≤ e1 := (abs_nonneg _).trans hs1r
 have hE : ∃ k : ℤ, |(f : ℝ)/2^52+k-(θ-σ*Real.log n)| ≤
   e0+1/2^52+(σ+e1)/2^80+Real.log n*e1 := by
  obtain ⟨k1, hk1⟩ := phase_lane (l j) s1 th0 84 52
  obtain ⟨k0, hk0⟩ := hth0r
  rw [← hf] at hk1
  refine ⟨k1+k0, ?_⟩
  obtain ⟨d3, hd3⟩ : ∃ d3 : ℝ, d3 = (l j : ℝ)/2^80-Real.log n := ⟨_, rfl⟩
  obtain ⟨d4, hd4⟩ : ∃ d4 : ℝ, d4 = (s1 : ℝ)/2^56-σ := ⟨_, rfl⟩
  rw [← hd3] at hl2
  rw [← hd4] at hs1r
  have hp : (l j : ℝ)*s1/2^(84+52) = (Real.log n+d3)*(σ+d4) := by
   rw [hd3, hd4, show (84+52 : ℕ) = 80+56 by norm_num, pow_add]; field_simp; ring
  rw [hp] at hk1
  have h1 : |d3*(σ+d4)| ≤ (σ+e1)/2^80 := by
   rw [abs_mul]
   have h2 : |σ+d4| ≤ σ+e1 := (abs_add_le _ _).trans (by rw [abs_of_nonneg hσ]; linarith)
   calc
    |d3| * |σ+d4| ≤ 1/2^80*(σ+e1) :=
      mul_le_mul hl2 h2 (abs_nonneg _) (by positivity)
    _ = (σ+e1)/2^80 := by ring
  have h2 : |Real.log n*d4| ≤ Real.log n*e1 := by
   rw [abs_mul, abs_of_nonneg hlog]
   exact mul_le_mul_of_nonneg_left hs1r hlog
  have h3 : (f : ℝ)/2^52+((k1+k0 : ℤ) : ℝ)-(θ-σ*Real.log n) =
    ((f : ℝ)/2^52+k1-((th0 : ℝ)/2^52-(Real.log n+d3)*(σ+d4))) +
     ((th0 : ℝ)/2^52+k0-θ)-d3*(σ+d4)-Real.log n*d4 := by
   push_cast; ring
  rw [h3]
  have t1 := abs_le.mp hk1
  have t2 := abs_le.mp hk0
  have t3 := abs_le.mp h1
  have t4 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith
 have htc := turn_close hE
 rw [show 2*Real.pi*(f : ℝ)/2^52 = 2*Real.pi*((f : ℝ)/2^52) by ring] at hx hy
 obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = e0+1/2^52+(σ+e1)/2^80+Real.log n*e1 := ⟨_, rfl⟩
 rw [← hEdef] at htc ⊢
 obtain ⟨hcc, hss⟩ := htc
 have hpi := Real.pi_pos
 have hF0 : (0 : ℝ) < 2^fr := by positivity
 have key : ∀ (r t u : ℝ), |t| ≤ 1 → |u| ≤ 1 →
   |r-2^(fr+1)-2^fr*((a j : ℝ)/2^80*t)| ≤ 1/2+2^fr*(504/2^80) →
   |t-u| ≤ 2*Real.pi*E →
   |r-2^(fr+1)-2^fr*(u / √n)| ≤ 1/2+2^fr*(505/2^80+2*Real.pi*E) := by
  intro r t u ht hu h1 h2
  have h3 : |(a j : ℝ)/2^80*t-u / √n| ≤ 1/2^80+2*Real.pi*E := by
   have h4 : (a j : ℝ)/2^80*t-u / √n =
     ((a j : ℝ)/2^80-1 / √n)*t+1 / √n*(t-u) := by ring
   rw [h4]
   refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
   ·
    rw [abs_mul]
    calc
     |(a j : ℝ)/2^80-1 / √n| * |t| ≤ 1/2^80*1 :=
       mul_le_mul ha2 ht (abs_nonneg _) (by positivity)
     _ = 1/2^80 := by ring
   ·
    rw [abs_mul, abs_of_pos hsq0]
    calc
     1 / √n * |t-u| ≤ 1*(2*Real.pi*E) :=
       mul_le_mul hsq1 h2 (abs_nonneg _) (by norm_num)
     _ = 2*Real.pi*E := by ring
  obtain ⟨a1, a2⟩ := abs_le.mp h3
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  have c1 := mul_le_mul_of_nonneg_left a1 hF0.le
  have c2 := mul_le_mul_of_nonneg_left a2 hF0.le
  rw [abs_le]
  constructor <;> linarith only [b1, b2, c1, c2]
 exact ⟨key _ _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) hx hcc,
  key _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) hy hss⟩
end
section
variable {ones : ℕ → ℕ → ℕ}
 {lane : ℕ → ℕ → ℕ}
 {fld : ℕ → ℕ → ℕ → ℕ}
 {Row : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
 {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (ones_def : ∀ pw N : ℕ, ones pw N = (1<<<(pw*N)-1)/(1<<<pw-1))
 (lane_def : ∀ v i : ℕ, lane v i = (v>>>(192*i))&&&(1<<<192-1))
 (fld_def : ∀ x w j : ℕ, fld x w j = (x>>>(j*w))%2^w)
 (Row_def : ∀ (pw N V : ℕ) (v : ℕ → ℕ), Row pw N V v ↔ ∀ j, fld V pw j = if j < N then v j else 0)
 (pack_def : ∀ (pw N : ℕ) (v : ℕ → ℕ), pack pw N v = ∑ j ∈ Finset.range N, v j*2^(pw*j))

include ones_def lane_def fld_def Row_def pack_def in
theorem seed_w {N LV th1 g1 : ℕ} {l : ℕ → ℕ} {τ γ et eg : ℝ}
  (hL : Row 192 N LV l)
  (hl : ∀ j < N, l j ≤ th1 ∧ |(l j : ℝ)/2^80-Real.log ((j+1 : ℕ) : ℝ)| ≤ 1/2^80)
  (hth1 : th1 < 2^96) (hth1r : |(th1 : ℝ)/2^80-τ| ≤ et)
  (hg1 : g1 < 2^96) (hg1r : |(g1 : ℝ)/2^78-γ| ≤ eg) (hγ : 0 ≤ γ) :
  ∀ j < N,
   lane ((((ones 192 N*th1-LV)*g1)>>>86)&&&(ones 192 N*(2^72-1))) j < 2^72 ∧
   ∃ k : ℤ, |(lane ((((ones 192 N*th1-LV)*g1)>>>86)&&&(ones 192 N*(2^72-1))) j : ℝ)/2^72 +
     k-γ*(τ-Real.log ((j+1 : ℕ) : ℝ))|
    ≤ 1/2^72+(et+1/2^80)*(γ+eg) + |τ-Real.log ((j+1 : ℕ) : ℝ)| * eg := by
 have hG := phG_row ones_def fld_def Row_def pack_def hL hth1 (fun j hj => (hl j hj).1) hg1
 intro j hj
 rw [Row_lane_eq lane_def fld_def Row_def hG hj]
 refine ⟨Nat.mod_lt _ (Nat.two_pow_pos 72), ?_⟩
 obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((j+1 : ℕ) : ℝ) := ⟨_, rfl⟩
 rw [← hn]
 obtain ⟨hl1, hl2⟩ := hl j hj
 rw [← hn] at hl2
 have heg : 0 ≤ eg := (abs_nonneg _).trans hg1r
 have het : 0 ≤ et := (abs_nonneg _).trans hth1r
 obtain ⟨k1, hk1⟩ := rphase_lane (th1-l j) g1 86 72
 refine ⟨k1, ?_⟩
 obtain ⟨g, hg⟩ : ∃ g : ℕ, g = (th1-l j)*g1/2^86%2^72 := ⟨_, rfl⟩
 rw [← hg] at hk1 ⊢
 obtain ⟨d1, hd1⟩ : ∃ d1 : ℝ, d1 = ((th1 : ℝ)/2^80-τ)-((l j : ℝ)/2^80-Real.log n) := ⟨_, rfl⟩
 obtain ⟨d2, hd2⟩ : ∃ d2 : ℝ, d2 = (g1 : ℝ)/2^78-γ := ⟨_, rfl⟩
 rw [← hd2] at hg1r
 have hd1b : |d1| ≤ et+1/2^80 := by
  rw [hd1]; exact (abs_sub _ _).trans (add_le_add hth1r hl2)
 have hp : ((th1-l j : ℕ) : ℝ)*g1/2^(86+72) = (τ-Real.log n+d1)*(γ+d2) := by
  rw [Nat.cast_sub hl1, hd1, hd2, show (86+72 : ℕ) = 80+78 by norm_num, pow_add]
  field_simp; ring
 rw [hp] at hk1
 have h1 : |d1*(γ+d2)| ≤ (et+1/2^80)*(γ+eg) := by
  rw [abs_mul]
  have h2 : |γ+d2| ≤ γ+eg := (abs_add_le _ _).trans (by rw [abs_of_nonneg hγ]; linarith)
  exact mul_le_mul hd1b h2 (abs_nonneg _) (by positivity)
 have h2 : |(τ-Real.log n)*d2| ≤ |τ-Real.log n| * eg := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg1r (abs_nonneg _)
 have h3 : (g : ℝ)/2^72+(k1 : ℝ)-γ*(τ-Real.log n) =
   ((g : ℝ)/2^72+k1-(τ-Real.log n+d1)*(γ+d2))+d1*(γ+d2) +
    (τ-Real.log n)*d2 := by ring
 rw [h3]
 have t1 := abs_le.mp hk1
 have t3 := abs_le.mp h1
 have t4 := abs_le.mp h2
 rw [abs_le]
 constructor <;> linarith
include ones_def lane_def fld_def Row_def pack_def in
lemma table_rows (tab N : ℕ) :
  Row 192 N ((tab%(1<<<(192*N)))&&&(ones 192 N*((1<<<96)-1)))
   (fun j => lane tab j%2^96) ∧
  Row 192 N (((tab%(1<<<(192*N)))>>>96)&&&(ones 192 N*((1<<<96)-1)))
   (fun j => lane tab j/2^96) := by
 have hpw : 0 < 192 := by norm_num
 have e1 : (1<<<(192*N) : ℕ) = 2^(192*N) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
 have e2 : (1<<<96 : ℕ) = 2^96 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
 rw [e1, e2]
 have h0 : Row 192 N (tab%2^(192*N)) (fun j => lane tab j) :=
  Row_congr Row_def (Row_truncate fld_def Row_def N tab) (fun j _ => (lane_eq_fld lane_def fld_def tab j).symm)
 refine ⟨Row_mask ones_def fld_def Row_def pack_def hpw h0 96 (by norm_num), ?_⟩
 refine Row_congr Row_def (Row_shrMask ones_def fld_def Row_def pack_def hpw h0 96 96 (by norm_num)) (fun j hj => ?_)
 apply Nat.mod_eq_of_lt
 rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 96), ← pow_add]
 exact Row_lt fld_def Row_def h0 hj
include ones_def lane_def fld_def Row_def pack_def in
lemma and_ones_pack {N A k : ℕ} (hk : k < 2^192) :
  A&&&(ones 192 N*k) = pack 192 N (fun j => lane (A&&&(ones 192 N*k)) j) := by
 have hpw : 0 < 192 := by norm_num
 have hM := Row_const ones_def fld_def Row_def pack_def hpw N hk
 refine Row_eq_pack fld_def Row_def pack_def hpw (Row_mk Row_def (fun j => ?_))
 rw [lane_eq_fld lane_def fld_def]
 split_ifs with hj
 ·
  rfl
 ·
  have hand : fld (A&&&(ones 192 N*k)) 192 j = fld A 192 j&&&fld (ones 192 N*k) 192 j := by
   simp only [fld_def]
   rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rw [hand, Row_at Row_def hM j, if_neg hj, Nat.and_zero]
end
section
variable {atSer : ℕ → ℕ → ℕ → ℕ → ℕ}
 (atSer_zero : ∀ ub u2 i : ℕ, atSer ub u2 0 i = (1<<<ub)/(2*i+1))
 (atSer_succ : ∀ ub u2 fuel i : ℕ, atSer ub u2 (fuel+1) i = (1<<<ub)/(2*i+1)+(u2*atSer ub u2 fuel (i+1))>>>ub)

include atSer_zero atSer_succ in
lemma atSer_real {ub u2 : ℕ} {x d : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/4)
  (hX : (u2 : ℝ)/2^ub ≤ 1/4) (hd : |(u2 : ℝ)/2^ub-x| ≤ d) :
  ∀ fuel i, |(atSer ub u2 fuel i : ℝ)/2^ub
    - ∑ t ∈ Finset.range (fuel+1), x^t/(2*((i+t : ℕ) : ℝ)+1)| ≤ 2*(2/2^ub+2*d) ∧
   0 ≤ ∑ t ∈ Finset.range (fuel+1), x^t/(2*((i+t : ℕ) : ℝ)+1) ∧
   ∑ t ∈ Finset.range (fuel+1), x^t/(2*((i+t : ℕ) : ℝ)+1) ≤ 2 := by
 have hU : (0 : ℝ) < 2^ub := by positivity
 have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
 have hX0 : (0 : ℝ) ≤ (u2 : ℝ)/2^ub := by positivity
 obtain ⟨d1, d2⟩ := abs_le.mp hd
 obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/2^ub := ⟨_, rfl⟩
 have hε0 : 0 < ε := by rw [hε]; positivity
 rw [show (2 : ℝ)/2^ub = 2*ε by rw [hε]; ring]
 have hfl : ∀ i : ℕ, ((2^ub/(2*i+1) : ℕ) : ℝ)/2^ub ≤ 1/(2*(i : ℝ)+1) ∧
   1/(2*(i : ℝ)+1)-ε < ((2^ub/(2*i+1) : ℕ) : ℝ)/2^ub ∧
   0 < 1/(2*(i : ℝ)+1) ∧ 1/(2*(i : ℝ)+1) ≤ 1 := fun i =>
  ⟨(quot_real (by omega) (by push_cast; field_simp)).1,
   hε ▸ (quot_real (by omega) (by push_cast; field_simp)).2, by positivity,
   by rw [div_le_one (by positivity)]; linarith only [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
 intro fuel
 induction fuel with
 | zero =>
  intro i
  obtain ⟨f1, f2, f3, f4⟩ := hfl i
  rw [atSer_zero, Nat.shiftLeft_eq, Nat.one_mul]
  simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.add_zero]
  rw [abs_le]
  exact ⟨⟨by linarith only [f1, f2, hd0, hε0], by linarith only [f1, hd0, hε0]⟩, f3.le,
   by linarith only [f4]⟩
 | succ fuel ih =>
  intro i
  obtain ⟨f1, f2, f3, f4⟩ := hfl i
  obtain ⟨hih, hB0, hB2⟩ := ih (i+1)
  have e : ∑ t ∈ Finset.range (fuel+1+1), x^t/(2*((i+t : ℕ) : ℝ)+1)
    = 1/(2*(i : ℝ)+1)
     + x * ∑ t ∈ Finset.range (fuel+1), x^t/(2*((i+1+t : ℕ) : ℝ)+1) := by
   rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, Nat.add_zero, add_comm]
   congr 1
   exact Finset.sum_congr rfl fun t _ => by
    rw [show i+(t+1) = i+1+t by ring, pow_succ]; ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
    B = ∑ t ∈ Finset.range (fuel+1), x^t/(2*((i+1+t : ℕ) : ℝ)+1) := ⟨_, rfl⟩
  rw [e, ← hB]
  rw [← hB] at hih hB0 hB2
  obtain ⟨A', hA'⟩ : ∃ A' : ℕ, A' = atSer ub u2 fuel (i+1) := ⟨_, rfl⟩
  rw [atSer_succ, Nat.shiftLeft_eq, Nat.one_mul, ← hA']
  rw [← hA'] at hih
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (u2 : ℝ)/2^ub := ⟨_, rfl⟩
  obtain ⟨Ar, hAr⟩ : ∃ Ar : ℝ, Ar = (A' : ℝ)/2^ub := ⟨_, rfl⟩
  rw [← hXdef] at hX d1 d2 hX0
  rw [← hAr] at hih
  obtain ⟨s1, s2⟩ : (((u2*A')>>>ub : ℕ) : ℝ)/2^ub ≤ X*Ar ∧
    X*Ar-ε < (((u2*A')>>>ub : ℕ) : ℝ)/2^ub := by
   rw [hε]
   exact shr_real (by push_cast; rw [hXdef, hAr]; field_simp)
  obtain ⟨t1, t2⟩ := abs_le.mp hih
  have p1 := mul_le_mul_of_nonneg_left t2 hX0
  have p2 := mul_le_mul_of_nonneg_left t1 hX0
  have p3 := mul_le_mul_of_nonneg_right hX
   (by linarith only [t1, t2] : (0 : ℝ) ≤ 2*(2*ε+2*d))
  have q1 := mul_le_mul_of_nonneg_right d2 hB0
  have q2 := mul_le_mul_of_nonneg_right d1 hB0
  have q3 := mul_le_mul_of_nonneg_left hB2 hd0
  have q4 := mul_le_mul_of_nonneg_right h1 hB0
  have q5 := mul_nonneg h0 hB0
  rw [Nat.cast_add, add_div, abs_le]
  exact ⟨⟨by linarith only [f1, f2, s1, s2, p1, p2, p3, q1, q2, q3, hε0],
   by linarith only [f1, f2, s1, s2, p1, p2, p3, q1, q2, q3, hε0]⟩,
   by linarith only [f3, q5], by linarith only [f4, q4, hB2]⟩
include atSer_zero atSer_succ in
lemma ath_real {B r den f : ℕ} {u : ℝ} (hden : 0 < den) (hu : u = (r : ℝ)/den) (hu3 : u ≤ 1/3) (hB : 4 ≤ B)
  (ht : u^(2*f+3) ≤ 8/2^B) :
  |((2*((((r<<<B)/den)*atSer B ((((r<<<B)/den)*((r<<<B)/den))>>>B) f 0)>>>B) : ℕ) : ℝ) /
    2^B-Real.log ((1+u)/(1-u))| ≤ 34/2^B := by
 have hu0 : 0 ≤ u := by rw [hu]; positivity
 obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/2^B := ⟨_, rfl⟩
 have hε0 : 0 < ε := by rw [hε]; positivity
 have hε16 : ε ≤ 1/16 := by
  rw [hε]
  exact one_div_le_one_div_of_le (by norm_num)
   (by have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hB; linarith only [this])
 obtain ⟨uq, huq⟩ : ∃ uq : ℕ, uq = (r<<<B)/den := ⟨_, rfl⟩
 rw [← huq]
 obtain ⟨hU1, hU2⟩ : (uq : ℝ)/2^B ≤ u ∧ u-ε < (uq : ℝ)/2^B := by
  rw [huq, hε]
  exact quot_real hden (by rw [Nat.shiftLeft_eq]; push_cast; rw [hu]; ring)
 obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (uq : ℝ)/2^B := ⟨_, rfl⟩
 rw [← hU] at hU1 hU2
 have hU0 : 0 ≤ U := by rw [hU]; positivity
 obtain ⟨u2, hu2⟩ : ∃ u2 : ℕ, u2 = (uq*uq)>>>B := ⟨_, rfl⟩
 rw [← hu2]
 obtain ⟨hX1, hX2⟩ : (u2 : ℝ)/2^B ≤ U*U ∧ U*U-ε < (u2 : ℝ)/2^B := by
  rw [hu2, hε]
  exact shr_real (by push_cast; rw [hU]; field_simp)
 have huu : U*U ≤ u*u := mul_le_mul hU1 hU1 hU0 hu0
 have huu2 : u*u-U*U ≤ ε := by nlinarith only [hU1, hU2, hu3, hu0, hU0, hε0]
 have hx9 : u^2 ≤ 1/9 := by nlinarith only [hu0, hu3]
 obtain ⟨hser, -, hS2⟩ := atSer_real atSer_zero atSer_succ (ub := B) (u2 := u2) (x := u^2) (d := 2*ε)
  (by positivity) (by linarith only [hx9]) (by linarith only [hX1, huu, hx9, sq u])
  (by rw [abs_le, sq]; constructor <;> linarith only [hX1, hX2, huu, huu2, hε0]) f 0
 obtain ⟨at', hat⟩ : ∃ at' : ℕ, at' = atSer B u2 f 0 := ⟨_, rfl⟩
 rw [← hat] at hser ⊢
 obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (at' : ℝ)/2^B := ⟨_, rfl⟩
 obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ,
   Sr = ∑ t ∈ Finset.range (f+1), (u^2)^t/(2*((0+t : ℕ) : ℝ)+1) := ⟨_, rfl⟩
 rw [← hA, ← hSr, show (2 : ℝ)/2^B = 2*ε by rw [hε]; ring] at hser
 rw [← hSr] at hS2
 obtain ⟨hA1, hA2⟩ := abs_le.mp hser
 obtain ⟨hV1, hV2⟩ : (((uq*at')>>>B : ℕ) : ℝ)/2^B ≤ U*A ∧
   U*A-ε < (((uq*at')>>>B : ℕ) : ℝ)/2^B := by
  rw [hε]
  exact shr_real (by push_cast; rw [hU, hA]; field_simp)
 have hsum := Real.sum_range_sub_log_div_le (x := u) (by rw [abs_of_nonneg hu0]; linarith only [hu3]) (f+1)
 rw [show ∑ i ∈ Finset.range (f+1), u^(2*i+1)/(2*(i : ℝ)+1) = u*Sr by
   rw [hSr, Finset.mul_sum]
   exact Finset.sum_congr rfl fun t _ => by rw [Nat.zero_add, ← pow_mul, pow_succ]; ring,
  abs_of_nonneg hu0] at hsum
 rw [show 2*f+3 = 2*(f+1)+1 by ring, show (8 : ℝ)/2^B = 8*ε by rw [hε]; ring] at ht
 have htl : u^(2*(f+1)+1)/(1-u^2) ≤ 9*ε := by
  rw [div_le_iff₀ (by linarith only [hx9])]; nlinarith only [ht, hx9, hε0]
 obtain ⟨hs1, hs2⟩ := abs_le.mp hsum
 have hA0 : 0 ≤ A := by rw [hA]; positivity
 have a1 := mul_le_mul_of_nonneg_right hU1 hA0
 have a2 := mul_le_mul_of_nonneg_right hU2.le hA0
 have a3 := mul_le_mul_of_nonneg_left hA2 hu0
 have a4 := mul_le_mul_of_nonneg_left hA1 hu0
 have a5 := mul_le_mul_of_nonneg_right hu3 (by linarith only [hε0] : (0 : ℝ) ≤ 2*(2*ε+2*(2*ε)))
 have a6 := mul_le_mul_of_nonneg_left (by linarith only [hA2, hS2, hε16] : A ≤ 3) hε0.le
 rw [Nat.cast_mul, mul_div_assoc, show (34 : ℝ)/2^B = 34*ε by rw [hε]; ring, abs_le]
 constructor <;> linarith only [hV1, hV2, a1, a2, a3, a4, a5, a6, hs1, hs2, htl, hε0]
end
section
variable {atSer : ℕ → ℕ → ℕ → ℕ → ℕ}
 {logC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {ellOf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 (atSer_zero : ∀ ub u2 i : ℕ, atSer ub u2 0 i = (1<<<ub)/(2*i+1))
 (atSer_succ : ∀ ub u2 fuel i : ℕ, atSer ub u2 (fuel+1) i = (1<<<ub)/(2*i+1)+(u2*atSer ub u2 fuel (i+1))>>>ub)
 (logC_def : ∀ ln0 ln2 mc kk ser : ℕ, logC ln0 ln2 mc kk ser = (ln0<<<16+(kk*ln2)>>>32)+2*((((mc-((mc>>>kk)<<<kk))<<<96)/(((mc>>>kk)<<<(kk+1))+(mc-((mc>>>kk)<<<kk)))*atSer 96 (((((mc-((mc>>>kk)<<<kk))<<<96)/(((mc>>>kk)<<<(kk+1))+(mc-((mc>>>kk)<<<kk))))*(((mc-((mc>>>kk)<<<kk))<<<96)/(((mc>>>kk)<<<(kk+1))+(mc-((mc>>>kk)<<<kk)))))>>>96) ser 0)>>>96))
 (ellOf_def : ∀ ln0 ln2 ln2pi mc logh kk ser : ℕ, ellOf ln0 ln2 ln2pi mc logh kk ser = logC ln0 ln2 mc kk ser-(logh*ln2)>>>32-ln2pi>>>32)

include atSer_zero atSer_succ logC_def in
lemma logC_real {ln0 ln2 mc kk : ℕ} (hn0 : 4 ≤ mc>>>kk) (hkk : kk ≤ 40)
  (hln0 : |(ln0 : ℝ)/2^80-Real.log ((mc>>>kk : ℕ) : ℝ)| ≤ 1/2^80)
  (hln2 : |(ln2 : ℝ)/2^128-Real.log 2| ≤ 1/2^100) :
  |(logC ln0 ln2 mc kk 14 : ℝ)/2^96-Real.log (mc : ℝ)| ≤ 1/2^80+1/2^87 := by
 rw [logC_def]
 obtain ⟨n0, hn0d⟩ : ∃ n0 : ℕ, n0 = mc>>>kk := ⟨_, rfl⟩
 rw [← hn0d] at hn0 hln0 ⊢
 obtain ⟨r, hr⟩ : ∃ r : ℕ, r = mc-n0<<<kk := ⟨_, rfl⟩
 rw [← hr]
 have hK : 0 < 2^kk := Nat.two_pow_pos kk
 have h1 := Nat.div_add_mod mc (2^kk)
 have h2 := Nat.mod_lt mc hK
 rw [← Nat.shiftRight_eq_div_pow, ← hn0d, Nat.mul_comm] at h1
 rw [Nat.shiftLeft_eq] at hr
 have hmc : mc = n0*2^kk+r := by omega
 have hrlt : r < 2^kk := by omega
 obtain ⟨den, hden⟩ : ∃ den : ℕ, den = n0<<<(kk+1)+r := ⟨_, rfl⟩
 rw [← hden]
 have hden' : den = 2*(n0*2^kk)+r := by rw [hden, Nat.shiftLeft_eq, pow_succ]; ring
 have hden0 : 0 < den := by
  have : 0 < n0*2^kk := Nat.mul_pos (by omega) hK
  omega
 obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2*((((r<<<96)/den) *
   atSer 96 ((((r<<<96)/den)*((r<<<96)/den))>>>96) 14 0)>>>96) := ⟨_, rfl⟩
 rw [← hT]
 obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/2^96 := ⟨_, rfl⟩
 have hε0 : 0 < ε := by rw [hε]; positivity
 obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = 2^kk := ⟨_, rfl⟩
 have hKr0 : 0 < Kr := by rw [hKr]; positivity
 have hn0r : (4 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast hn0
 have hrr : (r : ℝ) < Kr := by rw [hKr]; exact_mod_cast hrlt
 have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
 have hdenr : (den : ℝ) = 2*((n0 : ℝ)*Kr)+r := by rw [hden', hKr]; push_cast; ring
 have hmcr : (mc : ℝ) = (n0 : ℝ)*Kr+r := by rw [hmc, hKr]; push_cast; ring
 have hden0r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden0
 have hnK : 4*Kr ≤ (n0 : ℝ)*Kr := mul_le_mul_of_nonneg_right hn0r hKr0.le
 obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (r : ℝ)/den := ⟨_, rfl⟩
 have hu0 : 0 ≤ u := by rw [hu]; positivity
 have hu128 : u ≤ 1/8 := by
  rw [hu, div_le_iff₀ hden0r, hdenr]; linarith only [hrr, hnK, hr0]
 have hath := ath_real atSer_zero atSer_succ (B := 96) (f := 14) hden0 hu (by linarith only [hu128]) (by norm_num)
  ((pow_le_pow_left₀ hu0 hu128 _).trans (by norm_num))
 rw [← hT, show (34 : ℝ)/2^96 = 34*ε by rw [hε]; ring] at hath
 obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Real.log ((1+u)/(1-u)) := ⟨_, rfl⟩
 rw [← hLg] at hath
 obtain ⟨hs1, hs2⟩ := abs_le.mp hath
 have hlogmc : Real.log (mc : ℝ) = Real.log (n0 : ℝ)+kk*Real.log 2+Lg := by
  have h1 : (1+u)/(1-u) = (mc : ℝ)/((n0 : ℝ)*Kr) := by
   rw [hu, hmcr, hdenr]
   have hnk : (n0 : ℝ)*Kr ≠ 0 := by positivity
   have hd' : 2*((n0 : ℝ)*Kr)+r ≠ 0 := by positivity
   field_simp
   ring_nf
  have hn0pos : (0 : ℝ) < (n0 : ℝ) := by linarith
  have hmcpos : (0 : ℝ) < (mc : ℝ) := by rw [hmcr]; positivity
  rw [hLg, h1, Real.log_div hmcpos.ne' (by positivity), Real.log_mul hn0pos.ne' hKr0.ne', hKr,
   Real.log_pow]
  ring
 obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (((kk*ln2)>>>32 : ℕ) : ℝ)/2^96 := ⟨_, rfl⟩
 have hWk := kln2_real hkk hln2
 rw [← hW, show (4 : ℝ)/2^96 = 4*ε by rw [hε]; ring] at hWk
 obtain ⟨hW1, hW2⟩ := abs_le.mp hWk
 obtain ⟨hl1, hl2⟩ := abs_le.mp hln0
 have hval : ((ln0<<<16+(kk*ln2)>>>32+T : ℕ) : ℝ)/2^96 =
   (ln0 : ℝ)/2^80+W+(T : ℝ)/2^96 := by
  rw [hW, Nat.shiftLeft_eq]
  push_cast
  field_simp
  ring_nf
 rw [hval, hlogmc]
 rw [show (1 : ℝ)/2^87 = 512*ε by rw [hε]; norm_num, abs_le]
 constructor <;> linarith only [hl1, hl2, hW1, hW2, hs1, hs2, hε0]
include atSer_zero atSer_succ logC_def ellOf_def in
lemma ell_real {ln0 ln2 ln2pi mc logh kk : ℕ} (hn0 : 4 ≤ mc>>>kk) (hkk : kk ≤ 40) (hlogh : logh ≤ 8)
  (hmc : 2^(7+logh) ≤ mc)
  (hln0 : |(ln0 : ℝ)/2^80-Real.log ((mc>>>kk : ℕ) : ℝ)| ≤ 1/2^80)
  (hln2 : |(ln2 : ℝ)/2^128-Real.log 2| ≤ 1/2^100)
  (hlnp : |(ln2pi : ℝ)/2^128-Real.log (2*Real.pi)| ≤ 1/2^67) :
  |(ellOf ln0 ln2 ln2pi mc logh kk 14 : ℝ)/2^96-Real.log ((mc : ℝ)/2^logh/(2*Real.pi))|
    ≤ 1/2^66 ∧
   5/2 ≤ (ellOf ln0 ln2 ln2pi mc logh kk 14 : ℝ)/2^96 := by
 have hC := logC_real atSer_zero atSer_succ logC_def hn0 hkk hln0 hln2
 obtain ⟨Cn, hCn⟩ : ∃ Cn : ℕ, Cn = logC ln0 ln2 mc kk 14 := ⟨_, rfl⟩
 obtain ⟨an, han⟩ : ∃ an : ℕ, an = (logh*ln2)>>>32 := ⟨_, rfl⟩
 obtain ⟨bn, hbn⟩ : ∃ bn : ℕ, bn = ln2pi>>>32 := ⟨_, rfl⟩
 have hell : ellOf ln0 ln2 ln2pi mc logh kk 14 = Cn-an-bn := by rw [hCn, han, hbn, ellOf_def]
 rw [hell]
 rw [← hCn] at hC
 obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/2^96 := ⟨_, rfl⟩
 have hε0 : 0 < ε := by rw [hε]; positivity
 have hP : (0 : ℝ) < 2^96 := by positivity
 obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = (Cn : ℝ)/2^96 := ⟨_, rfl⟩
 obtain ⟨a, had⟩ : ∃ a : ℝ, a = (an : ℝ)/2^96 := ⟨_, rfl⟩
 obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = (bn : ℝ)/2^96 := ⟨_, rfl⟩
 rw [← hCd] at hC
 obtain ⟨e3, he3⟩ : ∃ e3 : ℝ, e3 = (ln2pi : ℝ)/2^128-Real.log (2*Real.pi) := ⟨_, rfl⟩
 rw [← he3] at hlnp
 have ha := kln2_real (by omega : logh ≤ 40) hln2
 rw [← han, ← had, show (4 : ℝ)/2^96 = 4*ε by rw [hε]; ring] at ha
 obtain ⟨ha2, ha1⟩ := abs_le.mp ha
 obtain ⟨hb1, hb2⟩ : b ≤ Real.log (2*Real.pi)+e3 ∧ Real.log (2*Real.pi)+e3-ε < b := by
  rw [hbd, hbn, hε]
  exact shr_real (by rw [he3]; field_simp; ring)
 obtain ⟨hp1, hp2⟩ := abs_le.mp hlnp
 obtain ⟨hC1, hC2⟩ := abs_le.mp hC
 have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
 have hpi4 := Real.pi_le_four
 have hpi0 := Real.pi_pos
 have hl2p : Real.log (2*Real.pi) ≤ 3*Real.log 2 := by
  have h1 : Real.log (2*Real.pi) ≤ Real.log (2^3) :=
   Real.log_le_log (by positivity) (by norm_num; linarith only [hpi4])
  rw [Real.log_pow] at h1
  exact_mod_cast h1
 have hmcr : (2 : ℝ)^(7+logh) ≤ (mc : ℝ) := by exact_mod_cast hmc
 have hmcpos : (0 : ℝ) < (mc : ℝ) := lt_of_lt_of_le (by positivity) hmcr
 have hlmc : (7+(logh : ℝ))*Real.log 2 ≤ Real.log (mc : ℝ) := by
  have h1 := Real.log_le_log (by positivity) hmcr
  rw [Real.log_pow] at h1
  push_cast at h1
  exact h1
 have hsplit : Real.log ((mc : ℝ)/2^logh/(2*Real.pi)) =
   Real.log (mc : ℝ)-logh*Real.log 2-Real.log (2*Real.pi) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_div hmcpos.ne' (by positivity),
   Real.log_pow]
 have hnum : (1 : ℝ)/2^80+1/2^87+4*ε+1/2^67 ≤ 1/1000 := by rw [hε]; norm_num
 have h52 : 5/2 ≤ C-a-b := by
  linarith only [hC1, ha1, hb1, hlmc, hl2p, hp2, hlog2, hnum]
 have hab' : an+bn ≤ Cn := by
  have h1 : a+b ≤ C := by linarith only [h52]
  rw [had, hbd, hCd, ← add_div, div_le_div_iff_of_pos_right hP] at h1
  exact_mod_cast h1
 rw [Nat.sub_sub, Nat.cast_sub hab', Nat.cast_add, sub_div, add_div, ← sub_sub, ← hCd, ← had, ← hbd, hsplit]
 have h66 : (1 : ℝ)/2^80+1/2^87+4*ε+ε+1/2^67 ≤ 1/2^66 := by
  rw [hε]; norm_num
 refine ⟨?_, h52⟩
 rw [abs_le]
 constructor <;> linarith only [hC1, hC2, ha1, ha2, hb1, hb2, hp1, hp2, h66]
end
section
variable {th1Of : ℕ → ℕ → ℕ → ℕ}
 (th1Of_def : ∀ ell mc logh : ℕ, th1Of ell mc logh = ell>>>17-(1<<<(80+2*logh))/(48*(mc*mc)))

include th1Of_def in
lemma th1_real {ell mc logh : ℕ} {ℓ tc : ℝ} (htc : tc = (mc : ℝ)/2^logh) (htc1 : 128 ≤ tc)
  (hE : |(ell : ℝ)/2^96-ℓ| ≤ 1/2^66) (hE2 : 5/2 ≤ (ell : ℝ)/2^96) (hℓ : ℓ ≤ 20) :
  th1Of ell mc logh ≤ 11*2^80 ∧
  |(th1Of ell mc logh : ℝ)/2^80-(ℓ/2-1/(48*tc^2))| ≤ 1/2^66 := by
 rw [th1Of_def]
 obtain ⟨x, hx⟩ : ∃ x : ℕ, x = ell>>>17 := ⟨_, rfl⟩
 obtain ⟨y, hy⟩ : ∃ y : ℕ, y = (1<<<(80+2*logh))/(48*(mc*mc)) := ⟨_, rfl⟩
 rw [← hx, ← hy]
 obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = (ell : ℝ)/2^96 := ⟨_, rfl⟩
 rw [← hEd] at hE hE2
 obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1/2^80 := ⟨_, rfl⟩
 have hP : (0 : ℝ) < 2^80 := by positivity
 have hδP : δ*2^80 = 1 := by rw [hδ]; field_simp
 have hL0 : (0 : ℝ) < 2^logh := by positivity
 have htc0 : 0 < tc := by linarith
 have hmcr' : (mc : ℝ) = tc*2^logh := by rw [htc]; field_simp
 have hmcn : 0 < mc := by
  have : (0 : ℝ) < (mc : ℝ) := by rw [hmcr']; positivity
  exact_mod_cast this
 obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1/(48*tc^2) := ⟨_, rfl⟩
 rw [← hQ]
 have hQ0 : 0 < Q := by rw [hQ]; positivity
 have hQ1 : Q ≤ 1/48 := by
  rw [hQ]
  apply one_div_le_one_div_of_le (by norm_num)
  have := one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ tc by linarith only [htc1])
  linarith only [this]
 obtain ⟨Xr, hXr⟩ : ∃ Xr : ℝ, Xr = (x : ℝ)/2^80 := ⟨_, rfl⟩
 have ex : (x : ℝ) = Xr*2^80 := by rw [hXr]; field_simp
 have hXb : Xr ≤ E/2 ∧ E/2-δ < Xr := by
  rw [hXr, hx, hδ]
  exact shr_real (by rw [hEd]; field_simp)
 have hYb := quot_real (num := 1<<<(80+2*logh)) (den := 48*(mc*mc)) (p := 80) (Q := Q)
  (by positivity) (by
   rw [Nat.shiftLeft_eq, Nat.one_mul]; push_cast
   rw [hQ, hmcr', pow_add, pow_mul']; field_simp)
 rw [← hy, ← hδ] at hYb
 obtain ⟨Yr, hYr⟩ : ∃ Yr : ℝ, Yr = (y : ℝ)/2^80 := ⟨_, rfl⟩
 rw [← hYr] at hYb
 have ey : (y : ℝ) = Yr*2^80 := by rw [hYr]; field_simp
 obtain ⟨hX1, hX2⟩ := hXb
 obtain ⟨hY1, hY2⟩ := hYb
 have hδs : δ ≤ 1/1000 := by rw [hδ]; norm_num
 have hsum : y ≤ x := by
  have h1 : (y : ℝ) ≤ (x : ℝ) := by
   rw [ex, ey]
   exact mul_le_mul_of_nonneg_right (by linarith only [hY1, hQ1, hX2, hE2, hδs]) hP.le
  exact_mod_cast h1
 have hcast : ((x-y : ℕ) : ℝ)/2^80 = Xr-Yr := by
  rw [Nat.cast_sub hsum, hXr, hYr]; ring
 obtain ⟨hE1, hE2'⟩ := abs_le.mp hE
 have h66 : (1 : ℝ)/2^66/2+2*δ ≤ 1/2^66 := by rw [hδ]; norm_num
 have h66s : (1 : ℝ)/2^66 ≤ 1/1000 := by norm_num
 constructor
 ·
  have h1 : ((x-y : ℕ) : ℝ) ≤ 11*2^80 := by
   have h2 : ((x-y : ℕ) : ℝ) = (Xr-Yr)*2^80 := by rw [← hcast]; field_simp
   rw [h2]
   exact mul_le_mul_of_nonneg_right (by linarith only [hX1, hE2', hℓ, h66s, hY2, hQ0, hδs]) hP.le
  exact_mod_cast h1
 ·
  rw [hcast, abs_le]
  constructor <;> linarith only [hX1, hX2, hY1, hY2, hE1, hE2', h66]
end
section
variable {th0Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 (th0Of_def : ∀ ell inv2pi mc logh : ℕ, th0Of ell inv2pi mc logh = ((((mc*ell)>>>(logh+1)+(1<<<(96+logh))/(48*mc)-mc<<<(95-logh))*inv2pi)>>>172+((1<<<52)-(1<<<48)))&&&((1<<<52)-1))

include th0Of_def in
set_option maxHeartbeats 1000000 in
lemma th0_real {ell inv2pi mc logh : ℕ} {ℓ tc : ℝ} (htc : tc = (mc : ℝ)/2^logh) (htc1 : 128 ≤ tc)
  (hE : |(ell : ℝ)/2^96-ℓ| ≤ 1/2^66) (hE2 : 5/2 ≤ (ell : ℝ)/2^96)
  (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70) (hlogh : logh ≤ 8) :
  th0Of ell inv2pi mc logh < 2^52 ∧
  ∃ k : ℤ, |(th0Of ell inv2pi mc logh : ℝ)/2^52+k -
    (tc*ℓ/2-tc/2+1/(48*tc)-Real.pi/8)/(2*Real.pi)|
   ≤ 1/2^52+(tc/2^67+5/2^96)/5 + |tc*ℓ/2-tc/2+1/(48*tc)| / 2^70 := by
 rw [th0Of_def]
 obtain ⟨a1, ha1⟩ : ∃ a1 : ℕ, a1 = (mc*ell)>>>(logh+1) := ⟨_, rfl⟩
 obtain ⟨a3, ha3⟩ : ∃ a3 : ℕ, a3 = (1<<<(96+logh))/(48*mc) := ⟨_, rfl⟩
 obtain ⟨a2, ha2⟩ : ∃ a2 : ℕ, a2 = mc<<<(95-logh) := ⟨_, rfl⟩
 rw [← ha1, ← ha3, ← ha2]
 obtain ⟨R, hR⟩ : ∃ R : ℕ, R = a1+a3-a2 := ⟨_, rfl⟩
 rw [← hR]
 obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = (R*inv2pi)>>>172 := ⟨_, rfl⟩
 rw [← hY]
 have e52 : (1<<<52 : ℕ) = 2^52 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
 have e48 : (1<<<48 : ℕ) = 2^48 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
 rw [e52, e48, Nat.and_two_pow_sub_one_eq_mod]
 obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = Y+(2^52-2^48) := ⟨_, rfl⟩
 rw [← hZ]
 refine ⟨Nat.mod_lt _ (Nat.two_pow_pos 52), ?_⟩
 obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = (ell : ℝ)/2^96 := ⟨_, rfl⟩
 rw [← hEd] at hE hE2
 obtain ⟨eI, heI⟩ : ∃ eI : ℝ, eI = (inv2pi : ℝ)/2^128-1/(2*Real.pi) := ⟨_, rfl⟩
 rw [← heI] at hI
 obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/2^96 := ⟨_, rfl⟩
 have hε0 : 0 < ε := by rw [hε]; positivity
 have hP : (0 : ℝ) < 2^96 := by positivity
 have hεP : ε*2^96 = 1 := by rw [hε]; field_simp
 have hL0 : (0 : ℝ) < 2^logh := by positivity
 have htc0 : 0 < tc := by linarith
 have hmcr : (mc : ℝ) = tc*2^logh := by rw [htc]; field_simp
 have hmcpos : 0 < mc := by
  have : (0 : ℝ) < (mc : ℝ) := by rw [hmcr]; positivity
  exact_mod_cast this
 obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = (a1 : ℝ)/2^96 := ⟨_, rfl⟩
 have ea1 : (a1 : ℝ) = A1*2^96 := by rw [hA1]; field_simp
 have hA1b : A1 ≤ tc*E/2 ∧ tc*E/2-ε < A1 := by
  rw [hA1, ha1, hε]
  exact shr_real (by push_cast; rw [hmcr, hEd, pow_succ]; field_simp)
 obtain ⟨Q3, hQ3⟩ : ∃ Q3 : ℝ, Q3 = 1/(48*tc) := ⟨_, rfl⟩
 have hQ30 : 0 ≤ Q3 := by rw [hQ3]; positivity
 have h3b := quot_real (num := 1<<<(96+logh)) (den := 48*mc) (p := 96) (Q := Q3)
  (by positivity) (by
   rw [Nat.shiftLeft_eq, Nat.one_mul]; push_cast
   rw [hQ3, hmcr, pow_add]; field_simp)
 rw [← ha3, ← hε] at h3b
 obtain ⟨A3, hA3⟩ : ∃ A3 : ℝ, A3 = (a3 : ℝ)/2^96 := ⟨_, rfl⟩
 rw [← hA3] at h3b
 have ea3 : (a3 : ℝ) = A3*2^96 := by rw [hA3]; field_simp
 have ea2 : (a2 : ℝ) = tc/2*2^96 := by
  rw [ha2, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hmcr]
  have h1 : (2 : ℝ)^96 = 2^(95-logh)*2^logh*2 := by
   rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [h1]; ring
 obtain ⟨hA11, hA12⟩ := hA1b
 obtain ⟨hA31, hA32⟩ := h3b
 have hεs : ε ≤ 1/1000 := by rw [hε]; norm_num
 have hTE : tc*(5/2) ≤ tc*E := mul_le_mul_of_nonneg_left hE2 htc0.le
 have hsub : a2 ≤ a1+a3 := by
  have h1 : (a2 : ℝ) ≤ ((a1+a3 : ℕ) : ℝ) := by
   push_cast
   rw [ea1, ea2, ea3, ← add_mul]
   exact mul_le_mul_of_nonneg_right (by linarith only [hA12, hTE, hA32, hQ30, hεs, htc1]) hP.le
  exact_mod_cast h1
 obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = (R : ℝ)/2^96 := ⟨_, rfl⟩
 have hRval : Rr = A1+A3-tc/2 := by
  rw [hRr, hR, Nat.cast_sub hsub]
  push_cast
  rw [ea1, ea2, ea3]; field_simp
 obtain ⟨G, hG⟩ : ∃ G : ℝ, G = tc*ℓ/2-tc/2+1/(48*tc) := ⟨_, rfl⟩
 rw [← hG]
 rw [← hQ3] at hG
 obtain ⟨hE1, hE2'⟩ := abs_le.mp hE
 have hTl : |tc*E/2-tc*ℓ/2| ≤ tc/2^67 := by
  have h1 : tc*E/2-tc*ℓ/2 = tc/2*(E-ℓ) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by linarith only [htc0])]
  calc
   tc/2 * |E-ℓ| ≤ tc/2*(1/2^66) := mul_le_mul_of_nonneg_left hE (by linarith only [htc0])
   _ = tc/2^67 := by rw [show (2 : ℝ)^67 = 2*2^66 by norm_num]; field_simp
 obtain ⟨hTl1, hTl2⟩ := abs_le.mp hTl
 have hRG : |Rr-G| ≤ tc/2^67+5*ε := by
  rw [hRval, hG, abs_le]; constructor <;> linarith only [hA11, hA12, hA31, hA32, hTl1, hTl2, hε0]
 obtain ⟨I, hId⟩ : ∃ I : ℝ, I = (inv2pi : ℝ)/2^128 := ⟨_, rfl⟩
 have hIe : I = 1/(2*Real.pi)+eI := by rw [heI, hId]; ring
 have hpi := Real.pi_gt_three
 have hinv : 1/(2*Real.pi) ≤ 1/6 := by
  apply one_div_le_one_div_of_le (by norm_num); linarith only [hpi]
 have hinv0 : (0 : ℝ) < 1/(2*Real.pi) := by positivity
 obtain ⟨hI1, hI2⟩ := abs_le.mp hI
 have h70 : (1 : ℝ)/2^70 ≤ 1/100 := by norm_num
 have hIabs : |I| ≤ 1/5 := by rw [hIe, abs_le]; constructor <;> linarith only [hinv, hinv0, hI1, hI2, h70]
 have hP52 : (0 : ℝ) < 2^52 := by positivity
 obtain ⟨Yr, hYr⟩ : ∃ Yr : ℝ, Yr = (Y : ℝ)/2^52 := ⟨_, rfl⟩
 have eY : (Y : ℝ) = Yr*2^52 := by rw [hYr]; field_simp
 have hYb : Yr ≤ Rr*I ∧ Rr*I-1/2^52 < Yr := by
  rw [hYr, hY]
  exact shr_real (by push_cast; rw [hRr, hId]; field_simp)
 obtain ⟨hY1, hY2⟩ := hYb
 have hRI : |Rr*I-G/(2*Real.pi)| ≤ (tc/2^67+5*ε)/5 + |G| / 2^70 := by
  have h1 : Rr*I-G/(2*Real.pi) = (Rr-G)*I+G*eI := by rw [hIe]; ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  ·
   rw [abs_mul]
   calc
    |Rr-G| * |I| ≤ (tc/2^67+5*ε)*(1/5) :=
     mul_le_mul hRG hIabs (abs_nonneg _) (by positivity)
    _ = (tc/2^67+5*ε)/5 := by ring
  ·
   rw [abs_mul]
   calc
    |G| * |eI| ≤ |G| * (1/2^70) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    _ = |G| / 2^70 := by ring
 obtain ⟨hRI1, hRI2⟩ := abs_le.mp hRI
 obtain ⟨qz, hqz⟩ : ∃ qz : ℕ, qz = Z/2^52 := ⟨_, rfl⟩
 obtain ⟨fz, hfz⟩ : ∃ fz : ℕ, fz = Z%2^52 := ⟨_, rfl⟩
 have hdm := Nat.div_add_mod Z (2^52)
 rw [← hqz, ← hfz] at hdm
 rw [← hfz]
 have hZr : (Z : ℝ) = (Y : ℝ)+15/16*2^52 := by
  rw [hZ]
  push_cast
  norm_num
 have hdmr : ((2^52*qz+fz : ℕ) : ℝ) = (Z : ℝ) := by rw [hdm]
 rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hZr, eY] at hdmr
 refine ⟨(qz : ℤ)-1, ?_⟩
 have hval : (fz : ℝ)/2^52+(((qz : ℤ)-1 : ℤ) : ℝ) = Yr-1/16 := by
  push_cast
  field_simp
  linarith only [hdmr]
 have htarget : (G-Real.pi/8)/(2*Real.pi) = G/(2*Real.pi)-1/16 := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring
 rw [hval, htarget, show (5 : ℝ)/2^96 = 5*ε by rw [hε]; ring, abs_le]
 constructor <;> linarith only [hY1, hY2, hRI1, hRI2]
end
section
variable {lane : ℕ → ℕ → ℕ}

lemma table_mono {tab N : ℕ}
  (htab : ∀ n, 1 ≤ n → n ≤ N →
   |((lane tab (n-1)%2^96 : ℕ) : ℝ)/2^80-Real.log (n : ℝ)| ≤ 1/2^80 ∧
   |((lane tab (n-1)/2^96 : ℕ) : ℝ)/2^80-1 / √(n : ℝ)| ≤ 1/2^80) (hN : 1 ≤ N) :
  ∀ j < N, lane tab j%2^96 ≤ lane tab (N-1)%2^96+2 := by
 intro j hj
 have h1 := (htab (j+1) (by omega) (by omega)).1
 have h2 := (htab N hN le_rfl).1
 rw [Nat.add_sub_cancel] at h1
 have hlog : Real.log ((j+1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
  apply Real.log_le_log
  ·
   exact_mod_cast Nat.succ_pos j
  ·
   exact_mod_cast hj
 obtain ⟨a1, a2⟩ := abs_le.mp h1
 obtain ⟨b1, b2⟩ := abs_le.mp h2
 have hP : (0 : ℝ) < 2^80 := by positivity
 have h3 : ((lane tab j%2^96 : ℕ) : ℝ)/2^80 ≤
   (((lane tab (N-1)%2^96 : ℕ) : ℝ)+2)/2^80 := by
  rw [add_div]
  have : (2 : ℝ)/2^80 = 2*(1/2^80) := by ring
  linarith
 have h4 := (div_le_div_iff_of_pos_right hP).mp h3
 exact_mod_cast h4
end
section
variable {ones : ℕ → ℕ → ℕ}
 {cD : ℕ → ℕ → ℕ → ℕ}
 {cS : ℕ → ℕ → ℕ → ℕ}
 {rstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ}
 {rotN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ → ℕ × ℕ}
 {roundRow : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {atSer : ℕ → ℕ → ℕ → ℕ → ℕ}
 {logC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {ellOf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {th0Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {th1Of : ℕ → ℕ → ℕ → ℕ}
 {lane : ℕ → ℕ → ℕ}
 {rotRound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ}
 {cseeds : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ}
 {seedOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
 (ones_def : ∀ pw N : ℕ, ones pw N = (1<<<(pw*N)-1)/(1<<<pw-1))
 (rstep_def : ∀ (q on lmask twoB full dq sq f k : ℕ) (st : ℕ × ℕ), rstep q on lmask twoB full dq sq f k st = (st.1+((f>>>k)&&&on)*(2*(dq+sq))-((((st.1*dq+st.2*sq)>>>q)&&&lmask)&&&(((f>>>k)&&&on)*full)), st.2+((((st.1*sq+(twoB-st.2)*dq)>>>q)&&&lmask)&&&(((f>>>k)&&&on)*full))-((f>>>k)&&&on)*(2*(dq+sq))))
 (rotN_zero : ∀ (q on lmask twoB full ds cw P f : ℕ) (st : ℕ × ℕ), rotN q on lmask twoB full ds cw P f st 0 = st)
 (rotN_succ : ∀ (q on lmask twoB full ds cw P f : ℕ) (st : ℕ × ℕ) (k : ℕ), rotN q on lmask twoB full ds cw P f st (k+1) = rstep q on lmask twoB full (cD ds cw (P-k)) (cS ds cw (P-k)) f k (rotN q on lmask twoB full ds cw P f st k))
 (roundRow_def : ∀ q fr wd on v : ℕ, roundRow q fr wd on v = ((v+on*(1<<<(q-fr-1)))>>>(q-fr))&&&(on*(1<<<wd-1)))
 (atSer_zero : ∀ ub u2 i : ℕ, atSer ub u2 0 i = (1<<<ub)/(2*i+1))
 (atSer_succ : ∀ ub u2 fuel i : ℕ, atSer ub u2 (fuel+1) i = (1<<<ub)/(2*i+1)+(u2*atSer ub u2 fuel (i+1))>>>ub)
 (logC_def : ∀ ln0 ln2 mc kk ser : ℕ, logC ln0 ln2 mc kk ser = (ln0<<<16+(kk*ln2)>>>32)+2*((((mc-((mc>>>kk)<<<kk))<<<96)/(((mc>>>kk)<<<(kk+1))+(mc-((mc>>>kk)<<<kk)))*atSer 96 (((((mc-((mc>>>kk)<<<kk))<<<96)/(((mc>>>kk)<<<(kk+1))+(mc-((mc>>>kk)<<<kk))))*(((mc-((mc>>>kk)<<<kk))<<<96)/(((mc>>>kk)<<<(kk+1))+(mc-((mc>>>kk)<<<kk)))))>>>96) ser 0)>>>96))
 (ellOf_def : ∀ ln0 ln2 ln2pi mc logh kk ser : ℕ, ellOf ln0 ln2 ln2pi mc logh kk ser = logC ln0 ln2 mc kk ser-(logh*ln2)>>>32-ln2pi>>>32)
 (th0Of_def : ∀ ell inv2pi mc logh : ℕ, th0Of ell inv2pi mc logh = ((((mc*ell)>>>(logh+1)+(1<<<(96+logh))/(48*mc)-mc<<<(95-logh))*inv2pi)>>>172+((1<<<52)-(1<<<48)))&&&((1<<<52)-1))
 (th1Of_def : ∀ ell mc logh : ℕ, th1Of ell mc logh = ell>>>17-(1<<<(80+2*logh))/(48*(mc*mc)))
 (lane_def : ∀ v i : ℕ, lane v i = (v>>>(192*i))&&&(1<<<192-1))
 (rotRound_def : ∀ ds on fr P f start : ℕ, rotRound ds on fr P f start = (roundRow 80 fr (fr+2) on (rotN 80 on (on*(2^(192-80 : ℕ)-1)) (on*2^(80+2 : ℕ)) (2^(192 : ℕ)-1) ds 96 P f (start, on*2^(80+1 : ℕ)) P).1, roundRow 80 fr (fr+2) on (rotN 80 on (on*(2^(192-80 : ℕ)-1)) (on*2^(80+2 : ℕ)) (2^(192 : ℕ)-1) ds 96 P f (start, on*2^(80+1 : ℕ)) P).2))
 (cseeds_def : ∀ tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh : ℕ, cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh = (rotRound ds (ones 192 N) fr 52 (((ones 192 N*(th0Of (ellOf (lane tab (mc>>>kk-1)&&&((1<<<96)-1)) ln2 ln2pi mc logh kk ser) inv2pi mc logh+2^(52 : ℕ)))-(((((tab%(1<<<(192*N)))&&&(ones 192 N*((1<<<96)-1)))*((mc*inv2pi)>>>(72+logh)))>>>84)&&&(ones 192 N*(2^(52 : ℕ)-1))))&&&(ones 192 N*(2^(52 : ℕ)-1))) ((((tab%(1<<<(192*N)))>>>96)&&&(ones 192 N*((1<<<96)-1)))+ones 192 N*2^(80+1 : ℕ)), (((ones 192 N*(th1Of (ellOf (lane tab (mc>>>kk-1)&&&((1<<<96)-1)) ln2 ln2pi mc logh kk ser) mc logh+fsh)-((tab%(1<<<(192*N)))&&&(ones 192 N*((1<<<96)-1))))*((hn*inv2pi)>>>(50+logh)))>>>86)&&&(ones 192 N*(2^(72 : ℕ)-1))))
 (seedOK_def : ∀ tab ln2 ln2pi mc hn logh N fr kk ser fsh : ℕ, seedOK tab ln2 ln2pi mc hn logh N fr kk ser fsh = (decide (ser = 14) && decide (logh ≤ 8) && decide (fr ≤ 40) && decide (hn ≤ 2^(2+logh)) && decide (2^(7+logh) ≤ mc) && decide (mc ≤ 2^(25+logh)) && decide (1 ≤ N) && decide (N ≤ 4096) && decide (kk ≤ 40) && decide (4 ≤ mc>>>kk) && decide (mc>>>kk ≤ N) && decide (fsh ≤ 2^(80 : ℕ)) && decide (lane tab (N-1)%2^(96 : ℕ)+2 ≤ th1Of (ellOf (lane tab (mc>>>kk-1)&&&((1<<<96)-1)) ln2 ln2pi mc logh kk ser) mc logh+fsh)))

include ones_def rstep_def rotN_zero rotN_succ roundRow_def atSer_zero atSer_succ logC_def ellOf_def th0Of_def th1Of_def lane_def rotRound_def cseeds_def seedOK_def in
theorem cseeds_spec {tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh : ℕ} {tc H : ℝ}
  (htab : ∀ n, 1 ≤ n → n ≤ N →
   |((lane tab (n-1)%2^96 : ℕ) : ℝ)/2^80-Real.log (n : ℝ)| ≤ 1/2^80 ∧
   |((lane tab (n-1)/2^96 : ℕ) : ℝ)/2^80-1 / √(n : ℝ)| ≤ 1/2^80)
  (hds : ∀ b, 1 ≤ b → b ≤ 72 →
   |(cD ds 96 b : ℝ)-2^80*(1-Real.cos (2*Real.pi/2^b))| ≤ 1 ∧
   |(cS ds 96 b : ℝ)-2^80*Real.sin (2*Real.pi/2^b)| ≤ 1 ∧
   cD ds 96 b ≤ 2^(80+1) ∧ cS ds 96 b ≤ 2^80)
  (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70)
  (hl2 : |(ln2 : ℝ)/2^128-Real.log 2| ≤ 1/2^100)
  (hlp : |(ln2pi : ℝ)/2^128-Real.log (2*Real.pi)| ≤ 1/2^67)
  (hok : seedOK tab ln2 ln2pi mc hn logh N fr kk ser fsh = true)
  (htc : tc = (mc : ℝ)/2^logh) (hH : H = (hn : ℝ)/2^logh) :
  ∀ n : ℕ, 1 ≤ n → n ≤ N →
   |(lane (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).1.1 (n-1) : ℝ)-2^(fr+1)-2^fr *
     (Real.cos (tc/2*Real.log (tc/(2*Real.pi))-tc/2-Real.pi/8+1/(48*tc)-tc*Real.log (n : ℝ)) / √(n : ℝ))| ≤ 5 ∧
   |(lane (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).1.2 (n-1) : ℝ)-2^(fr+1)-2^fr *
     (Real.sin (tc/2*Real.log (tc/(2*Real.pi))-tc/2-Real.pi/8+1/(48*tc)-tc*Real.log (n : ℝ)) / √(n : ℝ))| ≤ 5 ∧
   lane (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).2 (n-1) < 2^72 ∧
   ∃ k : ℤ, |(lane (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).2 (n-1) : ℝ)/2^72+k -
     H*(Real.log (tc/(2*Real.pi))/2-1/(48*tc^2)+(fsh : ℝ)/2^80-Real.log (n : ℝ)) /
      (2*Real.pi)|
    ≤ 1/2^64 := by
 obtain ⟨sstepC, sstepC_def⟩ : ∃ sstepC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
   (∀ q dq sq β c s : ℕ, sstepC q dq sq β c s = c+β*(2*(dq+sq))-β*((c*dq+s*sq)/2^q)) :=
  ⟨fun (q dq sq β c s : ℕ) => c+β*(2*(dq+sq))-β*((c*dq+s*sq)/2^q),
   fun _ _ _ _ _ _ => rfl⟩
 obtain ⟨sstepS, sstepS_def⟩ : ∃ sstepS : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
   (∀ q dq sq β c s : ℕ, sstepS q dq sq β c s = s+β*((c*sq+(2^(q+2)-s)*dq)/2^q)-β*(2*(dq+sq))) :=
  ⟨fun (q dq sq β c s : ℕ) => s+β*((c*sq+(2^(q+2)-s)*dq)/2^q)-β*(2*(dq+sq)),
   fun _ _ _ _ _ _ => rfl⟩
 obtain ⟨srotN, srotN_zero, srotN_succ⟩ : ∃ srotN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ,
   (∀ q ds cw P f c0 s0 : ℕ, srotN q ds cw P f c0 s0 0 = (c0, s0)) ∧
   (∀ q ds cw P f c0 s0 k : ℕ, srotN q ds cw P f c0 s0 (k+1) =
   (sstepC q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2)
     (srotN q ds cw P f c0 s0 k).1 (srotN q ds cw P f c0 s0 k).2,
    sstepS q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2)
     (srotN q ds cw P f c0 s0 k).1 (srotN q ds cw P f c0 s0 k).2)) :=
  ⟨fun q ds cw P f c0 s0 m => Nat.rec (c0, s0)
    (fun k ih => (sstepC q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2) ih.1 ih.2,
     sstepS q (cD ds cw (P-k)) (cS ds cw (P-k)) (f/2^k%2) ih.1 ih.2)) m,
   fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
 rw [seedOK_def] at hok
 simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hser, hlogh⟩, hfr⟩, hH4⟩, hmlo⟩, hmhi⟩, hN1⟩, hN⟩, hkk⟩, hn0lo⟩, hn0hi⟩, hF⟩, hth⟩ := hok
 subst hser
 rw [cseeds_def]
 dsimp only
 obtain ⟨ln0, hln0d⟩ : ∃ ln0 : ℕ, ln0 = lane tab (mc>>>kk-1)&&&((1<<<96)-1) := ⟨_, rfl⟩
 rw [← hln0d] at hth ⊢
 have hln0 : |(ln0 : ℝ)/2^80-Real.log ((mc>>>kk : ℕ) : ℝ)| ≤ 1/2^80 := by
  rw [hln0d, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact (htab _ (by omega) hn0hi).1
 obtain ⟨hE, hE2⟩ := ell_real atSer_zero atSer_succ logC_def ellOf_def hn0lo hkk hlogh hmlo hln0 hl2 hlp
 obtain ⟨ell, hell⟩ : ∃ ell : ℕ, ell = ellOf ln0 ln2 ln2pi mc logh kk 14 := ⟨_, rfl⟩
 rw [← hell] at hE hE2 hth ⊢
 rw [← htc] at hE
 obtain ⟨htlo, hthi⟩ := tc_bounds htc hmlo hmhi
 have hℓ20 := ell_le htlo hthi
 have hℓ2 := two_le_ell hE hE2
 have hTH1 := th1_real th1Of_def htc htlo hE hE2 hℓ20
 have hTH0 := th0_real th0Of_def htc htlo hE hE2 hI hlogh
 obtain ⟨hH0, hH4r⟩ := H_bounds hH hH4
 have hS1 := sc_real (k := 72) (p := 56) hI rfl (by norm_num) htc (hthi.trans (by norm_num))
 have hG1 := sc_real (k := 50) (p := 78) hI rfl (by norm_num) hH (hH4r.trans (by norm_num))
 obtain ⟨hσ0, hσ6⟩ := sigma_bounds (le_trans (by norm_num) htlo)
 obtain ⟨hL, hA⟩ := table_rows ones_def lane_def (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => rfl) tab N
 have hTL := table_lanes lane_def (fun _ _ _ => rfl) htab
 have hMono := table_mono htab hN1
 intro n hn1 hnN
 have hj : n-1 < N := by omega
 have hnc : ((n-1+1 : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.sub_add_cancel hn1]
 obtain ⟨hlog0, hlog85⟩ := log_n_bounds hn1 (hnN.trans hN)
 have hxy := seed_xy ones_def rstep_def rotN_zero rotN_succ roundRow_def lane_def rotRound_def (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => rfl) sstepC_def sstepS_def (fun _ _ _ _ _ _ => Iff.rfl) srotN_zero srotN_succ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (σ := tc/(2*Real.pi))
  (θ := (tc*Real.log (tc/(2*Real.pi))/2-tc/2+1/(48*tc)-Real.pi/8)/(2*Real.pi))
  (by omega : fr < 80) hL hA (fun j hj => (hTL j hj).1) (fun j hj => (hTL j hj).2) hds
  hS1.1 hS1.2 hσ0 hTH0.1 hTH0.2 (n-1) hj
 have hth1r : |((th1Of ell mc logh+fsh : ℕ) : ℝ)/2^80 -
   (Real.log (tc/(2*Real.pi))/2-1/(48*tc^2)+(fsh : ℝ)/2^80)| ≤ 1/2^66 := by
  rw [Nat.cast_add, add_div, add_sub_add_right_eq_sub]; exact hTH1.2
 have hw := seed_w ones_def lane_def (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => rfl) (γ := H/(2*Real.pi)) hL
  (fun j hj => ⟨(hMono j hj).trans hth, (hTL j hj).1.2⟩)
  (lt_of_le_of_lt (Nat.add_le_add hTH1.1 hF) (by norm_num)) hth1r hG1.1 hG1.2
  (div_nonneg hH0 (by positivity)) (n-1) hj
 rw [hnc] at hxy hw
 rw [turn_arg] at hxy
 have hnum := xy_num (L := Real.log (n : ℝ)) hfr (le_trans (by norm_num) htlo) hthi
  (G_abs htlo hℓ2 hℓ20) hσ6 hlog85
 have e : tc/2*Real.log (tc/(2*Real.pi))-tc/2-Real.pi/8+1/(48*tc)-tc*Real.log (n : ℝ) =
   tc*Real.log (tc/(2*Real.pi))/2-tc/2+1/(48*tc)-Real.pi/8-tc*Real.log (n : ℝ) := by
  ring
 rw [e]
 obtain ⟨hw1, k, hk⟩ := hw
 refine ⟨hxy.1.trans hnum, hxy.2.trans hnum, hw1, k, ?_⟩
 rw [mul_div_right_comm]
 exact hk.trans (w_num hH0 hH4r (tau_abs htlo hℓ2 hℓ20 hlog0 hlog85 hF))
end
section
variable {ones : ℕ → ℕ → ℕ}
 {rotN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ → ℕ × ℕ}
 {roundRow : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {ellOf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {th0Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {th1Of : ℕ → ℕ → ℕ → ℕ}
 {lane : ℕ → ℕ → ℕ}
 {rotRound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ}
 {cseeds : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ}
 (ones_def : ∀ pw N : ℕ, ones pw N = (1<<<(pw*N)-1)/(1<<<pw-1))
 (roundRow_def : ∀ q fr wd on v : ℕ, roundRow q fr wd on v = ((v+on*(1<<<(q-fr-1)))>>>(q-fr))&&&(on*(1<<<wd-1)))
 (lane_def : ∀ v i : ℕ, lane v i = (v>>>(192*i))&&&(1<<<192-1))
 (rotRound_def : ∀ ds on fr P f start : ℕ, rotRound ds on fr P f start = (roundRow 80 fr (fr+2) on (rotN 80 on (on*(2^(192-80 : ℕ)-1)) (on*2^(80+2 : ℕ)) (2^(192 : ℕ)-1) ds 96 P f (start, on*2^(80+1 : ℕ)) P).1, roundRow 80 fr (fr+2) on (rotN 80 on (on*(2^(192-80 : ℕ)-1)) (on*2^(80+2 : ℕ)) (2^(192 : ℕ)-1) ds 96 P f (start, on*2^(80+1 : ℕ)) P).2))
 (cseeds_def : ∀ tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh : ℕ, cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh = (rotRound ds (ones 192 N) fr 52 (((ones 192 N*(th0Of (ellOf (lane tab (mc>>>kk-1)&&&((1<<<96)-1)) ln2 ln2pi mc logh kk ser) inv2pi mc logh+2^(52 : ℕ)))-(((((tab%(1<<<(192*N)))&&&(ones 192 N*((1<<<96)-1)))*((mc*inv2pi)>>>(72+logh)))>>>84)&&&(ones 192 N*(2^(52 : ℕ)-1))))&&&(ones 192 N*(2^(52 : ℕ)-1))) ((((tab%(1<<<(192*N)))>>>96)&&&(ones 192 N*((1<<<96)-1)))+ones 192 N*2^(80+1 : ℕ)), (((ones 192 N*(th1Of (ellOf (lane tab (mc>>>kk-1)&&&((1<<<96)-1)) ln2 ln2pi mc logh kk ser) mc logh+fsh)-((tab%(1<<<(192*N)))&&&(ones 192 N*((1<<<96)-1))))*((hn*inv2pi)>>>(50+logh)))>>>86)&&&(ones 192 N*(2^(72 : ℕ)-1))))

include ones_def roundRow_def lane_def rotRound_def cseeds_def in
theorem cseeds_rows {tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh : ℕ} (hfr : fr ≤ 40) :
  (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).1.1 =
    ∑ j ∈ Finset.range N, lane (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).1.1 j*2^(192*j) ∧
   (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).1.2 =
    ∑ j ∈ Finset.range N, lane (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).1.2 j*2^(192*j) ∧
   (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).2 =
    ∑ j ∈ Finset.range N, lane (cseeds tab ds inv2pi ln2 ln2pi mc hn logh N fr kk ser fsh).2 j*2^(192*j) := by
 have hk1 : 1<<<(fr+2)-1 < 2^192 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
   (Nat.pow_le_pow_right (by norm_num) (by omega))
 rw [cseeds_def, rotRound_def]
 simp only [roundRow_def]
 exact ⟨and_ones_pack ones_def lane_def (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => rfl) hk1, and_ones_pack ones_def lane_def (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => rfl) hk1, and_ones_pack ones_def lane_def (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => rfl) (by norm_num)⟩
end
section
variable {lane : ℕ → ℕ → ℕ}
 (lane_def : ∀ v i : ℕ, lane v i = (v>>>(192*i))&&&(1<<<192-1))

include lane_def in
theorem lane_lt (v i : ℕ) : lane v i < 2^192 := by
 rw [lane_def, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
 exact Nat.mod_lt _ (Nat.two_pow_pos 192)
end
section
variable {atSer : ℕ → ℕ → ℕ → ℕ → ℕ}
 {lstep : ℕ → ℕ → ℕ}
 (atSer_zero : ∀ ub u2 i : ℕ, atSer ub u2 0 i = (1<<<ub)/(2*i+1))
 (atSer_succ : ∀ ub u2 fuel i : ℕ, atSer ub u2 (fuel+1) i = (1<<<ub)/(2*i+1)+(u2*atSer ub u2 fuel (i+1))>>>ub)
 (lstep_def : ∀ n f : ℕ, lstep n f = 2*((((1<<<128)/(2*n+1))*atSer 128 ((((1<<<128)/(2*n+1))*((1<<<128)/(2*n+1)))>>>128) f 0)>>>128))

include atSer_zero atSer_succ lstep_def in
lemma lstep_real {n f : ℕ} (hn : 1 ≤ n) (htail : 2^128 ≤ (2*n+1)^(2*f+3)) :
  |(lstep n f : ℝ)/2^128-(Real.log ((n+1 : ℕ) : ℝ)-Real.log (n : ℝ))| ≤ 34/2^128 := by
 have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
 obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((1 : ℕ) : ℝ)/((2*n+1 : ℕ) : ℝ) := ⟨_, rfl⟩
 have hu' : u = 1/(2*(n : ℝ)+1) := by rw [hu]; push_cast; ring
 have hu3 : u ≤ 1/3 := by
  rw [hu']; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hnr])
 have hud : u*(2*(n : ℝ)+1) = 1 := by rw [hu']; field_simp
 have h1 : ((n+1 : ℕ) : ℝ)/(n : ℝ) = (1+u)/(1-u) := by
  rw [div_eq_div_iff (by linarith only [hnr]) (by linarith only [hu3])]
  push_cast
  linarith only [hud]
 rw [lstep_def, ← Real.log_div (by positivity) (by linarith only [hnr]), h1]
 exact ath_real atSer_zero atSer_succ (by omega) hu hu3 (by norm_num) (by
  rw [hu', one_div_pow]
  exact (one_div_le_one_div_of_le (a := 2^128) (by positivity) (by exact_mod_cast htail)).trans
   (by norm_num))
end
section
variable {entOK : ℕ → ℕ → ℕ → Bool}
 (entOK_def : ∀ e n L : ℕ, entOK e n L = (decide (e%2^(96 : ℕ)*2^(48 : ℕ) ≤ L+255*2^(40 : ℕ)) && decide (L ≤ e%2^(96 : ℕ)*2^(48 : ℕ)+255*2^(40 : ℕ)) && decide (1 ≤ e/2^(96 : ℕ)) && decide ((e/2^(96 : ℕ)-1)*(e/2^(96 : ℕ)-1)*n ≤ 2^(160 : ℕ)) && decide (2^(160 : ℕ) ≤ (e/2^(96 : ℕ)+1)*(e/2^(96 : ℕ)+1)*n)))

include entOK_def in
lemma ent_real {e n L : ℕ} (hn : 1 ≤ n) (hok : entOK e n L = true)
  (hL : |(L : ℝ)/2^128-Real.log (n : ℝ)| ≤ 2^40/2^128) :
  |((e%2^96 : ℕ) : ℝ)/2^80-Real.log (n : ℝ)| ≤ 1/2^80 ∧
  |((e/2^96 : ℕ) : ℝ)/2^80-1 / √(n : ℝ)| ≤ 1/2^80 := by
 rw [entOK_def] at hok
 simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
 obtain ⟨lo, hlo⟩ : ∃ lo : ℕ, lo = e%2^96 := ⟨_, rfl⟩
 obtain ⟨hi, hhi⟩ : ∃ hi : ℕ, hi = e/2^96 := ⟨_, rfl⟩
 rw [← hlo] at h1 h2 ⊢
 rw [← hhi] at h3 h4 h5 ⊢
 constructor
 ·
  have h1r : ((lo*2^48 : ℕ) : ℝ) ≤ ((L+255*2^40 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2r : (L : ℝ) ≤ ((lo*2^48+255*2^40 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1r h2r
  obtain ⟨hL1, hL2⟩ := abs_le.mp hL
  have hP : (0 : ℝ) < 2^128 := by positivity
  have a1 := div_le_div_of_nonneg_right h1r hP.le
  have a2 := div_le_div_of_nonneg_right h2r hP.le
  have e1 : (lo : ℝ)/2^80 = (lo : ℝ)*2^48/2^128 := by
   rw [show (2 : ℝ)^128 = 2^48*2^80 by norm_num]; field_simp
  rw [e1, abs_le]
  constructor <;> linarith only [a1, a2, hL1, hL2]
 ·
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(n : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hn0
  have hss : s*s = (n : ℝ) := by rw [hs]; exact Real.mul_self_sqrt hn0.le
  rw [← hs]
  have hh : (1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h3
  have h4r : (((hi-1)*(hi-1)*n : ℕ) : ℝ) ≤ ((2^160 : ℕ) : ℝ) := by exact_mod_cast h4
  have h5r : ((2^160 : ℕ) : ℝ) ≤ (((hi+1)*(hi+1)*n : ℕ) : ℝ) := by exact_mod_cast h5
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, ← hss] at h4r
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, ← hss] at h5r
  have e80 : (2 : ℝ)^160 = 2^80*2^80 := by norm_num
  have b1 : ((hi : ℝ)-1)*s ≤ 2^80 := by
   apply (mul_self_le_mul_self_iff (mul_nonneg (by linarith only [hh]) hs0.le) (by positivity)).mpr
   rw [← e80]
   linarith only [h4r]
  have b2 : (2 : ℝ)^80 ≤ ((hi : ℝ)+1)*s := by
   apply (mul_self_le_mul_self_iff (by positivity) (mul_nonneg (by positivity) hs0.le)).mpr
   rw [← e80]
   linarith only [h5r]
  have e2 : (hi : ℝ)/2^80-1/s = ((hi : ℝ)*s-2^80)/(2^80*s) := by field_simp
  rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^80*s), div_le_iff₀ (by positivity),
   show (1 : ℝ)/2^80*(2^80*s) = s by field_simp, abs_le]
  constructor <;> linarith only [b1, b2]
end
section
variable {atSer : ℕ → ℕ → ℕ → ℕ → ℕ}
 {lane : ℕ → ℕ → ℕ}
 {lstep : ℕ → ℕ → ℕ}
 {entOK : ℕ → ℕ → ℕ → Bool}
 {lfuel : ℕ → ℕ}
 {tabChk : ℕ → ℕ → ℕ × Bool}
 {tabOK : ℕ → ℕ → Bool}
 (atSer_zero : ∀ ub u2 i : ℕ, atSer ub u2 0 i = (1<<<ub)/(2*i+1))
 (atSer_succ : ∀ ub u2 fuel i : ℕ, atSer ub u2 (fuel+1) i = (1<<<ub)/(2*i+1)+(u2*atSer ub u2 fuel (i+1))>>>ub)
 (lstep_def : ∀ n f : ℕ, lstep n f = 2*((((1<<<128)/(2*n+1))*atSer 128 ((((1<<<128)/(2*n+1))*((1<<<128)/(2*n+1)))>>>128) f 0)>>>128))
 (entOK_def : ∀ e n L : ℕ, entOK e n L = (decide (e%2^(96 : ℕ)*2^(48 : ℕ) ≤ L+255*2^(40 : ℕ)) && decide (L ≤ e%2^(96 : ℕ)*2^(48 : ℕ)+255*2^(40 : ℕ)) && decide (1 ≤ e/2^(96 : ℕ)) && decide ((e/2^(96 : ℕ)-1)*(e/2^(96 : ℕ)-1)*n ≤ 2^(160 : ℕ)) && decide (2^(160 : ℕ) ≤ (e/2^(96 : ℕ)+1)*(e/2^(96 : ℕ)+1)*n)))
 (tabChk_zero : ∀ tab : ℕ, tabChk tab 0 = (0, true))
 (tabChk_succ : ∀ tab m : ℕ, tabChk tab (m+1) = ((tabChk tab m).1+lstep (m+1) (lfuel (m+1)), ((tabChk tab m).2 && entOK (lane tab m) (m+1) (tabChk tab m).1 && decide (2^(128 : ℕ) ≤ (2*(m+1)+1)^(2*lfuel (m+1)+3)))))
 (tabOK_def : ∀ tab N : ℕ, tabOK tab N = ((tabChk tab N).2 && decide (N ≤ 4096)))

include atSer_zero atSer_succ lstep_def entOK_def tabChk_zero tabChk_succ in
lemma tabChk_real {tab : ℕ} : ∀ m, m ≤ 4096 → (tabChk tab m).2 = true →
  |((tabChk tab m).1 : ℝ)/2^128-Real.log ((m+1 : ℕ) : ℝ)| ≤ 34*(m : ℝ)/2^128 ∧
  ∀ n, 1 ≤ n → n ≤ m →
   |((lane tab (n-1)%2^96 : ℕ) : ℝ)/2^80-Real.log (n : ℝ)| ≤ 1/2^80 ∧
   |((lane tab (n-1)/2^96 : ℕ) : ℝ)/2^80-1 / √(n : ℝ)| ≤ 1/2^80 := by
 intro m
 induction m with
 | zero =>
  intro _ _
  rw [tabChk_zero]
  exact ⟨by simp, fun n h1 h2 => absurd h1 (by omega)⟩
 | succ m ih =>
  intro hm hok
  rw [tabChk_succ] at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hok1, hent⟩, htail⟩ := hok
  obtain ⟨ihL, ihT⟩ := ih (by omega) hok1
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = (tabChk tab m).1 := ⟨_, rfl⟩
  rw [← hL] at ihL hent ⊢
  have hstep := lstep_real atSer_zero atSer_succ lstep_def (n := m+1) (f := lfuel (m+1)) (by omega) htail
  have hmr : (m : ℝ) ≤ 4096 := by exact_mod_cast (by omega : m ≤ 4096)
  constructor
  ·
   have h3 := abs_le.mp ihL
   have h4 := abs_le.mp hstep
   rw [abs_le]
   push_cast at h3 h4 ⊢
   have c : (34 : ℝ)*((m : ℝ)+1)/2^128 = 34*m/2^128+34/2^128 := by ring
   constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2, c]
  ·
   intro n h1 h2
   rcases Nat.lt_or_ge n (m+1) with h | h
   ·
    exact ihT n h1 (by omega)
   ·
    have hn : n = m+1 := by omega
    subst hn
    rw [Nat.add_sub_cancel]
    exact ent_real entOK_def (by omega) hent
     (ihL.trans (div_le_div_of_nonneg_right (by linarith only [hmr]) (by positivity)))
include atSer_zero atSer_succ lstep_def entOK_def tabChk_zero tabChk_succ tabOK_def in
theorem tab_valid {tab N N' : ℕ} (hok : tabOK tab N = true) (hN : N' ≤ N) :
  ∀ n, 1 ≤ n → n ≤ N' →
   |((lane tab (n-1)%2^96 : ℕ) : ℝ)/2^80-Real.log (n : ℝ)| ≤ 1/2^80 ∧
   |((lane tab (n-1)/2^96 : ℕ) : ℝ)/2^80-1 / √(n : ℝ)| ≤ 1/2^80 := by
 rw [tabOK_def] at hok
 simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
 exact fun n h1 h2 => (tabChk_real atSer_zero atSer_succ lstep_def entOK_def tabChk_zero tabChk_succ N hok.2 hok.1).2 n h1 (h2.trans hN)
end
end OMA.Seeds

-- Seeds: the scalar constants.
namespace SeedVal
open Finset
lemma ln2_core :
  |((235865763225513294137944142764154484399 : ℕ) : ℝ)/2^(128 : ℕ)-Real.log 2|
   ≤ 1/2^(101 : ℕ) := by
 have h := abs_le.mp (Real.sum_range_sub_log_div_le (x := 1/3) (by norm_num [abs_lt]) 32)
 rw [show ((1 : ℝ)+1/3)/(1-1/3) = 2 by norm_num] at h
 obtain ⟨s, hs0⟩ : ∃ s : ℝ, s = ∑ i ∈ range 32, (1/3 : ℝ)^(2*i+1)/(2*(i : ℝ)+1) :=
  ⟨_, rfl⟩
 rw [← hs0] at h
 have hs : (346573590279972654708616060729086610 : ℝ)/10^(36 : ℕ) ≤ s
   ∧ s ≤ (346573590279972654708616060729086611 : ℝ)/10^(36 : ℕ) := by
  rw [hs0]
  constructor <;> norm_num [sum_range_succ]
 rw [abs_le]
 constructor <;> norm_num at h ⊢ <;> linarith only [h.1, h.2, hs.1, hs.2]
theorem ln2_valid :
  |((235865763225513294137944142764154484399 : ℕ) : ℝ)/2^128-Real.log 2| ≤ 1/2^100 :=
 ln2_core.trans (by norm_num)
theorem inv2pi_valid :
  |((54157620742477409023451113735280473968 : ℕ) : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70 := by
 have b1 : 1/(2*Real.pi) ≤ 1/(2*3.14159265358979323846) :=
  one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.pi_gt_d20])
 have b2 : 1/(2*3.14159265358979323847) ≤ 1/(2*Real.pi) :=
  one_div_le_one_div_of_le (by positivity) (by linarith only [Real.pi_lt_d20])
 rw [abs_le]
 constructor <;> norm_num at b1 b2 ⊢ <;> linarith only [b1, b2]
lemma ln2pi_core :
  |((625397158267482887231032432550145572935 : ℕ) : ℝ)/2^(128 : ℕ)-Real.log (2*Real.pi)|
   ≤ 3/2^(69 : ℕ) := by
 have hlo := Real.pi_gt_d20
 have hhi := Real.pi_lt_d20
 have hpi := Real.pi_pos
 have h2 := abs_le.mp ln2_core
 have hx : |(1-314159265358979323846/400000000000000000000 : ℝ)| < 1 := by
  norm_num [abs_lt]
 have he : |(1-314159265358979323846/400000000000000000000 : ℝ)| ^ (33+1)
   / (1 - |(1-314159265358979323846/400000000000000000000 : ℝ)|) ≤ 25/10^(24 : ℕ) := by
  norm_num [abs_of_pos]
 have hser := abs_le.mp ((Real.abs_log_sub_add_sum_range_le hx 33).trans he)
 have e1 : (1 : ℝ)-(1-314159265358979323846/400000000000000000000)
   = 3.14159265358979323846/4 := by norm_num
 rw [e1] at hser
 obtain ⟨s, hs0⟩ : ∃ s : ℝ, s = ∑ i ∈ range 33,
   (1-314159265358979323846/400000000000000000000 : ℝ)^(i+1)/((i : ℝ)+1) := ⟨_, rfl⟩
 rw [← hs0] at hser
 have hs : (241564475270490444691877605760 : ℝ)/10^(30 : ℕ) ≤ s
   ∧ s ≤ (241564475270490444691877605761 : ℝ)/10^(30 : ℕ) := by
  rw [hs0]
  constructor <;> norm_num [sum_range_succ]
 have hm1 : Real.log (3.14159265358979323846/4) ≤ Real.log (Real.pi/4) :=
  Real.log_le_log (by norm_num) (by linarith only [hlo])
 have hm2 : Real.log (Real.pi/4) ≤ Real.log (3.14159265358979323846/4)+3184/10^(24 : ℕ) := by
  have h := Real.log_le_sub_one_of_pos (x := Real.pi/4/(3.14159265358979323846/4))
   (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h3 : Real.pi/4/(3.14159265358979323846/4)-1 ≤ 3184/10^(24 : ℕ) := by
   rw [div_div_div_cancel_right₀ (by norm_num), sub_le_iff_le_add, div_le_iff₀ (by norm_num)]
   norm_num
   linarith only [hhi]
  linarith only [h, h3]
 have e2 : Real.log (2*Real.pi) = 3*Real.log 2+Real.log (Real.pi/4) := by
  rw [show 2*Real.pi = 2^(3 : ℕ)*(Real.pi/4) by ring,
   Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
 rw [e2, abs_le]
 constructor <;> norm_num at h2 hser hs hm1 hm2 ⊢ <;>
  linarith only [h2.1, h2.2, hser.1, hser.2, hs.1, hs.2, hm1, hm2]
theorem ln2pi_valid :
  |((625397158267482887231032432550145572935 : ℕ) : ℝ)/2^128-Real.log (2*Real.pi)|
   ≤ 1/2^67 :=
 ln2pi_core.trans (by norm_num)
end SeedVal

-- Seeds: the rotation constants.
namespace SeedVal
theorem cos_chain {Q : ℕ} {L U : ℕ → ℕ} (hL0 : L 0 = 0)
  (hstep : ∀ k, k < 70 →
   2*L (k+1)^(2 : ℕ) ≤ Q*(Q+L k) ∧ Q*(Q+U k) ≤ 2*U (k+1)^(2 : ℕ)) :
  ∀ k, k < 71 →
   (L k : ℝ) ≤ Q*Real.cos (2*Real.pi/2^(k+2)) ∧
   (Q : ℝ)*Real.cos (2*Real.pi/2^(k+2)) ≤ U k := by
 intro k
 induction k with
 | zero =>
  intro _
  have e : 2*Real.pi/2^(0+2) = Real.pi/2 := by ring
  rw [e, Real.cos_pi_div_two, hL0]
  simp
 | succ k ih =>
  intro hk
  obtain ⟨h1, h2⟩ := ih (by omega)
  obtain ⟨s1, s2⟩ := hstep k (by omega)
  have e : 2*Real.pi/2^(k+2) = 2*(2*Real.pi/2^(k+1+2)) := by
   rw [pow_succ _ (k+2)]; field_simp
  have hc := Real.cos_sq (2*Real.pi/2^(k+1+2))
  rw [← e] at hc
  have h4 : (4 : ℝ) ≤ 2^(k+1+2) := by
   calc
    (4 : ℝ) = 2^(2 : ℕ) := by norm_num
    _ ≤ 2^(k+1+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 ≤ Real.cos (2*Real.pi/2^(k+1+2)) := by
   apply Real.cos_nonneg_of_mem_Icc
   constructor
   ·
    have h0 : 0 ≤ 2*Real.pi/2^(k+1+2) := by positivity
    linarith only [h0, Real.pi_pos]
   ·
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le]
  have s1' : (2 : ℝ)*(L (k+1) : ℝ)^(2 : ℕ) ≤ Q*(Q+L k) := by exact_mod_cast s1
  have s2' : (Q : ℝ)*(Q+U k) ≤ 2*(U (k+1) : ℝ)^(2 : ℕ) := by exact_mod_cast s2
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  generalize Real.cos (2*Real.pi/2^(k+1+2)) = c' at hc hpos ⊢
  generalize Real.cos (2*Real.pi/2^(k+2)) = c at hc h1 h2
  have hq : ((Q : ℝ)*c')^(2 : ℕ) = Q*(Q+Q*c)/2 := by rw [mul_pow, hc]; ring
  have m1 := mul_le_mul_of_nonneg_left h1 hQ0
  have m2 := mul_le_mul_of_nonneg_left h2 hQ0
  constructor
  ·
   exact (abs_le_of_sq_le_sq' (by linarith only [s1', hq, m1]) (mul_nonneg hQ0 hpos)).2
  ·
   exact (abs_le_of_sq_le_sq' (by linarith only [s2', hq, m2]) (Nat.cast_nonneg _)).2
theorem rot_core {x y lo up Q P : ℕ} {c s : ℝ} (hQ : 0 < Q) (hs : 0 ≤ s)
  (hsc : s^(2 : ℕ)+c^(2 : ℕ) = 1) (l : (lo : ℝ) ≤ Q*c) (u : (Q : ℝ)*c ≤ up)
  (d1 : x*Q+P*up ≤ P*Q+Q) (d2 : P*Q ≤ (x+1)*Q+P*lo)
  (t1 : (y^(2 : ℕ)+1)*Q^(2 : ℕ)+P^(2 : ℕ)*up^(2 : ℕ)
   ≤ P^(2 : ℕ)*Q^(2 : ℕ)+2*y*Q^(2 : ℕ))
  (t2 : P^(2 : ℕ)*Q^(2 : ℕ) ≤ (y+1)^(2 : ℕ)*Q^(2 : ℕ)+P^(2 : ℕ)*lo^(2 : ℕ)) :
  |(x : ℝ)-P*(1-c)| ≤ 1 ∧ |(y : ℝ)-P*s| ≤ 1 := by
 have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
 have d1' : (x : ℝ)*Q+P*up ≤ P*Q+Q := by exact_mod_cast d1
 have d2' : (P : ℝ)*Q ≤ ((x : ℝ)+1)*Q+P*lo := by exact_mod_cast d2
 have t1' : ((y : ℝ)^(2 : ℕ)+1)*(Q : ℝ)^(2 : ℕ)+(P : ℝ)^(2 : ℕ)*(up : ℝ)^(2 : ℕ)
   ≤ (P : ℝ)^(2 : ℕ)*(Q : ℝ)^(2 : ℕ)+2*(y : ℝ)*(Q : ℝ)^(2 : ℕ) := by
  exact_mod_cast t1
 have t2' : (P : ℝ)^(2 : ℕ)*(Q : ℝ)^(2 : ℕ)
   ≤ ((y : ℝ)+1)^(2 : ℕ)*(Q : ℝ)^(2 : ℕ)+(P : ℝ)^(2 : ℕ)*(lo : ℝ)^(2 : ℕ) := by
  exact_mod_cast t2
 have hl0 : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
 have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
 have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
 have hP2 : (0 : ℝ) ≤ (P : ℝ)^(2 : ℕ) := by positivity
 have hu2 : ((Q : ℝ)*c)^(2 : ℕ) ≤ (up : ℝ)^(2 : ℕ) := pow_le_pow_left₀ (hl0.trans l) u 2
 have hl2 : (lo : ℝ)^(2 : ℕ) ≤ ((Q : ℝ)*c)^(2 : ℕ) := pow_le_pow_left₀ hl0 l 2
 have hsq : ((P : ℝ)*Q*s)^(2 : ℕ)
   = (P : ℝ)^(2 : ℕ)*(Q : ℝ)^(2 : ℕ)-(P : ℝ)^(2 : ℕ)*((Q : ℝ)*c)^(2 : ℕ) := by
  have : s^(2 : ℕ) = 1-c^(2 : ℕ) := by linarith only [hsc]
  rw [mul_pow, mul_pow, this]; ring
 have m1 := mul_le_mul_of_nonneg_left hu2 hP2
 have m2 := mul_le_mul_of_nonneg_left hl2 hP2
 have hsn : 0 ≤ (P : ℝ)*Q*s := by positivity
 have k1 : ((y : ℝ)-1)*Q ≤ (P : ℝ)*Q*s := by
  refine (abs_le_of_sq_le_sq' ?_ hsn).2
  have : (((y : ℝ)-1)*(Q : ℝ))^(2 : ℕ)
    = ((y : ℝ)^(2 : ℕ)+1)*(Q : ℝ)^(2 : ℕ)-2*(y : ℝ)*(Q : ℝ)^(2 : ℕ) := by ring
  linarith only [this, hsq, t1', m1]
 have k2 : (P : ℝ)*Q*s ≤ ((y : ℝ)+1)*Q := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have : (((y : ℝ)+1)*(Q : ℝ))^(2 : ℕ) = ((y : ℝ)+1)^(2 : ℕ)*(Q : ℝ)^(2 : ℕ) := by
   ring
  linarith only [this, hsq, t2', m2]
 have n1 := mul_le_mul_of_nonneg_left u hP
 have n2 := mul_le_mul_of_nonneg_left l hP
 constructor
 ·
  rw [abs_le]
  constructor
  ·
   refine le_of_mul_le_mul_right ?_ hQ'
   linarith only [d2', n2]
  ·
   refine le_of_mul_le_mul_right ?_ hQ'
   linarith only [d1', n1]
 ·
  rw [abs_le]
  constructor
  ·
   refine le_of_mul_le_mul_right ?_ hQ'
   linarith only [k2]
  ·
   refine le_of_mul_le_mul_right ?_ hQ'
   linarith only [k1]
theorem rot_consts_of {cD cS : ℕ → ℕ → ℕ → ℕ} {ds Q : ℕ} {L U : ℕ → ℕ} (hQ : 0 < Q)
  (h1 : 2^(81 : ℕ) ≤ cD ds 96 1+1 ∧ cD ds 96 1 ≤ 2^(81 : ℕ) ∧ cS ds 96 1 ≤ 1)
  (hL0 : L 0 = 0)
  (hstep : ∀ k, k < 70 →
   2*L (k+1)^(2 : ℕ) ≤ Q*(Q+L k) ∧ Q*(Q+U k) ≤ 2*U (k+1)^(2 : ℕ))
  (hchk : ∀ k, k < 71 →
   cD ds 96 (k+2)*Q+2^(80 : ℕ)*U k ≤ 2^(80 : ℕ)*Q+Q ∧
   2^(80 : ℕ)*Q ≤ (cD ds 96 (k+2)+1)*Q+2^(80 : ℕ)*L k ∧
   (cS ds 96 (k+2)^(2 : ℕ)+1)*Q^(2 : ℕ)+2^(160 : ℕ)*U k^(2 : ℕ)
    ≤ 2^(160 : ℕ)*Q^(2 : ℕ)+2*cS ds 96 (k+2)*Q^(2 : ℕ) ∧
   2^(160 : ℕ)*Q^(2 : ℕ)
    ≤ (cS ds 96 (k+2)+1)^(2 : ℕ)*Q^(2 : ℕ)+2^(160 : ℕ)*L k^(2 : ℕ) ∧
   cD ds 96 (k+2) ≤ 2^(81 : ℕ) ∧ cS ds 96 (k+2) ≤ 2^(80 : ℕ)) :
  ∀ b, 1 ≤ b → b ≤ 72 →
   |(cD ds 96 b : ℝ)-2^80*(1-Real.cos (2*Real.pi/2^b))| ≤ 1 ∧
   |(cS ds 96 b : ℝ)-2^80*Real.sin (2*Real.pi/2^b)| ≤ 1 ∧
   cD ds 96 b ≤ 2^(80+1) ∧ cS ds 96 b ≤ 2^80 := by
 intro b hb1 hb72
 rcases Nat.eq_or_lt_of_le hb1 with rfl | hb2
 ·
  obtain ⟨a1, a2, a3⟩ := h1
  have a1' : (2 : ℝ)^(81 : ℕ) ≤ (cD ds 96 1 : ℝ)+1 := by exact_mod_cast a1
  have a2' : (cD ds 96 1 : ℝ) ≤ 2^(81 : ℕ) := by exact_mod_cast a2
  have a3' : (cS ds 96 1 : ℝ) ≤ 1 := by exact_mod_cast a3
  have a4 : (0 : ℝ) ≤ cS ds 96 1 := Nat.cast_nonneg _
  have e : 2*Real.pi/2^(1 : ℕ) = Real.pi := by ring
  rw [e, Real.cos_pi, Real.sin_pi]
  refine ⟨?_, ?_, a2, a3.trans (by norm_num)⟩
  ·
   rw [abs_le]; constructor <;> linarith only [a1', a2']
  ·
   rw [abs_le]; constructor <;> linarith only [a3', a4]
 ·
  obtain ⟨k, rfl⟩ : ∃ k, b = k+2 := ⟨b-2, by omega⟩
  obtain ⟨d1, d2, t1, t2, b1, b2⟩ := hchk k (by omega)
  obtain ⟨l, u⟩ := cos_chain hL0 hstep k (by omega)
  have hs : 0 ≤ Real.sin (2*Real.pi/2^(k+2)) := by
   apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
   rw [div_le_iff₀ (by positivity)]
   have h2 : (2 : ℝ) ≤ 2^(k+2) := by
    calc
     (2 : ℝ) = 2^(1 : ℕ) := by norm_num
     _ ≤ 2^(k+2) := pow_le_pow_right₀ (by norm_num) hb1
   linarith only [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]
  have h160 : (2 : ℕ)^(160 : ℕ) = (2^(80 : ℕ))^(2 : ℕ) := by rw [← pow_mul]
  rw [h160] at t1 t2
  have h := rot_core hQ hs (Real.sin_sq_add_cos_sq _) l u d1 d2 t1 t2
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact ⟨h.1, h.2, b1, b2⟩
section
variable {cD cS : ℕ → ℕ → ℕ → ℕ} {cosW : ℕ → ℕ → ℕ} {dsOK : ℕ → Bool}
 (dsOK_def : ∀ ds : ℕ, dsOK ds =
  (decide (2^(81 : ℕ) ≤ cD ds 96 1+1) && decide (cD ds 96 1 ≤ 2^(81 : ℕ)) &&
   decide (cS ds 96 1 ≤ 1) && decide (cosW (2^(192 : ℕ)) 0 = 0) &&
   decide (∀ k : ℕ, k < 70 →
    2*cosW (2^(192 : ℕ)) (k+1)^(2 : ℕ)
     ≤ 2^(192 : ℕ)*(2^(192 : ℕ)+cosW (2^(192 : ℕ)) k) ∧
    2^(192 : ℕ)*(2^(192 : ℕ)+(cosW (2^(192 : ℕ)) k+2))
     ≤ 2*(cosW (2^(192 : ℕ)) (k+1)+2)^(2 : ℕ)) &&
   decide (∀ k : ℕ, k < 71 →
    cD ds 96 (k+2)*2^(192 : ℕ)+2^(80 : ℕ)*(cosW (2^(192 : ℕ)) k+2)
     ≤ 2^(80 : ℕ)*2^(192 : ℕ)+2^(192 : ℕ) ∧
    2^(80 : ℕ)*2^(192 : ℕ)
     ≤ (cD ds 96 (k+2)+1)*2^(192 : ℕ)+2^(80 : ℕ)*cosW (2^(192 : ℕ)) k ∧
    (cS ds 96 (k+2)^(2 : ℕ)+1)*(2^(192 : ℕ))^(2 : ℕ)
      + 2^(160 : ℕ)*(cosW (2^(192 : ℕ)) k+2)^(2 : ℕ)
     ≤ 2^(160 : ℕ)*(2^(192 : ℕ))^(2 : ℕ)
      + 2*cS ds 96 (k+2)*(2^(192 : ℕ))^(2 : ℕ) ∧
    2^(160 : ℕ)*(2^(192 : ℕ))^(2 : ℕ)
     ≤ (cS ds 96 (k+2)+1)^(2 : ℕ)*(2^(192 : ℕ))^(2 : ℕ)
      + 2^(160 : ℕ)*cosW (2^(192 : ℕ)) k^(2 : ℕ) ∧
    cD ds 96 (k+2) ≤ 2^(81 : ℕ) ∧ cS ds 96 (k+2) ≤ 2^(80 : ℕ))))
include dsOK_def in
theorem ds_valid {ds : ℕ} (h : dsOK ds = true) :
  ∀ b, 1 ≤ b → b ≤ 72 →
   |(cD ds 96 b : ℝ)-2^80*(1-Real.cos (2*Real.pi/2^b))| ≤ 1 ∧
   |(cS ds 96 b : ℝ)-2^80*Real.sin (2*Real.pi/2^b)| ≤ 1 ∧
   cD ds 96 b ≤ 2^(80+1) ∧ cS ds 96 b ≤ 2^80 := by
 rw [dsOK_def] at h
 simp only [Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
 exact rot_consts_of (U := fun k => cosW (2^(192 : ℕ)) k+2) (Nat.two_pow_pos _) ⟨a1, a2, a3⟩ a4 a5 a6
end
end SeedVal

-- The correction function on the grid.
namespace PsiBound
open Real
lemma cos_theta_eq (p : ℝ) :
  cos (2*π*(p^2-p-1/16)) = sin (2*π*((1/4-p)*(3/4-p))) := by
 rw [show 2*π*(p^2-p-1/16) = 2*π*((1/4-p)*(3/4-p))-π/2 by ring, Real.cos_sub_pi_div_two]
lemma cos_two_pi_eq (p : ℝ) : cos (2*π*p) = sin (2*π*(1/4-p)) := by
 rw [show 2*π*(1/4-p) = π/2-2*π*p by ring, Real.sin_pi_div_two_sub]
lemma Psi_symm (p : ℝ) :
  cos (2*π*((1-p)^2-(1-p)-1/16))/cos (2*π*(1-p))
   = cos (2*π*(p^2-p-1/16))/cos (2*π*p) := by
 rw [show 2*π*((1-p)^2-(1-p)-1/16) = 2*π*(p^2-p-1/16) by ring,
  show 2*π*(1-p) = 2*π-2*π*p by ring, Real.cos_two_pi_sub]
lemma hasDerivAt_theta (q : ℝ) :
  HasDerivAt (fun x : ℝ => 2*π*(x^2-x-1/16)) (2*π*(2*q-1)) q := by
 have hid : HasDerivAt (fun x : ℝ => x) 1 q := hasDerivAt_id' q
 have h := (((hid.fun_pow 2).fun_sub hid).fun_sub (hasDerivAt_const q (1/16:ℝ))).const_mul (2*π)
 refine h.congr_deriv ?_
 simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
 ring
lemma hasDerivAt_u (q : ℝ) :
  HasDerivAt (fun x : ℝ => cos (2*π*(x^2-x-1/16)))
   (-(2*π*(2*q-1))*sin (2*π*(q^2-q-1/16))) q :=
 (hasDerivAt_theta q).cos.congr_deriv (by ring)
lemma hasDerivAt_v (q : ℝ) :
  HasDerivAt (fun x : ℝ => sin (2*π*(x^2-x-1/16)))
   (2*π*(2*q-1)*cos (2*π*(q^2-q-1/16))) q :=
 (hasDerivAt_theta q).sin.congr_deriv (by ring)
lemma hasDerivAt_phi (q : ℝ) : HasDerivAt (fun x : ℝ => 2*π*x) (2*π) q := by
 have h := (hasDerivAt_id' q).const_mul (2*π)
 exact h.congr_deriv (by ring)
lemma hasDerivAt_c (q : ℝ) :
  HasDerivAt (fun x : ℝ => cos (2*π*x)) (-(2*π)*sin (2*π*q)) q :=
 (hasDerivAt_phi q).cos.congr_deriv (by ring)
lemma hasDerivAt_s (q : ℝ) :
  HasDerivAt (fun x : ℝ => sin (2*π*x)) (2*π*cos (2*π*q)) q :=
 (hasDerivAt_phi q).sin.congr_deriv (by ring)
lemma hasDerivAt_w (q : ℝ) : HasDerivAt (fun x : ℝ => 2*x-1) 2 q := by
 have h := ((hasDerivAt_id' q).const_mul (2:ℝ)).fun_sub (hasDerivAt_const q (1:ℝ))
 exact h.congr_deriv (by ring)
lemma hasDerivAt_Psi (q : ℝ) (h0 : cos (2*π*q) ≠ 0) :
  HasDerivAt (fun x : ℝ => cos (2*π*(x^2-x-1/16))/cos (2*π*x))
   (2*π*(sin (2*π*q)*cos (2*π*(q^2-q-1/16))
    - (2*q-1)*(cos (2*π*q)*sin (2*π*(q^2-q-1/16))))/cos (2*π*q)^2) q := by
 have h := (hasDerivAt_u q).fun_div (hasDerivAt_c q) h0
 exact h.congr_deriv (by ring)
lemma hasDerivAt_n (p : ℝ) :
  HasDerivAt (fun q : ℝ => sin (2*π*q)*cos (2*π*(q^2-q-1/16))
    - (2*q-1)*(cos (2*π*q)*sin (2*π*(q^2-q-1/16))))
   (2*cos (2*π*p)*(4*π*(p*(1-p))*cos (2*π*(p^2-p-1/16))
    - sin (2*π*(p^2-p-1/16)))) p := by
 have h := ((hasDerivAt_s p).fun_mul (hasDerivAt_u p)).fun_sub
  ((hasDerivAt_w p).fun_mul ((hasDerivAt_c p).fun_mul (hasDerivAt_v p)))
 exact h.congr_deriv (by ring)
lemma hasDerivAt_G (p : ℝ) :
  HasDerivAt (fun q : ℝ => 4*π*(q*(1-q))*cos (2*π*(q^2-q-1/16))
    - sin (2*π*(q^2-q-1/16)))
   ((1-2*p)*(6*π*cos (2*π*(p^2-p-1/16))
    + 8*π^2*(p*(1-p))*sin (2*π*(p^2-p-1/16)))) p := by
 have hid : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id' p
 have hq : HasDerivAt (fun q : ℝ => q*(1-q)) (1-2*p) p := by
  have h := hid.fun_mul ((hasDerivAt_const p (1:ℝ)).fun_sub hid)
  exact h.congr_deriv (by ring)
 have h := ((hq.const_mul (4*π)).fun_mul (hasDerivAt_u p)).fun_sub (hasDerivAt_v p)
 exact h.congr_deriv (by ring)
lemma theta_left {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/4) :
  -(π/2) ≤ 2*π*(p^2-p-1/16) ∧ 2*π*(p^2-p-1/16) ≤ -(π/8) := by
 have hπ := Real.pi_pos
 have e1 : 2*π*(p^2-p-1/16) = 2*π*((1/4-p)*(3/4-p))-π/2 := by ring
 have e2 : 2*π*(p^2-p-1/16) = -(2*π*(p*(1-p)))-π/8 := by ring
 have z1 : 0 ≤ 2*π*((1/4-p)*(3/4-p)) :=
  mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
 have z2 : 0 ≤ 2*π*(p*(1-p)) := mul_nonneg (by positivity) (mul_nonneg h0 (by linarith))
 constructor <;> linarith
lemma theta_right {p : ℝ} (h0 : 1/4 ≤ p) (h1 : p ≤ 1/2) :
  -(5*π/8) ≤ 2*π*(p^2-p-1/16) ∧ 2*π*(p^2-p-1/16) ≤ -(π/2) := by
 have hπ := Real.pi_pos
 have e1 : 2*π*(p^2-p-1/16) = 2*π*(p-1/2)^2-5*π/8 := by ring
 have e2 : 2*π*(p^2-p-1/16) = -(2*π*((p-1/4)*(3/4-p)))-π/2 := by ring
 have z1 : 0 ≤ 2*π*(p-1/2)^2 := by positivity
 have z2 : 0 ≤ 2*π*((p-1/4)*(3/4-p)) :=
  mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
 constructor <;> linarith
lemma cos_theta_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/4) : 0 ≤ cos (2*π*(p^2-p-1/16)) := by
 obtain ⟨a, b⟩ := theta_left h0 h1
 exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le a (by linarith [Real.pi_pos])
lemma cos_theta_nonpos {p : ℝ} (h0 : 1/4 ≤ p) (h1 : p ≤ 1/2) : cos (2*π*(p^2-p-1/16)) ≤ 0 := by
 obtain ⟨a, b⟩ := theta_right h0 h1
 rw [← Real.cos_neg]
 exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
lemma sin_theta_nonpos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/2) : sin (2*π*(p^2-p-1/16)) ≤ 0 := by
 have hπ := Real.pi_pos
 rcases le_total p (1/4) with h | h
 ·
  obtain ⟨a, b⟩ := theta_left h0 h
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
 ·
  obtain ⟨a, b⟩ := theta_right h h1
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
lemma cos_nonneg_left {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/4) : 0 ≤ cos (2*π*p) := by
 have hπ := Real.pi_pos
 apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith
lemma cos_pos_left {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1/4) : 0 < cos (2*π*p) := by
 have hπ := Real.pi_pos
 apply Real.cos_pos_of_mem_Ioo
 constructor <;> nlinarith
lemma cos_nonpos_right {p : ℝ} (h0 : 1/4 ≤ p) (h1 : p ≤ 1/2) : cos (2*π*p) ≤ 0 := by
 have hπ := Real.pi_pos
 apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith
lemma cos_neg_right {p : ℝ} (h0 : 1/4 < p) (h1 : p ≤ 1/2) : cos (2*π*p) < 0 := by
 have hπ := Real.pi_pos
 apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith
lemma n_quarter : sin (2*π*(1/4))*cos (2*π*((1/4:ℝ)^2-1/4-1/16))
  - (2*(1/4)-1)*(cos (2*π*(1/4))*sin (2*π*((1/4:ℝ)^2-1/4-1/16))) = 0 := by
 have e1 : 2*π*(1/4:ℝ) = π/2 := by ring
 have e2 : 2*π*((1/4:ℝ)^2-1/4-1/16) = -(π/2) := by ring
 rw [e1, e2, Real.cos_neg, Real.cos_pi_div_two]
 ring
lemma n_half : sin (2*π*(1/2))*cos (2*π*((1/2:ℝ)^2-1/2-1/16))
  - (2*(1/2)-1)*(cos (2*π*(1/2))*sin (2*π*((1/2:ℝ)^2-1/2-1/16))) = 0 := by
 have e1 : 2*π*(1/2:ℝ) = π := by ring
 rw [e1, Real.sin_pi]
 ring
lemma n_nonpos_left {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/4) :
  sin (2*π*p)*cos (2*π*(p^2-p-1/16))
   - (2*p-1)*(cos (2*π*p)*sin (2*π*(p^2-p-1/16))) ≤ 0 := by
 have hmono : MonotoneOn (fun q : ℝ => sin (2*π*q)*cos (2*π*(q^2-q-1/16))
    - (2*q-1)*(cos (2*π*q)*sin (2*π*(q^2-q-1/16)))) (Set.Icc 0 (1/4)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  ·
   exact fun q _ => (hasDerivAt_n q).continuousAt.continuousWithinAt
  ·
   exact fun q _ => (hasDerivAt_n q).differentiableAt.differentiableWithinAt
  ·
   intro q hq
   rw [interior_Icc] at hq
   rw [(hasDerivAt_n q).deriv]
   have hq0 : 0 ≤ q := hq.1.le
   have hq1 : q ≤ 1/4 := hq.2.le
   have a1 := cos_nonneg_left hq0 hq1
   have a2 := cos_theta_nonneg hq0 hq1
   have a3 := sin_theta_nonpos hq0 (by linarith)
   have a4 : 0 ≤ 4*π*(q*(1-q)) :=
    mul_nonneg (by positivity) (mul_nonneg hq0 (by linarith))
   exact mul_nonneg (mul_nonneg (by norm_num) a1) (by nlinarith [mul_nonneg a4 a2])
 have h := hmono ⟨h0, h1⟩ ⟨by norm_num, le_rfl⟩ h1
 simp only [] at h
 rw [n_quarter] at h
 exact h
lemma n_nonpos_right {p : ℝ} (h0 : 1/4 ≤ p) (h1 : p ≤ 1/2) :
  sin (2*π*p)*cos (2*π*(p^2-p-1/16))
   - (2*p-1)*(cos (2*π*p)*sin (2*π*(p^2-p-1/16))) ≤ 0 := by
 have hπ := Real.pi_pos
 have hG : AntitoneOn (fun q : ℝ => 4*π*(q*(1-q))*cos (2*π*(q^2-q-1/16))
    - sin (2*π*(q^2-q-1/16))) (Set.Icc (1/4) (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  ·
   exact fun q _ => (hasDerivAt_G q).continuousAt.continuousWithinAt
  ·
   exact fun q _ => (hasDerivAt_G q).differentiableAt.differentiableWithinAt
  ·
   intro q hq
   rw [interior_Icc] at hq
   rw [(hasDerivAt_G q).deriv]
   have hq0 : 1/4 ≤ q := hq.1.le
   have hq1 : q ≤ 1/2 := hq.2.le
   have a2 := cos_theta_nonpos hq0 hq1
   have a3 := sin_theta_nonpos (by linarith) hq1
   have a4 : 0 ≤ 8*π^2*(q*(1-q)) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
   have a5 : 6*π*cos (2*π*(q^2-q-1/16))
     + 8*π^2*(q*(1-q))*sin (2*π*(q^2-q-1/16)) ≤ 0 := by
    have b1 : 6*π*cos (2*π*(q^2-q-1/16)) ≤ 0 :=
     mul_nonpos_of_nonneg_of_nonpos (by positivity) a2
    have b2 : 8*π^2*(q*(1-q))*sin (2*π*(q^2-q-1/16)) ≤ 0 :=
     mul_nonpos_of_nonneg_of_nonpos a4 a3
    linarith
   exact mul_nonpos_of_nonneg_of_nonpos (by linarith) a5
 by_cases hGp : 0 ≤ 4*π*(p*(1-p))*cos (2*π*(p^2-p-1/16))-sin (2*π*(p^2-p-1/16))
 ·
  have hanti : AntitoneOn (fun q : ℝ => sin (2*π*q)*cos (2*π*(q^2-q-1/16))
     - (2*q-1)*(cos (2*π*q)*sin (2*π*(q^2-q-1/16)))) (Set.Icc (1/4) p) := by
   apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
   ·
    exact fun q _ => (hasDerivAt_n q).continuousAt.continuousWithinAt
   ·
    exact fun q _ => (hasDerivAt_n q).differentiableAt.differentiableWithinAt
   ·
    intro q hq
    rw [interior_Icc] at hq
    rw [(hasDerivAt_n q).deriv]
    have hq0 : 1/4 ≤ q := hq.1.le
    have hq1 : q ≤ 1/2 := by linarith [hq.2]
    have a1 := cos_nonpos_right hq0 hq1
    have a2 := hG ⟨hq0, hq1⟩ ⟨h0, h1⟩ hq.2.le
    simp only [] at a2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h := hanti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [] at h
  rw [n_quarter] at h
  exact h
 ·
  push Not at hGp
  have hmono : MonotoneOn (fun q : ℝ => sin (2*π*q)*cos (2*π*(q^2-q-1/16))
     - (2*q-1)*(cos (2*π*q)*sin (2*π*(q^2-q-1/16)))) (Set.Icc p (1/2)) := by
   apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
   ·
    exact fun q _ => (hasDerivAt_n q).continuousAt.continuousWithinAt
   ·
    exact fun q _ => (hasDerivAt_n q).differentiableAt.differentiableWithinAt
   ·
    intro q hq
    rw [interior_Icc] at hq
    rw [(hasDerivAt_n q).deriv]
    have hq0 : 1/4 ≤ q := by linarith [hq.1]
    have hq1 : q ≤ 1/2 := hq.2.le
    have a1 := cos_nonpos_right hq0 hq1
    have a2 := hG ⟨h0, h1⟩ ⟨hq0, hq1⟩ hq.1.le
    simp only [] at a2
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h := hmono ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
  simp only [] at h
  rw [n_half] at h
  exact h
lemma antitoneOn_left :
  AntitoneOn (fun q : ℝ => cos (2*π*(q^2-q-1/16))/cos (2*π*q)) (Set.Ico 0 (1/4)) := by
 apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
 ·
  exact fun q hq =>
   (hasDerivAt_Psi q (cos_pos_left hq.1 hq.2).ne').continuousAt.continuousWithinAt
 ·
  intro q hq
  rw [interior_Ico] at hq
  exact (hasDerivAt_Psi q (cos_pos_left hq.1.le hq.2).ne').differentiableAt.differentiableWithinAt
 ·
  intro q hq
  rw [interior_Ico] at hq
  rw [(hasDerivAt_Psi q (cos_pos_left hq.1.le hq.2).ne').deriv]
  exact div_nonpos_of_nonpos_of_nonneg
   (mul_nonpos_of_nonneg_of_nonpos (by positivity) (n_nonpos_left hq.1.le hq.2.le)) (sq_nonneg _)
lemma antitoneOn_right :
  AntitoneOn (fun q : ℝ => cos (2*π*(q^2-q-1/16))/cos (2*π*q)) (Set.Ioc (1/4) (1/2)) := by
 apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
 ·
  exact fun q hq =>
   (hasDerivAt_Psi q (cos_neg_right hq.1 hq.2).ne).continuousAt.continuousWithinAt
 ·
  intro q hq
  rw [interior_Ioc] at hq
  exact (hasDerivAt_Psi q (cos_neg_right hq.1 hq.2.le).ne).differentiableAt.differentiableWithinAt
 ·
  intro q hq
  rw [interior_Ioc] at hq
  rw [(hasDerivAt_Psi q (cos_neg_right hq.1 hq.2.le).ne).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
   (mul_nonpos_of_nonneg_of_nonpos (by positivity) (n_nonpos_right hq.1.le hq.2.le)) (sq_nonneg _)
lemma half_le_left {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1/4) :
  1/2 ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) := by
 have hπ := Real.pi_pos
 have hc := cos_pos_left h0 h1
 rw [le_div_iff₀ hc, cos_theta_eq, cos_two_pi_eq]
 have hx0 : 0 ≤ π*(1/4-p) := mul_nonneg hπ.le (by linarith)
 have hx1 : π*(1/4-p) ≤ π/4 := by nlinarith
 have e : 2*π*(1/4-p) = 2*(π*(1/4-p)) := by ring
 rw [e, Real.sin_two_mul]
 have s0 : 0 ≤ sin (π*(1/4-p)) := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
 have c1 : cos (π*(1/4-p)) ≤ 1 := Real.cos_le_one _
 have hle : π*(1/4-p) ≤ 2*π*((1/4-p)*(3/4-p)) := by
  have : 0 ≤ π*(1/4-p)*(1/2-2*p) := mul_nonneg hx0 (by linarith)
  nlinarith
 have hup : 2*π*((1/4-p)*(3/4-p)) ≤ π/2 := by
  have : 0 ≤ 2*π*(p*(1-p)) := mul_nonneg (by positivity) (mul_nonneg h0 (by linarith))
  nlinarith
 have hs : sin (π*(1/4-p)) ≤ sin (2*π*((1/4-p)*(3/4-p))) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hup hle
 nlinarith [mul_nonneg s0 (sub_nonneg.mpr c1)]
lemma right_easy {q : ℝ} (h0 : 1/4 < q) (h1 : q ≤ 1/2) :
  cos (2*π*(q^2-q-1/16))/cos (2*π*q)*(2*cos (π*(q-1/4))) ≤ 1 := by
 have hπ := Real.pi_pos
 have hc := cos_neg_right h0 h1
 have hx0 : 0 < π*(q-1/4) := mul_pos hπ (by linarith)
 have hx1 : π*(q-1/4) ≤ π/4 := by nlinarith
 have s0 : 0 < sin (π*(q-1/4)) := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
 have c0 : 0 < cos (π*(q-1/4)) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
 have eu : cos (2*π*(q^2-q-1/16)) = -sin (2*π*((q-1/4)*(3/4-q))) := by
  rw [cos_theta_eq, show 2*π*((1/4-q)*(3/4-q)) = -(2*π*((q-1/4)*(3/4-q))) by ring,
   Real.sin_neg]
 have ec : cos (2*π*q) = -(2*sin (π*(q-1/4))*cos (π*(q-1/4))) := by
  rw [cos_two_pi_eq, show 2*π*(1/4-q) = -(2*(π*(q-1/4))) by ring, Real.sin_neg,
   Real.sin_two_mul]
 have hz0 : 0 ≤ 2*π*((q-1/4)*(3/4-q)) :=
  mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
 have hzle : 2*π*((q-1/4)*(3/4-q)) ≤ π*(q-1/4) := by
  have : 0 ≤ π*(q-1/4)*(2*q-1/2) := mul_nonneg hx0.le (by linarith)
  nlinarith
 have hs : sin (2*π*((q-1/4)*(3/4-q))) ≤ sin (π*(q-1/4)) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hzle
 rw [eu, ec, neg_div_neg_eq, div_mul_eq_mul_div, div_le_one (by positivity)]
 nlinarith [mul_le_mul_of_nonneg_right hs c0.le]
lemma le_half_right {p : ℝ} (h0 : 1/4 < p) (h1 : p ≤ 1/2) :
  cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ 1/2 := by
 have hπ := Real.pi_pos
 have hcont : Continuous (fun q : ℝ =>
   cos (2*π*(p^2-p-1/16))/cos (2*π*p)*(2*cos (π*(q-1/4)))) := by fun_prop
 have ht : Filter.Tendsto (fun q : ℝ =>
   cos (2*π*(p^2-p-1/16))/cos (2*π*p)*(2*cos (π*(q-1/4))))
   (nhdsWithin (1/4) (Set.Ioi (1/4)))
   (nhds (cos (2*π*(p^2-p-1/16))/cos (2*π*p)*(2*cos (π*((1/4:ℝ)-1/4))))) :=
  hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have hev : ∀ᶠ q in nhdsWithin (1/4:ℝ) (Set.Ioi (1/4)),
   cos (2*π*(p^2-p-1/16))/cos (2*π*p)*(2*cos (π*(q-1/4))) ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT h0] with q hq
  have hq1 : q ≤ 1/2 := le_trans hq.2 h1
  have hmono := antitoneOn_right ⟨hq.1, hq1⟩ ⟨h0, h1⟩ hq.2
  simp only [] at hmono
  have c0 : 0 ≤ 2*cos (π*(q-1/4)) := by
   have : 0 ≤ cos (π*(q-1/4)) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [hq.1]
   linarith
  exact le_trans (mul_le_mul_of_nonneg_right hmono c0) (right_easy hq.1 hq1)
 have h := le_of_tendsto ht hev
 rw [sub_self, mul_zero, Real.cos_zero] at h
 linarith
lemma Psi_antitone {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1/2)
  (hcp : cos (2*π*p) ≠ 0) (hcq : cos (2*π*q) ≠ 0) :
  cos (2*π*(q^2-q-1/16))/cos (2*π*q) ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) := by
 have hp4 : p ≠ 1/4 := by
  intro h; apply hcp; rw [h, show 2*π*(1/4:ℝ) = π/2 by ring, Real.cos_pi_div_two]
 have hq4 : q ≠ 1/4 := by
  intro h; apply hcq; rw [h, show 2*π*(1/4:ℝ) = π/2 by ring, Real.cos_pi_div_two]
 rcases lt_or_gt_of_ne hp4 with hp' | hp'
 ·
  rcases lt_or_gt_of_ne hq4 with hq' | hq'
  ·
   have h := antitoneOn_left ⟨hp, hp'⟩ ⟨le_trans hp hpq, hq'⟩ hpq
   simpa only [] using h
  ·
   exact le_trans (le_half_right hq' hq) (half_le_left hp hp')
 ·
  have hq' : 1/4 < q := lt_of_lt_of_le hp' hpq
  have h := antitoneOn_right ⟨hp', le_trans hpq hq⟩ ⟨hq', hq⟩ hpq
  simpa only [] using h
lemma cos_ne_zero_of_ne_quarter {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1/2) (h : b ≠ 1/4) :
  cos (2*π*b) ≠ 0 := by
 rcases lt_or_gt_of_ne h with h' | h'
 ·
  exact (cos_pos_left h0 h').ne'
 ·
  exact (cos_neg_right h' h1).ne
lemma ne_quarter_of_cos_ne_zero {p : ℝ} (hc : cos (2*π*p) ≠ 0) : p ≠ 1/4 := by
 intro h
 apply hc
 rw [h, show 2*π*(1/4:ℝ) = π/2 by ring, Real.cos_pi_div_two]
lemma cos_one_sub (p : ℝ) : cos (2*π*(1-p)) = cos (2*π*p) := by
 rw [show 2*π*(1-p) = 2*π-2*π*p by ring, Real.cos_two_pi_sub]
theorem lo_le_Psi_of_le_left {p b lo : ℝ} (hp0 : 0 ≤ p) (hpb : p ≤ b) (hb : b ≤ 1/2)
  (hcp : cos (2*π*p) ≠ 0)
  (hlo : b ≠ 1/4 → lo ≤ cos (2*π*(b^2-b-1/16))/cos (2*π*b))
  (hlo4 : b = 1/4 → lo ≤ 1/2) :
  lo ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) := by
 by_cases h : b = 1/4
 ·
  have hp : p < 1/4 := lt_of_le_of_ne (h ▸ hpb) (ne_quarter_of_cos_ne_zero hcp)
  exact le_trans (hlo4 h) (half_le_left hp0 hp)
 ·
  exact le_trans (hlo h)
   (Psi_antitone hp0 hpb hb hcp (cos_ne_zero_of_ne_quarter (le_trans hp0 hpb) hb h))
theorem Psi_le_of_ge_left {a p hi : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ 1/2)
  (hcp : cos (2*π*p) ≠ 0)
  (hhi : a ≠ 1/4 → cos (2*π*(a^2-a-1/16))/cos (2*π*a) ≤ hi)
  (hhi4 : a = 1/4 → 1/2 ≤ hi) :
  cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ hi := by
 by_cases h : a = 1/4
 ·
  have hp' : 1/4 < p := lt_of_le_of_ne (h ▸ hap) (Ne.symm (ne_quarter_of_cos_ne_zero hcp))
  exact le_trans (le_half_right hp' hp) (hhi4 h)
 ·
  exact le_trans
   (Psi_antitone ha hap hp (cos_ne_zero_of_ne_quarter ha (le_trans hap hp) h) hcp) (hhi h)
theorem lo_le_Psi_of_ge_right {a p lo : ℝ} (ha : 1/2 ≤ a) (hap : a ≤ p) (hp1 : p ≤ 1)
  (hcp : cos (2*π*p) ≠ 0)
  (hlo : a ≠ 3/4 → lo ≤ cos (2*π*(a^2-a-1/16))/cos (2*π*a))
  (hlo4 : a = 3/4 → lo ≤ 1/2) :
  lo ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) := by
 have h := lo_le_Psi_of_le_left (p := 1-p) (b := 1-a) (lo := lo) (by linarith) (by linarith)
  (by linarith) (by rw [cos_one_sub]; exact hcp)
  (fun hne => by
   rw [Psi_symm]
   exact hlo (fun h => hne (by rw [h]; norm_num)))
  (fun heq => hlo4 (by linarith))
 rw [Psi_symm] at h
 exact h
theorem Psi_le_of_le_right {p b hi : ℝ} (hp : 1/2 ≤ p) (hpb : p ≤ b) (hb : b ≤ 1)
  (hcp : cos (2*π*p) ≠ 0)
  (hhi : b ≠ 3/4 → cos (2*π*(b^2-b-1/16))/cos (2*π*b) ≤ hi)
  (hhi4 : b = 3/4 → 1/2 ≤ hi) :
  cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ hi := by
 have h := Psi_le_of_ge_left (a := 1-b) (p := 1-p) (hi := hi) (by linarith) (by linarith)
  (by linarith) (by rw [cos_one_sub]; exact hcp)
  (fun hne => by
   rw [Psi_symm]
   exact hhi (fun h => hne (by rw [h]; norm_num)))
  (fun heq => hhi4 (by linarith))
 rw [Psi_symm] at h
 exact h
theorem Psi_cell_left {a b p lo hi : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hpb : p ≤ b) (hb : b ≤ 1/2)
  (hcp : cos (2*π*p) ≠ 0)
  (hlo : b ≠ 1/4 → lo ≤ cos (2*π*(b^2-b-1/16))/cos (2*π*b))
  (hlo4 : b = 1/4 → lo ≤ 1/2)
  (hhi : a ≠ 1/4 → cos (2*π*(a^2-a-1/16))/cos (2*π*a) ≤ hi)
  (hhi4 : a = 1/4 → 1/2 ≤ hi) :
  lo ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) ∧
   cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ hi :=
 ⟨lo_le_Psi_of_le_left (le_trans ha hap) hpb hb hcp hlo hlo4,
  Psi_le_of_ge_left ha hap (le_trans hpb hb) hcp hhi hhi4⟩
theorem Psi_cell_right {a b p lo hi : ℝ} (ha : 1/2 ≤ a) (hap : a ≤ p) (hpb : p ≤ b) (hb : b ≤ 1)
  (hcp : cos (2*π*p) ≠ 0)
  (hlo : a ≠ 3/4 → lo ≤ cos (2*π*(a^2-a-1/16))/cos (2*π*a))
  (hlo4 : a = 3/4 → lo ≤ 1/2)
  (hhi : b ≠ 3/4 → cos (2*π*(b^2-b-1/16))/cos (2*π*b) ≤ hi)
  (hhi4 : b = 3/4 → 1/2 ≤ hi) :
  lo ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) ∧
   cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ hi :=
 ⟨lo_le_Psi_of_ge_right ha hap (le_trans hpb hb) hcp hlo hlo4,
  Psi_le_of_le_right (le_trans ha hap) hpb hb hcp hhi hhi4⟩
theorem rs_point_same_of_le {t σ B lo : ℝ} (ht : 0 < t)
  (hσ : σ = (-1:ℝ)^(⌊√(t/(2*π))⌋₊+1))
  (hlo : lo ≤ cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2-(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)-1/16))
     / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)))
  (hB : 5*t^(-(3/4:ℝ))-lo*(t/(2*π))^(-(1/4:ℝ)) < B)
  (hM : B ≤ σ*(2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
     cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n)) :
  5*t^(-(3/4:ℝ)) < σ *
   (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
      cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
    + (-1)^(⌊√(t/(2*π))⌋₊+1)*(t/(2*π))^(-(1/4:ℝ)) *
      (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2-(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)-1/16))
       / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)))) := by
 have hc0 : 0 ≤ (t/(2*π))^(-(1/4:ℝ)) :=
  Real.rpow_nonneg (div_nonneg ht.le (by positivity)) _
 have hεε : (-1:ℝ)^(⌊√(t/(2*π))⌋₊+1)*(-1:ℝ)^(⌊√(t/(2*π))⌋₊+1) = 1 := by
  rw [← mul_pow]; norm_num
 rw [← hσ] at hεε ⊢
 generalize (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
     cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n) = M at hM ⊢
 generalize (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2-(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)-1/16))
       / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))) = Ψ at hlo ⊢
 generalize (t/(2*π))^(-(1/4:ℝ)) = c at hc0 hB ⊢
 have e : σ*(M+σ*c*Ψ) = σ*M+(σ*σ)*(c*Ψ) := by ring
 rw [e, hεε, one_mul]
 have h1 := mul_le_mul_of_nonneg_left hlo hc0
 linarith
theorem rs_point_opp_of_le {t σ B hi : ℝ} (ht : 0 < t)
  (hσ : σ = -(-1:ℝ)^(⌊√(t/(2*π))⌋₊+1))
  (hhi : cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2-(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)-1/16))
     / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)) ≤ hi)
  (hB : 5*t^(-(3/4:ℝ))+hi*(t/(2*π))^(-(1/4:ℝ)) < B)
  (hM : B ≤ σ*(2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
     cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n)) :
  5*t^(-(3/4:ℝ)) < σ *
   (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
      cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
    + (-1)^(⌊√(t/(2*π))⌋₊+1)*(t/(2*π))^(-(1/4:ℝ)) *
      (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2-(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)-1/16))
       / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)))) := by
 have hc0 : 0 ≤ (t/(2*π))^(-(1/4:ℝ)) :=
  Real.rpow_nonneg (div_nonneg ht.le (by positivity)) _
 have hεε : (-1:ℝ)^(⌊√(t/(2*π))⌋₊+1)*(-1:ℝ)^(⌊√(t/(2*π))⌋₊+1) = 1 := by
  rw [← mul_pow]; norm_num
 have hε : (-1:ℝ)^(⌊√(t/(2*π))⌋₊+1) = -σ := by rw [hσ, neg_neg]
 rw [hε] at hεε ⊢
 generalize (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
     cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n) = M at hM ⊢
 generalize (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2-(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)-1/16))
       / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))) = Ψ at hhi ⊢
 generalize (t/(2*π))^(-(1/4:ℝ)) = c at hc0 hB ⊢
 have e : σ*(M + -σ*c*Ψ) = σ*M-((-σ)*(-σ))*(c*Ψ) := by ring
 rw [e, hεε, one_mul]
 have h1 := mul_le_mul_of_nonneg_left hhi hc0
 linarith
lemma quot_bounds_pos {n d A C lo hi : ℝ}
  (hA : |A-281474976710656*(1+n)| ≤ 14500)
  (hC : |C-281474976710656*(1+d)| ≤ 14500)
  (hpos : 281474976725156 < C) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
  (h1 : lo*(C-281474976696156) ≤ A-281474976725156)
  (h2 : A-281474976696156 ≤ hi*(C-281474976725156)) :
  lo ≤ n/d ∧ n/d ≤ hi := by
 obtain ⟨a1, a2⟩ := abs_le.mp hA
 obtain ⟨c1, c2⟩ := abs_le.mp hC
 have hd : 0 < d := by nlinarith
 constructor
 ·
  rw [le_div_iff₀ hd]
  have h3 : lo*(281474976710656*d) ≤ lo*(C-281474976696156) :=
   mul_le_mul_of_nonneg_left (by linarith) hlo0
  have h4 : (281474976710656:ℝ)*(lo*d) ≤ 281474976710656*n := by linarith
  exact le_of_mul_le_mul_left h4 (by norm_num)
 ·
  rw [div_le_iff₀ hd]
  have h3 : hi*(C-281474976725156) ≤ hi*(281474976710656*d) :=
   mul_le_mul_of_nonneg_left (by linarith) hhi0
  have h4 : (281474976710656:ℝ)*n ≤ 281474976710656*(hi*d) := by linarith
  exact le_of_mul_le_mul_left h4 (by norm_num)
lemma quot_bounds_neg {n d A C lo hi : ℝ}
  (hA : |A-281474976710656*(1+n)| ≤ 14500)
  (hC : |C-281474976710656*(1+d)| ≤ 14500)
  (hneg : C < 281474976696156) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
  (h1 : A-281474976696156 ≤ lo*(C-281474976725156))
  (h2 : hi*(C-281474976696156) ≤ A-281474976725156) :
  lo ≤ n/d ∧ n/d ≤ hi := by
 obtain ⟨a1, a2⟩ := abs_le.mp hA
 obtain ⟨c1, c2⟩ := abs_le.mp hC
 have hd : d < 0 := by nlinarith
 constructor
 ·
  rw [le_div_iff_of_neg hd]
  have h3 : lo*(C-281474976725156) ≤ lo*(281474976710656*d) :=
   mul_le_mul_of_nonneg_left (by linarith) hlo0
  have h4 : (281474976710656:ℝ)*n ≤ 281474976710656*(lo*d) := by linarith
  exact le_of_mul_le_mul_left h4 (by norm_num)
 ·
  rw [div_le_iff_of_neg hd]
  have h3 : hi*(281474976710656*d) ≤ hi*(C-281474976696156) :=
   mul_le_mul_of_nonneg_left (by linarith) hhi0
  have h4 : (281474976710656:ℝ)*(hi*d) ≤ 281474976710656*n := by linarith
  exact le_of_mul_le_mul_left h4 (by norm_num)
lemma cos_turn_add_int (x : ℝ) (j : ℤ) : cos (2*π*(x+j)) = cos (2*π*x) := by
 rw [show 2*π*(x+j) = 2*π*x+j*(2*π) by ring, Real.cos_add_int_mul_two_pi]
lemma cos_theta_grid (k un : ℕ) (j : ℤ)
  (h : (un:ℤ) = ((k:ℤ)^2-64*k-256+4096*j)*19342813113834066795298816) :
  cos (2*π*((un:ℝ)/79228162514264337593543950336))
   = cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16)) := by
 have h' : (un:ℝ) = ((k:ℝ)^2-64*k-256+4096*j)*19342813113834066795298816 := by
  exact_mod_cast h
 have e : ((k:ℝ)^2-64*k-256+4096*j)*19342813113834066795298816
   / 79228162514264337593543950336 = ((k:ℝ)/64)^2-(k:ℝ)/64-1/16+j := by ring
 rw [h', e, cos_turn_add_int]
lemma cos_phi_grid (k ud : ℕ) (h : ud = k*1237940039285380274899124224) :
  cos (2*π*((ud:ℝ)/79228162514264337593543950336)) = cos (2*π*((k:ℝ)/64)) := by
 subst h
 congr 1
 push_cast
 ring
theorem Psi_of_fcos_pos {p : ℝ} {un ud : ℕ} {A C lo hi : ℝ}
  (hθ : cos (2*π*((un:ℝ)/79228162514264337593543950336)) = cos (2*π*(p^2-p-1/16)))
  (hφ : cos (2*π*((ud:ℝ)/79228162514264337593543950336)) = cos (2*π*p))
  (hA : |A-281474976710656*(1+cos (2*π*((un:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hC : |C-281474976710656*(1+cos (2*π*((ud:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hpos : 281474976725156 < C) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
  (h1 : lo*(C-281474976696156) ≤ A-281474976725156)
  (h2 : A-281474976696156 ≤ hi*(C-281474976725156)) :
  lo ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) ∧
   cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ hi := by
 rw [← hθ, ← hφ]
 exact quot_bounds_pos hA hC hpos hlo0 hhi0 h1 h2
theorem Psi_of_fcos_neg {p : ℝ} {un ud : ℕ} {A C lo hi : ℝ}
  (hθ : cos (2*π*((un:ℝ)/79228162514264337593543950336)) = cos (2*π*(p^2-p-1/16)))
  (hφ : cos (2*π*((ud:ℝ)/79228162514264337593543950336)) = cos (2*π*p))
  (hA : |A-281474976710656*(1+cos (2*π*((un:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hC : |C-281474976710656*(1+cos (2*π*((ud:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hneg : C < 281474976696156) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
  (h1 : A-281474976696156 ≤ lo*(C-281474976725156))
  (h2 : hi*(C-281474976696156) ≤ A-281474976725156) :
  lo ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) ∧
   cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ hi := by
 rw [← hθ, ← hφ]
 exact quot_bounds_neg hA hC hneg hlo0 hhi0 h1 h2
theorem Psi_grid_of_fcos_pos (k un ud : ℕ) (j : ℤ) {A C lo hi : ℝ}
  (hun : (un:ℤ) = ((k:ℤ)^2-64*k-256+4096*j)*19342813113834066795298816)
  (hud : ud = k*1237940039285380274899124224)
  (hA : |A-281474976710656*(1+cos (2*π*((un:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hC : |C-281474976710656*(1+cos (2*π*((ud:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hpos : 281474976725156 < C) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
  (h1 : lo*(C-281474976696156) ≤ A-281474976725156)
  (h2 : A-281474976696156 ≤ hi*(C-281474976725156)) :
  lo ≤ cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ∧
   cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ≤ hi :=
 Psi_of_fcos_pos (cos_theta_grid k un j hun) (cos_phi_grid k ud hud) hA hC hpos hlo0 hhi0 h1 h2
theorem Psi_grid_of_fcos_neg (k un ud : ℕ) (j : ℤ) {A C lo hi : ℝ}
  (hun : (un:ℤ) = ((k:ℤ)^2-64*k-256+4096*j)*19342813113834066795298816)
  (hud : ud = k*1237940039285380274899124224)
  (hA : |A-281474976710656*(1+cos (2*π*((un:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hC : |C-281474976710656*(1+cos (2*π*((ud:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hneg : C < 281474976696156) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
  (h1 : A-281474976696156 ≤ lo*(C-281474976725156))
  (h2 : hi*(C-281474976696156) ≤ A-281474976725156) :
  lo ≤ cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ∧
   cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ≤ hi :=
 Psi_of_fcos_neg (cos_theta_grid k un j hun) (cos_phi_grid k ud hud) hA hC hneg hlo0 hhi0 h1 h2
theorem Psi_grid_int_pos (k un ud : ℕ) (j : ℤ) (A C L H D : ℕ)
  (hun : (un:ℤ) = ((k:ℤ)^2-64*k-256+4096*j)*19342813113834066795298816)
  (hud : ud = k*1237940039285380274899124224)
  (hA : |(A:ℝ)-281474976710656*(1+cos (2*π*((un:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hC : |(C:ℝ)-281474976710656*(1+cos (2*π*((ud:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hD : 0 < D) (hpos : 281474976725156 < C)
  (h1 : (L:ℤ)*((C:ℤ)-281474976696156) ≤ ((A:ℤ)-281474976725156)*D)
  (h2 : ((A:ℤ)-281474976696156)*D ≤ (H:ℤ)*((C:ℤ)-281474976725156)) :
  (L:ℝ)/D ≤ cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ∧
   cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ≤ (H:ℝ)/D := by
 have hD' : (0:ℝ) < D := by exact_mod_cast hD
 have h1' : (L:ℝ)*((C:ℝ)-281474976696156) ≤ ((A:ℝ)-281474976725156)*D := by
  exact_mod_cast h1
 have h2' : ((A:ℝ)-281474976696156)*D ≤ (H:ℝ)*((C:ℝ)-281474976725156) := by
  exact_mod_cast h2
 refine Psi_grid_of_fcos_pos k un ud j hun hud hA hC (by exact_mod_cast hpos)
  (div_nonneg (Nat.cast_nonneg L) hD'.le) (div_nonneg (Nat.cast_nonneg H) hD'.le) ?_ ?_
 ·
  rw [div_mul_eq_mul_div, div_le_iff₀ hD']
  exact h1'
 ·
  rw [div_mul_eq_mul_div, le_div_iff₀ hD']
  exact h2'
theorem Psi_grid_int_neg (k un ud : ℕ) (j : ℤ) (A C L H D : ℕ)
  (hun : (un:ℤ) = ((k:ℤ)^2-64*k-256+4096*j)*19342813113834066795298816)
  (hud : ud = k*1237940039285380274899124224)
  (hA : |(A:ℝ)-281474976710656*(1+cos (2*π*((un:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hC : |(C:ℝ)-281474976710656*(1+cos (2*π*((ud:ℝ)/79228162514264337593543950336)))| ≤ 14500)
  (hD : 0 < D) (hneg : C < 281474976696156)
  (h1 : ((A:ℤ)-281474976696156)*D ≤ (L:ℤ)*((C:ℤ)-281474976725156))
  (h2 : (H:ℤ)*((C:ℤ)-281474976696156) ≤ ((A:ℤ)-281474976725156)*D) :
  (L:ℝ)/D ≤ cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ∧
   cos (2*π*(((k:ℝ)/64)^2-(k:ℝ)/64-1/16))/cos (2*π*((k:ℝ)/64)) ≤ (H:ℝ)/D := by
 have hD' : (0:ℝ) < D := by exact_mod_cast hD
 have h1' : ((A:ℝ)-281474976696156)*D ≤ (L:ℝ)*((C:ℝ)-281474976725156) := by
  exact_mod_cast h1
 have h2' : (H:ℝ)*((C:ℝ)-281474976696156) ≤ ((A:ℝ)-281474976725156)*D := by
  exact_mod_cast h2
 refine Psi_grid_of_fcos_neg k un ud j hun hud hA hC (by exact_mod_cast hneg)
  (div_nonneg (Nat.cast_nonneg L) hD'.le) (div_nonneg (Nat.cast_nonneg H) hD'.le) ?_ ?_
 ·
  rw [div_mul_eq_mul_div, le_div_iff₀ hD']
  exact h1'
 ·
  rw [div_mul_eq_mul_div, div_le_iff₀ hD']
  exact h2'
end PsiBound

-- Back end, thresholds: the correction function on a segment.
namespace BackThr
open Finset Real
theorem psi_seg {C p LO HI : ℝ} {Q m : ℕ} {lo hi : ℕ → ℝ} (hQ : 0 < Q) (hC : C = 4*(Q : ℝ)) (hm : m < 4*Q)
  (htab : ∀ i ≤ 4*Q, (i ≠ Q → i ≠ 3*Q →
    lo i ≤ cos (2*π*(((i : ℝ)/C)^2-((i : ℝ)/C)-1/16))/cos (2*π*((i : ℝ)/C)) ∧
    cos (2*π*(((i : ℝ)/C)^2-((i : ℝ)/C)-1/16))/cos (2*π*((i : ℝ)/C)) ≤ hi i) ∧
   (i = Q ∨ i = 3*Q → lo i ≤ 1/2 ∧ 1/2 ≤ hi i))
  (hLO : ∀ i, m ≤ i+1 → i ≤ m+1 → LO ≤ lo i) (hHI : ∀ i, m ≤ i+1 → i ≤ m+1 → hi i ≤ HI)
  (hcos : cos (2*π*p) ≠ 0) (hp0 : 0 ≤ p) (hp1 : ((m : ℝ)-1)/C ≤ p) (hp2 : p ≤ ((m : ℝ)+1)/C) :
  LO ≤ cos (2*π*(p^2-p-1/16))/cos (2*π*p) ∧
   cos (2*π*(p^2-p-1/16))/cos (2*π*p) ≤ HI := by
 have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
 have hCp : 0 < C := by rw [hC]; positivity
 have q4 : ∀ v : ℝ, v/C = 1/4 ↔ v = Q := fun v => by
  rw [hC, div_eq_iff (by positivity)]; constructor <;> intro h <;> linarith only [h]
 have q34 : ∀ v : ℝ, v/C = 3/4 ↔ v = 3*Q := fun v => by
  rw [hC, div_eq_iff (by positivity)]; constructor <;> intro h <;> linarith only [h]
 obtain ⟨k, hk1, hk2, hkm, hmk⟩ : ∃ k : ℕ, (k : ℝ)/C ≤ p ∧ p ≤ ((k : ℝ)+1)/C ∧ m ≤ k+1 ∧ k ≤ m := by
  rcases le_or_gt ((m : ℝ)/C) p with h | h
  ·
   exact ⟨m, h, hp2, by omega, le_rfl⟩
  ·
   rcases Nat.eq_zero_or_pos m with rfl | hm0
   ·
    rw [Nat.cast_zero, zero_div] at h; linarith only [h, hp0]
   ·
    refine ⟨m-1, ?_, ?_, by omega, by omega⟩
    ·
     rw [Nat.cast_sub hm0, Nat.cast_one]; exact hp1
    ·
     rw [Nat.cast_sub hm0, Nat.cast_one, sub_add_cancel]; exact h.le
 have hL1 := hLO k hkm (by omega)
 have hL2 := hLO (k+1) (by omega) (by omega)
 have hH1 := hHI k hkm (by omega)
 have hH2 := hHI (k+1) (by omega) (by omega)
 have t1 := htab k (by omega)
 have t2 := htab (k+1) (by omega)
 rw [Nat.cast_add_one] at t2
 have c1 : (k : ℝ)/C = 1/4 ↔ k = Q := (q4 _).trans (by norm_cast)
 have c2 : ((k : ℝ)+1)/C = 1/4 ↔ k+1 = Q := (q4 _).trans (by norm_cast)
 have c3 : (k : ℝ)/C = 3/4 ↔ k = 3*Q := (q34 _).trans (by norm_cast)
 have c4 : ((k : ℝ)+1)/C = 3/4 ↔ k+1 = 3*Q := (q34 _).trans (by norm_cast)
 rcases lt_or_ge k (2*Q) with hk | hk
 ·
  have hb : ((k : ℝ)+1)/C ≤ 1/2 := by
   rw [hC, div_le_iff₀ (by positivity)]
   have : ((k+1 : ℕ) : ℝ) ≤ ((2*Q : ℕ) : ℝ) := Nat.cast_le.mpr hk
   push_cast at this; linarith only [this]
  exact PsiBound.Psi_cell_left (by positivity) hk1 hk2 hb hcos
   (fun h => hL2.trans (t2.1 (fun e => h (c2.mpr e)) (by omega)).1)
   (fun h => hL2.trans (t2.2 (Or.inl (c2.mp h))).1)
   (fun h => (t1.1 (fun e => h (c1.mpr e)) (by omega)).2.trans hH1)
   (fun h => (t1.2 (Or.inl (c1.mp h))).2.trans hH1)
 ·
  have ha : 1/2 ≤ (k : ℝ)/C := by
   rw [hC, le_div_iff₀ (by positivity)]
   have : ((2*Q : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
   push_cast at this; linarith only [this]
  have hb : ((k : ℝ)+1)/C ≤ 1 := by
   rw [hC, div_le_iff₀ (by positivity)]
   have : ((k+1 : ℕ) : ℝ) ≤ ((4*Q : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
   push_cast at this; linarith only [this]
  exact PsiBound.Psi_cell_right ha hk1 hk2 hb hcos
   (fun h => hL1.trans (t1.1 (by omega) (fun e => h (c3.mpr e))).1)
   (fun h => hL1.trans (t1.2 (Or.inr (c3.mp h))).1)
   (fun h => (t2.1 (by omega) (fun e => h (c4.mpr e))).2.trans hH2)
   (fun h => (t2.2 (Or.inr (c4.mp h))).2.trans hH2)
end BackThr

/-- The block from 200 to 15000000 (indices 0 to 32672085) from the second-order condition at its 54 listed
points, the punctured block from 2573599/256 on, and the punctured block of the low part from 200 to 2573599/256. -/
theorem upper_main : (∀ x ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0), (1123536353/65536,0), (1397553207/65536,0), (1442842539/65536,0), (2174444078/65536,0), (3340100132/65536,0), (3753487557/65536,0), (4137760980/65536,1), (4369815019/65536,0), (4701087896/65536,1), (5175693019/65536,0), (11340511992/65536,0), (11944496940/65536,0), (12928219121/65536,1), (14345845616/65536,1), (15336531657/65536,0), (17699392611/65536,0), (17904020094/65536,0), (19837767230/65536,0), (23833553621/65536,0), (26334209232/65536,0), (28943962788/65536,0), (29723251861/65536,0), (30174276844/65536,0), (33519363625/65536,1), (36381453443/65536,1), (39317888998/65536,1), (42288804199/65536,0), (43471241858/65536,1), (46661894387/65536,1), (51370990014/65536,0), (71713562846/65536,0), (98356801923/65536,0), (116607733318/65536,1), (128566820535/65536,0), (139238140956/65536,0), (141547776041/65536,1), (145368634861/65536,1), (153159454435/65536,0), (173734927542/65536,0), (243875898855/65536,0), (282907932640/65536,1), (317328186931/65536,0), (322862455311/65536,0), (429480431297/65536,1), (615002592015/65536,0), (747905162454/65536,1)] : List (ℚ × ℕ)),
 let t : ℝ := ((x.1 : ℚ) : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^x.2 *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
 / (96*π^2*a)))) →
    H4 →
    (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 10126 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 10126 = 2573599/256 ∧
 ∀ i : ℕ, i < 10126 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (0+i) % 2) ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0)] : List (ℚ × ℕ))) →
    (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 32672085 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 32672085 = 15000000 ∧
 ∀ i : ℕ, i < 32672085 →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))
 ∨ (1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
 / (96*π^2*a))))) := by
  intro h1 h2 h3
  exact OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.exc_convert h1 (OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.prs_concat h3 h2)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H1 :=
  fun h1 h2 h3 h4 => top_main h1.1 h2 h3.1 (upper_main h1.2 h4 h3.2)

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2
