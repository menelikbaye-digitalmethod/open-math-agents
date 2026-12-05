import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3
import Mathlib

/-! Dusart's inequality from four statements, chosen so that the block of sign data is a direct
hypothesis of this reduction and every other branch is short.

* `H1`: the sign data from height 14 to 200 (LOW), and the prime-counting bound under the Riemann
  hypothesis up to height 15000000 (the explicit-formula side).
* `H2`: the Riemann-Siegel formula with one and with two correction terms (RS and RS2).
* `H3`: Turing's bound for the integral of the error of the zero count (TURTH), and the sign data in
  the window from 15000000 to 15000040 (TAIL).
* `H4`: the sign data from 200 to 15000000 (BULK): 32672085 sample points with alternating certified
  signs.  Nothing in it depends on how the points are computed or grouped into files.

`main` is Turing's method: the sign data give at least as many zeros on the critical line as
Turing's bound allows in all, so every zero up to height 15000000 is one of them (`za_of_sign`,
`sign_of_bulk`). The lemmas after `sign_of_bulk` are not used by `main`; they are here for the files
below `H4`, which all import this file. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1

open Real

/-- LOW, and: the Riemann hypothesis up to height 15000000 with no zero up to height 14 implies
Dusart's inequality from 5393 on. -/
def H1 : Prop := (∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
    ∀ i : ℕ, i ≤ 79 →
      0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re) ∧
  ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
    ρ.re = 1/2 ∧ 14 < |ρ.im|) →
   (∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting))

/-- RS and RS2. -/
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

/-- TURTH and TAIL. -/
def H3 : Prop := (∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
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
    (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i))

/-- BULK. -/
def H4 : Prop := ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 32672085 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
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
               / (96*π^2*a))))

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
lemma za_of_sign (h1 : H1) (hRS12 : H2) (h3 : H3)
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
lemma sign_of_bulk (h3 : H3) (hB : H4) :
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

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H1 := by
  intro h1 h2 h3 h4
  exact h1.2 (za_of_sign h1 h2 h3 (sign_of_bulk h3 h4))

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1
