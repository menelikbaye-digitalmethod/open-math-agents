import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1
import Mathlib

/-!
# From additive energy of the derivative spectrum to a linear phase correlation

The leaf `R3.H2.R3.H1.R2.H2.R1.H4` assumes a derivative spectrum `ξ : ZMod q → ZMod q` whose
graph `Γ = {(h, ξ h)}` carries many additive quadruples, `Q ≥ c₁ α ^ K₁ q ^ 3`, where
`Q = #{(h₁, h₂, h₃, h₄) : h₁ + h₂ = h₃ + h₄, ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄}`.
With `e(t) = exp (2 π i t.val / q)` and the graph Fourier coefficient
`Γ̂(r, s) = ∑_h e(r h + s ξ h)`, this reduction converts that energy into a single large
nontrivial coefficient: some `(r, s)` with `s ≠ 0` and `|Γ̂(r, s)| ^ 2 ≥ c₁ α ^ K₁ q ^ 2 / 2`.
Writing `m = -r / s`, this says that `h ↦ s (ξ h - m h)` is biased, so `ξ` correlates with a
linear function of `h`. It is the Fourier form of a first Freiman-type linearization of `ξ`.

* `H1` (graph `L^4` identity). `∑_{r,s} |Γ̂(r, s)| ^ 4 = q ^ 2 Q` for every `ξ`. The proof
  expands the fourth power and applies orthogonality of characters in `r` and in `s`.
* `H2` (graph Parseval). `∑_{r,s} |Γ̂(r, s)| ^ 2 = q ^ 3` for every `ξ`.
* `H3` (open core). It is the leaf with the large nontrivial coefficient added to its premise.

`main`: the row `s = 0` is trivial, since `Γ̂(0, 0) = q` and `Γ̂(r, 0) = 0` for `r ≠ 0`. If every
coefficient with `s ≠ 0` satisfied `|Γ̂| ^ 2 < B = c₁ α ^ K₁ q ^ 2 / 2`, then `H1` and `H2` would
give `q ^ 2 Q ≤ q ^ 4 + B q ^ 3` (`L^4 ≤ max · L^2` off the trivial row). With
`Q ≥ c₁ α ^ K₁ q ^ 3` this forces `c₁ α ^ K₁ q ≤ 2`. That is impossible for large `q`, because
`α > ε = exp (-c (log log q) ^ A)`, `ε ≤ c₁ / 2` eventually, and `ε ^ (K₁ + 1) q ≥ 2` eventually.

`H3` is implied by the leaf, because its premise only adds a conjunct to the leaf's premise.
So `H3` is an honest weakening of the leaf: the hard core (the quasi-polynomial 4-AP density
increment) stays open. The statement `exp_superpolylog_dense` is copied from the merged parent
reduction `R3.H2.R3.H1.R2.H2.R1`. The character helpers follow the merged
`R1.H2.R1.H1.R1.H1.R1.H1.R1` (`parseval_fourth`) and use `ZMod.stdAddChar`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Graph `L^4` identity: the fourth moment of the graph Fourier transform of `ξ` is `q ^ 2`
times the additive energy of the graph of `ξ`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (ξ : ZMod q → ZMod q),
    ∑ r : ZMod q, ∑ s : ZMod q,
      ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 4 =
    (q : ℝ) ^ 2 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
          ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card : ℕ) : ℝ)

/-- Parseval identity for the graph of `ξ`. -/
def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (ξ : ZMod q → ZMod q),
    ∑ r : ZMod q, ∑ s : ZMod q,
      ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 =
    (q : ℝ) ^ 3

/-- Super-polylogarithmic 4-AP existence from a derivative spectrum with large additive energy
and a large nontrivial graph Fourier coefficient. -/
def H3 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ (ξ : ZMod q → ZMod q) (r s : ZMod q),
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
                ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card : ℕ) : ℝ) ∧
          s ≠ 0 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 2 / 2 ≤
            ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

lemma phase_eq {q : ℕ} [Fact q.Prime] (j : ZMod q) :
    Complex.exp (2 * π * Complex.I * ((j.val : ℕ) : ℂ) / (q : ℂ)) = (ZMod.stdAddChar j : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma orth {q : ℕ} [Fact q.Prime] (b : ZMod q) :
    ∑ x : ZMod q, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  simpa [ZMod.card] using h

/-- The row `s = 0` of the graph Fourier transform. -/
lemma ghat_row_zero {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r : ZMod q) :
    ∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + 0 * ξ h).val : ℕ) : ℂ) / (q : ℂ)) =
      if r = 0 then (q : ℂ) else 0 := by
  simp_rw [phase_eq]
  have hh : ∀ h : ZMod q, r * h + 0 * ξ h = h * r := fun h => by ring
  simp_rw [hh]
  exact orth r

lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]; exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with p ht hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogp_eq : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * t ^ A + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

/-- The density threshold `exp (-c (log log q) ^ A)` eventually drops below any `δ > 0`. -/
lemma exp_superpolylog_le {A c δ : ℝ} (hA : 1 < A) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) ≤ δ := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hloglog_top
  have hmul : Tendsto (fun p : ℕ => c * Real.log (Real.log (p : ℝ)) ^ A) atTop atTop :=
    hpow.const_mul_atTop hc
  have hexp : Tendsto (fun p : ℕ => Real.exp (-(c * Real.log (Real.log (p : ℝ)) ^ A)))
      atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  filter_upwards [hexp.eventually (ge_mem_nhds hδ)] with p hp
  simpa only [neg_mul] using hp

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1.H4
  intro c₁ K₁ hc₁
  obtain ⟨A, c, hA, hc, hev⟩ := h3 c₁ K₁ hc₁
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev, exp_superpolylog_dense hA hc (K₁ + 1),
    exp_superpolylog_le hA hc (half_pos hc₁)] with q hq hdense hsmall
  intro hfact E α f hcard hex
  obtain ⟨ξ, hspec, hen⟩ := hex
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith [hdense.1]
  set ε : ℝ := Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) with hε
  have hεpos : 0 < ε := Real.exp_pos _
  have hαε : ε < α := by
    show ε < (E.card : ℝ) / (q : ℝ)
    rw [lt_div_iff₀ hqpos]
    linarith
  have hα0 : 0 ≤ α := by linarith
  have hD0 : 0 ≤ c₁ * α ^ K₁ := mul_nonneg hc₁.le (pow_nonneg hα0 _)
  have hDq : 4 ≤ c₁ * α ^ K₁ * (q : ℝ) := by
    have hpow : ε ^ K₁ ≤ α ^ K₁ := pow_le_pow_left₀ hεpos.le hαε.le K₁
    have h2 : 2 ≤ ε ^ (K₁ + 1) * (q : ℝ) := hdense.2
    have hεK : 0 ≤ ε ^ K₁ * (q : ℝ) := by positivity
    calc (4 : ℝ) ≤ 2 * (ε ^ (K₁ + 1) * (q : ℝ)) := by linarith
      _ = (2 * ε) * (ε ^ K₁ * (q : ℝ)) := by ring
      _ ≤ c₁ * (ε ^ K₁ * (q : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) hεK
      _ ≤ c₁ * (α ^ K₁ * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hqpos.le) hc₁.le
      _ = c₁ * α ^ K₁ * (q : ℝ) := by ring
  have hbias : ∃ r s : ZMod q, s ≠ 0 ∧ c₁ * α ^ K₁ * (q : ℝ) ^ 2 / 2 ≤
      ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    by_contra hneg
    push Not at hneg
    have hB0 : 0 ≤ c₁ * α ^ K₁ * (q : ℝ) ^ 2 / 2 := by positivity
    have hpt : ∀ r s : ZMod q,
        ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 4 ≤
          (if r = 0 then (if s = 0 then (q : ℝ) ^ 4 else 0) else 0) +
          c₁ * α ^ K₁ * (q : ℝ) ^ 2 / 2 *
            ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
      intro r s
      by_cases hs : s = 0
      · subst hs
        rw [ghat_row_zero ξ r]
        by_cases hr : r = 0
        · simp only [hr, if_true, Complex.norm_natCast]
          have : 0 ≤ c₁ * α ^ K₁ * (q : ℝ) ^ 2 / 2 * (q : ℝ) ^ 2 := by positivity
          linarith
        · simp [hr]
      · have hlt := hneg r s hs
        simp only [hs, if_false, ite_self, zero_add]
        nlinarith [sq_nonneg ‖∑ h : ZMod q,
          Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖]
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (ZMod q))) =>
      Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (ZMod q))) => hpt r s
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [h1 q ξ, h2 q ξ] at hsum
    have hite : ∑ r : ZMod q, ∑ s : ZMod q,
        (if r = 0 then (if s = 0 then (q : ℝ) ^ 4 else 0) else 0) = (q : ℝ) ^ 4 := by
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · simp
      · intro r _ hr
        simp [hr]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    rw [hite] at hsum
    have hen2 : (q : ℝ) ^ 2 * (c₁ * α ^ K₁ * (q : ℝ) ^ 3) ≤ (q : ℝ) ^ 2 *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
            ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hen (by positivity)
    have hkey : (q : ℝ) ^ 4 * (c₁ * α ^ K₁ * (q : ℝ)) ≤ (q : ℝ) ^ 4 * 2 := by
      have := le_trans hen2 hsum
      nlinarith
    have hq4 : (0 : ℝ) < (q : ℝ) ^ 4 := by positivity
    have := le_of_mul_le_mul_left hkey hq4
    linarith
  obtain ⟨r, s, hs, hrs⟩ := hbias
  exact hq E hcard ⟨ξ, r, s, hspec, hen, hs, hrs⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31
