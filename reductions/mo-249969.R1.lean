import OMAStatements.S_mo_249969

/-!
# Two probability estimates for rectangular Gaussian matrices

Credit: @mariebks. The source question is https://mathoverflow.net/questions/249969.
For dimensions in fixed proportions, the two hypotheses bound the cost of making each
cross inner product positive by constant multiples of the same scale. The lower bound
on the cost is the upper bound on the probability. Conditioning on the large singular
directions of the first matrix gives a route to it. For the other direction, one can
force a common positive coordinate in all rows and columns. The full clique event in
Deka, Luo and Wu (https://arxiv.org/abs/2510.09196, Theorem 2.2) also implies this
one-sided probability estimate.
-/

namespace OMA.R_mo_249969_R1

open Filter OMA.S_mo_249969
open scoped Topology

/-- Upper probability estimate from conditioning on the first matrix. -/
def H1 : Prop := ∀ α β : ℝ, 0 < α → 0 < β → (dimensionFilter α β).NeBot →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d in dimensionFilter α β,
    c * (d.2.1 : ℝ) ^ (3/2 : ℝ) * Real.sqrt (Real.log (d.2.1 : ℝ)) ≤
      -Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2)

/-- Lower probability estimate from a common positive coordinate. -/
def H2 : Prop := ∀ α β : ℝ, 0 < α → 0 < β → (dimensionFilter α β).NeBot →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d in dimensionFilter α β,
    -Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2) ≤
      C * (d.2.1 : ℝ) ^ (3/2 : ℝ) * Real.sqrt (Real.log (d.2.1 : ℝ))

theorem below_limit {ι : Type*} {l : Filter ι} {n F : ι → ℝ} {c r : ℝ}
    (hn : Tendsto n l atTop) (hc : 0 < c) (hr : r ≤ 3/2)
    (hl : ∀ᶠ i in l, c * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i)) ≤ F i) :
    Tendsto (fun i => (-F i / n i ^ r : ℝ)) l atBot := by
  have hbase : Tendsto (fun i => c * Real.sqrt (Real.log (n i))) l atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hn))
  have hdiv : Tendsto (fun i => F i / n i ^ r) l atTop := by
    apply tendsto_atTop_mono' l _ hbase
    filter_upwards [hl, hn.eventually_ge_atTop 1] with i hi hi1
    have hn0 : 0 < n i := lt_of_lt_of_le zero_lt_one hi1
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 r)).mpr
    calc
      _ ≤ c * Real.sqrt (Real.log (n i)) * n i ^ (3/2 : ℝ) := by
        gcongr
      _ = c * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i)) := by ring
      _ ≤ _ := hi
  simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hdiv

theorem above_limit {ι : Type*} {l : Filter ι} {n F : ι → ℝ} {C r : ℝ}
    (hn : Tendsto n l atTop) (hr : 3/2 < r)
    (hpos : ∀ᶠ i in l, 0 ≤ F i)
    (hu : ∀ᶠ i in l, F i ≤ C * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i))) :
    Tendsto (fun i => (-F i / n i ^ r : ℝ)) l (𝓝 0) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (1/2 : ℝ) (sub_pos.mpr hr)).tendsto_div_nhds_zero.comp hn
  have hs : Tendsto (fun i => C * (Real.sqrt (Real.log (n i)) / n i ^ (r-3/2))) l (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def, mul_zero] using hsmall.const_mul C
  have hdiv : Tendsto (fun i => F i / n i ^ r) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    · filter_upwards [hpos, hn.eventually_gt_atTop 0] with i hi hn0
      exact div_nonneg hi (Real.rpow_pos_of_pos hn0 _).le
    · filter_upwards [hu, hn.eventually_gt_atTop 0] with i hi hn0
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hn0 r)).mpr
      have hpow : n i ^ r = n i ^ (r-3/2 : ℝ) * n i ^ (3/2 : ℝ) := by
        rw [← Real.rpow_add hn0]; ring_nf
      rw [hpow]
      have hne := (Real.rpow_pos_of_pos hn0 (r-3/2)).ne'
      apply hi.trans_eq
      field_simp
  simpa only [neg_zero, neg_div] using hdiv.neg

/-- The two estimates classify every admissible exponent, including the boundary. -/
theorem admissible_iff (hl : H1) (hu : H2) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : (dimensionFilter α β).NeBot) (r : ℝ) :
    r ∈ exponents α β ↔ 1 < r ∧ r ≤ 3/2 := by
  let n := fun d : ℕ × ℕ × ℕ => (d.2.1 : ℝ)
  let F := fun d : ℕ × ℕ × ℕ => -Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2)
  let l := dimensionFilter α β
  have hnat : Tendsto (fun d : ℕ × ℕ × ℕ => d.2.1) l atTop := tendsto_comap.mono_left inf_le_left
  have hn : Tendsto n l atTop := tendsto_natCast_atTop_atTop.comp hnat
  obtain ⟨c,hc,hlow⟩ := hl α β hα hβ hne
  obtain ⟨C,_,hupp⟩ := hu α β hα hβ hne
  change (∀ᶠ i in l, c * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i)) ≤ F i) at hlow
  change (∀ᶠ i in l, F i ≤ C * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i))) at hupp
  have hpos : ∀ᶠ i in l, 0 ≤ F i := by
    filter_upwards [hlow, hn.eventually_gt_atTop 0] with i hi hn0
    exact le_trans (by positivity) hi
  constructor
  · rintro ⟨h1,L,hL,hlim⟩
    refine ⟨h1, le_of_not_gt (fun hgt => ?_)⟩
    have h0 := (continuous_coe_real_ereal.tendsto 0).comp (above_limit hn hgt hpos hupp)
    have h0' : Tendsto (fun d : ℕ × ℕ × ℕ =>
        ((Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2) / (d.2.1 : ℝ) ^ r : ℝ) : EReal))
        l (𝓝 0) := by simpa only [Function.comp_def,F,n,neg_neg,EReal.coe_zero] using h0
    have hz := tendsto_nhds_unique hlim h0'
    exact hL.ne hz
  · rintro ⟨h1,hr⟩
    refine ⟨h1,⊥,EReal.bot_lt_coe (0 : ℝ),?_⟩
    have h := EReal.tendsto_coe_atBot.comp (below_limit hn hc hr hlow)
    simpa only [Function.comp_def,F,n,neg_neg] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_249969.main := by
  intro hl hu α β hα hβ hn
  refine ⟨3/2, (admissible_iff hl hu hα hβ hn _).2 ⟨by norm_num,le_rfl⟩, ?_⟩
  intro r hr
  exact ((admissible_iff hl hu hα hβ hn r).1 hr).2

end OMA.R_mo_249969_R1
