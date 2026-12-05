import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1

-- Credit: @Oceanswave

/-!
# Finite-Net Uniformization Reduction for Montgomery Pair Correlation of Zeta Zeros

`riemannZeta.distinct_prop_one_hundred.R1.H1` asks for the pair-correlation lower bound
`((∫ v in 0..u, 1 - sinc (π v) ^ 2) - ε) * N(0, T) ≤ ∑_{z, w ∈ Z, 0 < w.im - z.im ≤ u / L} m(z) m(w)`
to hold **uniformly** for all `u ∈ [1 / 2, B]` for sufficiently large `T`.

Because the Montgomery pair-correlation integral `u ↦ ∫ v in 0..u, 1 - sinc (π v) ^ 2` is
1-Lipschitz (`1 - sinc(π v)^2 ≤ 1`) and the pair-counting sum is monotone nondecreasing in `u`,
any finite lower `(ε / 2)`-net `G ⊆ [1 / 2, B]` upgrades pointwise fixed-`u` lower bounds into
the full uniform bound over `[1 / 2, B]`:
* `H1`: **1-Lipschitz Integral Bound & Finite Lower `ε`-Net**:
  1. For all `a ≤ b`, `(∫ v in 0..b, 1 - Real.sinc (Real.pi * v) ^ 2) - (∫ v in 0..a, 1 - Real.sinc (Real.pi * v) ^ 2) ≤ b - a`.
  2. For all `1 ≤ B` and `0 < ε`, there exists a finite net `G : Finset ℝ` in `[1 / 2, ∞)`
     approximating every `x ∈ [1 / 2, B]` from below within `ε`.
* `H2`: **Pointwise Fixed-`u` Pair-Correlation Lower Bound**: for each fixed `u ≥ 1 / 2` and
  `ε > 0`, eventually as `T → ∞` there is a finite subset `S ⊆ Z × Z` of positive-spacing
  zero pairs with `(w.im - z.im) * L ≤ u` whose multiplicity-weighted sum meets the pair
  correlation lower bound.
-/

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1

/-- 1-Lipschitz bound for the Montgomery pair-correlation integral `∫ v in 0..u, 1 - sinc(π v)^2`
together with finite lower `ε`-nets covering `[1 / 2, B]`. -/
def H1 : Prop :=
  (∀ a b : ℝ, a ≤ b →
    (∫ v in (0 : ℝ)..b, 1 - Real.sinc (Real.pi * v) ^ 2) -
    (∫ v in (0 : ℝ)..a, 1 - Real.sinc (Real.pi * v) ^ 2) ≤ b - a) ∧
  (∀ B ε : ℝ, 1 ≤ B → 0 < ε →
    ∃ G : Finset ℝ, (∀ u ∈ G, (1 / 2 : ℝ) ≤ u) ∧
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) B, ∃ u ∈ G, u ≤ x ∧ x - u ≤ ε)

/-- Pointwise fixed-`u` (`1 / 2 ≤ u`) pair-correlation lower bound for nontrivial zeros of
`riemannZeta`. -/
def H2 : Prop :=
  ∀ u : ℝ, (1 / 2 : ℝ) ≤ u → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = ZetaZeros.nontrivialZeros riemannZeta 0 T →
      let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
      let L := Real.log T / (2 * Real.pi)
      ∃ S : Finset (ℂ × ℂ),
        (∀ p ∈ S, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im < p.2.im ∧ (p.2.im - p.1.im) * L ≤ u) ∧
        ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε) *
          (ZetaZeros.N riemannZeta 0 T : ℝ) ≤
        ∑ p ∈ S, m p.1 * m p.2

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R1.H1 := by
  classical
  intro ⟨hlip, hnet⟩ h2 B hB ε hε
  obtain ⟨G, hG_ge, hG_cov⟩ := hnet B (ε / 2) hB (by linarith)
  have hall : ∀ᶠ T : ℝ in Filter.atTop, ∀ u ∈ G,
      ∀ Z : Finset ℂ, (Z : Set ℂ) = ZetaZeros.nontrivialZeros riemannZeta 0 T →
        let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
        let L := Real.log T / (2 * Real.pi)
        ∃ S : Finset (ℂ × ℂ),
          (∀ p ∈ S, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im < p.2.im ∧ (p.2.im - p.1.im) * L ≤ u) ∧
          ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε / 2) *
            (ZetaZeros.N riemannZeta 0 T : ℝ) ≤
          ∑ p ∈ S, m p.1 * m p.2 :=
    (Filter.eventually_all_finset G).mpr fun u hu => h2 u (hG_ge u hu) (ε / 2) (by linarith)
  filter_upwards [hall] with T hT
  intro Z hZ x hx
  obtain ⟨u, huG, hux, hxu⟩ := hG_cov x hx
  obtain ⟨S, hS_mem, hS_le⟩ := hT u huG Z hZ
  let m : ℂ → ℝ := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
  let L : ℝ := Real.log T / (2 * Real.pi)
  have hint :
      (∫ v in (0 : ℝ)..x, 1 - Real.sinc (Real.pi * v) ^ 2) - ε ≤
      (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε / 2 := by
    have hdiff := hlip u x hux
    linarith
  have hN_nn : (0 : ℝ) ≤ (ZetaZeros.N riemannZeta 0 T : ℝ) := Nat.cast_nonneg _
  have hS_sub : S ⊆ (Z ×ˢ Z).filter (fun p => p.1.im < p.2.im ∧ (p.2.im - p.1.im) * L ≤ x) := by
    intro p hp
    obtain ⟨hp1, hp2, him, hsp⟩ := hS_mem p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, him, hsp.trans hux⟩
  have hsum_le :
      ∑ p ∈ S, m p.1 * m p.2 ≤
      ∑ z ∈ Z, ∑ w ∈ Z, if z.im < w.im ∧ (w.im - z.im) * L ≤ x then m z * m w else 0 := by
    calc ∑ p ∈ S, m p.1 * m p.2
        ≤ ∑ p ∈ (Z ×ˢ Z).filter (fun p => p.1.im < p.2.im ∧ (p.2.im - p.1.im) * L ≤ x),
            m p.1 * m p.2 :=
          Finset.sum_mono_set_of_nonneg
            (fun p => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hS_sub
      _ = ∑ p ∈ Z ×ˢ Z,
            if p.1.im < p.2.im ∧ (p.2.im - p.1.im) * L ≤ x then m p.1 * m p.2 else 0 :=
          Finset.sum_filter _ _
      _ = ∑ z ∈ Z, ∑ w ∈ Z,
            if z.im < w.im ∧ (w.im - z.im) * L ≤ x then m z * m w else 0 :=
          Finset.sum_product Z Z _
  calc ((∫ v in (0 : ℝ)..x, 1 - Real.sinc (Real.pi * v) ^ 2) - ε) *
          (ZetaZeros.N riemannZeta 0 T : ℝ)
      ≤ ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε / 2) *
          (ZetaZeros.N riemannZeta 0 T : ℝ) := mul_le_mul_of_nonneg_right hint hN_nn
    _ ≤ ∑ p ∈ S, m p.1 * m p.2 := hS_le
    _ ≤ ∑ z ∈ Z, ∑ w ∈ Z,
          if z.im < w.im ∧ (w.im - z.im) * L ≤ x then m z * m w else 0 := hsum_le

end OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1
