import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1

-- Credit: @Oceanswave

/-!
# Fejér-kernel evenness and same-height / positive-spacing decomposition for zeta zeros

Reduces `OMA.R_riemannZeta_distinct_prop_one_hundred_R1.H2` (the Gallagher-Mueller / Fujii Fejér
second-moment upper bound over all pairs `(z, w) ∈ Z × Z`) by decomposing the double sum into
same-height pairs (`z.im = w.im`, where the Fejér kernel equals `1`) and twice the strictly
ordered short-spacing pairs (`z.im < w.im` with `(w.im - z.im) * L < B`), eliminating both `max 0`
and the absolute value `|w.im - z.im|`.

* `H1` (Fejér-kernel symmetry and support decomposition): for any finite set `Z ⊆ ℂ`, weight
  function `m : ℂ → ℝ`, `B > 0`, and `L : ℝ`, the Fejér-weighted pair sum equals the sum of
  `m p.1 * m p.2` over same-height pairs plus twice the sum of
  `m p.1 * m p.2 * (1 - (p.2.im - p.1.im) * L / B)` over strictly ordered pairs within support.
* `H2`: the decomposed upper bound over same-height and strictly ordered short-spacing subsets.
-/

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1

def H1 : Prop :=
  ∀ (Z : Finset ℂ) (m : ℂ → ℝ) (B L : ℝ), 0 < B →
    ∃ (S_eq S_pos : Finset (ℂ × ℂ)),
      (∀ p ∈ S_eq, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im = p.2.im) ∧
      (∀ p ∈ S_pos, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im < p.2.im ∧ (p.2.im - p.1.im) * L < B) ∧
      (∑ z ∈ Z, ∑ w ∈ Z, m z * m w * max 0 (1 - |w.im - z.im| * L / B)) =
        (∑ p ∈ S_eq, m p.1 * m p.2) +
          2 * (∑ p ∈ S_pos, m p.1 * m p.2 * (1 - (p.2.im - p.1.im) * L / B))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in Filter.atTop, ∀ᶠ T : ℝ in Filter.atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = ZetaZeros.nontrivialZeros riemannZeta 0 T →
    ∀ (S_eq S_pos : Finset (ℂ × ℂ)),
      (∀ p ∈ S_eq, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im = p.2.im) →
      (∀ p ∈ S_pos, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im < p.2.im ∧
        (p.2.im - p.1.im) * (Real.log T / (2 * Real.pi)) < B) →
      let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
      (∑ p ∈ S_eq, m p.1 * m p.2) +
        2 * (∑ p ∈ S_pos, m p.1 * m p.2 *
          (1 - (p.2.im - p.1.im) * (Real.log T / (2 * Real.pi)) / B)) ≤
        (B + ε) * ZetaZeros.N riemannZeta 0 T

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R1.H2 := by
  dsimp only [OMA.R_riemannZeta_distinct_prop_one_hundred_R1.H2]
  intro h1 h2 ε hε
  filter_upwards [h2 ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with B hB_T hB_pos
  filter_upwards [hB_T] with T hT
  intro Z hZ
  obtain ⟨S_eq, S_pos, hSeq, hSpos, hdecomp⟩ :=
    h1 Z (fun z => (analyticOrderNatAt riemannZeta z : ℝ)) B (Real.log T / (2 * Real.pi)) hB_pos
  rw [hdecomp]
  exact hT Z hZ S_eq S_pos hSeq hSpos

end OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1
