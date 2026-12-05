import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1

/-!
# Dual four-partite minimum-degree core and projective slope cross-ratio geometry

Reduces `Erdos101.erdos_101.R6.H2.R1.H2` (dense four-partite concurrent dual line-quadruple
systems) by passing to a minimum-degree core `R' ⊆ R` and deriving the exact projective
slope cross-ratio and active-part cardinality bounds.

Unconditionally proved below:
1. Exact slope cross-ratio non-degeneracy (`dual_slope_cross_ratio_ne`): for every quadruple
   `r = (a0, a1, a2, a3)` with pairwise-distinct slopes, the slope cross-ratio
   `χ(r) = ((a2 0 - a0 0) * (a3 0 - a1 0)) / ((a2 0 - a1 0) * (a3 0 - a0 0))`
   satisfies `χ(r) ≠ 0` and `χ(r) ≠ 1` via the Pluecker-Euler identity
   `(a2 0 - a0 0) * (a3 0 - a1 0) - (a2 0 - a1 0) * (a3 0 - a0 0) = -(a1 0 - a0 0) * (a3 0 - a2 0)`.
2. Exact dual concurrency determinant identity (`dual_quadruple_det_identity`): for any
   concurrent dual line-quadruple `(a0, a1, a2, a3)` meeting at `q`,
   `(a2 0 - a0 0) * (a3 1 - a1 1) = (a3 0 - a1 0) * (a2 1 - a0 1)`.
3. Linear active-part cardinality lower bounds (`active_parts_linear_lb`): from six-pair
   injectivity and `|R'| ≥ (c / 2) |A|^2`, each of the four active dual-line projections
   `Ai' = R'.image proj_i` satisfies `(c / 2) * |A| ≤ |Ai'|`.

This splits `OMA.R_Erdos101_erdos_101_R6_H2_R1.H2` into:
- `H1`: four-partite minimum-degree core peeling (`|R'| ≥ (c / 2) |A|^2`, every active line
  in each part lies in `≥ (c / 8) |A|` quadruples of `R'`);
- `H2`: sparsity of minimum-degree four-partite dual quadruple cores equipped with non-degenerate
  slope cross-ratios, concurrency determinants, and linear active-part sizes.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Four-partite minimum-degree core peeling for dense dual line-quadruples: given
`R ⊆ A0 × A1 × A2 × A3` with `|R| ≥ c |A|^2` and `A0, A1, A2, A3 ⊆ A`, extract a subset
`R' ⊆ R` with `|R'| ≥ (c / 2) |A|^2` such that every dual line appearing in coordinate `i`
of `R'` appears in at least `(c / 8) |A|` quadruples of `R'`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c →
    ∀ (A A0 A1 A2 A3 : Finset ℝ²),
      A0 ⊆ A → A1 ⊆ A → A2 ⊆ A → A3 ⊆ A →
      ∀ R : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ r ∈ R, r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3) →
        c * (A.card : ℝ) ^ 2 ≤ R.card →
        ∃ R' : Finset (ℝ² × ℝ² × ℝ² × ℝ²), R' ⊆ R ∧
          (c / 2) * (A.card : ℝ) ^ 2 ≤ R'.card ∧
          (∀ a ∈ R'.image Prod.fst, (c / 8) * (A.card : ℝ) ≤ (R'.filter (fun r => r.1 = a)).card) ∧
          (∀ a ∈ R'.image (fun r => r.2.1),
            (c / 8) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.1 = a)).card) ∧
          (∀ a ∈ R'.image (fun r => r.2.2.1),
            (c / 8) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.2.1 = a)).card) ∧
          (∀ a ∈ R'.image (fun r => r.2.2.2),
            (c / 8) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.2.2 = a)).card)

/-- Sparsity of minimum-degree four-partite dual quadruple cores equipped with non-degenerate
slope cross-ratios, concurrency determinants, and linear active-part lower bounds. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (A A0 A1 A2 A3 : Finset ℝ²), N ≤ A.card →
      A0 ⊆ A → A1 ⊆ A → A2 ⊆ A → A3 ⊆ A →
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      ∀ R' : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        η * (A.card : ℝ) ≤ (R'.image Prod.fst).card →
        η * (A.card : ℝ) ≤ (R'.image (fun r => r.2.1)).card →
        η * (A.card : ℝ) ≤ (R'.image (fun r => r.2.2.1)).card →
        η * (A.card : ℝ) ≤ (R'.image (fun r => r.2.2.2)).card →
        (∀ a ∈ R'.image Prod.fst, (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.1 = a)).card) →
        (∀ a ∈ R'.image (fun r => r.2.1),
          (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.1 = a)).card) →
        (∀ a ∈ R'.image (fun r => r.2.2.1),
          (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.2.1 = a)).card) →
        (∀ a ∈ R'.image (fun r => r.2.2.2),
          (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.2.2 = a)).card) →
        (∀ r ∈ R', r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
          ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
            ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 0 ∧
          ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
            ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 1 ∧
          (r.2.2.1 0 - r.1 0) * (r.2.2.2 1 - r.2.1 1) =
            (r.2.2.2 0 - r.2.1 0) * (r.2.2.1 1 - r.1 1) ∧
          ∃ q : ℝ², q 1 = r.1 0 * q 0 - r.1 1 ∧ q 1 = r.2.1 0 * q 0 - r.2.1 1 ∧
            q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1 ∧ q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1) →
        (∀ r ∈ R', ∀ s ∈ R', (r.1 = s.1 ∧ r.2.1 = s.2.1) ∨ (r.1 = s.1 ∧ r.2.2.1 = s.2.2.1) ∨
          (r.1 = s.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1) ∨
          (r.2.1 = s.2.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) →
          r = s) →
        (R'.card : ℝ) < η * (A.card : ℝ) ^ 2

/-- For any quadruple with pairwise-distinct slopes, the slope cross-ratio is neither 0 nor 1. -/
theorem dual_slope_cross_ratio_ne {r : ℝ² × ℝ² × ℝ² × ℝ²}
    (h01 : r.1 0 ≠ r.2.1 0) (h02 : r.1 0 ≠ r.2.2.1 0) (h03 : r.1 0 ≠ r.2.2.2 0)
    (h12 : r.2.1 0 ≠ r.2.2.1 0) (h13 : r.2.1 0 ≠ r.2.2.2 0) (h23 : r.2.2.1 0 ≠ r.2.2.2 0) :
    ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
      ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 0 ∧
    ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
      ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 1 := by
  have d20 : r.2.2.1 0 - r.1 0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d31 : r.2.2.2 0 - r.2.1 0 ≠ 0 := sub_ne_zero.mpr h13.symm
  have d21 : r.2.2.1 0 - r.2.1 0 ≠ 0 := sub_ne_zero.mpr h12.symm
  have d30 : r.2.2.2 0 - r.1 0 ≠ 0 := sub_ne_zero.mpr h03.symm
  have d10 : r.2.1 0 - r.1 0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d32 : r.2.2.2 0 - r.2.2.1 0 ≠ 0 := sub_ne_zero.mpr h23.symm
  have hnum : (r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0) ≠ 0 := mul_ne_zero d20 d31
  have hden : (r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0) ≠ 0 := mul_ne_zero d21 d30
  refine ⟨div_ne_zero hnum hden, ?_⟩
  intro h1
  have heq : (r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0) =
      (r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0) :=
    (div_eq_one_iff_eq hden).mp h1
  have hprod : (r.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.2.1 0) = 0 := by
    linear_combination heq
  exact mul_ne_zero d10 d32 hprod

/-- Exact dual concurrency determinant relation across opposite pairs of a concurrent quadruple. -/
theorem dual_quadruple_det_identity {r : ℝ² × ℝ² × ℝ² × ℝ²} {q : ℝ²}
    (h0 : q 1 = r.1 0 * q 0 - r.1 1) (h1 : q 1 = r.2.1 0 * q 0 - r.2.1 1)
    (h2 : q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1) (h3 : q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1) :
    (r.2.2.1 0 - r.1 0) * (r.2.2.2 1 - r.2.1 1) =
      (r.2.2.2 0 - r.2.1 0) * (r.2.2.1 1 - r.1 1) := by
  have d20 : r.2.2.1 1 - r.1 1 = (r.2.2.1 0 - r.1 0) * q 0 := by linarith
  have d31 : r.2.2.2 1 - r.2.1 1 = (r.2.2.2 0 - r.2.1 0) * q 0 := by linarith
  rw [d20, d31]
  ring

/-- Pair-injectivity upper bound on `R'.card` in terms of any two coordinate projections. -/
lemma card_le_prod_proj {R' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)} {f g : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ²}
    (hinj : ∀ r ∈ R', ∀ s ∈ R', f r = f s → g r = g s → r = s) :
    R'.card ≤ (R'.image f).card * (R'.image g).card := by
  have hpair_inj : Set.InjOn (fun r => (f r, g r)) (R' : Set (ℝ² × ℝ² × ℝ² × ℝ²)) := by
    intro r hr s hs heq
    have hf : f r = f s := congrArg Prod.fst heq
    have hg : g r = g s := congrArg Prod.snd heq
    exact hinj r hr s hs hf hg
  have hsub : R'.image (fun r => (f r, g r)) ⊆ (R'.image f) ×ˢ (R'.image g) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f hr, Finset.mem_image_of_mem g hr⟩
  calc
    R'.card = (R'.image (fun r => (f r, g r))).card := (Finset.card_image_of_injOn hpair_inj).symm
    _ ≤ ((R'.image f) ×ˢ (R'.image g)).card := Finset.card_le_card hsub
    _ = (R'.image f).card * (R'.image g).card := Finset.card_product _ _

/-- Linear lower bound on any active projection from `|R'| ≥ η |A|^2` and pair-injectivity. -/
theorem active_part_linear_lb {A : Finset ℝ²} {R' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    {f g : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ²} {η : ℝ}
    (hgA : ∀ r ∈ R', g r ∈ A)
    (hinj : ∀ r ∈ R', ∀ s ∈ R', f r = f s → g r = g s → r = s)
    (hRge : η * (A.card : ℝ) ^ 2 ≤ (R'.card : ℝ)) (hApos : 0 < A.card) :
    η * (A.card : ℝ) ≤ ((R'.image f).card : ℝ) := by
  have hgle : (R'.image g).card ≤ A.card := by
    refine Finset.card_le_card ?_
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact hgA r hr
  have hprod : R'.card ≤ (R'.image f).card * A.card :=
    (card_le_prod_proj hinj).trans (Nat.mul_le_mul_left _ hgle)
  have hprodR : (R'.card : ℝ) ≤ ((R'.image f).card : ℝ) * (A.card : ℝ) := by exact_mod_cast hprod
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hmul : η * (A.card : ℝ) * (A.card : ℝ) ≤ ((R'.image f).card : ℝ) * (A.card : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_right hmul hAposR

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R1.H2 := by
  intro h1 h2 c hc
  have hη : 0 < c / 2 := by positivity
  obtain ⟨N, hsparse⟩ := h2 (c / 2) hη
  refine ⟨max N 1, ?_⟩
  intro A A0 A1 A2 A3 hAN hA0 hA1 hA2 hA3 d01 d02 d03 d12 d13 d23 hle4 R hRmem hRinj
  by_contra hge
  push Not at hge
  obtain ⟨R', hR'R, hR'ge, hd0, hd1, hd2, hd3⟩ :=
    h1 c hc A A0 A1 A2 A3 hA0 hA1 hA2 hA3 R
      (fun r hr => ⟨(hRmem r hr).1, (hRmem r hr).2.1, (hRmem r hr).2.2.1, (hRmem r hr).2.2.2.1⟩)
      hge
  have hApos : 0 < A.card := lt_of_lt_of_le (by omega) ((le_max_right N 1).trans hAN)
  have hR'inj : ∀ r ∈ R', ∀ s ∈ R',
      (r.1 = s.1 ∧ r.2.1 = s.2.1) ∨ (r.1 = s.1 ∧ r.2.2.1 = s.2.2.1) ∨
      (r.1 = s.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1) ∨
      (r.2.1 = s.2.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) →
      r = s := fun r hr s hs hp => hRinj r (hR'R hr) s (hR'R hs) hp
  have hlb0 : (c / 2) * (A.card : ℝ) ≤ ((R'.image Prod.fst).card : ℝ) :=
    active_part_linear_lb (fun r hr => hA1 (hRmem r (hR'R hr)).2.1)
      (fun r hr s hs h0 h1 => hR'inj r hr s hs (Or.inl ⟨h0, h1⟩)) hR'ge hApos
  have hlb1 : (c / 2) * (A.card : ℝ) ≤ ((R'.image (fun r => r.2.1)).card : ℝ) :=
    active_part_linear_lb (fun r hr => hA0 (hRmem r (hR'R hr)).1)
      (fun r hr s hs h1 h0 => hR'inj r hr s hs (Or.inl ⟨h0, h1⟩)) hR'ge hApos
  have hlb2 : (c / 2) * (A.card : ℝ) ≤ ((R'.image (fun r => r.2.2.1)).card : ℝ) :=
    active_part_linear_lb (fun r hr => hA0 (hRmem r (hR'R hr)).1)
      (fun r hr s hs h2 h0 => hR'inj r hr s hs (Or.inr (Or.inl ⟨h0, h2⟩))) hR'ge hApos
  have hlb3 : (c / 2) * (A.card : ℝ) ≤ ((R'.image (fun r => r.2.2.2)).card : ℝ) :=
    active_part_linear_lb (fun r hr => hA0 (hRmem r (hR'R hr)).1)
      (fun r hr s hs h3 h0 => hR'inj r hr s hs (Or.inr (Or.inr (Or.inl ⟨h0, h3⟩)))) hR'ge hApos
  have hR'prop : ∀ r ∈ R', r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
      ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
        ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 0 ∧
      ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
        ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 1 ∧
      (r.2.2.1 0 - r.1 0) * (r.2.2.2 1 - r.2.1 1) =
        (r.2.2.2 0 - r.2.1 0) * (r.2.2.1 1 - r.1 1) ∧
      ∃ q : ℝ², q 1 = r.1 0 * q 0 - r.1 1 ∧ q 1 = r.2.1 0 * q 0 - r.2.1 1 ∧
        q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1 ∧ q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1 := by
    intro r hr
    have hm := hRmem r (hR'R hr)
    have hcr := dual_slope_cross_ratio_ne
      hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1
      hm.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.2.1
    obtain ⟨q, hq0, hq1, hq2, hq3⟩ := hm.2.2.2.2.2.2.2.2.2.2
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hcr.1, hcr.2,
      dual_quadruple_det_identity hq0 hq1 hq2 hq3, ⟨q, hq0, hq1, hq2, hq3⟩⟩
  have hdiv : c / 2 / 4 = c / 8 := by ring
  have hlt := hsparse A A0 A1 A2 A3 ((le_max_left N 1).trans hAN)
    hA0 hA1 hA2 hA3 d01 d02 d03 d12 d13 d23 hle4 R'
    hlb0 hlb1 hlb2 hlb3
    (by simpa [hdiv] using hd0) (by simpa [hdiv] using hd1)
    (by simpa [hdiv] using hd2) (by simpa [hdiv] using hd3)
    hR'prop hR'inj
  exact hlt.not_ge hR'ge

end OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1
