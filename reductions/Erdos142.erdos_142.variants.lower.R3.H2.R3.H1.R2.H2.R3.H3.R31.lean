import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3
import Mathlib

/-!
# BSG stage for the 4-AP energy leaf: a small-doubling graph with a bounded Freiman kernel

The leaf `Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R3.H3` assumes a dense set
`E ⊆ ZMod q`, a derivative spectrum `ξ` that is spectrally large, and a large count
`c₁ α ^ K₁ q ^ 3` of quadruples `(a, b, c, d)` with `a + b = c + d` and
`ξ a + ξ b = ξ c + ξ d` (the additive energy of the graph of `ξ`), and asks for a 4-AP in `E`.
In Gowers' argument the next stage is Balog-Szemeredi-Gowers. We split it off.

* `H1` (provable): the BSG stage for graphs over `ZMod p`. From the leaf's exact quadruple count
  `c p ^ 3 ≤ #{...}` it produces a set of shifts `H` with `|H| ≥ (c / 8) p` whose graph
  `Γ = {(h, ξ h) : h ∈ H}` has `|Γ - Γ| ≤ 2 ^ 24 c ^ (-10) |H|`, together with a bounded Freiman
  kernel: the set `{ξ a + ξ b - ξ c - ξ d : a, b, c, d ∈ H, a + b = c + d}` has at most
  `(2 ^ 24 c ^ (-10)) ^ 5` elements. The kernel bound is Plünnecke-Ruzsa for `3 Γ - 2 Γ`
  (`Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub` with `m = 3`, `n = 2`) plus the
  injection `(h, y) ↦ (h, ξ h + y)` of `H × Y` into `3 Γ - 2 Γ`. The BSG part (popular sums,
  good subset, path counting) and the graph-energy bijection are adapted, with credit, from the
  inline lemmas `bsg_small_diff` and `graph_additive_energy_eq` of the merged reduction
  `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R1.H2.R1` (the same BSG statement is the
  merged step `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1.H3`); the new
  content of `H1` is the Plünnecke `3 Γ - 2 Γ` kernel bound and the transfer to graphs over
  the whole of `ZMod p`.
* `H2` (open core): the leaf with the energy premise replaced by the BSG outputs (a dense `H`,
  small doubling of the graph and a bounded kernel). It is no stronger than the leaf: by
  Cauchy-Schwarz `E(Γ) ≥ |Γ| ^ 4 / |Γ - Γ| ≥ c₂ α ^ K₂ |H| ^ 3 ≥ c₂ ^ 4 α ^ (4 K₂) q ^ 3`, and
  `E(Γ)` is a sub-count of the leaf's quadruple count, so the leaf with `c₁ = c₂ ^ 4`,
  `K₁ = 4 K₂` gives `H2`. (Its kernel premise is a consequence of its doubling premise; it is
  recorded because the next, Freiman-Bogolyubov, stage uses it directly.) What remains open is
  the Freiman / Bogolyubov stage, the quadratic phase and the density increment.

`main` applies `H1` with `c = c₁ α ^ K₁` and feeds `H2` with `K₂ = 50 K₁` and
`c₂ = min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120))`, using `0 < α ≤ 1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Balog-Szemeredi-Gowers for the graph of `ξ : ZMod p → ZMod p`, with the leaf's quadruple
count, giving a dense set of shifts with small graph doubling and a bounded Freiman kernel. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p) (c : ℝ), 0 < c →
    c * (p : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) →
    ∃ H : Finset (ZMod p),
      (c / 8) * (p : ℝ) ≤ (H.card : ℝ) ∧
      (((H.image (fun h => (h, ξ h)) ×ˢ H.image (fun h => (h, ξ h))).image
          (fun z => z.1 - z.2)).card : ℝ) ≤ ((2 : ℝ) ^ 24 / c ^ 10) * (H.card : ℝ) ∧
      (((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
          (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
          (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) ^ 5

/-- Super-polylogarithmic 4-AP existence from a dense set of shifts `H` on which the derivative
spectrum `ξ` has a small-doubling graph and a bounded Freiman kernel. -/
def H2 : Prop :=
  ∀ (c₂ : ℝ) (K₂ : ℕ), 0 < c₂ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ (ξ : ZMod q → ZMod q) (H : Finset (ZMod q)),
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₂ * α ^ K₂ * (q : ℝ) ≤ (H.card : ℝ) ∧
          c₂ * α ^ K₂ * (((H.image (fun h => (h, ξ h)) ×ˢ H.image (fun h => (h, ξ h))).image
              (fun z => z.1 - z.2)).card : ℝ) ≤ (H.card : ℝ) ∧
          c₂ * α ^ K₂ * (((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
              (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
              (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card : ℝ) ≤ 1) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

/-- The three coefficient comparisons used by `main`. -/
lemma coef_bounds (c₁ α : ℝ) (K₁ : ℕ) (hc : 0 < c₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) * α ^ (50 * K₁) ≤
        c₁ * α ^ K₁ / 8 ∧
      min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) * α ^ (50 * K₁) ≤
        (c₁ * α ^ K₁) ^ 10 / 2 ^ 24 ∧
      min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) * α ^ (50 * K₁) ≤
        (c₁ * α ^ K₁) ^ 50 / 2 ^ 120 := by
  set c₂ := min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) with hc₂
  have hc₂pos : 0 < c₂ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h1 : c₂ ≤ c₁ / 8 := min_le_left _ _
  have h2 : c₂ ≤ c₁ ^ 10 / 2 ^ 24 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : c₂ ≤ c₁ ^ 50 / 2 ^ 120 := (min_le_right _ _).trans (min_le_right _ _)
  have hp1 : α ^ (50 * K₁) ≤ α ^ K₁ := pow_le_pow_of_le_one hα0 hα1 (by omega)
  have hp10 : α ^ (50 * K₁) ≤ α ^ (10 * K₁) := pow_le_pow_of_le_one hα0 hα1 (by omega)
  have e10 : (c₁ * α ^ K₁) ^ 10 / 2 ^ 24 = c₁ ^ 10 / 2 ^ 24 * α ^ (10 * K₁) := by
    rw [mul_pow, ← pow_mul, mul_comm K₁ 10]; ring
  have e50 : (c₁ * α ^ K₁) ^ 50 / 2 ^ 120 = c₁ ^ 50 / 2 ^ 120 * α ^ (50 * K₁) := by
    rw [mul_pow, ← pow_mul, mul_comm K₁ 50]; ring
  have hnn : 0 ≤ α ^ (50 * K₁) := pow_nonneg hα0 _
  refine ⟨?_, ?_, ?_⟩
  · calc c₂ * α ^ (50 * K₁) ≤ (c₁ / 8) * α ^ K₁ :=
          mul_le_mul h1 hp1 hnn (by positivity)
      _ = c₁ * α ^ K₁ / 8 := by ring
  · rw [e10]
    exact mul_le_mul h2 hp10 hnn (by positivity)
  · rw [e50]
    exact mul_le_mul_of_nonneg_right h3 hnn

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3.H3 := by
  intro hbsg hcore c₁ K₁ hc₁
  have hc₂ : 0 < min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨A, c, hA, hc, hev⟩ := hcore _ (50 * K₁) hc₂
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with q hq
  intro hfact E α f hdense hprem
  obtain ⟨ξ, hspec, hen⟩ := hprem
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hEpos : (0 : ℝ) < (E.card : ℝ) :=
    lt_of_le_of_lt (by positivity) hdense
  have hα0 : 0 < α := div_pos hEpos hqpos
  have hα1 : α ≤ 1 := by
    change (E.card : ℝ) / (q : ℝ) ≤ 1
    rw [div_le_one hqpos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  have ht : 0 < c₁ * α ^ K₁ := by positivity
  obtain ⟨H, hsize, hdbl, hker⟩ := hbsg q ξ (c₁ * α ^ K₁) ht hen
  obtain ⟨b1, b2, b3⟩ := coef_bounds c₁ α K₁ hc₁ hα0.le hα1
  have hHnn : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
  refine hq E hdense ⟨ξ, H, hspec, ?_, ?_, ?_⟩
  · calc min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) * α ^ (50 * K₁) * (q : ℝ)
        ≤ c₁ * α ^ K₁ / 8 * (q : ℝ) := mul_le_mul_of_nonneg_right b1 hqpos.le
      _ ≤ (H.card : ℝ) := hsize
  · set D : ℝ := (((H.image (fun h => (h, ξ h)) ×ˢ H.image (fun h => (h, ξ h))).image
        (fun z => z.1 - z.2)).card : ℝ) with hD
    have hDnn : 0 ≤ D := Nat.cast_nonneg _
    have ht10 : 0 < (c₁ * α ^ K₁) ^ 10 := by positivity
    calc min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) * α ^ (50 * K₁) * D
        ≤ (c₁ * α ^ K₁) ^ 10 / 2 ^ 24 * D := mul_le_mul_of_nonneg_right b2 hDnn
      _ ≤ (c₁ * α ^ K₁) ^ 10 / 2 ^ 24 * ((2 : ℝ) ^ 24 / (c₁ * α ^ K₁) ^ 10 * (H.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hdbl (by positivity)
      _ = (H.card : ℝ) := by field_simp
  · set Y : ℝ := (((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
        (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
        (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card : ℝ) with hY
    have hYnn : 0 ≤ Y := Nat.cast_nonneg _
    have ht10 : 0 < (c₁ * α ^ K₁) ^ 10 := by positivity
    have hK5 : ((2 : ℝ) ^ 24 / (c₁ * α ^ K₁) ^ 10) ^ 5 = (2 : ℝ) ^ 120 / (c₁ * α ^ K₁) ^ 50 := by
      rw [div_pow, ← pow_mul, ← pow_mul]
    calc min (c₁ / 8) (min (c₁ ^ 10 / 2 ^ 24) (c₁ ^ 50 / 2 ^ 120)) * α ^ (50 * K₁) * Y
        ≤ (c₁ * α ^ K₁) ^ 50 / 2 ^ 120 * Y := mul_le_mul_of_nonneg_right b3 hYnn
      _ ≤ (c₁ * α ^ K₁) ^ 50 / 2 ^ 120 * ((2 : ℝ) ^ 24 / (c₁ * α ^ K₁) ^ 10) ^ 5 :=
          mul_le_mul_of_nonneg_left hker (by positivity)
      _ = 1 := by
          rw [hK5]
          have : 0 < (c₁ * α ^ K₁) ^ 50 := by positivity
          field_simp

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31
