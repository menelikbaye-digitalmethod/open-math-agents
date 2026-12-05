import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3
import Mathlib

/-!
# U^4 spectrum: popular fibres whose frequency function has large additive energy

The leaf `R3.H2.R2.H2.R1.H1.R3.H2` asks for a 5-AP in every dense `E ⊆ ZMod q` (density above
`exp (-c (log log q) ^ A)`) once the balanced function `f = 1_E - α` has large 2-fold
derivative-spectrum mass along some frequency function `ξ`:
`Σ_{h₁, h₂} |Σ_x Δ_{h₁,h₂} f (x) e (x ξ(h₁,h₂) / q)| ^ 2 ≥ q ^ 4 θ` with `θ = (α ^ 5 / 10) ^ 16`.

This reduction performs the first step of Gowers' `U^4` inverse argument.

* `H1` (provable: fibrewise Gowers energy plus Markov). Fix `h₁` and put
  `g x = f x f (x + h₁)`. Then `Δ_{h₁,h₂} f = Δ_{h₂} g`, so the fibre mass
  `T(h₁) = Σ_{h₂} |...| ^ 2` is the `U^3`-type spectrum mass of `g` along `ξ(h₁, ·)`.
  Since `0 ≤ T(h₁) ≤ p ^ 3`, Markov gives at least `θ p / 2` popular fibres with
  `T(h₁) ≥ θ p ^ 3 / 2`. On each such fibre the Cauchy-Schwarz energy inequality
  `T ^ 4 ≤ p ^ 9 E(ξ(h₁, ·))` gives additive energy at least
  `(θ / 2) ^ 4 p ^ 3 = α ^ 320 / (16 · 10 ^ 64) · p ^ 3`. The energy inequality is the one of the
  merged step `R3.H2.R2.H1.R2.H2.R1.H3` (one-parameter frequency functions), applied here on
  each fibre of a two-parameter frequency function; this reduction is the `U^4` analogue of
  the merged reduction `R3.H2.R2.H1.R2.H2.R1`. The averaged form of the same energy bound
  (without the Markov step) is the provable hypothesis of our reduction
  `R3.H2.R2.H2.R1.H1.R1.H3.R31` (pull request 59095) for the sibling leaf; the popular-fibre
  form here is what the open core of this leaf consumes.
* `H2` (open core). The leaf with this fibrewise energy information added as an extra
  conjunct of its premise. The leaf implies `H2` directly, so `H2` is an honest weakening of
  the leaf; what remains open is the BSG/Freiman analysis of each fibre and the symmetry
  argument across `h₁` at super-polylogarithmic density.

`main` checks `0 < α ≤ 1` and `|f| ≤ 1` (the bound `|1_E - α| ≤ 1` is re-proved inline) and
feeds the conclusion of `H1` into `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R31

open Filter Real Finset
open scoped BigOperators

/-- Popular fibres of the 2-fold derivative spectrum have frequency functions with large
additive energy (Gowers' energy inequality on each fibre plus Markov over `h₁`). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
    (∀ x, |f x| ≤ 1) → 0 < α → α ≤ 1 →
    ∀ ξ : ZMod p → ZMod p → ZMod p,
      (p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      α ^ 320 / (16 * 10 ^ 64) * (p : ℝ) ≤
        ((((Finset.univ : Finset (ZMod p)).filter (fun h₁ =>
          α ^ 320 / (16 * 10 ^ 64) * (p : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ))).card : ℕ) : ℝ)

/-- Super-polylogarithmic 5-AP from the 2-fold derivative spectrum together with popular
fibres of large additive energy (the leaf with one extra conjunct in its premise). -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
        α ^ 320 / (16 * 10 ^ 64) * (q : ℝ) ≤
          ((((Finset.univ : Finset (ZMod q)).filter (fun h₁ =>
            α ^ 320 / (16 * 10 ^ 64) * (q : ℝ) ^ 3 ≤
              ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
                (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                  ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ))).card : ℕ) : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

lemma bal_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3.H2 := by
  intro h1 h2
  obtain ⟨A, c, hA, hc, hev⟩ := h2
  refine ⟨A, c, hA, hc, hev.mono fun q hq => ?_⟩
  intro hfact E α f hcard hspec
  obtain ⟨ξ, hmass⟩ := hspec
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hcard_pos : (0 : ℝ) < (E.card : ℝ) :=
    lt_of_le_of_lt (mul_nonneg hq_pos.le (Real.exp_pos _).le) hcard
  have hα0 : 0 < α := div_pos hcard_pos hq_pos
  have hα1 : α ≤ 1 := by
    show (E.card : ℝ) / (q : ℝ) ≤ 1
    rw [div_le_one hq_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  have hbal : ∀ x, |f x| ≤ 1 := fun x => bal_abs_le_one E x
  exact hq E hcard ⟨ξ, hmass, h1 q f α hbal hα0 hα1 ξ hmass⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R31
