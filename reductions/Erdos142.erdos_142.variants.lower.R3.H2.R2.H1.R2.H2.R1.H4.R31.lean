import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
# Popular differences of a high-energy derivative spectrum

The leaf `R3.H2.R2.H1.R2.H2.R1.H4` assumes a derivative spectrum `ξ : ZMod q → ZMod q` whose
graph carries many additive quadruples, `Q(ξ) ≥ θ q ^ 3` with `θ = c₁ α ^ K₁`, where
`Q(ξ) = #{(a, b, c, d) : a + b = c + d, ξ a + ξ b = ξ c + ξ d}`.
This reduction performs the first counting step of the Balog-Szemerédi-Gowers argument on
the graph of `ξ` (the popular-difference step in Gowers' proof of the `U^3` inverse theorem):
`ξ` is locally linear along many shifts.

For a shift `s` and a value `η` put `r_s(η) = #{h : ξ (h + s) - ξ h = η}`.

* `H1` (popular differences, a counting lemma). For every map `ξ` and every real `θ`,
  `Q(ξ) ≥ θ p ^ 3` implies that at least `θ p / 2` shifts `s` have some `η` with
  `r_s(η) ≥ θ p / 2`. The proof uses the change of variables `(a, b, c, d) ↦ (s, h, h')` with
  `s = c - a`, `h = a`, `h' = d`, which gives `Q(ξ) = ∑_s ∑_η r_s(η) ^ 2`. Each `s`-slice is at
  most `p ^ 2`, and at most `p · θ p / 2` for a shift without a popular difference. Hence
  `θ p ^ 3 ≤ |G| p ^ 2 + θ p ^ 3 / 2`, where `G` is the set of good shifts.
* `H2` (open core). It is the leaf with the popular-difference conclusion added to the premise.

`main` takes `θ = c₁ α ^ K₁`, so `θ * q ^ 3` is literally the leaf's `c₁ * α ^ K₁ * q ^ 3`, and
feeds the conclusion of `H1` into the extra conjunct of `H2`.

`H2` is implied by the leaf, because it only adds a conjunct to the premise, so it is no stronger
than the leaf. Given `H1` the two are equivalent, so this is a reformulation that exposes the
popular-difference structure of `ξ` for the remaining Freiman / Bogolyubov / symmetry and
density-increment part of the `U^3` inverse theorem, which stays open at this density.
The counting identity used in `H1` follows `count_eq` in the merged proof of
`R3.H2.R2.H1.R2.H2.R1.H3`. The same popular-difference lemma, stated with an explicit set of
shifts, is also the provable hypothesis of our reduction `R3.H2.R2.H1.R1.H1.R1.H4.R31`
(pull request 60031) for another leaf whose premise carries the same energy condition.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1_H4_R31

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Popular differences: large additive energy of the graph of `ξ` forces many shifts `s`
along which `ξ (h + s) - ξ h` takes one value on many `h`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p) (θ : ℝ),
    θ * (p : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) →
    θ * (p : ℝ) / 2 ≤
      ((((Finset.univ : Finset (ZMod p)).filter (fun s =>
        ∃ η : ZMod p, θ * (p : ℝ) / 2 ≤
          ((((Finset.univ : Finset (ZMod p)).filter
            (fun h => ξ (h + s) - ξ h = η)).card : ℕ) : ℝ))).card : ℕ) : ℝ)

/-- Super-polylogarithmic 4-AP existence from a derivative spectrum with large additive energy
and many popular differences. -/
def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ ξ : ZMod q → ZMod q,
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) ∧
          c₁ * α ^ K₁ * (q : ℝ) / 2 ≤
            ((((Finset.univ : Finset (ZMod q)).filter (fun s =>
              ∃ η : ZMod q, c₁ * α ^ K₁ * (q : ℝ) / 2 ≤
                ((((Finset.univ : Finset (ZMod q)).filter
                  (fun h => ξ (h + s) - ξ h = η)).card : ℕ) : ℝ))).card : ℕ) : ℝ)) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1.H4 := by
  intro h1 h2 c₁ K₁ hc₁
  obtain ⟨A, c, hA, hc, hev⟩ := h2 c₁ K₁ hc₁
  refine ⟨A, c, hA, hc, hev.mono fun q hq => ?_⟩
  intro _ E α f hcard hξ
  obtain ⟨ξ, hmass, hen⟩ := hξ
  exact hq E hcard ⟨ξ, hmass, hen, h1 q ξ (c₁ * α ^ K₁) hen⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1_H4_R31
