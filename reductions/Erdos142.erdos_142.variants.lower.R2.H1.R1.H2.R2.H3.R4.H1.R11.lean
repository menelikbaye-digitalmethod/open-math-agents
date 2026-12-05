import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4
import Mathlib

/-!
# From a large `U^(k-1)` cube sum to a large Fourier spectrum of the `(k-3)`-fold derivative

The parent hypothesis asks, for every `k ≥ 5`, for a summable density threshold above which a
subset `S` of `ZMod p` whose balanced function `f = 1_S - α` has a large Gowers `U^(k-1)` cube sum
contains a nontrivial `k`-term progression. Every inverse-theorem argument for general `k` begins
in the same way: difference `k - 3` times and apply the `U^2` inverse theorem to each iterated
multiplicative derivative

  `Δ_t f (x) = ∏ τ : Fin (k - 3) → Bool, f (x + ∑ m, if τ m then t m else 0)`.

This reduction isolates the two classical lemmas behind that first move.

* `H1` (cube-sum recursion, an identity): the cube sum with `s + 2` directions is the sum over
  `t : Fin s → ZMod p` of the `U^2` sum (the count of additive quadruples) of `Δ_t f`.
* `H2` (`U^2` inverse theorem): for a real function `g` bounded by `1` on `ZMod p` there is a
  frequency `ξ` such that the `U^2` sum of `g` is at most `p * |ĝ(ξ)| ^ 2`; this follows from
  the fourth moment identity `∑ ξ, |ĝ(ξ)| ^ 4 = p * U^2(g)` and Parseval.
* `H3` (the open core): the parent statement with its hypothesis replaced by a large derivative
  spectrum, namely a phase function `ξ : (Fin (k - 3) → ZMod p) → ZMod p` such that
  `∑ t, |(Δ_t f)^(ξ t)| ^ 2 ≥ p ^ (k - 1) * η`, with the same `η = (α ^ k / (2 k)) ^ (2 ^ (k - 1))`.

`main` chains them: `f` is bounded by `1`, hence so is every `Δ_t f`; `H1` writes the cube sum as
`∑ t, U^2(Δ_t f)`, `H2` bounds each term by `p * |(Δ_t f)^(ξ t)| ^ 2`, and dividing
`p ^ k * η ≤ p * ∑ t, |(Δ_t f)^(ξ t)| ^ 2` by `p` gives the premise of `H3`.

`H3` is polynomially equivalent to the parent hypothesis (a derivative spectrum of size
`p ^ (k - 1) * η` conversely forces a cube sum of size `p ^ k * η ^ 2`), and it is where the real
difficulty lives: approximate multilinearity of the phase `ξ` and the extraction of structure.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11

/-- Cube-sum recursion: the Gowers cube sum with `s + 2` directions is the sum, over the first
`s` directions `t`, of the `U^2` sum of the `s`-fold multiplicative derivative of `f` along `t`. -/
def H1 : Prop :=
  ∀ (s p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ),
    ∑ x : ZMod p, ∑ h : Fin (s + 2) → ZMod p, ∏ ω : Fin (s + 2) → Bool,
        f (x + ∑ m : Fin (s + 2), if ω m then h m else 0) =
      ∑ t : Fin s → ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (∏ τ : Fin s → Bool, f (x + ∑ m : Fin s, if τ m then t m else 0)) *
        (∏ τ : Fin s → Bool, f (x + h₁ + ∑ m : Fin s, if τ m then t m else 0)) *
        (∏ τ : Fin s → Bool, f (x + h₂ + ∑ m : Fin s, if τ m then t m else 0)) *
        (∏ τ : Fin s → Bool, f (x + h₁ + h₂ + ∑ m : Fin s, if τ m then t m else 0))

/-- `U^2` inverse theorem on `ZMod p`: a real function bounded by `1` has a Fourier coefficient
whose squared modulus, times `p`, dominates its `U^2` sum. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ), (∀ x, |g x| ≤ 1) →
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- The open core: for each `k ≥ 5` a summable density threshold above which a subset of `ZMod p`
whose balanced function has a large Fourier spectrum of the `(k - 3)`-fold multiplicative
derivative (along some phase function `ξ`) contains a nontrivial `k`-term progression. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ B : ℕ → ℝ, Summable B ∧
      ∀ᶠ j : ℕ in Filter.atTop,
        ∀ (p : ℕ) [Fact p.Prime], 2 * 4 ^ j < p → p ≤ 4 * 4 ^ j →
          ∀ S : Finset (ZMod p),
            let α : ℝ := (S.card : ℝ) / (p : ℝ)
            let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
            B j < α →
            (∃ ξ : (Fin (k - 3) → ZMod p) → ZMod p,
              (p : ℝ) ^ (k - 1) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
                ∑ t : Fin (k - 3) → ZMod p,
                  ‖∑ x : ZMod p,
                    ((∏ τ : Fin (k - 3) → Bool,
                        f (x + ∑ m : Fin (k - 3), if τ m then t m else 0) : ℝ) : ℂ) *
                      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ t).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
            ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k, x + (i.1 : ZMod p) * d ∈ S

/-- The balanced function of a set is bounded by one. -/
lemma abs_balanced_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := by positivity
  have h1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp]
    have hcard : S.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S
    rw [ZMod.card] at hcard
    exact_mod_cast hcard
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- A large cube sum with `s + 2` directions gives a large Fourier spectrum of the `s`-fold
derivative: differencing (`H1`) followed by the `U^2` inverse theorem (`H2`) for each `t`. -/
lemma spectrum_of_cube (h1 : H1) (h2 : H2) (s p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (c : ℝ)
    (hc : (p : ℝ) ^ (s + 3) * c ≤ ∑ x : ZMod p, ∑ h : Fin (s + 2) → ZMod p,
      ∏ ω : Fin (s + 2) → Bool, f (x + ∑ r : Fin (s + 2), if ω r then h r else 0)) :
    ∃ ξ : (Fin s → ZMod p) → ZMod p,
      (p : ℝ) ^ (s + 2) * c ≤ ∑ t : Fin s → ZMod p,
        ‖∑ x : ZMod p,
          ((∏ τ : Fin s → Bool, f (x + ∑ m : Fin s, if τ m then t m else 0) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ t).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hg : ∀ (t : Fin s → ZMod p) (y : ZMod p),
      |∏ τ : Fin s → Bool, f (y + ∑ m : Fin s, if τ m then t m else 0)| ≤ 1 := by
    intro t y
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
  choose ξ hξ using fun t : Fin s → ZMod p =>
    h2 p (fun y => ∏ τ : Fin s → Bool, f (y + ∑ m : Fin s, if τ m then t m else 0)) (hg t)
  refine ⟨ξ, le_of_mul_le_mul_left ?_ hp⟩
  rw [Finset.mul_sum]
  calc (p : ℝ) * ((p : ℝ) ^ (s + 2) * c) = (p : ℝ) ^ (s + 3) * c := by ring
    _ ≤ _ := hc
    _ = _ := h1 s p f
    _ ≤ _ := Finset.sum_le_sum fun t _ => hξ t

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4.H1 := by
  intro h1 h2 h3 k hk
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 3 := ⟨k - 3, by omega⟩
  obtain ⟨B, hB, hev⟩ := h3 (s + 3) hk
  refine ⟨B, hB, ?_⟩
  filter_upwards [hev] with j hj
  intro p _ hlo hhi S α f hBα hcube
  exact hj p hlo hhi S hBα
    (spectrum_of_cube h1 h2 s p f (fun x => abs_balanced_le_one S x) _ hcube)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11
