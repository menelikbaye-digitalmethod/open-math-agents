import OMAReductions.R_Mandelbrot_MLC_R1

-- Credit: @Oceanswave

/-!
# Canonical dyadic-interval landing reduction for Mandelbrot local connectivity

Reduces `OMA.R_Mandelbrot_MLC_R1.H2` (arbitrarily small pairwise oscillation of rational external
ray landings `p` on some dyadic sector enclosing each irrational angle `θ ∈ [0, 1]`) to single-point
convergence along the canonical dyadic intervals
`I_n(θ) = [⌊2^n θ⌋₊ / 2^n, (⌊2^n θ⌋₊ + 1) / 2^n]` at reciprocal-integer scales `1 / (k + 1)` for
irrational angles `θ ∈ (0, 1)`.

* `H1` (canonical dyadic enclosure and metric oscillation criterion): every irrational `θ ∈ [0, 1]`
  lies in `(0, 1)` and strictly inside every canonical open dyadic interval
  `(⌊2^n θ⌋₊ / 2^n, (⌊2^n θ⌋₊ + 1) / 2^n)`; moreover, convergence of `p` along these canonical
  intervals to a landing point `c : ℂ` at tolerances `1 / (k + 1)` implies arbitrarily small
  pairwise oscillation on enclosing dyadic sectors.
* `H2`: canonical dyadic landing convergence at every irrational angle `θ ∈ (0, 1)`.
-/

namespace OMA.R_Mandelbrot_MLC_R1_H2_R1

def H1 : Prop :=
  ∀ (p : Set.Icc (0 : ℚ) 1 → ℂ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 → Irrational θ →
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ((∃ c : ℂ, ∀ k : ℕ, ∃ n : ℕ, ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Icc ((⌊(2 : ℝ) ^ n * θ⌋₊ : ℝ) / 2 ^ n)
          (((⌊(2 : ℝ) ^ n * θ⌋₊ : ℝ) + 1) / 2 ^ n) →
        dist (p q) c < 1 / ((k : ℝ) + 1)) →
      ∀ ε : ℝ, 0 < ε → ∃ n a : ℕ, θ ∈ Set.Ioo ((a : ℝ) / 2 ^ n) (((a : ℝ) + 1) / 2 ^ n) ∧
        ∀ q t : Set.Icc (0 : ℚ) 1,
          ((q : ℚ) : ℝ) ∈ Set.Icc ((a : ℝ) / 2 ^ n) (((a : ℝ) + 1) / 2 ^ n) →
          ((t : ℚ) : ℝ) ∈ Set.Icc ((a : ℝ) / 2 ^ n) (((a : ℝ) + 1) / 2 ^ n) →
          dist (p q) (p t) < ε)

def H2 : Prop :=
  ∀ (F : ℂ → ℂ) (p : Set.Icc (0 : ℚ) 1 → ℂ),
    (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
      Set.BijOn F {z : ℂ | 1 < ‖z‖} Mandelbrot.mandelbrotSetᶜ ∧
      Filter.Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (nhds 1)) →
    (∀ q : Set.Icc (0 : ℚ) 1,
      Filter.Tendsto
        (fun k : ℕ => F ((1 + 1 / ((k : ℂ) + 1)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))))
        Filter.atTop (nhds (p q))) →
    ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Irrational θ →
      ∃ c : ℂ, ∀ k : ℕ, ∃ n : ℕ, ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Icc ((⌊(2 : ℝ) ^ n * θ⌋₊ : ℝ) / 2 ^ n)
          (((⌊(2 : ℝ) ^ n * θ⌋₊ : ℝ) + 1) / 2 ^ n) →
        dist (p q) c < 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_R1.H2 := by
  intro h1 h2 F p hF hland θ hθ hirr ε hε
  obtain ⟨hθ_ioo, hosc⟩ := h1 p θ hθ hirr
  exact hosc (h2 F p hF hland θ hθ_ioo hirr) ε hε

end OMA.R_Mandelbrot_MLC_R1_H2_R1
