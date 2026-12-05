import OMAReductions.R_riemannZeta_distinct_prop_lt_R2

/-!
# The Gram asymptotics from the explicit formula and the prime side

`riemannZeta.distinct_prop_lt.R2.H2` asks for the trace and Frobenius asymptotics of the Gram matrix of the
Montgomery–Taylor window family over the zeros of `ζ`. Following Alpöge–Furman and the formalisations of Anthropic
(`zeta-23-lean`) and O. D'Souza (`simple-zeros`), both Apache-2.0, the Gram matrix is moved to the prime side:

* `H1`: Weil's explicit formula for `ζ`, for `C²` test functions supported in `[-L/2, L/2]`, with the density
  `ν_X = μ + Π_X + P_X` (Gamma term, pole term, primes up to `X = e^L`);
* `H2`: given the explicit formula, each entry of the zero-side Gram matrix is the prime-side integral
  `∫ φ̂(τ − τ_k) φ̂(τ − τ_l) ν_X(τ) dτ`;
* `H3`: the trace and Frobenius asymptotics of the prime-side matrix.
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1

open Filter Asymptotics Real
open scoped ArithmeticFunction

/-- Weil's explicit formula for `ζ` in the normalisation of Alpöge–Furman. -/
def H1 : Prop :=
  let ν : ℝ → ℝ → ℝ := fun X τ => 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - log π / (2 * π) + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + Complex.I * τ) - 1) / (1 / 2 + Complex.I * τ)).re) + -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * cos (τ * log n)
  let FT : (ℝ → ℂ) → ℂ → ℂ := fun f z => ∫ u : ℝ, f u * Complex.exp (Complex.I * z * u)
  ∀ L : ℝ, 0 < L → ∀ f g : ℝ → ℂ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Set.Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} => (analyticOrderNatAt riemannZeta ρ : ℂ) * FT f ((ρ - 1 / 2) / Complex.I) * (starRingEnd ℂ) (FT g ((starRingEnd ℂ) ((ρ - 1 / 2) / Complex.I)))) ∧
    MeasureTheory.Integrable (fun τ : ℝ => FT f τ * (starRingEnd ℂ) (FT g τ) * (ν (exp L) τ : ℂ)) ∧
    ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, (analyticOrderNatAt riemannZeta ρ : ℂ) * FT f ((ρ - 1 / 2) / Complex.I) * (starRingEnd ℂ) (FT g ((starRingEnd ℂ) ((ρ - 1 / 2) / Complex.I))) = ∫ τ : ℝ, FT f τ * (starRingEnd ℂ) (FT g τ) * (ν (exp L) τ : ℂ)

/-- The zero-side Gram entries are prime-side integrals, given the explicit formula. -/
def H2 : Prop :=
  let ν : ℝ → ℝ → ℝ := fun X τ => 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - log π / (2 * π) + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + Complex.I * τ) - 1) / (1 / 2 + Complex.I * τ)).re) + -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * cos (τ * log n)
  let FT : (ℝ → ℂ) → ℂ → ℂ := fun f z => ∫ u : ℝ, f u * Complex.exp (Complex.I * z * u)
  (∀ L : ℝ, 0 < L → ∀ f g : ℝ → ℂ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Set.Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} => (analyticOrderNatAt riemannZeta ρ : ℂ) * FT f ((ρ - 1 / 2) / Complex.I) * (starRingEnd ℂ) (FT g ((starRingEnd ℂ) ((ρ - 1 / 2) / Complex.I)))) ∧
    MeasureTheory.Integrable (fun τ : ℝ => FT f τ * (starRingEnd ℂ) (FT g τ) * (ν (exp L) τ : ℂ)) ∧
    ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, (analyticOrderNatAt riemannZeta ρ : ℂ) * FT f ((ρ - 1 / 2) / Complex.I) * (starRingEnd ℂ) (FT g ((starRingEnd ℂ) ((ρ - 1 / 2) / Complex.I))) = ∫ τ : ℝ, FT f τ * (starRingEnd ℂ) (FT g τ) * (ν (exp L) τ : ℂ)) →
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    let L := fun T : ℝ => lam * log (T / (2 * π))
    let V := fun (T u : ℝ) => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
    let F : ℝ → ℂ → ℂ := fun T z => FT (fun u => (V T u : ℂ)) z
    ∀ᶠ T in atTop, ∀ k l : ℕ, k < ⌊L T * T / (2 * π)⌋₊ → l < ⌊L T * T / (2 * π)⌋₊ →
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, (analyticOrderNatAt riemannZeta ρ : ℂ) * F T ((ρ - 1 / 2) / Complex.I - ((T + k * (2 * π / L T) : ℝ) : ℂ)) * F T ((ρ - 1 / 2) / Complex.I - ((T + l * (2 * π / L T) : ℝ) : ℂ))
        = ((∫ τ : ℝ, (F T ((τ - (T + k * (2 * π / L T)) : ℝ) : ℂ)).re * (F T ((τ - (T + l * (2 * π / L T)) : ℝ) : ℂ)).re * ν (exp (L T)) τ : ℝ) : ℂ)

/-- Trace and Frobenius asymptotics of the prime-side matrix. -/
def H3 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    let L := fun T : ℝ => lam * log (T / (2 * π))
    let V := fun (T u : ℝ) => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
    let φ := fun (T r : ℝ) => (∫ u : ℝ, (V T u : ℂ) * Complex.exp (Complex.I * r * u)).re
    let ν : ℝ → ℝ → ℝ := fun X τ => 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - log π / (2 * π) + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + Complex.I * τ) - 1) / (1 / 2 + Complex.I * τ)).re) + -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * cos (τ * log n)
    let G := fun (T : ℝ) (k l : ℕ) => ∫ τ : ℝ, φ T (τ - (T + k * (2 * π / L T))) * φ T (τ - (T + l * (2 * π / L T))) * ν (exp (L T)) τ
    let d := fun T => ⌊L T * T / (2 * π)⌋₊
    let c := fun T => L T * ∫ u : ℝ, V T u ^ 2
    let M := fun T : ℝ => T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)
    let ψ := fun s : ℝ => cos (√2 * s)
    let R := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2) + lam ^ 2 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v) / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)
    (fun T => (∑ k ∈ Finset.range (d T), G T k k) / c T - M T) =o[atTop] M ∧
    (fun T => (∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), G T k l ^ 2) / c T ^ 2 - R * M T) =o[atTop] M

lemma glue {G : ℝ → ℕ → ℕ → ℂ} {Gp : ℝ → ℕ → ℕ → ℝ} {d : ℝ → ℕ} {c M : ℝ → ℝ} {R : ℝ}
    (hE : ∀ᶠ T in atTop, ∀ k l : ℕ, k < d T → l < d T → G T k l = (Gp T k l : ℂ))
    (hK : (fun T => (∑ k ∈ Finset.range (d T), Gp T k k) / c T - M T) =o[atTop] M ∧
      (fun T => (∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), Gp T k l ^ 2) / c T ^ 2 - R * M T)
        =o[atTop] M) :
    (fun T => (∑ k ∈ Finset.range (d T), G T k k).re / c T - M T) =o[atTop] M ∧
    (fun T => (∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), ‖G T k l‖ ^ 2) / c T ^ 2 - R * M T)
      =o[atTop] M := by
  constructor
  · refine hK.1.congr' ?_ EventuallyEq.rfl
    filter_upwards [hE] with T hT
    have : ∑ k ∈ Finset.range (d T), G T k k = ((∑ k ∈ Finset.range (d T), Gp T k k : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k hk => hT k k (Finset.mem_range.1 hk) (Finset.mem_range.1 hk)
    rw [this, Complex.ofReal_re]
  · refine hK.2.congr' ?_ EventuallyEq.rfl
    filter_upwards [hE] with T hT
    have : ∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), ‖G T k l‖ ^ 2
        = ∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), Gp T k l ^ 2 :=
      Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => by
        rw [hT k l (Finset.mem_range.1 hk) (Finset.mem_range.1 hl), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this]

theorem main : H1 → H2 → H3 → OMA.R_riemannZeta_distinct_prop_lt_R2.H2 := by
  intro h1 h2 h3 lam h0 hl
  unfold H2 at h2
  unfold H3 at h3
  exact glue (h2 h1 lam h0 hl) (h3 lam h0 hl)

end OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1
