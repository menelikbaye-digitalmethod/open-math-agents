import FormalConjectures.Paper.RiemannZetaZeros

/-!
# Distinct zeros of ζ beyond the Montgomery–Taylor proportion: zero-counting, Gram asymptotics, zero side

The target follows from two analytic inputs about the zeros of `ζ` and one implication.

* `H1` is the Riemann–von Mangoldt input: the main term of `N(T, 2T)` and the unit-window count.
* `H2` is the Gram asymptotics of Alpöge–Furman type for the Montgomery–Taylor window `cos(√2 s)` at every
  bandwidth `λ ∈ (0, 1)`: for the test functions `V(u) e^{-i τ_k u}` on the grid `τ_k = T + 2πk/L`, `L = λ log(T/2π)`,
  the Gram matrix `G` of Weil's form over the zeros has trace `∼ M` and squared Frobenius norm `∼ R_λ M` in units of
  `L ∫ V²`, where `M = (T/2π)(log(T/2π) + 2 log 2 − 1)` and `R_λ = (∫ψ² + λ²∬|u−v|ψψ)/(λ(∫ψ)²)`.
  It is proved in Lean, in another form and for another pin, in Zeta23 (Anthropic,
  https://github.com/anthropics/zeta-23-lean, Theorem D) and in O. D'Souza's simple-zeros
  (https://github.com/Oliverds321/simple-zeros, `ZetaS.GramV.gram_asymptotics_V`).
* `H3` is the zero side: the stability rank–trace inequality on the zero frame, the energy of disjoint triples of
  simple zeros on the line retained by pinching, and the finite packing of the Montgomery–Taylor kernel
  (D'Souza, *On the proportions of simple and of distinct zeros of the Riemann zeta function*, §§2–4;
  ainta, https://github.com/ainta/zeta-simple-zeros).
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R2

open Filter Asymptotics Real

/-- Riemann–von Mangoldt on dyadic windows, and the unit-window count. -/
def H1 : Prop :=
  (∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(ZetaZeros.N riemannZeta T (2 * T) : ℝ) - T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
  ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (ZetaZeros.N riemannZeta t (t + 1) : ℝ) ≤ A * log (|t| + 3)

/-- Trace and Frobenius asymptotics of the Gram matrix of the Montgomery–Taylor window family over the zeros. -/
def H2 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    let L : ℝ → ℝ := fun T => lam * log (T / (2 * π))
    let V : ℝ → ℝ → ℝ := fun T u => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
    let F : ℝ → ℂ → ℂ := fun T z => ∫ u : ℝ, (V T u : ℂ) * Complex.exp (Complex.I * z * u)
    let G : ℝ → ℕ → ℕ → ℂ := fun T k l => ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (analyticOrderNatAt riemannZeta ρ : ℂ)
        * F T ((ρ - 1 / 2) / Complex.I - ((T + k * (2 * π / L T) : ℝ) : ℂ))
        * F T ((ρ - 1 / 2) / Complex.I - ((T + l * (2 * π / L T) : ℝ) : ℂ))
    let d : ℝ → ℕ := fun T => ⌊L T * T / (2 * π)⌋₊
    let c : ℝ → ℝ := fun T => L T * ∫ u : ℝ, V T u ^ 2
    let M : ℝ → ℝ := fun T => T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)
    let ψ : ℝ → ℝ := fun s => cos (√2 * s)
    let R : ℝ := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2)
        + lam ^ 2 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v)
      / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)
    (fun T => (∑ k ∈ Finset.range (d T), G T k k).re / c T - M T) =o[atTop] M ∧
    (fun T => (∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), ‖G T k l‖ ^ 2) / c T ^ 2 - R * M T)
      =o[atTop] M

/-- The zero side: the two inputs give a proportion of distinct zeros strictly above `(3 − c_MT⁻¹)/2`. -/
def H3 : Prop :=
  ((∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(ZetaZeros.N riemannZeta T (2 * T) : ℝ) - T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (ZetaZeros.N riemannZeta t (t + 1) : ℝ) ≤ A * log (|t| + 3)) →
  (∀ lam : ℝ, 0 < lam → lam < 1 →
      let L : ℝ → ℝ := fun T => lam * log (T / (2 * π))
      let V : ℝ → ℝ → ℝ := fun T u => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
      let F : ℝ → ℂ → ℂ := fun T z => ∫ u : ℝ, (V T u : ℂ) * Complex.exp (Complex.I * z * u)
      let G : ℝ → ℕ → ℕ → ℂ := fun T k l => ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta ρ : ℂ)
          * F T ((ρ - 1 / 2) / Complex.I - ((T + k * (2 * π / L T) : ℝ) : ℂ))
          * F T ((ρ - 1 / 2) / Complex.I - ((T + l * (2 * π / L T) : ℝ) : ℂ))
      let d : ℝ → ℕ := fun T => ⌊L T * T / (2 * π)⌋₊
      let c : ℝ → ℝ := fun T => L T * ∫ u : ℝ, V T u ^ 2
      let M : ℝ → ℝ := fun T => T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)
      let ψ : ℝ → ℝ := fun s => cos (√2 * s)
      let R : ℝ := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2)
          + lam ^ 2 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v)
        / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)
      (fun T => (∑ k ∈ Finset.range (d T), G T k k).re / c T - M T) =o[atTop] M ∧
      (fun T => (∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), ‖G T k l‖ ^ 2) / c T ^ 2 - R * M T)
        =o[atTop] M) →
  ∃ c > (3 - ZetaZeros.montgomeryTaylorConst⁻¹) / 2, ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (c - o T) * ZetaZeros.N riemannZeta T (2 * T) ≤ ZetaZeros.Nd riemannZeta T (2 * T)

theorem main : H1 → H2 → H3 → type_of% @riemannZeta.distinct_prop_lt :=
  fun h1 h2 h3 => h3 h1 h2

end OMA.R_riemannZeta_distinct_prop_lt_R2
