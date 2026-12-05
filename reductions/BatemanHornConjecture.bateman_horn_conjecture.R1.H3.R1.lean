import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1

-- Credit: @Oceanswave

/-!
# Bateman–Horn Conjecture: Integer-Index Discretization and Polynomial Normalization

`BatemanHornConjecture.bateman_horn_conjecture.R1.H3` asks for the continuous-variable
asymptotic `CountSimultaneousPrimes polys x ~ (C / DegreesProduct polys) * x / (log x)^k`
as `x : ℝ → ∞`, for any admissible non-single-linear finite family `polys`.

Since `CountSimultaneousPrimes polys x` depends only on `⌊x⌋₊ : ℕ`, this reduction:
1. Eliminates the continuous real variable `x : ℝ` in favor of the discrete natural-number
   sequence `N : ℕ`, proving `⌊x⌋₊ ~ x` and `log ⌊x⌋₊ ~ log x` as `x → ∞`.
2. Supplies the structural normalizations `0 < DegreesProduct polys` and the explicit
   non-single-linear dichotomy `2 ≤ polys.card ∨ ∃ f, polys = {f} ∧ 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0`
   (since any irreducible polynomial of degree `≥ 2` in `ℤ[X]` has nonzero constant term).

* `H1`: Bridge proving the continuous-to-discrete asymptotic transfer and the structural
  normalizations on `polys`.
* `H2`: Purely discrete `N : ℕ` Bateman–Horn asymptotic for normalized families `polys`.
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1

open Polynomial Asymptotics Filter Topology BatemanHornConjecture

/-- Bridge: discrete-to-continuous asymptotic transfer via `⌊x⌋₊ ~ x` and `log ⌊x⌋₊ ~ log x`,
together with positivity of `DegreesProduct` and nonzero constant term in the single-polynomial
degree `≥ 2` regime. -/
def H1 : Prop :=
  ∀ polys : Finset ℤ[X], polys.Nonempty → (∀ f ∈ polys, BunyakovskyCondition f) →
    ¬ (∃ f : ℤ[X], polys = {f} ∧ f.natDegree = 1) →
    (0 < DegreesProduct polys ∧
      (2 ≤ polys.card ∨ ∃ f : ℤ[X], polys = {f} ∧ 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0)) ∧
    ∀ C : ℝ, 0 < C →
      ((fun N : ℕ => (((Finset.range (N + 1)).filter
        (fun n : ℕ => ∀ f ∈ polys, (f.eval (n : ℤ)).natAbs.Prime)).card : ℝ)) ~[atTop]
          (fun N : ℕ => C / (DegreesProduct polys : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ polys.card)) →
      ((fun x : ℝ => (CountSimultaneousPrimes polys x : ℝ)) ~[atTop]
        (fun x : ℝ => C / (DegreesProduct polys : ℝ) * x / (Real.log x) ^ polys.card))

/-- Discrete `N : ℕ` Bateman–Horn asymptotic for normalized admissible families with
`0 < DegreesProduct polys` and either `2 ≤ polys.card` or a single polynomial of degree `≥ 2`
with nonzero constant term. -/
def H2 : Prop :=
  ∀ polys : Finset ℤ[X], polys.Nonempty → (∀ f ∈ polys, BunyakovskyCondition f) →
    SchinzelCondition polys → 0 < DegreesProduct polys →
    (2 ≤ polys.card ∨ ∃ f : ℤ[X], polys = {f} ∧ 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct polys) atTop (𝓝 C) →
      (fun N : ℕ => (((Finset.range (N + 1)).filter
        (fun n : ℕ => ∀ f ∈ polys, (f.eval (n : ℤ)).natAbs.Prime)).card : ℝ)) ~[atTop]
          (fun N : ℕ => C / (DegreesProduct polys : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ polys.card)

theorem main : H1 → H2 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1.H3 := by
  intro h1 h2 polys hne hb hs hnotlin C hC hT
  obtain ⟨⟨hDpos, hnorm⟩, htrans⟩ := h1 polys hne hb hnotlin
  exact htrans C hC (h2 polys hne hb hs hDpos hnorm C hC hT)

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1
