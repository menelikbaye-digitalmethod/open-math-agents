import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Generalization of Carleman coefficients to multivariable functions — Carleman tensor?

Source: https://mathoverflow.net/questions/309449

For a real or complex analytic scalar function of two variables, a row of the proposed
array is the Taylor series of its pointwise power. We index a column by the two monomial
exponents. Its total degree and first exponent recover the post's indices.

The statement asks for the local Taylor expansion with the proposed mixed derivatives,
the explicit array for addition, and the substitution rule. Substitution contracts the
outer row against the rows for all coordinate monomials of the inner map. The outer Taylor
series is centered at the value of the inner map at the origin, so arbitrary inner constant
terms are allowed. The coordinate series used in the contraction are increments about that
value. The rule for arbitrary inner coordinate functions also gives iteration of analytic self-maps
along their orbits. For separated inner coordinates, the coefficient of each inner
monomial factors as the product of the two one-variable Carleman coefficients.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_309449

noncomputable section

abbrev Plane (𝕜 : Type*) := Fin 2 → 𝕜

def exponents (k m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 m

def axis {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (i : Fin 2) : Plane 𝕜 :=
  Pi.single i 1

def mixedCoeff {𝕜 : Type*} [RCLike 𝕜] (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜)
    (d : Fin 2 →₀ ℕ) : 𝕜 :=
  iteratedFDeriv 𝕜 d.degree f a (fun i ↦ if i.val < d 0 then axis 0 else axis 1) /
    ((d 0).factorial * (d 1).factorial : 𝕜)

def taylor {𝕜 : Type*} [RCLike 𝕜] (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜) :
    MvPowerSeries (Fin 2) 𝕜 :=
  mixedCoeff f a

def row {𝕜 : Type*} [RCLike 𝕜] (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜) (j : ℕ) :
    MvPowerSeries (Fin 2) 𝕜 :=
  taylor (fun x ↦ f x ^ j) a

def innerSeries {𝕜 : Type*} [RCLike 𝕜] (G : Plane 𝕜 → Plane 𝕜) (i : Fin 2) :
    MvPowerSeries (Fin 2) 𝕜 :=
  taylor (fun x ↦ G x i - G 0 i) 0

def oneVarTaylor {𝕜 : Type*} [RCLike 𝕜] (g : 𝕜 → 𝕜) : PowerSeries 𝕜 :=
  PowerSeries.mk fun n ↦ iteratedDeriv n g 0 / (n.factorial : 𝕜)

def separated {𝕜 : Type*} (g h : 𝕜 → 𝕜) (z : Plane 𝕜) : Plane 𝕜 :=
  ![g (z 0), h (z 1)]

def contractionTerm {𝕜 : Type*} [RCLike 𝕜] (f : Plane 𝕜 → 𝕜)
    (G : Plane 𝕜 → Plane 𝕜) (j : ℕ) (e d : Fin 2 →₀ ℕ) : 𝕜 :=
  MvPowerSeries.coeff d (row f (G 0) j) *
    MvPowerSeries.coeff e (d.prod fun i n ↦ innerSeries G i ^ n)

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜],
      (∀ (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜), AnalyticAt 𝕜 f a → ∀ j : ℕ,
        ∀ᶠ z : Plane 𝕜 in 𝓝 (0 : Plane 𝕜),
          HasSum (fun l : ℕ ↦ ∑ k ∈ Finset.range (l + 1),
            MvPowerSeries.coeff (exponents k (l - k)) (row f a j) *
              z 0 ^ k * z 1 ^ (l - k)) (f (a + z) ^ j)) ∧
      (∀ j k m : ℕ, MvPowerSeries.coeff (exponents k m)
        (row (fun z : Plane 𝕜 ↦ z 0 + z 1) 0 j) =
          if k + m = j then (j.choose k : 𝕜) else 0) ∧
      (∀ (f : Plane 𝕜 → 𝕜) (G : Plane 𝕜 → Plane 𝕜),
        AnalyticAt 𝕜 G 0 → AnalyticAt 𝕜 f (G 0) → ∀ j (e : Fin 2 →₀ ℕ),
          (contractionTerm f G j e).HasFiniteSupport ∧
            MvPowerSeries.coeff e (row (f ∘ G) 0 j) =
              ∑ᶠ d : Fin 2 →₀ ℕ, contractionTerm f G j e d) ∧
      (∀ (g h : 𝕜 → 𝕜), AnalyticAt 𝕜 g 0 → AnalyticAt 𝕜 h 0 →
        ∀ d e : Fin 2 →₀ ℕ,
          MvPowerSeries.coeff e (d.prod fun i n ↦ innerSeries (separated g h) i ^ n) =
            PowerSeries.coeff (e 0) (oneVarTaylor (fun x ↦ g x - g 0) ^ d 0) *
            PowerSeries.coeff (e 1) (oneVarTaylor (fun x ↦ h x - h 0) ^ d 1)) := by
  sorry

end

end OMA.S_mo_309449
