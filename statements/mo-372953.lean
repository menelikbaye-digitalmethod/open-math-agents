import Mathlib

/-!
# Vanishing of lim¹ for tensor products of inverse systems of flat modules

Source: https://mathoverflow.net/questions/372953
Credit: Sudharsan Rajendiran

Let `R` be a coherent ring and let `(M_n)` and `(N_n)` be inverse systems of finitely generated
flat `R`-modules with `R¹lim M_n = R¹lim N_n = 0`. The asker (MathOverflow, 2020) asks whether
then also `R¹lim (M_n ⊗_R N_n) = 0`, saying this seems very reasonable; we state this expected
positive answer.

Conventions:
* `R` is a commutative ring (so that `M_n ⊗_R N_n` is an `R`-module); coherent means every
  finitely generated ideal is finitely presented as an `R`-module.
* An inverse system is a family `M : ℕ → Type` of `R`-modules (indexed from `0` instead of `1`)
  with transition maps `f n : M (n + 1) →ₗ[R] M n`; the system `M_n ⊗ N_n` has transition maps
  `TensorProduct.map (f n) (g n)`.
* `R¹lim M = 0` is expressed through the standard description of `R¹lim` of a tower as the
  cokernel of `∏ M_n → ∏ M_n`, `(x_n) ↦ (x_n - f_n (x_{n+1}))`: the vanishing means this map is
  surjective.
-/

namespace OMA.S_mo_372953

open TensorProduct

/-- A commutative ring is coherent if every finitely generated ideal is finitely presented. -/
def IsCoherent (R : Type) [CommRing R] : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

/-- `R¹lim` of the tower `(M n, f n)` vanishes: the map `(x_n) ↦ (x_n - f_n (x_{n+1}))` on
`∏ M_n` is surjective. -/
def Lim1Zero {R : Type} [CommRing R] (M : ℕ → Type) [∀ n, AddCommGroup (M n)]
    [∀ n, Module R (M n)] (f : ∀ n, M (n + 1) →ₗ[R] M n) : Prop :=
  Function.Surjective (fun x : (∀ n, M n) => fun n => x n - f n (x (n + 1)))

theorem main :
    ∀ (R : Type) [CommRing R], IsCoherent R →
      ∀ (M N : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
        [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)],
        (∀ n, Module.Finite R (M n)) → (∀ n, Module.Flat R (M n)) →
        (∀ n, Module.Finite R (N n)) → (∀ n, Module.Flat R (N n)) →
        ∀ (f : ∀ n, M (n + 1) →ₗ[R] M n) (g : ∀ n, N (n + 1) →ₗ[R] N n),
          Lim1Zero M f → Lim1Zero N g →
          Lim1Zero (fun n => M n ⊗[R] N n) (fun n => TensorProduct.map (f n) (g n)) := by
  sorry

end OMA.S_mo_372953
