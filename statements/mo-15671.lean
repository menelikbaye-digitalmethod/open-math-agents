import Mathlib

/-!
https://mathoverflow.net/questions/15671 asks for families of explicit
Hadamard products. This gives the tensor-product realization for any two
finite transfer matrices. In particular it applies to rational generating
series over a field. Coefficient n of the two realizations is u A^n v.
-/
namespace OMA.S_mo_15671
open Matrix
open scoped Kronecker

def coeff {R ι : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (u : ι → R) (a : Matrix ι ι R) (v : ι → R) (n : ℕ) : R :=
  ∑ i, ∑ j, u i * (a^n) i j * v j

theorem main : ∀ {R ι κ : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u v : ι → R) (s t : κ → R)
    (a : Matrix ι ι R) (b : Matrix κ κ R) (n : ℕ),
    coeff u a v n * coeff s b t n =
    coeff (fun i : ι × κ => u i.1 * s i.2) (a ⊗ₖ b)
      (fun j : ι × κ => v j.1 * t j.2) n := by
  sorry
end OMA.S_mo_15671
