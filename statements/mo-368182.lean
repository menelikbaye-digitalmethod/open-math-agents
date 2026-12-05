import Mathlib

/-!
# A multivariate Cauchy expansion by colored bipartite graphs

Source: https://mathoverflow.net/questions/368182
Credit: @marcusbuffett
-/

namespace OMA.S_mo_368182

open Finset

/-- A matrix of optional colors is a simple bipartite graph with a color
on every present edge. Its two degree tables record degrees by color. -/
def degrees {m n d : ℕ} (c : Fin m × Fin n → Option (Fin d)) :
    (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ) :=
  (fun ik => (univ.filter fun j => c (ik.1, j) = some ik.2).card,
   fun jk => (univ.filter fun i => c (i, jk.1) = some jk.2).card)

/-- The coefficient of a pair of monomials is the number of colored
simple bipartite graphs with the specified two degree tables. The product
of scalar Cauchy kernels is replaced by the product of dot-product kernels. -/
theorem main :
    ∀ {R : Type} [CommSemiring R] (m n d : ℕ)
      (x : Fin m → Fin d → R) (y : Fin n → Fin d → R),
      (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
      ∑ e ∈ (univ.image (degrees (m := m) (n := n) (d := d))),
        ((univ.filter fun c => degrees c = e).card : R) *
          (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk) := by
  sorry

end OMA.S_mo_368182
