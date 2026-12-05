import Mathlib

/-! # Compact support modulo the intersection upon restriction to the unipotent radical

Source: https://mathoverflow.net/questions/315121

We use the Levi product description: `l` is the continuous projection onto the
Levi factor (viewed as an endomorphism of `P`), the radical `N` is its kernel,
and `Q` decomposes compatibly, i.e. the Levi components of elements of `Q`
belong to `Q`. No smoothness or equivariance beyond the support bound is needed.
-/
namespace OMA.S_mo_315121

open Set

theorem main : ∀ {P V : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Zero V] (l : P →* P) (hl : Continuous l) (hproj : ∀ x, l (l x) = l x)
    (Q : Subgroup P) (hQ : ∀ x ∈ Q, l x ∈ Q) (f : P → V),
    (∃ Ω : Set P, IsCompact Ω ∧ ∀ x, f x ≠ 0 → ∃ q ∈ Q, ∃ w ∈ Ω, x = q * w) →
    ∀ p : P, ∃ K : Set l.ker, IsCompact K ∧ ∀ n : l.ker, f (n.val * p) ≠ 0 →
      ∃ a : l.ker, a.val ∈ Q ∧ ∃ k ∈ K, n = a * k := by sorry

end OMA.S_mo_315121
