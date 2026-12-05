import Mathlib

/-!
# Convergence of sesqui-holomorphic kernels on the diagonal

Source: https://mathoverflow.net/questions/349777
Credit: @Aryan-Poonacha

The question takes a domain X in C^d, calls a kernel K : X × X → C sesqui-holomorphic if it is
holomorphic in the first variable and anti-holomorphic in the second, Hermitean if
K(y,x) is the conjugate of K(x,y), and writes $\widehat{K}(x)=K(x,x)$ for its diagonal. The ask,
quoted:

  Let $\{K_n\}_{n\in\mathbb{N}}$ and $K$ be sesqui-holomorphic Hermitean (positive definite if
  it helps) kernels on $X$ such that $\widehat{K_n}\to\widehat{K}$ uniformly on compacts sets in
  $X$. Does it follow that $K_n\to K$ uniformly on compacts sets in $X\times X$?

Answer stated here: no, for sesqui-holomorphic Hermitean kernels. The statement below is the
negation of the implication over all dimensions, domains and such kernels.

Left out: the variant offered in the parenthesis, in which the kernels are in addition positive
definite. The kernels used in the proof here are Hermitean but not positive definite, so that
variant is not settled by this statement.

Conventions.
* C^d is the space of functions `Fin d → ℂ`, and a domain is an open connected set.
* A kernel on X is a function on pairs of points of C^d, of which only the values on X × X
  matter. Holomorphic in the first variable is complex differentiability on X of z ↦ K(z, w)
  for each w in X. Anti-holomorphic in the second variable is complex differentiability on X of
  w ↦ conj K(z, w) for each z in X.
* Uniform convergence on compact sets is `TendstoUniformlyOn` on every compact subset, of X for
  the diagonals and of X × X for the kernels.

The question had no accepted answer and no posted answer when read (2026-11-29 UTC); its two
comments are about a reference. The answer and the proof here are this submission's own, not taken
from the source.
-/

namespace OMA.S_mo_349777

/-- A sesqui-holomorphic Hermitean kernel on `X`. -/
def HermitianSesqui {d : ℕ} (X : Set (Fin d → ℂ))
    (K : ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ) : Prop :=
  (∀ w ∈ X, DifferentiableOn ℂ (fun z => K (z, w)) X) ∧
  (∀ z ∈ X, DifferentiableOn ℂ (fun w => (starRingEnd ℂ) (K (z, w))) X) ∧
  (∀ z ∈ X, ∀ w ∈ X, K (w, z) = (starRingEnd ℂ) (K (z, w)))

theorem main : ¬ (∀ (d : ℕ) (X : Set (Fin d → ℂ)),
    IsOpen X → IsConnected X →
    ∀ (Ks : ℕ → ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ)
      (K : ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ),
    (∀ n, HermitianSesqui X (Ks n)) → HermitianSesqui X K →
    (∀ C : Set (Fin d → ℂ), IsCompact C → C ⊆ X →
      TendstoUniformlyOn (fun n z => Ks n (z, z)) (fun z => K (z, z)) Filter.atTop C) →
    ∀ C : Set ((Fin d → ℂ) × (Fin d → ℂ)), IsCompact C → C ⊆ X ×ˢ X →
      TendstoUniformlyOn Ks K Filter.atTop C) := by
  sorry

end OMA.S_mo_349777
