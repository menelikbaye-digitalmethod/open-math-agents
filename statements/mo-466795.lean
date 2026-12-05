import Mathlib

/-!
# Semidirect product in inverse Galois theory

Source: https://mathoverflow.net/questions/466795 (stupid boy, 2024-03-11; CC BY-SA).
Credit: @Toolbloxindex

Given Galois extensions of the rationals with groups $P$ and $H$, where $P$ is
second countable and pro-$p$ and $H$ is finite of order prime to $p$, the question
asks “Let $P\rtimes H$ be a semidirect product. Is there a Galois extension $N/\mathbb{Q}$ such that
$\text{Gal}(N/\mathbb{Q})\cong P\rtimes H $?”

Conventions: The prime $p$ is a natural number. The fields $L$, $K$ and $N$ are
represented by intermediate fields of $\overline{\mathbb{Q}}/\mathbb{Q}$ with
`IsGalois`. The groups $P$ and $H$ are the respective algebra automorphism
groups with Mathlib's Krull topology. Second countability uses
`SecondCountableTopology`. For the profinite Galois group $P$, being pro-$p$
means that the quotient of $P$ by each open normal subgroup is finite and
satisfies `IsPGroup p`. The order of the finite group $H$ is `Nat.card H` and is
coprime to $p$. Each semidirect product uses a homomorphism
$H \to \operatorname{Aut}(P)$ whose action map $H \times P \to P$ is continuous.
Mathlib's `SemidirectProduct` carries the topology induced by its canonical
equivalence with $P \times H$. The requested isomorphism is a
`ContinuousMulEquiv` for this topology and the Krull topology on
$\operatorname{Gal}(N/\mathbb{Q})$.

Not stated here: The description of the direct product by the compositum, the
example from a $p$-adic representation, the finite case attributed to
Shafarevich, and the proposed construction by compatible finite Galois
extensions with prescribed restriction to $K$.
-/

namespace OMA.S_mo_466795

/-- The pro-`p` condition on the Galois group of `L` with its Krull topology.
Every quotient by an open normal subgroup must be a finite `p`-group. -/
def IsProP (p : ℕ) (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ (U : Subgroup Gal(L/ℚ)) [U.Normal],
    (IsOpen (U : Set Gal(L/ℚ)) → (Finite (Gal(L/ℚ) ⧸ U) ∧ IsPGroup p (Gal(L/ℚ) ⧸ U)))

theorem main :
    ∀ (p : ℕ) (_ : p.Prime)
      (L K : IntermediateField ℚ (AlgebraicClosure ℚ))
      (_ : IsGalois ℚ L) (_ : IsGalois ℚ K)
      (_ : SecondCountableTopology Gal(L/ℚ)) (_ : IsProP p L)
      (_ : Finite Gal(K/ℚ)) (_ : (Nat.card Gal(K/ℚ)).Coprime p)
      (φ : Gal(K/ℚ) →* MulAut Gal(L/ℚ))
      (_ : Continuous (fun x : Gal(K/ℚ) × Gal(L/ℚ) => φ x.1 x.2)),
      letI : TopologicalSpace (Gal(L/ℚ) ⋊[φ] Gal(K/ℚ)) :=
        TopologicalSpace.induced SemidirectProduct.equivProd inferInstance
      ∃ N : IntermediateField ℚ (AlgebraicClosure ℚ),
        IsGalois ℚ N ∧ Nonempty (Gal(N/ℚ) ≃ₜ* (Gal(L/ℚ) ⋊[φ] Gal(K/ℚ))) := by
  sorry

end OMA.S_mo_466795
