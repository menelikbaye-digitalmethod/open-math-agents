import OMAStatements.S_mo_512924

/-!
# MathOverflow 512924: the asymptotic nullity bound follows from the exact one

The target has four parts: the exact bound `p · null(G) ≤ (p - 1)|V| + 2` for Ramanujan graphs,
the asymptotic bound `null(G)/n ≤ 1 - 1/p + ε` for large `n`, and two extremal examples. `H2` keeps
the exact bound and the two examples. `H1` proves the asymptotic bound from the exact one: dividing
by `p n` gives `null(G)/n ≤ 1 - 1/p + 2/(p n)`, and `2/(p n) ≤ ε` once `n > 2/(p ε)`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_512924_R1

open Module Filter SimpleGraph
open scoped Topology

/-- Bridge: the exact nullity bound implies the asymptotic bound (`2/(pn) ≤ ε` for large `n`). -/
def H1 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime],
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V), OMA.S_mo_512924.Ramanujan p G →
        p * OMA.S_mo_512924.nullity p G ≤ (p - 1) * Fintype.card V + 2) ∧
      (OMA.S_mo_512924.Ramanujan p (completeGraph (Fin (p + 2))) ∧
        OMA.S_mo_512924.nullity p (completeGraph (Fin (p + 2))) = 0) ∧
      (OMA.S_mo_512924.Ramanujan p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) ∧
        OMA.S_mo_512924.nullity p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) = 2 * p)) →
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V), OMA.S_mo_512924.Ramanujan p G →
        p * OMA.S_mo_512924.nullity p G ≤ (p - 1) * Fintype.card V + 2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
        OMA.S_mo_512924.Ramanujan p G → (OMA.S_mo_512924.nullity p G : ℝ) / n ≤ 1 - 1 / (p : ℝ) + ε) ∧
      (OMA.S_mo_512924.Ramanujan p (completeGraph (Fin (p + 2))) ∧
        OMA.S_mo_512924.nullity p (completeGraph (Fin (p + 2))) = 0) ∧
      (OMA.S_mo_512924.Ramanujan p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) ∧
        OMA.S_mo_512924.nullity p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) = 2 * p)

/-- Core: the exact nullity bound and the two extremal examples (the asymptotic bound is dropped). -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V), OMA.S_mo_512924.Ramanujan p G →
      p * OMA.S_mo_512924.nullity p G ≤ (p - 1) * Fintype.card V + 2) ∧
    (OMA.S_mo_512924.Ramanujan p (completeGraph (Fin (p + 2))) ∧
      OMA.S_mo_512924.nullity p (completeGraph (Fin (p + 2))) = 0) ∧
    (OMA.S_mo_512924.Ramanujan p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) ∧
      OMA.S_mo_512924.nullity p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) = 2 * p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_512924.main :=
  fun h1 h2 => h1 h2

end OMA.R_mo_512924_R1
