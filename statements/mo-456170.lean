import Mathlib

/-!
# MathOverflow 456170: Conjugate actions and isomorphic Zappa–Szép products

Source: https://mathoverflow.net/questions/456170
Credit: @YevhenDiachenko0

`A`, `G` are cyclic groups and `α : G → Bij(A)`, `β : A → Bij(G)`, `α'`, `β'` are group
homomorphisms giving Zappa–Szép products `H = A ⋈ G` (for `α, β`) and `H' = A ⋈ G` (for
`α', β'`). The post asks: if `α(G)`, `α'(G)` are conjugate in `Aut(A)` and the images of `β`, `β'`
are conjugate in `Aut(G)`, must `H` and `H'` be isomorphic?
Conventions. The product is given in its internal form `IsZS` (two embedded copies of `A` and `G`,
unique factorisation `H = A G`, and `g a = α(g, a) β(g, a)` as in the Wikipedia definition, where
`β a g` stands for `β(g, a)`); such an `H` exists exactly when `α, β` satisfy the Wikipedia
conditions, and it is then the Zappa–Szép product. The actions are by bijections (`Equiv.Perm`),
as in the post; "conjugate in `Aut(A)`" is read as: some group automorphism `φ` of `A` conjugates
the subgroup `α(G)` of `Bij(A)` onto `α'(G)`. The post writes `β(G)`, `β'(G)` for the images of
`β`, `β'`; these are `β(A)`, `β'(A)`. Groups live in `Type`.
-/

namespace OMA.S_mo_456170

/-- `IsZS α β i j` says that the group `H` is the Zappa–Szép product of `A` and `G` for the
actions `α : G → Bij(A)` and `β : A → Bij(G)`: the homomorphisms `i`, `j` embed `A` and `G` in
`H`, every element of `H` is `i a * j g` for exactly one pair `(a, g)`, and the two factors are
exchanged by `j g * i a = i (α g a) * j (β a g)`. -/
def IsZS {A G H : Type} [Group A] [Group G] [Group H] (α : G →* Equiv.Perm A)
    (β : A →* Equiv.Perm G) (i : A →* H) (j : G →* H) : Prop :=
  Function.Bijective (fun p : A × G => i p.1 * j p.2) ∧
    ∀ (g : G) (a : A), j g * i a = i (α g a) * j (β a g)

theorem main : ∀ (A G H H' : Type) [Group A] [Group G] [Group H] [Group H'] [IsCyclic A]
    [IsCyclic G] (α α' : G →* Equiv.Perm A) (β β' : A →* Equiv.Perm G)
    (i : A →* H) (j : G →* H) (i' : A →* H') (j' : G →* H'),
    IsZS α β i j → IsZS α' β' i' j' →
    (∃ φ : MulAut A, ∀ p : Equiv.Perm A,
      p ∈ α.range ↔ MulAut.toPerm A φ * p * (MulAut.toPerm A φ)⁻¹ ∈ α'.range) →
    (∃ ψ : MulAut G, ∀ q : Equiv.Perm G,
      q ∈ β.range ↔ MulAut.toPerm G ψ * q * (MulAut.toPerm G ψ)⁻¹ ∈ β'.range) →
    Nonempty (H ≃* H') := by
  sorry

end OMA.S_mo_456170
