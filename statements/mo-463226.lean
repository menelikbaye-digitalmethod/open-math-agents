import Mathlib

/-!
# $\mathrm{Out}(G)\times\mathrm{ Out}(H)$ is a finite index subgroup of $\mathrm{Out}(G\times H)$

Source: https://mathoverflow.net/questions/463226
Credit: @pankajarm

What is stated: the concrete yes/no question at the end of the post, answered in the negative.
For G = F_k x Z^a with k >= 1 and a >= 1 (one free factor F_k = `FreeGroup (Fin k)`, and
Z^a = `Multiplicative (Fin a → ℤ)`), the image of Out(F_k) x Out(Z^a) in Out(F_k x Z^a)
(`outProd`) does NOT have finite index.
Reading choices: Out(X) is Aut(X) modulo inner automorphisms (`Out`; the inner automorphisms are
written as the normal closure of the conjugations, which is the same subgroup, only so that
normality is found automatically). The subgroup called Out(G) x Out(H) in the post is read as the
image of the natural map Out(G) x Out(H) -> Out(G x H), that is the set of classes of the
automorphisms alpha x beta (`prodAut`). Not of finite index is `¬ Subgroup.FiniteIndex`.
The post allows several free factors F_{k_1} x ... x F_{k_n}; the statement covers the family with
one free factor (n = 1), every rank k >= 1 and every a >= 1, which already answers the
does-it-hold question negatively.
Asks left out: the open-ended first request for further known conditions on G and H that give
finite index; products with more than one free factor.
How it is settled: refuted. The shear (g, z) -> (g, z * psi(g)), with psi : F_k -> Z^a sending
every generator to (1,...,1), is an automorphism none of whose positive powers is a product
automorphism times an inner one; a finite index subgroup would contain a positive power of it.
-/

namespace OMA.S_mo_463226

/-- The natural map `Aut(G) × Aut(H) → Aut(G × H)`, `(α, β) ↦ α × β`. -/
def prodAut (G H : Type) [Group G] [Group H] : MulAut G × MulAut H →* MulAut (G × H) where
  toFun p := MulEquiv.prodCongr p.1 p.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The group of inner automorphisms of `X`, written as the normal closure of the set of
conjugations so that Lean sees at once that it is a normal subgroup (the inner automorphisms
are already normal in `Aut(X)`, so the normal closure adds nothing). -/
abbrev Inn (X : Type) [Group X] : Subgroup (MulAut X) :=
  Subgroup.normalClosure (Set.range (MulAut.conj : X → MulAut X))

/-- The outer automorphism group `Out(X) = Aut(X) / Inn(X)`. -/
abbrev Out (X : Type) [Group X] : Type := MulAut X ⧸ Inn X

/-- The image of `Out(G) × Out(H)` in `Out(G × H)`: the classes of the automorphisms `α × β`. -/
abbrev outProd (G H : Type) [Group G] [Group H] : Subgroup (Out (G × H)) :=
  Subgroup.map (QuotientGroup.mk' (Inn (G × H))) (prodAut G H).range

theorem main : ∀ k a : ℕ, 1 ≤ k → 1 ≤ a →
    ¬ (outProd (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ))).FiniteIndex := by sorry

end OMA.S_mo_463226
