import Mathlib

/-!
# Bounded projective dimension in a continuous chain of extensions

Source: https://mathoverflow.net/questions/36361
Credit: @joaonevess

Let $R$ be an arbitrary ring. Let $D$ be the class of $R$-modules of projective
dimension less than or equal to a natural number $n$. If $L$ is the direct union
of a continuous chain of submodules ${L_{\alpha},\alpha < \lambda}$ for some
ordinal number $\lambda$ (this means that $L=\bigcup_{\alpha}L_{\alpha},\
L_{\alpha}\subseteq L_{\alpha'}$ if $\alpha \leq \alpha' <\lambda$ and $\
L_{\beta}=\bigcup_{\alpha <\beta} L_\alpha$ when $\beta < \lambda $ is a limit
ordinal) with $L_{0}\in D$ and $L_{\alpha +1}/L_{\alpha}\in D, \forall
\alpha<\lambda,$ can one show that $L \in D$?

The score-two answer gives a dimension-shifting proof using compatible free
presentations. The formal proof shifts in the second variable of Ext using
injective presentations. In degree one, compatible lifts extend at each
successor and glue at each limit of the chain.

The modules are left modules over an arbitrary ring with identity.
`HasProjectiveDimensionLE` expresses the bound n in the module category.
The ordinal chain is indexed below len, which is positive since $L_0$ exists.
Continuity at each nonzero limit index and exhaustion of L are stated as
suprema of the nested submodules, which are their unions. The quotient
$L_{\alpha+1}/L_\alpha$ uses the inverse image of $L_\alpha$ under the
inclusion of $L_{\alpha+1}$ in L. The successor hypothesis applies whenever
both indices are defined. No perfectness hypothesis is used.
-/

namespace OMA.S_mo_36361

open CategoryTheory

universe u v

abbrev chainQuot {R L : Type u} [Ring R] [AddCommGroup L] [Module R L]
    (A B : Submodule R L) : ModuleCat R :=
  ModuleCat.of R (B ⧸ A.comap B.subtype)

theorem main :
    ∀ (R L : Type u) [Ring R] [AddCommGroup L] [Module R L]
      (n : ℕ) (len : Ordinal.{v}), 0 < len →
    ∀ (A : Ordinal.{v} → Submodule R L),
      (∀ ⦃α β⦄, α ≤ β → β < len → A α ≤ A β) →
      (∀ β, β < len → Order.IsSuccLimit β → A β = ⨆ α : Set.Iio β, A α.val) →
      (⨆ α : Set.Iio len, A α.val) = ⊤ →
      HasProjectiveDimensionLE (ModuleCat.of R (A 0)) n →
      (∀ α, Order.succ α < len →
        HasProjectiveDimensionLE (chainQuot (A α) (A (Order.succ α))) n) →
      HasProjectiveDimensionLE (ModuleCat.of R L) n := by
  sorry

end OMA.S_mo_36361
