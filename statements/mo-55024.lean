import Mathlib

/-!
Source: https://mathoverflow.net/questions/55024
Credit: @joaonevess

Question: What about converse: given $p$ subgroup $P$ of $Aut(G)$,(where
$|G|=p^n, n>1$) does there exist a composition series $1=G_n \subseteq G_1\subseteq
\cdots \subseteq G_0=G$ of $G$ with cyclic p-quotients such that for $u\in P$,
$u(x)x^{-1}\in G_{i+1}$ $\forall x\in G_i$? Can $G_i$ chosen to be normal in $G$?

The chain is indexed in reverse, as H i = G_(n-i) on the indices from 0 to n.
The bottom and top subgroups are 1 and G. The successive terms are nested and
normal in G, and relative index p says their quotient has order p and hence is
cyclic. Elements of the subgroup P of multiplicative automorphisms act by
evaluation. The last condition is trivial action on each successive quotient.

The thread's semidirect-product answer gives a positive answer including
normality. This proof builds the central series upward in the semidirect
product by choosing an order-p element in the intersection of the center
with the image of G in each quotient.
-/

namespace OMA.S_mo_55024

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p n : ℕ),
      p.Prime → 1 < n → Nat.card G = p ^ n →
      ∀ P : Subgroup (MulAut G), IsPGroup p P →
        ∃ H : ℕ → Subgroup G,
          H 0 = ⊥ ∧ H n = ⊤ ∧ (∀ i, (H i).Normal) ∧
          ∀ i < n, H i ≤ H (i + 1) ∧ (H i).relIndex (H (i + 1)) = p ∧
            ∀ (u : P) (x : G), x ∈ H (i + 1) → (u : MulAut G) x * x⁻¹ ∈ H i := by
  sorry

end OMA.S_mo_55024
