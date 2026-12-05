import Mathlib

/-!
# The Kleene theorem

Source: https://mathoverflow.net/questions/149802
Credit: @bry789123-star

The post opens with the (Myhill-Nerode) fact: a language `L` is accepted by a finite
automaton iff it consists of classes of a finite congruence, i.e. `L` is a union of classes
of a congruence of finite index on the free monoid of words. Here a finite automaton is a
Mathlib `DFA` with finitely many states, and a congruence is (standard definition, not spelled
out in the post) an equivalence relation `r` on words with `r u v → r (x ++ u ++ y) (x ++ v ++ y)`.
The alphabet is arbitrary (no finiteness assumption is needed). The post's actual question, a
direct proof without automata that such languages are exactly those given by regular
expressions, is not what is stated here.
-/

namespace OMA.S_mo_149802

theorem main : ∀ (α : Type) (L : Language α),
    (∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), M.accepts = L) ↔
      ∃ r : List α → List α → Prop, Equivalence r ∧
        (∀ x y u v : List α, r u v → r (x ++ u ++ y) (x ++ v ++ y)) ∧
        Finite (Quot r) ∧ (∀ u v : List α, r u v → (u ∈ L ↔ v ∈ L)) := by
  sorry

end OMA.S_mo_149802
