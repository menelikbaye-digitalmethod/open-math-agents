import Mathlib

/-!
# The post's two irredundant covers of F₂³ by four proper subspaces

Title of the post: 'Arrangement of subspaces over finite fields'.

Source: https://mathoverflow.net/questions/371353

The posing sentences, quoted from the post (TeX as posted):

'Let $V$ be an $n$ -dimensional vector space over a finite field $F_q$ (I'm mostly interested in the case where
$q$ is prime), and let $V_1, V_2, \ldots, V_k$ be proper linear subspaces of $V$ such that the following hold:
$\bigcup\limits_{i=1}^k V_i = V$ (the $V_i$ cover $V$ ), $V_i\not\subset \bigcup\limits_{j\neq i} V_j$ (the cover
doesn't have a subcover), and $\bigcap\limits_{i=1}^k V_i = \{0\}$ (the cover isn't lifting a cover from a quotient
of $V$ ).'

'However, $n= 3$ is possible, and there is one cover with $\dim V_1 = \dim V_2 = \dim V_3 = 2$ , $\dim V_4 = 1$ and
another with $\dim V_1 = \dim V_2 = 2$ , $\dim V_3 = \dim V_4 = 1$ . If $V$ is spanned by $x, y, z$ , then these
correspond to $V_1 = <x, y>$ , $V_2 = <x, z>$ , $V_4 = <x+y+z>$ , and $V_3=<y,z>$ or $V_3 = <y+z>$ .'

(This is the case q = 2, k = 4 of the post.)

Reading choices.
* V is F₂³ = `Fin 3 → ZMod 2` and x, y, z are its standard basis vectors.
* `IsIrredundantCover W` is the post's list of conditions on W 0, ..., W (k - 1): each is a proper subspace, they
  cover V, no W i lies in the union of the others (some vector of W i lies in no other W j), and their
  intersection is {0}.
* Stated: both families named in the post satisfy the conditions. Their dimensions are as the post says (the
  spans of two independent vectors, and of one nonzero vector) and are not part of the formal statement.
* Not formalized: the post's claims that n = 4 is impossible for q = 2, k = 4 and that these are essentially the
  only two covers for (n, k, q) = (3, 4, 2), and its questions A) and B), which are open-ended.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_371353

/-- The post's three conditions on proper subspaces `W 0, ..., W (k - 1)` of `V`. -/
def IsIrredundantCover {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {k : ℕ}
    (W : Fin k → Submodule F V) : Prop :=
  (∀ i, W i ≠ ⊤) ∧ (∀ v : V, ∃ i, v ∈ W i) ∧ (∀ i, ∃ v ∈ W i, ∀ j, j ≠ i → v ∉ W j) ∧ (⨅ i, W i) = ⊥

/-- The standard basis vector x of F₂³. -/
abbrev x : Fin 3 → ZMod 2 := Pi.single 0 1
/-- The standard basis vector y of F₂³. -/
abbrev y : Fin 3 → ZMod 2 := Pi.single 1 1
/-- The standard basis vector z of F₂³. -/
abbrev z : Fin 3 → ZMod 2 := Pi.single 2 1

theorem main :
    IsIrredundantCover ![Submodule.span (ZMod 2) {x, y}, Submodule.span (ZMod 2) {x, z},
      Submodule.span (ZMod 2) {y, z}, Submodule.span (ZMod 2) {x + y + z}] ∧
    IsIrredundantCover ![Submodule.span (ZMod 2) {x, y}, Submodule.span (ZMod 2) {x, z},
      Submodule.span (ZMod 2) {y + z}, Submodule.span (ZMod 2) {x + y + z}] := by
  sorry

end OMA.S_mo_371353
