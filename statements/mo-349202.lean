import Mathlib

/-!
# Only discrete topology gives trivial topos?

Source: https://mathoverflow.net/questions/349202 (Lao-tzu, 27 December 2019)
Credit: @sobrien032

Question (MathOverflow 349202).
"Given a Grothendieck site $\mathsf{(C,\tau)}$, if the associated Grothendieck topos
$\mathsf{Shv(C,\tau)}$ is trivial, i.e. $\mathsf{Shv(C,\tau)}$ consists of the terminal
sheaf $*$ only, can we conclude that the topology $\tau$ is the discrete topology—the
finest topology on $\mathsf{C}$, namely for every object $X$, every sieve is a covering sieve?"

"Even more generally, does a strict refinement of a topology give strictly less sheaves?"

`main` states both affirmative claims, the stated converse of the first, and the closing
remark about the chaotic topology.

* The site has an arbitrary category `C : Type u` with morphisms in universe `v` and a
  Mathlib `GrothendieckTopology C`. Set-valued presheaves take values in `Type (max u v)`,
  a universe containing the objects, morphisms, and sets of sieves of the site.
* The topos is Mathlib's category `Sheaf J (Type (max u v))`. Triviality means that each
  sheaf is a terminal object, equivalently each sheaf is isomorphic to the constant singleton
  sheaf. The latter exists for every topology.
* The discrete topology is `⊤`, which covers every sieve at every object. Equivalently,
  the empty sieve covers every object. The chaotic topology is `⊥`, which covers exactly
  the maximal sieve at each object.
* The comparison of `J < K` uses inclusion of covering sieves on the same `C`. Fewer
  sheaves means proper inclusion of the classes of presheaves satisfying `Presheaf.IsSheaf`.
  Every `K`-sheaf is a `J`-sheaf, and some `J`-sheaf presheaf fails the `K`-sheaf condition.
* The empty-sieve observation is expressed by the equivalent finest-topology condition.
  The comments provide references for the proof and add no further question.
-/

namespace OMA.S_mo_349202

universe u v

open CategoryTheory CategoryTheory.Limits Opposite

theorem main : ∀ (C : Type u) [Category.{v} C],
    (∀ J : GrothendieckTopology C,
      (∀ F : Sheaf J (Type (max u v)), Nonempty (IsTerminal F)) ↔ J = ⊤) ∧
    (∀ J K : GrothendieckTopology C, J < K →
      (∀ P : Cᵒᵖ ⥤ Type (max u v), Presheaf.IsSheaf K P → Presheaf.IsSheaf J P) ∧
      (∃ P : Cᵒᵖ ⥤ Type (max u v), Presheaf.IsSheaf J P ∧ ¬ Presheaf.IsSheaf K P)) ∧
    (∀ J : GrothendieckTopology C,
      (∀ P : Cᵒᵖ ⥤ Type (max u v), Presheaf.IsSheaf J P) ↔ J = ⊥) := by
  sorry

end OMA.S_mo_349202
