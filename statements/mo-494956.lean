import Mathlib

/-!
# Division rings of infinite dimension over the center, and finite dimension over a maximal subfield

Source: https://mathoverflow.net/questions/494956 (THC, 21 May 2025)
Credit: @sobrien032

> Are there any restrictions if $n$ is not finite? For example, given a positive integer $b$, is there a division ring $D$ of dimension $b$ over some maximal subfield $F$, but having infinite dimension over its center?
>
> (I am especially interested in examples in which $b = 2$ and $F$ is quadratically closed.)

`main` states that an example exists at some positive integer dimension $b$.

Conventions:
* `D` is an arbitrary division ring and `Subring.center D` is $Z(D)$. Mathlib's `Subfield D`
  includes division subrings. `IsMaximalSubfield F` requires commutativity and maximality
  under inclusion among commutative subfields. Such a subfield contains the center, since
  adjoining central elements to it generates a commutative subfield.
* Either side of scalar multiplication is allowed. The right action on `D` by `F` is the
  left action on `Dᵐᵒᵖ` by `oppositeSubfield F`, the subfield consisting of the same elements
  with the multiplication reversed.
* `Module.Finite` and `Module.finrank = b` express finite dimension exactly $b$ over `F`.
  The dimension over the center is infinite, expressed by `¬ Module.Finite (Subring.center D) D`.
* The question about restrictions leads into the finite-dimension existence question and names
  no further property to assert. We read the example question as asking which positive $b$ can
  occur. The existential formulation asks whether any can occur. Its disproof rules out every
  $b$, including the preferred $b = 2$ with a quadratically closed maximal subfield, meaning
  that every degree-two polynomial over it has a root there. The finite-center formulas in
  the preceding paragraph of the source give background.
-/

namespace OMA.S_mo_494956

universe u

/-- A maximal commutative subfield of a division ring. -/
def IsMaximalSubfield {D : Type*} [DivisionRing D] (F : Subfield D) : Prop :=
  Maximal (fun K : Subfield D => IsMulCommutative K) F

/-- The same subfield inside the opposite division ring. -/
def oppositeSubfield {D : Type*} [DivisionRing D] (F : Subfield D) : Subfield Dᵐᵒᵖ where
  toSubring := F.toSubring.op
  inv_mem' := fun x hx => F.inv_mem (show x.unop ∈ F from hx)

/-- Some positive finite dimension occurs over a maximal subfield of a centrally
infinite-dimensional division ring. -/
theorem main :
    ∃ b : ℕ, 0 < b ∧
      ∃ (D : Type u) (d : DivisionRing D),
        letI := d
        ∃ F : Subfield D, IsMaximalSubfield F ∧
          ((Module.Finite F D ∧ Module.finrank F D = b) ∨
            (Module.Finite (oppositeSubfield F) Dᵐᵒᵖ ∧
              Module.finrank (oppositeSubfield F) Dᵐᵒᵖ = b)) ∧
          ¬ Module.Finite (Subring.center D) D := by
  sorry

end OMA.S_mo_494956
