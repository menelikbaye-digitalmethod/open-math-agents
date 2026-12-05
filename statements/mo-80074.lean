import Mathlib

/-!
Source: https://mathoverflow.net/questions/80074
Credit: @joaonevess

The question asks: If $F$ is a $T_1$-sheaf, is its $T_2$-sheafification still
a $T_1$-sheaf (and therefore a $T_3$-sheaf)?
The hypothesis is that every $T_3$ cover has a refinement of the form
$\stackrel{f_1}{\to}\stackrel{f_2}{\to}$ where $f_2$ is a $T_2$ cover and
$f_1$ is a $T_1$ cover.

The site is a small category, and the sheaves are set-valued.
The topology $T_3$ is the join, the smallest topology containing both.
For the two-stage refinement, the outer covering sieve R is in $T_2$.
For each arrow in R, one can choose a $T_1$ cover of its domain whose
composites lie in the original sieve, meaning its pullback is $T_1$-covering.

The answer gives the four-object category A to B, two parallel arrows from
B to C, and C to D, with the composites from A to C and from B to D identified.
The only generating nonidentity covers are C to D for $T_1$ and A to B for
$T_2$. The presheaf has one section at A and C, two at B and none at D.
After $T_2$-sheafification the two parallel restrictions coincide, so the
section at C would have to glue at D for the sheafification to be a $T_1$-sheaf.
The map to the $T_2$-sheaf with singleton values at A, B, C and empty value
at D shows that no such glued section exists.
-/

namespace OMA.S_mo_80074

open CategoryTheory

def TwoStage {C : Type} [SmallCategory C] (J₁ J₂ : GrothendieckTopology C)
    {X : C} (S : Sieve X) : Prop :=
  ∃ R : Sieve X, R ∈ J₂ X ∧
    ∀ ⦃Y : C⦄ (f : Y ⟶ X), R f → S.pullback f ∈ J₁ Y

theorem main :
    ∀ (C : Type) [SmallCategory C] (J₁ J₂ : GrothendieckTopology C),
      (∀ (X : C) (S : Sieve X), S ∈ (J₁ ⊔ J₂) X → TwoStage J₁ J₂ S) →
      ∀ (F : Cᵒᵖ ⥤ Type), Presheaf.IsSheaf J₁ F →
        Presheaf.IsSheaf J₁ (J₂.sheafify F) ∧
        Presheaf.IsSheaf (J₁ ⊔ J₂) (J₂.sheafify F) := by
  sorry

end OMA.S_mo_80074
