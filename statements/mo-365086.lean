import Mathlib

/-!
# Quotient Jordan property

Source: https://mathoverflow.net/questions/365086
Credit: @Aryan-Poonacha

The question asks ‘I was wondering if there exists some sort of ’quotient version’. I am expecting some result of the form:
There exists a constant $c(n)$ satisfying the following: Let $G$ be a subgroup of ${\rm GL}_N(\mathbb{C})$ and $T_1$ be a subtorus of rank $N-n$ of a maximal torus $\mathbb{G}_m^N$ of ${\rm GL}_N(\mathbb{C})$. Assume that there exists an exact sequence $1\rightarrow T_1\rightarrow G\rightarrow G/T_1\rightarrow 1$, where $G/T_1$ is a finite group. Then, there exists a normal abelian subgroup $A\leqslant G/T_1$ of index at most $c(n)$ so that its pre-image on $G$ lies in the maximal torus (or some conjugate).’
The finite quotient is presented by a surjection with the indicated kernel. An injective monomial parametrization presents the given subtorus in diagonal coordinates. The literature request and other possible versions are left out. Source comments suggest normalizers and point out the dependence on N.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_365086
open scoped BigOperators

abbrev Aut (I : Type) := (I → ℂ) ≃ₗ[ℂ] (I → ℂ)

def actsDiagonally {I : Type} (u : Aut I) : Prop :=
  ∃ d : I → ℂˣ, ∀ (v : I → ℂ) (i : I), u v i = (d i : ℂ) * v i

theorem main :
    ∀ n : ℕ, ∃ c : ℕ,
      ∀ (I J : Type) [Fintype I] [Fintype J],
        Fintype.card I = Fintype.card J + n →
        ∀ (G Q : Type) [Group G] [Group Q] [Finite Q]
          (r : G →* Aut I) (t : (J → ℂˣ) →* G) (p : G →* Q),
          Function.Injective r → Function.Injective t → Function.Surjective p →
          t.range = p.ker →
          (∃ w : I → J → ℤ, ∀ (z : J → ℂˣ) (v : I → ℂ) (i : I),
            r (t z) v i = (∏ j : J, ((z j ^ (w i j) : ℂˣ) : ℂ)) * v i) →
          ∃ A : Subgroup Q, A.Normal ∧
            (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A.index ≤ c ∧
            ∃ P : Aut I, ∀ g : G, p g ∈ A → actsDiagonally (P * r g * P⁻¹) := by
  sorry
end OMA.S_mo_365086
