import Mathlib

/-!
# Disjoint Common Transversals of Two Families of Sets

Source: https://mathoverflow.net/questions/336535
Credit: @FransDevelopment

Given a finite set $E$, $d, m, n \in \mathbb{N}$, and two finite families
$\mathcal{A} = (A_1, \dots, A_m)$ and $\mathcal{B} = (B_1, \dots, B_n)$ of subsets of $E$,
a partial transversal of $\mathcal{A}$ is the image of an injective function from a subset
$I \subseteq \{1, \dots, m\}$ to $E$ satisfying $f(i) \in A_i$ for all $i \in I$, and a
common partial transversal is a subset that is a partial transversal of both $\mathcal{A}$
and $\mathcal{B}$.

The question asks whether determining the maximum cardinality of a union of $d$ common
partial transversals of $\mathcal{A}$ and $\mathcal{B}$ can be reduced to two-matroid
intersection. We state the exact characterization on the same ground set $E$: a subset
$S \subseteq E$ is a union of $d$ common partial transversals of $\mathcal{A}$ and
$\mathcal{B}$ if and only if $S$ is a common partial transversal of the $d$-fold repeated
families $\mathcal{A}^{(d)}$ and $\mathcal{B}^{(d)}$. Since the partial transversals of any
finite family of sets form the independent sets of a transversal matroid (Mirsky,
*Transversal Theory*, Theorem 6.5.2), this directly expresses the unions of $d$ common
partial transversals as the common independent sets of two transversal matroids on $E$.
-/

namespace OMA.S_mo_336535

/-- A subset `S` of `E` is a partial transversal of a family `F : ι → Finset E` if it is
the image of an injective function from some finite subset `I ⊆ ι` to `E` with
`f i ∈ F i` for every `i ∈ I`. -/
def IsPartialTransversal {E ι : Type*} [DecidableEq E]
    (F : ι → Finset E) (S : Finset E) : Prop :=
  ∃ (I : Finset ι) (f : I → E),
    Function.Injective f ∧ (∀ i : I, f i ∈ F i.1) ∧ I.attach.image f = S

/-- A subset `S` of `E` is a common partial transversal of two families `A` and `B` if it
is a partial transversal of both. -/
def IsCommonPartialTransversal {E ι₁ ι₂ : Type*} [DecidableEq E]
    (A : ι₁ → Finset E) (B : ι₂ → Finset E) (S : Finset E) : Prop :=
  IsPartialTransversal A S ∧ IsPartialTransversal B S

/-- A subset `S` of `E` is a union of `d` common partial transversals of `A` and `B`. -/
def IsUnionOfCommonPartialTransversals {E ι₁ ι₂ : Type*} [DecidableEq E]
    (d : ℕ) (A : ι₁ → Finset E) (B : ι₂ → Finset E) (S : Finset E) : Prop :=
  ∃ X : Fin d → Finset E,
    (∀ k : Fin d, IsCommonPartialTransversal A B (X k)) ∧
    Finset.univ.biUnion X = S

/-- The `d`-fold repetition of a family `F : ι → Finset E`, indexed by `ι × Fin d`. -/
def repeatFamily {E ι : Type*} (d : ℕ) (F : ι → Finset E) : ι × Fin d → Finset E :=
  fun p => F p.1

theorem main :
    ∀ {E : Type} [DecidableEq E] {d m n : ℕ}
      (A : Fin m → Finset E) (B : Fin n → Finset E) (S : Finset E),
      IsUnionOfCommonPartialTransversals d A B S ↔
        IsCommonPartialTransversal (repeatFamily d A) (repeatFamily d B) S := by
  sorry

end OMA.S_mo_336535
