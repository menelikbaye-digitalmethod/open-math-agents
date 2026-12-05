import Mathlib

/-!
# Circular orders from linear orders, and linear orders from cuts of a circular order

Source: https://arxiv.org/abs/2410.17905 (Michael Megrelishvili, Key subgroups in the Polish
group of all automorphisms of the rational circle; Definition 2.8 and Remark 2.9, quoting Čech)

> (Definition 2.8) Let $X$ be a set. A ternary relation $R \subset X^3$ on $X$ is said to be a
> circular (or, sometimes, cyclic) order if the following four conditions are satisfied. ...
> Cyclicity: $[a,b,c] \Rightarrow [b,c,a]$; Asymmetry: $[a,b,c] \Rightarrow (b, a, c) \notin R$;
> Transitivity: $[a,b,c]$ and $[a,c,d]$ $\Rightarrow [a,b,d]$; Totality: if $a, b, c \in X$ are
> distinct, then $[a, b, c]$ or $[a, c, b]$.

> (Remark 2.9) (1) Every linear order $\leq$ on $X$ defines a standard circular order $R_{\leq}$
> on $X$ as follows: $[x,y,z]$ iff one of the following conditions is satisfied:
> $x < y < z, \ y < z < x, \ z < x < y.$
> (2) (cuts) Let $(X,R)$ be a c-ordered set and let $z\in X$. Define a linear order $<_{z}$ on $X$
> by declaring $z<_{z}x$ for every $x\neq z$, and, for distinct $a,b\in X\setminus\{z\}$,
> $a<_{z}b \Longleftrightarrow [z,a,b]$. Then $z$ is the least element of $(X,<_{z})$, and the
> circular order induced by $<_{z}$ is the original circular order $R$. Moreover, whenever
> $z\notin (c,d)_R$, the linear interval $(c,d)_{<_{z}}$ coincides with the circular interval
> $(c,d)_R$.

What is stated: (1) for every linear order on a type `X`, the relation
`x < y < z ∨ y < z < x ∨ z < x < y` satisfies the four axioms of Definition 2.8;
(2) for every circular order `R` on `X` and every `z : X`, the relation `<_z` is a strict linear
order (irreflexive, transitive, trichotomous), `z` is its least element, the circular order it
induces (by the recipe of (1)) is `R`, and the "moreover" clause: if `z ∉ (c,d)_R`, i.e.
`¬ [c,z,d]`, then `{x | c <_z x <_z d} = {x | [c,x,d]}`. The "moreover" clause is stated under
the extra hypothesis `d ≠ z`, which is needed: for `d = z` the linear interval `(c,z)_{<_z}` is
empty (nothing lies below `z`), while `(c,z)_R` is in general nonempty (e.g. on `ℚ/ℤ` with
`z = 0`, `c = 1/2`, the point `3/4` lies in `(c,z)_R`), and `z ∉ (c,z)_R` always holds.

Conventions: a ternary relation is `R : X → X → X → Prop` with `[a,b,c]` written `R a b c`;
`IsCircularOrder R` is the conjunction of the four axioms of Definition 2.8 exactly as quoted;
`circOfLt lt x y z` is the circular relation induced by a strict order `lt` as in (1);
`cutLt R z a b` is `a <_z b` as in (2): `a = z ∧ b ≠ z`, or `a, b ≠ z` and `[z,a,b]`
(the case `a = b ≠ z` is excluded automatically, since `[z,a,a]` is impossible by asymmetry);
the circular interval `(a,b)_R` is `{x | R a x b}` as in the paper.
-/

namespace OMA.S_arxiv_2410_17905

/-- Čech's four axioms of a circular order (Definition 2.8): cyclicity, asymmetry, transitivity,
totality. -/
def IsCircularOrder {X : Type*} (R : X → X → X → Prop) : Prop :=
  (∀ a b c, R a b c → R b c a) ∧
  (∀ a b c, R a b c → ¬ R b a c) ∧
  (∀ a b c d, R a b c → R a c d → R a b d) ∧
  (∀ a b c, a ≠ b → b ≠ c → a ≠ c → R a b c ∨ R a c b)

/-- The circular relation induced by a strict order `lt`:
`[x,y,z]` iff `x < y < z` or `y < z < x` or `z < x < y` (Remark 2.9 (1)). -/
def circOfLt {X : Type*} (lt : X → X → Prop) (x y z : X) : Prop :=
  (lt x y ∧ lt y z) ∨ (lt y z ∧ lt z x) ∨ (lt z x ∧ lt x y)

/-- The cut order `a <_z b` of Remark 2.9 (2): `z <_z x` for every `x ≠ z`, and for
`a, b ≠ z`, `a <_z b ↔ [z,a,b]`. -/
def cutLt {X : Type*} (R : X → X → X → Prop) (z a b : X) : Prop :=
  (a = z ∧ b ≠ z) ∨ (a ≠ z ∧ b ≠ z ∧ R z a b)

theorem main :
    (∀ (X : Type*) [LinearOrder X], IsCircularOrder (circOfLt (fun x y : X => x < y))) ∧
    (∀ (X : Type*) (R : X → X → X → Prop), IsCircularOrder R → ∀ z : X,
      ((∀ a, ¬ cutLt R z a a) ∧
        (∀ a b c, cutLt R z a b → cutLt R z b c → cutLt R z a c) ∧
        (∀ a b, cutLt R z a b ∨ a = b ∨ cutLt R z b a)) ∧
      (∀ x, x ≠ z → cutLt R z z x) ∧
      (∀ x y w, circOfLt (cutLt R z) x y w ↔ R x y w) ∧
      (∀ c d, d ≠ z → ¬ R c z d → ∀ x, (cutLt R z c x ∧ cutLt R z x d ↔ R c x d))) := by
  sorry

end OMA.S_arxiv_2410_17905
