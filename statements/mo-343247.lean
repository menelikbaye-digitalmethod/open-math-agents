import Mathlib

/-!
# Kazhdan-Lusztig polynomials and the defect of a Bruhat interval

Source: https://mathoverflow.net/questions/343247
Credit: @xor2k

The question (MathOverflow 343247) sets up, in its own words:
  Let $(W,S)$ be a Coxeter system with length function $\ell$ and $T=\bigcup_{w\in W}wSw^{-1}$.
  Set $N(u,v):=\{t\in T: u< tu \le v\}$, $\overline{\ell}(u,v):=|N(u,v)|$,
  $\ell(u,v):=\ell(v)-\ell(u)$ and $df(u,v):=\overline{\ell}(u,v)-\ell(u,v)$.
  Following [1], we call $df(u,v)$ the defect of the interval $[u,v]$.
  [...] Let $x,w\in W$ and $x\le w$. [...]
  Conjecture 1: $df(x,w)=0$ $\iff$ $df(y,w)=0$ for all $y\in [x,w]$.
  [...]
  Conjecture 2: $df(x,w)\ge df(y,w)$ for all $y\in [x,w]$.
  Clearly, conjecture 2 is true would imply conjecture 1 is true.
  [...] How to prove/disprove Conjectures 1 and 2?

What is stated: Conjecture 1, for every Coxeter system. Of the two conjectures it is the weaker one
(the asker notes that Conjecture 2 implies it, using the fact `df ≥ 0` quoted in the question), so a
disproof of `main` refutes both conjectures. Moreover the direction 'if `df(y,w) = 0` for all
`y ∈ [x,w]` then `df(x,w) = 0`' of Conjecture 1 is trivial (take `y = x`), so `main` can only fail
through elements `x ≤ y ≤ w` with `df(x,w) = 0` and `df(y,w) ≠ 0`, and by `df ≥ 0` these violate
Conjecture 2 as well. Conjecture 2 is not stated separately.
The remaining text of the question (known equivalences for Kazhdan-Lusztig polynomials, and a proof
of Conjecture 1 for Weyl groups of type A through Schubert varieties) is background, not a target.

Reading choices.
* The conjectures are posed for an arbitrary Coxeter system `(W,S)`; the only restriction the question
  mentions is the case 'Weyl group of type A', for which the asker proves Conjecture 1. Here a Coxeter
  system is a Mathlib `CoxeterSystem M W` over a finite index type `B` (finite rank, as usual); the entry
  `M i j = 0` of a `CoxeterMatrix` encodes `m_ij = ∞`.
* `T` is `CoxeterSystem.IsReflection` (`t = w * s_i * w⁻¹`) and `ℓ` is `CoxeterSystem.length`.
* The question does not define `≤`; it is the Bruhat order (title, and 'the interval `[u,v]`'), here
  the reflexive transitive closure of `u → t * u` for reflections `t` with `ℓ(u) < ℓ(t * u)`. Reflections
  are closed under conjugation, so multiplying by reflections on the right gives the same order.
* `u < t u` is `u ≤ t u` and `u ≠ t u`; `[x,w] = {y : x ≤ y ≤ w}`.
* `|N(u,v)|` is `Set.ncard` (the set is always finite, since Bruhat intervals are finite); the defect is
  computed in `ℤ`, so that no subtraction is truncated.
* The hypothesis `x ≤ w` is taken from the sentence 'Let $x,w\in W$ and $x\le w$' that precedes the
  conjecture (without it the interval `[x,w]` is empty).
-/

namespace OMA.S_mo_343247

/-- The Bruhat order of a Coxeter system: the reflexive transitive closure of the relation `u → t * u`,
where `t` is a reflection and `ℓ(u) < ℓ(t * u)`. -/
def le {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : W → W → Prop :=
  Relation.ReflTransGen fun u v => ∃ t, cs.IsReflection t ∧ v = t * u ∧ cs.length u < cs.length v

/-- `N(u,v) = {t ∈ T : u < t u ≤ v}`. -/
def N {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u v : W) : Set W :=
  {t | cs.IsReflection t ∧ le cs u (t * u) ∧ u ≠ t * u ∧ le cs (t * u) v}

/-- The defect `df(u,v) = |N(u,v)| - (ℓ(v) - ℓ(u))` of the interval `[u,v]`. -/
noncomputable def df {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (u v : W) : ℤ :=
  ((N cs u v).ncard : ℤ) - ((cs.length v : ℤ) - (cs.length u : ℤ))

/-- Conjecture 1: for `x ≤ w`, `df(x,w) = 0` if and only if `df(y,w) = 0` for all `y ∈ [x,w]`. -/
theorem main : ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (W : Type) [Group W]
    (cs : CoxeterSystem M W) (x w : W), le cs x w →
    (df cs x w = 0 ↔ ∀ y : W, le cs x y → le cs y w → df cs y w = 0) := by
  sorry

end OMA.S_mo_343247
