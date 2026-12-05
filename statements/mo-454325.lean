import Mathlib

/-!
# G-topological spaces and locales

Source: https://mathoverflow.net/questions/454325 (asked 2023-09-10).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source, abridged):

> Definition: Let `X` be a set. A G-topology on `X` is given by certain distinguished subsets
> `U ⊂ X`, called admissible open subsets, as well as for each admissible open subset `U ⊂ X` a
> system of certain distinguished set-theoretic coverings `U = ⋃_{i ∈ I} U_i` by other
> admissible open subsets `U_i ⊂ X`, called admissible coverings, in such a way that the
> following axioms are satisfied:
> 1. The intersection `U ∩ V` of two admissible open subsets `U, V ⊂ X` is again admissible
>    open.
> 2. For each admissible open subset `U ⊂ X`, the trivial covering `{U}` of `U` is admissible.
> 3. If `U` is an admissible open subset of `X`, `{U_i}_{i ∈ I}` is an admissible covering of
>    `U` and for each `i ∈ I` the family `{V_ij}_{j ∈ J_i}` is an admissible covering of `U_i`,
>    then the family `{V_ij}_{i ∈ I, j ∈ J_i}` is an admissible covering of `U`.
> 4. If `U, V ⊂ X` are two admissible open subsets of `X` and `V ⊂ U`, and if `{U_i}_{i ∈ I}`
>    is an admissible covering of `U`, then the family `{V ∩ U_i}_{i ∈ I}` is an admissible
>    covering of `V`.
> [...] we must have `Sh(X) = Sh(X_loc)` for some (uniquely determined) locale `X_loc`. I also
> know that `X_loc` can be described as the locale of subobjects in the terminal object of
> `Sh(X)`. However I wonder: Questions: Can the locale `X_loc` be described more explicitly?
> Is it spacial? [...]
> For a concrete example, consider [...] `ℝ` [...] admissible open if it is a compact interval,
> and a covering [...] is admissible if `A` is finite. [...] `Sp(A)` [...] whose admissible
> open subsets are the affinoid domains and whose admissible coverings are the finite ones.

Model and reading choices (for the reviewer):
* `GTop X` records the admissible opens `adm` and the admissible coverings `cov U C`
  (read: `C` is an admissible covering of `U`). A covering is a *set* `C` of admissible opens with
  `U ∈ adm` and `⋃₀ C = U` (sets rather than indexed families; repetitions in a family do not
  matter for sheaves on a poset). The four axioms are exactly the asker's (1)-(4).
* Opens of `X_loc` (subterminal sheaves, as the MO answer explains) are *closed sieves*:
  sets `S` of admissible opens, downward closed inside `adm`, and containing `U` whenever an
  admissible covering of `U` lies in `S`. They are ordered by `⊆`.
* A *point* of `X_loc` (a completely prime filter of the frame of closed sieves) is encoded,
  as in the MO answer, by the set `F` of admissible opens whose generated closed sieve lies in
  the filter: `F ⊆ adm`, nonempty, upward closed in `adm`, closed under `∩`, and cover-prime
  (`U ∈ F` and `cov U C` give some `W ∈ C` with `W ∈ F`). The point lies in the open `S`
  iff `F` meets `S`.
* *Spatial* means points separate opens: for closed sieves `S ⊄ T` there is a point in `S` and
  not in `T`, i.e. `F` meets `S` and is disjoint from `T`.
* The claim formalized is the MO answer's: if every admissible covering is finite (as in both
  of the asker's examples: compact intervals, affinoid domains), then `X_loc` is spatial.
  The finite-covering hypothesis is taken from the answer; the general case is not claimed
  (the answer's measure-algebra example is not a genuine G-topology, since its coverings only
  cover up to null sets, so it is not modelled). The other sub-questions (a topology on the
  set `X`, the comparison map `β`, the sublocale picture) are not formalized.
* `X : Type` (universe 0) for simplicity.
-/

namespace OMA.S_mo_454325

/-- A G-topology on `X`: admissible opens `adm` and admissible coverings `cov U C`, satisfying
the asker's axioms (1)-(4). Coverings are sets of admissible opens whose union is `U`. -/
structure GTop (X : Type) where
  /-- The admissible open subsets. -/
  adm : Set (Set X)
  /-- `cov U C`: `C` is an admissible covering of `U`. -/
  cov : Set X → Set (Set X) → Prop
  /-- Only admissible opens are covered. -/
  cov_mem : ∀ U C, cov U C → U ∈ adm
  /-- The pieces of a covering are admissible opens. -/
  cov_sub : ∀ U C, cov U C → C ⊆ adm
  /-- A covering is a set-theoretic covering. -/
  cov_sUnion : ∀ U C, cov U C → ⋃₀ C = U
  /-- Axiom (1): admissible opens are closed under binary intersection. -/
  inter_mem : ∀ U V, U ∈ adm → V ∈ adm → U ∩ V ∈ adm
  /-- Axiom (2): the trivial covering is admissible. -/
  cov_refl : ∀ U, U ∈ adm → cov U {U}
  /-- Axiom (3): transitivity of coverings. -/
  cov_trans : ∀ U C (D : Set X → Set (Set X)),
    cov U C → (∀ W ∈ C, cov W (D W)) → cov U (⋃ W ∈ C, D W)
  /-- Axiom (4): restriction of a covering of `U` to an admissible `V ⊆ U`. -/
  cov_pullback : ∀ U V C, cov U C → V ∈ adm → V ⊆ U → cov V ((V ∩ ·) '' C)

variable {X : Type}

/-- A closed sieve (an open of `X_loc`, i.e. a subterminal sheaf): downward closed in `adm`
and closed under admissible coverings. -/
def GTop.IsClosedSieve (G : GTop X) (S : Set (Set X)) : Prop :=
  S ⊆ G.adm ∧ (∀ U ∈ S, ∀ W ∈ G.adm, W ⊆ U → W ∈ S) ∧
    (∀ U C, G.cov U C → C ⊆ S → U ∈ S)

/-- A point of `X_loc`: a nonempty, upward closed, `∩`-closed, cover-prime set of admissible
opens (equivalently, a completely prime filter of the frame of closed sieves). -/
def GTop.IsPoint (G : GTop X) (F : Set (Set X)) : Prop :=
  F ⊆ G.adm ∧ F.Nonempty ∧ (∀ U ∈ F, ∀ W ∈ G.adm, U ⊆ W → W ∈ F) ∧
    (∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F) ∧ (∀ U C, U ∈ F → G.cov U C → ∃ W ∈ C, W ∈ F)

/-- If all admissible coverings are finite, the locale `X_loc` is spatial: any two closed
sieves `S ⊄ T` are separated by a point lying in `S` and not in `T`. -/
theorem main : ∀ (X : Type) (G : GTop X), (∀ U C, G.cov U C → C.Finite) →
    ∀ S T : Set (Set X), G.IsClosedSieve S → G.IsClosedSieve T → ¬ S ⊆ T →
      ∃ F : Set (Set X), G.IsPoint F ∧ (S ∩ F).Nonempty ∧ Disjoint F T := by
  sorry

end OMA.S_mo_454325
