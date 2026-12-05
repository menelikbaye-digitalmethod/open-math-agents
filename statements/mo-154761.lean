import Mathlib

/-!
# Must irreducible coprime representations over a finite field be absolutely irreducible?

Source: https://mathoverflow.net/questions/154761
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Let `𝔽` be a finite field.
> Given a set of `k` invertible matrices `g_1,…,g_k ∈ GL_n(𝔽)`, let
> `G = ⟨g_1,…,g_k⟩ ≤ GL_n(𝔽)` be the group they generate,
> and assume that the characteristic of `𝔽` does not divide `|G|`.
> Let `span G ⊆ M_n(𝔽)` be the vector space spanned by linear combinations of the elements of
> `G` [...]
>
> (1) Find a basis (i.e., a conjugating matrix) such that the group decomposes into a direct sum
> of irreducible representations (irreps).
>
> (2) If the irreps are absolutely irreducible, we can take the standard basis for each, and we
> are done.
>
> [...]
>
> Is (2) correct in general? That is, in the above setting, must irreps be *absolutely*
> irreducible?

What is formalized: the mathematical question in part (2), "must irreps be absolutely
irreducible?", for a (finite) subgroup `G` of `GL_n(F)` acting on `F^n`. The algorithmic
questions (running times) are not formalized.

Reading choices (for the reviewer):

* `F` is an arbitrary finite field (`Fintype F`, `Field F`), `n` arbitrary, and `G` an arbitrary
  subgroup of `GL (Fin n) F` (automatically finite since `F` is finite; generation by
  `g_1,…,g_k` is no restriction). The coprimality hypothesis is kept literally:
  `¬ ringChar F ∣ Nat.card G`.
* "irrep" means the natural representation `F^n` of `G` is irreducible over `F` itself:
  `n ≠ 0`, and every `F`-submodule `W` of `Fin n → F` with `g *ᵥ v ∈ W` for all `g ∈ G`,
  `v ∈ W` is `⊥` or `⊤`.
* "absolutely irreducible" is taken literally: for every field extension `K` of `F`
  (any `K : Type` with `[Field K] [Algebra F K]`), every `K`-submodule of `Fin n → K` invariant
  under the matrices `g.map (algebraMap F K)`, `g ∈ G`, is `⊥` or `⊤` (and `n ≠ 0`).
* The asker's step (2) would use absolute irreducibility to conclude, via Burnside, that `span G`
  is all of `M_n(F)`. That consequence is not part of `main`: `main` states exactly the question
  asked, "must irreps be absolutely irreducible?", for coprime `G` over a finite field. A positive
  answer is `main`, and a negative answer is `¬ main`.
-/

namespace OMA.S_mo_154761

open Matrix

/-- `G ≤ GL_n(F)` acts irreducibly on `F^n` (over `F` itself). -/
def IsIrreducible {F : Type} [Field F] {n : ℕ} (G : Subgroup (GL (Fin n) F)) : Prop :=
  n ≠ 0 ∧ ∀ W : Submodule F (Fin n → F),
    (∀ g ∈ G, ∀ v ∈ W, (g : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- `G ≤ GL_n(F)` acts absolutely irreducibly: irreducibly on `K^n` for every field extension
`K` of `F`. -/
def IsAbsIrreducible {F : Type} [Field F] {n : ℕ} (G : Subgroup (GL (Fin n) F)) : Prop :=
  n ≠ 0 ∧ ∀ (K : Type) [Field K] [Algebra F K], ∀ W : Submodule K (Fin n → K),
    (∀ g ∈ G, ∀ v ∈ W, ((g : Matrix (Fin n) (Fin n) F).map (algebraMap F K)) *ᵥ v ∈ W) →
      W = ⊥ ∨ W = ⊤

/-- Part (2) of the question, positive reading: over a finite field, if the characteristic does
not divide `|G|`, every irreducible `G ≤ GL_n(F)` is absolutely irreducible. -/
theorem main :
    ∀ (F : Type) [Fintype F] [Field F] (n : ℕ) (G : Subgroup (GL (Fin n) F)),
      ¬ ringChar F ∣ Nat.card G → IsIrreducible G → IsAbsIrreducible G := by
  sorry

end OMA.S_mo_154761
