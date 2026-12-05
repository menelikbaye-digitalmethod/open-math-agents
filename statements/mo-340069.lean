import Mathlib

/-!
# Mackey theory application - semidirect product abelian-by-finite

Source: https://mathoverflow.net/questions/340069
Credit: @xor2k

The question (MathOverflow 340069) reads:
  In order to advance my research I'm supposed to understand this fact:
  Let $A$ be an abelian group and $S$ a finite group acting on $A$.
  This defines the semi-direct product $A\rtimes S$:
  Let $\chi$ be a character of $A$.
  Define $S_\chi = \{s\in S \mid s\chi = \chi\}$
  (Recall: $s\chi = \chi \iff \forall a\in A, \chi(sas^{-1}) = \chi(a)$ ).
  Note this defines a subgroup of $A \rtimes S> A \rtimes S_\chi$
  We can extend each representation of $A$ to a representation of $A \rtimes S_\chi$ by:
  $\chi: A \rightarrow \mathbb{C}, \chi(as) := \chi(a)$.
  Let $(\sigma,V) \in Irr (S_\chi)$. Note $\chi \otimes \sigma $ is a representation of
  $A \rtimes S_\chi$. Then:
  - $Ind_{A \rtimes S_\chi}^{A \rtimes S} \chi \otimes \sigma$ is irreducible
  - For any irreducible representation of $A \rtimes S$, there are $\chi \in Irr(A)$ and
    $\sigma \in Irr(S_{\chi})$ s.t. the representation is:
    $Ind_{A \rtimes S_\chi}^{A \rtimes S} \chi \otimes \sigma$
  If I understand correctly the proof of this statement should be straight forward from Mackey
  theory, but I can't see the picture.

What is stated: the fact itself, both bullets, as one conjunction (the post presents the two
bullets as one fact whose proof the asker cannot see). The side remark of the asker, whether the
name Mackey theory is the right name for this fact, is a matter of terminology and is not stated.
The page had no answers in the public data dump of April 2024; later answers and edits were not
seen. For finite `A` the fact is Proposition 25 in section 8.2 of Serre, Linear Representations of
Finite Groups.

Setting and reading choices:
* `A` is an arbitrary abelian group, exactly as the post says (it is NOT assumed finite), `S` is
  a finite group, the action is `φ : S →* MulAut A`, and the semidirect product is Mathlib's
  `A ⋊[φ] S` with `(a, s) * (b, t) = (a * φ s b, s * t)`. So `A` is the normal subgroup of the
  pairs `(a, 1)`, `S` is the subgroup of the pairs `(1, s)`, and `s a s⁻¹ = φ s a`.
* All representations are over the complex numbers (the post writes `χ : A → ℂ`).
* A character of `A` is a monoid homomorphism `χ : A →* ℂ`. Its values are automatically
  nonzero, so this is the same as a homomorphism to the units of `ℂ`, that is a one-dimensional
  complex representation of `A`; these are the elements of `Irr(A)` of the second bullet (every
  finite-dimensional irreducible complex representation of an abelian group is of this kind).
* `stab φ χ` is `S_χ`, with the condition of the post, `χ (s a s⁻¹) = χ a` for all `a`.
* `bigStab φ χ` is the subgroup `A ⋊ S_χ` of `A ⋊[φ] S`: the pairs `(a, s)` with `s` in `S_χ`.
* `chiTensor φ χ σ` is `χ ⊗ σ`, realised on the space `V` of `σ` (the tensor product of `V`
  with the one-dimensional space of `χ` is identified with `V`): the pair `(a, s)` acts as
  `χ a • σ s`. This is the product of the extension `χ (a s) := χ a` of the post with `σ` pulled
  back along the projection `(a, s) ↦ s`.
* `Ind` is Mathlib's `Representation.ind` along the inclusion of the subgroup `A ⋊ S_χ`, that
  is the coinvariants of `ℂ[A ⋊ S] ⊗ V` under `A ⋊ S_χ`, the usual induced representation
  `ℂ[A ⋊ S] ⊗_{ℂ[A ⋊ S_χ]} V`.
* Irreducible is Mathlib's `Representation.IsIrreducible`: the space is nonzero and the only
  subrepresentations are zero and the whole space. In the first bullet no finiteness of the
  dimension of `σ` is assumed (for the finite group `S_χ` it is automatic).
* Second bullet: the given irreducible representation `ρ` of `A ⋊ S` is assumed to be
  finite-dimensional. For finite `A` this is no restriction: then `A ⋊ S` is finite and every
  irreducible representation is spanned by the finitely many translates of one vector, so the
  statement contains the textbook theorem. For infinite `A` the hypothesis cannot be dropped:
  the multiplicative group `A` of the field `ℂ(t)`, with `S` trivial, acts irreducibly on `ℂ(t)`
  by multiplication, and this representation is infinite-dimensional, while every induced
  representation in the statement is then one-dimensional. The post writes `Irr`, which is read
  as the finite-dimensional irreducible representations; this hypothesis is the only thing added
  to the words of the post.
* The words `the representation is Ind ...` are read as: it is isomorphic to it, that is there
  is a linear equivalence commuting with the group actions (Mathlib's `Representation.Equiv`).
* Universe levels: `A`, `S` and the representation spaces live in arbitrary universes; in the
  second bullet the space of `σ` is found in the universe of the given representation.
-/

universe u v w

namespace OMA.S_mo_340069

/-- The stabilizer `S_χ` of the character `χ` of `A`: all `s` with `χ (s a s⁻¹) = χ a` for all
`a`; in `A ⋊[φ] S` the conjugate `s a s⁻¹` is `φ s a`. -/
def stab {A : Type u} {S : Type v} [CommGroup A] [Group S] (φ : S →* MulAut A) (χ : A →* ℂ) :
    Subgroup S where
  carrier := {s | ∀ a : A, χ (φ s a) = χ a}
  one_mem' := fun a => by simp
  mul_mem' := fun {s t} hs ht a => by
    rw [map_mul, MulAut.mul_apply, hs, ht]
  inv_mem' := fun {s} hs a => by
    rw [← hs (φ s⁻¹ a), ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

/-- The subgroup `A ⋊ S_χ` of `A ⋊[φ] S`: all `(a, s)` with `s` in `S_χ`. -/
def bigStab {A : Type u} {S : Type v} [CommGroup A] [Group S] (φ : S →* MulAut A) (χ : A →* ℂ) :
    Subgroup (A ⋊[φ] S) :=
  (stab φ χ).comap SemidirectProduct.rightHom

/-- The representation `χ ⊗ σ` of `A ⋊ S_χ` on the space `V` of `σ`: the element `(a, s)` acts
as `χ a • σ s`. -/
def chiTensor {A : Type u} {S : Type v} [CommGroup A] [Group S] (φ : S →* MulAut A) (χ : A →* ℂ)
    {V : Type w} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (stab φ χ) V) :
    Representation ℂ (bigStab φ χ) V where
  toFun h := χ h.1.left • σ ⟨h.1.right, h.2⟩
  map_one' := by
    have h1 : (⟨(1 : bigStab φ χ).1.right, (1 : bigStab φ χ).2⟩ : stab φ χ) = 1 := rfl
    rw [h1]
    simp
  map_mul' := fun h h' => by
    have h1 : (⟨(h * h').1.right, (h * h').2⟩ : stab φ χ) =
        ⟨h.1.right, h.2⟩ * ⟨h'.1.right, h'.2⟩ := rfl
    have h2 : χ (h * h').1.left = χ h.1.left * χ h'.1.left := by
      have h3 : (h * h').1.left = h.1.left * φ h.1.right h'.1.left := rfl
      have h4 : χ (φ h.1.right h'.1.left) = χ h'.1.left := h.2 h'.1.left
      rw [h3, map_mul, h4]
    rw [h1, h2, map_mul, smul_mul_smul_comm]

/-- The fact of the post. Let `A` be an abelian group and `S` a finite group acting on `A`.
(1) For every character `χ` of `A` and every irreducible representation `σ` of `S_χ`, the
representation of `A ⋊ S` induced from the representation `χ ⊗ σ` of `A ⋊ S_χ` is irreducible.
(2) Every irreducible (finite-dimensional) representation of `A ⋊ S` is isomorphic to such an
induced representation, for some character `χ` of `A` and some irreducible `σ` of `S_χ`. -/
theorem main :
    ∀ (A : Type u) (S : Type v) [CommGroup A] [Group S] [Finite S] (φ : S →* MulAut A),
      (∀ (χ : A →* ℂ) (V : Type w) [AddCommGroup V] [Module ℂ V]
          (σ : Representation ℂ (stab φ χ) V), σ.IsIrreducible →
          (Representation.ind (bigStab φ χ).subtype (chiTensor φ χ σ)).IsIrreducible) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
          (ρ : Representation ℂ (A ⋊[φ] S) W), ρ.IsIrreducible →
          ∃ (χ : A →* ℂ) (V : Type w) (_ : AddCommGroup V) (_ : Module ℂ V)
            (σ : Representation ℂ (stab φ χ) V), σ.IsIrreducible ∧
            Nonempty (ρ.Equiv
              (Representation.ind (bigStab φ χ).subtype (chiTensor φ χ σ)))) := by
  sorry

end OMA.S_mo_340069
