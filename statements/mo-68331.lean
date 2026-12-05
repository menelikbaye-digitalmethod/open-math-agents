import Mathlib

/-! # Info on Symplectic/Orthogonal groups of Gl(n,R); R a ring, not necessarily division ring.
Source: https://mathoverflow.net/questions/68331

We construct the preserving subgroup for arbitrary forms of any arity (hence
in particular quadratic and alternating bilinear forms). No commutativity or
nondegeneracy is needed. Right modules are covered by using the opposite ring.
We also give change of coordinates and the matrix realization over commutative rings.
-/
namespace OMA.S_mo_68331
universe u v w i z

def pullbackAction {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (I : Type i) (A : Type z) : MulAction (M ≃ₗ[R] M) ((I → M) → A) where
  smul g q := fun x => q (fun j => g.symm (x j))
  one_smul q := by rfl
  mul_smul g h q := by rfl

def isometries {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {I : Type i} {A : Type z} (q : (I → M) → A) : Subgroup (M ≃ₗ[R] M) :=
  letI := pullbackAction (R := R) (M := M) I A
  MulAction.stabilizer _ q

def transport {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N] {I : Type i} {A : Type z}
    (e : M ≃ₗ[R] N) (q : (I → M) → A) : (I → N) → A :=
  fun x => q (fun j => e.symm (x j))

def conjugate {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (M ≃ₗ[R] M) ≃* (N ≃ₗ[R] N) where
  toFun g := (e.symm.trans g).trans e
  invFun h := (e.trans h).trans e.symm
  left_inv g := by ext x; simp
  right_inv h := by ext x; simp
  map_mul' g h := by ext x; simp

theorem main :
    (∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
      {N : Type w} [AddCommGroup N] [Module R N] {I : Type i} {A : Type z}
      (q : (I → M) → A),
      (∀ g : M ≃ₗ[R] M, g ∈ isometries q ↔ ∀ x, q (fun j => g (x j)) = q x) ∧
      (∀ e : M ≃ₗ[R] N, (isometries q).map (conjugate e).toMonoidHom =
        isometries (transport e q))) ∧
    (∀ {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]
      {I : Type i} {A : Type z} (q : (I → (n → R)) → A),
      ∃ H : Subgroup (Matrix.GeneralLinearGroup n R),
        (∀ g : Matrix.GeneralLinearGroup n R,
          g ∈ H ↔ ∀ x, q (fun j => (↑g : Matrix n n R).mulVec (x j)) = q x) ∧
        Nonempty (H ≃* isometries (R := R) q)) := by sorry
end OMA.S_mo_68331
