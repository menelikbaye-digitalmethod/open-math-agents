import Mathlib

/-!
# Endomorphism operads of functors: reconstruction of a set operad

Source: https://arxiv.org/abs/1906.09006
(G. C. Drummond-Cole, J. Hirsh and D. Lejay, Endomorphism operads of functors, 2019).

From the abstract: We ask whether the endomorphism operad of the forgetful functor from
algebras over an operad to the ground category recovers that operad.

Section 4 (Reconstruction of operads) makes the question precise. For an operad `P` in the
ground category, the endomorphism operad of the forgetful functor `U_P` from `P`-algebras to
the ground category has arity `n` component `E(U_P)(n) = Nat(U_P^n, U_P)`, the natural
transformations from the `n`-th monoidal power of `U_P` to `U_P` (Definition 1.1), and the
question is whether the unit `P → E(U_P)` of the adjunction between algebras and endomorphism
operads is an isomorphism. The paper reports that the answer depends on the ground category:
positive for vector spaces over an infinite field (Theorem 4.3), negative for sets and for
vector spaces over finite fields (Section 4, Central operads and failures of reconstruction).

Here the ground category is the category of sets (Lean `Type` with the cartesian monoidal
structure), one of the ground categories the paper treats, and `main` states that
reconstruction holds for every operad in sets: for every set operad `P` and every `n`, the
unit map `P(n) → E(U_P)(n)` is a bijection. (A map of operads in sets is an isomorphism
exactly when it is bijective in every arity.)

Conventions.
* `Operad`: a symmetric operad in sets in the sense of May, with `P(0)` allowed. `ops n` is
  the set of `n`-ary operations, `unit : ops 1` is the identity operation, and `comp c d` is
  the composite `γ(c; d 0, ..., d (k-1))`, whose inputs are numbered block by block through
  `finSigmaFinEquiv`. The symmetric group actions are given as relabelling of the inputs along
  bijections `Fin m ≃ Fin n`; such a bijection exists only when `m = n`, so this is the same
  data as an action of `Equiv.Perm (Fin n)` on each `ops n`. The laws are: relabelling is
  functorial (`relabel_refl`, `relabel_trans`); composition is equivariant (`comp_relabel`,
  along a bijection of the outer inputs together with bijections of the inputs of each inner
  operation, which combines May's two equivariance laws); the left and right unit laws; and
  associativity. Each law holds after the canonical identification of the two sets of inputs
  (`blockEquiv`, `leftUnitEquiv`, `rightUnitEquiv`, `assocEquiv`).
* `OpAlgebra P`: a set `X` (a type in `Type`) with an action `act c : (Fin n → X) → X` of each
  `c : P.ops n`, compatible with the unit, composition and relabelling; that is, a map of
  operads from `P` to the endomorphism operad `n ↦ ((Fin n → X) → X)` of the set `X`.
* `OpAlgHom A B`: a map of underlying sets that commutes with every operation.
* The forgetful functor sends an algebra to its underlying set. In sets the monoidal product
  is the cartesian product, so the `n`-th power of the forgetful functor sends `A` to
  `Fin n → A`, and an element of `E(U_P)(n)` is a family of maps `(Fin n → A) → A`, one for
  each `P`-algebra `A`, natural with respect to all algebra morphisms (`EndOp P n`). Algebras
  range over all carriers in `Type`; this is how the size issues mentioned in Section 1 are
  handled here.
* `unitMap P n` sends `c : P.ops n` to the natural transformation `(A, x) ↦ A.act c x`, the
  arity `n` component of the unit of the adjunction.
-/

namespace OMA.S_arxiv_1906_09006

/-- Relabelling of the inputs of a composite: a bijection of the outer inputs together with
bijections of the inputs of each inner operation. -/
def blockEquiv {k k' : ℕ} {j : Fin k → ℕ} {j' : Fin k' → ℕ} (e : Fin k ≃ Fin k')
    (ε : ∀ i, Fin (j i) ≃ Fin (j' (e i))) : Fin (∑ i, j i) ≃ Fin (∑ i, j' i) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr e ε).trans finSigmaFinEquiv)

/-- The canonical identification of the inputs of `γ(1; c)` with those of `c`. -/
def leftUnitEquiv (n : ℕ) : Fin (∑ _ : Fin 1, n) ≃ Fin n :=
  finSigmaFinEquiv.symm.trans (Equiv.uniqueSigma (fun _ : Fin 1 => Fin n))

/-- The canonical identification of the inputs of `γ(c; 1, ..., 1)` with those of `c`. -/
def rightUnitEquiv (k : ℕ) : Fin (∑ _ : Fin k, 1) ≃ Fin k :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaUnique (Fin k) (fun _ => Fin 1))

/-- The canonical identification of the inputs of the two sides of associativity. -/
def assocEquiv {k : ℕ} (j : Fin k → ℕ) (l : Fin (∑ i, j i) → ℕ) :
    Fin (∑ m, l m) ≃ Fin (∑ i, ∑ t : Fin (j i), l (finSigmaFinEquiv ⟨i, t⟩)) :=
  finSigmaFinEquiv.symm.trans <|
    ((Equiv.sigmaCongrLeft (β := fun m => Fin (l m)) finSigmaFinEquiv).symm.trans <|
      (Equiv.sigmaAssoc (fun i t => Fin (l (finSigmaFinEquiv ⟨i, t⟩)))).trans <|
        (Equiv.sigmaCongrRight (fun _ => finSigmaFinEquiv)).trans finSigmaFinEquiv)

/-- A symmetric operad in sets. -/
structure Operad where
  ops : ℕ → Type
  unit : ops 1
  comp : {k : ℕ} → {j : Fin k → ℕ} → ops k → ((i : Fin k) → ops (j i)) → ops (∑ i, j i)
  relabel : {m n : ℕ} → (Fin m ≃ Fin n) → ops m → ops n
  relabel_refl : ∀ {n : ℕ} (c : ops n), relabel (Equiv.refl (Fin n)) c = c
  relabel_trans : ∀ {m n p : ℕ} (e : Fin m ≃ Fin n) (f : Fin n ≃ Fin p) (c : ops m),
    relabel (e.trans f) c = relabel f (relabel e c)
  comp_relabel : ∀ {k k' : ℕ} {j : Fin k → ℕ} {j' : Fin k' → ℕ} (e : Fin k ≃ Fin k')
    (ε : ∀ i, Fin (j i) ≃ Fin (j' (e i))) (c : ops k) (d : (i : Fin k) → ops (j i))
    (d' : (i : Fin k') → ops (j' i)), (∀ i, d' (e i) = relabel (ε i) (d i)) →
    comp (relabel e c) d' = relabel (blockEquiv e ε) (comp c d)
  unit_comp : ∀ {n : ℕ} (c : ops n),
    relabel (leftUnitEquiv n) (comp (j := fun _ => n) unit (fun _ => c)) = c
  comp_unit : ∀ {k : ℕ} (c : ops k),
    relabel (rightUnitEquiv k) (comp (j := fun _ => 1) c (fun _ => unit)) = c
  assoc : ∀ {k : ℕ} {j : Fin k → ℕ} {l : Fin (∑ i, j i) → ℕ} (c : ops k)
    (d : (i : Fin k) → ops (j i)) (e : (m : Fin (∑ i, j i)) → ops (l m)),
    relabel (assocEquiv j l) (comp (comp c d) e) =
      comp c (fun i => comp (d i) (fun t => e (finSigmaFinEquiv ⟨i, t⟩)))

/-- An algebra over a set operad. -/
structure OpAlgebra (P : Operad) where
  carrier : Type
  act : {n : ℕ} → P.ops n → (Fin n → carrier) → carrier
  act_unit : ∀ x : Fin 1 → carrier, act P.unit x = x 0
  act_comp : ∀ {k : ℕ} {j : Fin k → ℕ} (c : P.ops k) (d : (i : Fin k) → P.ops (j i))
    (x : Fin (∑ i, j i) → carrier),
    act (P.comp c d) x = act c (fun i => act (d i) (fun t => x (finSigmaFinEquiv ⟨i, t⟩)))
  act_relabel : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (c : P.ops m) (x : Fin n → carrier),
    act (P.relabel e c) x = act c (x ∘ e)

/-- A morphism of algebras over a set operad. -/
structure OpAlgHom {P : Operad} (A B : OpAlgebra P) where
  toFun : A.carrier → B.carrier
  map_act : ∀ {n : ℕ} (c : P.ops n) (x : Fin n → A.carrier),
    toFun (A.act c x) = B.act c (toFun ∘ x)

/-- Arity `n` of the endomorphism operad of the forgetful functor: natural transformations
from the `n`-th power of the forgetful functor to the forgetful functor. -/
structure EndOp (P : Operad) (n : ℕ) where
  app : (A : OpAlgebra P) → (Fin n → A.carrier) → A.carrier
  naturality : ∀ (A B : OpAlgebra P) (f : OpAlgHom A B) (x : Fin n → A.carrier),
    f.toFun (app A x) = app B (f.toFun ∘ x)

/-- Arity `n` of the unit from the operad to the endomorphism operad of its forgetful
functor. -/
def unitMap (P : Operad) (n : ℕ) (c : P.ops n) : EndOp P n where
  app A x := A.act c x
  naturality _ _ f x := f.map_act c x

theorem main : ∀ (P : Operad) (n : ℕ), Function.Bijective (unitMap P n) := by
  sorry

end OMA.S_arxiv_1906_09006
