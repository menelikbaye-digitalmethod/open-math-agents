import Mathlib
/-! # When does HSP reduce to SPH?
Source: https://mathoverflow.net/questions/442608

An identity-witness characterization, not quantifying over generating classes:
each distinct pair in an algebra of the variety has a single non-law such that
every algebra of the variety refuting that law has a quotient detecting the pair.
Algebras are nonempty, with arbitrary finitary operations. Equational generation
is used for HSP generation (Birkhoff's theorem). SPH is expressed as an injective
homomorphism into a product of surjective homomorphic images, in coordinates.
-/
namespace OMA.S_mo_442608
universe u v
structure Alg (F : ℕ → Type v) where
  carrier : Type u
  inhabited' : Nonempty carrier
  op : ∀ {n}, F n → (Fin n → carrier) → carrier
inductive Term (F : ℕ → Type v) : Type v where
  | var (i : ℕ)
  | app {n : ℕ} (f : F n) (args : Fin n → Term F)
variable {F : ℕ → Type v}
def eval (A : Alg.{u,v} F) (x : ℕ → A.carrier) : Term F → A.carrier
  | .var i => x i
  | .app f ts => A.op f (fun i => eval A x (ts i))
abbrev Identity (F : ℕ → Type v) := Term F × Term F
def Holds (A : Alg F) (e : Identity F) := ∀ x, eval A x e.1 = eval A x e.2
structure Hom (A B : Alg F) where
  fn : A.carrier → B.carrier
  map_op : ∀ {n} (f : F n) (xs : Fin n → A.carrier), fn (A.op f xs) = B.op f (fn ∘ xs)
def Generates (K V : Set (Alg.{u,v} F)) := K ⊆ V ∧ ∀ e : Identity F, (∀ B ∈ K, Holds B e) → ∀ A ∈ V, Holds A e
def InSPH (K : Set (Alg.{u,v} F)) (A : Alg F) :=
  ∃ (I : Type u) (B Q : I → Alg.{u,v} F) (_ : ∀ i, B i ∈ K)
    (q : ∀ i, Hom (B i) (Q i)) (_ : ∀ i, Function.Surjective (q i).fn)
    (h : ∀ i, Hom A (Q i)), Function.Injective (fun a i => (h i).fn a)
def Detects (A B : Alg.{u,v} F) (a b : A.carrier) :=
  ∃ (Q : Alg.{u,v} F) (q : Hom B Q), Function.Surjective q.fn ∧ ∃ h : Hom A Q, h.fn a ≠ h.fn b
theorem main : ∀ (F : ℕ → Type v) (laws : Set (Identity F)),
    let V : Set (Alg.{u,v} F) := {A | ∀ e ∈ laws, Holds A e}
    (∀ K, Generates K V → ∀ A ∈ V, InSPH K A) ↔
    ∀ A ∈ V, ∀ a b : A.carrier, a ≠ b → ∃ e : Identity F,
      (∃ C ∈ V, ¬ Holds C e) ∧ ∀ B ∈ V, ¬ Holds B e → Detects A B a b := by sorry
end OMA.S_mo_442608
