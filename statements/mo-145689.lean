import Mathlib
/-! # Categorical Semantics for Second-Order Logics
https://mathoverflow.net/questions/145689 -/
namespace OMA.S_mo_145689

/-- MSO over an arbitrary relational vocabulary, with de Bruijn variables. -/
inductive Form (R : ℕ → Type) : ℕ → ℕ → Type where
  | rel {n m k} (r : R k) (args : Fin k → Fin n) : Form R n m
  | eqv {n m} (x y : Fin n) : Form R n m
  | mem {n m} (x : Fin n) (p : Fin m) : Form R n m
  | neg {n m} : Form R n m → Form R n m
  | conj {n m} : Form R n m → Form R n m → Form R n m
  | ex {n m} : Form R (n+1) m → Form R n m
  | exP {n m} : Form R n (m+1) → Form R n m

abbrev Env (A : Type) (n m : ℕ) := (Fin n → A) × (Fin m → Set A)

variable {A : Type} {R : ℕ → Type} (I : ∀ k, R k → Set (Fin k → A))

def holds : ∀ {n m}, Form R n m → (Fin n → A) → (Fin m → Set A) → Prop
  | _, _, .rel r t, x, _ => (x ∘ t) ∈ I _ r
  | _, _, .eqv i j, x, _ => x i = x j
  | _, _, .mem i j, x, p => x i ∈ p j
  | _, _, .neg f, x, p => ¬ holds f x p
  | _, _, .conj f g, x, p => holds f x p ∧ holds g x p
  | _, _, .ex f, x, p => ∃ a, holds f (Fin.cases a x) p
  | _, _, .exP f, x, p => ∃ s : Set A, holds f x (Fin.cases s p)

def dropX {n m} (e : Env A (n+1) m) : Env A n m := (e.1 ∘ Fin.succ, e.2)
def dropP {n m} (e : Env A n (m+1)) : Env A n m := (e.1, e.2 ∘ Fin.succ)

open CategoryTheory

/-- The fragment of a Boolean hyperdoctrine used by the interpretation. Contexts
and their weakening maps are supplied by the two-sorted context interpretation. -/
structure Doctrine (C : Type 1) [Category.{0} C] where
  fibre : C → Type
  alg : ∀ c, BooleanAlgebra (fibre c)
  pull : ∀ {c d : C}, (c ⟶ d) → fibre d → fibre c
  ident : ∀ c a, pull (𝟙 c) a = a
  comp : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) a, pull (f ≫ g) a = pull f (pull g a)
  push : ∀ {c d : C}, (c ⟶ d) → fibre c → fibre d
  adj : ∀ {c d : C} (f : c ⟶ d), @GaloisConnection _ _ (alg c).toPreorder (alg d).toPreorder (push f) (pull f)

structure Model {C : Type 1} [Category.{0} C] (D : Doctrine C) (R : ℕ → Type) where
  ctx : ℕ → ℕ → C
  px : ∀ n m, ctx (n+1) m ⟶ ctx n m
  pp : ∀ n m, ctx n (m+1) ⟶ ctx n m
  relation : ∀ {n m k}, R k → (Fin k → Fin n) → D.fibre (ctx n m)
  equal : ∀ {n m}, Fin n → Fin n → D.fibre (ctx n m)
  member : ∀ {n m}, Fin n → Fin m → D.fibre (ctx n m)

def interpret {C : Type 1} [Category.{0} C] {D : Doctrine C} (M : Model D R) : ∀ {n m}, Form R n m → D.fibre (M.ctx n m)
  | _, _, .rel r t => M.relation r t
  | _, _, .eqv i j => M.equal i j
  | _, _, .mem i j => M.member i j
  | n, m, .neg f => @compl _ (D.alg (M.ctx n m)).toCompl (interpret M f)
  | n, m, .conj f g => @Min.min _ (D.alg (M.ctx n m)).toMin (interpret M f) (interpret M g)
  | n, m, .ex f => D.push (M.px n m) (interpret M f)
  | n, m, .exP f => D.push (M.pp n m) (interpret M f)

def powers : Doctrine Type where
  fibre := Set
  alg := fun _ => inferInstance
  pull := fun f => Set.preimage f
  ident := by intros; rfl
  comp := by intros; rfl
  push := fun f => Set.image f
  adj := fun _ _ _ => Set.image_subset_iff

def setModel : Model powers R where
  ctx := Env A
  px := fun _ _ => TypeCat.ofHom dropX
  pp := fun _ _ => TypeCat.ofHom dropP
  relation := fun r t => (fun e => e.1 ∘ t) ⁻¹' I _ r
  equal := fun i j => {e | e.1 i = e.1 j}
  member := fun i j => {e | e.1 i ∈ e.2 j}

/-- Concrete operations of the powerset model. -/
def den : ∀ {n m}, Form R n m → Set (Env A n m)
  | _, _, .rel r t => (fun e => e.1 ∘ t) ⁻¹' I _ r
  | _, _, .eqv i j => (fun e => (e.1 i, e.1 j)) ⁻¹' {z : A × A | z.1 = z.2}
  | _, _, .mem i j => (fun e => (e.1 i, e.2 j)) ⁻¹' {z : A × Set A | z.1 ∈ z.2}
  | _, _, .neg f => (den f)ᶜ
  | _, _, .conj f g => den f ∩ den g
  | _, _, .ex f => dropX '' den f
  | _, _, .exP f => dropP '' den f

theorem main : (∀ (X Y : Type) (π : X → Y), GaloisConnection (Set.image π) (Set.preimage π)) ∧
    ∀ (A : Type) (R : ℕ → Type) (I : ∀ k, R k → Set (Fin k → A))
      (n m : ℕ) (f : Form R n m) (e : Env A n m), (interpret (setModel I) f) e ↔ holds I f e.1 e.2 := by sorry
end OMA.S_mo_145689
