import Mathlib

/-!
# Classifying the algebraic structure on endomorphism sets

Source: https://mathoverflow.net/questions/462945

For a finitary algebraic theory, equip a model with an ordered family of
input endomorphisms. Natural operations returning an endomorphism are
represented by elements in the free such model on one generator. The
endomorphism condition can be tested on free generators, once for each
operation symbol of the original theory. The class of models below can
be restricted to those satisfying any given equational theory.
-/

namespace OMA.S_mo_462945

universe u v

structure Model {S : Type v} (arity : S → ℕ) (n : ℕ) where
  carrier : Type u
  op : (s : S) → (Fin (arity s) → carrier) → carrier
  input : Fin n → carrier → carrier
  input_preserves : ∀ i s x, input i (op s x) = op s (fun j => input i (x j))

structure Hom {S : Type v} {arity : S → ℕ} {n : ℕ} (X Y : Model.{u, v} arity n) where
  map : X.carrier → Y.carrier
  op : ∀ s x, map (X.op s x) = Y.op s (fun j => map (x j))
  input : ∀ i x, map (X.input i x) = Y.input i (map x)

structure Free {S : Type v} {arity : S → ℕ} {n : ℕ}
    (valid : Model.{u, v} arity n → Prop) (m : ℕ) where
  model : Model.{u, v} arity n
  isValid : valid model
  gen : Fin m → model.carrier
  lift : ∀ X, valid X → (Fin m → X.carrier) → Hom model X
  lift_gen : ∀ X h x j, (lift X h x).map (gen j) = x j
  lift_unique : ∀ X h x (φ : Hom model X), (∀ j, φ.map (gen j) = x j) → φ = lift X h x

structure Operation {S : Type v} {arity : S → ℕ} {n : ℕ}
    (valid : Model.{u, v} arity n → Prop) where
  apply : ∀ X, valid X → X.carrier → X.carrier
  preserves : ∀ X h s x, apply X h (X.op s x) = X.op s (fun j => apply X h (x j))
  natural : ∀ X Y hX hY (φ : Hom X Y) x, φ.map (apply X hX x) = apply Y hY (φ.map x)

def eval {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (t : F.model.carrier) (X : Model arity n)
    (h : valid X) (x : X.carrier) : X.carrier :=
  (F.lift X h (fun _ => x)).map t

theorem main :
    ∀ {S : Type v} (arity : S → ℕ) (n : ℕ)
      (valid : Model.{u, v} arity n → Prop) (F : ∀ m, Free valid m),
      ∀ t : (F 1).model.carrier,
        (∀ s : S,
          let A := F (arity s)
          eval (F 1) t A.model A.isValid (A.model.op s A.gen) =
            A.model.op s (fun j => eval (F 1) t A.model A.isValid (A.gen j))) ↔
        ∃! η : Operation valid, η.apply (F 1).model (F 1).isValid ((F 1).gen 0) = t := by
  sorry

end OMA.S_mo_462945
