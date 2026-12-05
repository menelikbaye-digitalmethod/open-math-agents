import Mathlib
/-! # About Čech cohomology ring of finitistic spaces
https://mathoverflow.net/questions/418197

For unrestricted spaces the converse fails, even with vanishing positive Čech groups.
We express vanishing at the level of *each cover*, before taking the direct limit.
Use the ordered Čech complex (all tuples, repetitions allowed) with constant
coefficients. A degree n cochain is evaluated on lists of length n+1 with common
intersection; values outside this domain are ignored. `d` is the alternating
face sum. Covers here are indexed without empty members.
-/
namespace OMA.S_mo_418197

def d {I A : Type} [AddCommGroup A] (f : List I → A) : List I → A
  | [] => 0
  | i :: l => f l - d (fun t => f (i :: t)) l

def simplex {I : Type} (U : I → Set ℕ) (l : List I) := ∃ x, ∀ i ∈ l, x ∈ U i

theorem main : ∃ T : TopologicalSpace ℕ,
    (∀ (I : Type) (U : I → Set ℕ), (∀ i, T.IsOpen (U i) ∧ (U i).Nonempty) →
      (∀ x, ∃ i, x ∈ U i) → ∀ (A : Type) [AddCommGroup A] (n : ℕ) (f : List I → A),
      (∀ l, l.length = n+3 → simplex U l → d f l = 0) →
      ∃ g : List I → A, ∀ l, l.length = n+2 → simplex U l → d g l = f l) ∧
    (∃ U : ℕ → Set ℕ, (∀ i, T.IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ (J : Type) (V : J → Set ℕ), (∀ j, T.IsOpen (V j)) → (∀ x, ∃ j, x ∈ V j) →
      (∀ j, ∃ i, V j ⊆ U i) → ∀ n : ℕ, ∃ (x : ℕ) (a : Fin n → J), Function.Injective a ∧ ∀ k, x ∈ V (a k)) := by sorry
end OMA.S_mo_418197
