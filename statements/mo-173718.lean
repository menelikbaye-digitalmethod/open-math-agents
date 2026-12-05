import Mathlib

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_173718

def second {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) : K :=
  ∑ i, ∑ j ∈ Finset.Ioi i, a i * a j

def dot {K : Type*} [Field K] {m : ℕ} (a b : Fin m → K) : K :=
  ∑ i, a i * b i

noncomputable def poleFactor {K : Type*} [Field K] {m : ℕ} (p : Fin (m+1) → K)
    (i : Fin (m+1)) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (p j))

noncomputable def numerator {K : Type*} [Field K] {m : ℕ} (p a : Fin (m+1) → K) : K[X] :=
  ∑ i, C (a i) * poleFactor p i

noncomputable def simpleResidue {K : Type*} [Field K] {m : ℕ} (p a : Fin (m+1) → K) (i : Fin (m+1)) : K :=
  (numerator p a).eval (p i) / (poleFactor p i).eval (p i)

theorem main : ∀ (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K],
    (∀ (m : ℕ) (a b : Fin m → K), (∑ i, a i) = 0 → (∑ i, b i) = 0 →
      second (a+b) - second a - second b = dot a b) ∧
    (∀ (m : ℕ) (a : Fin m → K) (t : K), second (t • a) = t^2 * second a) ∧
    (∀ (m : ℕ) (a : Fin (m+1) → K), (∑ i, a i) = 0 →
      ((∀ b : Fin (m+1) → K, (∑ i, b i) = 0 → dot a b = 0) ↔
        ∃ c : K, ∀ i, a i = c)) ∧
    (∀ (m : ℕ) (p a : Fin (m+1) → K), Function.Injective p →
      (∀ i, simpleResidue p a i = a i) ∧
      ((numerator p a).degree < (m : WithBot ℕ) ↔ (∑ i, a i) = 0)) ∧
    (∀ P : K[X], P.Monic → P.nextCoeff = 0 →
      ∃ a : Multiset K, a.card = P.natDegree ∧ a.sum = 0 ∧
        P = (a.map (fun x => X - C x)).prod) := by
  sorry

end OMA.S_mo_173718
