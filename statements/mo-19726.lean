import Mathlib

/-!
# Injectivity of the filtered colimit comparison for Hom

Source: https://mathoverflow.net/questions/19726 (Carl Weisman, CC BY-SA 4.0)

The injectivity condition is stated in terms of representatives over a directed
index set. The image of a map from one stage is zero if each of its values
vanishes at some later stage. Its original colimit class is zero if the whole
map vanishes at one common later stage. Testing the zero class suffices
because the Hom comparison is additive.
-/

namespace OMA.S_mo_19726

def HomComparisonInjective (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (ι : Type) [Preorder ι],
    (∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k) →
    ∀ (N : ι → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
      (transition : ∀ i j : ι, i ≤ j → N i →ₗ[R] N j),
      (∀ i x, transition i i le_rfl x = x) →
      (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) x,
        transition i k (hij.trans hjk) x = transition j k hjk (transition i j hij x)) →
      ∀ (i : ι) (f : M →ₗ[R] N i),
        (∀ x : M, ∃ (j : ι) (hij : i ≤ j), transition i j hij (f x) = 0) →
        ∃ (j : ι) (hij : i ≤ j), (transition i j hij).comp f = 0

theorem main :
    (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      HomComparisonInjective R M ↔ Module.Finite R M) ∧
    (∀ (R : Type) [CommRing R],
      (∀ I : Ideal R, HomComparisonInjective R I) ↔ IsNoetherianRing R) := by
  sorry

end OMA.S_mo_19726
