import Mathlib

/-! # Generalized Young symmetrizers, why not?
Source: https://mathoverflow.net/questions/369601

Partitions are encoded by block-label maps; unused labels do not contribute
blocks. We test whether the usual quasi-idempotence of Young symmetrizers
persists for all transverse pairs in the rational group algebra.
-/
namespace OMA.S_mo_369601

noncomputable def young {n : ℕ} (a b : Fin n → Fin n) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  (∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ∀ i, a (g i) = a i),
    MonoidAlgebra.single g (1 : ℚ)) *
  (∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ∀ i, b (g i) = b i),
    MonoidAlgebra.single g (Equiv.Perm.sign g : ℚ))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → Fin n),
    (∀ i j, a i = a j → b i = b j → i = j) →
    ∃ c : ℚ, young a b * young a b = c • young a b := by sorry

end OMA.S_mo_369601
