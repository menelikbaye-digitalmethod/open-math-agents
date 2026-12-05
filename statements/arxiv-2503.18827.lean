import Mathlib

/-!
# Artin–Schreier independence modulo the base field

Enric Nart and Josnei Novacoski, *Depth of Artin-Schreier defect towers*,
Lemma 2.3, equivalence of conditions (b) and (c).
https://arxiv.org/abs/2503.18827

For Artin–Schreier lifts of elements of the base field, the lifts are
linearly independent modulo that field precisely when their images
under the Artin–Schreier operator are independent modulo its image on
the base field. Both independence conditions use the finite linear
combination criterion over the prime field.
-/

namespace OMA.S_arxiv_2503_18827

theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (K L ι : Type) [Field K] [Field L] [CharP K p] [CharP L p]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra K L]
    [IsScalarTower (ZMod p) K L] [Fintype ι]
    (a : ι → K) (α : ι → L),
    (∀ i, (α i) ^ p - α i = algebraMap K L (a i)) →
    ((∀ c : ι → ZMod p, (∑ i, c i • α i) ∈ Set.range (algebraMap K L) → c = 0) ↔
     (∀ c : ι → ZMod p, (∑ i, c i • a i) ∈ Set.range (fun x : K => x ^ p - x) → c = 0)) := by
  sorry

end OMA.S_arxiv_2503_18827
