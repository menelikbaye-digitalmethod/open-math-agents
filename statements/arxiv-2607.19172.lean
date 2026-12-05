import Mathlib

/-!
# Recovering semifield nuclei from the spread set

Paolo Santonastaso and Yue Zhou, *On the autotopism groups and the
equivalence of finite cyclic semifields*, Section 2.2.
https://arxiv.org/abs/2607.19172

A spread set consists of the linear maps given by left multiplication.
Its left and right idealisers recover the left and middle nuclei by
left multiplication, and its centraliser recovers the right nucleus
by right multiplication. The center is the intersection of the left
idealiser and the centraliser. These identities use only a bilinear
unital multiplication, so they hold for the paper’s semifields.
-/

namespace OMA.S_arxiv_2607_19172

variable {F S : Type} [Field F] [NonAssocRing S] [Module F S]

def leftMul (h : ∀ (a : S) (c : F) (b : S), a * (c • b) = c • (a * b))
    (a : S) : S →ₗ[F] S where
  toFun b := a * b
  map_add' := mul_add a
  map_smul' c b := h a c b

theorem main : ∀ (F S : Type) [Field F] [NonAssocRing S] [Module F S]
    (h : ∀ (a : S) (c : F) (b : S), a * (c • b) = c • (a * b))
    (A : S →ₗ[F] S),
    let L := leftMul h
    let C := Set.range L
    let left := ∀ b, A.comp (L b) ∈ C
    let middle := ∀ b, (L b).comp A ∈ C
    let right := ∀ b, A.comp (L b) = (L b).comp A
    (left ↔ ∃ a, A = L a ∧ ∀ b c, a * (b * c) = (a * b) * c) ∧
    (middle ↔ ∃ a, A = L a ∧ ∀ b c, b * (a * c) = (b * a) * c) ∧
    (right ↔ ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = (b * c) * a) ∧
    ((left ∧ right) ↔ ∃ a, A = L a ∧ (∀ b, a * b = b * a) ∧
      (∀ b c, a * (b * c) = (a * b) * c) ∧
      (∀ b c, b * (a * c) = (b * a) * c) ∧
      (∀ b c, b * (c * a) = (b * c) * a)) := by
  sorry

end OMA.S_arxiv_2607_19172
