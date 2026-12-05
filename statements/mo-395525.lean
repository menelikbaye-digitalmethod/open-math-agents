import Mathlib

/-! # What total orders have people studied on Coxeter groups?

Source: https://mathoverflow.net/questions/395525

A type-A answer: lexicographic order on one-line notation. It increases on
ascending adjacent swaps (hence extends right weak order), but, unlike
ShortLex, it need not respect comparison by Coxeter length (inversion count).
-/
namespace OMA.S_mo_395525

/-- Type-A length, counted by inversions of the one-line notation. -/
def invCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

theorem main : ∃ L : (n : ℕ) → LinearOrder (Equiv.Perm (Fin n)),
    (∀ n (u v : Equiv.Perm (Fin n)), (L n).lt u v ↔
      ∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i) ∧
    (∀ n (u : Equiv.Perm (Fin n)) (i j : Fin n), j.val = i.val + 1 →
      u i < u j → (L n).lt u (u * Equiv.swap i j)) ∧
    (∃ u v : Equiv.Perm (Fin 4), (L 4).lt u v ∧ invCount v < invCount u) := by sorry

end OMA.S_mo_395525
