import Mathlib
/-! # Weil's proof of de Rham theorem
https://mathoverflow.net/questions/258285

Elementwise uniqueness principle for cohomological comparisons. `E` indexes admissible short exact sequences, with first, middle and last objects `A,B,C`. The two comparisons agree in degree zero and respect the connecting maps; effaceability then forces equality in every degree.
-/
namespace OMA.S_mo_258285
universe u v w z

theorem main : ∀ {O : Type u} {E : Type v} (A B C : E → O)
    (H : ℕ → O → Type w) (K : ℕ → O → Type z)
    [∀ n X, AddCommGroup (H n X)] [∀ n X, AddCommGroup (K n X)]
    (i : ∀ n e, H n (A e) →+ H n (B e))
    (delta : ∀ n e, H n (C e) →+ H (n+1) (A e))
    (boundary : ∀ n e, K n (C e) →+ K (n+1) (A e))
    (hex : ∀ n e (x : H (n+1) (A e)), i (n+1) e x = 0 ↔ ∃ y, delta n e y = x)
    (eff : ∀ n X (x : H (n+1) X), ∃ (e : E) (h : A e = X), i (n+1) e (h.symm ▸ x) = 0)
    (f g : ∀ n X, H n X →+ K n X)
    (hf : ∀ n e y, f (n+1) (A e) (delta n e y) = boundary n e (f n (C e) y))
    (hg : ∀ n e y, g (n+1) (A e) (delta n e y) = boundary n e (g n (C e) y))
    (base : ∀ X, f 0 X = g 0 X), f = g := by sorry
end OMA.S_mo_258285
