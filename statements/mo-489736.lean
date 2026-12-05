import Mathlib
/-! # Decomposition of a gauge-invariant 3-dimensional spin network state over the Wigner matrix elements
https://mathoverflow.net/questions/489736

Work in one admissible Peter–Weyl spin sector. The local representation-theoretic input is the trivalent invariant-line theorem: a tensor fixed by the simultaneous three leg action is proportional to the local 3j tensor. The leg matrices are in the representation or its dual according to orientation. The global coefficient is assumed invariant at each node, not assumed factorized.
-/
namespace OMA.S_mo_489736
open scoped BigOperators
abbrev Mag {E : Type} (j : E → ℕ) (s : E ⊕ E) := Fin (j (Sum.elim id id s) + 1)
abbrev Slot {V E : Type} (p : V × Fin 3 ≃ E ⊕ E) (j : E → ℕ) (v : V) := (k : Fin 3) → Mag j (p (v,k))
abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ
theorem main : ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty V] [Nonempty E] [DecidableEq V] [DecidableEq E]
    (p : V × Fin 3 ≃ E ⊕ E) (j : E → ℕ)
    (R : (s : E ⊕ E) → SU → Mag j s → Mag j s → ℂ)
    (I : (v : V) → Slot p j v → ℂ) (b : ∀ v, Slot p j v) (hb : ∀ v, I v (b v) ≠ 0)
    (line : ∀ v (f : Slot p j v → ℂ), (∀ g a, (∑ t, (∏ k, R (p (v,k)) g (a k) (t k)) * f t) = f a) → ∃ c : ℂ, ∀ a, f a = c * I v a)
    (A : (∀ v, Slot p j v) → ℂ)
    (inv : ∀ v x g (a : Slot p j v), (∑ t, (∏ k, R (p (v,k)) g (a k) (t k)) * A (Function.update x v t)) = A (Function.update x v a)),
    ∃ C : ℂ, ∀ (D : (e : E) → Fin (j e + 1) → Fin (j e + 1) → ℂ),
    (∑ m : (e : E) → Fin (j e + 1), ∑ n : (e : E) → Fin (j e + 1),
      A (fun v k => Sum.rec (motive := Mag j) m n (p (v,k))) * ∏ e, D e (m e) (n e)) =
    ∑ m : (e : E) → Fin (j e + 1), ∑ n : (e : E) → Fin (j e + 1),
      C * (∏ v, I v (fun k => Sum.rec (motive := Mag j) m n (p (v,k)))) * ∏ e, D e (m e) (n e) := by sorry
end OMA.S_mo_489736
