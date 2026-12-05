import Mathlib
/-! # Alternative Proofs of Structural Completeness of Gödel–Dummett Logic
https://mathoverflow.net/questions/486570

We use the standard finite linearly ordered Heyting algebra semantics of Gödel–Dummett logic (finite chains suffice for finite rules). -/
namespace OMA.S_mo_486570
inductive F where
 | var : Nat → F
 | bot : F
 | conj : F → F → F
 | disj : F → F → F
 | imp : F → F → F
abbrev C (n : Nat) := Fin (n+2)
def gi {n} (a b : C n) : C n := if a ≤ b then ⊤ else b
def ev {n} (v : Nat → C n) : F → C n
 | .var x => v x
 | .bot => 0
 | .conj a b => min (ev v a) (ev v b)
 | .disj a b => max (ev v a) (ev v b)
 | .imp a b => gi (ev v a) (ev v b)
def sub (s : Nat → F) : F → F
 | .var x => s x
 | .bot => .bot
 | .conj a b => .conj (sub s a) (sub s b)
 | .disj a b => .disj (sub s a) (sub s b)
 | .imp a b => .imp (sub s a) (sub s b)
def Valid (a : F) := ∀ n (v : Nat → C n), ev v a = ⊤
theorem main : ∀ (Γ : List F) (a : F),
 (∀ s, (∀ p ∈ Γ, Valid (sub s p)) → Valid (sub s a)) →
 ∀ n (v : Nat → C n), (∀ p ∈ Γ, ev v p = ⊤) → ev v a = ⊤ := by sorry
end OMA.S_mo_486570
