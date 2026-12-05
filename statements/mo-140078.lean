import Mathlib
/-! # The substitution theorem in first order logic (finitely many variables)
https://mathoverflow.net/questions/140078 -/
namespace OMA.S_mo_140078
inductive F (V : Type) where
  | mem : V → V → F V
  | bot : F V
  | imp : F V → F V → F V
  | all : V → F V → F V

def free {V} (z : V) : F V → Prop
  | .mem a b => z = a ∨ z = b
  | .bot => False
  | .imp p q => free z p ∨ free z q
  | .all x p => z ≠ x ∧ free z p

def rename {V W} (s : V → W) : F V → F W
  | .mem a b => .mem (s a) (s b)
  | .bot => .bot
  | .imp p q => .imp (rename s p) (rename s q)
  | .all x p => .all (s x) (rename s p)

def safe {V W} (s : V → W) : F V → Prop
  | .mem _ _ | .bot => True
  | .imp p q => safe s p ∧ safe s q
  | .all x p => safe s p ∧ ∀ y, free y p → y ≠ x → s y ≠ s x

noncomputable def change {V : Type} (x y z : V) : V := by classical exact if z = x then y else z

noncomputable def replaceFree {V} (x y : V) : F V → F V
  | .mem a b => .mem (change x y a) (change x y b)
  | .bot => .bot
  | .imp p q => .imp (replaceFree x y p) (replaceFree x y q)
  | .all z p => by classical exact if z = x then .all z p else .all z (replaceFree x y p)

def ok {V} (x y : V) : F V → Prop
  | .mem _ _ | .bot => True
  | .imp p q => ok x y p ∧ ok x y q
  | .all z p => z = x ∨ (ok x y p ∧ (free x p → z ≠ y))

noncomputable def mark {V} : F V → F (V ⊕ ℕ)
  | .mem a b => .mem (.inl a) (.inl b)
  | .bot => .bot
  | .imp p q => .imp (mark p) (mark q)
  | .all x p => let q := mark p; let n := sInf {k : ℕ | ok (.inl x) (.inr k) q}; .all (.inr n) (replaceFree (.inl x) (.inr n) q)

def essential {V W} (s : V → W) (e : F V → F W) := ∀ p, mark (e p) = rename (Sum.map s id) (mark p)

inductive Der {V} (G : Set (F V)) : F V → Prop where
  | hyp {p} : p ∈ G → Der G p
  | k (p q) : Der G (.imp p (.imp q p))
  | s (p q r) : Der G (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | dn (p) : Der G (.imp (.imp (.imp p .bot) .bot) p)
  | dist (x p q) : ¬free x p → Der G (.imp (.all x (.imp p q)) (.imp p (.all x q)))
  | inst (x y p e) : essential (change x y) e → Der G (.imp (.all x p) (e p))
  | mp {p q} : Der G (.imp p q) → Der G p → Der G q
  | gen (x) {p} : (∀ q ∈ G, ¬free x q) → Der G p → Der G (.all x p)

theorem main : ∀ (V W : Type) [Nonempty W] [Finite W], Cardinal.mk W < Cardinal.mk V → ∀ (s : V → W) (G : Set (F V)) (p : F V), safe s p → (∀ q ∈ G, safe s q) → Der G p → Der (rename s '' G) (rename s p) := by sorry
end OMA.S_mo_140078
