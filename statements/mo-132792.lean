import Mathlib
/-! # Eliminating sorts in first-order logic
https://mathoverflow.net/questions/132792
Equality, negation, conjunction and existential quantification form a basis. -/
namespace OMA.S_mo_132792
structure Sig where
 S : Type
 F : Type
 R : Type
 nf : F → Nat
 nr : R → Nat
 inp : (f : F) → Fin (nf f) → S
 out : F → S
 arg : (r : R) → Fin (nr r) → S
inductive T (L : Sig) {n : Nat} (c : Fin n → L.S) : L.S → Type where
 | var (i) : T L c (c i)
 | app (f) (a : (i : Fin (L.nf f)) → T L c (L.inp f i)) : T L c (L.out f)
inductive P (L : Sig) : {n : Nat} → (Fin n → L.S) → Type where
 | eq {c s} (a b : T L c s) : P L c
 | rel {c} (r) (a : (i : Fin (L.nr r)) → T L c (L.arg r i)) : P L c
 | neg {c} (p : P L c) : P L c
 | conj {c} (p q : P L c) : P L c
 | ex {n} {c : Fin n → L.S} (s) (p : P L (Fin.cases s c)) : P L c
inductive U (L : Sig) (n : Nat) where
 | var (i : Fin n)
 | app (f) (a : Fin (L.nf f) → U L n)
inductive Q (L : Sig) : Nat → Type where
 | eq {n} (a b : U L n) : Q L n
 | rel {n} (r) (a : Fin (L.nr r) → U L n) : Q L n
 | tag {n} (s : L.S) (a : U L n) : Q L n
 | neg {n} (p : Q L n) : Q L n
 | conj {n} (p q : Q L n) : Q L n
 | ex {n} (p : Q L (n+1)) : Q L n
variable {L : Sig}
def erase {n c s} : @T L n c s → U L n
 | .var i => .var i
 | .app f a => .app f (fun i => erase (a i))
def tr {n c} : @P L n c → Q L n
 | .eq a b => .eq (erase a) (erase b)
 | .rel r a => .rel r (fun i => erase (a i))
 | .neg p => .neg (tr p)
 | .conj p q => .conj (tr p) (tr q)
 | .ex s p => .ex (.conj (.tag s (.var 0)) (tr p))
structure Model (L : Sig) where
 D : L.S → Type
 fn : (f : L.F) → ((i : Fin (L.nf f)) → D (L.inp f i)) → D (L.out f)
 rel : (r : L.R) → ((i : Fin (L.nr r)) → D (L.arg r i)) → Prop
structure Flat (L : Sig) where
 D : Type
 fn : (f : L.F) → (Fin (L.nf f) → D) → D
 rel : (r : L.R) → (Fin (L.nr r) → D) → Prop
 tag : L.S → D → Prop
def val (M : Model L) {n c s} (e : (i : Fin n) → M.D (c i)) : T L c s → M.D s
 | .var i => e i
 | .app f a => M.fn f (fun i => val M e (a i))
def sat (M : Model L) {n c} (e : (i : Fin n) → M.D (c i)) : P L c → Prop
 | .eq a b => val M e a = val M e b
 | .rel r a => M.rel r (fun i => val M e (a i))
 | .neg p => ¬sat M e p
 | .conj p q => sat M e p ∧ sat M e q
 | .ex s p => ∃ x : M.D s, sat M (Fin.cases x e) p
def eval (N : Flat L) {n} (e : Fin n → N.D) : U L n → N.D
 | .var i => e i
 | .app f a => N.fn f (fun i => eval N e (a i))
def holds (N : Flat L) {n} (e : Fin n → N.D) : Q L n → Prop
 | .eq a b => eval N e a = eval N e b
 | .rel r a => N.rel r (fun i => eval N e (a i))
 | .tag s a => N.tag s (eval N e a)
 | .neg p => ¬holds N e p
 | .conj p q => holds N e p ∧ holds N e q
 | .ex p => ∃ x : N.D, holds N (Fin.cases x e) p
theorem main : ∀ (M : Model L), ∃ (N : Flat L) (emb : (s : L.S) → M.D s → N.D), ∀ {n} {c : Fin n → L.S} (p : P L c) (e : (i : Fin n) → M.D (c i)), holds N (fun i => emb (c i) (e i)) (tr p) ↔ sat M e p := by sorry
end OMA.S_mo_132792
