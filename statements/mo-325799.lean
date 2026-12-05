import Mathlib
/-! # Definable modal logics in first-order structures
https://mathoverflow.net/questions/325799 -/
namespace OMA.S_mo_325799
inductive F where
| top | bot | atom (i : ℕ) | neg (p : F) | conj (p q : F) | dia (p : F)
deriving DecidableEq
def code : F → ℕ
| .top => 0 | .bot => 1 | .atom i => 2 + 4*i | .neg p => 3 + 4*code p
| .conj p q => 4 + 4*Nat.pair (code p) (code q) | .dia p => 5 + 4*code p
def sub (s : ℕ → F) : F → F
| .top => .top | .bot => .bot | .atom i => s i | .neg p => .neg (sub s p)
| .conj p q => .conj (sub s p) (sub s q) | .dia p => .dia (sub s p)
def propVal (v : ℕ → Prop) (w : F → Prop) : F → Prop
| .top => True | .bot => False | .atom i => v i | .neg p => ¬propVal v w p
| .conj p q => propVal v w p ∧ propVal v w q | .dia p => w p
def Like (T : Set F) := F.bot ∉ T ∧ (∀ p ∈ T, ∀ s, sub s p ∈ T) ∧
 ∀ p, (∀ v w, (∀ q ∈ T, propVal v w q) → propVal v w p) → p ∈ T
/- Arithmetic predicates: first-order number quantification over primitive recursive atoms.
Finite lists of naturals are used via their standard primitive recursive coding. -/
inductive TermPR {α : Type} [Primcodable α] : {β : Type} → [Primcodable β] → (α → β) → Prop where
| var : TermPR (id : α → α)
| const {β} [Primcodable β] (b : β) : TermPR (fun _ : α => b)
| fst {β γ} [Primcodable β] [Primcodable γ] {f : α → β × γ} : TermPR f → TermPR (fun x => (f x).1)
| snd {β γ} [Primcodable β] [Primcodable γ] {f : α → β × γ} : TermPR f → TermPR (fun x => (f x).2)
| bin {f g : α → ℕ} (o : ℕ → ℕ → ℕ) : (o = Nat.add ∨ o = Nat.mul ∨ o = Nat.div ∨ o = Nat.mod ∨ o = Nat.pair) → TermPR f → TermPR g → TermPR (fun x => o (f x) (g x))
| lookup {l : α → List ℕ} {n : α → ℕ} : TermPR l → TermPR n → TermPR (fun x => (l x).getD (n x) 0)
section

inductive Ar : {β : Type} → [Primcodable β] → (β → Prop) → Prop where
| basic {α : Type} [Primcodable α] {p : α → Prop} : PrimrecPred p → Ar p
| eqn {α : Type} [Primcodable α] {f g : α → ℕ} : TermPR f → TermPR g → Ar (fun x => f x = g x)
| leq {α : Type} [Primcodable α] {f g : α → ℕ} : TermPR f → TermPR g → Ar (fun x => f x ≤ g x)
| imp {α : Type} [Primcodable α] {p q : α → Prop} : Ar p → Ar q → Ar (fun x => p x → q x)
| neg {α : Type} [Primcodable α] {p : α → Prop} : Ar p → Ar (fun x => ¬p x)
| and {α : Type} [Primcodable α] {p q : α → Prop} : Ar p → Ar q → Ar (fun x => p x ∧ q x)
| all {α : Type} [Primcodable α] {p : α × ℕ → Prop} : Ar p → Ar (fun x => ∀ n, p (x,n))
| lists {α : Type} [Primcodable α] {p : α × List ℕ → Prop} : Ar p → Ar (fun x => ∀ l, p (x,l))
end
def Lang : FirstOrder.Language where
 Functions := fun n => (PLift (n = 2)) × Bool
 Relations := fun n => PLift (n = 1)
def struc (X : Set ℕ) : Lang.Structure ℕ where
 funMap := fun ⟨⟨h⟩, b⟩ a => if b then a ⟨0,by omega⟩ + a ⟨1,by omega⟩ else a ⟨0,by omega⟩ * a ⟨1,by omega⟩
 RelMap := fun ⟨h⟩ a => a ⟨0,by omega⟩ ∈ X
def op (f : Lang.Formula ℕ) (par : ℕ → ℕ) (X : Set ℕ) : Set ℕ :=
 letI := struc X; {x | f.Realize (fun i => if i = 0 then x else par i)}
def Defin (X : Set ℕ) := ∃ f par, X = op f par ∅
def eval (D : Set ℕ) (g : Set ℕ → Set ℕ) (v : ℕ → Set ℕ) : F → Set ℕ
| .top => D | .bot => ∅ | .atom i => v i | .neg p => D \ eval D g v p
| .conj p q => eval D g v p ∩ eval D g v q | .dia p => D ∩ g (eval D g v p)
theorem main : ∀ T : Set F, (∃ P : ℕ → Prop, Ar P ∧ ∀ p, p ∈ T ↔ P (code p)) → Like T →
 ∃ D : Set ℕ, D.Nonempty ∧ Defin D ∧ ∃ f par, ∀ p, p ∈ T ↔
 ∀ v, (∀ i, Defin (v i) ∧ v i ⊆ D) → eval D (op f par) v p = D := by sorry
end OMA.S_mo_325799
