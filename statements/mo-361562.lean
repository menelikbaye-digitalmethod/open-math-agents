import Mathlib
/-! # An analogue to Robinson's theorem for Kalmar-elementary functions
https://mathoverflow.net/questions/361562

We formalize the standard Kalmar presentation of the elementary functions:
zero, successor, truncated subtraction, pairing and the two pairing projections,
composition, and bounded sums and products.  `E {id} f` means that the unary
function `f` has a Kalmar elementary expression (the set parameter records the
available free variables, while `ext` adds the bounded index variable).
Thus `KalmarElementary` is the usual, extensional family of unary
Kalmar-elementary functions, rather than an arbitrary extra class in the
statement.
-/
namespace OMA.S_mo_361562
abbrev U := ℕ → ℕ
def ext {X : Type} (V : Set (X → ℕ)) : Set (X × ℕ → ℕ) := insert Prod.snd ((fun v p => v p.1) '' V)
inductive E : {X : Type} → Set (X → ℕ) → (X → ℕ) → Prop
| var {X V f} : f ∈ V → @E X V f
| zero {X V} : @E X V (fun _ => 0)
| succ {X V f} : @E X V f → E V (fun x => f x + 1)
| add {X V f g} : @E X V f → E V g → E V (fun x => f x + g x)
| sub {X V f g} : @E X V f → E V g → E V (fun x => f x - g x)
| pair {X V f g} : @E X V f → E V g → E V (fun x => Nat.pair (f x) (g x))
| fst {X V f} : @E X V f → E V (fun x => (f x).unpair.1)
| snd {X V f} : @E X V f → E V (fun x => (f x).unpair.2)
| subst {X Y V W f} (k : Y → X) : E V f → (∀ v ∈ V, E W (v ∘ k)) → E W (f ∘ k)
| sum {X V b f} : @E X V b → E (ext V) f → E V (fun x => ∑ i ∈ Finset.range (b x), f (x,i))
| prod {X V b f} : @E X V b → E (ext V) f → E V (fun x => ∏ i ∈ Finset.range (b x), f (x,i))

def KalmarElementary (f : U) : Prop := E ({id} : Set U) f

def KalmarClosure (C : Set U) : Prop :=
 (fun _ => 0) ∈ C ∧ id ∈ C ∧ Nat.succ ∈ C ∧ (fun x => x.unpair.1) ∈ C ∧ (fun x => x.unpair.2) ∈ C ∧
 (∀ f ∈ C, ∀ g ∈ C, f ∘ g ∈ C) ∧
 (∀ f ∈ C, ∀ g ∈ C, (fun x => f x + g x) ∈ C) ∧
 (∀ f ∈ C, ∀ g ∈ C, (fun x => f x - g x) ∈ C) ∧
 (∀ f ∈ C, ∀ g ∈ C, (fun x => Nat.pair (f x) (g x)) ∈ C) ∧
 (∀ f ∈ C, (fun x => ∑ i ∈ Finset.range x.unpair.2, f (Nat.pair x.unpair.1 i)) ∈ C) ∧
 (∀ f ∈ C, (fun x => ∏ i ∈ Finset.range x.unpair.2, f (Nat.pair x.unpair.1 i)) ∈ C)

theorem main : IsLeast {C : Set U | KalmarClosure C} {f : U | KalmarElementary f} := by sorry
end OMA.S_mo_361562
