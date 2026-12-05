import Mathlib
/-! # Program to compute Hurwitz numbers
https://mathoverflow.net/questions/352315 -/
namespace OMA.S_mo_352315
abbrev P (d : ℕ) := Equiv.Perm (Fin d)
abbrev T (d : ℕ) := P d × P d × P d
def profile {d : ℕ} (p : P d) := p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1
def conjT {d : ℕ} (s : P d) (t : T d) : T d := (s*t.1*s⁻¹,s*t.2.1*s⁻¹,s*t.2.2*s⁻¹)
def related {d : ℕ} (x y : T d) := ∃ s : P d, conjT s x = y
instance {d} (x y : T d) : Decidable (related x y) := by unfold related; infer_instance
def valid {d : ℕ} (a b c : Multiset ℕ) (t : T d) : Prop := profile t.1 = a ∧ profile t.2.1 = b ∧ profile t.2.2 = c ∧ t.1*t.2.1*t.2.2 = 1 ∧ ∀ U : Finset (Fin d), (∀ i ∈ U, t.1 i ∈ U ∧ t.2.1 i ∈ U ∧ t.2.2 i ∈ U) → U = ∅ ∨ U = Finset.univ
instance {d : ℕ} (a b c) (t : T d) : Decidable (valid a b c t) := by unfold valid; infer_instance
def aut {d : ℕ} (t : T d) := (Finset.univ.filter fun s : P d => conjT s t = t).card
def selectR {d : ℕ} : List (T d) → Finset (T d)
| [] => ∅
| x::xs => let R := selectR xs; if ∃ y ∈ R, related y x then R else insert x R
def key {d} (p : P d) := List.ofFn (fun i => p i)
instance {d} : LinearOrder (P d) := LinearOrder.lift' key (by intro p q h; exact Equiv.ext (congrFun (List.ofFn_injective h)))
open scoped Classical in
def unusedMarker := True
def enumT (d : ℕ) := let l := (Finset.univ : Finset (P d)).sort; l.flatMap fun p => l.flatMap fun q => l.map fun r => (p,q,r)
def reps (d : ℕ) (a b c : Multiset ℕ) := selectR ((enumT d).filter (fun t => decide (valid a b c t)))
def compute (d : ℕ) (a b c : Multiset ℕ) : ℚ := ∑ r ∈ reps d a b c, (aut r : ℚ)⁻¹
theorem main : ∀ d g : ℕ, 1 ≤ d → ∀ a b c : Multiset ℕ, a.sum = d → b.sum = d → c.sum = d → 0 ∉ a+b+c → a.card+b.card+c.card+2*g = d+2 → ∃ R : Finset (T d), (∀ r ∈ R, valid a b c r) ∧ (∀ t, valid a b c t → ∃! r, r ∈ R ∧ related r t) ∧ compute d a b c = ∑ r ∈ R, (aut r : ℚ)⁻¹ := by sorry
end OMA.S_mo_352315
