import Mathlib
/-! # What is the trace of the category of divisibility posets?
https://mathoverflow.net/questions/482041

We compute the Set-valued coend up to bijection. Index `n` denotes the object
with `n+1` elements, and `i` denotes the positive integer `i.val+1`. -/
namespace OMA.S_mo_482041
abbrev D (n : ℕ) := Fin (n+1)
def Hom (m n : ℕ) := { f : D m → D n // ∀ i j, i.val+1 ∣ j.val+1 → (f i).val+1 ∣ (f j).val+1 }
def comp {a b c} (g : Hom b c) (f : Hom a b) : Hom a c := ⟨g.val ∘ f.val, fun i j h => g.property _ _ (f.property i j h)⟩
abbrev Endos := Σ n, Hom n n
inductive Cyclic : Endos → Endos → Prop
| swap {a b} (f : Hom a b) (g : Hom b a) : Cyclic ⟨a, comp g f⟩ ⟨b, comp f g⟩
abbrev Trace := Quot Cyclic
theorem main : Nonempty (Trace ≃ ℕ) := by sorry
end OMA.S_mo_482041
