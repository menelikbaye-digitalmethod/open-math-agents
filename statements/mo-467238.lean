import Mathlib
/-! # Projective resolution of a quiver with relations
https://mathoverflow.net/questions/467238 -/
namespace OMA.S_mo_467238
abbrev V := Fin 4
structure Path (i j : V) where
  labels : Multiset (Fin 4)
  len : i.val + labels.card = j.val
def idp (i : V) : Path i i := ⟨0, by simp⟩
def comp {i j k : V} (a : Path i j) (b : Path j k) : Path i k := ⟨a.labels+b.labels, by rw [Multiset.card_add, ← Nat.add_assoc,a.len,b.len]⟩
structure Rep (K : Type) [Field K] where
  X : V → ModuleCat.{0} K
  act : ∀ {i j}, Path i j → X i →ₗ[K] X j
  one : ∀ i, act (idp i) = LinearMap.id
  mul : ∀ {i j k} (a : Path i j) (b : Path j k), act (comp a b) = (act b).comp (act a)
variable {K : Type} [Field K]
structure Hom (A B : Rep K) where
  f : ∀ i, A.X i →ₗ[K] B.X i
  nat : ∀ {i j} (p : Path i j) (x : A.X i), f j (A.act p x) = B.act p (f i x)
def Proj (A : Rep K) := ∀ (B C : Rep K) (q : Hom B C), (∀ i, Function.Surjective (q.f i)) → ∀ h : Hom A C, ∃ g : Hom A B, ∀ i x, q.f i (g.f i x) = h.f i x
theorem main : ∀ (K : Type) [Field K] (M : Rep K), ∃ (A B C D : Rep K) (a : Hom A M) (b : Hom B A) (c : Hom C B) (d : Hom D C), Proj A ∧ Proj B ∧ Proj C ∧ Proj D ∧ ∀ i, Function.Surjective (a.f i) ∧ LinearMap.range (b.f i) = LinearMap.ker (a.f i) ∧ LinearMap.range (c.f i) = LinearMap.ker (b.f i) ∧ LinearMap.range (d.f i) = LinearMap.ker (c.f i) ∧ Function.Injective (d.f i) := by sorry
end OMA.S_mo_467238
