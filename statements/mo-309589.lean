import Mathlib

/-! # How to understand extremal vectors?
https://mathoverflow.net/questions/309589
-/
namespace OMA.S_mo_309589

def Down {B I : Type} (f : I → B → Option B) (x y : B) : Prop := ∃ i, f i x = some y

def Path {B I : Type} (f : I → B → Option B) := Relation.ReflTransGen (fun x y => Down f x y ∨ Down f y x)

/-- Abstract crystal data. We use the standard highest-weight component structure: a connected component containing a primitive vertex is a copy of a lowering-generated highest-weight crystal. The generation hypothesis below does not identify its generator with the given vertex. Weyl elements move along undirected crystal paths (simple reflections act within strings). The order on weights is root dominance. -/
theorem main : ∀ {W B I L : Type} [Group W] [MulAction W B] [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [DistribMulAction W L]
    (wt : B → L) (a : I → L) (e f : I → B → Option B) (ε φ : I → B → ℕ) (p : I → B → ℤ),
    (∀ i b, e i b = none ↔ ε i b = 0) → (∀ i b, f i b = none ↔ φ i b = 0) →
    (∀ i b, p i b = (φ i b : ℤ) - ε i b) →
    (∀ (w : W) b, wt (w • b) = w • wt b) →
    (∀ i b c, e i b = some c ↔ f i c = some b) →
    (∀ i b c, e i b = some c → wt c = wt b + a i) →
    (∀ i b c, f i b = some c → wt c = wt b - a i) →
    (∀ i, 0 < a i) → (∀ (w : W) i, 0 < w • a i ∨ w • a i < 0) →
    (∀ (w : W) x, Path f x (w • x)) →
    (∀ x, (∀ i, e i x = none) → ∃ g, ∀ y, Path f x y → Relation.ReflTransGen (Down f) g y) →
    (∀ b : B, (∀ (w : W) i, e i (w • b) = none ∨ f i (w • b) = none) ↔
      ∀ (w : W) i, (ε i (w • b) : ℤ) + φ i (w • b) = |p i (w • b)|) ∧
    (∀ h : B, (∀ i, e i h = none) → ∀ (w : W) i, e i (w • h) = none ∨ f i (w • h) = none) := by sorry

end OMA.S_mo_309589
