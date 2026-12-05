import Mathlib

open scoped BigOperators

namespace OMA.S_mo_150548

variable {V W : Type}

def DownwardClosed (K : Finset (Finset V)) : Prop :=
  ∀ s ∈ K, ∀ t ⊆ s, t ∈ K

def Valid [DecidableEq W] (K : Finset (Finset V)) (L : Finset (Finset W))
    (x : V → W) : Prop :=
  ∀ s ∈ K, s.image x ∈ L

def agrees (S : Finset V) (x y : V → W) : Prop :=
  ∀ i ∈ S, x i = y i

instance [DecidableEq W] (K : Finset (Finset V)) (L : Finset (Finset W)) (x : V → W) :
    Decidable (Valid K L x) := by
  unfold Valid
  infer_instance

instance [DecidableEq W] (S : Finset V) (x y : V → W) : Decidable (agrees S x y) := by
  unfold agrees
  infer_instance

def completions [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (K : Finset (Finset V)) (L : Finset (Finset W)) (S : Finset V) (x : V → W) : ℕ :=
  (Finset.univ.filter (fun y ↦ Valid K L y ∧ agrees S y x)).card

structure Factor (V W : Type) where
  scope : Finset V
  value : (V → W) → ℕ

def IsLocal (f : Factor V W) : Prop :=
  ∀ x y, agrees f.scope x y → f.value x = f.value y

def val (F : List (Factor V W)) (x : V → W) : ℕ :=
  (F.map (fun f ↦ f.value x)).prod

def scopeUnion [DecidableEq V] (F : List (Factor V W)) : Finset V :=
  F.foldr (fun f S ↦ f.scope ∪ S) ∅

def faceFactor [DecidableEq W] (L : Finset (Finset W)) (s : Finset V) : Factor V W :=
  ⟨s, fun x ↦ if s.image x ∈ L then 1 else 0⟩

def bucket [DecidableEq V] (F : List (Factor V W)) (i : V) : List (Factor V W) :=
  F.filter (fun f ↦ decide (i ∈ f.scope))

def outside [DecidableEq V] (F : List (Factor V W)) (i : V) : List (Factor V W) :=
  F.filter (fun f ↦ !decide (i ∈ f.scope))

def eliminate [Fintype W] [DecidableEq V] (F : List (Factor V W)) (i : V) : Factor V W :=
  ⟨(scopeUnion (bucket F i)).erase i, fun x ↦ ∑ z : W, val (bucket F i) (Function.update x i z)⟩

def eliminateAll [Fintype W] [DecidableEq V] :
    List V → List (Factor V W) → List (Factor V W)
  | [], F => F
  | i :: is, F => eliminateAll is (eliminate F i :: outside F i)

def total [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (S : Finset V)
    (F : List (Factor V W)) (x : V → W) : ℕ :=
  ∑ y : V → W, if agrees Sᶜ y x then val F y else 0

def fromTable [DecidableEq V] (f : Factor V W) (w : W) (a : f.scope → W) : ℕ :=
  f.value (fun i ↦ if h : i ∈ f.scope then a ⟨i,h⟩ else w)

theorem main : ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W],
    (∀ (K : Finset (Finset V)) (L : Finset (Finset W)) (M : List (Finset V)),
      DownwardClosed L → (∀ s ∈ M, s ∈ K) →
      (∀ s ∈ K, ∃ t ∈ M, s ⊆ t) → ∀ (S : Finset V) (x : V → W),
        val (M.map (faceFactor L)) x = (if Valid K L x then 1 else 0) ∧
        (∀ f ∈ M.map (faceFactor L), IsLocal f) ∧
        total Sᶜ (M.map (faceFactor L)) x = completions K L S x) ∧
    (∀ (K : Finset (Finset V)) (L : Finset (Finset W)) (S : Finset V) (i : V)
        (x : V → W), i ∉ S →
      (∑ z : W, completions K L (insert i S) (Function.update x i z)) = completions K L S x) ∧
    (∀ (K : Finset (Finset V)) (L : Finset (Finset W)) (N : ℕ)
        (S : ℕ → Finset V) (x : V → W), S 0 = ∅ → S N = Finset.univ →
      0 < completions K L ∅ x →
      (∏ k ∈ Finset.range N, (completions K L (S (k+1)) x : ℚ) /
          completions K L (S k) x) =
        if Valid K L x then 1 / (completions K L ∅ x : ℚ) else 0) ∧
    (∀ (K : Finset (Finset V)), 0 < completions K K ∅ (id : V → V)) ∧
    (∀ (F : List (Factor V W)) (i : V), (∀ f ∈ F, IsLocal f) →
      IsLocal (eliminate F i) ∧ ∀ x,
        val (eliminate F i :: outside F i) x = ∑ z : W, val F (Function.update x i z)) ∧
    (∀ (F : List (Factor V W)) (is : List V) (x : V → W), is.Nodup →
      (∀ f ∈ F, IsLocal f) → val (eliminateAll is F) x = total is.toFinset F x) ∧
    (∀ (f : Factor V W), IsLocal f →
      Fintype.card (f.scope → W) = Fintype.card W ^ f.scope.card ∧
      ∀ w x, fromTable f w (fun i ↦ x i) = f.value x) := by
  sorry

end OMA.S_mo_150548

