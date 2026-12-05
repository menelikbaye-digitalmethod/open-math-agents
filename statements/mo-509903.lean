import Mathlib

/-! # What is the correct category of complete objects?
https://mathoverflow.net/questions/509903

Concrete Hom formula for quotient towers: at each target level a map factors through some source quotient, and the resulting maps agree under transition. For complete targets such data are exactly continuous linear maps. -/
namespace OMA.S_mo_509903

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def Tower (G : ℕ → Submodule K W) (d : ∀ n, G (n+1) ≤ G n) :=
  {x : ∀ n, W ⧸ G n // ∀ n, Submodule.factor (d n) (x (n+1)) = x n}

def diag (G : ℕ → Submodule K W) (d : ∀ n, G (n+1) ≤ G n) (w : W) : Tower G d :=
  ⟨fun n => (G n).mkQ w, fun n => rfl⟩

def Data (F : ℕ → Submodule K V) (G : ℕ → Submodule K W) (d : ∀ n, G (n+1) ≤ G n) :=
  {a : ∀ n, V →ₗ[K] W ⧸ G n // (∀ n x, Submodule.factor (d n) (a (n+1) x) = a n x) ∧
    ∀ n, ∃ i, ∃ b : V ⧸ F i →ₗ[K] W ⧸ G n, a n = b.comp (F i).mkQ}

theorem main : ∀ (F : ℕ → Submodule K V) (G : ℕ → Submodule K W)
    (_ : F 0 = ⊤) (_ : G 0 = ⊤) (_ : ∀ n, F (n+1) ≤ F n) (d : ∀ n, G (n+1) ≤ G n),
    Function.Bijective (diag G d) → ∃ e : {f : V →ₗ[K] W // ∀ n, ∃ i, F i ≤ (G n).comap f} ≃ Data F G d,
    ∀ f n x, (e f).val n x = (G n).mkQ (f.val x) := by sorry
end OMA.S_mo_509903
