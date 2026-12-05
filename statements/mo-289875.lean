import Mathlib

namespace OMA.S_mo_289875

variable {A : Type u} [Ring A] [Algebra ℂ A]

abbrev Family (A : Type u) := List A → ℂ

def Cochains (r : ℕ) (f : Family A) : Prop :=
  f [] = 0 ∧
  (∀ n, ∃ φ : MultilinearMap ℂ (fun _ : Fin (n + 1) => A) ℂ,
    ∀ x : Fin (n + 1) → A, f (List.ofFn x) = φ x) ∧
  ∀ n, n % 2 ≠ r → ∀ x : Fin (n + 1) → A, f (List.ofFn x) = 0

def Bounded (L : ℕ) (f : Family A) : Prop := ∀ x, L < x.length → f x = 0

def differential (f : Family A) (x : List A) : ℂ :=
  letI : Inhabited A := ⟨0⟩
  if x.isEmpty then 0 else
    let n := x.length - 1
    let hoch := if n = 0 then 0 else
      (∑ i ∈ Finset.range n, (-1 : ℂ)^i *
        f (x.take i ++ [x[i]! * x[i+1]!] ++ x.drop (i+2))) +
      (-1 : ℂ)^n * f ((x.getLast! * x.head!) :: (x.tail.take (n-1)))
    let connes := ∑ j ∈ Finset.range (n+1), (-1 : ℂ)^(n*j) *
      (f (1 :: x.rotate j) - (-1 : ℂ)^(n+1) * f ((1 :: x.rotate j).rotate (n+1)))
    hoch + connes

abbrev Cycles (A : Type u) [Ring A] [Algebra ℂ A] (r : Fin 2) :=
  {f : Family A // Cochains r.val f ∧ (∃ L, Bounded L f) ∧ ∀ x, differential f x = 0}

def BoundaryVia (r : Fin 2) (L : ℕ) (z w : Cycles A r) : Prop :=
  ∃ f : Family A, Cochains (1 - r.val) f ∧ Bounded L f ∧
    ∀ x, z.val x - w.val x = differential f x

abbrev Stages (A : Type u) [Ring A] [Algebra ℂ A] (r : Fin 2) :=
  Σ n : ℕ, {z : Cycles A r // Bounded (2*n + r.val + 1) z.val}

def AtCommonStage {r : Fin 2} (s t : Stages A r) : Prop :=
  ∃ m, s.1 ≤ m ∧ t.1 ≤ m ∧ BoundaryVia r (2*m + r.val) s.2.val t.2.val

def PeriodicBoundary {r : Fin 2} (z w : Cycles A r) : Prop :=
  ∃ L, BoundaryVia r L z w

theorem main :
    ∀ (A : Type u) [Ring A] [Algebra ℂ A] (r : Fin 2),
      ∃ e : Quot (@AtCommonStage A _ _ r) ≃ Quot (@PeriodicBoundary A _ _ r),
        ∀ s : Stages A r, e (Quot.mk _ s) = Quot.mk _ s.2.val := by
  sorry

end OMA.S_mo_289875
