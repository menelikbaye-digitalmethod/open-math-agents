import Mathlib

/-! # Can I use proximal algorithms on complex real-valued functions?
Source: https://mathoverflow.net/questions/212525
-/
namespace OMA.S_mo_212525
noncomputable section

def realify {ι : Type} (z : ι → ℂ) : ι × Bool → ℝ :=
  fun i => if i.2 then (z i.1).im else (z i.1).re

def unpack {ι : Type} (y : ι × Bool → ℝ) : ι → ℂ :=
  fun i => ⟨y (i,false), y (i,true)⟩

def cSq {ι : Type} [Fintype ι] (x y : ι → ℂ) : ℝ := ∑ i, ‖x i - y i‖ ^ 2

def rSq {ι : Type} [Fintype ι] (x y : ι × Bool → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

def dataError {N L : ℕ} (e : Fin L → Fin N → ℂ) (b : Fin L → ℂ)
    (X : Fin N × Fin L → ℂ) : ℝ :=
  ∑ l, ‖b l - ∑ n, star (e l n) * X (n,l)‖ ^ 2

def realError {N L : ℕ} (e : Fin L → Fin N → ℂ) (b : Fin L → ℂ)
    (Y : (Fin N × Fin L) × Bool → ℝ) : ℝ :=
  ∑ l, (((b l).re - ∑ n, ((e l n).re * Y ((n,l),false) +
      (e l n).im * Y ((n,l),true))) ^ 2 +
    ((b l).im - ∑ n, ((e l n).re * Y ((n,l),true) -
      (e l n).im * Y ((n,l),false))) ^ 2)

def nuclear {N L : ℕ} (X : Fin N × Fin L → ℂ) : ℝ :=
  let A : Matrix (Fin N) (Fin L) ℂ := fun n l => X (n,l)
  A.toEuclideanLin.singularValues.sum (fun _ s => s)

/-- The printed formula is the identity, unlike the standard proximal map.
Realification preserves convexity, corrected proximal subproblems, and the
reflection and relaxation arithmetic used in Douglas–Rachford splitting. The
application is stated with a parameter for the omitted residual bound. -/
theorem main :
    (∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℝ) (x z : ι → ℂ),
      IsMinOn (fun w => f x + cSq x w / 2) Set.univ z ↔ z = x) ∧
    (¬ IsMinOn (fun w : Fin 1 → ℂ => cSq w 0 + cSq (fun _ => 1) w / 2)
      Set.univ (fun _ => 1)) ∧
    (∀ (ι : Type) [Fintype ι], ∃ R : (ι → ℂ) ≃ₗ[ℝ] (ι × Bool → ℝ),
      (∀ x, R x = realify x) ∧
      (∀ x y, rSq (R x) (R y) = cSq x y) ∧
      (∀ f : (ι → ℂ) → ℝ,
        (ConvexOn ℝ Set.univ (f ∘ R.symm) ↔ ConvexOn ℝ Set.univ f) ∧
        ∀ (S : Set (ι → ℂ)) (γ : ℝ) (x z : ι → ℂ),
          IsMinOn (fun w => γ * f w + cSq x w / 2) S z ↔
          IsMinOn (fun w => γ * f (R.symm w) + rSq (R x) w / 2) (R '' S) (R z)) ∧
      (∀ (x p q : ι → ℂ) (a : ℝ), R ((2 : ℝ) • p - x) = (2 : ℝ) • R p - R x ∧
        R (x + a • (q - p)) = R x + a • (R q - R p))) ∧
    (∀ (N L : ℕ) (e : Fin L → Fin N → ℂ) (b : Fin L → ℂ) (δ : ℝ) X,
      (dataError e b X ≤ δ ∧ IsMinOn nuclear {W | dataError e b W ≤ δ} X) ↔
      (realError e b (realify X) ≤ δ ∧ IsMinOn (nuclear ∘ unpack)
        {Y | realError e b Y ≤ δ} (realify X))) := by sorry
end
end OMA.S_mo_212525
