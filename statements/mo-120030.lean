import Mathlib
/-! # Representation-theoretic foundations for facts about binary forms and their duals
https://mathoverflow.net/questions/120030 -/
namespace OMA.S_mo_120030
abbrev Word (n k : ℕ) := Fin k → Fin n
abbrev V (n : ℕ) := Fin n → ℤ
abbrev T (n k : ℕ) := MultilinearMap ℤ (fun _ : Fin k => V n) ℤ
abbrev B := V 2 →ₗ[ℤ] V 2 →ₗ[ℤ] ℤ
/-- The multiplicities of the letters in a tensor word give the exponent vector of its monomial. -/
def weight {n k} (w : Word n k) := fun j => (Finset.univ.filter (fun i => w i = j)).card
def weights (n k) := Finset.univ.image (@weight n k)
abbrev A (n k) := ↥(weights n k)
def wt {n k} (w : Word n k) : A n k := ⟨weight w, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
def fiber {n k} (a : A n k) := Finset.univ.filter (fun w : Word n k => wt w = a)
noncomputable def expand {n k} (c : Word n k → ℤ) : T n k := ∑ w, c w • (MultilinearMap.mkPiAlgebra ℤ (Fin k) ℤ).compLinearMap (fun i => LinearMap.proj (w i))
def fiberSum {n k} (c : Word n k → ℤ) (a : A n k) : ℤ := ∑ w ∈ fiber a, c w
def Symm {n k} (F : T n k) := ∀ (e : Equiv.Perm (Fin k)) v, F (v ∘ e) = F v

theorem main : (∀ n k, Function.Bijective (@expand n k) ∧ Function.Surjective (@fiberSum n k) ∧
    (∀ c : Word n k → ℤ, Symm (expand c) ↔ ∃ d : A n k → ℤ, ∀ w, c w = d (wt w)) ∧
    (∀ (c : Word n k → ℤ) (x : V n), expand c (fun _ => x) = ∑ a : A n k, fiberSum c a * ∏ j, x j ^ a.val j) ∧
    (∀ b : A n k → ℤ, (∃ c, Symm (expand c) ∧ fiberSum c = b) ↔ ∀ a, ((fiber a).card : ℤ) ∣ b a)) ∧
    (∀ a b c : ℤ, (∃ F : B, (∀ x y, F x y = F y x) ∧ ∀ x, F x x = a*x 0^2 + b*x 0*x 1 + c*x 1^2) ↔ (2 : ℤ) ∣ b) := by sorry
end OMA.S_mo_120030
