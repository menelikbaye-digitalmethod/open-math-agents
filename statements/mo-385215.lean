import Mathlib
/-! # Macdonald's conjugation identity (3.9)
https://mathoverflow.net/questions/385215

On the degree n power-sum basis we use multiplicity vectors. The constant term
multiplies by exp(sum (1-t^(-s)) p_s z^s/s) after substituting
p_s + (q^s-1) z^(-s) for p_s. The index r counts the retained factors.
-/
namespace OMA.S_mo_385215
open scoped BigOperators
abbrev Counts (n : ℕ) := Fin n → Fin (n+1)
def wt {n : ℕ} (x : Counts n) := ∑ i, (i.val+1)* (x i).val
abbrev Basis (n : ℕ) := {x : Counts n // wt x = n}
noncomputable def diag {K : Type*} [Field K] {n : ℕ} (u : Fin n → K) (x : Counts n) := ∏ i, u i ^ (x i).val
noncomputable def w {K : Type*} [Field K] (q t : K) (s : ℕ) := (-1 : K)^(s-1)*(1-q^s)/(1-t^s)
noncomputable def omega {K : Type*} [Field K] {n : ℕ} (q t : K) (f : Basis n → K) (x : Basis n) := diag (fun i => w q t (i.val+1)) x.val * f x
noncomputable def term {K : Type*} [Field K] {n : ℕ} (q t : K) (x y r : Counts n) : K := ∏ i, let s : ℕ := i.val+1; let a := (x i).val-(r i).val; let b := (y i).val-(r i).val; (((x i).val.choose (r i).val : ℕ) : K) * (q^s-1)^a * (((1-(t⁻¹)^s)/(s:K))^b / (b.factorial : K))
noncomputable def E {K : Type*} [Field K] {n : ℕ} (q t : K) (f : Basis n → K) (y : Basis n) : K := ((∑ x : Basis n, ∑ r : Counts n, if (∀ i, r i ≤ x.val i ∧ r i ≤ y.val i) then term q t x.val y.val r * f x else 0) - f y) / ((q-1)*(1-t⁻¹))
theorem main : ∀ (K : Type*) [Field K] [CharZero K] (q t : K), q ≠ 0 → t ≠ 0 → (∀ s : ℕ, 0 < s → q^s ≠ 1) → (∀ s : ℕ, 0 < s → t^s ≠ 1) → ∀ (n : ℕ) (f : Basis n → K), omega q t (E q t (omega t q f)) = E t⁻¹ q⁻¹ f := by sorry
end OMA.S_mo_385215
