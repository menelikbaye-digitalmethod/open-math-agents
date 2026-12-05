import Mathlib
/-! # RIP of the sensing matrix sampled from biased Bernoulli distribution
https://mathoverflow.net/questions/180183 -/
namespace OMA.S_mo_180183
noncomputable def avg (p : ℝ) : (n : ℕ) → ((Fin (n+1) → Bool) → ℝ) → ℝ
  | 0, f => p*f (fun _ => true) + (1-p)*f (fun _ => false)
  | n+1, f => p * avg p n (fun r => f (Fin.cons true r)) + (1-p) * avg p n (fun r => f (Fin.cons false r))
noncomputable def rows (p : ℝ) (n : ℕ) : (m : ℕ) → ((Fin (m+1) → Fin (n+1) → Bool) → ℝ) → ℝ
  | 0, f => avg p n (fun r => f (fun _ => r))
  | m+1, f => avg p n (fun r => rows p n m (fun A => f (Fin.cons r A)))
def sign (b : Bool) : ℝ := if b then 1 else -1
def RIP {m n : ℕ} (A : Fin m → Fin n → Bool) (d : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (Finset.univ.filter (fun j => x j ≠ 0)).card ≤ 2 →
    let q := ∑ j, (x j)^2
    let y := ∑ i, (∑ j, sign (A i j) * x j)^2
    (1-d)*m*q ≤ y ∧ y ≤ (1+d)*m*q
open Classical in
theorem main : ∀ (p d : ℝ), 0 < p → p < 1 → p ≠ 1/2 → 0 < d → d < (2*p-1)^2 →
  ∀ n m : ℕ, rows p (n+1) m (fun A => if RIP A d then 1 else 0) ≤ 1 / ((m+1) * ((2*p-1)^2-d)^2) := by sorry
end OMA.S_mo_180183
