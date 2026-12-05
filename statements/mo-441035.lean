import Mathlib
/-! # What is the variance of a multi-type branching process?
https://mathoverflow.net/questions/441035 -/
namespace OMA.S_mo_441035
abbrev Counts (s : ℕ) := Fin s → ℕ
def draw {s} (p : Fin s → ℝ) : ℕ → (Counts s → ℝ) → ℝ
| 0, f => f 0
| t+1, f => ∑ k, p k * draw p t (fun z => f (z + Pi.single k 1))
def births {s} (z : Counts s) : ℕ := ∑ k, (k.val+1)*z k
def gen {s} (p : Fin s → ℝ) (b : ℕ) : ℕ → (Counts s → ℝ) → ℝ
| 0, f => draw p b f
| n+1, f => gen p b n (fun z => draw p (births z) f)
def mu {s} (p : Fin s → ℝ) := ∑ k, p k * ((k.val:ℝ)+1)
def fac {s} (p : Fin s → ℝ) := ∑ k, p k * ((k.val:ℝ)+1) * k.val
def F (m a b : ℝ) : ℕ → ℝ
| 0 => b*(b-1)
| n+1 => m^2 * F m a b n + a*(b*m^n)
theorem main : ∀ {s} (p : Fin s → ℝ), (∀ k, 0 ≤ p k) → (∑ k, p k) = 1 → ∀ (r i j : Fin s) (n : ℕ), gen p (r.val+1) n (fun z => (z i : ℝ)*z j) = p i*p j*F (mu p) (fac p) (r.val+1) n + (if i=j then p i else 0)*((r.val+1)*(mu p)^n) := by sorry
end OMA.S_mo_441035
