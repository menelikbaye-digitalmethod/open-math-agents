import Mathlib

/-! # Bounds on Fourier coefficients for GL(3)
Source: https://mathoverflow.net/questions/355499

We use the GL(3) Hecke relation and the known axis mean-square estimates
(for the form and its contragredient) as the automorphic inputs. `cut Y`
indexes positive integers strictly below Y, so `cut (Real.sqrt x)` is
exactly the truncation by n² < x. The same constant works on both axes
by taking their maximum.
-/
namespace OMA.S_mo_355499

noncomputable def cut (Y : ℝ) : Finset ℕ := (Finset.range ⌈Y⌉₊).filter (0 < ·)

def Hecke (L : ℕ → ℕ → ℂ) : Prop := ∀ n m, 0 < n → 0 < m → L n m =
  ∑ d ∈ (n.gcd m).divisors, (ArithmeticFunction.moebius d : ℂ) * L (n/d) 1 * L 1 (m/d)

noncomputable def Axis (a : ℕ → ℂ) (p C : ℝ) : Prop := ∀ Y : ℝ, 0 < Y →
  ∑ k ∈ cut Y, ‖a k‖ ^ 2 ≤ C * Y ^ p

noncomputable def bound (a : ℕ → ℂ) (m : ℕ) (Y p C : ℝ) : ℝ :=
  (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, ‖a (m/d)‖ ^ 2 * (C * (Y / d) ^ p)

theorem main : ∀ (L : ℕ → ℕ → ℂ), Hecke L → ∀ (ε C : ℝ), 0 < ε → 0 < C →
    Axis (fun k => L k 1) (1+ε) C → Axis (L 1) (1+ε) C →
    ∀ (x : ℝ), 0 < x → ∀ m n : ℕ, 0 < m → 0 < n →
    (∑ k ∈ cut (Real.sqrt x), ‖L k m‖ ^ 2 ≤ bound (L 1) m (Real.sqrt x) (1+ε) C) ∧
    (∑ k ∈ cut x, ‖L n k‖ ^ 2 ≤ bound (fun j => L j 1) n x (1+ε) C) := by sorry

end OMA.S_mo_355499
