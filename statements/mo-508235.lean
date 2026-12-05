import Mathlib

namespace OMA.S_mo_508235

def agrees (f g : ℤ → ℤ) (n : ℤ) : Set ℤ :=
  {x : ℤ | f (x + n) = g x}

noncomputable def c (f : ℤ ≃ ℤ) (g : ℤ → ℤ) (n : ℤ) : ℕ :=
  (agrees f g n).ncard

def g (m k : ℤ) : ℤ → ℤ :=
  fun x => if x = m then k else m

def r (f : ℤ ≃ ℤ) (m k : ℤ) : ℤ :=
  f.symm k - m

def ends (f g : ℤ → ℤ) : Prop :=
  ∃ n : ℤ, Set.Infinite (agrees f g n)

theorem main :
    (∀ (f : ℤ ≃ ℤ) (m k : ℤ), k ≠ m →
      c f (g m k) (r f m k) = 2 ∧
      (∀ n : ℤ, n ≠ r f m k → c f (g m k) n ≤ 1) ∧
      (r f m k = 0 ↔ k = f m)) ∧
    (∀ f h : ℤ ≃ ℤ,
      (∀ m k : ℤ, k ≠ m → r f m k = r h m k) → f = h) ∧
    (∃ e : ℕ → ℤ × ℤ,
      (∀ p : ℤ × ℤ, p.2 ≠ p.1 → ∃ n : ℕ, e n = p) ∧
      (∀ f h : ℤ ≃ ℤ,
        (∀ n : ℕ, (e n).2 ≠ (e n).1 →
          r f (e n).1 (e n).2 = r h (e n).1 (e n).2) → f = h)) ∧
    (∀ f : ℤ ≃ ℤ, ends f f) := by
  sorry

end OMA.S_mo_508235
