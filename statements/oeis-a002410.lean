import Mathlib

namespace OMA.S_oeis_a002410
open Filter Topology

def OddComposite (m : ℕ) : Prop := Odd m ∧ 1 < m ∧ ¬m.Prime

noncomputable def weight (m : ℕ) : ℝ := m / (2:ℝ)^m.primeFactorsList.length

/-- The source starts at index one. Thus g n denotes its (n+1)-st odd composite. -/
def Sorted (g : ℕ → ℕ) : Prop :=
  (∀ n, OddComposite (g n)) ∧ StrictMono (fun n => weight (g n)) ∧
  (∀ m, OddComposite m → ∃ n, g n=m)

noncomputable def prediction (g : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  2*Real.pi*weight (g n) - (n+1:ℕ)/2 + c (n+1)

noncomputable def sqrtTerm (n : ℕ) := Real.sqrt n / 2
noncomputable def logTerm (n : ℕ) : ℝ := (1/Real.pi)*n/Real.log (n+1)

def Sublinear (c : ℕ → ℝ) :=
  Tendsto (fun n : ℕ => c (n+1)/(n+1:ℕ)) atTop (𝓝 0)

def PositiveZero (z : ℂ) :=
  riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im

def Statement : Prop :=
  (∃! g, Sorted g) ∧ Sublinear sqrtTerm ∧ Sublinear logTerm ∧
  ∀ g, Sorted g →
    Tendsto (fun n : ℕ => weight (g n)/(n+1:ℕ)) atTop (𝓝 0) ∧
    ∀ c, Sublinear c →
      Tendsto (fun n : ℕ => prediction g c n/(n+1:ℕ)) atTop (𝓝 (-(1:ℝ)/2)) ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, PositiveZero z →
        (n+1:ℕ)/4 ≤ (⌊z.im+1/2⌋₊:ℝ)-prediction g c n

theorem main : Statement := by sorry
end OMA.S_oeis_a002410
