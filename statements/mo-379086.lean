import Mathlib

/-!
# The stopped die game and its threshold for a positive expected payoff

Source: https://mathoverflow.net/questions/379086
Credit: @strickvl

A uniform independent roll has face x between 1 and n. As long as the counter
is positive, x ≤ k pays x and uses up one pending roll. A higher x costs x
and replaces that roll by x fresh rolls. Zero is absorbing.

The theorem distinguishes a finite positive terminal expectation, a finite
roll limit and a signed extended expectation on infinite paths. For the
three-sided critical game it gives every terminal payoff probability.
-/

namespace OMA.S_mo_379086

namespace DieStopped
noncomputable section


def children (k x : ℕ) : ℕ := if x≤k then 0 else x

def move (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, x => s+children k x

def gain (k x : ℕ) : ℝ := if x≤k then (x:ℝ) else -(x:ℝ)

def alive (s : ℕ) : ℝ := if s=0 then 0 else 1

def drift (n k : ℕ) : ℝ :=
  (2*(k:ℝ)*(k+1)-(n:ℝ)*(n+1))/(2*n)

abbrev Word (n N : ℕ) := Fin N → Fin n

def pathPay {n : ℕ} (k : ℕ) (pay : ℕ → ℝ) : (N s : ℕ) → Word n N → ℝ
  | 0,_,_ => 0
  | N+1,s,w =>
    let x := ((w 0).val+1)
    alive s*pay x+pathPay k pay N (move k s x) (Fin.tail w)

end
end DieStopped

namespace DieExtinction
noncomputable section
open Finset

def pgf (n k : ℕ) (s : ℝ) := ((k:ℝ)+∑ x ∈ Ioc k n,s^x)/n

def generation (n k g : ℕ) : ℝ → ℝ := (pgf n k)^[g]

def byDepth (n k g : ℕ) : ℝ := generation n k g 0

def q (n k : ℕ) := ⨆ g : ℕ,byDepth n k g

end
end DieExtinction

namespace DieStream
noncomputable section
open DieStopped MeasureTheory ProbabilityTheory
open scoped ENNReal

def atom (n : ℕ) : Measure (Fin n) :=
  (n:ℝ≥0∞)⁻¹ • Measure.count

def law (n : ℕ) : Measure (ℕ → Fin n) := Measure.infinitePi fun _ : ℕ => atom n

def initialWord {n : ℕ} (N : ℕ) (ω : ℕ → Fin n) : Word n N := fun i => ω i

def pay {n : ℕ} (k : ℕ) (w : ℕ → ℝ) (N s : ℕ) (ω : ℕ → Fin n) : ℝ :=
  pathPay k w N s (initialWord N ω)

def lifetime {n : ℕ} (k s : ℕ) (ω : ℕ → Fin n) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (pay k (fun _ => 1) N s ω)

def remaining {n : ℕ} (k : ℕ) : (N s : ℕ) → Word n N → ℕ
  | 0,s,_ => s
  | N+1,s,w => remaining k N (move k s ((w 0).val+1)) (Fin.tail w)

def emptyAt {n : ℕ} (k N s : ℕ) : Set (ℕ → Fin n) := {ω | remaining k N s (initialWord N ω)=0}

def terminates {n : ℕ} (k s : ℕ) : Set (ℕ → Fin n) := ⋃ N : ℕ, emptyAt k N s

def firstHit {n : ℕ} (k s : ℕ) (ω : ℕ → Fin n) : ℕ := ⌊(lifetime k s ω).toReal⌋₊

end
end DieStream

namespace DieDriftLaw
noncomputable section
open Classical
open scoped ENNReal

def partialSum {n : ℕ} (w : Fin n → ℝ) (N : ℕ) (ω : ℕ → Fin n) : ℝ :=
  ∑ i : Fin N, w (ω i)

def onInfinite {α : Type*} (s : Set α) (x : ℝ≥0∞) (f : α → ℝ≥0∞) (ω : α) : ℝ≥0∞ :=
  if ω ∈ s then x else f ω

end
end DieDriftLaw

namespace DieAnswer
noncomputable section
open DieStopped DieDriftLaw DieStream
open scoped ENNReal

def threshold (n : ℕ) := (Nat.sqrt (2*n*(n+1)+1)+1)/2

def score {n : ℕ} (k : ℕ) (x : Fin n) : ℝ := gain k (x.val+1)

def terminalPart {n : ℕ} (k : ℕ) (sign : ℝ) (forever : ℝ≥0∞) (ω : ℕ → Fin n) : ℝ≥0∞ :=
  onInfinite (terminates k 1)ᶜ forever
    (fun v => ENNReal.ofReal (sign * partialSum (score k) (firstHit k 1 v) v)) ω

end
end DieAnswer

namespace DieFinite
noncomputable section
open DieStopped DieStream MeasureTheory

def cash {n : ℕ} (k : ℕ) (ω : ℕ → Fin n) : ℝ := pay k (gain k) (firstHit k 1 ω) 1 ω

def finitePositive (n k : ℕ) : Prop :=
  (∀ᵐ ω ∂law n, ω∈terminates k 1) ∧ Integrable (cash (n:=n) k) (law n) ∧
    0 < ∫ ω, cash k ω ∂law n

end
end DieFinite

open Filter MeasureTheory DieStopped DieStream DieAnswer DieFinite
open scoped ENNReal Topology

theorem main :
    (∀ n k : ℕ, 1≤k → k≤n →
      (finitePositive n k ↔ k=n) ∧
      ((law n).real (terminates k 1) = DieExtinction.q n k) ∧
      ((law n).real (terminates k 1) = 1 ↔ n-1 ≤ k) ∧
      (∀ N : ℕ, 0 < (∫ ω, pay k (gain k) (N+1) 1 ω ∂law n) ↔ threshold n ≤ k) ∧
      (k<n → (∫⁻ ω, lifetime k 1 ω ∂law n)=⊤) ∧
      (k<n → ∀ sgn : ℝ, 0 < sgn*drift n k →
        (∫⁻ ω, terminalPart (n:=n) k (-sgn) 0 ω ∂law n)<⊤ ∧
        (∫⁻ ω, terminalPart (n:=n) k sgn ⊤ ω ∂law n)=⊤) ∧
      (drift n k=0 → ∀ᵐ ω ∂law n,
        let S := fun N => (DieDriftLaw.partialSum (score k) N ω : EReal)
        limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ ∧ ¬∃ y : EReal, Tendsto S atTop (𝓝 y))) ∧
    (∀ n : ℕ, 0<n → 1≤threshold n ∧ threshold n≤n ∧
      ∀ N : ℕ, (∫ ω, pay n (gain n) (N+1) 1 ω ∂law n)=((n:ℝ)+1)/2) ∧
    (∀ z : ℤ, (law 3).real {ω | cash (n:=3) 2 ω=(z:ℝ)} =
      6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1))) ∧
    ((∫⁻ ω, ENNReal.ofReal (cash (n:=3) 2 ω) ∂law 3)=⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (-(cash (n:=3) 2 ω)) ∂law 3)=⊤) := by
  sorry

end OMA.S_mo_379086
