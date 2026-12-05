import Mathlib

/-!
https://mathoverflow.net/questions/182455

Does the exponential growth rate of a weighted prefix tree exist almost
everywhere for every shift-invariant probability on binary sequences? Words
carry their lengths and bits. A cylinder consists of the streams matching a
word. Admissibility requires positive edge lengths, disjoint cylinders for
distinct children, and the stated uniform finite-prefix continuity. A vertex is
a path of successive choices, and its distance is the sum of their lengths.
The MathOverflow post has no answer, and the author's comment suggests a
positive conclusion.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_182455

open Set Filter MeasureTheory
open scoped Topology

abbrev BinaryStream := ℕ → Bool
abbrev BinaryWord := Σ k : ℕ, Fin k → Bool

def InCylinder (w : BinaryWord) (a : BinaryStream) : Prop := ∀ i : Fin w.1, a i.val = w.2 i

def prepend (w : BinaryWord) (a : BinaryStream) : BinaryStream := fun i =>
  if h : i < w.1 then w.2 ⟨i,h⟩ else a (i-w.1)

def leftShift (a : BinaryStream) : BinaryStream := fun i => a (i+1)

def Admissible (Ω : BinaryStream → Set BinaryWord) : Prop :=
  (∀ a w, w ∈ Ω a → 0 < w.1) ∧
  (∀ a u v, u ∈ Ω a → v ∈ Ω a → (∃ b, InCylinder u b ∧ InCylinder v b) → u = v) ∧
  (∀ n : ℕ, ∃ m : ℕ, ∀ a b : BinaryStream, (∀ i < m, a i = b i) →
    ∀ w : BinaryWord, w.1 ≤ n → (w ∈ Ω a ↔ w ∈ Ω b))

inductive TreePath (Ω : BinaryStream → Set BinaryWord) : BinaryStream → List BinaryWord → Prop
  | root (a) : TreePath Ω a []
  | step {a w ws} : w ∈ Ω a → TreePath Ω (prepend w a) ws → TreePath Ω a (w::ws)

def ball (Ω : BinaryStream → Set BinaryWord) (a : BinaryStream) (n : ℕ) : Set (List BinaryWord) :=
  {ws | TreePath Ω a ws ∧ (ws.map Sigma.fst).sum < n}

noncomputable def rate (Ω : BinaryStream → Set BinaryWord) (a : BinaryStream) (n : ℕ) : ℝ :=
  Real.log ((ball Ω a n).ncard : ℝ) / n

theorem main : ∀ Ω : BinaryStream → Set BinaryWord, Admissible Ω →
    ∀ μ : Measure BinaryStream, IsProbabilityMeasure μ → MeasurePreserving leftShift μ μ →
    ∀ᵐ a ∂μ, ∃ s : ℝ, Tendsto (rate Ω a) atTop (𝓝 s) := by
  sorry

end OMA.S_mo_182455
