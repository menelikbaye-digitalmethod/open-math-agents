import Mathlib

/-!
# Exit time of an iid moving sum

Source: https://mathoverflow.net/questions/475860
Credit: @strickvl

The first possible exit is at time zero. The register holds n observations
and each fresh observation completes a window of size n+1. The transfer
integrates over the actual law of an observation. The example uses two
centered laws with variance one half and the same open interval.
-/

namespace OMA.S_mo_475860
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace WindowBlocks
variable {Ω : Type*} [MeasurableSpace Ω]

def slice (X : ℕ → Ω → ℝ) (N k : ℕ) (w : Ω) (i : Fin N) := X (k + i) w

def allowed (N : ℕ) (a b : ℝ) : Set (Fin N → ℝ) :=
  (fun x => ∑ i, x i) ⁻¹' Ioo a b

def good (X : ℕ → Ω → ℝ) (N : ℕ) (a b : ℝ) (k : ℕ) := slice X N k ⁻¹' allowed N a b

def survive (X : ℕ → Ω → ℝ) (N : ℕ) (a b : ℝ) (t : ℕ) : Set Ω :=
  {w | ∀ k < t, w ∈ good X N a b k}

noncomputable def single (ν : Measure ℝ) (N : ℕ) (a b : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin N => ν) (allowed N a b)

noncomputable def exitTime (X : ℕ → Ω → ℝ) (N : ℕ) (a b : ℝ) (w : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, (survive X N a b (k+1)).indicator 1 w
end WindowBlocks

namespace WindowTransfer

abbrev History (n : ℕ) := Fin n → ℝ

def advance {n : ℕ} (h : History n) (x : ℝ) : History n := fun i =>
  if hi : i.val+1<n then h ⟨i.val+1,hi⟩ else x

def pass {n : ℕ} (a b : ℝ) (h : History n) (x : ℝ) : Prop :=
  (∑ i,h i) + x ∈ Ioo a b

noncomputable def step {n : ℕ} (ν : Measure ℝ) (a b : ℝ) (g : History n → ℝ≥0∞)
    (h : History n) : ℝ≥0∞ := ∫⁻ x, if pass a b h x then g (advance h x) else 0 ∂ν
end WindowTransfer

namespace WindowExamples
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def threeAtom (p h : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac h + ENNReal.ofReal p • Measure.dirac (-h) +
    ENNReal.ofReal (1-2*p) • Measure.dirac 0

noncomputable abbrev small := threeAtom (1/4) 1

noncomputable abbrev large := threeAtom (1/16) 2

def win (X : ℕ → Ω → ℝ) (N k : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.Ico k (k+N), X i w

noncomputable def scaled (X : ℕ → Ω → ℝ) (N : ℕ) (mean : ℝ) (k : ℕ) (w : Ω) : ℝ :=
  win X N k w * ((N:ℝ)/(N-1))^k -
    mean * ∑ j ∈ Finset.range k, ((N:ℝ)/(N-1))^(j+1)
end WindowExamples

namespace WindowWitness
open WindowBlocks WindowExamples

abbrev Paths := ℕ → ℝ

def coordinate (t : ℕ) (w : Paths) := w t

noncomputable def iid (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure Paths :=
  Measure.infinitePi (fun _ : ℕ => ν)

noncomputable def lower (N : ℕ) := -(N:ℝ)-1/2

noncomputable def upper (N : ℕ) := (N:ℝ)+1/2

noncomputable def tau (N : ℕ) := exitTime coordinate N (lower N) (upper N)
end WindowWitness

open WindowBlocks WindowTransfer WindowExamples WindowWitness

theorem main :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℝ),
      (∀ k, Measurable (X k)) → iIndepFun X P → (∀ k, P.map (X k) = ν) →
      ∀ n (a b : ℝ),
        let N := n+1
        let q := single ν N a b
        let total := ∫⁻ w, exitTime X N a b w ∂P
        (∀ t, P (survive X N a b t) =
          ∫⁻ h, (step (n:=n) ν a b)^[t] (fun _ => 1) h ∂(Measure.pi fun _ : Fin n => ν)) ∧
        (∀ t, P (survive X N a b t) ≤ q^(t ⌈/⌉ N)) ∧
        total = ∑' t : ℕ, P (survive X N a b (t+1)) ∧
        (q = 1 → total = ∞) ∧ (q < 1 → total < ∞) ∧
        (∀ L : ℕ, let partialSum := ∑ t ∈ Finset.range (L*N), P (survive X N a b (t+1))
          partialSum ≤ total ∧ total ≤ partialSum + N*q^(L+1)/(1-q))) ∧
    (∃ ν₁ ν₂ : ProbabilityMeasure ℝ, (ν₁ : Measure ℝ) = small ∧ (ν₂ : Measure ℝ) = large ∧
      ∀ N : ℕ, 0 < N →
      (∫ x, x ∂(ν₁ : Measure ℝ)) = (∫ x, x ∂(ν₂ : Measure ℝ)) ∧
      variance (fun x : ℝ => x) (ν₁ : Measure ℝ) = variance (fun x : ℝ => x) (ν₂ : Measure ℝ) ∧
      (∀ᵐ w ∂iid (ν₁ : Measure ℝ), tau N w = ∞) ∧ (∀ᵐ w ∂iid (ν₂ : Measure ℝ), tau N w < ∞) ∧
      (∫⁻ w, tau N w ∂iid (ν₁ : Measure ℝ)) = ∞ ∧ (∫⁻ w, tau N w ∂iid (ν₂ : Measure ℝ)) < ∞ ∧
      (ENNReal.ofReal (1/16))^N ≤ iid (ν₂ : Measure ℝ) (good coordinate N (lower N) (upper N) 0)ᶜ) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, MemLp (X i) 2 P) →
      0 < variance (X 0) P → ∀ N : ℕ, 1 < N → ∀ (mean : ℝ) (h : ∀ k, StronglyMeasurable (win X N k)),
      ¬ Martingale (scaled X N mean) (Filtration.natural (win X N) h) P) := by
  sorry

end OMA.S_mo_475860
