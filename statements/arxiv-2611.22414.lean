import Mathlib

namespace OMA.S_arxiv_2611_22414

open scoped BigOperators Topology
open Filter MeasureTheory

/-- Entry indices retain the order and both dimensions of each factor. -/
abbrev MatrixEntry {N : ℕ} (d : Fin (N + 1) → ℕ) :=
  Σ j : Fin N, Fin (d j.succ) × Fin (d j.castSucc)

def factor {N : ℕ} {d : Fin (N + 1) → ℕ}
    (x : MatrixEntry d → ℝ) (j : Fin N) :
    Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ :=
  fun i k => x ⟨j, (i, k)⟩

/-- The product of the first k factors, with factor k on the left. -/
noncomputable def prefixProduct {N : ℕ} {d : Fin (N + 1) → ℕ}
    (x : MatrixEntry d → ℝ) :
    (k : ℕ) → (hk : k ≤ N) →
      Matrix (Fin (d ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (d 0)) ℝ
  | 0, _ => fun i l => if i.val = l.val then 1 else 0
  | k + 1, hk =>
    let j : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
    fun i l => ∑ z : Fin (d j.castSucc), factor x j i z *
      prefixProduct x k (Nat.le_of_lt j.isLt) z l

noncomputable def squaredFrobenius {N : ℕ} {d : Fin (N + 1) → ℕ}
    (x : MatrixEntry d → ℝ) : ℝ :=
  let M := prefixProduct x N le_rfl
  ∑ i, ∑ j, M i j ^ 2

noncomputable def smallBallProbability {N : ℕ} (d : Fin (N + 1) → ℕ)
    (ε : ℝ) : ℝ :=
  (Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1)).real
    {x | squaredFrobenius x ≤ ε}

/-- The rank-zero codimension evaluated at an occupation vector. -/
def occupationCost {N : ℕ} (n : ℕ) (ν e : Fin N → ℕ) : ℕ :=
  n * (n + 1) / 2 + ∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)

def levelsBelow {N : ℕ} (ν : Fin N → ℕ) (L : ℕ) : ℕ :=
  ∑ j, (L - ν j)

noncomputable def shellSize {N : ℕ} (ν : Fin N → ℕ) (L : ℕ) : ℕ :=
  (Finset.univ.filter (fun j => ν j ≤ L)).card

noncomputable def shellVolume (μ h : ℕ) : ℝ :=
  ∏ s ∈ Finset.range h, (Nat.factorial s : ℝ) / (Nat.factorial (μ - 1 - s) : ℝ)

noncomputable def gammaSuperfactorial (m : ℕ) : ℝ :=
  ∏ t ∈ Finset.Icc 1 m, Real.Gamma ((t : ℝ) / 2)

noncomputable def realParticleConstant {N : ℕ} (n C : ℕ)
    (ν e : Fin N → ℕ) : ℝ :=
  (2 : ℝ) ^ (-(N : ℝ) * (C : ℝ) / 2) / Real.Gamma ((C : ℝ) / 2 + 1) *
    ((∏ j, gammaSuperfactorial (e j)) / gammaSuperfactorial n) *
    ((∏ i, ∏ j ∈ Finset.univ.erase i,
      ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
        Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) /
      (∏ j, ∏ u ∈ Finset.Icc (e j + 1) n, Real.Gamma ((ν j + u : ℝ) / 2)))

/-- Tian, Conjecture E. The small-ball coefficient for a product of real
Gaussian matrices equals the shell volume times the particle constant. -/
theorem main :
    ∀ (N : ℕ) (_hN : 1 ≤ N) (d : Fin (N + 1) → ℕ)
    (_hd : ∀ i, 0 < d i) (m : Fin (N + 1)) (_hm : ∀ i, d m ≤ d i)
    (e : Fin N → ℕ) (he : ∑ j, e j = d m)
    (he_min : ∀ e' : Fin N → ℕ, (∑ j, e' j = d m) →
      occupationCost (d m) (fun j => d (m.succAbove j) - d m) e ≤
        occupationCost (d m) (fun j => d (m.succAbove j) - d m) e')
    (L : ℕ) (hL₁ : levelsBelow (fun j => d (m.succAbove j) - d m) L < d m)
    (hL₂ : d m ≤ levelsBelow (fun j => d (m.succAbove j) - d m) (L + 1)),
    let n := d m
    let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    Tendsto (fun ε : ℝ =>
      smallBallProbability d ε / (ε ^ ((C : ℝ) / 2) * (Real.log (1 / ε)) ^ q))
      (𝓝[>] 0) (𝓝 (shellVolume μ h * realParticleConstant n C ν e)) := by
  sorry

end OMA.S_arxiv_2611_22414
