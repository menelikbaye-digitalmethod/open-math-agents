import FormalConjectures.ErdosProblems.«995»

namespace OMA.R_Erdos995_erdos_995_R1

/--
Reduces Erdős Problem 995 (`d=61`: for lacunary `n` and mean-zero `f ∈ L²([0, 1])`,
`∑_{k < N} f({α n_k}) = o(N √(log log N))` a.e.) to unit-`L²`-ball functions (`eLpNorm f 2 ≤ 1`)
with cleared squared integer-scale inequality
`K ^ 2 * (partialSum n f α N) ^ 2 ≤ N ^ 2 * Nat.log 2 (Nat.log 2 N)`, eliminating `IsLittleO`,
`Real.sqrt`, and `Real.log (Real.log N)`.
-/
def H1 : Prop :=
  (∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
    MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ 1 →
    ∫ x in (0 : ℝ)..1, f x = 0 →
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (K : ℝ) ^ 2 * (Erdos995.partialSum n f α N) ^ 2 ≤
          (N : ℝ) ^ 2 * (Nat.log 2 (Nat.log 2 N) : ℝ)) →
  ∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
    ∫ x in (0 : ℝ)..1, f x = 0 →
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      Asymptotics.IsLittleO Filter.atTop (Erdos995.partialSum n f α)
        (fun N : ℕ => (N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))))

def H2 : Prop :=
  ∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
    MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ 1 →
    ∫ x in (0 : ℝ)..1, f x = 0 →
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (K : ℝ) ^ 2 * (Erdos995.partialSum n f α N) ^ 2 ≤
          (N : ℝ) ^ 2 * (Nat.log 2 (Nat.log 2 N) : ℝ)

theorem main : H1 → H2 → type_of% @Erdos995.erdos_995 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos995_erdos_995_R1
