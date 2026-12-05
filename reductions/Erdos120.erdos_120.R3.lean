import FormalConjectures.ErdosProblems.«120»

/-! A countable family of small holes can rule out all affine copies.
At stage m only a compact range of scales and translations must be hit.
A finite subset of the pattern suffices for each stage. -/
namespace OMA.R_Erdos120_erdos_120_R3

open MeasureTheory Set Erdos120

def H1 : Prop :=
  ∀ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) → (∑' m, volume (U m)) < 1 →
    MeasurableSet (Icc (0 : ℝ) 1 \ ⋃ m, U m) ∧
      0 < volume (Icc (0 : ℝ) 1 \ ⋃ m, U m)

def H2 : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
    (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
        ∃ x ∈ F, a * x + b ∈ U m

theorem main : H1 → H2 → type_of% @Erdos120.erdos_120 := by
  rintro glue blockers A hA
  obtain ⟨U, hopen, hsum, hit⟩ := blockers A hA
  obtain ⟨hm, hv⟩ := glue U hopen hsum
  refine ⟨_, hm, hv, ?_⟩
  intro a b ha hsub
  obtain ⟨m, hM⟩ := exists_nat_ge (max (max |a| |b|) (1 / |a|))
  have hab := (le_max_left _ _).trans hM
  have hscale := (div_le_iff₀ (abs_pos.mpr ha)).mp ((le_max_right _ _).trans hM)
  obtain ⟨F, hF, hhit⟩ := hit m
  obtain ⟨x, hx, hU⟩ := hhit a b hscale ((le_max_left _ _).trans hab) ((le_max_right _ _).trans hab)
  exact (hsub ⟨x, hF hx, rfl⟩).2 (mem_iUnion.mpr ⟨m, hU⟩)

end OMA.R_Erdos120_erdos_120_R3

