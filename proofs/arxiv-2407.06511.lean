import OMAStatements.S_arxiv_2407_06511

open OMA.S_arxiv_2407_06511
open scoped Pointwise

private theorem evaluation_mul {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (x y : Fin n → K) : evaluationSeries x * evaluationSeries y = evaluationSeries (x + y) := by
  simp only [evaluationSeries, Pi.add_apply, ← Finset.prod_mul_distrib,
    ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add]

private theorem inverse_mul {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    {Z W : Set (Fin n → K)} {F G : MvPowerSeries (Fin n) K}
    (hF : F ∈ inverseSystem Z) (hG : G ∈ inverseSystem W) :
    F * G ∈ inverseSystem (Z + W) := by
  have hp := Submodule.mul_mem_mul hF hG
  unfold inverseSystem at hp ⊢
  rw [Submodule.span_mul_span] at hp
  apply Submodule.span_mono _ hp
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨x+y, Set.add_mem_add hx hy, (evaluation_mul x y).symm⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06511.main := by
  intro K _ _ n Z W _ _ d e f g hf hg
  obtain ⟨F, hF, hFd, rfl⟩ := hf
  obtain ⟨G, hG, hGe, rfl⟩ := hg
  refine ⟨F * G, inverse_mul hF hG, ?_,
    MvPowerSeries.homogeneousComponent_mul_of_le_order hFd hGe⟩
  exact (by exact_mod_cast add_le_add hFd hGe : ↑(d+e) ≤ F.order + G.order).trans
    MvPowerSeries.le_order_mul
