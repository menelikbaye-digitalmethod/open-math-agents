import OMAReductions.R_Erdos955_erdos_955_R1

-- Step Erdos955.erdos_955.R1.H1: hypothesis H1 of reduction Erdos955.erdos_955.R1
-- Credit: @circular-reference-101
-- H1 := (∀ A : Set ℕ,       (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →         m * ((Finset.range N).filter (fun n => n ∈ A)).card ≤ N) →       ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →         m * ((Finset.range N).filter (fun x => (∑ d ∈ x.properDivisors, d) ∈ A)).card ≤ N) →   ∀ A : Set ℕ, A.HasDensity 0 → {x | Erdos955.s x ∈ A}.HasDensity 0

theorem OMA.pd_eq (S : Set ℕ) [DecidablePred (· ∈ S)] (b : ℕ) :
    S.partialDensity Set.univ b = (((Finset.range b).filter (fun n => n ∈ S)).card : ℝ) / b := by
  have h1 : (S ∩ Set.univ) ∩ Set.Iio b = (((Finset.range b).filter (fun n => n ∈ S) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [and_comm]
  have h2 : Set.univ ∩ Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext x
    simp
  unfold Set.partialDensity
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

open Classical in
theorem OMA.dens_iff (S : Set ℕ) : S.HasDensity 0 ↔
    ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range N).filter (fun n => n ∈ S)).card ≤ N := by
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  constructor
  · intro h m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨N₀, hN⟩ := h (1 / m) (by positivity)
    refine ⟨max N₀ 1, fun N hN' => ?_⟩
    have h1 := hN N (le_trans (le_max_left _ _) hN')
    have hNpos : (0 : ℝ) < N := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN'
      exact_mod_cast this
    rw [OMA.pd_eq S N, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
      div_lt_div_iff₀ hNpos hm0, one_mul, mul_comm] at h1
    exact le_of_lt (by exact_mod_cast h1)
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN⟩ := h (m + 1) (by omega)
    refine ⟨max N₀ 1, fun N hN' => ?_⟩
    have h1 := hN N (le_trans (le_max_left _ _) hN')
    have hNpos : (0 : ℝ) < N := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN'
      exact_mod_cast this
    rw [OMA.pd_eq S N, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt ?_ hm
    rw [div_le_div_iff₀ hNpos (by positivity), one_mul, mul_comm]
    exact_mod_cast h1

theorem OMA.solution : OMA.R_Erdos955_erdos_955_R1.H1 := by
  intro h A hA
  classical
  rw [OMA.dens_iff]
  intro m hm
  obtain ⟨N₀, hN⟩ := h A ((OMA.dens_iff A).1 hA) m hm
  refine ⟨N₀, fun N hN' => ?_⟩
  have hs : ∀ x, Erdos955.s x = ∑ d ∈ x.properDivisors, d := by
    intro x
    unfold Erdos955.s
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have := hN N hN'
  simpa only [Set.mem_setOf_eq, hs] using this
