import OMAReductions.R_Erdos624_erdos_624_R1

/-! Proof of H1. -/

open Filter Finset

private lemma existsEventuallySurjective_self {n : ℕ} (hn : 0 < n) :
    Erdos624.ExistsEventuallySurjective n n := by
  classical
  let x₀ : Fin n := ⟨0, hn⟩
  let f : Finset (Fin n) → Fin n := fun A =>
    if h : ∃ x : Fin n, A = {x} then Classical.choose h else x₀
  refine ⟨f, fun Y hY => ?_⟩
  have hYuniv : Y = Finset.univ := Finset.eq_univ_of_card Y (by simpa using le_antisymm (by simpa using Finset.card_le_univ Y) hY)
  rw [hYuniv]
  ext x
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.subset_univ, true_and, Finset.mem_univ, iff_true]
  refine ⟨{x}, ?_⟩
  have hex : ∃ y : Fin n, ({x} : Finset (Fin n)) = {y} := ⟨x, rfl⟩
  simp only [f, hex, dite_true]
  have hspec := Classical.choose_spec hex
  exact (Finset.singleton_injective hspec).symm

theorem OMA.solution : OMA.R_Erdos624_erdos_624_R1.H1 := by
  intro h2
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨k, hk⟩ := exists_nat_ge B
  obtain ⟨N₀, hN₀⟩ := h2 k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 0 < n := le_trans (le_max_right _ _) hn
  have hH_eq : Erdos624.H n = sInf {m : ℕ | Erdos624.ExistsEventuallySurjective n m} := by
    simp [Erdos624.H, hn1]
  have hH_mem : Erdos624.ExistsEventuallySurjective n (Erdos624.H n) := by
    rw [hH_eq]
    exact Nat.sInf_mem (s := {m : ℕ | Erdos624.ExistsEventuallySurjective n m}) ⟨n, existsEventuallySurjective_self hn1⟩
  have hpow : n * 2 ^ k ≤ 2 ^ (Erdos624.H n) := by
    by_contra hlt
    have hlt' : 2 ^ (Erdos624.H n) < n * 2 ^ k := by omega
    rcases hH_mem with ⟨f, hf⟩
    obtain ⟨Y, hYm, x, hx⟩ := hN₀ n hnN₀ (Erdos624.H n) hlt' f
    have himg := hf Y hYm
    have hx_mem : x ∈ Y.powerset.image f := by rw [himg]; exact Finset.mem_univ x
    rcases Finset.mem_image.mp hx_mem with ⟨A, hA, hfA⟩
    exact hx A (Finset.mem_powerset.mp hA) hfA
  have hpow_r : (n : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (Erdos624.H n) := by exact_mod_cast hpow
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.logb 2 ((n : ℝ) * (2 : ℝ) ^ k) ≤ Real.logb 2 ((2 : ℝ) ^ (Erdos624.H n)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_r
  have h1 : Real.logb 2 ((n : ℝ) * (2 : ℝ) ^ k) = Real.logb 2 (n : ℝ) + (k : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have h2' : Real.logb 2 ((2 : ℝ) ^ (Erdos624.H n)) = (Erdos624.H n : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  rw [h1, h2'] at hlog_le
  linarith
