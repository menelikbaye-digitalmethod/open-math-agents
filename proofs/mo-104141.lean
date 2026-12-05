import OMAStatements.S_mo_104141

open Filter Topology

namespace ZetaAux
open OMA.S_mo_104141

lemma comp_mem {f : I01 → ℝ} (hf : f ∈ Ba1) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (fun x => φ (f x)) ∈ Ba1 := by
  obtain ⟨F, hF, hFf⟩ := hf
  exact ⟨fun n x => φ (F n x), fun n => hφ.comp (hF n),
    fun x => (hφ.tendsto _).comp (hFf x)⟩

lemma delta_mem (x : I01) : (fun y : I01 => if y = x then (1 : ℝ) else 0) ∈ Ba1 := by
  refine ⟨fun n y => max 0 (1 - ((n : ℝ) + 1) * dist y x), fun n => ?_, fun y => ?_⟩
  · fun_prop
  · by_cases hy : y = x
    · subst hy
      simp
    · simp only [hy, if_false]
      have hpos : 0 < dist y x := dist_pos.mpr hy
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist y x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : (1 : ℝ) / dist y x < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h2 : 1 ≤ ((n : ℝ) + 1) * dist y x := by
        rw [div_lt_iff₀ hpos] at h1
        linarith
      symm
      apply max_eq_left
      linarith

/-- The ideal of finitely supported Baire-one functions. -/
def finSupp : Ideal Ba1 where
  carrier := {f | (Function.support (f : I01 → ℝ)).Finite}
  add_mem' := by
    intro f g hf hg
    exact (hf.union hg).subset (Function.support_add _ _)
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    exact hf.subset (Function.support_mul_subset_right _ _)

lemma finSupp_ne_top : finSupp ≠ ⊤ := by
  intro h
  have h1 : (1 : Ba1) ∈ finSupp := by rw [h]; exact Submodule.mem_top
  change (Function.support ((1 : Ba1) : I01 → ℝ)).Finite at h1
  have : Function.support ((1 : Ba1) : I01 → ℝ) = Set.univ := by
    ext y; simp
  rw [this] at h1
  have hinf : (Set.univ : Set I01).Infinite := by
    rw [Set.infinite_univ_iff]
    exact Set.infinite_coe_iff.mpr (Set.Icc_infinite (by norm_num))
  exact hinf h1

theorem part1 : ∃ M : Ideal Ba1, M.IsMaximal ∧ ∀ x : I01, M ≠ M1 x := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal finSupp finSupp_ne_top
  refine ⟨M, hM, fun x hx => ?_⟩
  let d : Ba1 := ⟨_, delta_mem x⟩
  have hd : d ∈ finSupp := by
    change (Function.support (fun y : I01 => if y = x then (1 : ℝ) else 0)).Finite
    apply (Set.finite_singleton x).subset
    intro y hy
    rw [Set.mem_singleton_iff]
    by_contra h
    exact hy (by simp [h])
  have := hle hd
  rw [hx, M1, RingHom.mem_ker] at this
  change (if x = x then (1 : ℝ) else 0) = 0 at this
  simp at this

lemma unit_of_ge {f : Ba1} (hf : ∀ y, (1 / 2 : ℝ) ≤ (f : I01 → ℝ) y) : IsUnit f := by
  have hmem := comp_mem f.2 (φ := fun t => (max t (1 / 2))⁻¹) (by
    apply Continuous.inv₀ (by fun_prop)
    intro t; positivity)
  refine IsUnit.of_mul_eq_one (⟨_, hmem⟩ : Ba1) ?_
  apply Subtype.ext
  funext y
  change (f : I01 → ℝ) y * (max ((f : I01 → ℝ) y) (1 / 2))⁻¹ = 1
  rw [max_eq_left (hf y)]
  have : (f : I01 → ℝ) y ≠ 0 := by linarith [hf y]
  exact mul_inv_cancel₀ this

theorem part2 : IsPMRing Ba1 := by
  intro P hP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  refine ⟨M, ⟨hM, hPM⟩, ?_⟩
  rintro N ⟨hN, hPN⟩
  by_contra hne
  have hsup : M ⊔ N = ⊤ := by
    by_contra h
    have h1 : M ⊔ N = M := (hM.eq_of_le h le_sup_left).symm
    have h2 : N ≤ M := le_sup_right.trans h1.le
    exact hne (hN.eq_of_le hM.ne_top h2)
  have h1 : (1 : Ba1) ∈ M ⊔ N := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨m, hm, n, hn, hmn⟩ := Submodule.mem_sup.mp h1
  -- a = max (1/2 - m) 0, b = max (m - 1/2) 0
  let a : Ba1 := ⟨_, comp_mem m.2 (φ := fun t => max (1 / 2 - t) 0) (by fun_prop)⟩
  let b : Ba1 := ⟨_, comp_mem m.2 (φ := fun t => max (t - 1 / 2) 0) (by fun_prop)⟩
  have hab : a * b = 0 := by
    apply Subtype.ext
    funext y
    change max (1 / 2 - (m : I01 → ℝ) y) 0 * max ((m : I01 → ℝ) y - 1 / 2) 0 = 0
    rcases le_total ((m : I01 → ℝ) y) (1 / 2) with h | h
    · rw [max_eq_right (show (m : I01 → ℝ) y - 1 / 2 ≤ 0 by linarith)]; simp
    · rw [max_eq_right (show 1 / 2 - (m : I01 → ℝ) y ≤ 0 by linarith)]; simp
  have hmn' : ∀ y, (m : I01 → ℝ) y + (n : I01 → ℝ) y = 1 := by
    intro y
    have := congrArg (fun f : Ba1 => (f : I01 → ℝ) y) hmn
    simpa using this
  rcases hP.mem_or_mem (show a * b ∈ P by rw [hab]; exact P.zero_mem) with ha | hb
  · have hu : IsUnit (a + m) := unit_of_ge (fun y => by
      change (1 / 2 : ℝ) ≤ max (1 / 2 - (m : I01 → ℝ) y) 0 + (m : I01 → ℝ) y
      rcases le_total ((m : I01 → ℝ) y) (1 / 2) with h | h
      · rw [max_eq_left (show (0:ℝ) ≤ 1 / 2 - (m : I01 → ℝ) y by linarith)]; linarith
      · rw [max_eq_right (show 1 / 2 - (m : I01 → ℝ) y ≤ 0 by linarith)]; linarith)
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (M.add_mem (hPM ha) hm) hu)
  · have hu : IsUnit (b + n) := unit_of_ge (fun y => by
      change (1 / 2 : ℝ) ≤ max ((m : I01 → ℝ) y - 1 / 2) 0 + (n : I01 → ℝ) y
      have := hmn' y
      rcases le_total ((m : I01 → ℝ) y) (1 / 2) with h | h
      · rw [max_eq_right (show (m : I01 → ℝ) y - 1 / 2 ≤ 0 by linarith)]; linarith
      · rw [max_eq_left (show (0:ℝ) ≤ (m : I01 → ℝ) y - 1 / 2 by linarith)]; linarith)
    exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ (N.add_mem (hPN hb) hn) hu)

theorem solution_aux : (∃ M : Ideal Ba1, M.IsMaximal ∧ ∀ x : I01, M ≠ M1 x) ∧ IsPMRing Ba1 :=
  ⟨part1, part2⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_104141.main := ZetaAux.solution_aux
