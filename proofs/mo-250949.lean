import OMAStatements.S_mo_250949

namespace OMA.P250949

/-- Keep the coordinates of index `< n`, set the others to zero. -/
def cut {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun j => if j.val < n then x j else 0

theorem cut_contDiff {d k : ℕ} (n : ℕ) : ContDiff ℝ k (cut (d := d) n) := by
  rw [contDiff_pi]
  intro j
  unfold cut
  split_ifs
  · exact contDiff_apply ℝ ℝ j
  · exact contDiff_const

theorem cut_zero {d : ℕ} (x : Fin d → ℝ) : cut 0 x = 0 := by
  funext j; simp [cut]

theorem cut_d {d : ℕ} (x : Fin d → ℝ) : cut d x = x := by
  funext j; simp [cut, j.isLt]

theorem cut_succ {d : ℕ} (i : Fin d) (x : Fin d → ℝ) (hx : x i = 0) :
    cut (i.val + 1) x = cut i.val x := by
  funext j
  simp only [cut]
  by_cases hj : j = i
  · subst hj; simp [hx]
  · have : j.val ≠ i.val := fun h => hj (Fin.ext h)
    by_cases h1 : j.val < i.val
    · simp [h1, show j.val < i.val + 1 by omega]
    · simp [h1, show ¬ j.val < i.val + 1 by omega]

theorem mono_single {d : ℕ} (i : Fin d) (k : ℕ) (x : Fin d → ℝ) :
    ∏ j, x j ^ (Pi.single i k : Fin d → ℕ) j = x i ^ k := by
  rw [Fintype.prod_eq_single i]
  · simp
  · intro j hj; simp [hj]

theorem decomp {d k : ℕ} (_hk : 1 ≤ k) (R : (Fin d → ℝ) → ℝ) (hR : ContDiff ℝ k R)
    (h0 : R 0 = 0) :
    ∃ h : (Fin d → ℕ) → (Fin d → ℝ) → ℝ,
      (∀ x, R x = ∑ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
          (fun α => ∑ i, α i = k), h α x * ∏ i, x i ^ α i) ∧
      ∀ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
          (fun α => ∑ i, α i = k),
        ContDiff ℝ k (fun x => h α x * ∏ i, x i ^ α i) := by
  classical
  let g : ℕ → (Fin d → ℝ) → ℝ := fun n x => R (cut (n + 1) x) - R (cut n x)
  let e : Fin d → (Fin d → ℕ) := fun i => Pi.single i k
  let h : (Fin d → ℕ) → (Fin d → ℝ) → ℝ :=
    fun α x => ∑ i : Fin d, if α = e i then g i.val x / x i ^ k else 0
  have gcd : ∀ n, ContDiff ℝ k (g n) := fun n =>
    (hR.comp (cut_contDiff (n + 1))).sub (hR.comp (cut_contDiff n))
  have gzero : ∀ (i : Fin d) x, x i = 0 → g i.val x = 0 := by
    intro i x hx
    simp only [g]
    rw [cut_succ i x hx, sub_self]
  have key : ∀ α x, h α x * ∏ j, x j ^ α j = ∑ i : Fin d, if α = e i then g i.val x else 0 := by
    intro α x
    simp only [h]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hα
    · rw [hα]
      simp only [e]
      rw [mono_single]
      by_cases hx : x i = 0
      · rw [gzero i x hx]; simp
      · have : x i ^ k ≠ 0 := pow_ne_zero _ hx
        field_simp
    · simp
  have emem : ∀ i, e i ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
      (fun α => ∑ j, α j = k) := by
    intro i
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, e]
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · simp
  refine ⟨h, ?_, ?_⟩
  · intro x
    simp_rw [key]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq' _ _ _]
    have : ∑ i : Fin d, (if e i ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
        (fun α => ∑ j, α j = k) then g i.val x else 0) = ∑ i : Fin d, g i.val x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [if_pos (emem i)]
    rw [this, Fin.sum_univ_eq_sum_range (fun n => g n x) d]
    simp only [g]
    rw [Finset.sum_range_sub (fun n => R (cut n x)), cut_d, cut_zero, h0, sub_zero]
  · intro α _
    have : (fun x => h α x * ∏ i, x i ^ α i) =
        fun x => ∑ i : Fin d, if α = e i then g i.val x else 0 := by
      funext x; exact key α x
    rw [this]
    apply ContDiff.sum
    intro i _
    split_ifs
    · exact gcd i.val
    · exact contDiff_const

end OMA.P250949

theorem OMA.solution : type_of% @OMA.S_mo_250949.main := by
  intro d k hk f hf c hlo
  let R : (Fin d → ℝ) → ℝ := fun x => f x - ∑ α ∈ (Fintype.piFinset fun _ : Fin d =>
      Finset.range k).filter (fun α => ∑ i, α i ≤ k - 1), c α * ∏ i, x i ^ α i
  have hR : ContDiff ℝ k R := by
    apply hf.sub
    apply ContDiff.sum
    intro α _
    apply contDiff_const.mul
    apply contDiff_prod
    intro i _
    exact (contDiff_apply ℝ ℝ i).pow _
  have hlim : Filter.Tendsto R (nhds 0) (nhds 0) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k - 1 = 0 := by omega
      have h1 : R =o[nhds 0] (fun _ => (1 : ℝ)) := by
        have h2 : R =o[nhds 0] (fun x => ‖x‖ ^ (k - 1)) := hlo
        rw [hk1] at h2
        simpa only [pow_zero] using h2
      exact (Asymptotics.isLittleO_one_iff ℝ).1 h1
    · apply hlo.isBigO.trans_tendsto
      have hc : Continuous (fun x : Fin d → ℝ => ‖x‖ ^ (k - 1)) := by fun_prop
      have := hc.tendsto 0
      simp only [norm_zero] at this
      rw [zero_pow (by omega)] at this
      exact this
  have h0 : R 0 = 0 := tendsto_nhds_unique (hR.continuous.tendsto 0) hlim
  exact OMA.P250949.decomp hk R hR h0
