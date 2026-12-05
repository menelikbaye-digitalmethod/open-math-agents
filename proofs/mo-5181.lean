import OMAStatements.S_mo_5181

open Filter Topology
open scoped BigOperators ContDiff Classical

namespace Mo5181Disproof

/-! ### Step 1: The counterexample function `f` and its finite-support invariance -/

private noncomputable def counterexample (x : ℝ →₀ ℝ) : ℝ :=
  ∑ S ∈ x.support.powerset.erase ∅,
    ((2 * (S.card : ℝ) ^ 2) ^ (2 * S.card)) * ∏ α ∈ S, (x α) ^ 2

private lemma counterexample_zero : counterexample 0 = 0 := by
  simp [counterexample]

private lemma counterexample_eq_sum_of_support_subset {x : ℝ →₀ ℝ} {F : Finset ℝ}
    (hF : x.support ⊆ F) :
    counterexample x =
      ∑ S ∈ F.powerset.erase ∅,
        ((2 * (S.card : ℝ) ^ 2) ^ (2 * S.card)) * ∏ α ∈ S, (x α) ^ 2 := by
  unfold counterexample
  apply Finset.sum_subset (Finset.erase_subset_erase ∅ (Finset.powerset_mono.mpr hF))
  intro S hS hnot
  have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  have hnsub : ¬ S ⊆ x.support := by
    intro hsub
    exact hnot (Finset.mem_erase.mpr ⟨hSne, Finset.mem_powerset.mpr hsub⟩)
  obtain ⟨α, hαS, hαnot⟩ := Finset.not_subset.mp hnsub
  have hxα : x α = 0 := Finsupp.notMem_support_iff.mp hαnot
  have hprod : ∏ β ∈ S, (x β) ^ 2 = 0 :=
    Finset.prod_eq_zero hαS (by simp [hxα])
  simp [hprod]

/-! ### Step 2: Every weakly-smooth curve is locally finitely supported -/

private noncomputable def weights (c : ℝ → (ℝ →₀ ℝ)) (t α : ℕ → ℝ) : ℕ → ℝ
  | n =>
    ((n : ℝ) - ∑ k ∈ (Finset.range n).attach,
      weights c t α k.1 * c (t n) (α k.1)) / c (t n) (α n)
termination_by n => n
decreasing_by exact Finset.mem_range.mp k.2

private lemma weights_eq (c : ℝ → (ℝ →₀ ℝ)) (t α : ℕ → ℝ) (n : ℕ) :
    weights c t α n =
      ((n : ℝ) - ∑ k ∈ Finset.range n, weights c t α k * c (t n) (α k)) / c (t n) (α n) := by
  rw [weights]
  congr 2
  exact Finset.sum_attach (Finset.range n) (fun k => weights c t α k * c (t n) (α k))

private lemma locally_finitely_supported
    {c : ℝ → (ℝ →₀ ℝ)}
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t : ℝ => ψ (c t))
    (t₀ : ℝ) :
    ∃ δ > 0, ∃ F : Finset ℝ, ∀ t, |t - t₀| < δ → (c t).support ⊆ F := by
  by_contra h
  push Not at h
  have hex : ∀ (n : ℕ) (F : Finset ℝ),
      ∃ p : ℝ × ℝ, |p.1 - t₀| < 1 / ((n : ℝ) + 1) ∧ p.2 ∈ (c p.1).support ∧ p.2 ∉ F := by
    intro n F
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ht, hnsub⟩ := h (1 / ((n : ℝ) + 1)) hpos F
    obtain ⟨α, hα1, hα2⟩ := Finset.not_subset.mp hnsub
    exact ⟨(t, α), ht, hα1, hα2⟩
  let next : ℕ → Finset ℝ → ℝ × ℝ := fun n F => (hex n F).choose
  let acc : ℕ → Finset ℝ := Nat.rec (c t₀).support (fun n F => F ∪ (c (next n F).1).support)
  let t : ℕ → ℝ := fun n => (next n (acc n)).1
  let α : ℕ → ℝ := fun n => (next n (acc n)).2
  have hnext : ∀ n, |t n - t₀| < 1 / ((n : ℝ) + 1) ∧ α n ∈ (c (t n)).support ∧ α n ∉ acc n :=
    fun n => (hex n (acc n)).choose_spec
  have hacc_mono : Monotone acc := by
    refine monotone_nat_of_le_succ fun n => ?_
    exact Finset.subset_union_left
  have hsupp_sub_acc : ∀ {k n : ℕ}, k < n → (c (t k)).support ⊆ acc n := by
    intro k n hkn
    exact Finset.subset_union_right.trans (hacc_mono hkn)
  have hα_not_mem_prev : ∀ {k n : ℕ}, k < n → α n ∉ (c (t k)).support := by
    intro k n hkn hmem
    exact (hnext n).2.2 (hsupp_sub_acc hkn hmem)
  have hα_inj : Function.Injective α := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact False.elim ((hnext n).2.2 (hsupp_sub_acc hlt (hmn ▸ (hnext m).2.1)))
    · exact heq
    · exact False.elim ((hnext m).2.2 (hsupp_sub_acc hgt (hmn.symm ▸ (hnext n).2.1)))
  let w : ℕ → ℝ := weights c t α
  let g : ℝ → ℝ := fun r => if hr : ∃ k, α k = r then w hr.choose else 0
  have hg_α : ∀ k, g (α k) = w k := by
    intro k
    have hexk : ∃ m, α m = α k := ⟨k, rfl⟩
    simp only [g, dif_pos hexk]
    congr 1
    exact hα_inj hexk.choose_spec
  let ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ g
  have hψ_eval : ∀ n, ψ (c (t n)) = (n : ℝ) := by
    intro n
    let I : Finset ℝ := (Finset.range (n + 1)).image α
    have hψ_sum : ψ (c (t n)) = ∑ r ∈ (c (t n)).support, c (t n) r * g r := by
      simp [ψ, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    have hsum1 :
        ∑ r ∈ (c (t n)).support, c (t n) r * g r =
          ∑ r ∈ (c (t n)).support ∪ I, c (t n) r * g r := by
      apply Finset.sum_subset Finset.subset_union_left
      intro r _ hrnot
      simp [Finsupp.notMem_support_iff.mp hrnot]
    have hsum2 :
        ∑ r ∈ I, c (t n) r * g r =
          ∑ r ∈ (c (t n)).support ∪ I, c (t n) r * g r := by
      apply Finset.sum_subset Finset.subset_union_right
      intro r hrU hrnotI
      have hrS : r ∈ (c (t n)).support := by
        rcases Finset.mem_union.mp hrU with hS | hI
        · exact hS
        · exact False.elim (hrnotI hI)
      have hno : ¬ ∃ m, α m = r := by
        rintro ⟨m, rfl⟩
        by_cases hmn : m ≤ n
        · exact hrnotI (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), rfl⟩)
        · exact hα_not_mem_prev (Nat.lt_of_not_ge hmn) hrS
      simp [g, dif_neg hno]
    have hsumI :
        ∑ r ∈ I, c (t n) r * g r =
          ∑ k ∈ Finset.range (n + 1), c (t n) (α k) * w k := by
      rw [Finset.sum_image (fun a _ b _ hab => hα_inj hab)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg_α k]
    have hne : c (t n) (α n) ≠ 0 := Finsupp.mem_support_iff.mp (hnext n).2.1
    rw [hψ_sum, hsum1, ← hsum2, hsumI, Finset.sum_range_succ]
    have hcomm :
        ∑ k ∈ Finset.range n, c (t n) (α k) * w k =
          ∑ k ∈ Finset.range n, w k * c (t n) (α k) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcomm, show w n = weights c t α n from rfl, weights_eq]
    rw [mul_div_cancel₀ _ hne]
    ring
  have ht_tendsto : Tendsto t atTop (𝓝 t₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [one_div] using h1
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hinv
    rw [Real.norm_eq_abs]
    exact le_of_lt (hnext n).1
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 (ψ (c t₀))) := by
    have hcont : Tendsto (fun n => ψ (c (t n))) atTop (𝓝 (ψ (c t₀))) :=
      ((hc ψ).continuous.continuousAt.tendsto).comp ht_tendsto
    simpa only [hψ_eval] using hcont
  have hlt : ∀ᶠ n : ℕ in atTop, (n : ℝ) < ψ (c t₀) + 1 :=
    hlim.eventually (Iio_mem_nhds (lt_add_one (ψ (c t₀))))
  have hge : ∀ᶠ n : ℕ in atTop, ψ (c t₀) + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop (ψ (c t₀) + 1))
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  linarith

/-! ### Step 3: `counterexample` is smooth along every weakly-smooth curve -/

private lemma counterexample_comp_contDiff
    {c : ℝ → (ℝ →₀ ℝ)}
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t : ℝ => ψ (c t)) :
    ContDiff ℝ ∞ fun t : ℝ => counterexample (c t) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  obtain ⟨δ, hδ, F, hF⟩ := locally_finitely_supported hc t₀
  let G : ℝ → ℝ := fun t =>
    ∑ S ∈ F.powerset.erase ∅,
      ((2 * (S.card : ℝ) ^ 2) ^ (2 * S.card)) * ∏ α ∈ S, (Finsupp.lapply (R := ℝ) α (c t)) ^ 2
  have hprod_cd : ∀ S : Finset ℝ,
      ContDiff ℝ ∞ fun t => ∏ α ∈ S, (Finsupp.lapply (R := ℝ) α (c t)) ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      have hfun : (fun t => ∏ α ∈ insert a s, (Finsupp.lapply (R := ℝ) α (c t)) ^ 2) =
          fun t => (Finsupp.lapply (R := ℝ) a (c t)) ^ 2 *
            ∏ α ∈ s, (Finsupp.lapply (R := ℝ) α (c t)) ^ 2 := by
        ext t
        exact Finset.prod_insert ha
      rw [hfun]
      exact ((hc (Finsupp.lapply (R := ℝ) a)).pow 2).mul ih
  have hG : ContDiff ℝ ∞ G := by
    refine ContDiff.sum fun S _ => ?_
    exact contDiff_const.mul (hprod_cd S)
  have heq : (fun t => counterexample (c t)) =ᶠ[𝓝 t₀] G := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hδ) fun t ht => ?_
    have habs : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    exact counterexample_eq_sum_of_support_subset (hF t habs)
  exact hG.contDiffAt.congr_of_eventuallyEq heq

/-! ### Step 4: Discontinuity of `counterexample` at `0` for `ε = 1` -/

private lemma refute_main : ¬ (type_of% @OMA.S_mo_5181.main) := by
  intro hmain
  obtain ⟨p, hp⟩ := hmain counterexample (fun c hc => counterexample_comp_contDiff hc) 0 1 zero_lt_one
  let A : ℕ → Set ℝ := fun N => {α : ℝ | p (Finsupp.single α 1) ≤ (N : ℝ)}
  have hunion : (⋃ N : ℕ, A N) = Set.univ := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_ofPred_eq]
    exact exists_nat_ge (p (Finsupp.single α 1))
  have hexInf : ∃ N : ℕ, (A N).Infinite := by
    by_contra hfin
    push Not at hfin
    have hcount : (Set.univ : Set ℝ).Countable := by
      rw [← hunion]
      exact Set.countable_iUnion fun N => (hfin N).countable
    exact not_countable (Set.countable_univ_iff.mp hcount)
  obtain ⟨N, hInf⟩ := hexInf
  let k : ℕ := N + 1
  obtain ⟨T, hTsub, hTcard⟩ := hInf.exists_subset_card_eq k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  let t : ℝ := 1 / (2 * (k : ℝ) ^ 2)
  have htpos : 0 < t := by positivity
  let y : ℝ →₀ ℝ := ∑ α ∈ T, Finsupp.single α t
  have hy_apply : ∀ α, y α = if α ∈ T then t else 0 := by
    intro α
    simp only [y, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hα : α ∈ T
    · simp [hα]
    · simp [hα]
  have hy_support : y.support = T := by
    ext α
    simp only [Finsupp.mem_support_iff, hy_apply]
    by_cases hα : α ∈ T
    · simp [hα, ne_of_gt htpos]
    · simp [hα]
  have hp_sum : ∀ U : Finset ℝ, p (∑ α ∈ U, Finsupp.single α t) ≤ ∑ α ∈ U, p (Finsupp.single α t) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [map_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)
  have hpy : p (y - 0) < 1 := by
    rw [sub_zero]
    calc
      p y ≤ ∑ α ∈ T, p (Finsupp.single α t) := hp_sum T
      _ = ∑ α ∈ T, t * p (Finsupp.single α 1) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        have hsmul : Finsupp.single α t = t • Finsupp.single α (1 : ℝ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos htpos]
      _ ≤ ∑ _α ∈ T, t * (N : ℝ) := by
        refine Finset.sum_le_sum fun α hα => ?_
        exact mul_le_mul_of_nonneg_left (hTsub hα) (le_of_lt htpos)
      _ = (k : ℝ) * (t * (N : ℝ)) := by
        simp [hTcard]
      _ = (N : ℝ) / (2 * (k : ℝ)) := by
        dsimp [t]
        field_simp [ne_of_gt hkpos]
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        have hkN : (k : ℝ) = (N : ℝ) + 1 := by simp [k]
        linarith
  have hTmem : T ∈ y.support.powerset.erase ∅ := by
    rw [hy_support, Finset.mem_erase, Finset.mem_powerset]
    refine ⟨?_, Finset.Subset.refl T⟩
    intro hEmpty
    have : k = 0 := by rw [← hTcard, hEmpty]; simp
    exact Nat.succ_ne_zero N this
  have hcy_ge : 1 ≤ counterexample y := by
    have hterm :
        ((2 * (T.card : ℝ) ^ 2) ^ (2 * T.card)) * ∏ α ∈ T, (y α) ^ 2 ≤ counterexample y := by
      unfold counterexample
      refine Finset.single_le_sum
        (f := fun S => ((2 * (S.card : ℝ) ^ 2) ^ (2 * S.card)) * ∏ α ∈ S, (y α) ^ 2)
        (fun S _ => by positivity) hTmem
    have hprod : ∏ α ∈ T, (y α) ^ 2 = t ^ (2 * k) := by
      calc
        ∏ α ∈ T, (y α) ^ 2 = ∏ _α ∈ T, t ^ 2 := by
          refine Finset.prod_congr rfl fun α hα => ?_
          rw [hy_apply, if_pos hα]
        _ = (t ^ 2) ^ k := by simp [hTcard]
        _ = t ^ (2 * k) := by rw [← pow_mul]
    have hval : ((2 * (T.card : ℝ) ^ 2) ^ (2 * T.card)) * ∏ α ∈ T, (y α) ^ 2 = 1 := by
      rw [hprod, hTcard, ← mul_pow]
      have hmul : (2 * (k : ℝ) ^ 2) * t = 1 := by
        dsimp [t]
        field_simp [ne_of_gt hkpos]
      rw [hmul, one_pow]
    linarith
  have hlt1 := hp y hpy
  rw [counterexample_zero, sub_zero, abs_of_nonneg (by linarith)] at hlt1
  linarith

end Mo5181Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5181.main) :=
  Mo5181Disproof.refute_main
