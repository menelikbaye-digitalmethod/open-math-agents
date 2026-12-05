import OMAStatements.S_mo_87109

open MeasureTheory

theorem OMA.mo87109_meas_zpow {X : Type*} [MeasurableSpace X] (T : Equiv.Perm X)
    (h1 : Measurable (fun x : X => T x)) (h2 : Measurable (fun x : X => T.symm x)) :
    ∀ z : ℤ, Measurable (⇑(T ^ z)) := by
  intro z
  induction z using Int.induction_on with
  | zero => simpa using measurable_id
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.coe_mul]
    exact ih.comp h1
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.coe_mul, Equiv.Perm.inv_def]
    exact ih.comp h2

theorem OMA.solution : type_of% @OMA.S_mo_87109.main := by
  intro X _ μ _ T hT hTs _ _ n W hW hdisj _ A hA hAfin
  have hmeas : ∀ z : ℤ, Measurable (⇑(T ^ z)) := OMA.mo87109_meas_zpow T hT.measurable hTs
  have himg : ∀ z : ℤ, MeasurableSet ((T ^ z) '' W) := by
    intro z
    rw [Equiv.image_eq_preimage_symm]
    have h : ⇑(T ^ z).symm = ⇑(T ^ (-z)) := by
      rw [zpow_neg, Equiv.Perm.inv_def]
    rw [h]
    exact hmeas (-z) hW
  set B : ℕ → Set X := fun i => A ∩ (T ^ (n i)) '' W with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i => hA.inter (himg _)
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact (hdisj i j hij).mono Set.inter_subset_right Set.inter_subset_right
  have hsum : ∑' i, μ (B i) ≠ ⊤ := by
    rw [← measure_iUnion hBd hBm]
    exact ne_top_of_le_ne_top hAfin.ne
      (measure_mono (Set.iUnion_subset fun i => Set.inter_subset_left))
  have hk : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ᶠ i in Filter.atTop,
      x ∉ (fun i => (⇑T)^[(n i - n k).toNat] ⁻¹' B i) i := by
    intro k
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun i => ?_)
    exact (hT.iterate _).measure_preimage_le _
  rw [← ae_all_iff] at hk
  filter_upwards [hk] with x hx _ k hxk
  obtain ⟨w, hwW, rfl⟩ := hxk
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hx k)
  apply (Set.finite_lt_nat N).subset
  intro i hi
  obtain ⟨hlt, hiA⟩ := hi
  by_contra hiN
  have hiN' : N ≤ i := not_lt.1 hiN
  apply hN i hiN'
  have key : (T ^ (n i - n k)) ((T ^ (n k)) w) = (T ^ (n i)) w := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
  have key2 : (⇑T)^[(n i - n k).toNat] ((T ^ (n k)) w) = (T ^ (n i - n k)) ((T ^ (n k)) w) := by
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  show (⇑T)^[(n i - n k).toNat] ((T ^ (n k)) w) ∈ B i
  rw [key2]
  refine ⟨hiA, ?_⟩
  rw [key]
  exact ⟨w, hwW, rfl⟩
