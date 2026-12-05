import OMAStatements.S_mo_280236

open OMA.S_mo_280236 Set

private lemma interp {X : Type} [TopologicalSpace X] [T1Space X] [NormalSpace X]
    (e : ℕ → X) (einj : Function.Injective e) (F : Set X) (hF : IsClosed F)
    (away : ∀ n, e n ∉ F) (base : ℝ) :
    ∃ f : C(X, ℝ), (∀ x ∈ F, f x = base) ∧ (∀ n, ∃ q : ℚ, (q : ℝ) = f (e n)) ∧
      Function.Injective (f ∘ e) := by
  classical
  have hstep (n : ℕ) (f : C(X, ℝ)) : ∃ g : C(X, ℝ),
      (∀ x, |g x - f x| ≤ (1 / 2 : ℝ) ^ n) ∧ (∀ x ∈ F, g x = f x) ∧
      (∀ i < n, g (e i) = f (e i)) ∧ (∃ q : ℚ, (q : ℝ) = g (e n)) ∧
      ∀ i < n, g (e i) ≠ g (e n) := by
    let s := (Finset.range n).image e
    have hne : e n ∉ (s : Set X) ∪ F := by
      rintro (h | h)
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 h
        have := Finset.mem_range.1 hi; have := einj he; omega
      · exact away n h
    obtain ⟨u, hu0, hu1, huI⟩ := exists_continuous_zero_one_of_isClosed
      (s.finite_toSet.isClosed.union hF) isClosed_singleton (disjoint_singleton_right.2 hne)
    obtain ⟨_, ⟨⟨q, rfl⟩, hqf⟩, hq, hq'⟩ :=
      (Rat.denseRange_cast.sdiff_finset (s.image f)).exists_mem_open isOpen_Ioo
        (nonempty_Ioo.mpr (lt_add_of_pos_right (f (e n)) (by positivity : (0 : ℝ) < (1 / 2) ^ n)))
    let g : C(X, ℝ) := ⟨fun x => f x + ((q : ℝ) - f (e n)) * u x, by fun_prop⟩
    have He : g (e n) = q := by simp [g, hu1 (mem_singleton _)]
    have H (x : X) (hx : x ∈ (s : Set X) ∪ F) : g x = f x := by simp [g, hu0 hx]
    have ear (i : ℕ) (hi : i < n) : e i ∈ s := Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    refine ⟨g, fun x => ?_, fun x hx => H x (.inr hx), fun i hi => H _ (.inl (ear i hi)),
      ⟨q, He.symm⟩, fun i hi h => hqf (Finset.mem_image.2 ⟨_, ear i hi, by rwa [H _ (.inl (ear i hi)), He] at h⟩)⟩
    obtain ⟨h₀, h₁⟩ := huI x
    change |f x + ((q : ℝ) - f (e n)) * u x - f x| ≤ _
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by linarith) h₀)]; nlinarith
  choose next hnext using hstep
  let f : ℕ → C(X, ℝ) := Nat.rec (ContinuousMap.const X base) next
  let g : C(X, ℝ) := ⟨fun x => base + ∑' n, (f (n + 1) x - f n x), continuous_const.add
    (continuous_tsum (fun n => (f (n + 1)).continuous.sub (f n).continuous)
      hasSum_geometric_two.summable fun n x => (hnext n (f n)).1 x)⟩
  have fixed (i : ℕ) : g (e i) = f (i + 1) (e i) := by
    change base + ∑' n, (f (n + 1) (e i) - f n (e i)) = _
    rw [tsum_eq_sum (s := Finset.range (i + 1)) fun n hn =>
      sub_eq_zero.2 ((hnext n (f n)).2.2.1 i (by simpa using hn)),
      Finset.sum_range_sub fun j => f j (e i)]
    change base + (f (i + 1) (e i) - base) = _; ring
  have stable (i n : ℕ) (hi : i < n) : f n (e i) = f (i + 1) (e i) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (by omega : i ≤ n) with rfl | h
      · rfl
      · exact ((hnext n (f n)).2.2.1 i h).trans (ih h)
  refine ⟨g, fun x hx => by
      have H : ∀ n, f (n + 1) x - f n x = 0 := fun n => sub_eq_zero.2 ((hnext n (f n)).2.1 x hx)
      simp [g, H],
    fun i => by rw [fixed]; exact (hnext i (f i)).2.2.2.1,
    Function.Injective.of_lt_imp_ne fun i j hij => by
      change g (e i) ≠ g (e j); rw [fixed, fixed, ← stable i (j + 1) (by omega)]
      exact (hnext j (f j)).2.2.2.2 i hij⟩

theorem OMA.solution : type_of% @OMA.S_mo_280236.main := by
  classical
  let : MetricSpace (ℕ → ℝ) := TopologicalSpace.metrizableSpaceMetric _
  have hcnt : eventuallyZeroRationalSequences.Countable := by
    let pad (p : Σ n : ℕ, Fin n → ℚ) (i : ℕ) : ℝ := if h : i < p.1 then (p.2 ⟨i, h⟩ : ℚ) else 0
    refine (countable_range pad).mono fun x ⟨hq, N, hN⟩ => ?_
    choose a ha using hq
    refine ⟨⟨N, fun i => a i.1⟩, funext fun i => ?_⟩
    by_cases h : i < N
    · simpa [pad, h] using ha i
    · simp [pad, h, hN i (by omega)]
  have hinf : eventuallyZeroRationalSequences.Infinite := by
    let single (k i : ℕ) : ℝ := if i = 0 then k else 0
    refine (infinite_range_of_injective (f := single) fun i j h => by simpa [single] using congrFun h 0).mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨fun i => if h : i = 0 then ⟨k, by simp [single, h]⟩ else ⟨0, by simp [single, h]⟩,
      1, fun i hi => by simp [single, show i ≠ 0 by omega]⟩
  have : Countable eventuallyZeroRationalSequences := hcnt.to_subtype
  have : Infinite eventuallyZeroRationalSequences := hinf.to_subtype
  obtain ⟨enum⟩ : Nonempty (ℕ ≃ eventuallyZeroRationalSequences) := nonempty_equiv_of_countable
  let u (n : ℕ) : ℕ → ℝ := enum n
  have hu : Function.Injective u := Subtype.val_injective.comp enum.injective
  obtain ⟨g, _, hgr, hgi⟩ := interp u hu ∅ isClosed_empty (by simp) 0
  have hcov (q : ℚ) : ∃ K : ℕ → Set (ℕ → ℝ), (∀ j, IsClosed (K j) ∧ ∀ i, u i ∉ K j) ∧
      ∀ y, g y = (q : ℝ) → y ∈ range u ∨ ∃ j, y ∈ K j := by
    let S := {y | g y = (q : ℝ)}
    have hc : IsClosed S := isClosed_eq g.continuous continuous_const
    by_cases he : ∃ i, g (u i) = (q : ℝ)
    · obtain ⟨i, hi⟩ := he
      refine ⟨fun j => S ∩ {y | 1 / ((j : ℝ) + 1) ≤ dist y (u i)}, fun j =>
        ⟨hc.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)), fun k hk => ?_⟩,
        fun y hy => if h : y = u i then .inl ⟨i, h.symm⟩ else
          let ⟨j, hj⟩ := exists_nat_one_div_lt (dist_pos.2 h); .inr ⟨j, hy, hj.le⟩⟩
      have eq : k = i := hgi (hk.1.trans hi.symm)
      have H : 1 / ((j : ℝ) + 1) ≤ dist (u k) (u i) := hk.2
      rw [eq, dist_self] at H; exact (not_lt_of_ge H) (by positivity)
    · exact ⟨fun _ => S, fun _ => ⟨hc, fun i h => he ⟨i, h⟩⟩, fun _ h => .inr ⟨0, h⟩⟩
  choose K hK hcover using hcov
  choose test hconst hrat _ using fun q j => interp u hu (K q j) (hK q j).1 (hK q j).2 (Real.sqrt 2)
  let idx : ℕ ≃ Unit ⊕ (ℚ × ℕ) := Classical.choice nonempty_equiv_of_countable
  let coord : Unit ⊕ (ℚ × ℕ) → C(ℕ → ℝ, ℝ) := Sum.elim (fun _ => g) fun qj => test qj.1 qj.2
  refine ⟨fun x n => coord (idx n) x, continuous_pi fun _ => (coord _).continuous, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have rat (a) : ∃ q : ℚ, (q : ℝ) = coord a x := by simpa using hx (idx.symm a)
    obtain ⟨q, hq⟩ := rat (.inl ())
    rcases hcover q x hq.symm with ⟨i, rfl⟩ | ⟨j, hj⟩
    · exact (enum i).2
    · obtain ⟨r, hr⟩ := rat (.inr (q, j))
      exact (irrational_sqrt_two ⟨r, hr.trans (hconst q j x hj)⟩).elim
  · intro hx n
    have hmem : x = u (enum.symm ⟨x, hx⟩) := by simp [u]
    rw [hmem]
    change ∃ q : ℚ, (q : ℝ) = coord (idx n) (u (enum.symm ⟨x, hx⟩))
    cases idx n with
    | inl => exact hgr _
    | inr qj => exact hrat _ _ _
