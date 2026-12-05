import OMAStatements.S_mo_445946

open OMA.S_mo_445946 Function Set

lemma oma_ball_sub {X : Type*} [MetricSpace X] {f : X → X} {lam δ₀ : ℝ} (hl : 1 < lam)
    (he : ∀ x y : X, dist x y ≤ δ₀ → lam * dist x y ≤ dist (f x) (f y))
    (hb : ∀ x : X, closure (Metric.ball (f x) δ₀) ⊆ interior (f '' Metric.ball x δ₀))
    {s : ℝ} (hs : s ≤ δ₀) (x : X) : Metric.ball (f x) s ⊆ f '' Metric.ball x s := by
  intro y hy
  have h1 : y ∈ f '' Metric.ball x δ₀ :=
    interior_subset (hb x (subset_closure (Metric.ball_subset_ball hs hy)))
  obtain ⟨z, hz, rfl⟩ := h1
  refine ⟨z, ?_, rfl⟩
  rw [Metric.mem_ball] at hz hy ⊢
  have h2 := he x z (by rw [dist_comm]; exact hz.le)
  have h3 : 0 ≤ dist x z := dist_nonneg
  rw [dist_comm] at hy
  rw [dist_comm]
  nlinarith

lemma oma_ball_iter {X : Type*} [MetricSpace X] {f : X → X} {lam δ₀ : ℝ} (hl : 1 < lam)
    (he : ∀ x y : X, dist x y ≤ δ₀ → lam * dist x y ≤ dist (f x) (f y))
    (hb : ∀ x : X, closure (Metric.ball (f x) δ₀) ⊆ interior (f '' Metric.ball x δ₀))
    {s : ℝ} (hs : s ≤ δ₀) (n : ℕ) (x : X) :
    Metric.ball (f^[n] x) s ⊆ f^[n] '' Metric.ball x s := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ', image_comp]
    exact (oma_ball_sub hl he hb hs _).trans (image_mono (ih x))

theorem OMA.solution : type_of% @OMA.S_mo_445946.main := by
  intro X _ _ f hf ⟨lam, δ₀, hl, hδ, he, hb⟩
  constructor
  · intro hm U hU hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    set ε := min (r / 2) δ₀ with hεdef
    have hε : 0 < ε := lt_min (by linarith) hδ
    obtain ⟨t, -, htf, hcov⟩ :=
      finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hε)
    have hev : ∀ y ∈ t, ∀ᶠ n in Filter.atTop,
        ((f^[n]) '' Metric.ball x ε ∩ Metric.ball y (ε / 2)).Nonempty := by
      intro y _
      obtain ⟨n₀, hn₀⟩ := hm _ _ Metric.isOpen_ball (Metric.nonempty_ball.2 hε)
        Metric.isOpen_ball (Metric.nonempty_ball.2 (half_pos hε))
      exact Filter.eventually_atTop.2 ⟨n₀, hn₀⟩
    obtain ⟨m, hmt⟩ := ((htf.eventually_all).2 hev).exists
    refine ⟨m, eq_univ_of_forall fun z => ?_⟩
    have hz := hcov (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨y, hyt, hzy⟩ := hz
    obtain ⟨_, ⟨w, hw, rfl⟩, hwy⟩ := hmt y hyt
    have hsub : Metric.ball w ε ⊆ U := by
      refine (Metric.ball_subset_ball' ?_).trans hrU
      rw [Metric.mem_ball] at hw
      have : ε ≤ r / 2 := min_le_left _ _
      linarith
    refine image_mono hsub (oma_ball_iter hl he hb (min_le_right _ _) m w ?_)
    rw [Metric.mem_ball] at hzy hwy ⊢
    have := dist_triangle z y (f^[m] w)
    rw [dist_comm y] at this
    linarith
  · intro hx
    -- f is surjective
    have hsurj : Surjective f := by
      by_contra hns
      have hcl : IsClosed (range f) := (isCompact_range hf).isClosed
      have hop : IsOpen (range f) := by
        rw [Metric.isOpen_iff]
        rintro _ ⟨x, rfl⟩
        refine ⟨δ₀, hδ, fun y hy => ?_⟩
        obtain ⟨z, -, rfl⟩ := interior_subset (hb x (subset_closure hy))
        exact mem_range_self z
      have hne : ((range f)ᶜ).Nonempty := by
        rw [nonempty_compl]
        intro h
        exact hns (range_eq_univ.1 h)
      obtain ⟨n, hn⟩ := hx _ hcl.isOpen_compl hne
      obtain ⟨y, hy⟩ := hne
      cases n with
      | zero =>
        simp only [iterate_zero, image_id] at hn
        have : f y ∈ (range f)ᶜ := hn ▸ mem_univ _
        exact this (mem_range_self y)
      | succ n =>
        have : (range f)ᶜ ⊆ range f := by
          intro z _
          have hz : z ∈ f^[n+1] '' (range f)ᶜ := hn ▸ mem_univ _
          obtain ⟨u, -, rfl⟩ := hz
          rw [iterate_succ_apply']
          exact mem_range_self _
        exact hy (this hy)
    intro U V hU hUne hV hVne
    obtain ⟨n, hn⟩ := hx U hU hUne
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, iterate_add, image_comp, hn, image_univ_of_surjective (hsurj.iterate k)]
    simpa using hVne
