import OMAStatements.S_mo_405329

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_405329

universe u
variable {D : Site.{u}} {X : Type u} {A : Charts D X}

private theorem contains_chart {U p} (hp : A U p) : generated D A U p :=
  D.enlarge (D.top U) fun _ f hf _ => ⟨U, f, p, hf, hp, rfl⟩

private theorem restrict_plot {U V p f} (hp : generated D A U p) (hf : D.arr V U f) :
    generated D A V (p ∘ f) := D.pull hf hp

private theorem glue_plot {U p S} (hc : D.cover U S)
    (localPlots : ∀ V f, D.arr V U f → S V f → generated D A V (p ∘ f)) :
    generated D A U p := D.trans hc localPlots

private theorem plots_atlas (hp : plots D A) : atlas D A := by
  intro Y c hc
  let k (x : X) := c D.point (fun _ => x) (hp.1 x) D.one.default
  refine ⟨k, ?_, ?_⟩
  · intro U p h
    funext w
    exact congrFun (hc D.point U _ p (hp.1 (p w)) h (fun _ => w) (D.const U w) rfl)
      D.one.default
  · intro k' hk
    funext x
    exact congrFun (hk D.point (fun _ => x) (hp.1 x)) D.one.default

private theorem saturated (hp : plots D A) : generated D A = A := by
  funext U p
  apply propext
  refine ⟨fun h => hp.2.2 U p _ h ?_, contains_chart⟩
  rintro V f _ ⟨W, g, q, hg, hq, eq⟩
  rw [eq]
  exact hp.2.1 W V q g hq hg

private theorem chart_through (ha : atlas D A) (x : X) :
    ∃ U p, A U p ∧ ∃ w, p w = x := by
  classical
  by_contra h
  obtain ⟨k, _, uniq⟩ := ha (ULift.{u} Bool) (fun _ _ _ _ => ⟨false⟩)
    (by intros; rfl)
  have hz := uniq (fun _ => ⟨false⟩) (by intro U p hp; rfl)
  have ht := uniq (fun z => ⟨decide (z = x)⟩) (by
    intro U p hp
    funext w
    have ne : p w ≠ x := fun e => h ⟨U, p, hp, w, e⟩
    simp [ne])
  have := congrArg ULift.down (congrFun (hz.trans ht.symm) x)
  simp at this

private theorem generated_plots (ha : atlas D A) : plots D (generated D A) := by
  refine ⟨?_, fun _ _ _ _ hp hf => restrict_plot hp hf, fun _ _ _ hc h => glue_plot hc h⟩
  intro x
  obtain ⟨U, p, hp, w, rfl⟩ := chart_through ha x
  exact restrict_plot (contains_chart hp) (D.const U w)

theorem OMA.solution : type_of% @OMA.S_mo_405329.main := by
  intro D
  refine ⟨fun _ _ hp => ⟨plots_atlas hp, saturated hp⟩, ?_, ?_⟩
  · intro X A ha
    have hp := generated_plots ha
    exact ⟨hp, plots_atlas hp, saturated hp⟩
  · intro X Y A B h
    refine ⟨?_, fun g U p hp => g U p (contains_chart hp)⟩
    intro g U p hp
    apply glue_plot hp
    rintro V f _ ⟨W, a, q, ha, hq, eq⟩
    change generated D B V (h ∘ (p ∘ f))
    rw [eq]
    exact restrict_plot (g W q hq) ha
