import FormalConjectures.Wikipedia.Mandelbrot

-- Credit: @perturbedmuffin
/-!
Use the normalized exterior parameter map of Douady and Hubbard and its
landing points at rational angles. Their impressions at rational angles
are singletons (Schleicher, On Fibers and Local Connectivity of Mandelbrot
and Multibrot Sets), and the Misiurewicz parameters are dense in the boundary.
It remains to control rational landing points within just one arbitrarily
small-oscillation dyadic sector about each irrational angle.
-/
namespace OMA.R_Mandelbrot_MLC_R1

open Mandelbrot Set Metric Topology Filter

lemma orbit_parameter_continuous (k : ℕ) :
    Continuous (fun c : ℂ => (fun z => z^2 + c)^[k] 0) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow 2).add continuous_id

lemma mandelbrot_closed : IsClosed mandelbrotSet := by
  rw [mandelbrotSet_eq]
  rw [show {c : ℂ | ∀ k : ℕ, ‖(fun z => z^2 + c)^[k] 0‖ ≤ 2} =
    ⋂ k : ℕ, {c : ℂ | ‖(fun z => z^2 + c)^[k] 0‖ ≤ 2} by ext c; simp]
  exact isClosed_iInter fun k => isClosed_le (orbit_parameter_continuous k).norm continuous_const

lemma mandelbrot_bound : mandelbrotSet ⊆ closedBall (0 : ℂ) 2 := by
  rw [mandelbrotSet_eq]
  intro c hc
  simpa [Metric.mem_closedBall, dist_zero_right] using hc 1

lemma mandelbrot_compact : IsCompact mandelbrotSet :=
  (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset mandelbrot_closed mandelbrot_bound

lemma small_disk_mem : closedBall (0 : ℂ) (1/4 : ℝ) ⊆ mandelbrotSet := by
  intro c hc
  have hnorm : ‖c‖ ≤ 1/4 := by simpa [Metric.mem_closedBall] using hc
  rw [mandelbrotSet_eq]
  intro k
  suffices h : ‖(fun z => z^2 + c)^[k] 0‖ ≤ 1/2 by linarith
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    have hnon := norm_nonneg ((fun z : ℂ => z^2 + c)^[k] 0)
    nlinarith [mul_self_le_mul_self hnon ih]


lemma locallyConnected_of_compact_surjection {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {g : X → Y}
    (hg : Continuous g) (hs : Function.Surjective g) : LocallyConnectedSpace Y :=
  (hg.isClosedMap.isQuotientMap hg hs).isCoinducing.locallyConnectedSpace

/-- A criterion using components formed in the ambient space. -/
private lemma locallyConnected_of_component_balls {M : Set ℂ}
    (control : ∀ x ∈ M, ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 < d ∧
      M ∩ ball x d ⊆ connectedComponentIn (M ∩ ball x r) x) :
    LocallyConnectedSpace M := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨d, hd, hdC⟩ := control x x.property r hr
  let C := connectedComponentIn (M ∩ ball (x:ℂ) r) (x:ℂ)
  have hCM : C ⊆ M := (connectedComponentIn_subset _ _).trans inter_subset_left
  refine ⟨((↑) : M → ℂ) ⁻¹' C, Metric.mem_nhds_iff.mpr ⟨d, hd, ?_⟩, ?_, ?_⟩
  · intro y hy
    exact hdC ⟨y.property, hy⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCM]
    exact isPreconnected_connectedComponentIn
  · intro y hy
    exact hball ((connectedComponentIn_subset _ _ hy).2)

/-- Each point near the frontier can be joined to it by a closed ball contained
in the original compact set. Local connectedness of the frontier thus suffices
for local connectedness of the whole set. -/
lemma locallyConnected_of_frontier {M : Set ℂ} (hM : IsCompact M)
    [LocallyConnectedSpace (frontier M)] : LocallyConnectedSpace M := by
  apply locallyConnected_of_component_balls
  intro x hx r hr
  by_cases hi : x ∈ interior M
  · obtain ⟨d, hd, hdM⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    let e := min d r
    have he : 0 < e := lt_min hd hr
    have hsub : ball x e ⊆ M ∩ ball x r :=
      subset_inter ((ball_subset_ball (min_le_left d r)).trans hdM)
        (ball_subset_ball (min_le_right d r))
    exact ⟨e, he, inter_subset_right.trans (Metric.isPreconnected_ball.subset_connectedComponentIn
      (mem_ball_self he) hsub)⟩
  have hxf : x ∈ frontier M := ⟨subset_closure hx, hi⟩
  let xf : frontier M := ⟨x, hxf⟩
  let V := connectedComponentIn (ball xf r) xf
  have hV : V ∈ 𝓝 xf := connectedComponentIn_mem_nhds (Metric.ball_mem_nhds _ hr)
  obtain ⟨d, hd, hdV⟩ := Metric.mem_nhds_iff.mp hV
  let A := ((↑) : frontier M → ℂ) '' V
  have hA : IsPreconnected A :=
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  have hxA : x ∈ A := ⟨xf, mem_connectedComponentIn (mem_ball_self hr), rfl⟩
  have hAsub : A ⊆ M ∩ ball x r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hM.isClosed.frontier_subset z.property, connectedComponentIn_subset (ball xf r) xf hz⟩
  let e := min d r / 2
  refine ⟨e, by dsimp [e]; positivity, ?_⟩
  rintro y ⟨hyM, hxy⟩
  obtain ⟨z, hzf, hz⟩ := hM.exists_mem_frontier_infDist_compl_eq_dist hyM
  have hdist : dist y z ≤ dist y x := by
    rw [← hz, ← infDist_closure]
    rw [frontier_eq_closure_inter_closure] at hxf
    exact infDist_le_dist_of_mem hxf.2
  let B := closedBall y (dist y z)
  have hBM : B ⊆ M := by
    dsimp [B]
    rw [← hz]
    exact (Metric.closedBall_infDist_compl_subset_closure hyM).trans hM.isClosed.closure_subset
  have htriangle {p : ℂ} (hp : p ∈ B) : dist p x < min d r := by
    have hpy : dist p y ≤ dist y z := hp
    have hyx : dist y x < min d r / 2 := hxy
    linarith [dist_triangle p y x]
  have hzB : z ∈ B := by change dist z y ≤ _; rw [dist_comm]
  have hzA : z ∈ A :=
    ⟨⟨z, hzf⟩, hdV ((htriangle hzB).trans_le (min_le_left _ _)), rfl⟩
  have hB : IsPreconnected B := Metric.isPreconnected_closedBall
  have hBs : B ⊆ M ∩ ball x r :=
    fun p hp => ⟨hBM hp, (htriangle hp).trans_le (min_le_right _ _)⟩
  exact (hA.union z hzA hzB hB).subset_connectedComponentIn (Or.inl hxA)
    (union_subset hAsub hBs) (Or.inr (mem_closedBall_self dist_nonneg))

lemma locallyConnected_of_parametrized_frontier {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [LocallyConnectedSpace X] {M : Set ℂ} (hM : IsCompact M)
    {g : X → ℂ} (hg : Continuous g) (hr : range g = frontier M) :
    LocallyConnectedSpace M := by
  let γ : X → frontier M := fun t => ⟨g t, hr ▸ mem_range_self t⟩
  have hγ : Continuous γ := hg.subtype_mk _
  have hs : Function.Surjective γ := by
    intro y
    have hy : y.val ∈ range g := hr.symm ▸ y.property
    obtain ⟨t, ht⟩ := hy
    exact ⟨t, Subtype.ext ht⟩
  let := locallyConnected_of_compact_surjection hγ hs
  exact locallyConnected_of_frontier hM

lemma locallyConnected_of_circle_frontier {M : Set ℂ} (hM : IsCompact M)
    {g : Circle → ℂ} (hg : Continuous g) (hr : range g = frontier M) :
    LocallyConnectedSpace M := by
  let : LocallyConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).isCoinducing.locallyConnectedSpace
  exact locallyConnected_of_parametrized_frontier hM hg hr

lemma locallyConnected_of_interval_frontier {M : Set ℂ} (hM : IsCompact M)
    {g : Icc (0:ℝ) 1 → ℂ} (hg : Continuous g) (hr : range g = frontier M) :
    LocallyConnectedSpace M := by
  let : LocallyConnectedSpace (Icc (0:ℝ) 1) :=
    (isQuotientMap_projIcc (h := zero_le_one)).isCoinducing.locallyConnectedSpace
  exact locallyConnected_of_parametrized_frontier hM hg hr


lemma extend_rational_interval (p : Set.Icc (0:ℚ) 1 → ℂ) (hp : UniformContinuous p) :
    ∃ P : Set.Icc (0:ℝ) 1 → ℂ, Continuous P ∧ Set.range P = closure (Set.range p) := by
  let e : Icc (0:ℚ) 1 → Icc (0:ℝ) 1 := fun q =>
    ⟨(q.val:ℝ), ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩⟩
  have he : Isometry e := Isometry.of_dist_eq fun x y => Rat.dist_cast x.val y.val
  have hd : DenseRange e := by
    let R := projIcc (0:ℝ) 1 (by norm_num)
    let Q := projIcc (0:ℚ) 1 (by norm_num)
    have hdr : DenseRange R := (projIcc_surjective (by norm_num : (0:ℝ) ≤ 1)).denseRange
    have hr : Continuous R := continuous_projIcc
    have hcomp := hdr.comp Rat.denseRange_cast hr
    have eq : R ∘ ((↑) : ℚ → ℝ) = e ∘ Q := by
      ext q
      change max 0 (min 1 (q:ℝ)) = ((max 0 (min 1 q) : ℚ):ℝ)
      norm_cast
    rw [eq] at hcomp
    exact hcomp.of_comp
  let E := he.isUniformInducing.isDenseInducing hd
  let P := E.extend p
  have hP : Continuous P :=
    (uniformContinuous_uniformly_extend he.isUniformInducing hd hp).continuous
  have agree (q : Icc (0:ℚ) 1) : P (e q) = p q := E.extend_eq hp.continuous q
  refine ⟨P, hP, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    refine hd.induction_on x (isClosed_closure.preimage hP) ?_
    intro q
    exact agree q ▸ subset_closure (mem_range_self q)
  · apply closure_minimal _ (isCompact_range hP).isClosed
    rintro _ ⟨q,rfl⟩
    exact ⟨e q, agree q⟩


/-- Control on one dyadic sector at each irrational angle suffices. Rational
angles only need continuity in the rational subspace. -/
lemma uniform_of_irrational_sectors (p : Icc (0:ℚ) 1 → ℂ) (hp : Continuous p)
    (control : ∀ θ ∈ Icc (0:ℝ) 1, Irrational θ → ∀ ε : ℝ, 0 < ε →
      ∃ n a : ℕ, θ ∈ Ioo ((a:ℝ)/2^n) (((a:ℝ)+1)/2^n) ∧
        ∀ q t : Icc (0:ℚ) 1,
          ((q:ℚ):ℝ) ∈ Icc ((a:ℝ)/2^n) (((a:ℝ)+1)/2^n) →
          ((t:ℚ):ℝ) ∈ Icc ((a:ℝ)/2^n) (((a:ℝ)+1)/2^n) → dist (p q) (p t) < ε) :
    UniformContinuous p := by
  classical
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have localBound (θ : Icc (0:ℝ) 1) : ∃ δ : ℝ, 0 < δ ∧ ∀ q t : Icc (0:ℚ) 1,
      dist ((q:ℚ):ℝ) θ.val < δ → dist ((t:ℚ):ℝ) θ.val < δ → dist (p q) (p t) < ε := by
    by_cases hi : Irrational θ.val
    · obtain ⟨n,a,hθ,hd⟩ := control _ θ.property hi ε hε
      obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo θ.val hθ
      exact ⟨δ,hδ,fun q t hq ht => hd q t (Ioo_subset_Icc_self (hsub hq))
        (Ioo_subset_Icc_self (hsub ht))⟩
    · have hrat : θ.val ∈ Set.range ((↑) : ℚ → ℝ) := Classical.not_not.mp hi
      obtain ⟨q₀,hq₀⟩ := hrat
      let s : Icc (0:ℚ) 1 := ⟨q₀, by
        have h := θ.property
        rw [← hq₀] at h
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩⟩
      obtain ⟨δ,hδ,hs⟩ := (Metric.continuousAt_iff.mp (hp.continuousAt (x := s))) (ε/2) (by positivity)
      refine ⟨δ,hδ,fun q t hq ht => ?_⟩
      have cmp (v : Icc (0:ℚ) 1) : dist v s = dist ((v:ℚ):ℝ) θ.val := by
        rw [← hq₀]
        exact (Rat.dist_cast v.val q₀).symm
      have h₁ := hs (cmp q ▸ hq)
      have h₂ := hs (cmp t ▸ ht)
      calc
        _ ≤ dist (p q) (p s) + dist (p s) (p t) := dist_triangle _ _ _
        _ < ε := by rw [dist_comm (p s) (p t)]; linarith
  choose δ hδ hd using localBound
  have cover : Icc (0:ℝ) 1 ⊆ ⋃ θ : Icc (0:ℝ) 1, ball θ.val (δ θ) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hδ _)⟩
  obtain ⟨ρ,hρ,hle⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ => isOpen_ball) cover
  refine ⟨ρ,hρ,fun {q t} hqt => ?_⟩
  have hq : ((q:ℚ):ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩
  obtain ⟨θ,hθ⟩ := hle _ hq
  apply hd θ q t (hθ (mem_ball_self hρ)) (hθ ?_)
  rw [mem_ball, dist_comm, Rat.dist_cast]
  exact hqt

/-- Classical rational external-ray data, including continuity in the
rational angle subspace and density of landing parameters in the frontier. -/
def H1 : Prop := ∃ (F : ℂ → ℂ) (p : Icc (0:ℚ) 1 → ℂ),
    DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
    BijOn F {z : ℂ | 1 < ‖z‖} mandelbrotSetᶜ ∧
    Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (𝓝 1) ∧
    (∀ q : Icc (0:ℚ) 1, Tendsto (fun k : ℕ => F ((1 + 1 / ((k:ℂ) + 1)) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((q:ℚ):ℂ)))) atTop (𝓝 (p q))) ∧
    Continuous p ∧ closure (range p) = frontier mandelbrotSet

/-- At each irrational angle, rational landings in some enclosing dyadic
sector have arbitrarily small oscillation. The scale can depend on the angle. -/
def H2 : Prop := ∀ (F : ℂ → ℂ) (p : Icc (0:ℚ) 1 → ℂ),
    (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
    BijOn F {z : ℂ | 1 < ‖z‖} mandelbrotSetᶜ ∧
    Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (𝓝 1)) →
    (∀ q : Icc (0:ℚ) 1, Tendsto (fun k : ℕ => F ((1 + 1 / ((k:ℂ) + 1)) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((q:ℚ):ℂ)))) atTop (𝓝 (p q))) →
    ∀ θ ∈ Icc (0:ℝ) 1, Irrational θ → ∀ ε : ℝ, 0 < ε →
      ∃ n a : ℕ, θ ∈ Ioo ((a:ℝ)/2^n) (((a:ℝ)+1)/2^n) ∧
        ∀ q t : Icc (0:ℚ) 1,
          ((q:ℚ):ℝ) ∈ Icc ((a:ℝ)/2^n) (((a:ℝ)+1)/2^n) →
          ((t:ℚ):ℝ) ∈ Icc ((a:ℝ)/2^n) (((a:ℝ)+1)/2^n) → dist (p q) (p t) < ε

theorem main : H1 → H2 → type_of% @Mandelbrot.MLC := by
  rintro ⟨F,p,hol,bij,norm,land,hp,hrange⟩ osc
  have hu := uniform_of_irrational_sectors p hp (osc F p ⟨hol,bij,norm⟩ land)
  obtain ⟨P,hP,himage⟩ := extend_rational_interval p hu
  exact locallyConnected_of_interval_frontier mandelbrot_compact hP (himage.trans hrange)

end OMA.R_Mandelbrot_MLC_R1
