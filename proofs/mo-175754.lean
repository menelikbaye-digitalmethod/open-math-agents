import OMAStatements.S_mo_175754

-- Problem: mo-175754 (statement written in this run, statements/mo-175754.lean)
-- Credit: @julianibarz

namespace Mo175754

open Set Function Polynomial

-- A countable fiber cannot separate the complex plane.
lemma coordinate_constant (g : ℂ → ℝ) (hg : Continuous g) (E : Set ℝ)
    (hE : E.Countable) (hf : ∀ t ∉ E, {z | g z = t}.Countable) :
    ∀ a b, g a = g b := by
  have hle : ∀ a b, g a ≤ g b := by
    intro a b
    by_contra! h
    obtain ⟨t, ht, htE⟩ := (hE.dense_compl ℝ).inter_open_nonempty
      (Ioo (g b) (g a)) isOpen_Ioo (nonempty_Ioo.mpr h)
    have hcon : IsPreconnected ({z | g z = t} : Set ℂ)ᶜ :=
      ((hf t htE).isConnected_compl_of_one_lt_rank
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
    have hmem : t ∈ g '' ({z | g z = t} : Set ℂ)ᶜ :=
      (hcon.image g hg.continuousOn).ordConnected.out
        ⟨b, ne_of_lt ht.1, rfl⟩ ⟨a, ne_of_gt ht.2, rfl⟩ ⟨ht.1.le, ht.2.le⟩
    obtain ⟨z, hz, hgz⟩ := hmem
    exact hz hgz
  exact fun a b => le_antisymm (hle a b) (hle b a)

lemma no_plane_into_curve (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0)
    (f : ℂ → ℂ) (hc : Continuous f) (hi : Injective f)
    (hz : ∀ z, (p.map (evalRingHom (f z).re)).eval (f z).im = 0) : False := by
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hre : ∀ a b, (f a).re = (f b).re := by
    refine coordinate_constant (fun z => (f z).re) (Complex.continuous_re.comp hc)
      {t | IsRoot p.leadingCoeff t} (finite_setOfPred_isRoot hlead).countable ?_
    intro t ht
    have hpt : p.map (evalRingHom t) ≠ 0 := by
      intro h
      have hcoeff : (p.map (evalRingHom t)).coeff p.natDegree = 0 := by
        rw [h, coeff_zero]
      rw [coeff_map] at hcoeff
      apply ht
      change p.leadingCoeff.eval t = 0
      exact hcoeff
    apply Set.Finite.countable
    refine Set.Finite.of_injOn (f := fun z => (f z).im)
      (t := {y | IsRoot (p.map (evalRingHom t)) y}) ?_ ?_
      (finite_setOfPred_isRoot hpt)
    · intro z hz'
      change (f z).re = t at hz'
      change (p.map (evalRingHom t)).eval (f z).im = 0
      rw [← hz']
      exact hz z
    · intro a ha b hb him
      change (f a).re = t at ha
      change (f b).re = t at hb
      exact hi (Complex.ext (ha.trans hb.symm) him)
  have hiIm : Injective (fun z => (f z).im) :=
    fun a b hab => hi (Complex.ext (hre a b) hab)
  have him := coordinate_constant (fun z => (f z).im) (Complex.continuous_im.comp hc)
    ∅ countable_empty (fun t _ => (countable_singleton t).preimage hiIm)
  exact zero_ne_one (hiIm (him 0 1))

lemma no_open_into_curve (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0)
    {U : Set ℂ} (ho : IsOpen U) (hne : U.Nonempty)
    (f : ℂ → ℂ) (hc : Continuous f) (hi : InjOn f U)
    (hz : ∀ z ∈ U, (p.map (evalRingHom (f z).re)).eval (f z).im = 0) : False := by
  obtain ⟨c, hcU⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho c hcU
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall c r
  have hsrc (x : ℂ) : x ∈ e.source := by simp [e]
  have heU (x : ℂ) : e x ∈ U := by
    apply hball
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact e.map_source (hsrc x)
  refine no_plane_into_curve p hp (f ∘ e)
    (hc.comp (OpenPartialHomeomorph.continuous_univBall c r)) ?_ (fun x => hz _ (heU x))
  intro a b hab
  exact e.injOn (hsrc a) (hsrc b) (hi (heU a) (heU b) hab)

lemma section_is_inverse {Y : Type*} [TopologicalSpace Y]
    (φ : ℂ → Y) (ψ : Y → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hr : RightInverse ψ φ) (A : Set ℂ) (p : Polynomial (Polynomial ℝ))
    (hclosed : IsClosed A) (hp : p ≠ 0)
    (hA : ∀ z ∈ A, (p.map (evalRingHom z.re)).eval z.im = 0)
    (hi : InjOn φ Aᶜ) : LeftInverse ψ φ := by
  intro x
  let U : Set ℂ := {z | ψ (φ z) ≠ z}
  have hU : IsOpen U := isOpen_ne_fun (hψ.comp hφ) continuous_id
  by_contra hx
  -- The open set of nonfixed points cannot be contained in the algebraic exception.
  have hn : (U ∩ Aᶜ).Nonempty := by
    by_contra h
    refine no_open_into_curve p hp hU ⟨x, hx⟩ id continuous_id injective_id.injOn ?_
    intro z hz
    apply hA
    by_contra hzA
    exact h ⟨z, hz, hzA⟩
  refine no_open_into_curve p hp (hU.inter hclosed.isOpen_compl) hn (ψ ∘ φ)
      (hψ.comp hφ) ?_ ?_
  · intro a ha b hb hab
    apply hi ha.2 hb.2
    exact (hr (φ a)).symm.trans ((congrArg φ hab).trans (hr (φ b)))
  · intro z hz
    apply hA
    by_contra hzA
    exact hz.1 (hi hzA hz.2 (hr (φ z)))

open MeasureTheory OMA.S_mo_175754
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

lemma entropy_factor {Y : Type} [MeasurableSpace Y]
    (T : X → X) (U : Y → Y) (μ : Measure X) (f : X → Y)
    (hU : Measurable U) (hf : Measurable f) (h : Function.Semiconj f T U) :
    entropy U (Measure.map f μ) ≤ entropy T μ := by
  unfold entropy
  refine iSup_le (fun m => iSup_le (fun L => iSup_le (fun hL => ?_)))
  have heq (n : ℕ) : block U (Measure.map f μ) L n =
      block T μ (L ∘ f) n := by
    unfold block
    apply Finset.sum_congr rfl
    intro w _
    have hset : MeasurableSet {y | ∀ i : Fin (n+1), L (U^[i.val] y) = w i} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (hL.comp (hU.iterate i.val)) (measurableSet_eq (a := w i))
    have hpre : f ⁻¹' {y | ∀ i : Fin (n+1), L (U^[i.val] y) = w i} =
        {x | ∀ i : Fin (n+1), (L ∘ f) (T^[i.val] x) = w i} := by
      apply Set.ext
      intro x
      change (∀ i : Fin (n+1), L (U^[i.val] (f x)) = w i) ↔
        ∀ i : Fin (n+1), L (f (T^[i.val] x)) = w i
      simp only [h.iterate_right _ _]
    simp only [Measure.real, Measure.map_apply hf hset, hpre]
  simp only [heq]
  exact le_iSup_of_le m (le_iSup_of_le (L ∘ f) (le_iSup_of_le (hL.comp hf) le_rfl))

end Mo175754

open MeasureTheory Set Polynomial
open OMA.S_mo_175754 Mo175754

theorem OMA.solution : type_of% @OMA.S_mo_175754.main := by
  intro P _ μ _ _ _ n S Φ Q Ψ hΦ hQ hΨ _ _ hExc hRight hΦP hΨQ
  obtain ⟨A, p, hClosed, hp, hA, hInj⟩ := hExc
  have hLeft := section_is_inverse Φ Ψ hΦ hΨ hRight A p hClosed hp hA hInj
  have hMap : Measure.map Ψ (Measure.map Φ μ) = μ := by
    rw [Measure.map_map hΨ.measurable hΦ.measurable,
      show Ψ ∘ Φ = id from funext hLeft, Measure.map_id]
  refine le_antisymm ?_ (entropy_factor P.eval Q μ Φ hQ.measurable hΦ.measurable hΦP)
  have hBack := entropy_factor Q P.eval (Measure.map Φ μ) Ψ
    P.continuous.measurable hΨ.measurable hΨQ
  rwa [hMap] at hBack
