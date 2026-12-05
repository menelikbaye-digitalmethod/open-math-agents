import OMAStatements.S_mo_473845
import Mathlib

open MeasureTheory OMA.S_mo_473845

private theorem fiber {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace X] {μ : Measure X} (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ)
    (s : X → ℝ) (t : ℝ) (u : H) :
    graph U s u (t • u) ↔ ∀ᵐ x ∂μ, (U u) x ≠ 0 → s x = t := by
  unfold graph
  rw [map_smul]
  have he := Lp.coeFn_smul t (U u)
  constructor
  · intro h
    filter_upwards [he,h] with x hx hy hne
    change (t • U u) x = t * (U u) x at hx
    exact mul_right_cancel₀ hne (hx.symm.trans hy).symm
  · intro h
    filter_upwards [he,h] with x hx hy
    change (t • U u) x = t * (U u) x at hx
    rw [hx]
    by_cases hz : (U u) x = 0
    · simp [hz]
    · rw [hy hz]

theorem OMA.solution : type_of% @OMA.S_mo_473845.main := by
  intro H X _ _ _ μ d hd U s hs hn
  let a : ℝ := ((d : ℝ) - 1) / 2
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have inv (z : ℝ) (hz : 0 ≤ z) : symbol d z + 2*a*Real.sqrt (symbol d z) = z := by
    change (Real.sqrt (z+a^2)-a)^2 + 2*a*Real.sqrt ((Real.sqrt (z+a^2)-a)^2) = z
    have h1 := Real.sq_sqrt (show 0 ≤ z+a^2 by positivity)
    rw [Real.sqrt_sq (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith : a^2 ≤ z+a^2)))]
    nlinarith
  have mapping : eigenvalues (graph U (symbol d ∘ s)) = symbol d '' eigenvalues (graph U s) := by
    ext t
    constructor
    · rintro ⟨u,hu,h⟩
      have h' := (fiber _ _ _ _).mp h
      have existsx : ∃ x, (U u) x ≠ 0 ∧ 0 ≤ s x ∧ symbol d (s x) = t := by
        by_contra! hno
        apply hu
        apply U.injective
        rw [map_zero]
        apply Lp.ext
        filter_upwards [h',hn,Lp.coeFn_zero ℝ 2 μ] with x hx hpos hzero
        change ((0 : Lp ℝ 2 μ) : X → ℝ) x = 0 at hzero
        rw [hzero]
        by_contra hne
        exact hno x hne hpos (hx hne)
      obtain ⟨x,hx,hpos,hval⟩ := existsx
      refine ⟨s x, ⟨u, hu, (fiber _ _ _ _).mpr ?_⟩, hval⟩
      filter_upwards [h',hn] with y hy hny hu'
      have he : symbol d (s y) = symbol d (s x) := (hy hu').trans hval.symm
      rw [← inv (s y) hny, he, inv _ hpos]
    · rintro ⟨r, ⟨u, hu, h⟩, rfl⟩
      refine ⟨u, hu, (fiber _ _ _ _).mpr ?_⟩
      filter_upwards [(fiber _ _ _ _).mp h] with x hx hne
      exact congrArg (symbol d) (hx hne)
  refine ⟨mapping, ?_⟩
  intro h
  rw [mapping, h]
  have point (k : ℕ) : symbol d ((k : ℝ) * ((k : ℝ) + d - 1)) = (k : ℝ)^2 := by
    change (Real.sqrt ((k : ℝ) * ((k : ℝ) + d - 1) + a^2)-a)^2 = _
    rw [show (k : ℝ) * ((k : ℝ) + d - 1) + a^2 = ((k : ℝ)+a)^2 by dsimp [a]; ring,
      Real.sqrt_sq (by positivity)]
    ring
  ext t
  constructor
  · rintro ⟨_, ⟨k,rfl⟩, rfl⟩
    exact ⟨k,(point k).symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,point k⟩
