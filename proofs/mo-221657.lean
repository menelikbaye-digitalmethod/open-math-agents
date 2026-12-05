import OMAStatements.S_mo_221657

/-!
# MathOverflow 221657: proof

Suppose `x₂ + z₂ = 0` on `(0, b)`. Differentiating gives `(x₁² - 4 x₁) + (z₁² - 4 z₁) = 0` there,
and differentiating once more (with `z₂ = -x₂`) gives `(x₁ - z₁) x₂ = 0`. Where `x₂ ≠ 0` this forces
`x₁ = z₁` on a neighbourhood, so the derivative `x₂ - z₂ = 2 x₂` of `x₁ - z₁` vanishes, a
contradiction; hence `x₂ = z₂ = 0` on `(0, b)`. Then `x₂' = x₁ (x₁ - 4) = 0`, so `x₁` and `z₁` take
values in `{0, 4}` on `(0, b)`, and by continuity at `0` both initial states lie in
`{(0, 0), (4, 0)}`. Being nonzero, both are the saddle `(4, 0)`, which is the excluded case.
-/

open Set Filter Topology

namespace OMA.P_mo_221657

/-- A derivative within `[0, b)` at an interior time is a derivative. -/
lemma hasDerivAt_of_mem {b : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivWithinAt f f' (Ico 0 b) t)
    (ht : t ∈ Ioo 0 b) : HasDerivAt f f' t :=
  h.hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- A function that vanishes on `(0, b)` has derivative `0` there. -/
lemma deriv_zero_of_eqOn {b : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (h0 : ∀ s ∈ Ioo 0 b, f s = 0) (ht : t ∈ Ioo 0 b) : f' = 0 := by
  have hev : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h0
  exact hf.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)

/-- If `p` is continuous at `0` within `[0, b)` and its values on `(0, b)` lie in a closed set,
then so does `p 0`. -/
lemma mem_of_forall_Ioo {b : ℝ} (hb : 0 < b) {p : ℝ → ℝ} {S : Set ℝ} (hS : IsClosed S)
    (hp : ContinuousWithinAt p (Ico 0 b) 0) (h : ∀ t ∈ Ioo 0 b, p t ∈ S) : p 0 ∈ S := by
  have : (𝓝[Ioo 0 b] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hb
  exact hS.mem_of_tendsto (tendsto_nhdsWithin_mono_left Ioo_subset_Ico_self hp.tendsto)
    (eventually_nhdsWithin_of_forall h)

end OMA.P_mo_221657

open OMA.P_mo_221657 in
theorem OMA.solution : type_of% @OMA.S_mo_221657.main := by
  intro b x₁ x₂ z₁ z₂ hb hx hz hx0 hz0 h0 hsaddle
  by_contra hcon
  push_neg at hcon
  have mem0 : (0 : ℝ) ∈ Ico 0 b := ⟨le_refl _, hb⟩
  have dx₁ : ∀ t ∈ Ioo 0 b, HasDerivAt x₁ (x₂ t) t := fun t ht =>
    hasDerivAt_of_mem (hx t (Ioo_subset_Ico_self ht)).1 ht
  have dx₂ : ∀ t ∈ Ioo 0 b, HasDerivAt x₂ (-4 * x₁ t + x₁ t ^ 2) t := fun t ht =>
    hasDerivAt_of_mem (hx t (Ioo_subset_Ico_self ht)).2 ht
  have dz₁ : ∀ t ∈ Ioo 0 b, HasDerivAt z₁ (z₂ t) t := fun t ht =>
    hasDerivAt_of_mem (hz t (Ioo_subset_Ico_self ht)).1 ht
  have dz₂ : ∀ t ∈ Ioo 0 b, HasDerivAt z₂ (-4 * z₁ t + z₁ t ^ 2) t := fun t ht =>
    hasDerivAt_of_mem (hz t (Ioo_subset_Ico_self ht)).2 ht
  have hz₂ : ∀ t ∈ Ioo 0 b, z₂ t = -x₂ t := fun t ht => by linarith [hcon t ht]
  -- Differentiating `x₂ + z₂ = 0`.
  have step1 : ∀ t ∈ Ioo 0 b, (-4 * x₁ t + x₁ t ^ 2) + (-4 * z₁ t + z₁ t ^ 2) = 0 :=
    fun t ht => deriv_zero_of_eqOn ((dx₂ t ht).add (dz₂ t ht)) hcon ht
  have step1' : ∀ t ∈ Ioo 0 b, (-4 * x₁ t + x₁ t * x₁ t) + (-4 * z₁ t + z₁ t * z₁ t) = 0 :=
    fun t ht => by linear_combination step1 t ht
  -- Differentiating once more.
  have step2 : ∀ t ∈ Ioo 0 b, (x₁ t - z₁ t) * x₂ t = 0 := by
    intro t ht
    have h1 := (((dx₁ t ht).const_mul (-4)).add ((dx₁ t ht).mul (dx₁ t ht))).add
      (((dz₁ t ht).const_mul (-4)).add ((dz₁ t ht).mul (dz₁ t ht)))
    have heq := deriv_zero_of_eqOn h1 (fun s hs => step1' s hs) ht
    rw [hz₂ t ht] at heq
    linear_combination heq / 2
  -- Hence `x₂ = 0` on `(0, b)`.
  have step3 : ∀ t ∈ Ioo 0 b, x₂ t = 0 := by
    intro t ht
    by_contra hne
    have hnear : ∀ᶠ s in 𝓝 t, x₂ s ≠ 0 ∧ s ∈ Ioo 0 b :=
      ((dx₂ t ht).continuousAt.eventually_ne hne).and (Ioo_mem_nhds ht.1 ht.2)
    have hev : (fun s => x₁ s - z₁ s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hnear.mono fun s hs => by
      rcases mul_eq_zero.mp (step2 s hs.2) with h | h
      · exact h
      · exact absurd h hs.1
    have heq := ((dx₁ t ht).sub (dz₁ t ht)).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    rw [hz₂ t ht] at heq
    apply hne
    linarith
  have step4 : ∀ t ∈ Ioo 0 b, z₂ t = 0 := fun t ht => by rw [hz₂ t ht, step3 t ht, neg_zero]
  -- The positions are equilibria: `x₁ (x₁ - 4) = 0`.
  have step5 : ∀ t ∈ Ioo 0 b, x₁ t * (x₁ t - 4) = 0 := fun t ht => by
    have := deriv_zero_of_eqOn (dx₂ t ht) step3 ht
    linear_combination this
  have step6 : ∀ t ∈ Ioo 0 b, z₁ t * (z₁ t - 4) = 0 := fun t ht => by
    have := deriv_zero_of_eqOn (dz₂ t ht) step4 ht
    linear_combination this
  -- Pass to `t = 0`.
  have hclosed : IsClosed {y : ℝ | y * (y - 4) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have x₁0 : x₁ 0 * (x₁ 0 - 4) = 0 :=
    mem_of_forall_Ioo hb hclosed (hx 0 mem0).1.continuousWithinAt step5
  have z₁0 : z₁ 0 * (z₁ 0 - 4) = 0 :=
    mem_of_forall_Ioo hb hclosed (hz 0 mem0).1.continuousWithinAt step6
  have x₂0 : x₂ 0 = 0 :=
    mem_of_forall_Ioo (S := {0}) hb isClosed_singleton (hx 0 mem0).2.continuousWithinAt step3
  have z₂0 : z₂ 0 = 0 :=
    mem_of_forall_Ioo (S := {0}) hb isClosed_singleton (hz 0 mem0).2.continuousWithinAt step4
  have hx4 : x₁ 0 = 4 := by
    rcases mul_eq_zero.mp x₁0 with h | h
    · exact absurd (by rw [h, x₂0]) hx0
    · linarith
  have hz4 : z₁ 0 = 4 := by
    rcases mul_eq_zero.mp z₁0 with h | h
    · exact absurd (by rw [h, z₂0]) hz0
    · linarith
  exact hsaddle ⟨by rw [hx4, x₂0], by rw [hz4, z₂0]⟩
