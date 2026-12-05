import OMAStatements.S_mo_385836

namespace OMA.WeightedSemigroup
open OMA.S_mo_385836 Set Filter
open scoped Topology

private theorem right_orbit (T : PositiveSemigroup) {x g : Seq}
    (h : HasDerivWithinAt (fun t => T.op t x) g (Ici 0) 0) {s : ℝ} (hs : 0 ≤ s) :
    ∀ i : ℕ, HasDerivWithinAt (fun t => T.op t x i) (T.op s g i) (Ici s) s := by
  intro i
  let L := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).comp (T.op s)
  have h₁ : HasDerivWithinAt (fun r => T.op s (T.op r x) i) (T.op s g i) (Ici 0) 0 :=
    L.hasFDerivAt.comp_hasDerivWithinAt 0 h
  have h₂ : HasDerivWithinAt (fun t => t - s) 1 (Ici s) s := by
    simpa using ((hasDerivAt_id s).sub_const s).hasDerivWithinAt (s := Ici s)
  have h₃ : HasDerivWithinAt (fun r => T.op s (T.op r x) i) (T.op s g i) (Ici 0)
      ((fun t : ℝ => t-s) s) := by simpa only [sub_self] using h₁
  have h₄ := h₃.comp (h := fun t : ℝ => t-s) s h₂ (by intro t ht; change 0 ≤ t-s; exact sub_nonneg.mpr ht)
  simp only [mul_one] at h₄
  apply h₄.congr_of_mem _ (by simp)
  intro t ht
  change T.op t x i = T.op s (T.op (t-s) x) i
  rw [← T.add_op hs (sub_nonneg.mpr ht), show s+(t-s)=t by ring]

private theorem exponential_upper {u v : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn u (Ici 0))
    (hd : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt u (v s) (Ici s) s)
    (hb : ∀ s : ℝ, 0 ≤ s → v s ≤ a*u s) :
    u t ≤ Real.exp (a*t)*u 0 := by
  let w := fun s : ℝ => Real.exp (-a*s)*u s
  let z := fun s : ℝ => Real.exp (-a*s)*(v s-a*u s)
  have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt w (z s) (Ici s) s := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-a*s)) (Real.exp (-a*s)*(-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    exact (he.hasDerivWithinAt.mul (hd s hs)).congr_deriv (by dsimp [z]; ring)
  have hwc : ContinuousOn w (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hc.mono fun _ h => h.1)
  have hle : w t ≤ u 0 := by
    apply image_le_of_deriv_right_le_deriv_boundary (B := fun _ => u 0) (B' := fun _ => 0)
      hwc (fun s hs => hw s hs.1) (by simp [w]) continuousOn_const
      (fun s _ => (hasDerivAt_const s _).hasDerivWithinAt) _ (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
    intro s hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb s hs.1))
  have heq : Real.exp (a*t) * Real.exp (-a*t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hh := mul_le_mul_of_nonneg_left hle (Real.exp_pos (a*t)).le
  simpa only [w,← mul_assoc,heq,one_mul] using hh

theorem result : type_of% @OMA.S_mo_385836.main := by
  intro T x g C hx hC hg hbound
  have hi (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
      -C*(T.op t x i) ≤ T.op t g i ∧ T.op t g i ≤ C*(T.op t x i) := by
    have hd (j : ℕ) := abs_le.mp (hbound j)
    have lo := T.positive ht (u := (-C) • x) (v := g)
      (fun j => by change -C*x j ≤ g j; simpa using (hd j).1) i
    have up := T.positive ht (u := g) (v := C • x) (fun j => (hd j).2) i
    rw [map_smul] at lo up
    exact ⟨lo,up⟩
  have sandwich (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
      Real.exp (-C*t)*x i ≤ T.op t x i ∧ T.op t x i ≤ Real.exp (C*t)*x i := by
    let ev := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i
    have hc : ContinuousOn (fun t => T.op t x i) (Ici 0) :=
      ev.continuous.comp_continuousOn (T.continuous_orbit x)
    have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => T.op t x i)
        (T.op s g i) (Ici s) s := right_orbit T hg hs i
    have hu := exponential_upper ht hc hd (fun s hs => (hi s hs i).2)
    have hl := exponential_upper (a := -C) ht hc.neg (fun s hs => (hd s hs).neg)
      (fun s hs => by have h := (hi s hs i).1; dsimp; nlinarith)
    simp only [Pi.neg_apply,T.zero_op] at hl hu
    exact ⟨by nlinarith,hu⟩
  refine ⟨sandwich, ?_⟩
  have bound (t : ℝ) (ht : 0 ≤ t) : ∀ y ∈ errors T x t, y ≤ Real.exp (C*t)-1 := by
    rintro _ ⟨i,rfl⟩
    have ⟨lo,up⟩ := sandwich t ht i
    have hl := (le_div_iff₀ (hx i)).2 lo
    have hu := (div_le_iff₀ (hx i)).2 up
    have h₁ := Real.add_one_le_exp (C*t)
    have h₂ := Real.one_sub_le_exp_neg (C*t)
    rw [neg_mul] at hl
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hn (t : ℝ) : (errors T x t).Nonempty := ⟨_,⟨0,rfl⟩⟩
  have allbounds (t : ℝ) (ht : 0 ≤ t) : BddAbove (errors T x t) ∧
      sSup (errors T x t) ≤ Real.exp (C*t)-1 :=
    ⟨⟨_,bound t ht⟩,csSup_le (hn t) (bound t ht)⟩
  refine ⟨allbounds, squeeze_zero' (g := fun t : ℝ => Real.exp (C*t)-1) ?_ ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (abs_nonneg _).trans (le_csSup (allbounds t (le_of_lt ht)).1 ⟨0,rfl⟩)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (allbounds t (le_of_lt ht)).2
  · have hc : Continuous (fun t : ℝ => Real.exp (C*t)-1) := by fun_prop
    simpa using ((hc.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

end OMA.WeightedSemigroup

theorem OMA.solution : type_of% @OMA.S_mo_385836.main := OMA.WeightedSemigroup.result
