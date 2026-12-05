import OMAStatements.S_mo_288778
import Mathlib

open OMA.S_mo_288778
open scoped Topology

private def edgeX (t : Edge) : ℝ := t.val * (1-t.val)
private def graphMap {n : ℕ} : Unit ⊕ (Fin n × Edge) → ℝ × ℝ :=
  Sum.elim (fun _ => (0,0)) (fun (i,t) => (edgeX t, edgeX t * (2*(i.val : ℝ)+t.val)))

private theorem edgeX_zero (t : Edge) : edgeX t = 0 ↔ t.val = 0 ∨ t.val = 1 := by
  unfold edgeX
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

private theorem graph_fiber {n : ℕ} (x y : Unit ⊕ (Fin n × Edge)) :
    graphMap x = graphMap y ↔ graphKey n x = graphKey n y := by
  classical
  rcases x with u | ⟨i,t⟩ <;> rcases y with v | ⟨j,s⟩
  · cases u; cases v; simp
  · cases u
    by_cases h : s.val = 0 ∨ s.val = 1
    · simp only [graphKey, if_pos h]
      simp [graphMap,(edgeX_zero s).2 h]
    · simp only [graphKey, if_neg h]
      simp [graphMap,Prod.ext_iff,Ne.symm (mt (edgeX_zero s).1 h)]
  · cases v
    by_cases h : t.val = 0 ∨ t.val = 1
    · simp only [graphKey, if_pos h]
      simp [graphMap,(edgeX_zero t).2 h]
    · simp only [graphKey, if_neg h]
      simp [graphMap,Prod.ext_iff,mt (edgeX_zero t).1 h]
  · by_cases ht : t.val = 0 ∨ t.val = 1 <;> by_cases hs : s.val = 0 ∨ s.val = 1
    · simp only [graphKey,if_pos ht,if_pos hs]
      simp [graphMap,(edgeX_zero t).2 ht,(edgeX_zero s).2 hs]
    · simp only [graphKey,if_pos ht,if_neg hs]
      simp [graphMap,Prod.ext_iff,(edgeX_zero t).2 ht,Ne.symm (mt (edgeX_zero s).1 hs)]
    · simp only [graphKey,if_neg ht,if_pos hs]
      simp [graphMap,Prod.ext_iff,(edgeX_zero s).2 hs,mt (edgeX_zero t).1 ht]
    · simp only [graphKey,if_neg ht,if_neg hs,Sum.inr.injEq]
      constructor
      · intro h
        have hx : edgeX t = edgeX s := congrArg Prod.fst h
        have hy : edgeX t * (2*(i.val : ℝ)+t.val) = edgeX s * (2*(j.val : ℝ)+s.val) := congrArg Prod.snd h
        rw [← hx] at hy
        have he := mul_left_cancel₀ (mt (edgeX_zero t).1 ht) hy
        have hi : i = j := by
          apply Fin.ext
          by_contra hn
          rcases lt_or_gt_of_ne hn with hl | hl
          · have hh : ((i.val : ℝ) + 1) ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hl
            linarith [t.property.2,s.property.1]
          · have hh : ((j.val : ℝ) + 1) ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hl
            linarith [s.property.2,t.property.1]
        subst j
        exact Prod.ext rfl (Subtype.ext (by linarith))
      · rintro h; cases h; rfl

private noncomputable def g {n : ℕ} : Bouquet n → ℝ × ℝ :=
  Quotient.lift graphMap (fun x y h => (graph_fiber x y).2 h)

private theorem g_inj {n : ℕ} : Function.Injective (@g n) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro x y h
  exact Quotient.sound ((graph_fiber x y).1 h)

private theorem g_cont {n : ℕ} : Continuous (@g n) := by
  apply Continuous.quotient_lift
  apply Continuous.sumElim continuous_const
  apply continuous_prod_of_discrete_left.mpr
  intro i
  unfold edgeX
  fun_prop

private instance : CompactSpace Disc := by
  apply (isCompact_iff_compactSpace (s := {z : ℂ | ‖z‖ ≤ 1})).mp
  simpa [Metric.closedBall] using (ProperSpace.isCompact_closedBall (0 : ℂ) 1)

private instance : CompactSpace OMA.S_mo_288778.Circle := by
  apply (isCompact_iff_compactSpace (s := {z : ℂ | ‖z‖ = 1})).mp
  simpa [Metric.sphere] using (isCompact_sphere (0 : ℂ) 1)

private def incl (z : OMA.S_mo_288778.Circle) : Disc := ⟨z.val,z.property.le⟩

private theorem extend {n : ℕ} (a : C(OMA.S_mo_288778.Circle, Bouquet n)) :
    ∃ e : C(Disc, ℝ × ℝ), ∀ z : OMA.S_mo_288778.Circle, e (incl z) = g (a z) := by
  have hC : Continuous incl := (continuous_subtype_val : Continuous (fun z : OMA.S_mo_288778.Circle => (z : ℂ))).subtype_mk _
  have hI : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun z : Disc => z.val) h)
  obtain ⟨e, he⟩ := ContinuousMap.exists_extension (hC.isClosedEmbedding hI)
    (⟨g ∘ a, g_cont.comp a.continuous⟩ : C(OMA.S_mo_288778.Circle, ℝ × ℝ))
  exact ⟨e, fun z => ContinuousMap.congr_fun he z⟩

-- The Tietze extensions form the first two coordinates. In the last
-- three coordinates the disk interiors are separated and the boundary is zero.
private noncomputable def depth (z : Disc) : ℝ := 1 - ‖z.val‖
private def tag {m : ℕ} (i : Fin m) (z : Disc) : ℝ := 4*(i.val : ℝ)+z.val.re
private noncomputable def target {n m : ℕ} (e : Fin m → C(Disc, ℝ × ℝ)) :
    Bouquet n ⊕ (Fin m × Disc) → (ℝ × ℝ) × ℝ × ℝ × ℝ :=
  Sum.elim (fun b => (g b,0,0,0)) (fun (i,z) =>
    (e i z, depth z, depth z * tag i z, depth z * z.val.im))

private theorem depth_zero (z : Disc) : depth z = 0 ↔ ‖z.val‖ = 1 := by
  unfold depth
  rw [sub_eq_zero, eq_comm]

private theorem tag_inj {m : ℕ} (i j : Fin m) (z w : Disc) (h : tag i z = tag j w) : i = j := by
  have hz := abs_le.mp ((Complex.abs_re_le_norm z.val).trans z.property)
  have hw := abs_le.mp ((Complex.abs_re_le_norm w.val).trans w.property)
  unfold tag at h
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · have hh : ((i.val : ℝ) + 1) ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hl
    linarith [hz.2, hw.1]
  · have hh : ((j.val : ℝ) + 1) ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hl
    linarith [hw.2, hz.1]

private theorem on_boundary {n m : ℕ} (a : Fin m → C(OMA.S_mo_288778.Circle, Bouquet n))
    (e : Fin m → C(Disc, ℝ × ℝ)) (he : ∀ i z, e i (incl z) = g (a i z))
    (i : Fin m) (z : Disc) (h : ‖z.val‖ = 1) :
    target (n := n) e (.inr (i,z)) = (g (a i ⟨z.val,h⟩),0,0,0) := by
  have h' : e i z = g (a i ⟨z.val,h⟩) := he i ⟨z.val,h⟩
  simp [target, h', (depth_zero z).2 h]

private theorem target_fiber {n m : ℕ} (a : Fin m → C(OMA.S_mo_288778.Circle, Bouquet n))
    (e : Fin m → C(Disc, ℝ × ℝ)) (he : ∀ i z, e i (incl z) = g (a i z))
    (x y : Bouquet n ⊕ (Fin m × Disc)) : target e x = target e y ↔ cellKey a x = cellKey a y := by
  classical
  rcases x with b | ⟨i,z⟩ <;> rcases y with c | ⟨j,w⟩
  · simp [target, cellKey, g_inj.eq_iff]
  · by_cases hw : ‖w.val‖ = 1
    · rw [on_boundary a e he j w hw]
      simp [target, cellKey, hw, g_inj.eq_iff]
    · simp [target, cellKey, hw, Prod.ext_iff, Ne.symm (mt (depth_zero w).1 hw)]
  · by_cases hz : ‖z.val‖ = 1
    · rw [on_boundary a e he i z hz]
      simp [target, cellKey, hz, g_inj.eq_iff]
    · simp [target, cellKey, hz, Prod.ext_iff, mt (depth_zero z).1 hz]
  · by_cases hz : ‖z.val‖ = 1 <;> by_cases hw : ‖w.val‖ = 1
    · rw [on_boundary a e he i z hz, on_boundary a e he j w hw]
      simp [cellKey, hz, hw, g_inj.eq_iff]
    · rw [on_boundary a e he i z hz]
      simp [target, cellKey, hz, hw, Prod.ext_iff, Ne.symm (mt (depth_zero w).1 hw)]
    · rw [on_boundary a e he j w hw]
      simp [target, cellKey, hz, hw, Prod.ext_iff, mt (depth_zero z).1 hz]
    · simp only [cellKey, dif_neg hz, dif_neg hw, Sum.inr.injEq]
      constructor
      · intro H
        have hd : depth z = depth w := congrArg (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => p.2.1) H
        have hx : depth z * tag i z = depth w * tag j w := congrArg (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => p.2.2.1) H
        have hy : depth z * z.val.im = depth w * w.val.im := congrArg (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => p.2.2.2) H
        rw [← hd] at hx hy
        have hn := mt (depth_zero z).1 hz
        have ht := mul_left_cancel₀ hn hx
        have hi := tag_inj i j z w ht
        subst j
        exact Prod.ext rfl (Subtype.ext (Complex.ext (by unfold tag at ht; linarith) (mul_left_cancel₀ hn hy)))
      · rintro H; cases H; rfl

private theorem target_cont {n m : ℕ} (e : Fin m → C(Disc, ℝ × ℝ)) : Continuous (target (n := n) e) := by
  apply Continuous.sumElim
  · exact g_cont.prodMk continuous_const
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    unfold depth tag
    fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_288778.main := by
  intro n m a
  choose e he using fun i => extend (a i)
  let F : PresentationComplex a → (ℝ × ℝ) × ℝ × ℝ × ℝ :=
    Quotient.lift (target e) (fun x y h => (target_fiber a e he x y).2 h)
  have hF : Continuous F := (target_cont e).quotient_lift _
  have hi : Function.Injective F := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y h
    exact Quotient.sound ((target_fiber a e he x y).1 h)
  let T : ((ℝ × ℝ) × ℝ × ℝ × ℝ) → Fin 5 → ℝ := fun x => ![x.1.1,x.1.2,x.2.1,x.2.2.1,x.2.2.2]
  have ht : Continuous T := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [T] <;> fun_prop
  have hit : Function.Injective T := by
    intro x y h
    have h₀ : x.1.1 = y.1.1 := congrFun h 0
    have h₁ : x.1.2 = y.1.2 := congrFun h 1
    have h₂ : x.2.1 = y.2.1 := congrFun h 2
    have h₃ : x.2.2.1 = y.2.2.1 := congrFun h 3
    have h₄ : x.2.2.2 = y.2.2.2 := congrFun h 4
    exact Prod.ext (Prod.ext h₀ h₁) (Prod.ext h₂ (Prod.ext h₃ h₄))
  exact ⟨T ∘ F, ((ht.comp hF).isClosedEmbedding (hit.comp hi)).isEmbedding⟩
