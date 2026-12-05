import OMAStatements.S_mo_339730

namespace OMA.S_mo_339730
end OMA.S_mo_339730

abbrev MXBlock (H : Type*) := Fin 3 → WithLp 1 (ℝ × H)

def MXSpace (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Submodule ℝ (MXBlock H) where
  carrier := {x | (x 0).snd + (x 1).snd + (x 2).snd = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ((x 0).snd + (y 0).snd) + ((x 1).snd + (y 1).snd) + ((x 2).snd + (y 2).snd) = 0
    calc
      _ = (x 0).snd + (x 1).snd + (x 2).snd + ((y 0).snd + (y 1).snd + (y 2).snd) := by abel
      _ = 0 := by rw [show (x 0).snd + (x 1).snd + (x 2).snd = 0 from hx, show (y 0).snd + (y 1).snd + (y 2).snd = 0 from hy, add_zero]
  smul_mem' := by intro c x hx; change c • (x 0).snd + c • (x 1).snd + c • (x 2).snd = _; rw [← smul_add, ← smul_add, show (x 0).snd + (x 1).snd + (x 2).snd = 0 from hx, smul_zero]

@[simp] theorem OMA.S_mo_339730.mem_MXSpace_iff
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : MXBlock H) :
    x ∈ MXSpace H ↔ (x 0).snd + (x 1).snd + (x 2).snd = 0 := by
  rfl

namespace OMA.S_mo_339730
/-- Elements of the one-dimensional extension have an explicit decomposition. -/
theorem mem_sup_span_singleton_iff {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (E : Submodule ℝ X) (x y : X) :
    y ∈ E ⊔ ℝ ∙ x ↔ ∃ e ∈ E, ∃ a : ℝ, e + a • x = y := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨e, he, z, hz, rfl⟩
    rcases (Submodule.mem_span_singleton.mp hz) with ⟨a, ha⟩
    exact ⟨e, he, a, by rw [← ha]⟩
  · rintro ⟨e, he, a, rfl⟩
    exact ⟨e, he, a • x, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, rfl⟩
end OMA.S_mo_339730

namespace OMA.S_mo_339730
end OMA.S_mo_339730

namespace OMA.S_mo_339730
end OMA.S_mo_339730

namespace OMA.S_mo_339730
end OMA.S_mo_339730

theorem OMA.S_mo_339730.mem_sup_span_singleton_self
    {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (E : Submodule ℝ X) (x : X) : x ∈ E ⊔ ℝ ∙ x := by
  rw [mem_sup_span_singleton_iff]
  exact ⟨0, E.zero_mem, 1, by simp⟩

theorem OMA.S_mo_339730.mem_sup_of_mem_left
    {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (E : Submodule ℝ X) (x y : X) (hy : y ∈ E) : y ∈ E ⊔ ℝ ∙ x := by
  rw [mem_sup_span_singleton_iff]
  exact ⟨y, hy, 0, by simp⟩

def MXFlat (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Submodule ℝ (MXSpace H) where
  carrier := {x | ∀ i, (x.val i).snd = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i; change (x.val i).snd + (y.val i).snd = 0; rw [hx i, hy i, add_zero]
  smul_mem' := by intro c x hx i; change c • (x.val i).snd = 0; rw [hx i, smul_zero]

noncomputable def MXDrop (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : MXSpace H →ₗ[ℝ] MXSpace H where
  toFun x := ⟨fun i => WithLp.toLp 1 ((x.val i).fst, (0:H)), by change (0:H)+0+0=0; simp⟩
  map_add' x y := by
    apply Subtype.ext; funext i; apply (WithLp.linearEquiv 1 ℝ (ℝ × H)).injective; apply Prod.ext
    · rfl
    · change (0:H) = 0+0; simp
  map_smul' c x := by
    apply Subtype.ext; funext i; apply (WithLp.linearEquiv 1 ℝ (ℝ × H)).injective; apply Prod.ext
    · rfl
    · change (0:H) = c • 0; simp

theorem MXDrop_contract {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : MXSpace H) : ‖MXDrop H x‖ ≤ ‖x‖ := by
  change ‖(MXDrop H x).val‖ ≤ ‖x.val‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x.val)).2
  intro i
  calc
    _ = ‖(x.val i).fst‖ + ‖(0:H)‖ := WithLp.prod_norm_eq_of_L1 _
    _ ≤ ‖x.val i‖ := by rw [WithLp.prod_norm_eq_of_L1]; simp
    _ ≤ _ := norm_le_pi_norm x.val i

theorem MXFlat_complemented {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] : OMA.S_mo_339730.IsCComplemented 1 (MXFlat H) := by
  let P := (MXDrop H).mkContinuous 1 (by intro x; simpa using MXDrop_contract x)
  refine ⟨P, fun x i => rfl, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext; funext i; apply (WithLp.linearEquiv 1 ℝ (ℝ × H)).injective; apply Prod.ext
    · rfl
    · exact (hx i).symm
  · apply P.opNorm_le_bound zero_le_one; intro x; rw [one_mul]; exact MXDrop_contract x

noncomputable def MXFlatEmb (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : MXFlat H →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := (x.val.val i).fst
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem MXFlatEmb_inj (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Function.Injective (MXFlatEmb H) := by
  intro x y h
  apply Subtype.ext; apply Subtype.ext; funext i
  apply (WithLp.linearEquiv 1 ℝ (ℝ × H)).injective; apply Prod.ext
  · exact congrFun h i
  · exact (x.property i).trans (y.property i).symm

theorem MXFlat_finiteDimensional (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : FiniteDimensional ℝ (MXFlat H) := FiniteDimensional.of_injective (V₂ := Fin 3 → ℝ) (MXFlatEmb H) (MXFlatEmb_inj H)

namespace OMA.S_mo_339730
section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
def mxBump (i : Fin 3) (t : ℝ) : MXSpace H :=
 ⟨fun j => WithLp.toLp 1 (if j = i then t else 0, 0), by change (0:H) + 0 + 0 = 0; simp⟩
end
end OMA.S_mo_339730

namespace OMA.S_mo_339730
theorem mxBump_test {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (Q : MXSpace H →L[ℝ] MXSpace H) (z : MXSpace H) (i : Fin 3)
    (hfix : ∀ t, Q (mxBump i t) = mxBump i t) (hz : z.val i = 0) (hn : ‖z‖ ≤ 1) :
    1 + ‖((Q z).val i).snd‖ ≤ ‖Q‖ := by
  have test (t : ℝ) (ht : |t| = 1) : |((Q z).val i).fst + t| + ‖((Q z).val i).snd‖ ≤ ‖Q‖ := by
    have bound : ‖z + mxBump i t‖ ≤ 1 := by
      change ‖z.val + (mxBump (H := H) i t).val‖ ≤ 1
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
      intro j
      change ‖z.val j + WithLp.toLp 1 (if j = i then t else 0, (0:H))‖ ≤ 1
      by_cases h : j = i
      · subst j; rw [hz,zero_add,WithLp.prod_norm_eq_of_L1]; simpa [mxBump,Real.norm_eq_abs,ht]
      · rw [if_neg h]; change ‖z.val j + 0‖ ≤ 1; rw [add_zero]; exact (norm_le_pi_norm z.val j).trans hn
    have hu := (norm_le_pi_norm (Q (z + mxBump i t)).val i).trans ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg Q)))
    rw [map_add,hfix, mul_one,WithLp.prod_norm_eq_of_L1] at hu
    change ‖((Q z).val i).fst + (if i = i then t else 0)‖ + ‖((Q z).val i).snd + 0‖ ≤ _ at hu
    simpa [Real.norm_eq_abs] using hu
  by_cases h : 0 ≤ ((Q z).val i).fst
  · have ht := test 1 (by norm_num); rw [abs_of_nonneg (by linarith)] at ht; linarith
  · have ht := test (-1) (by norm_num); rw [abs_of_nonpos (by linarith)] at ht; linarith
end OMA.S_mo_339730

namespace OMA.S_mo_339730
theorem mxRange_coeff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {x y : MXSpace H} (hy : y ∈ MXFlat H ⊔ ℝ ∙ x) : ∃ a : ℝ, ∀ i, (y.val i).snd = a • (x.val i).snd := by
  obtain ⟨e,he,a,rfl⟩ := (mem_sup_span_singleton_iff _ _ _).mp hy
  refine ⟨a, fun i => ?_⟩
  change (e.val i).snd + a • (x.val i).snd = _
  rw [show (e.val i).snd = 0 from he i, zero_add]
end OMA.S_mo_339730

theorem MXSpace_closed (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : IsClosed (MXSpace H : Set (MXBlock H)) := by
  have h (i : Fin 3) : Continuous (fun x : MXBlock H => (x i).snd) := continuous_snd.comp ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ H).continuous.comp (continuous_apply i))
  exact isClosed_eq (((h 0).add (h 1)).add (h 2)) continuous_const

theorem MXSpace_complete (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] : CompleteSpace (MXSpace H) := by
  haveI := MXSpace_closed H
  exact IsClosed.completeSpace_coe

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
end

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
end

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
end

abbrev MXModelH := C(unitInterval, ℝ)

section
open OMA.S_mo_339730
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
noncomputable def mxLeg (i j : Fin 3) (h : i ≠ j) (v : H) : MXSpace H :=
  ⟨fun k => WithLp.toLp 1 ((0:ℝ), if k = i then v else if k = j then 0 else -v), by
    change (if (0:Fin 3) = i then v else if (0:Fin 3) = j then 0 else -v) + _ + _ = 0
    fin_cases i <;> fin_cases j <;> simp_all +decide⟩
end

section
open OMA.S_mo_339730
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem mxLeg_norm (i j : Fin 3) (h : i ≠ j) (v : H) : ‖mxLeg i j h v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2; intro k
  rw [WithLp.prod_norm_eq_of_L1]; change ‖(0:ℝ)‖ + ‖if k = i then v else if k = j then 0 else -v‖ ≤ _
  split_ifs <;> simp
end

section
open OMA.S_mo_339730
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem mxLeg_test (Q : MXSpace H →L[ℝ] MXSpace H) (hfix : ∀ i t, Q (mxBump i t) = mxBump i t) (hQ : ‖Q‖ ≤ 1+1/10) (i j : Fin 3) (h : i ≠ j) (v : H) (hv : 0 < ‖v‖) : ‖((Q (mxLeg i j h v)).val j).snd‖ ≤ ‖v‖/10 := by
  let z := mxLeg i j h v
  have hh : z.val j = 0 := by simp [z,mxLeg,h.symm]
  have hb := mxBump_test Q (‖v‖⁻¹ • z) j (hfix j) (by change ‖v‖⁻¹ • z.val j = 0; rw [hh,smul_zero]) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),← div_eq_inv_mul]; exact (div_le_one hv).2 (mxLeg_norm i j h v))
  rw [map_smul] at hb
  change 1 + ‖‖v‖⁻¹ • ((Q z).val j).snd‖ ≤ ‖Q‖ at hb
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),← div_eq_inv_mul] at hb
  have ha : ‖((Q z).val j).snd‖ / ‖v‖ ≤ 1/10 := by linarith
  linarith [(div_le_iff₀ hv).mp ha]
end

noncomputable def MXPolyEmb : Polynomial ℝ →ₗ[ℝ] MXModelH where
  toFun p := p.toContinuousMapOn _
  map_add' p q := by ext x; exact Polynomial.eval_add
  map_smul' a p := by ext x; exact Polynomial.eval_smul a p (x : ℝ)

theorem MXModelH_inf : ¬ FiniteDimensional ℝ MXModelH := by
  intro h
  apply Polynomial.not_finite (R := ℝ)
  apply FiniteDimensional.of_injective MXPolyEmb
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  apply p.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).mono
  intro x hx
  exact DFunLike.congr_fun hp (⟨x,hx⟩ : unitInterval)

noncomputable def MXLegMap : MXModelH →ₗ[ℝ] MXSpace MXModelH where
  toFun v := mxLeg 0 1 (by decide) v
  map_add' v w := by
    ext k; apply (WithLp.equiv 1 (ℝ × MXModelH)).injective; apply Prod.ext
    · change (0 : ℝ) = 0 + 0; simp
    · change (if k = 0 then _ else if k = 1 then _ else _) = (if k = 0 then _ else if k = 1 then _ else _) + (if k = 0 then _ else if k = 1 then _ else _); fin_cases k <;> simp [add_comm]
  map_smul' a v := by
    ext k; apply (WithLp.equiv 1 (ℝ × MXModelH)).injective; apply Prod.ext
    · change (0 : ℝ) = a • 0; simp
    · change (if k = 0 then _ else if k = 1 then _ else _) = a • (if k = 0 then _ else if k = 1 then _ else _); fin_cases k <;> simp

theorem MXLegMap_injective : Function.Injective MXLegMap := by
  intro v w h
  have hh := congrArg (fun z : MXSpace MXModelH => (z.val (0 : Fin 3)).snd) h
  simpa [MXLegMap, mxLeg] using hh

theorem MXSpace_inf : ¬ FiniteDimensional ℝ (MXSpace MXModelH) := by
  intro h
  have hf : FiniteDimensional ℝ MXModelH := FiniteDimensional.of_injective MXLegMap MXLegMap_injective
  exact MXModelH_inf hf

theorem MXSpace_sep : TopologicalSpace.SeparableSpace (MXSpace MXModelH) := by infer_instance

theorem mxComparable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : MXSpace H) (hx : x ∉ MXFlat H) : ∃ i j : Fin 3, i ≠ j ∧ 0 < ‖(x.val j).snd‖ ∧ ‖(x.val j).snd‖ ≤ ‖(x.val i).snd‖ ∧ ‖(x.val i).snd‖ ≤ 2 * ‖(x.val j).snd‖ := by
  let v (k : Fin 3) := (x.val k).snd
  have hz : v 0 + v 1 + v 2 = 0 := x.property
  have tri (a b c : H) (h : a + b + c = 0) : ‖a‖ ≤ ‖b‖ + ‖c‖ := by
    have hh : a = -(b+c) := by rw [eq_neg_iff_add_eq_zero, ←add_assoc]; exact h
    rw [hh,norm_neg]; exact norm_add_le _ _
  have t0 := tri _ _ _ hz
  have t1 := tri (v 1) (v 0) (v 2) (by rwa [add_comm (v 1)])
  have t2 := tri (v 2) (v 0) (v 1) (by rw [add_assoc,add_comm]; exact hz)
  have hn : 0 < ‖v 0‖ ∨ 0 < ‖v 1‖ ∨ 0 < ‖v 2‖ := by
    by_contra! h
    apply hx; intro i; fin_cases i
    · exact norm_le_zero_iff.mp h.1
    · exact norm_le_zero_iff.mp h.2.1
    · exact norm_le_zero_iff.mp h.2.2
  change ∃ i j : Fin 3, i ≠ j ∧ 0 < ‖v j‖ ∧ ‖v j‖ ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2 * ‖v j‖
  rcases le_total ‖v 0‖ ‖v 1‖ with h|h <;> rcases le_total ‖v 1‖ ‖v 2‖ with h'|h' <;> rcases le_total ‖v 0‖ ‖v 2‖ with h''|h''
  all_goals first | (refine ⟨0,1, by decide, ?_, ?_, ?_⟩ <;> rcases hn with hn|hn|hn <;> linarith) | (refine ⟨0,2, by decide, ?_, ?_, ?_⟩ <;> rcases hn with hn|hn|hn <;> linarith) | (refine ⟨1,0, by decide, ?_, ?_, ?_⟩ <;> rcases hn with hn|hn|hn <;> linarith) | (refine ⟨1,2, by decide, ?_, ?_, ?_⟩ <;> rcases hn with hn|hn|hn <;> linarith) | (refine ⟨2,1, by decide, ?_, ?_, ?_⟩ <;> rcases hn with hn|hn|hn <;> linarith) | (refine ⟨2,0, by decide, ?_, ?_, ?_⟩ <;> rcases hn with hn|hn|hn <;> linarith)

theorem mxCoeff_absurd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {u v : H} {a b : ℝ} (hv : 0 < ‖v‖) (hvu : ‖v‖ ≤ ‖u‖) (huv : ‖u‖ ≤ 2 * ‖v‖) (ha : ‖a • v‖ ≤ ‖u‖ / 10) (hb : ‖b • u‖ ≤ ‖v‖ / 10) (hab : a • v + b • v = v) : False := by
  rw [norm_smul,Real.norm_eq_abs] at ha hb
  have la : |a| ≤ 1/5 := by nlinarith only [ha,huv,hv, mul_pos (show (0:ℝ) < 5 by norm_num) hv, le_of_not_gt (show ¬ 1/5 < |a| from by intro h; nlinarith [mul_pos (sub_pos.mpr h) hv])]
  have lb : |b| ≤ 1/10 := by by_contra! h; nlinarith [mul_pos (sub_pos.mpr h) (lt_of_lt_of_le hv hvu)]
  have hh := norm_add_le (a • v) (b • v)
  rw [hab,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  nlinarith [mul_le_mul_of_nonneg_right la hv.le,mul_le_mul_of_nonneg_right lb hv.le]

theorem mxLegResidual {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : MXSpace H) (i j : Fin 3) (h : i ≠ j) : x - mxLeg i j h (x.val i).snd - mxLeg j i h.symm (x.val j).snd ∈ MXFlat H := by
  intro k
  have hz : (x.val 0).snd + (x.val 1).snd + (x.val 2).snd = 0 := x.property
  change (x.val k).snd - (if k=i then _ else if k=j then _ else _) - (if k=j then _ else if k=i then _ else _) = 0
  fin_cases i <;> fin_cases j <;> first | contradiction | (fin_cases k <;> simp_all <;> abel_nf at * <;> assumption)

open OMA.S_mo_339730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339730.main) := by
  intro h
  haveI := MXSpace_complete MXModelH
  haveI := MXSpace_sep
  obtain ⟨x,hx,Q,hr,hf,hQ⟩ := h (MXSpace MXModelH) MXSpace_inf (MXFlat MXModelH) (MXFlat_finiteDimensional _) 1 le_rfl MXFlat_complemented (1/10) (by norm_num)
  obtain ⟨i,j,hij,hp,h1,h2⟩ := mxComparable x hx
  let u := (x.val i).snd
  let v := (x.val j).snd
  let A := mxLeg i j hij u
  let B := mxLeg j i hij.symm v
  have bump : ∀ k t, Q (mxBump k t) = mxBump k t := fun k t => hf _ (mem_sup_of_mem_left _ _ _ (show mxBump k t ∈ MXFlat MXModelH from fun _ => rfl))
  obtain ⟨a,ha⟩ := mxRange_coeff (hr A)
  obtain ⟨b,hb⟩ := mxRange_coeff (hr B)
  have ta := mxLeg_test Q bump hQ i j hij u (hp.trans_le h1)
  have tb := mxLeg_test Q bump hQ j i hij.symm v hp
  change ‖((Q A).val j).snd‖ ≤ _ at ta
  change ‖((Q B).val i).snd‖ ≤ _ at tb
  rw [ha] at ta
  rw [hb] at tb
  apply mxCoeff_absurd hp h1 h2 ta tb
  have he : x - A - B ∈ MXFlat MXModelH := mxLegResidual x i j hij
  have heq := hf _ (mem_sup_of_mem_left _ _ _ he)
  rw [map_sub,map_sub,hf x (mem_sup_span_singleton_self _ _)] at heq
  have eq0 := (congrArg (fun z : MXSpace MXModelH => (z.val j).snd) heq).trans (he j)
  change (x.val j).snd - ((Q A).val j).snd - ((Q B).val j).snd = 0 at eq0
  rw [ha,hb,sub_sub] at eq0
  exact (sub_eq_zero.mp eq0).symm
