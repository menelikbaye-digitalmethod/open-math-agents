import OMAStatements.S_mo_196583

open Filter Set
open scoped Topology

namespace OMA.S_mo_196583

private theorem eq_of_inner_right {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {x y : E} (h : ∀ z, inner A z x = inner A z y) : x = y := by
  apply sub_eq_zero.mp
  apply (CStarModule.inner_self (A := A)).mp
  rw [CStarModule.inner_sub_right, h, sub_self]

private theorem action_add_left {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    (a b : A) (x : E) : (a + b) • x = a • x + b • x := by
  apply eq_of_inner_right (A := A)
  intro z
  simp [add_mul]

private theorem action_add_right {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    (a : A) (x y : E) : a • (x + y) = a • x + a • y := by
  apply eq_of_inner_right (A := A)
  intro z
  simp [mul_add]

private theorem action_norm_le {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    (a : A) (x : E) : ‖a • x‖ ≤ ‖a‖ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  calc
    ‖a • x‖ ^ 2 = ‖a * (inner A x x * star a)‖ := by
      rw [CStarModule.norm_sq_eq (A := A), CStarModule.inner_op_smul_right,
        CStarModule.inner_op_smul_left]
    _ ≤ ‖a‖ * (‖inner A x x‖ * ‖star a‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖a‖ * ‖x‖) ^ 2 := by
      rw [norm_star, ← CStarModule.norm_sq_eq (A := A)]
      ring

private theorem continuous_biadd {D L G : Type*} [NormedAddCommGroup D]
    [NormedAddCommGroup L] [NormedAddCommGroup G] (p : D →+ L →+ G)
    (bound : ∀ x y, ‖p x y‖ ≤ ‖x‖ * ‖y‖) : Continuous fun z : D × L => p z.1 z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun w : D × L => ‖w.1 - z.1‖ * ‖w.2‖ + ‖z.1‖ * ‖w.2 - z.2‖)
  · intro w
    rw [dist_eq_norm]
    calc
      _ = ‖p (w.1 - z.1) w.2 + p z.1 (w.2 - z.2)‖ := by
        congr 1
        simp only [map_sub, AddMonoidHom.sub_apply]
        abel
      _ ≤ ‖p (w.1 - z.1) w.2‖ + ‖p z.1 (w.2 - z.2)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (bound _ _) (bound _ _)
  · have hc : Continuous (fun w : D × L => ‖w.1 - z.1‖ * ‖w.2‖ +
        ‖z.1‖ * ‖w.2 - z.2‖) := by fun_prop
    simpa [ContinuousAt] using hc.continuousAt (x := z)

private theorem extend_biadd {D L P Q G : Type*} [NormedAddCommGroup D]
    [NormedAddCommGroup L] [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [NormedAddCommGroup G] [CompleteSpace G] {d : D →+ P} {l : L →+ Q}
    (hd : IsDenseInducing d) (hl : IsDenseInducing l) (p : D →+ L →+ G)
    (bound : ∀ x y, ‖p x y‖ ≤ ‖x‖ * ‖y‖) :
    ∃ q : P × Q → G, Continuous q ∧ ∀ x y, q (d x, l y) = p x y := by
  have hc := continuous_biadd p bound
  exact ⟨(hd.prodMap hl).extend (fun z : D × L => p z.1 z.2),
    hd.extend_Z_bilin hl hc, fun x y => (hd.prodMap hl).extend_eq hc ⟨x, y⟩⟩

private theorem starAlgHom_nonneg {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder A] [PartialOrder B] [StarOrderedRing A]
    [StarOrderedRing B] (f : A →⋆ₙₐ[ℂ] B) {a : A} (ha : 0 ≤ a) : 0 ≤ f a := by
  refine AddSubmonoid.closure_induction
    (motive := fun x _ => 0 ≤ f x) ?_ (by simp) ?_ (StarOrderedRing.nonneg_iff.mp ha)
  · rintro _ ⟨x, rfl⟩
    simpa only [map_mul, map_star] using star_mul_self_nonneg (f x)
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_nonneg hx hy


private theorem hilbert_of_dense {A F D L : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {d : D → A} {c : L → F} (hd : DenseRange d) (hc : DenseRange c)
    (ip : F × F → A) (act : A × F → F) (ip_cont : Continuous ip) (act_cont : Continuous act)
    (add : ∀ x y z, ip (c x, c y + c z) = ip (c x, c y) + ip (c x, c z))
    (pos : ∀ x, 0 ≤ ip (c x, c x))
    (norm : ∀ x, ‖c x‖ = Real.sqrt ‖ip (c x, c x)‖)
    (star_eq : ∀ x y, star (ip (c x, c y)) = ip (c y, c x))
    (complex : ∀ (r : ℂ) x y, ip (c x, r • c y) = r • ip (c x, c y))
    (action : ∀ a x y, ip (c x, act (d a, c y)) = d a * ip (c x, c y)) :
    ∃ (_ : SMul A F) (_ : CStarModule A F),
      (∀ a x, a • x = act (a, x)) ∧ (∀ x y, inner A x y = ip (x, y)) := by
  have ip_add (x y z : F) : ip (x, y + z) = ip (x, y) + ip (x, z) := by
    refine hc.induction_on₃ (isClosed_eq ?_ ?_) add x y z
    · exact ip_cont.comp (by fun_prop)
    · exact (ip_cont.comp (by fun_prop)).add (ip_cont.comp (by fun_prop))
  have ip_pos (x : F) : 0 ≤ ip (x, x) :=
    hc.induction_on x (CStarAlgebra.isClosed_nonneg.preimage (ip_cont.comp (by fun_prop))) pos
  have ip_norm (x : F) : ‖x‖ = Real.sqrt ‖ip (x, x)‖ :=
    hc.induction_on x (isClosed_eq continuous_norm
      (Real.continuous_sqrt.comp ((continuous_norm.comp ip_cont).comp (by fun_prop)))) norm
  have ip_zero (x : F) : ip (x, x) = 0 ↔ x = 0 := by
    constructor
    · intro h
      apply norm_eq_zero.mp
      simpa [h] using ip_norm x
    · rintro rfl
      have h := ip_add 0 0 0
      rw [add_zero] at h
      apply add_left_cancel (a := ip (0, 0))
      rw [add_zero, ← h]
  have ip_star (x y : F) : star (ip (x, y)) = ip (y, x) :=
    hc.induction_on₂ (isClosed_eq (continuous_star.comp ip_cont)
      (ip_cont.comp continuous_swap)) star_eq x y
  have ip_complex (r : ℂ) (x y : F) : ip (x, r • y) = r • ip (x, y) :=
    hc.induction_on₂ (isClosed_eq
      (ip_cont.comp (continuous_fst.prodMk (continuous_snd.const_smul r)))
      (ip_cont.const_smul r)) (complex r) x y
  have ip_action (a : A) (x y : F) : ip (x, act (a, y)) = a * ip (x, y) := by
    have hclosed : IsClosed {p : A × F × F |
        ip (p.2.1, act (p.1, p.2.2)) = p.1 * ip p.2} :=
      isClosed_eq
        (ip_cont.comp (continuous_snd.fst.prodMk
          (act_cont.comp (continuous_fst.prodMk continuous_snd.snd))))
        (continuous_fst.mul (ip_cont.comp continuous_snd))
    exact isClosed_property (hd.prodMap (hc.prodMap hc)) hclosed
      (fun p => action p.1 p.2.1 p.2.2) (a, x, y)
  let actionInstance : SMul A F := ⟨fun a x => act (a, x)⟩
  let moduleInstance : CStarModule A F :=
    { inner := fun x y => ip (x, y)
      inner_add_right := ip_add _ _ _
      inner_self_nonneg := ip_pos _
      inner_self := ip_zero _
      inner_op_smul_right := ip_action _ _ _
      inner_smul_right_complex := ip_complex _ _ _
      star_inner := ip_star
      norm_eq_sqrt_norm_inner_self := ip_norm }
  exact ⟨actionInstance, moduleInstance, fun _ _ => rfl, fun _ _ => rfl⟩

end OMA.S_mo_196583

open OMA.S_mo_196583

set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_mo_196583.main := by
  classical
  intro ι instPre instDir instNonempty A instA instOrdA instStarA B E instB instOrdB
    instStarB instFin instE instSpace instComp instSMul instHilbert b e instDirB instDirE
    f hf hfb hd heS heI
  -- Form the two algebraic direct limits and embed the coefficient limit densely in A.
  let D := DirectLimit B b
  let L := DirectLimit E e
  let b₀ : ∀ i, B i →ₗ[ℂ] D := DirectLimit.Module.of ℂ ι B b
  let e₀ : ∀ i, E i →ₗ[ℂ] L := DirectLimit.Module.of ℂ ι E e
  let f₀ : D →ₗ[ℂ] A := DirectLimit.Module.lift ℂ ι B b (fun i => (f i : B i →ₗ[ℂ] A)) hfb
  have hf₀ (i) (a : B i) : f₀ (b₀ i a) = f i a := rfl
  have hbNorm (i) (a : B i) : ‖f i a‖ = ‖a‖ := NonUnitalStarAlgHom.norm_map (f i) (hf i) a
  have hf₀_inj : Function.Injective f₀ := by
    intro a a'
    induction a, a' using DirectLimit.induction₂ with
    | _ i x y =>
      change f i x = f i y → b₀ i x = b₀ i y
      exact fun h => congrArg (b₀ i) (hf i h)
  let dNormed : NormedAddCommGroup D := NormedAddCommGroup.induced D A f₀ hf₀_inj
  let : UniformSpace D := dNormed.toUniformSpace
  let : TopologicalSpace D := dNormed.toUniformSpace.toTopologicalSpace
  have hDNorm (i) (a : B i) : ‖b₀ i a‖ = ‖a‖ := hbNorm i a
  have hd₀ : DenseRange f₀ := by
    have hr : range f₀ = ⋃ i, range (f i) := by
      ext a
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk b x
        exact mem_iUnion.mpr ⟨i, y, rfl⟩
      · intro ha
        obtain ⟨i, y, rfl⟩ := mem_iUnion.mp ha
        exact ⟨b₀ i y, rfl⟩
    change Dense (range f₀)
    rw [hr]
    exact hd
  have f₀iso : Isometry f₀ := AddMonoidHomClass.isometry_of_norm f₀ fun _ => rfl
  have df₀ : IsDenseInducing f₀ := ⟨f₀iso.isUniformInducing.isInducing, hd₀⟩

  -- Inner product compatibility gives a consistent norm on the module direct limit.
  have heNorm (i j) (h : i ≤ j) (x : E i) : ‖e i j h x‖ = ‖x‖ := by
    rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := B j) (e i j h x), heI i j h,
      CStarModule.norm_eq_sqrt_norm_inner_self (A := B i) x,
      ← hbNorm j (b i j h (inner (B i) x x)), hfb i j h, hbNorm i]
  have heInj (i j) (h : i ≤ j) : Function.Injective (e i j h) :=
    (AddMonoidHomClass.isometry_of_norm (e i j h) (heNorm i j h)).injective
  let : Norm L :=
    ⟨DirectLimit.lift e (fun _ x => ‖x‖) fun i j h x => (heNorm i j h x).symm⟩
  have hLNorm (i) (x : E i) : ‖e₀ i x‖ = ‖x‖ := rfl
  let lcore : NormedSpace.Core ℂ L := {
    norm_nonneg := by
      intro x
      induction x using DirectLimit.induction with
      | _ i x => exact norm_nonneg x
    norm_eq_zero_iff := by
      intro x
      induction x using DirectLimit.induction with
      | _ i x =>
        change ‖e₀ i x‖ = 0 ↔ e₀ i x = 0
        rw [hLNorm, norm_eq_zero]
        constructor
        · rintro rfl
          exact map_zero _
        · intro hx
          have : Function.Injective (e₀ i) := DirectLimit.mk_injective e heInj i
          exact this (hx.trans (map_zero _).symm)
    norm_smul := by
      intro c x
      induction x using DirectLimit.induction with
      | _ i x =>
        change ‖c • e₀ i x‖ = ‖c‖ * ‖e₀ i x‖
        rw [← map_smul, hLNorm, hLNorm, norm_smul]
    norm_triangle := by
      intro x y
      induction x, y using DirectLimit.induction₂ with
      | _ i x y =>
        change ‖e₀ i x + e₀ i y‖ ≤ ‖e₀ i x‖ + ‖e₀ i y‖
        rw [← map_add, hLNorm, hLNorm, hLNorm]
        exact norm_add_le _ _ }
  let lNormed : NormedAddCommGroup L := NormedAddCommGroup.ofCore lcore
  let : UniformSpace L := lNormed.toUniformSpace
  let : TopologicalSpace L := lNormed.toUniformSpace.toTopologicalSpace
  let : NormedSpace ℂ L := NormedSpace.ofCore lcore
  let F := UniformSpace.Completion L
  let c : L →ₗᵢ[ℂ] F := UniformSpace.Completion.toComplₗᵢ
  have dc : IsDenseInducing c := UniformSpace.Completion.isDenseInducing_coe

  -- The bounded inner product extends to the completion.
  let inner₀ : L → L → A :=
    DirectLimit.lift₂ e e (fun i x y => f i (inner (B i) x y)) (fun i j h x y => by
      rw [heI i j h, hfb i j h])
  have inner_stage (i) (x y : E i) : inner₀ (e₀ i x) (e₀ i y) = f i (inner (B i) x y) :=
    DirectLimit.lift₂_def e e _ _ i x y
  have inner_add_l (x y z : L) : inner₀ (x + y) z = inner₀ x z + inner₀ y z := by
    induction x, y, z using DirectLimit.induction₃ with
    | _ i x y z =>
      change inner₀ (e₀ i x + e₀ i y) (e₀ i z) =
        inner₀ (e₀ i x) (e₀ i z) + inner₀ (e₀ i y) (e₀ i z)
      rw [← map_add (e₀ i), inner_stage, inner_stage, inner_stage,
        CStarModule.inner_add_left, map_add]
  have inner_add_r (x y z : L) : inner₀ x (y + z) = inner₀ x y + inner₀ x z := by
    induction x, y, z using DirectLimit.induction₃ with
    | _ i x y z =>
      change inner₀ (e₀ i x) (e₀ i y + e₀ i z) =
        inner₀ (e₀ i x) (e₀ i y) + inner₀ (e₀ i x) (e₀ i z)
      rw [← map_add (e₀ i), inner_stage, inner_stage, inner_stage,
        CStarModule.inner_add_right, map_add]
  let innerAdd : L →+ L →+ A := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (inner₀ x) (inner_add_r x))
    (fun x y => AddMonoidHom.ext (inner_add_l x y))
  have inner_bound (x y : L) : ‖innerAdd x y‖ ≤ ‖x‖ * ‖y‖ := by
    induction x, y using DirectLimit.induction₂ with
    | _ i x y =>
      change ‖inner₀ (e₀ i x) (e₀ i y)‖ ≤ ‖e₀ i x‖ * ‖e₀ i y‖
      rw [inner_stage, hbNorm, hLNorm, hLNorm]
      exact CStarModule.norm_inner_le (A := B i) (E i)
  obtain ⟨ip, ip_cont, ip_coe⟩ := extend_biadd (d := c.toLinearMap.toAddMonoidHom)
    (l := c.toLinearMap.toAddMonoidHom) dc dc innerAdd inner_bound
  have ip_coe' (x y : L) : ip (c x, c y) = innerAdd x y := ip_coe x y
  have ip_stage (i) (x y : E i) : ip (c (e₀ i x), c (e₀ i y)) = f i (inner (B i) x y) :=
    (ip_coe (e₀ i x) (e₀ i y)).trans (inner_stage i x y)

  have same_stage (a : D) (x y : L) :
      ∃ (i : ι) (a' : B i) (x' y' : E i), a = b₀ i a' ∧ x = e₀ i x' ∧ y = e₀ i y' := by
    obtain ⟨i, a', rfl⟩ := DirectLimit.exists_eq_mk b a
    obtain ⟨j, x', y', rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ e x y
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, b i k hik a', e j k hjk x', e j k hjk y',
      DirectLimit.eq_of_le _ k hik, DirectLimit.eq_of_le _ k hjk, DirectLimit.eq_of_le _ k hjk⟩
  have same_stage' (a a' : D) (x : L) :
      ∃ (i : ι) (u v : B i) (y : E i), a = b₀ i u ∧ a' = b₀ i v ∧ x = e₀ i y := by
    obtain ⟨i, u, v, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ b a a'
    obtain ⟨j, y, rfl⟩ := DirectLimit.exists_eq_mk e x
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, b i k hik u, b i k hik v, e j k hjk y,
      DirectLimit.eq_of_le _ k hik, DirectLimit.eq_of_le _ k hik, DirectLimit.eq_of_le _ k hjk⟩
  -- Extend the coefficient action along both dense embeddings.
  let action₀ : D → L → L := DirectLimit.map₂ b e e (fun i a x => a • x) heS
  have action_stage (i) (a : B i) (x : E i) : action₀ (b₀ i a) (e₀ i x) = e₀ i (a • x) :=
    DirectLimit.map₂_def b e e _ _ i a x
  have action_add_l (a b : D) (x : L) : action₀ (a + b) x = action₀ a x + action₀ b x := by
    obtain ⟨i, a, b, x, rfl, rfl, rfl⟩ := same_stage' a b x
    rw [← map_add (b₀ i), action_stage, action_stage, action_stage, action_add_left, map_add]
  have action_add_r (a : D) (x y : L) : action₀ a (x + y) = action₀ a x + action₀ a y := by
    obtain ⟨i, a, x, y, rfl, rfl, rfl⟩ := same_stage a x y
    rw [← map_add (e₀ i), action_stage, action_stage, action_stage, action_add_right, map_add]
  let actionAdd : D →+ L →+ F := AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk' (fun x => c (action₀ a x)) (fun _ _ => by
      rw [action_add_r, map_add]))
    (fun a b => AddMonoidHom.ext fun x => by
      change c (action₀ (a + b) x) = c (action₀ a x) + c (action₀ b x)
      rw [action_add_l, map_add])
  have action_bound (a : D) (x : L) : ‖actionAdd a x‖ ≤ ‖a‖ * ‖x‖ := by
    obtain ⟨i, a, x, _, rfl, rfl, _⟩ := same_stage a x x
    change ‖c (action₀ (b₀ i a) (e₀ i x))‖ ≤ ‖b₀ i a‖ * ‖e₀ i x‖
    rw [action_stage, c.norm_map, hLNorm, hDNorm, hLNorm]
    exact action_norm_le a x
  obtain ⟨act, act_cont, act_coe⟩ := extend_biadd (d := f₀.toAddMonoidHom)
    (l := c.toLinearMap.toAddMonoidHom) df₀ dc actionAdd action_bound
  have act_stage (i) (a : B i) (x : E i) : act (f i a, c (e₀ i x)) = c (e₀ i (a • x)) := by
    rw [← hf₀]
    exact (act_coe (b₀ i a) (e₀ i x)).trans (congrArg c (action_stage i a x))

  have ip_add (x y z : L) : ip (c x, c y + c z) = ip (c x, c y) + ip (c x, c z) := by
    rw [← map_add c y z, ip_coe', ip_coe', ip_coe', map_add]
  have ip_pos (x : L) : 0 ≤ ip (c x, c x) := by
    induction x using DirectLimit.induction with
    | _ i x =>
      change 0 ≤ ip (c (e₀ i x), c (e₀ i x))
      rw [ip_stage]
      exact starAlgHom_nonneg (f i) CStarModule.inner_self_nonneg
  have ip_norm (x : L) : ‖c x‖ = Real.sqrt ‖ip (c x, c x)‖ := by
    induction x using DirectLimit.induction with
    | _ i x =>
      change ‖c (e₀ i x)‖ = Real.sqrt ‖ip (c (e₀ i x), c (e₀ i x))‖
      rw [c.norm_map, hLNorm, ip_stage, hbNorm]
      exact CStarModule.norm_eq_sqrt_norm_inner_self (A := B i) x
  have ip_star (x y : L) : star (ip (c x, c y)) = ip (c y, c x) := by
    induction x, y using DirectLimit.induction₂ with
    | _ i x y =>
      change star (ip (c (e₀ i x), c (e₀ i y))) = ip (c (e₀ i y), c (e₀ i x))
      rw [ip_stage, ip_stage, ← map_star, CStarModule.star_inner]
  have ip_complex (r : ℂ) (x y : L) : ip (c x, r • c y) = r • ip (c x, c y) := by
    induction x, y using DirectLimit.induction₂ with
    | _ i x y =>
      change ip (c (e₀ i x), r • c (e₀ i y)) = r • ip (c (e₀ i x), c (e₀ i y))
      rw [← map_smul c r (e₀ i y), ← map_smul (e₀ i) r y, ip_stage, ip_stage,
        CStarModule.inner_smul_right_complex, map_smul]
  have ip_action (a : D) (x y : L) : ip (c x, act (f₀ a, c y)) = f₀ a * ip (c x, c y) := by
    obtain ⟨i, a, x, y, rfl, rfl, rfl⟩ := same_stage a x y
    rw [hf₀, act_stage, ip_stage, ip_stage, CStarModule.inner_op_smul_right, map_mul]
  obtain ⟨smul, hilbert, smul_eq, inner_eq⟩ :=
    hilbert_of_dense hd₀ dc.dense ip act ip_cont act_cont ip_add ip_pos ip_norm
      ip_star ip_complex ip_action
  let g (i : ι) : E i →ₗᵢ[ℂ] F :=
    c.comp { toLinearMap := e₀ i, norm_map' := hLNorm i }
  refine ⟨F, inferInstance, inferInstance, inferInstance, smul, hilbert, g, ?_, ?_,
    fun i a x => (act_stage i a x).symm.trans (smul_eq _ _).symm,
    fun i x y => (inner_eq _ _).trans (ip_stage i x y)⟩
  · intro i j h x
    change c (e₀ j (e i j h x)) = c (e₀ i x)
    exact congrArg c (DirectLimit.Module.of_f (R := ℂ) (f := e))
  · apply dc.dense.mono
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk e x
    exact mem_iUnion.mpr ⟨i, y, rfl⟩
