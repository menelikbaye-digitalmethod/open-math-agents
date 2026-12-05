import OMAStatements.S_mo_353049
import Mathlib.Algebra.Module.TransferInstance

/-
Crux. For every Hausdorff real topological vector space V, every nonempty
compact closed convex subset S of V, every type I and every family
T : I → (V →L[ℝ] V), if for every i, T i maps S into S, and for every i j,
T i and T j commute, then there exists p ∈ S such that ∀ i, T i p = p.
Apply this to translations of the bounded increments of the duality map.
The resulting translation-independent increments give an additive form
whose diagonal inherits the uniform lower and upper quadratic bounds.
-/

open Filter Set
open scoped Topology BigOperators ComplexConjugate

namespace OMA.Mo353049

private theorem commonFixed {V I : Type*} [TopologicalSpace V] [T2Space V]
    [AddCommGroup V] [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {S : Set V} (hc : IsCompact S) (hs : IsClosed S) (hv : Convex ℝ S)
    (hne : S.Nonempty) (T : I → V →L[ℝ] V)
    (hmap : ∀ i, MapsTo (T i) S S) (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ p ∈ S, ∀ i, T i p = p := by
  classical
  have single (R : V →L[ℝ] V) {A : Set V} (ha : IsCompact A) (hav : Convex ℝ A)
      (han : A.Nonempty) (har : MapsTo R A A) : ∃ p ∈ A, R p = p := by
    obtain ⟨x, hx⟩ := han
    let u : ℕ → V := fun n => ((R : V → V)^[n]) x
    have hu : ∀ n, u n ∈ A := fun n => har.iterate n hx
    have hus (n : ℕ) : R (u n) = u (n + 1) := by
      exact (Function.iterate_succ_apply' (R : V → V) n x).symm
    let c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let a : ℕ → V := fun n => c n • ∑ j ∈ Finset.range (n+1), u j
    have ham (n : ℕ) : a n ∈ A := by
      rw [show a n = ∑ j ∈ Finset.range (n+1), c n • u j from Finset.smul_sum]
      apply hav.sum_mem (fun _ _ => by dsimp [c]; positivity) _ (fun j _ => hu j)
      simp [c, Nat.cast_succ, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]
    have hdiff (n : ℕ) : R (a n) - a n = c n • (u (n+1) - x) := by
      simp only [a, map_smul, map_sum, hus, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_sub]
      rfl
    obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (f := atTop (α := ℕ))
    let w : ℕ → V × V := fun n => (a n, u (n+1))
    obtain ⟨p, hp, hlim⟩ := (ha.prod ha).ultrafilter_le_nhds (U.map w)
      (le_principal_iff.mpr (by
        change w ⁻¹' (A ×ˢ A) ∈ (U : Filter ℕ)
        exact Filter.Eventually.of_forall (fun n => ⟨ham n, hu (n+1)⟩)))
    have ha' : Tendsto a (U : Filter ℕ) (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hlim
    have hu' : Tendsto (fun n => u (n+1)) (U : Filter ℕ) (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hlim
    have hc' : Tendsto c (U : Filter ℕ) (𝓝 0) := by
      simpa only [c, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
    have h₁ : Tendsto (fun n => R (a n) - a n) (U : Filter ℕ) (𝓝 (R p.1 - p.1)) :=
      ((R.continuous.tendsto p.1).comp ha').sub ha'
    have h₂ : Tendsto (fun n => R (a n) - a n) (U : Filter ℕ) (𝓝 0) := by
      simpa only [hdiff, zero_smul] using hc'.smul (hu'.sub tendsto_const_nhds (b := x))
    exact ⟨p.1, hp.1, sub_eq_zero.mp (tendsto_nhds_unique h₁ h₂)⟩
  let A : Finset I → Set V := fun s => S ∩ ⋂ i ∈ s, {p | T i p = p}
  have hcA (s : Finset I) : IsClosed (A s) :=
    hs.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (T i).continuous continuous_id)
  have hcompact (s : Finset I) : IsCompact (A s) :=
    hc.of_isClosed_subset (hcA s) inter_subset_left
  have hconvex (s : Finset I) : Convex ℝ (A s) := by
    intro p hp q hq a b ha hb hab
    refine ⟨hv hp.1 hq.1 ha hb hab, ?_⟩
    simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hp hq ⊢
    intro i hi
    rw [map_add, map_smul, map_smul, hp.2 i hi, hq.2 i hi]
  have hnonempty (s : Finset I) : (A s).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simpa [A] using hne
    | @insert i s hi ih =>
      have hinv : MapsTo (T i) (A s) (A s) := by
        intro p hp
        refine ⟨hmap i hp.1, ?_⟩
        simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hp ⊢
        intro j hj
        rw [hcomm j i p, hp.2 j hj]
      obtain ⟨p, hp, he⟩ := single (T i) (hcompact s) (hconvex s) ih hinv
      refine ⟨p, hp.1, ?_⟩
      simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hp ⊢
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact he
      · exact hp.2 j hj
  have hanti : Antitone A := by
    intro s t hst p hp
    refine ⟨hp.1, ?_⟩
    simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hp ⊢
    exact fun i hi => hp.2 i (hst hi)
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
    (fun s t => ⟨s ∪ t, hanti Finset.subset_union_left, hanti Finset.subset_union_right⟩)
    hnonempty hcompact hcA
  refine ⟨p, (mem_iInter.mp hp ∅).1, fun i => ?_⟩
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hp {i}).2 i) (by simp)

private theorem mapsHull {A B V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [AddCommGroup V] [AddCommMonoid W] [Module ℝ V] [Module ℝ W]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (g : A → B → V) (P : V →L[ℝ] W) {K : Set W}
    (hk : IsClosed K) (hv : Convex ℝ K) (h : ∀ a t, P (g a t) ∈ K) :
    MapsTo P (closedConvexHull ℝ (range (fun p : A × B => g p.1 p.2))) K := by
  apply closedConvexHull_min _ (hv.linear_preimage P.toLinearMap) (hk.preimage P.continuous)
  rintro _ ⟨⟨a, t⟩, rfl⟩
  exact h a t

section Form

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem linearize (J : E → E →L[𝕜] 𝕜) {C c : ℝ}
    (hJ : ∀ x y, ‖J x - J y‖ ≤ C * ‖x - y‖)
    (hpos : ∀ z x, c * ‖x‖ ^ 2 ≤ RCLike.re ((J (z + x) - J z) x)) :
    ∃ b : E → E → 𝕜,
      (∀ x x' y, b (x + x') y = b x y + b x' y) ∧
      (∀ x y y', b x (y + y') = b x y + b x y') ∧
      (∀ a x y, b (a • x) y = conj a * b x y) ∧
      (∀ a x y, b x (a • y) = a * b x y) ∧
      (∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) ∧
      (∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re (b x x)) := by
  let V := (E × E × E) → 𝕜
  let ev (x y z : E) : V →L[ℝ] 𝕜 := ContinuousLinearMap.proj (x, y, z)
  let μ (a : 𝕜) := ContinuousLinearMap.mul ℝ 𝕜 a
  let q (a : 𝕜ˣ) : ℝ := ‖(a : 𝕜)‖ ^ 2
  have hq (a : 𝕜ˣ) : 0 < q a :=
    pow_pos (norm_pos_iff.mpr a.ne_zero) 2
  have hqm (a b : 𝕜ˣ) : q (a * b) = q a * q b := by
    simp [q, norm_mul, mul_pow]
  let g (a : 𝕜ˣ) (t : E) : V := fun (x, y, z) =>
    (↑((q a)⁻¹) : 𝕜) * (J (((a : 𝕜) • z + t) + (a : 𝕜) • x) -
      J ((a : 𝕜) • z + t)) ((a : 𝕜) • y)
  let G : Set V := range (fun p : 𝕜ˣ × E => g p.1 p.2)
  let S : Set V := closedConvexHull ℝ G
  have hS : IsClosed S := isClosed_closedConvexHull
  have hvS : Convex ℝ S := convex_closedConvexHull
  have hg (a : 𝕜ˣ) (t : E) : g a t ∈ S :=
    subset_closedConvexHull ⟨(a, t), rfl⟩
  have keepEq (L R : V →L[ℝ] 𝕜) (h : ∀ a t, L (g a t) = R (g a t)) :
      ∀ f ∈ S, L f = R f := by
    intro f hf
    have hmem := mapsHull g (L - R) isClosed_singleton (convex_singleton (0 : 𝕜))
      (fun a t => by simpa [mem_singleton_iff, sub_eq_zero] using h a t) (x := f) hf
    simpa [mem_singleton_iff, sub_eq_zero] using hmem
  have hgb (a : 𝕜ˣ) (t x y z : E) :
      ‖g a t (x,y,z)‖ ≤ C * ‖x‖ * ‖y‖ := by
    let w := (a : 𝕜) • z + t
    have h := ((J (w + (a : 𝕜) • x) - J w).le_opNorm ((a : 𝕜) • y)).trans
      (mul_le_mul_of_nonneg_right (hJ (w + (a : 𝕜) • x) w) (norm_nonneg _))
    change ‖(↑((q a)⁻¹) : 𝕜) * (J (w + (a : 𝕜) • x) - J w) ((a : 𝕜) • y)‖ ≤ _
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hq a))]
    apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hq a).le)).trans_eq
    rw [add_sub_cancel_left, norm_smul, norm_smul]
    dsimp [q]
    have ha : ‖(a : 𝕜)‖ ≠ 0 := norm_ne_zero_iff.mpr a.ne_zero
    field_simp
    <;> ring
  have hbnd (f : V) (hf : f ∈ S) (x y z : E) : ‖f (x,y,z)‖ ≤ C * ‖x‖ * ‖y‖ := by
    have h := mapsHull g (ev x y z) Metric.isClosed_closedBall
      (convex_closedBall (0 : 𝕜) (C * ‖x‖ * ‖y‖))
      (fun a t => Metric.mem_closedBall.mpr (by
        change dist (g a t (x,y,z)) 0 ≤ _
        simpa only [dist_zero_right] using hgb a t x y z))
      (x := f) hf
    change dist (f (x,y,z)) 0 ≤ _ at h
    rwa [dist_zero_right] at h
  have hcompact : IsCompact S := by
    let : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
    apply (isCompact_univ_pi (s := fun p : E × E × E =>
      Metric.closedBall (0 : 𝕜) (C * ‖p.1‖ * ‖p.2.1‖)) (fun _ => isCompact_closedBall _ _))
      |>.of_isClosed_subset hS
    rintro f hf ⟨x,y,z⟩ _
    simpa [Metric.mem_closedBall, dist_zero_right] using hbnd f hf x y z
  let T (s : E) : V →L[ℝ] V := ContinuousLinearMap.pi (fun (x,y,z) => ev x y (z+s))
  let D (a : 𝕜ˣ) : V →L[ℝ] V := ContinuousLinearMap.pi (fun (x,y,z) =>
    (μ (↑((q a)⁻¹) : 𝕜)).comp (ev ((a : 𝕜) • x) ((a : 𝕜) • y) ((a : 𝕜) • z)))
  have hT (s : E) : MapsTo (T s) S S := by
    apply mapsHull g (T s) hS hvS
    intro a t
    convert hg a ((a : 𝕜) • s + t) using 1
    funext ⟨x,y,z⟩
    change g a t (x,y,z+s) = g a ((a : 𝕜) • s+t) (x,y,z)
    simp [g, smul_add, add_assoc]
  have hD (a : 𝕜ˣ) : MapsTo (D a) S S := by
    apply mapsHull g (D a) hS hvS
    intro d t
    convert hg (d * a) t using 1
    funext ⟨x,y,z⟩
    change (↑((q a)⁻¹) : 𝕜) * g d t ((a : 𝕜) • x,(a : 𝕜) • y,(a : 𝕜) • z)
      = g (d * a) t (x,y,z)
    simp only [g, hqm, mul_inv_rev, RCLike.ofReal_mul, Units.val_mul, mul_smul, mul_assoc]
  have hcT (s t : E) : Function.Commute (T s) (T t) := by
    intro f
    funext ⟨x,y,z⟩
    change f (x,y,z+s+t) = f (x,y,z+t+s)
    rw [add_right_comm]
  have hcD (a d : 𝕜ˣ) : Function.Commute (D a) (D d) := by
    intro f
    funext ⟨x,y,z⟩
    change (↑((q a)⁻¹) : 𝕜) * ((↑((q d)⁻¹) : 𝕜) *
      f ((d : 𝕜) • (a : 𝕜) • x, (d : 𝕜) • (a : 𝕜) • y, (d : 𝕜) • (a : 𝕜) • z)) =
      (↑((q d)⁻¹) : 𝕜) * ((↑((q a)⁻¹) : 𝕜) *
      f ((a : 𝕜) • (d : 𝕜) • x, (a : 𝕜) • (d : 𝕜) • y, (a : 𝕜) • (d : 𝕜) • z))
    simp only [← mul_smul]
    rw [mul_comm (d : 𝕜) (a : 𝕜), mul_left_comm]
  let S' : Set V := S ∩ ⋂ s, {f | T s f = f}
  have hS' : IsClosed S' := hS.inter (isClosed_iInter fun s =>
    isClosed_eq (T s).continuous continuous_id)
  have hvS' : Convex ℝ S' := by
    intro f hf k hk a d ha hd had
    refine ⟨hvS hf.1 hk.1 ha hd had, ?_⟩
    simp only [S', mem_inter_iff, mem_iInter, mem_ofPred_eq] at hf hk ⊢
    intro s
    rw [map_add, map_smul, map_smul, hf.2 s, hk.2 s]
  have hnS' : S'.Nonempty := by
    obtain ⟨f, hf, he⟩ := commonFixed hcompact hS hvS ⟨g 1 0, hg 1 0⟩ T hT hcT
    exact ⟨f, hf, mem_iInter.mpr he⟩
  have hmapD (a : 𝕜ˣ) : MapsTo (D a) S' S' := by
    intro f hf
    refine ⟨hD a hf.1, mem_iInter.mpr fun s => ?_⟩
    have he := mem_iInter.mp hf.2 ((a : 𝕜) • s)
    funext ⟨x,y,z⟩
    have he' := congrFun he ((a : 𝕜) • x, (a : 𝕜) • y, (a : 𝕜) • z)
    change f ((a : 𝕜) • x, (a : 𝕜) • y, (a : 𝕜) • z + (a : 𝕜) • s) =
      f ((a : 𝕜) • x, (a : 𝕜) • y, (a : 𝕜) • z) at he'
    change (↑((q a)⁻¹) : 𝕜) * f ((a : 𝕜) • x, (a : 𝕜) • y, (a : 𝕜) • (z+s)) =
      (↑((q a)⁻¹) : 𝕜) * f ((a : 𝕜) • x, (a : 𝕜) • y, (a : 𝕜) • z)
    rw [smul_add, he']
  obtain ⟨f, hf, hfd⟩ := commonFixed (hcompact.of_isClosed_subset hS' inter_subset_left)
    hS' hvS' hnS' D hmapD hcD
  let b : E → E → 𝕜 := fun x y => f (x,y,0)
  have hft (x y z : E) : f (x,y,z) = b x y := by
    have he := congrFun (mem_iInter.mp hf.2 z) (x,y,0)
    change f (x,y,0+z) = b x y at he
    simpa using he
  have hal (x x' y : E) : b (x+x') y = b x y + b x' y := by
    have he := keepEq (ev (x+x') y 0) (ev x y x' + ev x' y 0) (fun a t => by
      change g a t (x+x',y,0) = g a t (x,y,x') + g a t (x',y,0)
      simp only [g, smul_zero, zero_add, smul_add, ContinuousLinearMap.sub_apply]
      rw [show t + ((a : 𝕜) • x + (a : 𝕜) • x') =
        ((a : 𝕜) • x' + t) + (a : 𝕜) • x by abel, add_comm ((a : 𝕜) • x') t]
      ring) f hf.1
    change b (x+x') y = f (x,y,x') + b x' y at he
    rwa [hft] at he
  have har (x y y' : E) : b x (y+y') = b x y + b x y' :=
    keepEq (ev x (y+y') 0) (ev x y 0 + ev x y' 0) (fun a t => by
      change g a t (x,y+y',0) = g a t (x,y,0) + g a t (x,y',0)
      simp [g, smul_add, mul_add]
      ring) f hf.1
  have hsr (a : 𝕜) (x y : E) : b x (a • y) = a * b x y :=
    keepEq (ev x (a • y) 0) ((μ a).comp (ev x y 0)) (fun d t => by
      change g d t (x,a • y,0) = a * g d t (x,y,0)
      simp only [g, ← mul_smul, smul_zero, zero_add]
      rw [mul_comm (d : 𝕜) a, mul_smul, map_smul, smul_eq_mul, mul_left_comm]) f hf.1
  refine ⟨b, hal, har, ?_, hsr, fun x y => hbnd f hf.1 x y 0, ?_⟩
  · intro a x y
    by_cases ha : a = 0
    · have hz := hal 0 0 y
      simp only [zero_add] at hz
      subst a
      simp only [zero_smul, map_zero, zero_mul]
      exact left_eq_add.mp hz
    let d := Units.mk0 a ha
    have he := congrFun (hfd d) (x,y,0)
    change (↑((q d)⁻¹) : 𝕜) * f (a • x, a • y, a • (0 : E)) = b x y at he
    rw [smul_zero] at he
    change (↑((q d)⁻¹) : 𝕜) * b (a • x) (a • y) = b x y at he
    rw [hsr, RCLike.ofReal_inv] at he
    have hqa : (↑(q d) : 𝕜) = a * conj a := by
      change (↑(‖a‖^2) : 𝕜) = _
      rw [RCLike.ofReal_pow, RCLike.mul_conj]
    rw [hqa, mul_inv_rev, mul_assoc (conj a)⁻¹, ← mul_assoc a⁻¹ a,
      inv_mul_cancel₀ ha, one_mul] at he
    exact (inv_mul_eq_iff_eq_mul₀ ((map_ne_zero (starRingEnd 𝕜)).2 ha)).mp he
  · intro x
    have he := mapsHull g ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).comp (ev x x 0)) isClosed_Ici
      (convex_Ici (c * ‖x‖ ^ 2)) (fun a t => by
        change c * ‖x‖ ^ 2 ≤ RCLike.re (g a t (x,x,0))
        simp only [g, smul_zero, zero_add, RCLike.re_ofReal_mul]
        have h := hpos t ((a : 𝕜) • x)
        rw [norm_smul, mul_pow] at h
        apply (le_inv_mul_iff₀ (hq a)).mpr
        calc
          q a * (c * ‖x‖ ^ 2) = c * (‖(a : 𝕜)‖ ^ 2 * ‖x‖ ^ 2) := by dsimp [q]; ring
          _ ≤ _ := h) (x := f) hf.1
    exact he

end Form

section Radial

variable {𝕜 E Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem sphereNorm (x : Metric.sphere (0 : E) 1) : ‖x.val‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using x.property

private noncomputable def direction (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 :=
  ⟨(↑‖x‖ : 𝕜)⁻¹ • x, by
    simp [Metric.mem_sphere, dist_zero_right, norm_smul, RCLike.norm_ofReal,
      Real.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private theorem normScalarNe (x : E) (hx : x ≠ 0) : (↑‖x‖ : 𝕜) ≠ 0 := by
  exact_mod_cast norm_ne_zero_iff.mpr hx

private theorem norm_smul_direction (x : E) (hx : x ≠ 0) :
    (↑‖x‖ : 𝕜) • (direction 𝕜 x hx).val = x := by
  change (↑‖x‖ : 𝕜) • ((↑‖x‖ : 𝕜)⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ (normScalarNe x hx), one_smul]

private noncomputable def radial (𝕜 : Type*) [RCLike 𝕜] {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : Y) 1) (x : E) : Y := by
  classical
  exact if hx : x = 0 then 0 else (↑‖x‖ : 𝕜) • (F (direction 𝕜 x hx)).val

private theorem radial_zero (F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : Y) 1) :
    radial 𝕜 F 0 = 0 := by simp [radial]

private theorem radial_nonzero (F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : Y) 1)
    (x : E) (hx : x ≠ 0) : radial 𝕜 F x = (↑‖x‖ : 𝕜) • (F (direction 𝕜 x hx)).val := by
  simp [radial, hx]

private theorem radial_norm (F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : Y) 1) (x : E) :
    ‖radial 𝕜 F x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, radial_zero]
  · simp [radial_nonzero F x hx, norm_smul, RCLike.norm_ofReal, sphereNorm,
      Real.norm_of_nonneg (norm_nonneg x)]

private theorem radial_direction (F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : Y) 1)
    (x : E) (hx : x ≠ 0) (hFx : radial 𝕜 F x ≠ 0) :
    direction 𝕜 (radial 𝕜 F x) hFx = F (direction 𝕜 x hx) := by
  apply Subtype.ext
  change (↑‖radial 𝕜 F x‖ : 𝕜)⁻¹ • radial 𝕜 F x = _
  rw [radial_norm, radial_nonzero F x hx, smul_smul, inv_mul_cancel₀ (normScalarNe x hx),
    one_smul]

private theorem radial_symm (F : Metric.sphere (0 : E) 1 ≃ Metric.sphere (0 : Y) 1) (x : E) :
    radial 𝕜 F.symm (radial 𝕜 F x) = x := by
  by_cases hx : x = 0
  · simp [hx, radial_zero]
  · have hFx : radial 𝕜 F x ≠ 0 :=
      norm_ne_zero_iff.mp ((radial_norm F x).trans_ne (norm_ne_zero_iff.mpr hx))
    rw [radial_nonzero F.symm _ hFx, radial_norm, radial_direction F x hx hFx,
      F.symm_apply_apply, norm_smul_direction]

private theorem radial_bound (F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : Y) 1)
    {L : NNReal} (hL : LipschitzWith L F) (x y : E) :
    ‖radial 𝕜 F x - radial 𝕜 F y‖ ≤ (1 + 2 * (L : ℝ)) * ‖x-y‖ := by
  have hconst : 1 ≤ 1 + 2 * (L : ℝ) := by
    have := L.prop
    linarith
  by_cases hx : x = 0
  · simp only [hx, radial_zero, zero_sub, norm_neg, radial_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) hconst
  by_cases hy : y = 0
  · simp only [hy, radial_zero, sub_zero, radial_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) hconst
  let u := direction 𝕜 x hx
  let v := direction 𝕜 y hy
  have hd : |‖x‖ - ‖y‖| ≤ ‖x-y‖ := abs_norm_sub_norm_le x y
  have hd' : ‖((↑‖x‖ : 𝕜) - (↑‖y‖ : 𝕜))‖ ≤ ‖x-y‖ := by
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
    exact hd
  have hs : ‖((↑‖x‖ : 𝕜) • (u.val - v.val))‖ ≤ 2 * ‖x-y‖ := by
    rw [smul_sub, norm_smul_direction (𝕜 := 𝕜) x hx]
    calc
      ‖x - (↑‖x‖ : 𝕜) • v.val‖ =
          ‖(x-y) + ((↑‖y‖ : 𝕜) - (↑‖x‖ : 𝕜)) • v.val‖ := by
        congr 1
        rw [sub_smul, norm_smul_direction (𝕜 := 𝕜) y hy]
        abel
      _ ≤ ‖x-y‖ + ‖((↑‖y‖ : 𝕜) - (↑‖x‖ : 𝕜)) • v.val‖ := norm_add_le _ _
      _ ≤ 2 * ‖x-y‖ := by
        rw [norm_smul, sphereNorm, mul_one, norm_sub_rev (↑‖y‖ : 𝕜) (↑‖x‖ : 𝕜)]
        linarith
  have h := (lipschitzWith_iff_dist_le_mul.mp hL) u v
  change dist (F u).val (F v).val ≤ (L : ℝ) * dist u.val v.val at h
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [radial_nonzero F x hx, radial_nonzero F y hy]
  change ‖(↑‖x‖ : 𝕜) • (F u).val - (↑‖y‖ : 𝕜) • (F v).val‖ ≤ _
  rw [show (↑‖x‖ : 𝕜) • (F u).val - (↑‖y‖ : 𝕜) • (F v).val =
      (↑‖x‖ : 𝕜) • ((F u).val - (F v).val) +
        ((↑‖x‖ : 𝕜) - (↑‖y‖ : 𝕜)) • (F v).val by
      rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, sphereNorm, mul_one]
  have hm : ‖(↑‖x‖ : 𝕜)‖ * ‖(F u).val - (F v).val‖ ≤
      (L : ℝ) * ‖(↑‖x‖ : 𝕜) • (u.val - v.val)‖ := by
    rw [norm_smul, mul_left_comm (L : ℝ)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  calc
    _ ≤ (L : ℝ) * ‖(↑‖x‖ : 𝕜) • (u.val - v.val)‖ + ‖x-y‖ := add_le_add hm hd'
    _ ≤ (L : ℝ) * (2 * ‖x-y‖) + ‖x-y‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hs L.prop) le_rfl
    _ = _ := by ring

end Radial

section Monotonicity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem strongMono (J : E → E →L[𝕜] 𝕜) (K : (E →L[𝕜] 𝕜) → E)
    (hJn : ∀ x, ‖J x‖ = ‖x‖)
    (hJa : ∀ x, J x x = (↑‖x‖ : 𝕜)^2)
    (hKn : ∀ f, ‖K f‖ = ‖f‖)
    (hKa : ∀ f : E →L[𝕜] 𝕜, f (K f) = (↑‖f‖ : 𝕜)^2)
    (hKJ : ∀ x, K (J x) = x)
    (D : ℝ) (hD : 0 < D) (hK : ∀ f g, ‖K f - K g‖ ≤ D * ‖f-g‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ x d, c * ‖d‖ ^ 2 ≤ RCLike.re ((J (x+d) - J x) d) := by
  let φ (x : E) : ℝ := ‖x‖^2 / 2
  let ψ (f : E →L[𝕜] 𝕜) : ℝ := ‖f‖^2 / 2
  have young (f : E →L[𝕜] 𝕜) (x : E) : RCLike.re (f x) ≤ φ x + ψ f := by
    have h := (RCLike.re_le_norm (f x)).trans (f.le_opNorm x)
    dsimp [φ, ψ]
    nlinarith [sq_nonneg (‖f‖ - ‖x‖)]
  have hKa' (f : E →L[𝕜] 𝕜) : RCLike.re (f (K f)) = ‖f‖^2 := by
    rw [hKa, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hJa' (x : E) : RCLike.re (J x x) = ‖x‖^2 := by
    rw [hJa, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have upper (x : E) (f : E →L[𝕜] 𝕜) :
      ψ f ≤ ψ (J x) + RCLike.re ((f-J x) x) + D * ‖f-J x‖^2 := by
    have h₁ : ψ f ≤ ψ (J x) + RCLike.re ((f-J x) (K f)) := by
      have h := young (J x) (K f)
      simp only [φ, ψ, hKn] at h
      simp only [sub_apply, map_sub, hKa', ψ]
      linarith
    have h₂ := (RCLike.re_le_norm ((f-J x) (K f - x))).trans
      (((f-J x).le_opNorm (K f - x)).trans
        (mul_le_mul_of_nonneg_left (by simpa only [hKJ] using hK f (J x)) (norm_nonneg _)))
    simp only [map_sub] at h₂
    nlinarith
  let t : ℝ := (2*D)⁻¹
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have htD : D * t = 1/2 := by
    dsimp [t]
    field_simp
  have lower (x d : E) :
      φ x + RCLike.re (J x d) + (t/2) * ‖d‖^2 ≤ φ (x+d) := by
    let f := J x + (↑t : 𝕜) • J d
    have hf : f - J x = (↑t : 𝕜) • J d := add_sub_cancel_left _ _
    have hn : ‖f - J x‖ = t * ‖d‖ := by
      rw [hf, norm_smul, hJn, RCLike.norm_ofReal, abs_of_pos ht]
    have h₁ := upper x f
    rw [hn] at h₁
    have h₂ := young f (x+d)
    rw [map_add] at h₂
    have hfx : RCLike.re (f x) - RCLike.re ((f-J x) x) = ‖x‖^2 := by
      simp [ContinuousLinearMap.sub_apply, hJa']
    have hfd : RCLike.re (f d) = RCLike.re (J x d) + t * ‖d‖^2 := by
      simp [f, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        RCLike.re_ofReal_mul, hJa']
    have hc : D * (t * ‖d‖)^2 = (t/2) * ‖d‖^2 := by
      calc
        _ = (D*t) * t * ‖d‖^2 := by ring
        _ = _ := by rw [htD]; ring
    rw [hc] at h₁
    simp only [ψ, hJn] at h₁
    simp only [map_add, hfd, φ, ψ] at h₂
    dsimp [φ]
    linarith
  refine ⟨t, ht, ?_⟩
  intro x d
  have h₁ := lower x d
  have h₂ := lower (x+d) (-d)
  rw [add_neg_cancel_right, norm_neg, map_neg, map_neg] at h₂
  simp only [ContinuousLinearMap.sub_apply, map_sub]
  linarith

end Monotonicity

section Hilbert

universe u v

variable {𝕜 : Type v} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E]

private structure HilbertCopy (E : Type u) where
  down : E

private def copyEquiv : HilbertCopy E ≃ E where
  toFun := HilbertCopy.down
  invFun := HilbertCopy.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

private theorem fromMonotone (J : E → E →L[𝕜] 𝕜) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ C * ‖x-y‖)
    (hpos : ∀ x d, c * ‖d‖ ^ 2 ≤ RCLike.re ((J (x+d) - J x) d)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H), Nonempty (E ≃L[𝕜] H) := by
  obtain ⟨b, hal, har, hsl, hsr, hbnd, hpos⟩ := linearize J hJ hpos
  let B (x y : E) : 𝕜 := (↑((1 : ℝ)/2) : 𝕜) * (b x y + conj (b y x))
  have hdiag (x : E) : RCLike.re (B x x) = RCLike.re (b x x) := by
    simp only [B, RCLike.re_ofReal_mul, map_add, RCLike.conj_re]
    ring
  letI : AddCommGroup (HilbertCopy E) := copyEquiv.addCommGroup
  letI : Module 𝕜 (HilbertCopy E) := copyEquiv.module 𝕜
  let core : InnerProductSpace.Core 𝕜 (HilbertCopy E) :=
    { inner := fun x y => B x.down y.down
      conj_inner_symm := fun x y => by
        change conj (B y.down x.down) = B x.down y.down
        simp [B, add_comm]
      re_inner_nonneg := fun x => by
        change 0 ≤ RCLike.re (B x.down x.down)
        rw [hdiag]
        exact (by positivity : 0 ≤ c * ‖x.down‖^2).trans (hpos x.down)
      add_left := fun x y z => by
        change B (x.down + y.down) z.down = B x.down z.down + B y.down z.down
        simp only [B, hal, har, map_add]
        ring
      smul_left := fun x y a => by
        change B (a • x.down) y.down = conj a * B x.down y.down
        simp only [B, hsl, hsr, map_mul]
        ring
      definite := fun x hx => by
        apply copyEquiv.injective
        change x.down = 0
        apply norm_eq_zero.mp
        by_contra hn
        have h := hpos x.down
        rw [← hdiag, show B x.down x.down = 0 from hx, map_zero] at h
        exact (not_lt_of_ge h) (mul_pos hc (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) _)) }
  letI : NormedAddCommGroup (HilbertCopy E) := core.toNormedAddCommGroup
  letI : InnerProductSpace 𝕜 (HilbertCopy E) :=
    { inner := core.inner
      toNormedSpace :=
        { toModule := inferInstance
          norm_smul_le := fun a x => le_of_eq (core.toNormedSpaceCore.norm_smul a x) }
      norm_sq_eq_re_inner := fun x => Real.sq_sqrt (core.re_inner_nonneg x)
      conj_inner_symm := core.conj_inner_symm
      add_left := core.add_left
      smul_left := core.smul_left }
  have hn (x : HilbertCopy E) : ‖x‖ = √(RCLike.re (b x.down x.down)) := by
    change √(RCLike.re (B x.down x.down)) = _
    rw [hdiag]
  have hu (x : E) : ‖(HilbertCopy.mk x : HilbertCopy E)‖ ≤ √C * ‖x‖ := by
    rw [hn]
    change √(RCLike.re (b x x)) ≤ _
    calc
      √(RCLike.re (b x x)) ≤ √(C * ‖x‖^2) :=
        Real.sqrt_le_sqrt ((RCLike.re_le_norm _).trans ((hbnd x x).trans_eq (by ring)))
      _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg x)]
  have hd (x : HilbertCopy E) : ‖x.down‖ ≤ (√c)⁻¹ * ‖x‖ := by
    apply (le_inv_mul_iff₀ (Real.sqrt_pos.2 hc)).mpr
    rw [hn]
    calc
      √c * ‖x.down‖ = √(c * ‖x.down‖^2) := by
        rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ _ := Real.sqrt_le_sqrt (hpos x.down)
  let e₀ : E ≃ₗ[𝕜] HilbertCopy E := (copyEquiv.linearEquiv 𝕜).symm
  let e₁ := e₀.toLinearMap.mkContinuous _ hu
  let e₂ := e₀.symm.toLinearMap.mkContinuous _ hd
  let e : E ≃L[𝕜] HilbertCopy E :=
    { e₀ with continuous_toFun := e₁.continuous, continuous_invFun := e₂.continuous }
  let eu : E ≃ᵤ HilbertCopy E :=
    { e₀.toEquiv with
      uniformContinuous_toFun := e₁.uniformContinuous
      uniformContinuous_invFun := e₂.uniformContinuous }
  exact ⟨HilbertCopy E, inferInstance, inferInstance, eu.completeSpace_iff.mp inferInstance, ⟨e⟩⟩

private theorem solve (F : Metric.sphere (0 : E →L[𝕜] 𝕜) 1 ≃ Metric.sphere (0 : E) 1)
    (hF : ∀ f : Metric.sphere (0 : E →L[𝕜] 𝕜) 1, f.val (F f).val = 1) {L M : NNReal}
    (hL : LipschitzWith L F) (hM : LipschitzWith M F.symm) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H), Nonempty (E ≃L[𝕜] H) := by
  let J := radial 𝕜 F.symm
  let K := radial 𝕜 F
  have hJa (x : E) : J x x = (↑‖x‖ : 𝕜)^2 := by
    by_cases hx : x = 0
    · simp [J, hx, radial_zero]
    let p := direction 𝕜 x hx
    let f := F.symm p
    have hp : f.val p.val = 1 := by simpa [f] using hF f
    change radial 𝕜 F.symm x x = _
    rw [radial_nonzero F.symm x hx]
    change ((↑‖x‖ : 𝕜) • f.val) x = _
    calc
      _ = ((↑‖x‖ : 𝕜) • f.val) ((↑‖x‖ : 𝕜) • p.val) :=
        congrArg _ (norm_smul_direction (𝕜 := 𝕜) x hx).symm
      _ = _ := by simp [smul_eq_mul, hp, pow_two]
  have hKa (f : E →L[𝕜] 𝕜) : f (K f) = (↑‖f‖ : 𝕜)^2 := by
    by_cases hf : f = 0
    · simp [hf]
    let p := direction 𝕜 f hf
    have hp : p.val (F p).val = 1 := hF p
    change f (radial 𝕜 F f) = _
    rw [radial_nonzero F f hf]
    change f ((↑‖f‖ : 𝕜) • (F p).val) = _
    calc
      _ = ((↑‖f‖ : 𝕜) • p.val) ((↑‖f‖ : 𝕜) • (F p).val) :=
        congrArg (fun g : E →L[𝕜] 𝕜 => g ((↑‖f‖ : 𝕜) • (F p).val))
          (norm_smul_direction (𝕜 := 𝕜) f hf).symm
      _ = _ := by rw [smul_apply, map_smul, hp, smul_eq_mul, smul_eq_mul, mul_one, pow_two]
  have hD : 0 < 1 + 2 * (L : ℝ) := by positivity
  obtain ⟨c, hc, hp⟩ := strongMono J K (radial_norm F.symm) hJa (radial_norm F) hKa
    (radial_symm F.symm) _ hD (radial_bound F hL)
  exact fromMonotone J (C := 1 + 2 * (M : ℝ)) (by positivity) hc (radial_bound F.symm hM) hp

end Hilbert

end OMA.Mo353049

theorem OMA.solution : type_of% @OMA.S_mo_353049.main := by
  intro 𝕜 _ E _ _ _ h
  obtain ⟨F, hF, ⟨L, hL⟩, ⟨M, hM⟩⟩ := h
  exact OMA.Mo353049.solve F hF hL hM
