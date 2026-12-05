import OMAStatements.S_mo_500326

/-!
Adapted from MJ Kang's merged global-sheet proof (Git blob ffaa573c7ce4b38dfe940453d48ab2313864fb58).
Credit for this revision: @syominnikita.
This version derives convergence at zero for any bounded root germ before constructing its sheet.
The same compactness argument then supplies both the left endpoint and the disk bound.
At the right endpoint, convergence to the set of cluster points excludes an intermediate
distance before applying the intermediate value theorem.
-/

noncomputable section

namespace AlgebraicSheet

open OMA.S_mo_500326 Filter Set Polynomial Metric Topology
open scoped Topology Polynomial

def ratio (e : ℕ) (P : ℂ[X]) (u : ℂ) := u^e/P.eval u

def good (e : ℕ) (P : ℂ[X]) : Set ℂ := {u | ‖u‖ < 1 ∧ P.eval u ≠ 0 ∧ ‖ratio e P u‖ < 1}

def base : Set ℂ := ball 0 1
def closedDisk : Set ℂ := closedBall 0 1

lemma eval_bound {P : ℝ[X]} (hn : ∀ i, 0 ≤ P.coeff i) (hs : P.eval 1 ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(coefficients P).eval u‖ ≤ 1 := by
  rw [eval_eq_sum_range' (n := P.natDegree+1) (by simpa [coefficients] using Nat.lt_succ_self P.natDegree)]
  apply (norm_sum_le ..).trans
  rw [eval_eq_sum_range] at hs
  apply le_trans _ hs
  apply Finset.sum_le_sum
  intro i hi
  simp [coefficients,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (hn i)]
  exact mul_le_of_le_one_right (hn i) (pow_le_one₀ (norm_nonneg _) hu)

lemma eval_ne {e : ℕ} {P : ℂ[X]} (hP : P.eval 0 ≠ 0) {z u : ℂ} (eq : Equation e P z u) :
    P.eval u ≠ 0 := by
  intro h
  have hu : u^e = 0 := by simpa [Equation,h] using eq
  have := eq_zero_of_pow_eq_zero hu
  exact hP (this ▸ h)

lemma ratio_root {e : ℕ} {P : ℂ[X]} (hP : P.eval 0 ≠ 0) {z u : ℂ}
    (eqn : Equation e P z u) : ratio e P u = z := (div_eq_iff (eval_ne hP eqn)).mpr eqn

lemma unit_lt {e : ℕ} {P : ℂ[X]} (bd : ∀ u, ‖u‖ ≤ 1 → ‖P.eval u‖ ≤ 1)
    {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ ≤ 1) (h : Equation e P z u) : ‖u‖ < 1 := by
  apply lt_of_le_of_ne hu
  intro he
  have hh := congrArg norm h
  rw [norm_pow,norm_mul,he,one_pow] at hh
  nlinarith [mul_le_mul_of_nonneg_left (bd u hu) (norm_nonneg z)]

lemma good_open (e : ℕ) (P : ℂ[X]) : IsOpen (good e P) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hp,hr⟩
  have hc : ContinuousAt (ratio e P) x :=
    (continuousAt_id.pow _).div P.continuous.continuousAt hp
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx,
    P.continuous.continuousAt.eventually_ne hp,hc.norm.eventually_lt_const hr] with y hy hpy hry
  exact ⟨hy,hpy,hry⟩

def project {e : ℕ} {P : ℂ[X]} (u : good e P) : base :=
  ⟨ratio e P u,by simpa [base,mem_ball_zero_iff] using u.2.2.2⟩

lemma project_cont (e : ℕ) (P : ℂ[X]) : Continuous (@project e P) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.pow _).div (P.continuous.comp continuous_subtype_val) (fun x => x.2.2.1)

lemma graph_closed {e : ℕ} {P : ℂ[X]} (hP : P.eval 0 ≠ 0) (bd : ∀ u, ‖u‖ ≤ 1 → ‖P.eval u‖ ≤ 1) :
    IsClosedMap (@project e P) := by
  let G : good e P → base × closedDisk := fun u => (project u,⟨u,by
    simpa [closedDisk,mem_closedBall_zero_iff] using u.2.1.le⟩)
  have hG : Continuous G := (project_cont e P).prodMk (continuous_subtype_val.subtype_mk _)
  have hEmbedding : IsEmbedding G := .of_comp hG
    (continuous_subtype_val.comp continuous_snd : Continuous (fun w : base × closedDisk => (w.2:ℂ)))
    (IsEmbedding.subtypeVal : IsEmbedding ((↑) : good e P → ℂ))
  have hrange : range G = {w : base × closedDisk | (w.2:ℂ)^e = (w.1:ℂ)*P.eval (w.2:ℂ)} := by
    ext w
    constructor
    · rintro ⟨u,rfl⟩
      exact (div_mul_cancel₀ _ u.2.2.1).symm
    · intro h
      have hz : ‖(w.1:ℂ)‖ < 1 := mem_ball_zero_iff.mp w.1.2
      have hu : ‖(w.2:ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2.2
      have hEq : Equation e P w.1 w.2 := h
      have hn := eval_ne hP hEq
      have hr : ratio e P w.2 = w.1 := (div_eq_iff hn).mpr h
      refine ⟨⟨w.2,unit_lt bd hz hu hEq,hn,hr ▸ hz⟩,?_⟩
      exact Prod.ext (Subtype.ext hr) rfl
  have ce : IsClosedEmbedding G := ⟨hEmbedding,hrange ▸ isClosed_eq
    ((continuous_subtype_val.comp continuous_snd).pow e)
    ((continuous_subtype_val.comp continuous_fst).mul (P.continuous.comp (continuous_subtype_val.comp continuous_snd)))⟩
  letI : CompactSpace closedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  exact isClosedMap_fst_of_compactSpace.comp ce.isClosedMap

lemma finite_roots {e : ℕ} (he : 0 < e) {P : ℂ[X]} (hP : P.eval 0 ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    {u | Equation e P z u}.Finite := by
  let Q : ℂ[X] := X^e-C z*P
  have hQ : Q ≠ 0 := by
    intro h
    have ev := congrArg (eval 0) h
    simpa [Q,zero_pow he.ne',hz,hP] using ev
  apply (finite_setOfPred_isRoot hQ).subset
  intro u hu
  change Q.eval u = 0
  simpa [Q,sub_eq_zero,Equation] using hu

lemma ordinary {e : ℕ} {P : ℂ[X]} {u z : ℂ}
    (hp : P.eval u ≠ 0) (eqn : Equation e P z u) (hreg : (e:ℂ)*u^(e-1)-z*P.derivative.eval u ≠ 0) :
    AnalyticAt ℂ (ratio e P) u ∧ deriv (ratio e P) u ≠ 0 := by
  refine ⟨(analyticAt_id.pow _).div ((AnalyticOnNhd.eval_polynomial P) u (mem_univ _)) hp,?_⟩
  have hd := ((hasDerivAt_pow e u).div (P.hasDerivAt u) hp).deriv
  change deriv (fun x : ℂ => x^e/P.eval x) u ≠ 0
  simp only [Pi.div_def] at hd
  rw [hd]
  apply div_ne_zero _ (pow_ne_zero _ hp)
  change u^e = z*P.eval u at eqn
  rw [eqn]
  convert mul_ne_zero hreg hp using 1 <;> ring

abbrev Time := Ioo (0:ℝ) 1

def param (t : Time) : base := ⟨(t.val:ℂ),by
  simpa [base,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos t.2.1] using t.2.2⟩

lemma cov {e : ℕ} {P : ℂ[X]} (he : 0 < e) (hP : P.eval 0 ≠ 0)
    (bd : ∀ u, ‖u‖ ≤ 1 → ‖P.eval u‖ ≤ 1) (reg : RegularRoots e P) :
    IsCoveringMapOn (@project e P) (range param) := by
  apply (graph_closed hP bd).isCoveringMapOn_of_isLocalHomeomorphOn
  · rintro _ ⟨t,rfl⟩
    have fin := finite_roots he hP (show (t.val:ℂ) ≠ 0 by exact_mod_cast t.2.1.ne')
    apply (fin.preimage (f := fun u : good e P => (u:ℂ)) Subtype.val_injective.injOn).subset
    intro u hu
    have h : project u = param t := hu
    exact (div_eq_iff u.2.2.1).mp (congrArg Subtype.val h)
  · let s := (@project e P) ⁻¹' range param
    have hl : IsLocalHomeomorphOn (ratio e P) (Subtype.val '' s) := by
      rintro _ ⟨u,hu,rfl⟩
      obtain ⟨t,ht⟩ := hu
      have eqz : ratio e P u = (t.val:ℂ) := congrArg Subtype.val ht.symm
      have eqn := (div_eq_iff u.2.2.1).mp eqz
      obtain ⟨ha,hd⟩ := ordinary u.2.2.1 eqn (reg t t.2 u u.2.1 eqn)
      have hf := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
      exact ⟨hf.toOpenPartialHomeomorph _,hf.mem_toOpenPartialHomeomorph_source,rfl⟩
    have cs := hl.comp ((good_open e P).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (s := s))
      (fun u hu => ⟨u,hu,rfl⟩)
    exact IsLocalHomeomorphOn.of_comp_left (g := ((↑) : base → ℂ)) cs
      (isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
      (fun _ _ => (project_cont _ _).continuousAt)

lemma cluster_eq {l : Filter ℝ} {c : ℂ} {e : ℕ} {P : ℂ[X]} {b : ℝ → ℂ}
    {z : ℝ → ℂ} (hz : Tendsto z l (𝓝 c)) (eqn : ∀ᶠ t in l, Equation e P (z t) (b t))
    {w : ℂ} (hw : MapClusterPt w l b) : Equation e P c w := by
  let L := comap b (𝓝 w) ⊓ l
  letI : NeBot L := neBot_inf_comap_iff_map'.mpr hw
  have bb : Tendsto b L (𝓝 w) := tendsto_iff_comap.mpr inf_le_left
  have zz := hz.mono_left (show L ≤ l from inf_le_right)
  have lhs := bb.pow e
  have rhs := zz.mul (P.continuous.continuousAt.tendsto.comp bb)
  exact tendsto_nhds_unique_of_eventuallyEq lhs rhs ((show L ≤ l from inf_le_right) eqn)

lemma bounded_germ_limit {e : ℕ} {P : ℂ[X]} {f : ℝ → ℂ}
    (bounded : ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f t‖ ≤ M)
    (roots : ∀ᶠ t : ℝ in 𝓝[>] 0, Equation e P t (f t)) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨M,hM⟩ := bounded
  apply (isCompact_closedBall (0:ℂ) M).tendsto_nhds_of_unique_mapClusterPt
    (hM.mono fun _ h => mem_closedBall_zero_iff.mpr h)
  intro w _ hw
  have eqn := cluster_eq (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)) roots hw
  exact eq_zero_of_pow_eq_zero (by simpa [Equation] using eqn : w^e = 0)

lemma endpoint_limit {b : ℝ → ℂ} {s : Set ℂ} (fin : s.Finite)
    (cont : ContinuousOn b (Ioo (0:ℝ) 1))
    (bounded : ∀ᶠ t in 𝓝[<] (1:ℝ), b t ∈ closedDisk)
    (roots : ∀ w, MapClusterPt w (𝓝[<] (1:ℝ)) b → w ∈ s) :
    ∃ w, Tendsto b (𝓝[<] (1:ℝ)) (𝓝 w) := by
  have K : IsCompact closedDisk := isCompact_closedBall _ _
  obtain ⟨x, _, hx⟩ := K.exists_mapClusterPt_of_frequently bounded.frequently
  refine ⟨x, K.tendsto_nhds_of_unique_mapClusterPt bounded fun y _ hy => ?_⟩
  by_contra ne
  let d := fun u : ℂ => dist u x
  have D : Continuous d := continuous_id.dist continuous_const
  obtain ⟨r, hr, h⟩ := ((Ioo_infinite (dist_pos.mpr ne)).sdiff (fin.image d)).nonempty
  have T := K.tendsto_nhdsSet_of_mapClusterPt bounded fun w _ hw => roots w hw
  have avoid : ∀ᶠ t in 𝓝[<] (1:ℝ), d (b t) ≠ r :=
    T ((isOpen_ne_fun D continuous_const).mem_nhdsSet.mpr fun w hw he => h ⟨w, hw, he⟩)
  obtain ⟨a, ha, H⟩ := (nhdsLT_basis (1:ℝ)).mem_iff.mp (avoid.and (Ioo_mem_nhdsLT zero_lt_one))
  have I := (nhdsLT_basis (1:ℝ)).mem_of_mem ha
  obtain ⟨t, ht, h₁⟩ := ((hx.frequently (D.continuousAt.eventually_lt_const (by simpa [d] using hr.1))).and_eventually I).exists
  obtain ⟨u, hu, h₂⟩ := ((hy.frequently (D.continuousAt.eventually_const_lt hr.2)).and_eventually I).exists
  obtain ⟨v,hv,eq⟩ := isPreconnected_Ioo.intermediate_value h₁ h₂
    (D.comp_continuousOn (cont.mono fun _ hw => (H hw).2)) ⟨ht.le,hu.le⟩
  exact (H hv).1 eq

lemma local_sheet {e : ℕ} {P : ℂ[X]} {t : ℝ} {b : ℝ → ℂ}
    (ct : ContinuousAt b t) (hp : P.eval (b t) ≠ 0)
    (rt : ∀ᶠ (r : ℝ) in 𝓝 t, Equation e P (r:ℂ) (b r))
    (hr : (e:ℂ)*(b t)^(e-1)-(t:ℂ)*P.derivative.eval (b t) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (t:ℂ) ∧ (∀ᶠ z in 𝓝 (t:ℂ), Equation e P z (g z)) ∧
      ∀ᶠ r in 𝓝 t, b r = g (r:ℂ) := by
  have eqn := rt.self_of_nhds
  obtain ⟨ha,hd⟩ := ordinary hp eqn hr
  have ht : ratio e P (b t) = (t:ℂ) := (div_eq_iff hp).mpr eqn
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hg := ha.analyticAt_localInverse hd
  have app : g (t:ℂ) = b t := ht ▸ HasStrictFDerivAt.localInverse_apply_image ..
  rw [ht] at hg
  refine ⟨g,hg,?_,?_⟩
  · have H : ∀ᶠ z in 𝓝 (t:ℂ), ratio e P (g z) = z := ht ▸ ha.hasStrictDerivAt.eventually_right_inverse hd
    have pn : P.eval (g (t:ℂ)) ≠ 0 := app ▸ hp
    filter_upwards [H,(P.continuous.continuousAt.comp hg.continuousAt).eventually_ne pn] with z hz hP
    exact (div_eq_iff hP).mp hz
  · have H : ∀ᶠ w in 𝓝 (b t), g (ratio e P w) = w := ha.hasStrictDerivAt.eventually_left_inverse hd
    filter_upwards [ct.tendsto H,rt,(P.continuous.continuousAt.comp ct).eventually_ne hp] with r h1 h2 h3
    change g (ratio e P (b r)) = b r at h1
    rwa [show ratio e P (b r) = (r:ℂ) from (div_eq_iff h3).mpr h2,eq_comm] at h1

lemma seed {e : ℕ} {P : ℂ[X]} (hP : P.eval 0 ≠ 0)
    (bd : ∀ u, ‖u‖ ≤ 1 → ‖P.eval u‖ ≤ 1) (reg : RegularRoots e P)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) (eqn : Equation e P t u) :
    ∃ b, b t = u ∧ Sheet e P b := by
  have ht' : ‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1] using ht.2
  have he : 0 < e := by
    by_contra! he
    have hh := congrArg norm eqn
    rw [Nat.eq_zero_of_le_zero he,pow_zero,norm_one,norm_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left (bd u hu.le) (norm_nonneg (t:ℂ))]
  have pn := eval_ne hP eqn
  have rr := ratio_root hP eqn
  let t0 : Time := ⟨t,ht⟩
  let u0 : good e P := ⟨u,hu,pn,rr ▸ ht'⟩
  letI : ContractibleSpace Time := (convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t,ht⟩
  letI : LocallyPathConnectedSpace Time := isOpen_Ioo.locallyPathConnectedSpace
  let f : C(Time,base) := ⟨param,(Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F,hF,_⟩ := (cov he hP bd reg).existsUnique_continuousMap_lifts f (a₀ := t0) (e₀ := u0)
    (Subtype.ext rr) (fun a => ⟨a,rfl⟩)
  let b := fun r : ℝ => if h : r ∈ Ioo (0:ℝ) 1 then ((F ⟨r,h⟩ : good e P):ℂ) else 0
  have val (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : b r = (F ⟨r,hr⟩:ℂ) := dif_pos hr
  have bc : ContinuousOn b (Ioo (0:ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert continuous_subtype_val.comp F.continuous using 1
    funext a
    exact val a a.2
  have rt (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : Equation e P r (b r) := by
    rw [val r hr]
    exact (div_eq_iff (F ⟨r,hr⟩).2.2.1).mp (congrArg Subtype.val (congr_fun hF.2 ⟨r,hr⟩))
  have inside (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : ‖b r‖ < 1 := val r hr ▸ (F ⟨r,hr⟩).2.1
  have disk (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : b r ∈ closedDisk := mem_closedBall_zero_iff.mpr (inside r hr).le
  refine ⟨b,(val t ht).trans (congrArg Subtype.val hF.1),?_,?_,?_⟩
  · intro r hr
    refine ⟨inside r hr,rt r hr,local_sheet ((bc r hr).continuousAt (Ioo_mem_nhds hr.1 hr.2))
      (eval_ne hP (rt r hr)) ?_ (reg r hr _ (inside r hr) (rt r hr))⟩
    exact (show ∀ᶠ z in 𝓝 r, z ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hr.1 hr.2).mono (fun z hz => rt z hz)
  · have I0 : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    exact bounded_germ_limit ⟨1,I0.mono fun z hz => (inside z hz).le⟩ (I0.mono rt)
  · have I1 : ∀ᶠ z in 𝓝[<] (1:ℝ), z ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    apply endpoint_limit (finite_roots he hP (z := 1) one_ne_zero) bc (I1.mono disk)
    intro w hw
    simpa using cluster_eq (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)) (I1.mono rt) hw

lemma necessary {e : ℕ} {P : ℂ[X]} (hP : P.eval 0 ≠ 0)
    (all : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u, ‖u‖ < 1 → Equation e P t u → ∃ b, b t = u ∧ Sheet e P b) :
    RegularRoots e P := by
  intro t ht u hu eqn crit
  obtain ⟨b,rfl,hb⟩ := all t ht u hu eqn
  obtain ⟨_,_,g,hg,E,B⟩ := hb.1 t ht
  have at0 := B.self_of_nhds
  let k := deriv g (t:ℂ)
  have dg : HasDerivAt g k (t:ℂ) := hg.differentiableAt.hasDerivAt
  have rhs := (hasDerivAt_id (t:ℂ)).mul ((P.hasDerivAt _).comp _ dg)
  have lhs := dg.pow e
  have L : HasDerivAt (fun z : ℂ => z*P.eval (g z)) ((e:ℂ)*g t^(e-1)*k) (t:ℂ) :=
    lhs.congr_of_eventuallyEq (E.mono fun _ h => h.symm)
  have h := L.unique rhs
  change (e:ℂ)*g t^(e-1)*k = 1*P.eval (g t)+(t:ℂ)*(P.derivative.eval (g t)*k) at h
  rw [← at0] at h
  apply eval_ne hP eqn
  linear_combination k * crit - h

lemma germ {e : ℕ} {P : ℂ[X]} (hP : P.eval 0 ≠ 0)
    (bd : ∀ u, ‖u‖ ≤ 1 → ‖P.eval u‖ ≤ 1) (reg : RegularRoots e P)
    {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℂ} (cf : ContinuousOn f (Ioo 0 δ))
    (ef : ∀ t ∈ Ioo 0 δ, Equation e P t (f t))
    (bounded : ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f t‖ ≤ M) :
    ∃ b, Sheet e P b ∧ f =ᶠ[𝓝[>] (0:ℝ)] b := by
  have Iδ : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  have lim := bounded_germ_limit bounded (Iδ.mono ef)
  have inside := lim.norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1)
  obtain ⟨a,ha,H⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp
    (inside.and (Iδ.and (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))))
  let T := Ioo (0:ℝ) a
  have hT (r : T) := H r.2
  let s : T := ⟨a/2,by constructor <;> linarith⟩
  obtain ⟨b,hseed,hb⟩ := seed hP bd reg (hT s).2.2 (hT s).1 (ef s (hT s).2.1)
  have A : Continuous (fun r : T => f r) := continuousOn_iff_continuous_domRestrict.mp (cf.mono (fun _ hr => (H hr).2.1))
  have bc : ContinuousOn b (Ioo (0:ℝ) 1) := by
    intro r hr
    obtain ⟨_,_,g,hg,_,agree⟩ := hb.1 r hr
    exact ((hg.continuousAt.comp Complex.continuous_ofReal.continuousAt).congr_of_eventuallyEq agree).continuousWithinAt
  have B : Continuous (fun r : T => b r) := continuousOn_iff_continuous_domRestrict.mp (bc.mono (fun _ hr => (H hr).2.2))
  let S : Set T := {r | f r = b r}
  have openS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    change f r = b r at hr
    have eqn := ef r (hT r).2.1
    obtain ⟨an,dr⟩ := ordinary (eval_ne hP eqn) eqn (reg r (hT r).2.2 _ (hT r).1 eqn)
    let inv := an.hasStrictDerivAt.localInverse _ _ _ dr
    have iv : ∀ᶠ w in 𝓝 (f r), inv (ratio e P w) = w := an.hasStrictDerivAt.eventually_left_inverse dr
    filter_upwards [A.continuousAt.tendsto iv,B.continuousAt.tendsto (hr ▸ iv)] with q h₁ h₂
    have same := (ratio_root hP (ef q (hT q).2.1)).trans
      (ratio_root hP (hb.1 q (hT q).2.2).2.1).symm
    exact h₁.symm.trans ((congrArg inv same).trans h₂)
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have all : S = univ := (show IsClopen S from ⟨isClosed_eq A B,openS⟩).eq_univ ⟨s,hseed.symm⟩
  refine ⟨b,hb,(nhdsGT_basis (0:ℝ)).mem_iff.mpr ⟨a,ha,?_⟩⟩
  intro r hr
  exact (show (⟨r,hr⟩ : T) ∈ S from all ▸ mem_univ _)

end AlgebraicSheet

end

open OMA.S_mo_500326 AlgebraicSheet in
theorem OMA.solution : type_of% @OMA.S_mo_500326.main := by
  intro e P hn h0 hs
  have hP : (coefficients P).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,coefficients,Polynomial.coeff_map]
    change (P.coeff 0 : ℂ) ≠ 0
    exact_mod_cast h0.ne'
  have bd := fun (u : ℂ) (hu : ‖u‖ ≤ 1) => eval_bound hn hs hu
  exact ⟨⟨fun reg _ ht _ hu eqn => seed hP bd reg ht hu eqn,necessary hP⟩,
    fun reg _ hδ _ cf ef bf => germ hP bd reg hδ cf ef bf⟩
