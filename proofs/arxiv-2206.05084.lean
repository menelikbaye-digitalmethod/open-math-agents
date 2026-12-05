import OMAStatements.S_arxiv_2206_05084

open OMA.S_arxiv_2206_05084 Set Filter
open scoped Topology

private lemma evalConst {X : Type} [TopologicalSpace X] (μ : Law X) (r : ℝ) :
    μ.val (r • (1 : C(X,ℝ))) = r := by simp [μ.property.1]

private lemma lawBound {X : Type} [TopologicalSpace X] [CompactSpace X] (μ : Law X) (h : C(X,ℝ)) :
    |μ.val h| ≤ ‖h‖ := by
  apply abs_le.mpr
  constructor
  · rw [← evalConst μ (-‖h‖)]
    exact μ.property.2 (fun x => by simpa using (abs_le.mp (h.norm_coe_le_norm x)).1)
  · rw [← evalConst μ ‖h‖]
    exact μ.property.2 (fun x => by simpa using (abs_le.mp (h.norm_coe_le_norm x)).2)

private def pointLaw {X : Type} [TopologicalSpace X] (x : X) : Law X :=
  ⟨(ContinuousMap.evalCLM ℝ x).toLinearMap, rfl, fun _ _ h => h x⟩

private lemma reflects {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (f : C(X,Y)) (ho : weaklyOpen (push f)) : IsOpenMap f := by
  classical
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let K := Metric.closedBall x (r/2)
  have hkU : K ⊆ U := fun z hz => hball (Metric.mem_ball.mpr (lt_of_le_of_lt (show dist z x ≤ r/2 from hz) (by linarith)))
  have hxint : x ∈ interior K := Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by linarith))
  obtain ⟨g,hg0,hg1,hgr⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s:=K)).isClosed_compl (isClosed_singleton (X:=X) (x:=x))
    (Set.disjoint_singleton_right.mpr (by simpa using hxint))
  obtain ⟨T,δ,hδ,hT⟩ := ho (pointLaw x) 1 (fun _ => g) (1/2) (by norm_num)
  have ht : ∀ᶠ y in 𝓝 (f x), ∀ b ∈ T, |b y-b (f x)| < δ := by
    apply (Filter.eventually_all_finset T).2
    intro b _
    exact (isOpen_lt ((b.continuous.sub continuous_const).abs) continuous_const).mem_nhds (by simpa)
  filter_upwards [ht] with y hy
  by_contra hbad
  have hyK : y ∉ f '' K := fun hh => hbad (Set.image_mono hkU hh)
  obtain ⟨a,ha0,ha1,har⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x:=y)) ((isCompact_closedBall x (r/2)).image f.continuous).isClosed
    (Set.disjoint_singleton_left.mpr hyK)
  obtain ⟨μ',hpush,hm⟩ := hT (pointLaw y) hy
  have hle : g ≤ a.comp f := by
    intro t
    by_cases h : t ∈ K
    · change g t ≤ a (f t)
      rw [show a (f t) = 1 from ha1 (Set.mem_image_of_mem _ h)]
      exact (hgr t).2
    · have ho' : t ∈ (interior K)ᶜ := fun ht => h (interior_subset ht)
      change g t ≤ a (f t)
      rw [show g t = 0 from hg0 ho']
      exact (har _).1
  have hb := μ'.property.2 hle
  have heq : μ'.val (a.comp f) = a y := congrArg (fun s : Law Y => s.val a) hpush
  rw [heq, show a y = 0 from ha0 (by simp)] at hb
  have hh := (abs_lt.mp (hm 0)).1
  change -(1/2:ℝ) < μ'.val g - g x at hh
  rw [show g x = 1 from hg1 (by simp)] at hh
  linarith

private lemma envelopeExists {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (f : C(X,Y)) (hs : Function.Surjective f) (ho : IsOpenMap f) (g : C(X,ℝ)) :
    ∃ b : C(Y,ℝ), (∀ x, g x ≤ b (f x)) ∧ ∀ y, ∃ x, f x = y ∧ g x = b y := by
  classical
  have hx (y : Y) : ∃ x, f x = y ∧ ∀ t, f t = y → g t ≤ g x := by
    obtain ⟨x,hm,hg⟩ := ((isClosed_singleton.preimage f.continuous).isCompact :
        IsCompact (f ⁻¹' {y})).exists_isMaxOn (hs y) g.continuous.continuousOn
    exact ⟨x,hm,fun t ht => hg ht⟩
  choose a ha hm using hx
  let b := fun y => g (a y)
  have hg (x : X) : g x ≤ b (f x) := hm _ _ rfl
  have hc : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply tendsto_order.mpr
    constructor
    · intro k hk
      have he : {z | k < b z} = f '' {x | k < g x} := by
        ext z
        constructor
        · intro h; exact ⟨a z,h,ha z⟩
        · rintro ⟨x,h,rfl⟩; exact h.trans_le (hg x)
      exact (he ▸ ho _ (isOpen_lt continuous_const g.continuous)).mem_nhds hk
    · intro k hk
      have he : {z | b z < k} = (f '' {x | k ≤ g x})ᶜ := by
        ext z
        constructor
        · rintro h ⟨x,hx,rfl⟩
          exact (not_le.mpr h) (hx.trans (hg x))
        · intro h; change b z < k; by_contra! hn; exact h ⟨a z,hn,ha z⟩
      have hopen : IsOpen {z | b z < k} := by
        rw [he]
        exact ((isClosed_le continuous_const g.continuous).isCompact.image f.continuous).isClosed.isOpen_compl
      exact hopen.mem_nhds hk
  exact ⟨⟨b,hc⟩,hg,fun y => ⟨a y,ha y,rfl⟩⟩

private lemma envelopeDist {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {f : C(X,Y)} {g h : C(X,ℝ)} {b c : C(Y,ℝ)}
    (gb : ∀ x, g x ≤ b (f x)) (bw : ∀ y, ∃ x, f x = y ∧ g x = b y)
    (hc : ∀ x, h x ≤ c (f x)) (cw : ∀ y, ∃ x, f x = y ∧ h x = c y) :
    ‖b-c‖ ≤ ‖g-h‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro y
  obtain ⟨x,hx,hb⟩ := bw y
  obtain ⟨z,hz,hd⟩ := cw y
  have h1 := hc x
  have h2 := gb z
  rw [hx] at h1
  rw [hz] at h2
  have hu := (abs_le.mp ((g-h).norm_coe_le_norm x)).2
  have hl := (abs_le.mp ((g-h).norm_coe_le_norm z)).1
  change g x - h x ≤ _ at hu
  change _ ≤ g z - h z at hl
  change |b y - c y| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def mix {X : Type} [TopologicalSpace X] {n : ℕ} (g : Fin n → C(X,ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] C(X,ℝ) :=
  ∑ i : Fin n, (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).smulRight (g i)

private lemma mixSingle {X : Type} [TopologicalSpace X] {n : ℕ} (g : Fin n → C(X,ℝ)) (i : Fin n) :
    mix g (Pi.single i 1) = g i := by
  classical
  simp [mix,LinearMap.sum_apply,Pi.single_apply,ite_smul]

private lemma netControl {Y : Type} [MetricSpace Y] [CompactSpace Y] (μ : Law Y)
    (K : Set C(Y,ℝ)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset C(Y,ℝ), ∀ ν : Law Y, (∀ h ∈ T, |ν.val h - μ.val h| < ε/3) →
    ∀ b ∈ K, μ.val b - ν.val b ≤ ε := by
  classical
  obtain ⟨t,_,hfin,hcov⟩ := hK.finite_cover_balls (show 0 < ε/3 by positivity)
  refine ⟨hfin.toFinset, ?_⟩
  intro ν hν b hb
  obtain ⟨a,ha,hb⟩ := Set.mem_iUnion₂.mp (hcov hb)
  have hd : ‖b-a‖ < ε/3 := by simpa [Metric.mem_ball,dist_eq_norm] using hb
  have h1 := (abs_le.mp (lawBound μ (b-a))).2
  have h2 := (abs_le.mp (lawBound ν (b-a))).1
  have h3 := (abs_lt.mp (hν a (hfin.mem_toFinset.mpr ha))).1
  simp only [map_sub] at h1 h2
  linarith

private lemma monotoneOfUpper {X : Type} [TopologicalSpace X] [CompactSpace X]
    (L : C(X,ℝ) →ₗ[ℝ] ℝ) (h1 : L 1 = 1) (hL : ∀ g, L g ≤ ‖g‖) : Monotone L := by
  intro a b hab
  let d := b-a
  let M := ‖d‖
  have hd (x : X) : 0 ≤ d x := sub_nonneg.mpr (hab x)
  have hu : ‖M • (1:C(X,ℝ)) - d‖ ≤ M := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    change |M*1 - d x| ≤ M
    have hmax := (abs_le.mp (d.norm_coe_le_norm x)).2
    rw [mul_one]
    exact abs_le.mpr ⟨by dsimp [M] at *; linarith [norm_nonneg d],by linarith [hd x]⟩
  have hh := (hL _).trans hu
  simp only [map_sub, map_smul, smul_eq_mul, h1, mul_one, d] at hh
  linarith

private lemma liftMoments {X Y : Type} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (f : C(X,Y)) (hs : Function.Surjective f)
    (μ : Law X) (ν : Law Y) {n : ℕ} (g : Fin n → C(X,ℝ)) (E : ℝ) (hE : 0 ≤ E)
    (dom : ∀ (h : C(Y,ℝ)) (a : Fin n → ℝ),
      ν.val h + μ.val (mix g a) ≤ ‖h.comp f + mix g a‖ + E*‖a‖) :
    ∃ μ' : Law X, push f μ' = ν ∧ ∀ i, |μ'.val (g i) - μ.val (g i)| ≤ E := by
  classical
  let A := Fin n → ℝ
  let p : C(Y,ℝ) →ₗ[ℝ] C(X,ℝ) := (ContinuousMap.compCLM ℝ ℝ f).toLinearMap
  let B := mix g
  let J : (C(Y,ℝ) × A) →ₗ[ℝ] (C(X,ℝ) × A) :=
    (p.coprod B).prod (LinearMap.snd ℝ _ _)
  have hJ : Function.Injective J := by
    rintro ⟨h,a⟩ ⟨h',a'⟩ eq
    have ha : a = a' := congrArg Prod.snd eq
    subst a'
    have hh : h.comp f + B a = h'.comp f + B a := congrArg Prod.fst eq
    have hc := add_right_cancel hh
    congr 1
    ext y
    obtain ⟨x,rfl⟩ := hs y
    exact congrArg (fun u : C(X,ℝ) => u x) hc
  let eqv := LinearEquiv.ofInjective J hJ
  let Bval := ν.val.coprod (μ.val.comp B)
  let partialL : (C(X,ℝ) × A) →ₗ.[ℝ] ℝ := ⟨J.range, Bval.comp eqv.symm.toLinearMap⟩
  let P := fun z : C(X,ℝ) × A => ‖z.1‖ + E*‖z.2‖
  have hp (z : partialL.domain) : partialL z ≤ P z := by
    obtain ⟨z,hz⟩ := eqv.surjective z
    subst hz
    rcases z with ⟨h,a⟩
    change Bval (eqv.symm (eqv (h,a))) ≤ _
    rw [eqv.symm_apply_apply]
    exact dom h a
  obtain ⟨L,hL,hupper⟩ := exists_extension_of_le_sublinear partialL P
    (fun c hc z => by
      simp only [P, Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,abs_of_pos hc]; ring)
    (fun z w => by
      dsimp [P]
      linarith [norm_add_le z.1 w.1,mul_le_mul_of_nonneg_left (norm_add_le z.2 w.2) hE]) hp
  have extended (h : C(Y,ℝ)) (a : A) :
      L (h.comp f+B a,a) = ν.val h + μ.val (B a) := by
    have ht := hL (eqv (h,a))
    change L _ = Bval (eqv.symm (eqv (h,a))) at ht
    rw [eqv.symm_apply_apply] at ht
    exact ht
  let T := L.comp (LinearMap.inl ℝ C(X,ℝ) A)
  have agrees (h : C(Y,ℝ)) : T (h.comp f) = ν.val h := by
    simpa [T] using extended h 0
  have t1 : T 1 = 1 := (agrees 1).trans ν.property.1
  have upper (b : C(X,ℝ)) : T b ≤ ‖b‖ := by
    simpa [T,P] using hupper (b,0)
  let μ' : Law X := ⟨T,t1,monotoneOfUpper T t1 upper⟩
  refine ⟨μ', Subtype.ext (LinearMap.ext agrees), ?_⟩
  intro i
  let a : A := Pi.single i 1
  have hnorm : ‖a‖ = 1 := (Pi.norm_single (G := fun _ : Fin n => ℝ) (i:=i) (1:ℝ)).trans norm_one
  have ha : B a = g i := mixSingle g i
  have hv : L (B a,a) = μ.val (B a) := by simpa using extended 0 a
  have add : L (B a,a) = T (B a) + L (0,a) :=
    calc
      _ = L ((B a,0)+(0,a)) := by simp
      _ = _ := map_add _ _ _
  have ub : L (0,a) ≤ E := by simpa [P,hnorm] using hupper (0,a)
  have lb : -L (0,a) ≤ E := by
    have hh := hupper (-(0,a))
    rw [map_neg] at hh
    simpa [P,hnorm] using hh
  change |T (g i) - μ.val (g i)| ≤ E
  rw [ha] at hv add
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma preserves {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (f : C(X,Y)) (hs : Function.Surjective f) (ho : IsOpenMap f) : weaklyOpen (push f) := by
  classical
  intro μ n g ε hε
  choose b bUpper bAttain using fun h : C(X,ℝ) => envelopeExists f hs ho h
  have cb : Continuous b := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro h k
    simpa [dist_eq_norm] using envelopeDist (bUpper h) (bAttain h) (bUpper k) (bAttain k)
  let K := (fun a => b (mix g a)) '' Metric.closedBall (0 : Fin n → ℝ) 1
  have kCompact : IsCompact K := (isCompact_closedBall _ _).image
    (cb.comp (mix g).continuous_of_finiteDimensional)
  let E := ε/2
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨T,hT⟩ := netControl (push f μ) K kCompact hE
  refine ⟨T,E/3,by positivity,?_⟩
  intro ν hν
  have dom (h : C(Y,ℝ)) (a : Fin n → ℝ) :
      ν.val h + μ.val (mix g a) ≤ ‖h.comp f + mix g a‖ + E*‖a‖ := by
    let c := ‖a‖
    let d := c⁻¹ • a
    have hc : 0 ≤ c := norm_nonneg _
    have hd : c • d = a := by
      by_cases ha : a = 0
      · simp [d,ha]
      · simp [d,smul_smul,c, norm_ne_zero_iff.mpr ha]
    have hdc : d ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [d,c]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc)]
      exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
    let v := b (mix g d)
    have hnet := hT ν hν v ⟨d,hdc,rfl⟩
    have heq : mix g a = c • mix g d := by rw [← map_smul,hd]
    have hv1 : μ.val (mix g a) ≤ c * (push f μ).val v := by
      rw [heq, map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (μ.property.2 (fun x => bUpper (mix g d) x)) hc
    let M := ‖h.comp f + mix g a‖
    have hv2 : h + c • v ≤ M • (1:C(Y,ℝ)) := by
      intro y
      obtain ⟨x,hx,hv⟩ := bAttain (mix g d) y
      have hh := (abs_le.mp ((h.comp f + mix g a).norm_coe_le_norm x)).2
      change h (f x) + mix g a x ≤ M at hh
      rw [heq] at hh
      change h (f x) + c * mix g d x ≤ M at hh
      change h y + c * v y ≤ M * 1
      simpa [hx,hv,v] using hh
    have hh := ν.property.2 hv2
    rw [map_add,map_smul,smul_eq_mul,evalConst] at hh
    change _ ≤ M + E*c
    linarith [mul_le_mul_of_nonneg_left hnet hc]
  obtain ⟨μ',hp,hm⟩ := liftMoments f hs μ ν g E hE.le dom
  exact ⟨μ',hp,fun i => (hm i).trans_lt (by dsimp [E]; linarith)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05084.main := by
  intro X Y _ _ _ _ f hs
  exact ⟨reflects f,preserves f hs⟩
