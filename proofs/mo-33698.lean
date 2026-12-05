import OMAStatements.S_mo_33698

/- Crux: Let G be a topological abelian group, φ : ℝ →+ G, and H an additive
subgroup of G that is a Baire space with no isolated points and in which
the points φ(z), z ∈ ℤ, are dense. For every additive homomorphism
p : G →+ ℝ/ℤ with p(φ(t)) = t mod ℤ for every t ∈ ℝ and p(h) = 0 for
every h ∈ H, and every closed F ⊆ G disjoint from
{g : g ∈ range φ if and only if p(g) is rational mod ℤ}, there exists h ∈ H
such that for every t ∈ ℝ, h + φ(t) ∉ F. -/

open Set Filter Topology

namespace OMA.MooreCounterexample

private def rationalAngles : Set UnitAddCircle :=
  range fun q : ℚ => ((q : ℝ) : UnitAddCircle)

private theorem angle_rational_iff (r : ℝ) :
    (r : UnitAddCircle) ∈ rationalAngles ↔ ∃ q : ℚ, (q : ℝ) = r := by
  constructor
  · rintro ⟨q, hq⟩
    change ((q : ℝ) : UnitAddCircle) = (r : UnitAddCircle) at hq
    have hz : ((r - (q : ℝ) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hq, sub_self]
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
    refine ⟨q + z, ?_⟩
    change z • (1 : ℝ) = _ at hz
    push_cast
    rw [zsmul_eq_mul, mul_one] at hz
    linarith
  · rintro ⟨q, rfl⟩
    exact mem_range_self q

private def selected {G : Type*} [AddCommGroup G]
    (φ : ℝ →+ G) (p : G →+ UnitAddCircle) : Set G :=
  {x | x ∈ range φ ↔ p x ∈ rationalAngles}

private theorem translate_mem_range {G : Type*} [AddCommGroup G] (φ : ℝ →+ G)
    (x : G) (r : ℝ) : x + φ r ∈ range φ ↔ x ∈ range φ := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s - r, ?_⟩
    rw [map_sub, hs, add_sub_cancel_right]
  · rintro ⟨s, rfl⟩
    exact ⟨s + r, map_add φ s r⟩

private theorem orbit_avoids {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (φ : ℝ →+ G) (H : AddSubgroup G)
    [BaireSpace H] [T1Space H] (hz : ∀ z : ℤ, φ (z : ℝ) ∈ H)
    (hDense : DenseRange fun z : ℤ => (⟨φ (z : ℝ), hz z⟩ : H))
    (hPerfect : ∀ z : ℤ, Dense ({(⟨φ (z : ℝ), hz z⟩ : H)}ᶜ : Set H))
    (p : G →+ UnitAddCircle) (hp : ∀ t : ℝ, p (φ t) = (t : UnitAddCircle))
    (hH : ∀ x : H, p x = 0)
    (F : Set G) (hF : IsClosed F) (hDisj : Disjoint F (selected φ p)) :
    ∃ x : H, ∀ r : ℝ, (x : G) + φ r ∉ F := by
  let U (q : ℚ) : Set H := {x | (x : G) + φ (q : ℝ) ∉ F}
  have hUopen (q : ℚ) : IsOpen (U q) :=
    hF.isOpen_compl.preimage (continuous_subtype_val.add continuous_const)
  have hUdense (q : ℚ) : Dense (U q) := by
    apply hDense.mono
    rintro x ⟨z, rfl⟩
    have hx : ((⟨φ (z : ℝ), hz z⟩ : H) : G) ∈ range φ := mem_range_self _
    have hsel : (↑(⟨φ (z : ℝ), hz z⟩ : H) : G) + φ (q : ℝ) ∈ selected φ p := by
      change (_ ∈ range φ ↔ p (_ + _) ∈ rationalAngles)
      rw [translate_mem_range, map_add, hH, zero_add, hp]
      exact iff_of_true hx (mem_range_self q)
    exact fun h => Set.disjoint_left.mp hDisj h hsel
  let V (z : ℤ) : Set H := {(⟨φ (z : ℝ), hz z⟩ : H)}ᶜ
  have hVopen (z : ℤ) : IsOpen (V z) := isOpen_compl_singleton
  have hUV : Dense ((⋂ q, U q) ∩ (⋂ z, V z)) :=
    Dense.inter_of_Gδ
      (IsGδ.iInter fun q => (hUopen q).isGδ) (IsGδ.iInter fun z => (hVopen z).isGδ)
      (dense_iInter_of_isOpen hUopen hUdense)
      (dense_iInter_of_isOpen hVopen hPerfect)
  obtain ⟨x, hxU, hxV⟩ := hUV.nonempty
  have hx : (x : G) ∉ range φ := by
    rintro ⟨r, hr⟩
    have hzero : (r : UnitAddCircle) = 0 := by rw [← hp, hr, hH]
    obtain ⟨z, hzr⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
    change z • (1 : ℝ) = r at hzr
    rw [zsmul_eq_mul, mul_one] at hzr
    have heq : x = (⟨φ (z : ℝ), hz z⟩ : H) := Subtype.ext (by simpa [hzr] using hr.symm)
    exact (mem_iInter.mp hxV z) (mem_singleton_iff.mpr heq)
  refine ⟨x, fun r => ?_⟩
  by_cases hr : (r : UnitAddCircle) ∈ rationalAngles
  · obtain ⟨q, rfl⟩ := (angle_rational_iff r).mp hr
    exact mem_iInter.mp hxU q
  · have hsel : (x : G) + φ r ∈ selected φ p := by
      change (_ ∈ range φ ↔ p (_ + _) ∈ rationalAngles)
      rw [translate_mem_range, map_add, hH, zero_add, hp]
      exact iff_of_false hx hr
    exact fun h => Set.disjoint_left.mp hDisj h hsel

private theorem metric_development (X : Type*) [MetricSpace X] :
    OMA.S_mo_33698.HasDevelopment X := by
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  refine ⟨fun n => range fun x : X => Metric.ball x (r n), ?_, ?_, ?_⟩
  · rintro n U ⟨x, rfl⟩
    exact Metric.isOpen_ball
  · intro n x
    exact ⟨_, mem_range_self x, Metric.mem_ball_self (by positivity)⟩
  · intro x V hV hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hn' : 2 / ε < (n : ℝ) + 1 := by linarith
    have hlt : 2 * r n < ε := by
      dsimp [r]
      rw [mul_one_div]
      have hnpos : 0 < (n : ℝ) + 1 := by positivity
      exact (div_lt_iff₀ hnpos).mpr (by nlinarith [(div_lt_iff₀ hε).mp hn'])
    refine ⟨n, ?_⟩
    rintro U ⟨y, rfl⟩ hxy z hz
    apply hball
    simp only [Metric.mem_ball] at hxy hz ⊢
    have hzy := dist_triangle_right z x y
    linarith

universe u

private abbrev Torus := ℕ → UnitAddCircle

private noncomputable def ambientOrbit : ℝ →+ Torus where
  toFun r n := ((r / (2 : ℝ) ^ n : ℝ) : UnitAddCircle)
  map_zero' := by
    funext n
    simp
  map_add' r s := by
    funext n
    simp only [add_div, AddCircle.coe_add, Pi.add_apply]

private noncomputable def solenoid : AddSubgroup Torus := ambientOrbit.range.topologicalClosure

private noncomputable def orbit : ℝ →+ solenoid :=
  ambientOrbit.codRestrict solenoid fun r =>
    ambientOrbit.range.le_topologicalClosure ⟨r, rfl⟩

private def coord (n : ℕ) : solenoid →+ UnitAddCircle where
  toFun x := x.val n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem continuous_coord (n : ℕ) : Continuous (coord n) :=
  (continuous_apply n).comp continuous_subtype_val

private theorem continuous_orbit : Continuous orbit := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  change Continuous (fun r : ℝ => ((r / (2 : ℝ) ^ n : ℝ) : UnitAddCircle))
  exact (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_id.div_const _)

private theorem dense_subgroup_orbit {G B : Type*} [AddGroup G] [AddGroup B]
    [TopologicalSpace B] [IsTopologicalAddGroup B] (f : G →+ B) :
    DenseRange (f.codRestrict f.range.topologicalClosure fun r =>
      f.range.le_topologicalClosure ⟨r, rfl⟩) := by
  intro x
  rw [closure_subtype, ← range_comp]
  exact x.property

private theorem dense_orbit : DenseRange orbit := dense_subgroup_orbit ambientOrbit

private theorem coord_orbit (n : ℕ) (r : ℝ) :
    coord n (orbit r) = ((r / (2 : ℝ) ^ n : ℝ) : UnitAddCircle) := rfl

private theorem coord_zero_orbit (r : ℝ) : coord 0 (orbit r) = (r : UnitAddCircle) := by
  rw [coord_orbit, pow_zero, div_one]

private noncomputable def intOrbit : ℤ →+ solenoid := orbit.comp (Int.castAddHom ℝ)

private noncomputable def intClosure : AddSubgroup solenoid := intOrbit.range.topologicalClosure

private noncomputable def liftedInt (z : ℤ) : intClosure :=
  ⟨orbit (z : ℝ), intOrbit.range.le_topologicalClosure ⟨z, rfl⟩⟩

private theorem dense_liftedInt : DenseRange liftedInt := dense_subgroup_orbit intOrbit

private theorem coord_zero_int (x : intClosure) : coord 0 x = 0 := by
  refine closure_minimal ?_ (isClosed_eq (continuous_coord 0) continuous_const) x.property
  rintro _ ⟨z, rfl⟩
  change coord 0 (orbit (z : ℝ)) = 0
  rw [coord_zero_orbit]
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨z, by simp⟩

private theorem half_angle_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro heq
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp heq
  rw [zsmul_eq_mul, mul_one] at hz
  have h₁ : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < (z : ℝ) by linarith)
  have h₂ : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
  omega

private theorem shift_tendsto : Tendsto (fun n : ℕ => liftedInt ((2 : ℤ) ^ n)) atTop
    (𝓝 (0 : intClosure)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hkn
  change (0 : UnitAddCircle) = ↑(((2 : ℤ) ^ n : ℤ) / (2 : ℝ) ^ k : ℝ)
  symm
  apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
  refine ⟨(2 : ℤ) ^ (n - k), ?_⟩
  rw [zsmul_eq_mul, mul_one]
  push_cast
  calc
    (2 : ℝ) ^ (n - k) = ((2 : ℝ) ^ k * (2 : ℝ) ^ (n - k)) / (2 : ℝ) ^ k := by
      field_simp
    _ = (2 : ℝ) ^ n / (2 : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hkn]

private theorem shift_ne_zero (n : ℕ) : liftedInt ((2 : ℤ) ^ n) ≠ 0 := by
  intro h
  have heq := congrArg (fun x : intClosure => coord (n + 1) x) h
  change coord (n + 1) (orbit (((2 : ℤ) ^ n : ℤ) : ℝ)) = 0 at heq
  rw [coord_orbit] at heq
  push_cast at heq
  have hdiv : (2 : ℝ) ^ n / (2 : ℝ) ^ (n + 1) = 1 / 2 := by
    rw [pow_succ]
    field_simp
  rw [hdiv] at heq
  exact half_angle_ne_zero heq

private theorem dense_int_compl (z : ℤ) : Dense ({liftedInt z}ᶜ : Set intClosure) := by
  rw [dense_compl_singleton_iff_not_open]
  intro hopen
  have hlim : Tendsto (fun n : ℕ => liftedInt z + liftedInt ((2 : ℤ) ^ n)) atTop
      (𝓝 (liftedInt z)) := by
    have hc : Tendsto (fun _ : ℕ => liftedInt z) atTop (𝓝 (liftedInt z)) := tendsto_const_nhds
    simpa only [add_zero] using hc.add shift_tendsto
  have he := hlim.eventually (hopen.mem_nhds (mem_singleton (liftedInt z)))
  obtain ⟨n, hn⟩ := he.exists
  have heq := mem_singleton_iff.mp hn
  exact shift_ne_zero n (add_left_cancel (heq.trans (add_zero _).symm))

private def counterSet : Set solenoid := selected orbit (coord 0)

private theorem rat_orbit_mem (q : ℚ) : orbit (q : ℝ) ∈ counterSet := by
  change orbit (q : ℝ) ∈ range orbit ↔ coord 0 (orbit (q : ℝ)) ∈ rationalAngles
  rw [coord_zero_orbit]
  exact iff_of_true (mem_range_self _) (mem_range_self q)

private theorem dense_counterSet : Dense counterSet := by
  apply (dense_orbit.comp Rat.denseRange_cast continuous_orbit).mono
  rintro _ ⟨q, rfl⟩
  exact rat_orbit_mem q

private theorem nontrivial_counterSet : counterSet.Nontrivial := by
  refine ⟨orbit 0, by simpa using rat_orbit_mem 0, orbit 1, by simpa using rat_orbit_mem 1, ?_⟩
  intro h
  have he := congrArg (coord 1) h
  rw [map_zero, map_zero, coord_orbit, pow_one] at he
  exact half_angle_ne_zero he.symm

private theorem connected_counterSet : IsConnected counterSet := by
  refine ⟨dense_counterSet.nonempty, isPreconnected_iff_subset_of_disjoint_closed.mpr ?_⟩
  intro A B hA hB hCover hSep
  have hAll : (univ : Set solenoid) ⊆ A ∪ B := by
    rw [← dense_counterSet.closure_eq]
    exact closure_minimal hCover (hA.union hB)
  have hDisj : Disjoint (A ∩ B) counterSet := by
    rw [disjoint_iff_inter_eq_empty, inter_comm]
    exact hSep
  let _ : CompactSpace solenoid :=
    isCompact_iff_compactSpace.mp (ambientOrbit.range.isClosed_topologicalClosure.isCompact)
  let _ : CompactSpace intClosure :=
    isCompact_iff_compactSpace.mp (intOrbit.range.isClosed_topologicalClosure.isCompact)
  obtain ⟨x, hx⟩ := orbit_avoids orbit intClosure (fun z => (liftedInt z).property)
    dense_liftedInt dense_int_compl (coord 0) coord_zero_orbit coord_zero_int
    (A ∩ B) (hA.inter hB) hDisj
  let f (r : ℝ) : solenoid := (x : solenoid) + orbit r
  have hf : Continuous f := continuous_const.add continuous_orbit
  have hd : DenseRange f :=
    (Homeomorph.addLeft (x : solenoid)).surjective.denseRange.comp dense_orbit
      (Homeomorph.addLeft (x : solenoid)).continuous
  have hs : range f ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨r, rfl⟩, hr⟩
    exact hx r hr
  have ho := isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_range hf)
    A B hA hB (fun _ _ => hAll (mem_univ _)) hs
  rcases ho with ha | hb
  · left
    have h := closure_minimal ha hA
    rw [hd.closure_range] at h
    exact fun x _ => h (mem_univ x)
  · right
    have h := closure_minimal hb hB
    rw [hd.closure_range] at h
    exact fun x _ => h (mem_univ x)

private theorem coord_compat (x : solenoid) {m n : ℕ} (h : m ≤ n) :
    coord m x = (2 : ℕ) ^ (n - m) • coord n x := by
  let E : Set Torus := {y | y m = (2 : ℕ) ^ (n - m) • y n}
  have hE : IsClosed E :=
    isClosed_eq (continuous_apply m) ((continuous_nsmul _).comp (continuous_apply n))
  apply closure_minimal _ hE x.property
  rintro _ ⟨r, rfl⟩
  change ((r / (2 : ℝ) ^ m : ℝ) : UnitAddCircle) =
    (2 : ℕ) ^ (n - m) • ((r / (2 : ℝ) ^ n : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) by
    rw [← pow_add, Nat.add_sub_of_le h]]
  field_simp

private theorem dense_of_surj_coords {S : Set solenoid}
    (hS : ∀ n a, ∃ x ∈ S, coord n x = a) : Dense S := by
  intro x
  choose f hf hfx using fun n => hS n (coord n x)
  refine mem_closure_of_tendsto (f := f) (b := atTop) ?_ (Eventually.of_forall hf)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro m
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with n hmn
  change coord m x = coord m (f n)
  rw [coord_compat x hmn, coord_compat (f n) hmn, hfx n]

private theorem preconnected_fiber_subsingleton (n : ℕ) {S : Set solenoid}
    (hS : IsPreconnected S) (hz : ∀ x ∈ S, coord n x = 0) : S.Subsingleton := by
  intro x hx y hy
  apply Subtype.ext
  funext m
  change coord m x = coord m y
  by_cases h : m ≤ n
  · rw [coord_compat x h, coord_compat y h, hz x hx, hz y hy]
  · have hnm : n ≤ m := by omega
    have hp : IsPreconnected (coord m '' S) := hS.image _ (continuous_coord m).continuousOn
    have hsub : coord m '' S ⊆ {z : UnitAddCircle | (2 : ℕ) ^ (m - n) • z = 0} := by
      rintro _ ⟨z, hzS, rfl⟩
      change (2 : ℕ) ^ (m - n) • coord m z = 0
      rw [← coord_compat z hnm, hz z hzS]
    have hfinite := (AddCircle.finite_torsion (p := (1 : ℝ))
      (show 0 < (2 : ℕ) ^ (m - n) by positivity)).subset hsub
    exact (hp.isDiscrete_iff_subsingleton.mp hfinite.isDiscrete)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

private theorem real_subsingleton_of_rationality {S : Set ℝ} (hS : IsPreconnected S)
    (P : Prop) (hP : ∀ x ∈ S, (∃ q : ℚ, (q : ℝ) = x) ↔ P) : S.Subsingleton := by
  have hno : ∀ x ∈ S, ∀ y ∈ S, ¬ x < y := by
    intro x hx y hy hxy
    have hint : Ioo x y ⊆ S := Ioo_subset_Icc_self.trans (hS.ordConnected.out hx hy)
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    have hyes : P := (hP (q : ℝ) (hint ⟨hxq, hqy⟩)).mp ⟨q, rfl⟩
    obtain ⟨r, hr, hxr, hry⟩ := exists_irrational_btwn hxy
    exact hr ((hP r (hint ⟨hxr, hry⟩)).mpr hyes)
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (hno y hy x hx)) (le_of_not_gt (hno x hx y hy))

private theorem preconnected_avoiding_angle {S : Set solenoid} (hS : IsPreconnected S)
    (hW : S ⊆ counterSet) (n : ℕ) (a : ℝ)
    (havoid : ∀ x ∈ S, coord n x ≠ (a : UnitAddCircle)) : S.Subsingleton := by
  let θ (x : solenoid) : ℝ :=
    (AddCircle.equivIco (1 : ℝ) a (coord n x)).val * (2 : ℝ) ^ n
  have hθ : ContinuousOn θ S := by
    intro x hx
    have hc := AddCircle.continuousAt_equivIco (1 : ℝ) a (havoid x hx)
    exact (((continuous_subtype_val.continuousAt.comp hc).comp
      (continuous_coord n).continuousAt).mul_const _).continuousWithinAt
  have hθlift (x : solenoid) : coord n (orbit (θ x)) = coord n x := by
    rw [coord_orbit]
    dsimp only [θ]
    rw [mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
    exact AddCircle.coe_equivIco
  let f (x : solenoid) : solenoid := x - orbit (θ x)
  have hf : ContinuousOn f S := continuous_id.continuousOn.sub (continuous_orbit.comp_continuousOn hθ)
  have hsub : (f '' S).Subsingleton := by
    apply preconnected_fiber_subsingleton n (hS.image _ hf)
    rintro _ ⟨x, _, rfl⟩
    change coord n (x - orbit (θ x)) = 0
    rw [map_sub, hθlift, sub_self]
  intro x hx y hy
  let k := f x
  have hxk (z : solenoid) (hz : z ∈ S) : z = k + orbit (θ z) := by
    rw [show k = f z from hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)]
    exact (sub_add_cancel z _).symm
  let b : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (coord 0 k)).val
  let ψ (z : solenoid) : ℝ := b + θ z
  have hψ : ContinuousOn ψ S := continuousOn_const.add hθ
  have hψcoord (z : solenoid) (hz : z ∈ S) :
      coord 0 z = (ψ z : UnitAddCircle) := by
    calc
      coord 0 z = coord 0 (k + orbit (θ z)) := congrArg (coord 0) (hxk z hz)
      _ = (ψ z : UnitAddCircle) := by
        rw [map_add, coord_zero_orbit]
        change _ = ((b + θ z : ℝ) : UnitAddCircle)
        rw [AddCircle.coe_add, show (b : UnitAddCircle) = coord 0 k from AddCircle.coe_equivIco]
  have hψsub : (ψ '' S).Subsingleton := by
    apply real_subsingleton_of_rationality (hS.image _ hψ) (k ∈ range orbit)
    rintro _ ⟨z, hz, rfl⟩
    have hmem : z ∈ range orbit ↔ coord 0 z ∈ rationalAngles := hW hz
    rw [← angle_rational_iff, ← hψcoord z hz, ← hmem, hxk z hz, translate_mem_range]
  have hψxy : ψ x = ψ y := hψsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have hθxy : θ x = θ y := add_left_cancel hψxy
  calc
    x = k + orbit (θ x) := hxk x hx
    _ = k + orbit (θ y) := by rw [hθxy]
    _ = y := (hxk y hy).symm

private theorem preconnected_nondense_subsingleton {S : Set solenoid} (hS : IsPreconnected S)
    (hW : S ⊆ counterSet) (hd : ¬ Dense S) : S.Subsingleton := by
  classical
  have hfail := mt (dense_of_surj_coords (S := S)) hd
  push Not at hfail
  obtain ⟨n, t, ht⟩ := hfail
  let a : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t).val
  exact preconnected_avoiding_angle hS hW n a
    (by simpa only [show (a : UnitAddCircle) = t from AddCircle.coe_equivIco] using ht)

private theorem metric_counterexample :
    ∃ (X : Type u) (_ : MetricSpace X), ConnectedSpace X ∧ Nontrivial X ∧
      ∀ D : Set X, IsClosed D → IsConnected D → D.Nontrivial → D = univ := by
  let _ : TopologicalSpace.MetrizableSpace UnitAddCircle :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).isEmbedding.metrizableSpace
  let _ : TopologicalSpace.MetrizableSpace solenoid :=
    (show IsEmbedding (fun x : solenoid => (x : Torus)) from
      IsEmbedding.subtypeVal).metrizableSpace
  let _ : ConnectedSpace counterSet := isConnected_iff_connectedSpace.mp connected_counterSet
  let _ : Nontrivial counterSet := nontrivial_counterSet.coe_sort
  let e : ULift.{u} counterSet ≃ₜ counterSet := Homeomorph.ulift
  let _ : TopologicalSpace.MetrizableSpace (ULift.{u} counterSet) :=
    e.isEmbedding.metrizableSpace
  let m : MetricSpace (ULift.{u} counterSet) :=
    TopologicalSpace.metrizableSpaceMetric _
  refine ⟨ULift.{u} counterSet, m, e.connectedSpace_iff.mpr inferInstance,
    inferInstance, ?_⟩
  intro D hclosed hconn hnt
  let f : ULift.{u} counterSet → solenoid := Subtype.val ∘ e
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hsub : f '' D ⊆ counterSet := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).property
  have hdense : Dense (f '' D) := by
    by_contra hd
    exact (hnt.image hf.injective).not_subsingleton
      (preconnected_nondense_subsingleton (hconn.isPreconnected.image _ hf.continuous.continuousOn)
        hsub hd)
  rw [← hclosed.closure_eq, hf.closure_eq_preimage_closure_image, hdense.closure_eq, preimage_univ]

end OMA.MooreCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33698.main) := by
  intro h
  obtain ⟨X, inst, hc, hn, hw⟩ := OMA.MooreCounterexample.metric_counterexample
  let _ := inst
  let _ := hc
  let _ := hn
  obtain ⟨D, hproper, hclosed, hconn, hnt⟩ :=
    h X inferInstance (OMA.MooreCounterexample.metric_development X)
      Set.univ isClosed_univ isConnected_univ Set.nontrivial_univ
  exact (ne_of_lt hproper) (hw D hclosed hconn hnt)
