import OMAStatements.S_mo_242450

open Set Filter Topology

namespace OMA.S_mo_242450

private theorem correction {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (l u : X → ℝ) (hl : UpperSemicontinuous l) (hu : LowerSemicontinuous u)
    (hlu : ∀ x, l x ≤ u x) (f : BoundedContinuousFunction X ℝ) (e : ℝ) (he : 0 < e)
    (hf : ∀ x, l x ≤ f x + e ∧ f x ≤ u x + e) :
    ∃ g : BoundedContinuousFunction X ℝ, (∀ x, l x ≤ g x + 3 / 4 * e ∧ g x ≤ u x + 3 / 4 * e) ∧
      dist f g ≤ e / 2 := by
  let lo : Set X := {x | e / 4 ≤ l x - f x}
  let hi : Set X := {x | u x - f x ≤ -(e / 4)}
  have hneg : Continuous (fun x => -(f x)) := f.continuous.neg
  have hlsub : UpperSemicontinuous (fun x => l x - f x) := by
    simpa only [sub_eq_add_neg] using hl.add hneg.upperSemicontinuous
  have husub : LowerSemicontinuous (fun x => u x - f x) := by
    simpa only [sub_eq_add_neg] using hu.add hneg.lowerSemicontinuous
  have hlc : IsClosed lo := by
    rw [← isOpen_compl_iff]
    convert hlsub.isOpen_preimage (e / 4) using 1
    ext x
    simp [lo, not_le]
  have hhc : IsClosed hi := by
    rw [← isOpen_compl_iff]
    convert husub.isOpen_preimage (-(e / 4)) using 1
    ext x
    simp [hi, not_le]
  have hdis : Disjoint hi lo := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    change u x - f x ≤ -(e / 4) at hx
    change e / 4 ≤ l x - f x at hy
    linarith [hlu x]
  obtain ⟨v, hv0, hv1, hv01⟩ := exists_continuous_zero_one_of_isClosed hhc hlc hdis
  let c : X → ℝ := fun x => e * (v x - 1 / 2)
  have hc : ∀ x, -(e / 2) ≤ c x ∧ c x ≤ e / 2 := by
    intro x
    have hvx := hv01 x
    change 0 ≤ v x ∧ v x ≤ 1 at hvx
    dsimp [c]
    constructor
    · nlinarith [mul_nonneg he.le hvx.1]
    · nlinarith [mul_nonneg he.le (sub_nonneg.mpr hvx.2)]
  have hcn : ∀ x, ‖c x‖ ≤ e / 2 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact hc x
  let b : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup c
    (continuous_const.mul (v.continuous.sub continuous_const)) (e / 2) hcn
  refine ⟨f + b, ?_, ?_⟩
  · intro x
    change l x ≤ f x + c x + 3 / 4 * e ∧ f x + c x ≤ u x + 3 / 4 * e
    constructor
    · by_cases hx : x ∈ lo
      · have hval : v x = 1 := hv1 hx
        dsimp [c]
        rw [hval]
        linarith [(hf x).1]
      · have hlt : l x - f x < e / 4 := lt_of_not_ge hx
        linarith [hlt, (hc x).1]
    · by_cases hx : x ∈ hi
      · have hval : v x = 0 := hv0 hx
        dsimp [c]
        rw [hval]
        linarith [(hf x).2]
      · have hlt : -(e / 4) < u x - f x := lt_of_not_ge hx
        linarith [hlt, (hc x).2]
  · refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    change dist (f x) (f x + c x) ≤ e / 2
    rw [Real.dist_eq]
    convert hcn x using 1
    rw [Real.norm_eq_abs, ← abs_neg (c x)]
    congr 1
    ring

private theorem insertion {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (l u : X → ℝ) (hl : UpperSemicontinuous l) (hu : LowerSemicontinuous u)
    (hlu : ∀ x, l x ≤ u x) (hlb : ∀ x, l x ≤ 2) (hub : ∀ x, -2 ≤ u x) :
    ∃ f : C(X, ℝ), ∀ x, l x ≤ f x ∧ f x ≤ u x := by
  let e : ℕ → ℝ := fun n => 2 * (3 / 4 : ℝ) ^ n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hes (n : ℕ) : 3 / 4 * e n = e (n + 1) := by dsimp [e]; rw [pow_succ]; ring
  let A (n : ℕ) := {f : BoundedContinuousFunction X ℝ // ∀ x, l x ≤ f x + e n ∧ f x ≤ u x + e n}
  have base : A 0 := ⟨0, fun x => by simpa [e] using ⟨hlb x, by linarith [hub x]⟩⟩
  have step (n : ℕ) (f : A n) : ∃ g : A (n+1), dist f.val g.val ≤ (3 / 4 : ℝ) ^ n := by
    obtain ⟨g, hg, hd⟩ := correction l u hl hu hlu f.val (e n) (he n) f.prop
    refine ⟨⟨g, fun x => ?_⟩, ?_⟩
    · rw [← hes]
      exact hg x
    · dsimp [e] at hd
      linarith
  let approx : (n : ℕ) → A n := Nat.rec base (fun n f => Classical.choose (step n f))
  have hd : ∀ n, dist (approx n).val (approx (n+1)).val ≤ 1 * (3 / 4 : ℝ) ^ n := by
    intro n
    rw [one_mul]
    exact Classical.choose_spec (step n (approx n))
  have hc : CauchySeq (fun n => (approx n).val) :=
    cauchySeq_of_le_geometric (3/4) 1 (by norm_num) hd
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num)).const_mul (2 : ℝ)
  refine ⟨f.toContinuousMap, fun x => ?_⟩
  have hfx : Tendsto (fun n => (approx n).val x) atTop (𝓝 (f x)) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.continuousAt.tendsto.comp hf
  constructor
  · have ht : Tendsto (fun n => (approx n).val x + e n) atTop (𝓝 (f x)) := by
      simpa using hfx.add hz
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => ((approx n).prop x).1
  · have ht : Tendsto (fun n => u x + e n) atTop (𝓝 (u x)) := by
      simpa using hz.const_add (u x)
    exact le_of_tendsto_of_tendsto' hfx ht fun n => ((approx n).prop x).2

end OMA.S_mo_242450

open OMA.S_mo_242450

theorem OMA.solution : type_of% @OMA.S_mo_242450.main := by
  intro X inst
  constructor
  · intro hn F hF hne hc hconv
    let _ : NormalSpace X := hn
    let l : X → ℝ := fun x => Classical.choose ((hc x).exists_isLeast (hne x))
    let u : X → ℝ := fun x => Classical.choose ((hc x).exists_isGreatest (hne x))
    have hlo (x : X) : IsLeast (F x) (l x) := Classical.choose_spec ((hc x).exists_isLeast (hne x))
    have hup (x : X) : IsGreatest (F x) (u x) := Classical.choose_spec ((hc x).exists_isGreatest (hne x))
    have hlu (x : X) : l x ≤ u x := (hlo x).2 (hup x).1
    have hl : UpperSemicontinuous (fun x => Real.arctan (l x)) := by
      rw [upperSemicontinuous_iff_isOpen_preimage]
      intro t
      let G := (Real.arctan ⁻¹' Iio t)
      convert hF G (isOpen_Iio.preimage Real.continuous_arctan) using 1
      ext x
      change Real.arctan (l x) < t ↔ (F x ∩ G).Nonempty
      constructor
      · exact fun h => ⟨l x, (hlo x).1, h⟩
      · rintro ⟨a, ha, ht⟩
        exact (Real.arctan_mono ((hlo x).2 ha)).trans_lt ht
    have hu : LowerSemicontinuous (fun x => Real.arctan (u x)) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      let G := (Real.arctan ⁻¹' Ioi t)
      convert hF G (isOpen_Ioi.preimage Real.continuous_arctan) using 1
      ext x
      change t < Real.arctan (u x) ↔ (F x ∩ G).Nonempty
      constructor
      · exact fun h => ⟨u x, (hup x).1, h⟩
      · rintro ⟨a, ha, ht⟩
        exact ht.trans_le (Real.arctan_mono ((hup x).2 ha))
    obtain ⟨f, hf⟩ := insertion _ _ hl hu (fun x => Real.arctan_mono (hlu x))
      (fun x => by linarith [Real.arctan_lt_pi_div_two (l x), Real.pi_lt_four])
      (fun x => by linarith [Real.neg_pi_div_two_lt_arctan (u x), Real.pi_lt_four])
    have hr (x : X) : f x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨(Real.neg_pi_div_two_lt_arctan (l x)).trans_le (hf x).1,
        (hf x).2.trans_lt (Real.arctan_lt_pi_div_two (u x))⟩
    let lift (x : X) : Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨f x, hr x⟩
    refine ⟨⟨fun x => Real.tanOrderIso (lift x),
      Real.tanOrderIso.toHomeomorph.continuous_toFun.comp (f.continuous.subtype_mk hr)⟩, fun x => ?_⟩
    have hlow : Real.tanOrderIso.symm (l x) ≤ lift x := (hf x).1
    have hhigh : lift x ≤ Real.tanOrderIso.symm (u x) := (hf x).2
    have lower : l x ≤ Real.tanOrderIso (lift x) := by
      simpa using Real.tanOrderIso.monotone hlow
    have upper : Real.tanOrderIso (lift x) ≤ u x := by
      simpa using Real.tanOrderIso.monotone hhigh
    exact (hconv x).ordConnected.out (hlo x).1 (hup x).1 ⟨lower, upper⟩
  · intro select
    refine ⟨fun A B ha hb hd => ?_⟩
    classical
    let L (x : X) : ℝ := if x ∈ B then 1 else 0
    let U (x : X) : ℝ := if x ∈ A then 0 else 1
    let F (x : X) : Set ℝ := Icc (L x) (U x)
    have hle (x : X) : L x ≤ U x := by
      by_cases hx : x ∈ A
      · have hxb : x ∉ B := fun h => Set.disjoint_left.mp hd hx h
        simp [L, U, hx, hxb]
      · by_cases hxb : x ∈ B <;> simp [L, U, hx, hxb]
    have hF : LowerSemicontinuousSet F := by
      intro G hG
      refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
      rcases hx with ⟨v, hvf, hvG⟩
      by_cases hxa : x ∈ A
      · have hxb : x ∉ B := fun h => Set.disjoint_left.mp hd hxa h
        have hv : v = 0 := by simpa [F, L, U, hxa, hxb] using hvf
        refine ⟨Bᶜ, fun y hy => ⟨0, ?_, hv ▸ hvG⟩, hb.isOpen_compl, hxb⟩
        change y ∉ B at hy
        by_cases hya : y ∈ A <;> simp [F, L, U, hy, hya]
      · by_cases hxb : x ∈ B
        · have hv : v = 1 := by simpa [F, L, U, hxa, hxb] using hvf
          refine ⟨Aᶜ, fun y hy => ⟨1, ?_, hv ▸ hvG⟩, ha.isOpen_compl, hxa⟩
          change y ∉ A at hy
          by_cases hyb : y ∈ B <;> simp [F, L, U, hy, hyb]
        · refine ⟨Aᶜ ∩ Bᶜ, fun y hy => ⟨v, ?_, hvG⟩,
            ha.isOpen_compl.inter hb.isOpen_compl, ⟨hxa, hxb⟩⟩
          rcases hy with ⟨hya, hyb⟩
          change y ∉ A at hya
          change y ∉ B at hyb
          simpa [F, L, U, hya, hyb] using (by simpa [F, L, U, hxa, hxb] using hvf :
            v ∈ Icc (0 : ℝ) 1)
    obtain ⟨f, hf⟩ := select F hF (fun x => nonempty_Icc.mpr (hle x))
      (fun _ => isCompact_Icc) (fun _ => convex_Icc _ _)
    refine ⟨f ⁻¹' Iio (1/2 : ℝ), f ⁻¹' Ioi (1/2 : ℝ),
      isOpen_Iio.preimage f.continuous, isOpen_Ioi.preimage f.continuous, ?_, ?_, ?_⟩
    · intro x hx
      have hxb : x ∉ B := fun h => Set.disjoint_left.mp hd hx h
      have hval : f x = 0 := by simpa [F, L, U, hx, hxb] using hf x
      change f x < 1 / 2
      rw [hval]
      norm_num
    · intro x hx
      have hxa : x ∉ A := fun h => Set.disjoint_left.mp hd h hx
      have hval : f x = 1 := by simpa [F, L, U, hx, hxa] using hf x
      change 1 / 2 < f x
      rw [hval]
      norm_num
    · refine Set.disjoint_left.mpr fun x hx hy => ?_
      change f x < (1/2 : ℝ) at hx
      change (1/2 : ℝ) < f x at hy
      exact (not_lt_of_gt hx) hy
