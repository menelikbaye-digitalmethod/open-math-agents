import OMAStatements.S_mo_131698

/-!
Disproof of mo-131698.  Counterexample: `X` is the circle `ℝ / 4ℤ` with two 0-cells (the classes
of 0 and 2) and two 1-cells (the open arcs (0,2) and (2,4)); `X₀`, `X₁` are the two closed arcs
(contractible subcomplexes), `m = 2`.  The saturation `Y` is the union of `X₀ × X₁` and `X₁ × X₀`
and the sum map `(x, y) ↦ x + y` descends to a continuous map `Y / S₂ → ℝ / 4ℤ`.  The loop
`t ↦ [(2t, 2t + 2)]` of `Y / S₂` is mapped to `t ↦ 4t + 2`, which lifts to a non-closed path of
`ℝ`, so it is not null-homotopic.
-/

namespace OMA.P_mo_131698

open Topology Set Metric

instance fact4 : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

/-- The circle of length 4. -/
abbrev T : Type := AddCircle (4 : ℝ)

/-- The quotient map `ℝ → ℝ / 4ℤ`. -/
def q (x : ℝ) : T := (x : AddCircle (4 : ℝ))

lemma q_cont : Continuous q := AddCircle.continuous_mk' 4

lemma q_add (x y : ℝ) : q (x + y) = q x + q y := rfl

lemma q_four : q 4 = q 0 := by
  show ((4 : ℝ) : AddCircle (4 : ℝ)) = ((0 : ℝ) : AddCircle (4 : ℝ))
  rw [AddCircle.coe_period]; rfl

lemma q_inj {a x y : ℝ} (hx : x ∈ Ico a (a + 4)) (hy : y ∈ Ico a (a + 4)) (h : q x = q y) :
    x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).1 h

lemma q_inj0 {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 4) (hy : y ∈ Ico (0 : ℝ) 4) (h : q x = q y) :
    x = y :=
  q_inj (a := 0) (by simpa using hx) (by simpa using hy) h

/-- The representative in `[0, 4)`. -/
noncomputable def r (x : T) : ℝ := (AddCircle.equivIco 4 0 x : ℝ)

lemma q_r (x : T) : q (r x) = x := AddCircle.coe_equivIco

lemma r_mem (x : T) : r x ∈ Ico (0 : ℝ) 4 := by
  obtain ⟨h1, h2⟩ := (AddCircle.equivIco 4 0 x).2
  exact ⟨h1, by unfold r; linarith⟩

lemma r_q {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 4) : r (q y) = y :=
  q_inj0 (r_mem _) hy (q_r _)

lemma r_contAt {x : T} (hx : x ≠ q 0) : ContinuousAt r x :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 4 0 hx)

lemma norm1 (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  · exact norm_le_pi_norm v 0

lemma ball1 (v : Fin 1 → ℝ) : v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ -1 < v 0 ∧ v 0 < 1 := by
  rw [mem_ball_zero_iff, norm1, abs_lt]

lemma cball1 (v : Fin 1 → ℝ) : v ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ -1 ≤ v 0 ∧ v 0 ≤ 1 := by
  rw [mem_closedBall_zero_iff, norm1, abs_le]

lemma sphere1 (v : Fin 1 → ℝ) (hv : v ∈ sphere (0 : Fin 1 → ℝ) 1) : v 0 = -1 ∨ v 0 = 1 := by
  rw [mem_sphere_zero_iff_norm, norm1] at hv
  rcases abs_cases (v 0) with h | h
  · right; linarith
  · left; linarith

/-- Left endpoints of the two arcs. -/
def off (i : Fin 2) : ℝ := 2 * (i : ℕ)

lemma off_cases (i : Fin 2) : (i = 0 ∧ off i = 0) ∨ (i = 1 ∧ off i = 2) := by
  fin_cases i <;> simp [off]

lemma off_nonneg (i : Fin 2) : 0 ≤ off i := by
  rcases off_cases i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

lemma off_le (i : Fin 2) : off i ≤ 2 := by
  rcases off_cases i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

/-- The cells: two 0-cells and two 1-cells. -/
abbrev cell (n : ℕ) : Type := {_i : Fin 2 // n < 2}

/-- Characteristic map of a 0-cell. -/
noncomputable def e0 (a : ℝ) : PartialEquiv (Fin 0 → ℝ) T := PartialEquiv.single 0 (q a)

/-- Characteristic map of a 1-cell: the arc from `off i` to `off i + 2`. -/
noncomputable def e1 (i : Fin 2) : PartialEquiv (Fin 1 → ℝ) T where
  toFun v := q (v 0 + 1 + off i)
  invFun x := fun _ => r x - 1 - off i
  source := ball 0 1
  target := (fun v : Fin 1 → ℝ => q (v 0 + 1 + off i)) '' ball 0 1
  map_source' v hv := mem_image_of_mem _ hv
  map_target' := by
    rintro x ⟨v, hv, rfl⟩
    have h0 := off_nonneg i
    have h2 := off_le i
    rw [ball1] at hv
    rw [ball1, r_q ⟨by linarith, by linarith⟩]
    constructor <;> linarith
  left_inv' v hv := by
    have h0 := off_nonneg i
    have h2 := off_le i
    rw [ball1] at hv
    funext j
    rw [Fin.fin_one_eq_zero j, r_q ⟨by linarith, by linarith⟩]
    ring
  right_inv' x _ := by
    show q (r x - 1 - off i + 1 + off i) = x
    rw [show r x - 1 - off i + 1 + off i = r x by ring, q_r]

/-- All characteristic maps. -/
noncomputable def cmap : (n : ℕ) → cell n → PartialEquiv (Fin n → ℝ) T
  | 0, i => e0 (off i.1)
  | 1, i => e1 i.1
  | _ + 2, i => absurd i.2 (by omega)

lemma img_ball1 (i : Fin 2) : e1 i '' ball 0 1 = q '' Ioo (off i) (off i + 2) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [ball1] at hv
    exact ⟨v 0 + 1 + off i, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun _ => y - 1 - off i, ?_, ?_⟩
    · rw [ball1]; constructor <;> linarith [hy.1, hy.2]
    · show q (y - 1 - off i + 1 + off i) = q y
      ring_nf

lemma img_cball1 (i : Fin 2) : e1 i '' closedBall 0 1 = q '' Icc (off i) (off i + 2) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [cball1] at hv
    exact ⟨v 0 + 1 + off i, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun _ => y - 1 - off i, ?_, ?_⟩
    · rw [cball1]; constructor <;> linarith [hy.1, hy.2]
    · show q (y - 1 - off i + 1 + off i) = q y
      ring_nf

/-- The subset of `[0, 4)` parametrising an open cell. -/
def ival (n : ℕ) (i : Fin 2) : Set ℝ := if n = 0 then {off i} else Ioo (off i) (off i + 2)

lemma img_ival : ∀ (n : ℕ) (i : cell n), cmap n i '' ball 0 1 = q '' ival n i.1
  | 0, i => by
    show (fun _ => q (off i.1)) '' ball (0 : Fin 0 → ℝ) 1 = q '' {off i.1}
    rw [image_singleton, (nonempty_ball.2 one_pos).image_const]
  | 1, i => img_ball1 i.1
  | _ + 2, i => absurd i.2 (by omega)

lemma pt_mem (j : Fin 2) : q (off j) ∈ cmap 0 ⟨j, by norm_num⟩ '' ball 0 1 := by
  rw [img_ival]
  exact ⟨off j, rfl, rfl⟩

lemma pt_mem' (j : Fin 2) : q (off j) ∈ cmap 0 ⟨j, by norm_num⟩ '' closedBall 0 1 :=
  image_mono ball_subset_closedBall (pt_mem j)

lemma ival_sub (n : ℕ) (i : Fin 2) : ival n i ⊆ Ico (0 : ℝ) 4 := by
  intro x hx
  have h1 := off_nonneg i
  have h2 := off_le i
  unfold ival at hx
  split_ifs at hx
  · rw [show x = off i from hx]
    exact ⟨h1, by linarith⟩
  · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma ival_inj (n m : ℕ) (i j : Fin 2) (hn : n < 2) (hm : m < 2) (x : ℝ)
    (hx : x ∈ ival n i) (hy : x ∈ ival m j) : n = m ∧ i = j := by
  unfold ival at hx hy
  rcases off_cases i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;> rcases off_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
    split_ifs at hx hy with h1 h2 <;> simp only [mem_singleton_iff, mem_Ioo] at hx hy <;>
    first
    | exact ⟨by omega, rfl⟩
    | (exfalso; linarith)

lemma ival_disj (n : ℕ) (i : cell n) (m : ℕ) (j : cell m)
    (hne : (⟨n, i⟩ : Σ n, cell n) ≠ ⟨m, j⟩) : Disjoint (ival n i.1) (ival m j.1) := by
  obtain ⟨i, hn⟩ := i
  obtain ⟨j, hm⟩ := j
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨rfl, rfl⟩ := ival_inj n m i j hn hm x hx hy
  exact hne rfl

lemma cw_disj :
    (univ : Set (Σ n, cell n)).PairwiseDisjoint (fun ni ↦ cmap ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
  show Disjoint (cmap n i '' ball 0 1) (cmap m j '' ball 0 1)
  rw [img_ival, img_ival]
  exact disjoint_image_image fun x hx y hy h =>
    (ival_disj n i m j hne).ne_of_mem hx hy (q_inj0 (ival_sub _ _ hx) (ival_sub _ _ hy) h)

lemma cw_src : ∀ (n : ℕ) (i : cell n), (cmap n i).source = ball 0 1
  | 0, i => by
    show ({0} : Set (Fin 0 → ℝ)) = ball 0 1
    ext v
    simp [Subsingleton.elim v 0]
  | 1, i => rfl
  | _ + 2, i => absurd i.2 (by omega)

lemma cw_cont : ∀ (n : ℕ) (i : cell n), ContinuousOn (cmap n i) (closedBall 0 1)
  | 0, i => continuousOn_const
  | 1, i => by
    show ContinuousOn (fun v : Fin 1 → ℝ => q (v 0 + 1 + off i.1)) _
    exact (q_cont.comp (by fun_prop)).continuousOn
  | _ + 2, i => absurd i.2 (by omega)

lemma cw_cont_symm : ∀ (n : ℕ) (i : cell n), ContinuousOn (cmap n i).symm (cmap n i).target
  | 0, i => continuousOn_const
  | 1, i => by
    rintro x ⟨v, hv, rfl⟩
    rw [ball1] at hv
    have h1 := off_nonneg i.1
    have h2 := off_le i.1
    have hne : q (v 0 + 1 + off i.1) ≠ q 0 := fun h => by
      have := q_inj0 ⟨by linarith, by linarith⟩ ⟨le_refl _, by norm_num⟩ h
      linarith
    have : ContinuousAt (fun x : T => (fun _ : Fin 1 => r x - 1 - off i.1))
        (q (v 0 + 1 + off i.1)) :=
      continuousAt_pi.2 fun _ => ((r_contAt hne).sub continuousAt_const).sub continuousAt_const
    exact this.continuousWithinAt
  | _ + 2, i => absurd i.2 (by omega)

lemma q_mem_pts (y : ℝ) (hy : y = 0 ∨ y = 2 ∨ y = 4) :
    q y ∈ ⋃ (m < 1) (j : cell m), cmap m j '' closedBall 0 1 := by
  simp only [mem_iUnion]
  rcases hy with rfl | rfl | rfl
  · exact ⟨0, one_pos, ⟨0, by norm_num⟩, by simpa [off] using pt_mem' 0⟩
  · exact ⟨0, one_pos, ⟨1, by norm_num⟩, by simpa [off] using pt_mem' 1⟩
  · exact ⟨0, one_pos, ⟨0, by norm_num⟩, by simpa [off, q_four] using pt_mem' 0⟩

lemma cw_mapsTo : ∀ (n : ℕ) (i : cell n),
    MapsTo (cmap n i) (sphere 0 1) (⋃ (m < n) (j : cell m), cmap m j '' closedBall 0 1)
  | 0, i => by
    intro v hv
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv
    exact absurd hv (by norm_num)
  | 1, i => by
    intro v hv
    show q (v 0 + 1 + off i.1) ∈ _
    apply q_mem_pts
    rcases sphere1 v hv with h | h <;> rcases off_cases i.1 with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
      rw [h, h'] <;> norm_num
  | _ + 2, i => absurd i.2 (by omega)

lemma cw_union : ⋃ (n : ℕ) (j : cell n), cmap n j '' closedBall 0 1 = (univ : Set T) := by
  refine eq_univ_of_forall fun x => ?_
  simp only [mem_iUnion]
  have hr := r_mem x
  rcases le_or_gt (r x) 2 with h | h
  · refine ⟨1, ⟨0, by norm_num⟩, ?_⟩
    show x ∈ e1 0 '' closedBall 0 1
    rw [img_cball1]
    exact ⟨r x, ⟨by simpa [off] using hr.1, by simpa [off] using h⟩, q_r x⟩
  · refine ⟨1, ⟨1, by norm_num⟩, ?_⟩
    show x ∈ e1 1 '' closedBall 0 1
    rw [img_cball1]
    exact ⟨r x, ⟨by simpa [off] using h.le, by norm_num [off]; linarith [hr.2]⟩, q_r x⟩

lemma cw_ev : ∀ᶠ n in Filter.atTop, IsEmpty (cell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn => ⟨fun i => absurd i.2 (by omega)⟩⟩

noncomputable instance cw : CWComplex (univ : Set T) :=
  CWComplex.mkFinite univ cell cmap cw_ev (fun _ => inferInstance) cw_src cw_cont cw_cont_symm
    cw_disj cw_mapsTo cw_union

/-- Cells of the arc `i`. -/
def Icell (i : Fin 2) (n : ℕ) : Set (cell n) := {j | n = 0 ∨ j.1 = i}

lemma sub_union (i : Fin 2) :
    (∅ : Set T) ∪ ⋃ (n : ℕ) (j : Icell i n), cmap n j '' ball 0 1 =
      q '' Icc (off i) (off i + 2) := by
  rw [empty_union]
  ext x
  simp only [mem_iUnion]
  have h0 := off_cases i
  constructor
  · rintro ⟨n, ⟨j, hj⟩, hx⟩
    rw [img_ival] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    unfold ival at hy
    split_ifs at hy with hn
    · rw [show y = off j.1 from hy]
      rcases off_cases j.1 with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases h0 with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e, e']
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨4, by norm_num, q_four⟩
      · exact ⟨2, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
    · have hji : j.1 = i := hj.resolve_left hn
      rw [hji] at hy
      exact ⟨y, Ioo_subset_Icc_self hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le hy.1 with e | e
    · refine ⟨0, ⟨⟨i, by norm_num⟩, Or.inl rfl⟩, ?_⟩
      rw [← e]
      exact pt_mem i
    rcases eq_or_lt_of_le hy.2 with e2 | e2
    · rcases h0 with ⟨-, e'⟩ | ⟨-, e'⟩
      · refine ⟨0, ⟨⟨1, by norm_num⟩, Or.inl rfl⟩, ?_⟩
        have h4 : q y = q (off 1) := by
          rw [e2, e', show off 1 = 2 by norm_num [off]]; norm_num
        rw [h4]
        exact pt_mem 1
      · refine ⟨0, ⟨⟨0, by norm_num⟩, Or.inl rfl⟩, ?_⟩
        have h4 : q y = q (off 0) := by
          rw [e2, e', show off 0 = 0 by norm_num [off], ← q_four]; norm_num
        rw [h4]
        exact pt_mem 0
    · refine ⟨1, ⟨⟨i, by norm_num⟩, Or.inr rfl⟩, ?_⟩
      rw [img_ival]
      exact ⟨y, by rw [ival, if_neg one_ne_zero]; exact ⟨e, e2⟩, rfl⟩

/-- The closed arc from `off i` to `off i + 2` as a subcomplex. -/
noncomputable def Esub (i : Fin 2) : CWComplex.Subcomplex (univ : Set T) where
  carrier := q '' Icc (off i) (off i + 2)
  I := Icell i
  closed' := (isCompact_Icc.image q_cont).isClosed
  union' := sub_union i

lemma Esc (i : Fin 2) :
    IsSimplyConnected ((Esub i : CWComplex.Subcomplex (univ : Set T)) : Set T) := by
  have h0 := off_nonneg i
  have h2 := off_le i
  have hg : IsClosedEmbedding (fun y : Icc (off i) (off i + 2) => q y.1) :=
    (q_cont.comp continuous_subtype_val).isClosedEmbedding fun a b h =>
      Subtype.ext (q_inj (a := off i) ⟨a.2.1, by linarith [a.2.2]⟩ ⟨b.2.1, by linarith [b.2.2]⟩ h)
  have hsc : SimplyConnectedSpace (Icc (off i) (off i + 2)) := by
    have : ContractibleSpace (Icc (off i) (off i + 2)) :=
      (convex_Icc _ _).contractibleSpace ⟨off i, by constructor <;> linarith⟩
    infer_instance
  have h1 : IsSimplyConnected (univ : Set (Icc (off i) (off i + 2))) :=
    (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace_iff.2 hsc
  have h3 := hg.isEmbedding.isSimplyConnected_image.2 h1
  have e : (fun y : Icc (off i) (off i + 2) => q y.1) '' univ = q '' Icc (off i) (off i + 2) := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, trivial, rfl⟩
  rw [e] at h3
  exact h3

/-- The family of the two arcs. -/
abbrev Efam : Fin 2 → Set T := fun i => ((Esub i : CWComplex.Subcomplex (univ : Set T)) : Set T)

lemma mem_arc (i : Fin 2) (y : ℝ) (h1 : off i ≤ y) (h2 : y ≤ off i + 2) : q y ∈ Efam i :=
  ⟨y, ⟨h1, h2⟩, rfl⟩

/-- The quotient `Y / S₂`. -/
abbrev Q : Type := Quotient (OMA.S_mo_131698.permSetoid Efam)

/-- The sum map on `Y / S₂`. -/
def F : Q → T := Quotient.lift (fun y : OMA.S_mo_131698.saturation Efam => y.1 0 + y.1 1) (by
  rintro y z ⟨σ, h⟩
  show y.1 0 + y.1 1 = z.1 0 + z.1 1
  rw [h 0, h 1]
  have := Equiv.sum_comp σ y.1
  simpa [Fin.sum_univ_two] using this.symm)

lemma F_cont : Continuous F :=
  Continuous.quotient_lift
    (((continuous_apply 0).comp continuous_subtype_val).add
      ((continuous_apply 1).comp continuous_subtype_val)) _

/-- The point `(2t, 2t + 2)` of `X₀ × X₁`. -/
def g0 (t : unitInterval) : OMA.S_mo_131698.saturation Efam :=
  ⟨![q (2 * t), q (2 * t + 2)], 1, fun i => by
    have h0 := t.2.1
    have h1 := t.2.2
    fin_cases i
    · exact mem_arc 0 _ (by simp [off]; linarith) (by simp [off]; linarith)
    · exact mem_arc 1 _ (by simp [off]; linarith) (by simp [off]; linarith)⟩

lemma g0_cont : Continuous g0 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact q_cont.comp (by fun_prop)
  · exact q_cont.comp (by fun_prop)

lemma g0_end : (⟦g0 1⟧ : Q) = ⟦g0 0⟧ := by
  refine Quotient.sound ⟨Equiv.swap 0 1, fun i => ?_⟩
  fin_cases i
  · show q (2 * (0 : ℝ)) = q (2 * (1 : ℝ) + 2)
    rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * 1 + 2 = 4 by norm_num, q_four]
  · show q (2 * (0 : ℝ) + 2) = q (2 * (1 : ℝ))
    norm_num

lemma F_g0 (t : unitInterval) : F ⟦g0 t⟧ = q (4 * t + 2) := by
  show q (2 * t) + q (2 * t + 2) = q (4 * t + 2)
  rw [← q_add]; ring_nf

/-- The loop `t ↦ [(2t, 2t + 2)]`. -/
def loop : Path (⟦g0 0⟧ : Q) ⟦g0 0⟧ where
  toFun t := ⟦g0 t⟧
  continuous_toFun := continuous_quotient_mk'.comp g0_cont
  source' := rfl
  target' := g0_end

lemma cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (4 : ℝ)

lemma notSC : ¬ SimplyConnectedSpace Q := by
  intro hsc
  have hom : (loop.map F_cont).Homotopic ((Path.refl _).map F_cont) :=
    (SimplyConnectedSpace.paths_homotopic loop (Path.refl _)).map ⟨F, F_cont⟩
  have h₀ : (loop.map F_cont).toContinuousMap 0 = q 2 := by
    show F ⟦g0 0⟧ = q 2
    rw [F_g0]; norm_num
  have h₁ : ((Path.refl (⟦g0 0⟧ : Q)).map F_cont).toContinuousMap 0 = q 2 := by
    show F ⟦g0 0⟧ = q 2
    rw [F_g0]; norm_num
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hom (2 : ℝ) h₀ h₁
  have e1 : (⟨fun t : unitInterval => 4 * (t : ℝ) + 2, by fun_prop⟩ : C(unitInterval, ℝ)) =
      cov.liftPath _ 2 h₀ :=
    (cov.eq_liftPath_iff' h₀).mpr ⟨funext fun t => (F_g0 t).symm, by simp⟩
  have e2 : (ContinuousMap.const unitInterval (2 : ℝ)) = cov.liftPath _ 2 h₁ :=
    (cov.eq_liftPath_iff' h₁).mpr ⟨funext fun t => h₁.symm, rfl⟩
  rw [← e1, ← e2] at key
  norm_num at key

end OMA.P_mo_131698

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131698.main) := by
  intro h
  exact OMA.P_mo_131698.notSC (h OMA.P_mo_131698.T 2 OMA.P_mo_131698.Esub OMA.P_mo_131698.Esc)
