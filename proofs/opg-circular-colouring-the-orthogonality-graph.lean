import OMAStatements.S_opg_circular_colouring_the_orthogonality_graph

open scoped Matrix RealInnerProductSpace
open Matrix

namespace OrthogonalCircular

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev XY := Fin 2 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def normal (a : XY) : V := WithLp.toLp 2 ![a 0, a 1, 1]

def planar (a x : XY) : V :=
  WithLp.toLp 2 ![x 0, x 1, -(a 0 * x 0 + a 1 * x 1)]

/-- Transport planar coordinates to an orthogonal vector in the next plane. -/
def advance (a b : XY) : M :=
  !![-b 1 * a 0, -(1 + b 1 * a 1); 1 + b 0 * a 0, b 0 * a 1]

def loop (a b : XY) : M :=
  advance a a * (advance b a * (advance b b * advance a b))

def oddLoop (a b c : XY) (n : ℕ) : M :=
  advance a a * ((loop a b) ^ n * loop a c)

def tr (A : M) : ℝ := A 0 0 + A 1 1

def discr (A : M) : ℝ := tr A ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0)

def Stable (A : M) : Prop := 0 < tr A ∧ 0 < discr A ∧ A 0 1 ≠ 0

lemma matVec0 (A : M) (x : XY) :
    (A *ᵥ x) 0 = A 0 0 * x 0 + A 0 1 * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma matVec1 (A : M) (x : XY) :
    (A *ᵥ x) 1 = A 1 0 * x 0 + A 1 1 * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma stable_eigen {A : M} (h : Stable A) :
    ∃ (x : XY) (r : ℝ), x ≠ 0 ∧ 0 < r ∧ A *ᵥ x = r • x := by
  let r := (tr A + Real.sqrt (discr A)) / 2
  let x : XY := ![A 0 1, r - A 0 0]
  have hrs := Real.sq_sqrt h.2.1.le
  have hc : r ^ 2 - tr A * r + (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
    have H := hrs
    nth_rw 2 [discr] at H
    dsimp [r]
    nlinarith only [H]
  refine ⟨x, r, ?_, ?_, ?_⟩
  · intro H
    exact h.2.2 (congrFun H 0)
  · dsimp [r]
    linarith [h.1, Real.sqrt_nonneg (discr A)]
  · funext i
    fin_cases i
    · change (A *ᵥ x) 0 = (r • x) 0
      rw [matVec0]
      simp [x]
      ring
    · change (A *ᵥ x) 1 = (r • x) 1
      rw [matVec1]
      simp [x]
      unfold tr at hc
      nlinarith only [hc]

lemma dot_normal (a x : XY) : inner ℝ (normal a) (planar a x) = 0 := by
  rw [PiLp.inner_apply]
  simp [normal, planar, Fin.sum_univ_three, RCLike.inner_apply]
  ring

lemma dot_advance (a b x : XY) :
    inner ℝ (planar a x) (planar b (advance a b *ᵥ x)) = 0 := by
  rw [PiLp.inner_apply]
  simp [planar, matVec0, matVec1, advance, Fin.sum_univ_three, RCLike.inner_apply]
  ring

lemma planar_smul (a x : XY) (r : ℝ) :
    planar a (r • x) = r • planar a x := by
  ext i
  fin_cases i <;> simp [planar]; ring

lemma planar_nonzero (a : XY) {x : XY} (hx : x ≠ 0) : planar a x ≠ 0 := by
  intro h
  apply hx
  funext i
  fin_cases i
  · exact congrArg (fun z : V => z 0) h
  · exact congrArg (fun z : V => z 1) h

lemma normal_ne_zero (a : XY) : normal a ≠ 0 := by
  intro h
  have := congrArg (fun z : V => z 2) h
  change (1 : ℝ) = 0 at this
  norm_num at this

lemma loop_zero (v : XY) :
    loop 0 v = !![1 + v 1 ^ 2, -(v 0 * v 1); -(v 0 * v 1), 1 + v 0 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loop, advance, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma diag_power (s : ℝ) (n : ℕ) :
    (loop 0 ![s, 0]) ^ n = !![1, 0; 0, (1 + s ^ 2) ^ n] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, loop_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma odd_loop_formula (s : ℝ) (n : ℕ) :
    let T := (1 + s ^ 2) ^ n
    oddLoop 0 ![s, 0] ![s, s] n =
      !![T * s ^ 2, -T * (1 + s ^ 2); 1 + s ^ 2, -(s ^ 2)] := by
  dsimp [oddLoop]
  rw [diag_power, loop_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [advance, Matrix.mul_apply, Fin.sum_univ_two, show 1 + s ^ 2 ≠ 0 by positivity] <;> ring

/-- Repetition amplifies one coordinate until the odd walk admits a positive eigenvalue. -/
lemma exists_stable_loop {s : ℝ} (hs : 0 < s) :
    ∃ n : ℕ, Stable (oddLoop 0 ![s, 0] ![s, s] n) := by
  let bound := max 2 (16 * (1 + 2 * s ^ 2) / s ^ 4)
  have hbase : 1 < 1 + s ^ 2 := by nlinarith
  have htend := tendsto_pow_atTop_atTop_of_one_lt hbase
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop bound).exists
  let T := (1 + s ^ 2) ^ n
  have ht : 2 < T := lt_of_le_of_lt (le_max_left _ _) hn
  have hp : 0 < s ^ 4 := pow_pos hs 4
  have hb : 16 * (1 + 2 * s ^ 2) < T * s ^ 4 :=
    (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hT : 0 < T := by linarith
  refine ⟨n, ?_⟩
  rw [odd_loop_formula]
  change Stable (!![T * s ^ 2, -T * (1 + s ^ 2); 1 + s ^ 2, -(s ^ 2)])
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have hsq : T ^ 2 < 4 * (T - 1) ^ 2 := by
    nlinarith only [mul_pos (show 0 < T - 2 by linarith) (show 0 < 3 * T - 2 by linarith)]
  have ha := mul_lt_mul_of_pos_right hsq hp
  have hc := mul_lt_mul_of_pos_right hb hT
  constructor
  · change 0 < T * s ^ 2 - s ^ 2
    nlinarith only [mul_pos (show 0 < T - 1 by linarith) hs2]
  constructor
  · simp [discr, tr]
    nlinarith only [ha, hc]
  · change -T * (1 + s ^ 2) ≠ 0
    exact mul_ne_zero (neg_ne_zero.mpr hT.ne') (by positivity)

end OrthogonalCircular
namespace OrthogonalCircular

open Set Metric Filter
open scoped Topology
open OMA.S_opg_circular_colouring_the_orthogonality_graph

abbrev Sphere := Metric.sphere (0 : V) 1
abbrev Isometry := V ≃ₗᵢ[ℝ] V

lemma norm_vertex (x : Sphere) : ‖x.val‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using x.property

lemma north_norm : ‖normal (0 : XY)‖ = 1 := by
  have hh : normal (0 : XY) = WithLp.toLp 2 (Pi.single (2 : Fin 3) (1 : ℝ)) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [normal]
  rw [hh, PiLp.norm_toLp_single]
  simp

noncomputable def vertex (x : V) (hx : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, by
    have hpos := norm_pos_iff.mpr hx
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩

lemma vertex_smul (r : ℝ) (hr : 0 < r) (x : V) (hx : x ≠ 0)
    (hscaled : r • x ≠ 0) : vertex (r • x) hscaled = vertex x hx := by
  apply Subtype.ext
  change ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← mul_smul]
  congr 1
  field_simp [hr.ne', (norm_pos_iff.mpr hx).ne']

lemma vertex_of_unit (x : Sphere) (hx : x.val ≠ 0) : vertex x.val hx = x := by
  apply Subtype.ext
  change ‖x.val‖⁻¹ • x.val = x.val
  simp [norm_vertex x]

lemma adj_vertex (x y : V) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : inner ℝ x y = 0) : orthoGraph.Adj (vertex x hx) (vertex y hy) := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  have he : inner ℝ (vertex x hx).val (vertex y hy).val = 0 := by
    simp [vertex, inner_smul_left, inner_smul_right, h]
  refine ⟨?_, Or.inl he⟩
  intro hh
  rw [hh] at he
  have hn := norm_vertex (vertex y hy)
  have hs : inner ℝ (vertex y hy).val (vertex y hy).val = ‖(vertex y hy).val‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  rw [hn] at hs
  linarith

lemma exists_somewhere_dense {p : ℕ} (f : Sphere → Fin p) :
    ∃ col : Fin p, (interior (closure {x | f x = col})).Nonempty := by
  classical
  by_contra H
  push Not at H
  have ha (i : Fin p) : IsNowhereDense {x | f x = i} :=
    H i
  have hmeagre := isMeagre_iUnion fun i => (ha i).isMeagre
  have hu : (⋃ i : Fin p, {x : Sphere | f x = i}) = univ := by
    ext x
    simp
  rw [hu] at hmeagre
  exact not_isMeagre_of_isOpen isOpen_univ
    ⟨⟨normal 0, by simpa [Metric.mem_sphere, dist_zero_right] using north_norm⟩, mem_univ _⟩ hmeagre

noncomputable def normDir (R : Isometry) (a : XY) : Sphere :=
  vertex (R (normal a)) (by simpa using normal_ne_zero a)

noncomputable def slope (R : Isometry) (x : Sphere) : XY :=
  fun i => (R.symm x.val) (Fin.castLE (by decide : 2 ≤ 3) i) / (R.symm x.val) 2

lemma normal_continuous : Continuous normal := by
  unfold normal
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma normDir_continuous (R : Isometry) : Continuous (normDir R) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun a => R (normal a)) := R.continuous.comp normal_continuous
  exact (h.norm.inv₀ (fun a => norm_ne_zero_iff.mpr (by simpa using normal_ne_zero a))).smul h

lemma slope_continuousAt (R : Isometry) (x : Sphere) (hx : (R.symm x.val) 2 ≠ 0) :
    ContinuousAt (slope R) x := by
  apply continuousAt_pi.2
  intro i
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _).comp (R.symm.continuous.comp continuous_subtype_val)).continuousAt.div
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _).comp (R.symm.continuous.comp continuous_subtype_val)).continuousAt hx

lemma dir_coord_positive (R : Isometry) (a : XY) : 0 < (R.symm (normDir R a).val) 2 := by
  change 0 < (R.symm (‖R (normal a)‖⁻¹ • R (normal a))) 2
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
  change 0 < ‖R (normal a)‖⁻¹ * 1
  have hr : R (normal a) ≠ 0 := by simpa using normal_ne_zero a
  positivity

lemma slope_dir (R : Isometry) (a : XY) : slope R (normDir R a) = a := by
  have hp : ‖R (normal a)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by simpa using normal_ne_zero a)
  funext i
  unfold slope
  change (R.symm (‖R (normal a)‖⁻¹ • R (normal a))) _ /
    (R.symm (‖R (normal a)‖⁻¹ • R (normal a))) _ = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
  fin_cases i
  · change (‖R (normal a)‖⁻¹ * a 0) / (‖R (normal a)‖⁻¹ * 1) = a 0
    field_simp
  · change (‖R (normal a)‖⁻¹ * a 1) / (‖R (normal a)‖⁻¹ * 1) = a 1
    field_simp

lemma dir_slope (R : Isometry) (x : Sphere) (hx : 0 < (R.symm x.val) 2) :
    normDir R (slope R x) = x := by
  let w := R.symm x.val
  let c := w 2
  have hc : 0 < c := hx
  have e : normal (slope R x) = c⁻¹ • w := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change w 0 / c = c⁻¹ * w 0
      ring
    · change w 1 / c = c⁻¹ * w 1
      ring
    · change 1 = c⁻¹ * c
      exact (inv_mul_cancel₀ hc.ne').symm
  have e₁ : R (normal (slope R x)) = c⁻¹ • x.val := by rw [e, map_smul]; simp [w]
  have hne : x.val ≠ 0 := by
    intro hz
    have := norm_vertex x
    simp [hz] at this
  unfold normDir
  apply Subtype.ext
  change ‖R (normal (slope R x))‖⁻¹ • R (normal (slope R x)) = x.val
  rw [e₁]
  have hscaled : c⁻¹ • x.val ≠ 0 := smul_ne_zero (inv_ne_zero hc.ne') hne
  exact congrArg Subtype.val ((vertex_smul _ (inv_pos.mpr hc) x.val hne hscaled).trans (vertex_of_unit x hne))

lemma slope_closure {R : Isometry} {S : Set Sphere} {a : XY}
    (ha : normDir R a ∈ closure S) :
    a ∈ closure ((normDir R) ⁻¹' S) := by
  rw [mem_closure_iff_nhds] at ha ⊢
  intro T ht
  let x := normDir R a
  have hpos := dir_coord_positive R a
  have hz : Continuous (fun y : Sphere => (R.symm y.val) 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _).comp (R.symm.continuous.comp continuous_subtype_val)
  have hn : {y : Sphere | 0 < (R.symm y.val) 2} ∈ 𝓝 x :=
    (isOpen_lt continuous_const hz).mem_nhds hpos
  have hτ : (slope R) ⁻¹' T ∈ 𝓝 x :=
    (slope_continuousAt R x hpos.ne').preimage_mem_nhds (by simpa [x, slope_dir] using ht)
  obtain ⟨y, ⟨hy, hyt⟩, hyS⟩ := ha _ (inter_mem hn hτ)
  exact ⟨slope R y, hyt, by simpa only [mem_preimage, dir_slope R y hy] using hyS⟩

lemma advance_continuous {X : Type*} [TopologicalSpace X] {a b : X → XY}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => advance (a x) (b x)) := by
  have ha₀ := (continuous_apply 0).comp ha
  have ha₁ := (continuous_apply 1).comp ha
  have hb₀ := (continuous_apply 0).comp hb
  have hb₁ := (continuous_apply 1).comp hb
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [advance] <;> fun_prop

lemma odd_loop_continuous (n : ℕ) :
    Continuous (fun (p : XY × XY × XY) => oddLoop p.1 p.2.1 p.2.2 n) := by
  have hA : Continuous (fun (p : XY × XY × XY) => p.1) := continuous_fst
  have hB : Continuous (fun (p : XY × XY × XY) => p.2.1) := continuous_fst.comp continuous_snd
  have hC : Continuous (fun (p : XY × XY × XY) => p.2.2) := continuous_snd.comp continuous_snd
  simp only [oddLoop, loop]
  repeat' first | apply Continuous.mul | apply Continuous.pow | apply advance_continuous | assumption

lemma stable_open (n : ℕ) : IsOpen {p : XY × XY × XY | Stable (oddLoop p.1 p.2.1 p.2.2 n)} := by
  let g := fun p : XY × XY × XY => oddLoop p.1 p.2.1 p.2.2 n
  have hg : Continuous g := odd_loop_continuous n
  have hc (i j : Fin 2) : Continuous (fun p => g p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hg)
  have ht : Continuous (fun p => tr (g p)) := (hc 0 0).add (hc 1 1)
  have hd : Continuous (fun p => discr (g p)) := by
    unfold discr
    exact (ht.pow 2).sub (continuous_const.mul (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))))
  exact (isOpen_lt continuous_const ht).inter
    ((isOpen_lt continuous_const hd).inter (isOpen_ne_fun (hc 0 1) continuous_const))

/-- The Baire category theorem supplies a dense color class on an open patch.
The positive-eigenvalue condition is open, so the three normals can be chosen from that class. -/
lemma stable_monochrome {p : ℕ} (f : Sphere → Fin p) :
    ∃ (R : Isometry) (col : Fin p) (a b c : XY) (n : ℕ),
      f (normDir R a) = col ∧ f (normDir R b) = col ∧ f (normDir R c) = col ∧
      Stable (oddLoop a b c n) := by
  obtain ⟨c, z, hz⟩ := exists_somewhere_dense f
  let R : Isometry := (ℝ ∙ (normal 0 - z.val))ᗮ.reflection
  have hR : R (normal 0) = z.val :=
    Submodule.reflection_sub (north_norm.trans (norm_vertex z).symm)
  have hzero : normDir R 0 = z := by
    apply Subtype.ext
    change ‖R (normal 0)‖⁻¹ • R (normal 0) = z.val
    simp [hR, norm_vertex z]
  let U : Set XY := normDir R ⁻¹' interior (closure {x : Sphere | f x = c})
  have hU : IsOpen U := isOpen_interior.preimage (normDir_continuous R)
  have hU0 : (0 : XY) ∈ U := by simpa [U, hzero] using hz
  let path (t : ℝ) : XY × XY × XY := (0, ![t, 0], ![t, t])
  have hpath : Continuous path := by
    apply continuous_const.prodMk
    apply Continuous.prodMk
    all_goals
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
  have hzv : (![0, 0] : XY) = 0 := by
    funext i
    fin_cases i <;> rfl
  have hloc : path ⁻¹' (U ×ˢ (U ×ˢ U)) ∈ 𝓝 (0 : ℝ) :=
    ((hU.prod (hU.prod hU)).preimage hpath).mem_nhds (by simpa [path, hzv] using
      (show (0 : XY) ∈ U ∧ (0 : XY) ∈ U ∧ (0 : XY) ∈ U from ⟨hU0, hU0, hU0⟩))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htu : path t ∈ U ×ˢ (U ×ˢ U) := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith)
  obtain ⟨n, hn⟩ := exists_stable_loop ht
  let S : Set XY := normDir R ⁻¹' {x : Sphere | f x = c}
  have subset : U ⊆ closure S := fun a ha => slope_closure (interior_subset ha)
  have hs : path t ∈ closure (S ×ˢ (S ×ˢ S)) := by
    rw [closure_prod_eq, closure_prod_eq]
    exact ⟨subset htu.1, subset htu.2.1, subset htu.2.2⟩
  obtain ⟨q, hq, hqs⟩ := (mem_closure_iff_nhds.mp hs) _
    ((stable_open n).mem_nhds hn)
  exact ⟨R, c, q.1, q.2.1, q.2.2, n, hqs.1, hqs.2.1, hqs.2.2, hq⟩

end OrthogonalCircular
namespace OrthogonalCircular

open OMA.S_opg_circular_colouring_the_orthogonality_graph

def shifted {p : ℕ} (d e : Fin p) : ℤ := ((d : ℤ) - e) % p

def sector {p : ℕ} (q : ℕ) (c d : Fin p) : Bool :=
  decide (shifted d c < (2 : ℤ) * q)

lemma shifted_sub {p : ℕ} (i j c : Fin p) :
    (shifted i c - shifted j c) % p = shifted i j := by
  unfold shifted
  rw [← Int.sub_emod]
  congr 1
  ring

/-- Below ratio four, the neighbors of any one hue split into two independent sectors. -/
lemma sector_neq {p q : ℕ} {f : Sphere → Fin p}
    (hf : IsCircularColoring orthoGraph p q f) (hpq : p < 4 * q)
    (c : Fin p) {x y : Sphere} (hxy : orthoGraph.Adj x y)
    (hx : (q : ℤ) ≤ shifted (f x) c ∧ shifted (f x) c ≤ (p : ℤ) - q)
    (hy : (q : ℤ) ≤ shifted (f y) c ∧ shifted (f y) c ≤ (p : ℤ) - q) :
    sector q c (f x) ≠ sector q c (f y) := by
  have hnear (i j : ℤ) (hi : (q : ℤ) ≤ i ∧ i ≤ (p : ℤ) - q)
      (hj : (q : ℤ) ≤ j ∧ j ≤ (p : ℤ) - q) (hij : j ≤ i)
      (h : decide (i < (2 : ℤ) * q) = decide (j < (2 : ℤ) * q)) :
      (i - j) % (p : ℤ) < q := by
    have hpq' : (p : ℤ) < 4 * (q : ℤ) := by exact_mod_cast hpq
    have hsame : (i < (2 : ℤ) * q) ↔ (j < (2 : ℤ) * q) := by
      exact decide_eq_decide.mp h
    have hb : i - j < q := by
      by_cases hc : i < (2 : ℤ) * q
      · omega
      · have hd : ¬ j < (2 : ℤ) * q := fun hh => hc (hsame.mpr hh)
        omega
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact hb
  intro h
  unfold sector at h
  rcases le_total (shifted (f y) c) (shifted (f x) c) with hle | hle
  · have hbad := hnear _ _ hx hy hle h
    rw [shifted_sub] at hbad
    exact not_lt_of_ge (hf x y hxy).1 hbad
  · have hbad := hnear _ _ hy hx hle h.symm
    rw [shifted_sub] at hbad
    exact not_lt_of_ge (hf y x (hxy.symm)).1 hbad

lemma rotated_normal_ne (R : Isometry) (a : XY) : R (normal a) ≠ 0 := by
  simpa using normal_ne_zero a

lemma rotated_planar_ne (R : Isometry) (a : XY) {x : XY} (hx : x ≠ 0) :
    R (planar a x) ≠ 0 := by simpa using planar_nonzero a hx

noncomputable def bit {p : ℕ} (R : Isometry) (q : ℕ) (f : Sphere → Fin p)
    (col : Fin p) (a x : XY) : Bool := by
  classical
  exact if h : x = 0 then false
    else sector q col (f (vertex (R (planar a x)) (rotated_planar_ne R a h)))

lemma bit_smul {p q : ℕ} (R : Isometry) (f : Sphere → Fin p) (col : Fin p)
    (a x : XY) (hx : x ≠ 0) (r : ℝ) (hr : 0 < r) :
    bit R q f col a (r • x) = bit R q f col a x := by
  classical
  rw [bit, dif_neg (smul_ne_zero hr.ne' hx), bit, dif_neg hx]
  apply congrArg (fun y => sector q col (f y))
  apply Subtype.ext
  have h : R (planar a (r • x)) = r • R (planar a x) := by rw [planar_smul, map_smul]
  change ‖R (planar a (r • x))‖⁻¹ • R (planar a (r • x)) = ‖R (planar a x)‖⁻¹ • R (planar a x)
  rw [h]
  exact congrArg Subtype.val (vertex_smul r hr _ (rotated_planar_ne R a hx)
    (smul_ne_zero hr.ne' (rotated_planar_ne R a hx)))

lemma bit_advance {p q : ℕ} {f : Sphere → Fin p}
    (hf : IsCircularColoring orthoGraph p q f) (hpq : p < 4 * q)
    (R : Isometry) (col : Fin p) {a b x : XY}
    (ha : f (normDir R a) = col) (hb : f (normDir R b) = col)
    (hx : x ≠ 0) (hy : advance a b *ᵥ x ≠ 0) :
    bit R q f col a x ≠ bit R q f col b (advance a b *ᵥ x) := by
  classical
  rw [bit, dif_neg hx, bit, dif_neg hy]
  let xv := vertex (R (planar a x)) (rotated_planar_ne R a hx)
  let yv := vertex (R (planar b (advance a b *ᵥ x))) (rotated_planar_ne R b hy)
  have hxy : orthoGraph.Adj xv yv := by
    apply adj_vertex
    rw [R.inner_map_map, dot_advance]
  have hax : orthoGraph.Adj xv (normDir R a) := by
    suffices h : orthoGraph.Adj (normDir R a) xv from h.symm
    apply adj_vertex
    rw [R.inner_map_map, dot_normal]
  have hby : orthoGraph.Adj yv (normDir R b) := by
    suffices h : orthoGraph.Adj (normDir R b) yv from h.symm
    apply adj_vertex
    rw [R.inner_map_map, dot_normal]
  apply sector_neq hf hpq col hxy
  · simpa only [ha, shifted] using hf _ _ hax
  · simpa only [hb, shifted] using hf _ _ hby

lemma even_bools {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma mulVec_input_nonzero {A : M} {x : XY} (h : A *ᵥ x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (Matrix.mulVec_zero A)

lemma loop_bit {p q : ℕ} {f : Sphere → Fin p}
    (hf : IsCircularColoring orthoGraph p q f) (hpq : p < 4 * q)
    (R : Isometry) (col : Fin p) {a b x : XY}
    (ha : f (normDir R a) = col) (hb : f (normDir R b) = col)
    (h : loop a b *ᵥ x ≠ 0) :
    bit R q f col a (loop a b *ᵥ x) = bit R q f col a x := by
  let x₁ := advance a b *ᵥ x
  let x₂ := advance b b *ᵥ x₁
  let x₃ := advance b a *ᵥ x₂
  let x₄ := advance a a *ᵥ x₃
  simp only [loop, ← Matrix.mulVec_mulVec] at h ⊢
  have h₄ : x₄ ≠ 0 := h
  have h₃ : x₃ ≠ 0 := mulVec_input_nonzero h₄
  have h₂ : x₂ ≠ 0 := mulVec_input_nonzero h₃
  have h₁ : x₁ ≠ 0 := mulVec_input_nonzero h₂
  have h₀ : x ≠ 0 := mulVec_input_nonzero h₁
  have d₁ := bit_advance hf hpq R col ha hb h₀ h₁
  have d₂ := bit_advance hf hpq R col hb hb h₁ h₂
  have d₃ := bit_advance hf hpq R col hb ha h₂ h₃
  have d₄ := bit_advance hf hpq R col ha ha h₃ h₄
  exact ((even_bools d₁ d₂).trans (even_bools d₃ d₄)).symm

lemma pow_loop_bit {p q : ℕ} {f : Sphere → Fin p}
    (hf : IsCircularColoring orthoGraph p q f) (hpq : p < 4 * q)
    (R : Isometry) (col : Fin p) {a b : XY}
    (ha : f (normDir R a) = col) (hb : f (normDir R b) = col)
    (n : ℕ) (x : XY) (h : (loop a b) ^ n *ᵥ x ≠ 0) :
    bit R q f col a ((loop a b) ^ n *ᵥ x) = bit R q f col a x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec] at h ⊢
    exact (ih _ h).trans (loop_bit hf hpq R col ha hb (mulVec_input_nonzero h))

lemma no_small_coloring {p q : ℕ} {f : Sphere → Fin p}
    (hf : IsCircularColoring orthoGraph p q f) : 4 * q ≤ p := by
  by_contra! hpq
  obtain ⟨R, col, a, b, c, n, ha, hb, hc, hstable⟩ := stable_monochrome f
  obtain ⟨x, r, hx, hr, hfixed⟩ := stable_eigen hstable
  let y := loop a c *ᵥ x
  let z := (loop a b) ^ n *ᵥ y
  have hlast : advance a a *ᵥ z = r • x := by
    have hh := hfixed
    simp only [oddLoop, ← Matrix.mulVec_mulVec] at hh
    exact hh
  have hlastne : advance a a *ᵥ z ≠ 0 := by
    rw [hlast]
    exact smul_ne_zero hr.ne' hx
  have hz : z ≠ 0 := mulVec_input_nonzero hlastne
  have hy : y ≠ 0 := mulVec_input_nonzero hz
  have hsame : bit R q f col a z = bit R q f col a x :=
    (pow_loop_bit hf hpq R col ha hb n y hz).trans (loop_bit hf hpq R col ha hc hy)
  have hflip := bit_advance hf hpq R col ha ha hz hlastne
  rw [hlast, bit_smul R f col a x hx r hr] at hflip
  exact hflip hsame

end OrthogonalCircular
namespace OrthogonalCircular

open OMA.S_opg_circular_colouring_the_orthogonality_graph

abbrev Signs := Fin 3 × Fin 3 × Fin 3

noncomputable def signCode (x : ℝ) : Fin 3 :=
  if x = 0 then 0 else if 0 < x then 1 else 2

/-- Four sign-pattern hues, with special choices for vectors on coordinate planes and axes. -/
def signsHue (s : Signs) : Fin 4 :=
  let (x, y, z) := s
  if x = 0 then
    if y = 0 then 2 else if z = 0 then 1 else if y = z then 3 else 1
  else if y = 0 then
    if z = 0 then 0 else if x = z then 2 else 3
  else if z = 0 then
    if x = y then 1 else 3
  else if x = y then
    if x = z then 0 else 1
  else if x = z then 2 else 3

def productCode (x y : Fin 3) : Fin 3 :=
  if x = 0 ∨ y = 0 then 0 else if x = y then 1 else 2

abbrev StrictlyPositive (s : Signs) : Prop :=
  s.1 ≠ 2 ∧ s.2.1 ≠ 2 ∧ s.2.2 ≠ 2 ∧ (s.1 = 1 ∨ s.2.1 = 1 ∨ s.2.2 = 1)

abbrev StrictlyNegative (s : Signs) : Prop :=
  s.1 ≠ 1 ∧ s.2.1 ≠ 1 ∧ s.2.2 ≠ 1 ∧ (s.1 = 2 ∨ s.2.1 = 2 ∨ s.2.2 = 2)

/-- Two nonzero vectors of the same hue have compatible signs on their common support. -/
lemma hue_certificate : ∀ a b : Signs,
    a ≠ (0, 0, 0) → b ≠ (0, 0, 0) → signsHue a = signsHue b →
      let c := (productCode a.1 b.1, productCode a.2.1 b.2.1, productCode a.2.2 b.2.2)
      StrictlyPositive c ∨ StrictlyNegative c := by
  decide +kernel

lemma signCode_zero (x : ℝ) : signCode x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx, signCode]
  · by_cases hp : 0 < x <;> simp [signCode, hx, hp]

lemma signCode_positive (x : ℝ) : signCode x = 1 ↔ 0 < x := by
  obtain hn | hz | hp := lt_trichotomy x 0
  · simp [signCode, hn.ne, not_lt.mpr hn.le]
  · simp [signCode, hz]
  · simp [signCode, hp.ne', hp]

lemma signCode_negative (x : ℝ) : signCode x = 2 ↔ x < 0 := by
  obtain hn | hz | hp := lt_trichotomy x 0
  · simp [signCode, hn.ne, not_lt.mpr hn.le, hn]
  · simp [signCode, hz]
  · simp [signCode, hp.ne', hp, not_lt.mpr hp.le]

lemma signCode_mul (x y : ℝ) : signCode (x * y) = productCode (signCode x) (signCode y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [(signCode_negative x).2 hx, (signCode_negative y).2 hy,
          (signCode_positive _).2 (mul_pos_of_neg_of_neg hx hy)]
      decide
    · simp [signCode, productCode]
    · rw [(signCode_negative x).2 hx, (signCode_positive y).2 hy,
          (signCode_negative _).2 (mul_neg_of_neg_of_pos hx hy)]
      decide
  · simp [signCode, productCode]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [(signCode_positive x).2 hx, (signCode_negative y).2 hy,
          (signCode_negative _).2 (mul_neg_of_pos_of_neg hx hy)]
      decide
    · simp [signCode, productCode]
    · rw [(signCode_positive x).2 hx, (signCode_positive y).2 hy,
          (signCode_positive _).2 (mul_pos hx hy)]
      decide

noncomputable def vectorSigns (x : V) : Signs :=
  (signCode (x 0), signCode (x 1), signCode (x 2))

lemma vectorSigns_ne_zero {x : V} (hx : x ≠ 0) : vectorSigns x ≠ (0, 0, 0) := by
  intro h
  apply hx
  ext i
  have h0 := (signCode_zero _).1 (congrArg (fun s : Signs => s.1) h)
  have h1 := (signCode_zero _).1 (congrArg (fun s : Signs => s.2.1) h)
  have h2 := (signCode_zero _).1 (congrArg (fun s : Signs => s.2.2) h)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma signs_sum_ne_zero (x y z : ℝ)
    (h : StrictlyPositive (signCode x, signCode y, signCode z) ∨
         StrictlyNegative (signCode x, signCode y, signCode z)) : x + y + z ≠ 0 := by
  rcases h with ⟨hx, hy, hz, h⟩ | ⟨hx, hy, hz, h⟩
  · have hx' := le_of_not_gt (fun hh => hx ((signCode_negative x).2 hh))
    have hy' := le_of_not_gt (fun hh => hy ((signCode_negative y).2 hh))
    have hz' := le_of_not_gt (fun hh => hz ((signCode_negative z).2 hh))
    rcases h with h | h | h
    · have := (signCode_positive x).1 h
      linarith
    · have := (signCode_positive y).1 h
      linarith
    · have := (signCode_positive z).1 h
      linarith
  · have hx' := le_of_not_gt (fun hh => hx ((signCode_positive x).2 hh))
    have hy' := le_of_not_gt (fun hh => hy ((signCode_positive y).2 hh))
    have hz' := le_of_not_gt (fun hh => hz ((signCode_positive z).2 hh))
    rcases h with h | h | h
    · have := (signCode_negative x).1 h
      linarith
    · have := (signCode_negative y).1 h
      linarith
    · have := (signCode_negative z).1 h
      linarith

lemma same_hue_inner_ne_zero {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hue : signsHue (vectorSigns x) = signsHue (vectorSigns y)) : inner ℝ x y ≠ 0 := by
  have h := hue_certificate _ _ (vectorSigns_ne_zero hx) (vectorSigns_ne_zero hy) hue
  change (StrictlyPositive
      (productCode (signCode (x 0)) (signCode (y 0)),
       productCode (signCode (x 1)) (signCode (y 1)),
       productCode (signCode (x 2)) (signCode (y 2))) ∨
    StrictlyNegative
      (productCode (signCode (x 0)) (signCode (y 0)),
       productCode (signCode (x 1)) (signCode (y 1)),
       productCode (signCode (x 2)) (signCode (y 2)))) at h
  simp only [← signCode_mul] at h
  rw [PiLp.inner_apply]
  simpa [Fin.sum_univ_three, RCLike.inner_apply, mul_comm] using signs_sum_ne_zero _ _ _ h

noncomputable def upperHue (x : Sphere) : Fin 4 :=
  signsHue (vectorSigns x.val)

lemma sphere_nonzero (x : Sphere) : x.val ≠ 0 := by
  have hn : ‖x.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.property
  intro h
  simp [h] at hn

lemma upper_coloring : IsCircularColoring orthoGraph 4 1 upperHue := by
  intro x y hadj
  have hne : upperHue x ≠ upperHue y := by
    intro he
    have h := same_hue_inner_ne_zero (sphere_nonzero x) (sphere_nonzero y) he
    change x ≠ y ∧ (inner ℝ x.val y.val = 0 ∨ inner ℝ y.val x.val = 0) at hadj
    have hadj' := hadj.2
    rcases hadj' with hadj' | hadj'
    · exact h hadj'
    · exact h ((real_inner_comm _ _).trans hadj')
  change (1 : ℤ) ≤ shifted (upperHue x) (upperHue y) ∧
    shifted (upperHue x) (upperHue y) ≤ 4 - 1
  revert hne
  generalize upperHue x = u
  generalize upperHue y = v
  revert u v
  decide +kernel

end OrthogonalCircular

open OMA.S_opg_circular_colouring_the_orthogonality_graph

theorem OMA.solution : type_of% @OMA.S_opg_circular_colouring_the_orthogonality_graph.main := by
  let S : Set ℝ := {r | ∃ p q : ℕ, 1 ≤ q ∧ 1 ≤ p ∧ r = (p : ℝ) / q ∧
    ∃ f : OrthogonalCircular.Sphere → Fin p, IsCircularColoring orthoGraph p q f}
  change sInf S = 4
  have h4 : (4 : ℝ) ∈ S := by
    exact ⟨4, 1, by decide, by decide, by norm_num,
      OrthogonalCircular.upperHue, OrthogonalCircular.upper_coloring⟩
  have hbound : ∀ x ∈ S, 4 ≤ x := by
    rintro x ⟨p, q, hq, _, rfl, f, hf⟩
    have h := OrthogonalCircular.no_small_coloring hf
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    apply (le_div_iff₀ hq').2
    exact_mod_cast h
  exact le_antisymm (csInf_le ⟨4, hbound⟩ h4) (le_csInf ⟨4, h4⟩ hbound)
