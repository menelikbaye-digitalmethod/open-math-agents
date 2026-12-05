import OMAStatements.S_mo_249659

/-!
# Piecewise-affine approximation in the Lipschitz norm

Source: https://mathoverflow.net/questions/249659
Credit: @thomasharvey94

This constructs the nodal interpolant on the diagonally divided square mesh.
After subtracting a linear function whose derivative agrees with that of the
target at one corner, the mean-value theorem controls the edge increments.
The horizontal and vertical slopes of the interpolant are bounded by those
increments. A finite closed-cover lemma transfers the local estimates to the
whole square. Uniform continuity of the derivative supplies convergence.
-/

open Set Filter Topology

namespace OMA.S_mo_249659

def node (a h : ℝ) (i : ℕ) : ℝ := a+i*h

def interval (a h : ℝ) (i : ℕ) : Set ℝ := Icc (node a h i) (node a h i+h)

def cell (a h : ℝ) (i j : ℕ) : Set Plane := interval a h i ×ˢ interval a h j

noncomputable def raw (f : Plane → ℝ) (x y h : ℝ) (p : Plane) : ℝ :=
  linearPatch f x y h ((p.1-x)/h) ((p.2-y)/h)

theorem node_succ (a h : ℝ) (i : ℕ) : node a h (i+1) = node a h i+h := by
  unfold node; push_cast; ring

theorem one_index (a h : ℝ) (hh : 0 < h) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a (node a h n+h)) : ∃ i : Fin (n+1), t ∈ interval a h i := by
  let q := (t-a)/h
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  have hq' : q < ↑(⌊q⌋₊)+1 := Nat.lt_floor_add_one _
  have hlow : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq
  by_cases hn : ⌊q⌋₊ ≤ n
  · refine ⟨⟨⌊q⌋₊,by omega⟩,?_,?_⟩
    · have H := (le_div_iff₀ hh).mp hlow
      change a+↑(⌊q⌋₊)*h ≤ t; linarith
    · have H := (div_lt_iff₀ hh).mp hq'
      change t ≤ a+↑(⌊q⌋₊)*h+h; nlinarith
  · refine ⟨⟨n,by omega⟩,?_,ht.2⟩
    have hnm : (n:ℝ) ≤ ↑(⌊q⌋₊) := by exact_mod_cast le_of_lt (lt_of_not_ge hn)
    have H := (le_div_iff₀ hh).mp (hnm.trans hlow)
    change a+(n:ℝ)*h ≤ t; linarith

theorem coord_unit {a h t : ℝ} (hh : 0 < h) {i : ℕ} (ht : t ∈ interval a h i) :
    (t-node a h i)/h ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le, (div_le_iff₀ hh).mpr (by linarith [ht.2])⟩

theorem interval_meet {a h t : ℝ} (hh : 0 < h) {i k : ℕ}
    (hi : t ∈ interval a h i) (hk : t ∈ interval a h k) (hik : i < k) :
    node a h i+h = node a h k ∧ t = node a h k := by
  have hnat : i+1 ≤ k := by omega
  have hle : node a h i+h ≤ node a h k := by
    rw [← node_succ]; unfold node; gcongr
  exact ⟨hle.antisymm (hk.1.trans hi.2), hk.1.antisymm' (hi.2.trans hle)⟩

theorem patch0x (f : Plane → ℝ) (x y h v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    linearPatch f x y h 0 v = (1-v)*f (x,y)+v*f (x,y+h) := by
  unfold linearPatch; split_ifs with H
  · have : v = 0 := by linarith [hv.1]
    subst v; ring
  · ring

theorem patch1x (f : Plane → ℝ) (x y h v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    linearPatch f x y h 1 v = (1-v)*f (x+h,y)+v*f (x+h,y+h) := by
  rw [linearPatch,if_pos hv.2]; ring

theorem patch0y (f : Plane → ℝ) (x y h u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    linearPatch f x y h u 0 = (1-u)*f (x,y)+u*f (x+h,y) := by
  rw [linearPatch,if_pos hu.1]; ring

theorem patch1y (f : Plane → ℝ) (x y h u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    linearPatch f x y h u 1 = (1-u)*f (x,y+h)+u*f (x+h,y+h) := by
  unfold linearPatch; split_ifs with H
  · have : u = 1 := by linarith [hu.2]
    subst u; ring
  · ring

theorem raw_continuous (f : Plane → ℝ) (x y h : ℝ) : Continuous (raw f x y h) := by
  let u := fun p : Plane => (p.1-x)/h
  let v := fun p : Plane => (p.2-y)/h
  have eq : raw f x y h = fun p => f (x,y)+u p*(f (x+h,y)-f (x,y))+
      v p*(f (x,y+h)-f (x,y))+min (u p) (v p)*(f (x+h,y+h)-f (x+h,y)-f (x,y+h)+f (x,y)) := by
    funext p; unfold raw linearPatch; dsimp only [u,v]; split_ifs with H
    · rw [min_eq_right H]; ring
    · rw [min_eq_left (le_of_not_ge H)]; ring
  rw [eq]; dsimp only [u,v]; fun_prop

theorem raw_match_x {a h : ℝ} (hh : 0 < h) (f : Plane → ℝ) (p : Plane) {i k j : ℕ}
    (hi : p.1 ∈ interval a h i) (hk : p.1 ∈ interval a h k) (hj : p.2 ∈ interval a h j) :
    raw f (node a h i) (node a h j) h p = raw f (node a h k) (node a h j) h p := by
  wlog hik : i ≤ k generalizing i k
  · exact (this hk hi (le_of_not_ge hik)).symm
  rcases eq_or_lt_of_le hik with rfl|hik
  · rfl
  obtain ⟨eq,ht⟩ := interval_meet hh hi hk hik
  have h1 : (p.1-node a h i)/h = 1 := (div_eq_iff hh.ne').mpr (by linarith)
  have h0 : (p.1-node a h k)/h = 0 := by rw [ht]; simp
  unfold raw
  rw [h1,h0,patch1x _ _ _ _ _ (coord_unit hh hj),patch0x _ _ _ _ _ (coord_unit hh hj),eq]

theorem raw_match_y {a h : ℝ} (hh : 0 < h) (f : Plane → ℝ) (p : Plane) {i j k : ℕ}
    (hi : p.1 ∈ interval a h i) (hj : p.2 ∈ interval a h j) (hk : p.2 ∈ interval a h k) :
    raw f (node a h i) (node a h j) h p = raw f (node a h i) (node a h k) h p := by
  wlog hjk : j ≤ k generalizing j k
  · exact (this hk hj (le_of_not_ge hjk)).symm
  rcases eq_or_lt_of_le hjk with rfl|hjk
  · rfl
  obtain ⟨eq,ht⟩ := interval_meet hh hj hk hjk
  have h1 : (p.2-node a h j)/h = 1 := (div_eq_iff hh.ne').mpr (by linarith)
  have h0 : (p.2-node a h k)/h = 0 := by rw [ht]; simp
  unfold raw
  rw [h1,h0,patch1y _ _ _ _ _ (coord_unit hh hi),patch0y _ _ _ _ _ (coord_unit hh hi),eq]

end OMA.S_mo_249659

open Set Filter Topology

namespace OMA.S_mo_249659

abbrev MeshIndex (n : ℕ) := Fin (n+1) × Fin (n+1)

theorem mesh_continuous (a h : ℝ) (hh : 0 < h) (n : ℕ) (f : Plane → ℝ) :
    ∃ g : Plane → ℝ,
      (∀ (ij : MeshIndex n) p, p ∈ cell a h ij.1 ij.2 →
        g p = raw f (node a h ij.1) (node a h ij.2) h p) ∧
      ContinuousOn g (⋃ ij : MeshIndex n, cell a h ij.1 ij.2) := by
  classical
  let C := fun ij : MeshIndex n => cell a h ij.1 ij.2
  let r := fun ij : MeshIndex n => raw f (node a h ij.1) (node a h ij.2) h
  let g := fun p => if H : ∃ ij, p ∈ C ij then r H.choose p else 0
  have hg (ij : MeshIndex n) (p : Plane) (hp : p ∈ C ij) : g p = r ij p := by
    have H : ∃ ij, p ∈ C ij := ⟨ij,hp⟩
    dsimp only [g]; rw [dif_pos H]
    let k := H.choose
    have hk : p ∈ C k := H.choose_spec
    exact (raw_match_x hh f p hk.1 hp.1 hk.2).trans (raw_match_y hh f p hp.1 hk.2 hp.2)
  refine ⟨g,hg,?_⟩
  apply (locallyFinite_of_finite C).continuousOn_iUnion
  · exact fun _ => isClosed_Icc.prod isClosed_Icc
  · intro ij
    exact (raw_continuous f _ _ _).continuousOn.congr (hg ij)

theorem hmesh (a b : ℝ) (n : ℕ) : node a ((b-a)/(n+1:ℕ)) n + (b-a)/(n+1:ℕ) = b := by
  unfold node; push_cast; field_simp; ring

theorem contains_cell (a h : ℝ) (n : ℕ) (hh : 0 < h) (p : Plane)
    (hp : p ∈ square a (node a h n+h)) :
    ∃ ij : MeshIndex n, p ∈ cell a h ij.1 ij.2 := by
  obtain ⟨i,hi⟩ := one_index a h hh n p.1 ⟨hp.1.1,hp.2.1⟩
  obtain ⟨j,hj⟩ := one_index a h hh n p.2 ⟨hp.1.2,hp.2.2⟩
  exact ⟨(i,j),hi,hj⟩

theorem point_in {a h : ℝ} (hh : 0 < h) (i j : ℕ) (u v : ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (node a h i + h*u, node a h j + h*v) ∈ cell a h i j := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> change _ ≤ _ <;>
    nlinarith [mul_nonneg hh.le hu.1,mul_nonneg hh.le hv.1,
      mul_nonneg hh.le (sub_nonneg.mpr hu.2),mul_nonneg hh.le (sub_nonneg.mpr hv.2)]

theorem exists_interpolant (a b : ℝ) (hab : a < b) (n : ℕ) (f : Plane → ℝ) :
    ∃ g : Plane → ℝ, interpolates a b n f g ∧ ContinuousOn g (square a b) := by
  let h := (b-a)/(n+1:ℕ)
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨g,hg,hc⟩ := mesh_continuous a h hh n f
  refine ⟨g,?_,hc.mono ?_⟩
  · intro i j u hu v hv
    have H := hg (i,j) _ (point_in hh i j u v hu hv)
    simpa only [raw, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne', node] using H
  · intro p hp
    apply mem_iUnion.mpr
    apply contains_cell a h n hh p
    simpa only [h,hmesh] using hp

end OMA.S_mo_249659

namespace TriangularInterpolation

open Set

/-- Values of a linear interpolant with ordered local coordinates. -/
def patch3 (a b c u v : ℝ) : ℝ := (1-u)*a + (u-v)*b + v*c

theorem patch3_error {a b c z u v ε : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (ha : |a-z| ≤ ε) (hb : |b-z| ≤ ε) (hc : |c-z| ≤ ε) :
    |patch3 a b c u v-z| ≤ ε := by
  have eq : patch3 a b c u v-z = (1-u)*(a-z)+(u-v)*(b-z)+v*(c-z) := by
    unfold patch3; ring
  rw [eq]; calc
    _ ≤ |(1-u)*(a-z)| + |(u-v)*(b-z)| + |v*(c-z)| :=
      (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (1-u)*ε+(u-v)*ε+v*ε := by
      simp only [abs_mul, abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr hvu),
        abs_of_nonneg (sub_nonneg.mpr hu)]
      gcongr
    _ = ε := by ring

theorem patch3_lipschitz {a b c u v u' v' L : ℝ}
    (hab : |b-a| ≤ L) (hbc : |c-b| ≤ L) :
    |patch3 a b c u v - patch3 a b c u' v'| ≤ L*(|u-u'|+|v-v'|) := by
  have eq : patch3 a b c u v - patch3 a b c u' v' =
    (b-a)*(u-u')+(c-b)*(v-v') := by unfold patch3; ring
  rw [eq, mul_add]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]; gcongr

theorem patch3_affine (a b c u v : ℝ) :
    patch3 a (a+b) (a+b+c) u v = a+b*u+c*v := by unfold patch3; ring

theorem patch3_sub (a b c a' b' c' u v : ℝ) :
    patch3 (a-a') (b-b') (c-c') u v = patch3 a b c u v - patch3 a' b' c' u v := by
  unfold patch3; ring

end TriangularInterpolation

namespace TriangularInterpolation

noncomputable def blend (a b c d u v : ℝ) : ℝ :=
  if v ≤ u then patch3 a b c u v else patch3 a d c v u

theorem blend_lower {a b c d u v : ℝ} (h : v ≤ u) :
    blend a b c d u v = patch3 a b c u v := if_pos h

theorem blend_upper {a b c d u v : ℝ} (h : u ≤ v) :
    blend a b c d u v = patch3 a d c v u := by
  unfold blend; split_ifs with H
  · have : u = v := h.antisymm H; subst u; unfold patch3; ring
  · rfl

theorem blend_swap (a b c d u v : ℝ) : blend a b c d u v = blend a d c b v u := by
  rcases le_total u v with H|H
  · rw [blend_upper H,blend_lower H]
  · rw [blend_lower H,blend_upper H]

theorem blend_horizontal {a b c d u u' v L : ℝ} (hb : |b-a| ≤ L) (hc : |c-d| ≤ L) :
    |blend a b c d u v - blend a b c d u' v| ≤ L*|u-u'| := by
  wlog H : u ≤ u' generalizing u u'
  · simpa only [abs_sub_comm (blend a b c d u' v) _, abs_sub_comm u' u] using this (le_of_not_ge H)
  have lower (s t : ℝ) (hs : v ≤ s) (ht : v ≤ t) :
      |blend a b c d s v - blend a b c d t v| ≤ L*|s-t| := by
    rw [blend_lower hs,blend_lower ht]
    have eq : patch3 a b c s v - patch3 a b c t v = (b-a)*(s-t) := by unfold patch3; ring
    rw [eq,abs_mul]; gcongr
  have upper (s t : ℝ) (hs : s ≤ v) (ht : t ≤ v) :
      |blend a b c d s v - blend a b c d t v| ≤ L*|s-t| := by
    rw [blend_upper hs,blend_upper ht]
    have eq : patch3 a d c v s - patch3 a d c v t = (c-d)*(s-t) := by unfold patch3; ring
    rw [eq,abs_mul]; gcongr
  by_cases hv : v ≤ u
  · exact lower _ _ hv (hv.trans H)
  by_cases hv' : u' ≤ v
  · exact upper _ _ (H.trans hv') hv'
  have h₁ := upper u v (le_of_not_ge hv) le_rfl
  have h₂ := lower v u' le_rfl (le_of_not_ge hv')
  have h₃ := abs_sub_le (blend a b c d u v) (blend a b c d v v) (blend a b c d u' v)
  rw [abs_of_nonpos (sub_nonpos.mpr H)]
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hv))] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hv'))] at h₂
  nlinarith

theorem blend_lipschitz {a b c d u u' v v' L : ℝ}
    (hb : |b-a| ≤ L) (hc : |c-d| ≤ L) (hd : |d-a| ≤ L) (he : |c-b| ≤ L) :
    |blend a b c d u v - blend a b c d u' v'| ≤ L*(|u-u'|+|v-v'|) := by
  have h₁ := blend_horizontal (d:=d) (u:=u) (u':=u') (v:=v) hb hc
  have h₂ := blend_horizontal (d:=b) (u:=v) (u':=v') (v:=u') hd he
  rw [blend_swap a d c b v u', blend_swap a d c b v' u'] at h₂
  have h₃ := abs_sub_le (blend a b c d u v) (blend a b c d u' v) (blend a b c d u' v')
  nlinarith

end TriangularInterpolation

open Set Filter Topology AffineMap

namespace TriangularInterpolation

/-- A finite closed subdivision preserves a common Lipschitz bound on a convex domain. -/
theorem finite_glue {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace Z] [Finite ι] {s : Set E} (hs : Convex ℝ s)
    (C : ι → Set E) (hc : ∀ i, IsClosed (C i)) (hcover : ∀ x ∈ s, ∃ i, x ∈ C i)
    (f : E → Z) (hf : ContinuousOn f s) (L : ℝ)
    (hL : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist (f x) (f y) ≤ L * dist x y) :
    ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y := by
  intro x hx y hy
  let p : ℝ → E := lineMap x y
  have hp : Continuous p := (lipschitzWith_lineMap x y).continuous
  have hm : MapsTo p (Icc 0 1) s := by
    intro t ht; exact hs.lineMap_mem hx hy ht
  let D := dist x y
  let A := {t : ℝ | dist (f x) (f (p t)) ≤ L * (t * D)}
  have p0 : p 0 = x := lineMap_apply_zero x y
  have p1 : p 1 = y := lineMap_apply_one x y
  have hclosed : IsClosed (A ∩ Icc 0 1) := by
    rw [inter_comm]
    have hfd : ContinuousOn (fun t => dist (f x) (f (p t))) (Icc (0:ℝ) 1) :=
      (show Continuous (fun q : Z => dist (f x) q) by fun_prop).comp_continuousOn
        (hf.comp hp.continuousOn hm)
    exact isClosed_Icc.isClosed_le hfd
      (show ContinuousOn (fun t : ℝ => L*(t*D)) (Icc 0 1) by fun_prop)
  have hstart : 0 ∈ A := by dsimp only [A,mem_setOf_eq]; simp [p0]
  have finish := hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hstart
  suffices hall : Icc (0:ℝ) 1 ⊆ A by
    have h := hall (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    simpa [A,p1,D] using h
  apply finish
  intro t ht hseg
  have hat : t ∈ A := hseg ⟨ht.1,le_rfl⟩
  have rules : ∀ᶠ r in 𝓝 t, ∀ i, p r ∈ C i → p t ∈ C i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : p t ∈ C i
    · exact Eventually.of_forall fun _ _ => hi
    · filter_upwards [hp.continuousAt.preimage_mem_nhds ((hc i).isOpen_compl.mem_nhds hi)]
        with r hr
      exact fun h => False.elim (hr h)
  filter_upwards [rules.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (gt_mem_nhds ht.2).filter_mono nhdsWithin_le_nhds] with r hr hrt hr1
  have htr : t < r := hrt
  have h1 : r < 1 := hr1
  obtain ⟨i,hi⟩ := hcover (p r) (hm ⟨ht.1.trans htr.le,h1.le⟩)
  have hb := hL i (p t) (hr i hi) (p r) hi
  have hlin : dist (p t) (p r) = (r-t)*D := by
    rw [show dist (p t) (p r) = dist t r * D from dist_lineMap_lineMap x y t r,
      Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htr.le)]
    ring
  rw [hlin] at hb
  change dist (f x) (f (p t)) ≤ L*(t*D) at hat
  change dist (f x) (f (p r)) ≤ L*(r*D)
  have H := dist_triangle (f x) (f (p t)) (f (p r))
  nlinarith

end TriangularInterpolation

open Set Filter Topology TriangularInterpolation

namespace OMA.S_mo_249659

noncomputable def width (a b : ℝ) (n : ℕ) : ℝ := (b-a)/(n+1 : ℕ)

theorem width_pos {a b : ℝ} (h : a < b) (n : ℕ) : 0 < width a b n := by
  unfold width; positivity

theorem width_limit (a b : ℝ) : Tendsto (width a b) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp (tendsto_add_atTop_nat 1)

theorem cell_diameter {a h : ℝ} {i j : ℕ} {p q : Plane} (hp : p ∈ cell a h i j)
    (hq : q ∈ cell a h i j) : dist p q ≤ h := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  have hp1 := hp.1; have hp2 := hp.2; have hq1 := hq.1; have hq2 := hq.2
  change node a h i ≤ p.1 ∧ p.1 ≤ node a h i+h at hp1
  change node a h j ≤ p.2 ∧ p.2 ≤ node a h j+h at hp2
  change node a h i ≤ q.1 ∧ q.1 ≤ node a h i+h at hq1
  change node a h j ≤ q.2 ∧ q.2 ≤ node a h j+h at hq2
  constructor <;> constructor <;> linarith

theorem cell_subset {a b : ℝ} (hab : a < b) (n : ℕ) (i j : Fin (n+1)) :
    cell a (width a b n) i j ⊆ square a b := by
  let h := width a b n
  have hh : 0 < h := width_pos hab n
  have endp : a+((n:ℝ)+1)*h = b := by dsimp [h,width]; push_cast; field_simp; ring
  have coord (k : Fin (n+1)) (t : ℝ) (ht : t ∈ interval a h k) : t ∈ Icc a b := by
    have hk : (k.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hk' : (0:ℝ) ≤ k.val := by positivity
    have ht₁ := ht.1; have ht₂ := ht.2
    dsimp only [node] at ht₁ ht₂
    constructor <;> nlinarith [mul_nonneg hk' hh.le,mul_le_mul_of_nonneg_right hk hh.le]
  intro p hp
  have H₁ := coord i p.1 hp.1
  have H₂ := coord j p.2 hp.2
  exact ⟨⟨H₁.1,H₂.1⟩,⟨H₁.2,H₂.2⟩⟩

theorem interpolates_raw {a b : ℝ} (hab : a < b) (n : ℕ) {f g : Plane → ℝ}
    (hg : interpolates a b n f g) (i j : Fin (n+1)) (p : Plane)
    (hp : p ∈ cell a (width a b n) i j) :
    g p = raw f (node a (width a b n) i) (node a (width a b n) j) (width a b n) p := by
  let h := width a b n
  have hh : 0 < h := width_pos hab n
  let x := node a h i
  let y := node a h j
  have H := hg i j _ (coord_unit hh hp.1) _ (coord_unit hh hp.2)
  change g (x+h*((p.1-x)/h),y+h*((p.2-y)/h)) = _ at H
  have hx : h*((p.1-x)/h)=p.1-x := by field_simp
  have hy : h*((p.2-y)/h)=p.2-y := by field_simp
  rw [hx,hy,add_sub_cancel,add_sub_cancel,Prod.mk.eta] at H
  exact H

theorem corner_error {a h ε : ℝ} (hh : 0 < h) (i j : ℕ) (f : Plane → ℝ)
    (p : Plane) (hp : p ∈ cell a h i j)
    (H : ∀ q ∈ cell a h i j, |f q-f p| ≤ ε) :
    |raw f (node a h i) (node a h j) h p - f p| ≤ ε := by
  let x := node a h i
  let y := node a h j
  have lo (z : ℝ) : z ∈ Icc z (z+h) := ⟨le_rfl,by linarith⟩
  have hi (z : ℝ) : z+h ∈ Icc z (z+h) := ⟨by linarith,le_rfl⟩
  have ha := H (x,y) ⟨lo x,lo y⟩
  have hb := H (x+h,y) ⟨hi x,lo y⟩
  have hc := H (x+h,y+h) ⟨hi x,hi y⟩
  have hd := H (x,y+h) ⟨lo x,hi y⟩
  have hu := coord_unit hh hp.1; have hv := coord_unit hh hp.2
  unfold raw linearPatch; split_ifs with huv
  · exact patch3_error hv.1 huv hu.2 ha hb hc
  · exact patch3_error hu.1 (le_of_not_ge huv) hv.2 ha hd hc

end OMA.S_mo_249659

open Set TriangularInterpolation

namespace OMA.S_mo_249659

theorem subtract_linear (f : Plane → ℝ) (A : Plane →L[ℝ] ℝ) (x y h u v : ℝ) :
    linearPatch (fun q => f q-A q) x y h u v =
      linearPatch f x y h u v - A (x+h*u,y+h*v) := by
  let p : Plane := (x,y)
  let e : Plane := (h,0)
  let d : Plane := (0,h)
  have hb : (x+h,y) = p+e := by ext <;> simp [p,e]
  have hd : (x,y+h) = p+d := by ext <;> simp [p,d]
  have hc : (x+h,y+h) = p+e+d := by ext <;> simp [p,e,d]
  have hq : (x+h*u,y+h*v) = p+u • e+v • d := by ext <;> simp [p,e,d,mul_comm]
  unfold linearPatch; rw [hb,hd,hc,hq]
  change (if _ then _ else _) = (if _ then _ else _) - _
  simp only [map_add,map_smul,smul_eq_mul]
  change (if _ then _ else _) = (if _ then _ else _) - (A (x,y) + u*A e + v*A d)
  dsimp only [p]; split_ifs <;> ring

theorem raw_linear (f : Plane → ℝ) (A : Plane →L[ℝ] ℝ) (x y h : ℝ) (hh : 0 < h) (p : Plane) :
    raw (fun q => f q-A q) x y h p = raw f x y h p - A p := by
  unfold raw; rw [subtract_linear]
  congr 1
  have hu : h*((p.1-x)/h)=p.1-x := by field_simp
  have hv : h*((p.2-y)/h)=p.2-y := by field_simp
  rw [hu,hv]; simp

theorem bound_raw {x y h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (r : Plane → ℝ)
    (hr : ∀ p ∈ (Icc x (x+h) ×ˢ Icc y (y+h)), ∀ q ∈ (Icc x (x+h) ×ˢ Icc y (y+h)),
      |r p-r q| ≤ L*dist p q) (p q : Plane) :
    |raw r x y h p - raw r x y h q| ≤ 2*L*dist p q := by
  let a : Plane := (x,y)
  let b : Plane := (x+h,y)
  let c : Plane := (x+h,y+h)
  let d : Plane := (x,y+h)
  have ha : a ∈ (Icc x (x+h) ×ˢ Icc y (y+h)) := by
    exact ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩
  have hb : b ∈ (Icc x (x+h) ×ˢ Icc y (y+h)) := by
    exact ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hc : c ∈ (Icc x (x+h) ×ˢ Icc y (y+h)) := by
    exact ⟨⟨by linarith,le_rfl⟩,⟨by linarith,le_rfl⟩⟩
  have hd : d ∈ (Icc x (x+h) ×ˢ Icc y (y+h)) := by
    exact ⟨⟨le_rfl,by linarith⟩,⟨by linarith,le_rfl⟩⟩
  have H₁ := hr b hb a ha
  have H₂ := hr c hc d hd
  have H₃ := hr d hd a ha
  have H₄ := hr c hc b hb
  simp [a,b,c,d,Prod.dist_eq,Real.dist_eq,abs_of_pos hh,hh.le] at H₁ H₂ H₃ H₄
  let u := fun p : Plane => (p.1-x)/h
  let v := fun p : Plane => (p.2-y)/h
  have H := blend_lipschitz (u:=u p) (u':=u q) (v:=v p) (v':=v q) H₁ H₂ H₃ H₄
  change |raw r x y h p-raw r x y h q| ≤ L*h*(|u p-u q|+|v p-v q|) at H
  have hu : |u p-u q| = |p.1-q.1|/h := by dsimp [u]; rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh]
  have hv : |v p-v q| = |p.2-q.2|/h := by dsimp [v]; rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh]
  rw [hu,hv,← add_div] at H
  have hxy : L*h*((|p.1-q.1|+|p.2-q.2|)/h) = L*(|p.1-q.1|+|p.2-q.2|) := by field_simp
  rw [hxy] at H
  have hx : |p.1-q.1| ≤ dist p q := le_max_left _ _
  have hy : |p.2-q.2| ≤ dist p q := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hx hL,mul_le_mul_of_nonneg_left hy hL]

theorem local_error {a h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (i j : ℕ) (f : Plane → ℝ)
    (A : Plane →L[ℝ] ℝ) (D : Plane → Plane →L[ℝ] ℝ)
    (hf : ∀ p ∈ cell a h i j, HasFDerivWithinAt f (D p) (cell a h i j) p)
    (hd : ∀ p ∈ cell a h i j, ‖D p-A‖ ≤ L)
    (p : Plane) (hp : p ∈ cell a h i j) (q : Plane) (hq : q ∈ cell a h i j) :
    |(raw f (node a h i) (node a h j) h p-f p)-(raw f (node a h i) (node a h j) h q-f q)|
      ≤ 3*L*dist p q := by
  let r := fun p : Plane => f p-A p
  have hr (p : Plane) (hp : p ∈ cell a h i j) (q : Plane) (hq : q ∈ cell a h i j) :
      |r p-r q| ≤ L*dist p q := by
    have hc : Convex ℝ (cell a h i j) := (convex_Icc ..).prod (convex_Icc ..)
    have H := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hf z hz).sub A.hasFDerivWithinAt) hd hq hp
    simpa only [Real.norm_eq_abs,Pi.sub_apply,←dist_eq_norm,Real.dist_eq] using H
  have H₁ := bound_raw hh hL r hr p q
  have H₂ := hr p hp q hq
  simp only [r,raw_linear f A _ _ h hh] at H₁ H₂
  have H₃ := abs_sub (raw f (node a h i) (node a h j) h p-A p-
      (raw f (node a h i) (node a h j) h q-A q)) (f p-A p-(f q-A q))
  rw [show (raw f (node a h i) (node a h j) h p-A p-
      (raw f (node a h i) (node a h j) h q-A q))-(f p-A p-(f q-A q)) =
        (raw f _ _ h p-f p)-(raw f _ _ h q-f q) by ring] at H₃
  linarith

end OMA.S_mo_249659

open Set Filter Topology TriangularInterpolation

namespace OMA.S_mo_249659

theorem covers {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∀ p ∈ square a b, ∃ ij : MeshIndex n, p ∈ cell a (width a b n) ij.1 ij.2 := by
  intro p hp
  apply contains_cell a _ n (width_pos hab n) p
  simpa only [width,hmesh] using hp

theorem uniform_approximation {a b : ℝ} (hab : a < b) (f : Plane → ℝ)
    (hf : ContinuousOn f (square a b)) (g : ℕ → Plane → ℝ)
    (hg : ∀ n, interpolates a b n f (g n)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ square a b, |g n p-f p| ≤ ε := by
  have hcompact : IsCompact (square a b) := isCompact_Icc
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp (hcompact.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [(width_limit a b).eventually (gt_mem_nhds hδ)] with n hn
  intro p hp
  obtain ⟨⟨i,j⟩,hij⟩ := covers hab n p hp
  rw [interpolates_raw hab n (hg n) i j p hij]
  apply corner_error (width_pos hab n) i j f p hij
  intro q hq
  exact (H q (cell_subset hab n i j hq) p hp ((cell_diameter hq hij).trans_lt hn)).le

theorem lipschitz_approximation {a b : ℝ} (hab : a < b) (f : Plane → ℝ)
    (hf : ContDiffOn ℝ 1 f (square a b)) (g : ℕ → Plane → ℝ)
    (hg : ∀ n, interpolates a b n f (g n) ∧ ContinuousOn (g n) (square a b)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ square a b, ∀ q ∈ square a b,
      |(g n p-f p)-(g n q-f q)| ≤ ε*dist p q := by
  let D := fderivWithin ℝ f (square a b)
  have hs : UniqueDiffOn ℝ (square a b) := by
    rw [square,← Icc_prod_Icc]
    exact (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab)
  have hc : ContinuousOn D (square a b) := hf.continuousOn_fderivWithin hs (by norm_num)
  have hf' : DifferentiableOn ℝ f (square a b) := hf.differentiableOn (by norm_num)
  have hcompact : IsCompact (square a b) := isCompact_Icc
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp (hcompact.uniformContinuousOn_of_continuous hc) (ε/3) he
  filter_upwards [(width_limit a b).eventually (gt_mem_nhds hδ)] with n hn
  let h := width a b n
  have hh : 0 < h := width_pos hab n
  let C := fun ij : MeshIndex n => cell a h ij.1 ij.2
  have cs : Convex ℝ (square a b) := by
    rw [square,← Icc_prod_Icc]; exact (convex_Icc ..).prod (convex_Icc ..)
  have Hlocal (ij : MeshIndex n) (p : Plane) (hp : p ∈ C ij) (q : Plane) (hq : q ∈ C ij) :
      dist (g n p-f p) (g n q-f q) ≤ ε*dist p q := by
    let o : Plane := (node a h ij.1,node a h ij.2)
    have ho : o ∈ C ij := ⟨⟨le_rfl,by change _ ≤ _+h; linarith⟩,⟨le_rfl,by change _ ≤ _+h; linarith⟩⟩
    have HD (z : Plane) (hz : z ∈ C ij) : ‖D z-D o‖ ≤ ε/3 := by
      have HD' := H z (cell_subset hab n ij.1 ij.2 hz) o (cell_subset hab n ij.1 ij.2 ho)
        ((cell_diameter hz ho).trans_lt hn)
      exact (dist_eq_norm (D z) (D o)) ▸ HD'.le
    have HDf (z : Plane) (hz : z ∈ C ij) := ((hf' z (cell_subset hab n ij.1 ij.2 hz)).hasFDerivWithinAt).mono
      (cell_subset hab n ij.1 ij.2)
    have A := local_error hh he.le ij.1 ij.2 f (D o) D HDf HD p hp q hq
    rw [Real.dist_eq,interpolates_raw hab n (hg n).1 ij.1 ij.2 p hp,
      interpolates_raw hab n (hg n).1 ij.1 ij.2 q hq]
    linarith
  exact finite_glue cs C (fun _ => isClosed_Icc.prod isClosed_Icc) (covers hab n)
    (fun p => g n p-f p) ((hg n).2.sub hf.continuousOn) ε Hlocal

theorem interpolation_solution (a b : ℝ) (hab : a < b) (f : Plane → ℝ)
    (hf : ContinuousOn f (square a b)) :
    ∃ g : ℕ → Plane → ℝ,
      (∀ n, interpolates a b n f (g n) ∧ ContinuousOn (g n) (square a b)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ square a b, |g n x - f x| ≤ ε) ∧
      (ContDiffOn ℝ 1 f (square a b) →
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ square a b, ∀ y ∈ square a b,
          |(g n x - f x) - (g n y - f y)| ≤ ε * dist x y) := by
  choose g hg using fun n => exists_interpolant a b hab n f
  exact ⟨g,hg,uniform_approximation hab f hf g (fun n => (hg n).1),
    fun h => lipschitz_approximation hab f h g hg⟩

end OMA.S_mo_249659

theorem OMA.solution : type_of% @OMA.S_mo_249659.main := by
  exact OMA.S_mo_249659.interpolation_solution
