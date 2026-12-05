import OMAReductions.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1

noncomputable section

/- Independently written helper module: FlatTriangle. -/


namespace SupportedTiling

abbrev Plane := ℝ × ℝ

structure FlatTriangle where
  a : ℝ
  b : ℝ
  c : ℝ
  h : ℝ
  hab : a < b
  hh : 0 < h

namespace FlatTriangle

def lower (T : FlatTriangle) (y : ℝ) : ℝ := T.a + y * ((T.c-T.a)/T.h)
def upper (T : FlatTriangle) (y : ℝ) : ℝ := T.b + y * ((T.c-T.b)/T.h)

def cell (T : FlatTriangle) : Set Plane :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ T.h ∧ T.lower p.2 ≤ p.1 ∧ p.1 ≤ T.upper p.2}

def core (T : FlatTriangle) : Set Plane :=
  {p | 0 < p.2 ∧ p.2 < T.h ∧ T.lower p.2 < p.1 ∧ p.1 < T.upper p.2}

@[simp] theorem lower_zero (T : FlatTriangle) : T.lower 0 = T.a := by simp [lower]
@[simp] theorem upper_zero (T : FlatTriangle) : T.upper 0 = T.b := by simp [upper]

@[simp] theorem lower_height (T : FlatTriangle) : T.lower T.h = T.c := by
  dsimp [lower]
  field_simp [ne_of_gt T.hh] <;> ring

@[simp] theorem upper_height (T : FlatTriangle) : T.upper T.h = T.c := by
  dsimp [upper]
  field_simp [ne_of_gt T.hh] <;> ring

theorem lower_affine (T : FlatTriangle) (x y s t : ℝ) (hst : s+t=1) :
    T.lower (s*x+t*y) = s*T.lower x+t*T.lower y := by
  dsimp [lower]
  calc
    _ = (s+t)*T.a + (s*x+t*y)*((T.c-T.a)/T.h) := by rw [hst]; ring
    _ = _ := by ring

theorem upper_affine (T : FlatTriangle) (x y s t : ℝ) (hst : s+t=1) :
    T.upper (s*x+t*y) = s*T.upper x+t*T.upper y := by
  dsimp [upper]
  calc
    _ = (s+t)*T.b + (s*x+t*y)*((T.c-T.b)/T.h) := by rw [hst]; ring
    _ = _ := by ring

theorem width (T : FlatTriangle) (y : ℝ) :
    T.upper y-T.lower y = (T.b-T.a)*(1-y/T.h) := by
  dsimp [lower,upper]
  ring

theorem cell_convex (T : FlatTriangle) : Convex ℝ T.cell := by
  intro p hp q hq s t hs ht hst
  rcases hp with ⟨hp0,hph,hpl,hpr⟩
  rcases hq with ⟨hq0,hqh,hql,hqr⟩
  change 0 ≤ s*p.2+t*q.2 ∧ s*p.2+t*q.2 ≤ T.h ∧
    T.lower (s*p.2+t*q.2) ≤ s*p.1+t*q.1 ∧ s*p.1+t*q.1 ≤ T.upper (s*p.2+t*q.2)
  rw [T.lower_affine _ _ _ _ hst,T.upper_affine _ _ _ _ hst]
  refine ⟨add_nonneg (mul_nonneg hs hp0) (mul_nonneg ht hq0), ?_, ?_, ?_⟩
  · calc
      s*p.2+t*q.2 ≤ s*T.h+t*T.h := add_le_add (mul_le_mul_of_nonneg_left hph hs)
        (mul_le_mul_of_nonneg_left hqh ht)
      _ = T.h := by rw [← add_mul,hst,one_mul]
  · exact add_le_add (mul_le_mul_of_nonneg_left hpl hs) (mul_le_mul_of_nonneg_left hql ht)
  · exact add_le_add (mul_le_mul_of_nonneg_left hpr hs) (mul_le_mul_of_nonneg_left hqr ht)

theorem cell_closed (T : FlatTriangle) : IsClosed T.cell := by
  have hl : Continuous (fun p : Plane => T.lower p.2) := by unfold lower; fun_prop
  have hr : Continuous (fun p : Plane => T.upper p.2) := by unfold upper; fun_prop
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_le hl continuous_fst).inter (isClosed_le continuous_fst hr)))

theorem core_open (T : FlatTriangle) : IsOpen T.core := by
  have hl : Continuous (fun p : Plane => T.lower p.2) := by unfold lower; fun_prop
  have hr : Continuous (fun p : Plane => T.upper p.2) := by unfold upper; fun_prop
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt hl continuous_fst).inter (isOpen_lt continuous_fst hr)))

theorem core_subset_cell (T : FlatTriangle) : T.core ⊆ T.cell := by
  intro p hp
  exact ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩

theorem core_subset_interior (T : FlatTriangle) : T.core ⊆ interior T.cell := by
  intro p hp
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (T.core_open.mem_nhds hp) T.core_subset_cell

@[simp] theorem base_slice (T : FlatTriangle) : {x : ℝ | (x,0) ∈ T.cell} = Set.Icc T.a T.b := by
  ext x
  simp [cell,le_of_lt T.hh]

theorem horizontal_slice (T : FlatTriangle) (y : ℝ) (hy : 0 ≤ y) (hyh : y ≤ T.h) :
    {x : ℝ | (x,y) ∈ T.cell} = Set.Icc (T.lower y) (T.upper y) := by
  ext x
  simp [cell,hy,hyh]

theorem apex_mem (T : FlatTriangle) : (T.c,T.h) ∈ T.cell := by
  simp [cell,le_of_lt T.hh]

theorem width_mul (T : FlatTriangle) (y : ℝ) :
    T.h*(T.upper y-T.lower y) = (T.b-T.a)*(T.h-y) := by
  dsimp [lower,upper]
  field_simp [ne_of_gt T.hh] <;> ring

theorem lower_lt_upper (T : FlatTriangle) (y : ℝ) (hy : y < T.h) :
    T.lower y < T.upper y := by
  have hp : 0 < (T.b-T.a)*(T.h-y) := mul_pos (sub_pos.mpr T.hab) (sub_pos.mpr hy)
  have hm := T.width_mul y
  have hh := T.hh
  nlinarith

theorem core_nonempty (T : FlatTriangle) : T.core.Nonempty := by
  have hh := T.hh
  have hy : T.h/2 < T.h := by linarith
  have hw := T.lower_lt_upper (T.h/2) hy
  refine ⟨((T.lower (T.h/2)+T.upper (T.h/2))/2,T.h/2), ?_⟩
  change 0 < T.h/2 ∧ T.h/2 < T.h ∧
    T.lower (T.h/2) < (T.lower (T.h/2)+T.upper (T.h/2))/2 ∧
      (T.lower (T.h/2)+T.upper (T.h/2))/2 < T.upper (T.h/2)
  exact ⟨by linarith,hy,by linarith,by linarith⟩

end FlatTriangle
end SupportedTiling

/- Independently written helper module: FrameMetric. -/

namespace SupportedTiling

abbrev EPlane := EuclideanSpace ℝ (Fin 2)

def normSquare (u : EPlane) : ℝ := (u 0)^2+(u 1)^2

def rotate (u p : EPlane) : Plane :=
  (u 0*p 0+u 1*p 1,-u 1*p 0+u 0*p 1)

def pairDistSquare (p q : Plane) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

theorem dist_sq_coordinates (p q : EPlane) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

theorem rotate_dist_square (u p q : EPlane) :
    pairDistSquare (rotate u p) (rotate u q) = normSquare u * dist p q ^ 2 := by
  rw [dist_sq_coordinates]
  dsimp [pairDistSquare,rotate,normSquare]
  ring

theorem normSquare_pos {u : EPlane} (hu : u ≠ 0) : 0 < normSquare u := by
  have hn : normSquare u ≠ 0 := by
    intro hz
    apply hu
    have h₀ : u 0 = 0 := by dsimp [normSquare] at hz; nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]
    have h₁ : u 1 = 0 := by dsimp [normSquare] at hz; nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]
    ext i
    fin_cases i <;> simp [h₀,h₁]
  have hnn : 0 ≤ normSquare u := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases lt_or_eq_of_le hnn with hp | he
  · exact hp
  · exact False.elim (hn he.symm)

end SupportedTiling

/- Independently written helper module: FrameEquiv. -/

namespace SupportedTiling

def rotateLinear (u : EPlane) : EPlane →ₗ[ℝ] Plane where
  toFun := rotate u
  map_add' p q := by
    apply Prod.ext <;> simp [rotate] <;> ring
  map_smul' s p := by
    apply Prod.ext <;> simp [rotate] <;> ring

theorem rotate_injective (u : EPlane) (hu : u ≠ 0) : Function.Injective (rotate u) := by
  intro p q he
  have hd := rotate_dist_square u p q
  rw [he] at hd
  have hz : pairDistSquare (rotate u q) (rotate u q) = 0 := by simp [pairDistSquare]
  rw [hz] at hd
  have hs : dist p q ^ 2 = 0 := (mul_eq_zero.mp hd.symm).resolve_left (ne_of_gt (normSquare_pos hu))
  exact dist_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hs)

def rotateEquiv (u : EPlane) (hu : u ≠ 0) : EPlane ≃ₗ[ℝ] Plane :=
  (rotateLinear u).linearEquivOfInjective (rotate_injective u hu) (by
    simp [EPlane,Plane,Module.finrank_prod])

@[simp] theorem rotateEquiv_apply (u : EPlane) (hu : u ≠ 0) (p : EPlane) :
    rotateEquiv u hu p = rotate u p := rfl

def frameEquiv (X Y : EPlane) (hXY : X ≠ Y) : EPlane ≃ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ EPlane (-X)).trans
    (rotateEquiv (Y-X) (sub_ne_zero.mpr (Ne.symm hXY))).toAffineEquiv

@[simp] theorem frameEquiv_apply (X Y : EPlane) (hXY : X ≠ Y) (p : EPlane) :
    frameEquiv X Y hXY p = rotate (Y-X) (p-X) := by
  change rotate (Y-X) (-X+p) = rotate (Y-X) (p-X)
  congr 1
  rw [sub_eq_add_neg,add_comm]

def frameHomeomorph (X Y : EPlane) (hXY : X ≠ Y) : EPlane ≃ₜ Plane :=
  (Homeomorph.subRight X).trans
    (rotateEquiv (Y-X) (sub_ne_zero.mpr (Ne.symm hXY))).toContinuousLinearEquiv.toHomeomorph

@[simp] theorem frameHomeomorph_apply (X Y : EPlane) (hXY : X ≠ Y) (p : EPlane) :
    frameHomeomorph X Y hXY p = frameEquiv X Y hXY p :=
  (frameEquiv_apply X Y hXY p).symm

theorem frameEquiv_continuous (X Y : EPlane) (hXY : X ≠ Y) :
    Continuous (frameEquiv X Y hXY) := by
  change Continuous (fun p => frameEquiv X Y hXY p)
  have hr := (rotateEquiv (Y-X) (sub_ne_zero.mpr (Ne.symm hXY))).toContinuousLinearEquiv.continuous
  simpa only [LinearEquiv.coe_toContinuousLinearEquiv',rotateEquiv_apply,Function.comp_def,
    frameEquiv_apply] using hr.comp (show Continuous (fun p : EPlane => p-X) from
      continuous_id.sub continuous_const)

theorem frameEquiv_dist_square (X Y : EPlane) (hXY : X ≠ Y) (p q : EPlane) :
    pairDistSquare (frameEquiv X Y hXY p) (frameEquiv X Y hXY q) =
      normSquare (Y-X) * dist p q ^ 2 := by
  simp only [frameEquiv_apply,rotate_dist_square,dist_sub_right]

theorem frameEquiv_left (X Y : EPlane) (hXY : X ≠ Y) :
    frameEquiv X Y hXY X = (0,0) := by simp [rotate]

theorem frameEquiv_right (X Y : EPlane) (hXY : X ≠ Y) :
    frameEquiv X Y hXY Y = (normSquare (Y-X),0) := by
  simp only [frameEquiv_apply]
  apply Prod.ext <;> dsimp [rotate,normSquare] <;> ring

end SupportedTiling

/- Independently written helper module: CongruenceCounting. -/

open scoped BigOperators

namespace SupportedTiling
namespace FlatTriangle

def edgeSum (T : FlatTriangle) : ℝ :=
  (T.b-T.a)^2+(T.c-T.a)^2+(T.c-T.b)^2+2*T.h^2

def areaSquare (T : FlatTriangle) : ℝ := (T.b-T.a)^2*T.h^2

theorem edgeSum_identity (T : FlatTriangle) :
    2*T.edgeSum = 3*(T.b-T.a)^2+(T.a+T.b-2*T.c)^2+4*T.h^2 := by
  dsimp [edgeSum]
  ring

theorem fan_card_le_two {ι : Type*} [Fintype ι] (Ts : ι → FlatTriangle) (c h : ℝ)
    (hc : ∀ i, (Ts i).c = c) (hh : ∀ i, (Ts i).h = h)
    (hdis : ∀ i j, i ≠ j → Disjoint (Ts i).core (Ts j).core)
    (hsum : ∀ i j, (Ts i).edgeSum = (Ts j).edgeSum)
    (harea : ∀ i j, (Ts i).areaSquare = (Ts j).areaSquare) :
    Fintype.card ι ≤ 2 := by
  classical
  by_contra hsmall
  have hne : Fintype.card ι ≠ 0 := by intro hz; simp [hz] at hsmall
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
  let i₀ : ι := Classical.arbitrary ι
  have hp : 0 < h := by simpa only [hh i₀] using (Ts i₀).hh
  have hpn : h ≠ 0 := ne_of_gt hp
  have hw (i : ι) : (Ts i).b-(Ts i).a = (Ts i₀).b-(Ts i₀).a := by
    have he := harea i i₀
    dsimp [areaSquare] at he
    rw [hh i,hh i₀] at he
    have hs : ((Ts i).b-(Ts i).a)^2 = ((Ts i₀).b-(Ts i₀).a)^2 :=
      mul_right_cancel₀ (pow_ne_zero 2 hpn) he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact he
    · have hi := (Ts i).hab
      have h0 := (Ts i₀).hab
      linarith
  let z : ι → ℝ := fun i => (Ts i).a+(Ts i).b-2*c
  have hz (i : ι) : (z i)^2 = (z i₀)^2 := by
    have hi := (Ts i).edgeSum_identity
    have h0 := (Ts i₀).edgeSum_identity
    rw [hc i,hh i] at hi
    rw [hc i₀,hh i₀] at h0
    have hs := hsum i i₀
    have hwi := congrArg (fun x : ℝ => x^2) (hw i)
    dsimp [z]
    nlinarith
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    have hi := hw i
    have hj := hw j
    dsimp [z] at he
    have ha : (Ts i).a = (Ts j).a := by linarith
    have hb : (Ts i).b = (Ts j).b := by linarith
    have hcore : (Ts i).core = (Ts j).core := by
      ext p
      simp only [core,lower,upper,ha,hb,hc i,hc j,hh i,hh j]
    obtain ⟨p,hpi⟩ := (Ts i).core_nonempty
    have hpj : p ∈ (Ts j).core := hcore ▸ hpi
    exact Set.disjoint_left.mp (hdis i j hij) hpi hpj
  have himage : Finset.univ.image z ⊆ ({z i₀,-z i₀} : Finset ℝ) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz i) with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he))
  have hpair : ({z i₀,-z i₀} : Finset ℝ).card ≤ 2 := by
    exact Finset.card_le_two
  have hcard := (Finset.card_le_card himage).trans hpair
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ] at hcard
  exact hsmall hcard

end FlatTriangle
end SupportedTiling

/- Independently written helper module: CongruenceMetric. -/

open scoped BigOperators
namespace SupportedTiling

def edgeMoment (n : ℕ) (P : Fin 3 → EPlane) : ℝ :=
  ∑ i, ∑ j, (dist (P i) (P j)^2)^n

def pairMoment (n : ℕ) (P : Fin 3 → Plane) : ℝ :=
  ∑ i, ∑ j, pairDistSquare (P i) (P j)^n

theorem double_sum_perm (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, f (σ i) (σ j)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ j, f (σ i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp σ (f (σ i))
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, f i j)

theorem congruent_edgeMoment (n : ℕ) (P Q : Fin 3 → EPlane)
    (f : EPlane ≃ᵢ EPlane) (σ : Equiv.Perm (Fin 3))
    (hf : ∀ i, f (P i) = Q (σ i)) : edgeMoment n P = edgeMoment n Q := by
  unfold edgeMoment
  calc
    _ = ∑ i, ∑ j, (dist (Q (σ i)) (Q (σ j))^2)^n := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← hf i,← hf j,f.dist_eq]
    _ = _ := double_sum_perm σ (fun i j => (dist (Q i) (Q j)^2)^n)

theorem frame_pairMoment (n : ℕ) (P : Fin 3 → EPlane)
    (X Y : EPlane) (hXY : X ≠ Y) :
    pairMoment n (fun i => frameEquiv X Y hXY (P i)) =
      normSquare (Y-X)^n * edgeMoment n P := by
  simp only [pairMoment,edgeMoment,frameEquiv_dist_square,mul_pow,Finset.mul_sum]

namespace FlatTriangle

def vertices (T : FlatTriangle) : Fin 3 → Plane := ![(T.a,0),(T.b,0),(T.c,T.h)]

theorem pairMoment_one (T : FlatTriangle) : pairMoment 1 T.vertices = 2*T.edgeSum := by
  norm_num [pairMoment,vertices,Fin.sum_univ_succ,pairDistSquare,edgeSum]
  ring

theorem heron_moment (T : FlatTriangle) :
    pairMoment 1 T.vertices ^ 2 - 4*pairMoment 2 T.vertices = 16*T.areaSquare := by
  norm_num [pairMoment,vertices,Fin.sum_univ_succ,pairDistSquare,areaSquare]
  ring

theorem same_invariants_of_moments (T U : FlatTriangle)
    (h₁ : pairMoment 1 T.vertices = pairMoment 1 U.vertices)
    (h₂ : pairMoment 2 T.vertices = pairMoment 2 U.vertices) :
    T.edgeSum = U.edgeSum ∧ T.areaSquare = U.areaSquare := by
  constructor
  · rw [pairMoment_one,pairMoment_one] at h₁
    linarith
  · have ht := T.heron_moment
    have hu := U.heron_moment
    rw [h₁,h₂] at ht
    linarith

end FlatTriangle
end SupportedTiling

/- Independently written helper module: FlatCellHull. -/

open Set
open scoped BigOperators
namespace SupportedTiling.FlatTriangle

theorem vertices_mem (T : FlatTriangle) (i : Fin 3) : T.vertices i ∈ T.cell := by
  fin_cases i
  · simp [vertices,cell,T.hh.le,T.hab.le]
  · simp [vertices,cell,T.hh.le,T.hab.le]
  · exact T.apex_mem

theorem cell_eq_convexHull (T : FlatTriangle) :
    T.cell = convexHull ℝ (range T.vertices) := by
  apply Subset.antisymm
  · intro p hp
    let wl : ℝ := (T.upper p.2-p.1)/(T.b-T.a)
    let wr : ℝ := (p.1-T.lower p.2)/(T.b-T.a)
    let wt : ℝ := p.2/T.h
    let w : Fin 3 → ℝ := ![wl,wr,wt]
    have hW : 0 < T.b-T.a := sub_pos.mpr T.hab
    have hWn := ne_of_gt hW
    have hhn := ne_of_gt T.hh
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · exact div_nonneg (sub_nonneg.mpr hp.2.2.2) hW.le
      · exact div_nonneg (sub_nonneg.mpr hp.2.2.1) hW.le
      · exact div_nonneg hp.1 T.hh.le
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_succ,w]
      dsimp [wl,wr,wt,lower,upper]
      field_simp [hWn,hhn]
      ring
    have hm := (convex_convexHull ℝ (range T.vertices)).sum_mem hw hsum
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
    have hid : (∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • T.vertices i) = p := by
      apply Prod.ext
      · simp [Fin.sum_univ_succ,w,vertices,wl,wr,wt,lower,upper]
        field_simp [hWn,hhn]
        ring
      · simp [Fin.sum_univ_succ,w,vertices,wl,wr,wt]
        field_simp [hhn]
    exact hid ▸ hm
  · exact convexHull_min (range_subset_iff.mpr T.vertices_mem) T.cell_convex

end SupportedTiling.FlatTriangle

/- Independently written helper module: SliceBase. -/

open Set Filter
open scoped Topology

namespace SupportedTiling
namespace FlatTriangle

theorem eventually_core_at_base (T : FlatTriangle) (x : ℝ) (hx : x ∈ Ioo T.a T.b) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), (x,y) ∈ T.core := by
  have hl : ∀ᶠ y in 𝓝 (0 : ℝ), T.lower y < x :=
    (isOpen_lt (by unfold lower; fun_prop) continuous_const).mem_nhds (by simpa using hx.1)
  have hr : ∀ᶠ y in 𝓝 (0 : ℝ), x < T.upper y :=
    (isOpen_lt continuous_const (by unfold upper; fun_prop)).mem_nhds (by simpa using hx.2)
  have hh : ∀ᶠ y in 𝓝 (0 : ℝ), y < T.h := isOpen_Iio.mem_nhds T.hh
  have hpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  change ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ y < T.h ∧ T.lower y < x ∧ x < T.upper y
  exact hpos.and ((hh.filter_mono nhdsWithin_le_nhds).and
    ((hl.filter_mono nhdsWithin_le_nhds).and (hr.filter_mono nhdsWithin_le_nhds)))

theorem disjoint_base_of_disjoint_core (T U : FlatTriangle) (h : Disjoint T.core U.core) :
    Disjoint (Ioo T.a T.b) (Ioo U.a U.b) := by
  apply Set.disjoint_left.mpr
  intro x hx hxu
  have he := (T.eventually_core_at_base x hx).and (U.eventually_core_at_base x hxu)
  obtain ⟨y,hyt,hyu⟩ := he.exists
  exact Set.disjoint_left.mp h hyt hyu

theorem cell_subset_closure_positive (T : FlatTriangle) :
    T.cell ⊆ closure (T.cell ∩ {p : Plane | 0 < p.2}) := by
  intro p hp
  have hopen : openSegment ℝ (T.c,T.h) p ⊆ T.cell ∩ {q : Plane | 0 < q.2} := by
    rintro q ⟨s,t,hs,ht,hst,rfl⟩
    refine ⟨T.cell_convex T.apex_mem hp hs.le ht.le hst, ?_⟩
    change 0 < s*T.h+t*p.2
    exact add_pos_of_pos_of_nonneg (mul_pos hs T.hh) (mul_nonneg ht.le hp.1)
  exact closure_mono hopen (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))

theorem closure_positive_eq (T : FlatTriangle) :
    closure (T.cell ∩ {p : Plane | 0 < p.2}) = T.cell := by
  apply Set.Subset.antisymm
  · exact closure_minimal inter_subset_left T.cell_closed
  · exact T.cell_subset_closure_positive

end FlatTriangle

theorem horizontal_slice_convex {C : Set Plane} (hC : Convex ℝ C) (y : ℝ) :
    Convex ℝ {x : ℝ | (x,y) ∈ C} := by
  intro x hx z hz s t hs ht hst
  change (s*x+t*z,y) ∈ C
  have he : s • (x,y)+t • (z,y) = (s*x+t*z,y) := by
    apply Prod.ext
    · rfl
    · change s*y+t*y = y
      rw [← add_mul,hst,one_mul]
  rw [← he]
  exact hC hx hz hs ht hst

end SupportedTiling

/- Independently written helper module: IntervalWidth. -/

open Set MeasureTheory
open scoped BigOperators

namespace SupportedTiling

theorem interval_union_length {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) :
    volume.real (⋃ i, Icc (a i) (b i)) = ∑ i, (b i-a i) := by
  classical
  have haed : Set.Pairwise (↑(Finset.univ : Finset ι))
      (fun i j => AEDisjoint volume (Icc (a i) (b i)) (Icc (a j) (b j))) := by
    intro i hi j hj hij
    exact (hd i j hij).aedisjoint.congr Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
  have hm := measureReal_biUnion_finset₀ (μ := (volume : Measure ℝ))
    (s := (Finset.univ : Finset ι)) (f := fun i => Icc (a i) (b i)) haed
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun _ _ => by simp)
  calc
    volume.real (⋃ i, Icc (a i) (b i)) = ∑ i, volume.real (Icc (a i) (b i)) := by
      simpa using hm
    _ = ∑ i, (b i-a i) := Finset.sum_congr rfl (fun i _ => Real.volume_real_Icc_of_le (hab i))

theorem sum_lengths_of_interval_cover {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (L R : ℝ) (hLR : L ≤ R) (hcover : (⋃ i, Icc (a i) (b i)) = Icc L R) :
    ∑ i, (b i-a i) = R-L := by
  have hm := interval_union_length a b hab hd
  rw [hcover, Real.volume_real_Icc_of_le hLR] at hm
  exact hm.symm

theorem cover_width_le_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i) (L R : ℝ) (hLR : L ≤ R)
    (hcover : Icc L R ⊆ ⋃ i, Icc (a i) (b i)) :
    R-L ≤ ∑ i, (b i-a i) := by
  have hu : (volume : Measure ℝ) (⋃ i, Icc (a i) (b i)) ≤
      ∑ i, (volume : Measure ℝ) (Icc (a i) (b i)) := by
    simpa only [tsum_fintype] using
      (measure_iUnion_le (μ := (volume : Measure ℝ)) (fun i => Icc (a i) (b i)))
  have hm := (measure_mono hcover).trans hu
  have hnn : 0 ≤ ∑ i, (b i-a i) := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hab i))
  have hs : (∑ i, ENNReal.ofReal (b i-a i)) = ENNReal.ofReal (∑ i, (b i-a i)) :=
    (ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))).symm
  have he : ENNReal.ofReal (R-L) ≤ ENNReal.ofReal (∑ i, (b i-a i)) := by
    simpa only [Real.volume_Icc, hs] using hm
  have hr := ENNReal.toReal_mono (by simp : ENNReal.ofReal (∑ i, (b i-a i)) ≠ ⊤) he
  simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hLR), ENNReal.toReal_ofReal hnn] using hr

end SupportedTiling

/- Independently written helper module: FanRigidity. -/

open Set
open scoped BigOperators

namespace SupportedTiling

def unionCells {ι : Type*} (Ts : ι → FlatTriangle) : Set Plane := ⋃ i, (Ts i).cell

theorem slice_union_eq {ι : Type*} (Ts : ι → FlatTriangle) (y : ℝ)
    (hy : 0 ≤ y) (hyh : ∀ i, y ≤ (Ts i).h) :
    {x : ℝ | (x,y) ∈ unionCells Ts} =
      ⋃ i, Icc ((Ts i).lower y) ((Ts i).upper y) := by
  ext x
  simp only [unionCells,Set.mem_iUnion,FlatTriangle.cell,Set.mem_setOf_eq,Set.mem_Icc]
  constructor
  · rintro ⟨i,_,_,hl,hr⟩
    exact ⟨i,hl,hr⟩
  · rintro ⟨i,hl,hr⟩
    exact ⟨i,hy,hyh i,hl,hr⟩

theorem base_union_eq {ι : Type*} (Ts : ι → FlatTriangle) :
    {x : ℝ | (x,0) ∈ unionCells Ts} = ⋃ i, Icc (Ts i).a (Ts i).b := by
  simpa only [FlatTriangle.lower_zero,FlatTriangle.upper_zero] using
    slice_union_eq Ts 0 (le_refl 0) (fun i => (Ts i).hh.le)

theorem convex_point_above_base {C : Set Plane} (hC : Convex ℝ C)
    (a c H y : ℝ) (hH : 0 < H) (hy : 0 ≤ y) (hyH : y ≤ H)
    (ha : (a,0) ∈ C) (hc : (c,H) ∈ C) :
    (a+(c-a)*(y/H),y) ∈ C := by
  have hl : 0 ≤ y/H := div_nonneg hy hH.le
  have hr : y/H ≤ 1 := (div_le_iff₀ hH).mpr (by simpa using hyH)
  have he : (1-y/H) • (a,0)+(y/H) • (c,H) = (a+(c-a)*(y/H),y) := by
    apply Prod.ext
    · change (1-y/H)*a+(y/H)*c = a+(c-a)*(y/H)
      ring
    · change (1-y/H)*0+(y/H)*H = y
      field_simp [ne_of_gt hH] <;> ring
  rw [← he]
  exact hC ha hc (sub_nonneg.mpr hr) hl (by ring)

theorem convex_horizontal_interval {C : Set Plane} (hC : Convex ℝ C)
    (a b y : ℝ) (hab : a ≤ b) (ha : (a,y) ∈ C) (hb : (b,y) ∈ C) :
    Icc a b ⊆ {x : ℝ | (x,y) ∈ C} := by
  have hs := (horizontal_slice_convex hC y).segment_subset ha hb
  rwa [segment_eq_Icc hab] at hs

theorem height_rigidity {ι : Type*} [Fintype ι] (Ts : ι → FlatTriangle)
    (hC : Convex ℝ (unionCells Ts)) (L R : ℝ) (hLR : L < R)
    (hL : (L,0) ∈ unionCells Ts) (hR : (R,0) ∈ unionCells Ts)
    (hbase : ∑ i, ((Ts i).b-(Ts i).a) = R-L)
    (iH : ι) (hmax : ∀ i, (Ts i).h ≤ (Ts iH).h)
    (y : ℝ) (hy : 0 < y) (hsmall : ∀ i, y < (Ts i).h) :
    ∀ i, (Ts i).h = (Ts iH).h := by
  classical
  let H := (Ts iH).h
  let c := (Ts iH).c
  let ratio := y/H
  have hH : 0 < H := (Ts iH).hh
  have hyl : y < H := hsmall iH
  have hl : ratio < 1 := (div_lt_iff₀ hH).mpr (by simpa using hyl)
  have hlen : (R+(c-R)*ratio)-(L+(c-L)*ratio) = (R-L)*(1-ratio) := by ring
  have hordered : L+(c-L)*ratio ≤ R+(c-R)*ratio := by
    have hp : 0 < (R-L)*(1-ratio) := mul_pos (sub_pos.mpr hLR) (sub_pos.mpr hl)
    linarith
  have htop : (c,H) ∈ unionCells Ts := Set.mem_iUnion.mpr ⟨iH,(Ts iH).apex_mem⟩
  have hleft := convex_point_above_base hC L c H y hH hy.le hyl.le hL htop
  have hright := convex_point_above_base hC R c H y hH hy.le hyl.le hR htop
  have hcover := convex_horizontal_interval hC _ _ _ hordered hleft hright
  rw [slice_union_eq Ts y hy.le (fun i => (hsmall i).le)] at hcover
  have hwidth := cover_width_le_sum (fun i => (Ts i).lower y) (fun i => (Ts i).upper y)
    (fun i => ((Ts i).lower_lt_upper y (hsmall i)).le)
    (L+(c-L)*ratio) (R+(c-R)*ratio) hordered hcover
  rw [hlen] at hwidth
  have hle (i : ι) : (Ts i).upper y-(Ts i).lower y ≤
      ((Ts i).b-(Ts i).a)*(1-ratio) := by
    have hd : y/H ≤ y/(Ts i).h :=
      (div_le_div_iff₀ hH (Ts i).hh).mpr (mul_le_mul_of_nonneg_left (hmax i) hy.le)
    rw [(Ts i).width]
    exact mul_le_mul_of_nonneg_left (by dsimp [ratio]; linarith) (sub_nonneg.mpr (Ts i).hab.le)
  have hsum : (∑ i, ((Ts i).b-(Ts i).a)*(1-ratio)) = (R-L)*(1-ratio) := by
    rw [← Finset.sum_mul,hbase]
  intro i
  by_contra hne
  have hlt : (Ts i).h < H := by
    rcases lt_or_eq_of_le (hmax i) with hs | hs
    · exact hs
    · exact False.elim (hne hs)
  have hd : y/H < y/(Ts i).h :=
    (div_lt_div_iff₀ hH (Ts i).hh).mpr (mul_lt_mul_of_pos_left hlt hy)
  have hstrict : (Ts i).upper y-(Ts i).lower y < ((Ts i).b-(Ts i).a)*(1-ratio) := by
    rw [(Ts i).width]
    apply mul_lt_mul_of_pos_left _ (sub_pos.mpr (Ts i).hab)
    dsimp [ratio]
    linarith
  have ht := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hle j)
    ⟨i,Finset.mem_univ i,hstrict⟩
  rw [hsum] at ht
  linarith

end SupportedTiling

/- Independently written helper module: FiniteFan. -/

open Set
open scoped BigOperators
namespace SupportedTiling

theorem base_endpoints (T : FlatTriangle) : (T.a,0) ∈ T.cell ∧ (T.b,0) ∈ T.cell := by
  simp [FlatTriangle.cell,T.hh.le,T.hab.le]

theorem convex_base_interval {ι : Type*} [Fintype ι] [Nonempty ι]
    (Ts : ι → FlatTriangle) (hC : Convex ℝ (unionCells Ts)) :
    ∃ L R : ℝ, L < R ∧ (L,0) ∈ unionCells Ts ∧ (R,0) ∈ unionCells Ts ∧
      (⋃ i, Icc (Ts i).a (Ts i).b) = Icc L R := by
  classical
  obtain ⟨iL,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => (Ts i).a) Finset.univ_nonempty
  obtain ⟨iR,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => (Ts i).b) Finset.univ_nonempty
  let L := (Ts iL).a
  let R := (Ts iR).b
  have hLR : L < R := (hmin iR (Finset.mem_univ iR)).trans_lt (Ts iR).hab
  have hL : (L,0) ∈ unionCells Ts := mem_iUnion.mpr ⟨iL,(base_endpoints (Ts iL)).1⟩
  have hR : (R,0) ∈ unionCells Ts := mem_iUnion.mpr ⟨iR,(base_endpoints (Ts iR)).2⟩
  refine ⟨L,R,hLR,hL,hR,Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨(hmin i (Finset.mem_univ i)).trans hi.1,
      hi.2.trans (hmax i (Finset.mem_univ i))⟩
  · rw [← base_union_eq Ts]
    exact convex_horizontal_interval hC L R 0 hLR.le hL hR

theorem apex_slice_union_eq {ι : Type*} (Ts : ι → FlatTriangle)
    (H : ℝ) (hheight : ∀ i, (Ts i).h = H) :
    {x : ℝ | (x,H) ∈ unionCells Ts} = ⋃ i, Icc (Ts i).c (Ts i).c := by
  ext x
  simp only [unionCells,mem_iUnion,mem_setOf_eq]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [← hheight i] at hi
    exact ⟨by simpa only [FlatTriangle.lower_height] using hi.2.2.1,
      by simpa only [FlatTriangle.upper_height] using hi.2.2.2⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [← hheight i]
    exact ⟨(Ts i).hh.le,le_rfl,
      by simpa only [FlatTriangle.lower_height] using hi.1,
      by simpa only [FlatTriangle.upper_height] using hi.2⟩

theorem common_height_common_apex {ι : Type*} [Fintype ι]
    (Ts : ι → FlatTriangle) (hC : Convex ℝ (unionCells Ts))
    (H : ℝ) (hheight : ∀ i, (Ts i).h = H) (i₀ : ι) :
    ∀ i, (Ts i).c = (Ts i₀).c := by
  intro i
  have hpoint (j : ι) : ((Ts j).c,H) ∈ unionCells Ts :=
    mem_iUnion.mpr ⟨j,by rw [← hheight j]; exact (Ts j).apex_mem⟩
  have hle (j k : ι) (hj : (Ts j).c ≤ (Ts k).c) : (Ts k).c ≤ (Ts j).c := by
    have hc := convex_horizontal_interval hC _ _ H hj (hpoint j) (hpoint k)
    rw [apex_slice_union_eq Ts H hheight] at hc
    have hw := cover_width_le_sum (fun j => (Ts j).c) (fun j => (Ts j).c)
      (fun _ => le_refl _) _ _ hj hc
    simp only [sub_self,Finset.sum_const_zero] at hw
    linarith
  rcases le_total (Ts i).c (Ts i₀).c with h | h
  · exact le_antisymm h (hle i i₀ h)
  · exact le_antisymm (hle i₀ i h) h

theorem convex_disjoint_fan_common_apex {ι : Type*} [Fintype ι] [Nonempty ι]
    (Ts : ι → FlatTriangle) (hC : Convex ℝ (unionCells Ts))
    (hdis : ∀ i j, i ≠ j → Disjoint (Ts i).core (Ts j).core) :
    ∃ c H : ℝ, (∀ i, (Ts i).c = c) ∧ (∀ i, (Ts i).h = H) := by
  classical
  obtain ⟨L,R,hLR,hL,hR,hcover⟩ := convex_base_interval Ts hC
  have hbase := sum_lengths_of_interval_cover (fun i => (Ts i).a) (fun i => (Ts i).b)
    (fun i => (Ts i).hab.le)
    (fun i j hij => FlatTriangle.disjoint_base_of_disjoint_core _ _ (hdis i j hij))
    L R hLR.le hcover
  obtain ⟨iH,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => (Ts i).h) Finset.univ_nonempty
  obtain ⟨im,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => (Ts i).h) Finset.univ_nonempty
  have hm := (Ts im).hh
  have hsmall (i : ι) : (Ts im).h/2 < (Ts i).h := by
    have hi := hmin i (Finset.mem_univ i)
    linarith
  have hh := height_rigidity Ts hC L R hLR hL hR hbase iH
    (fun i => hmax i (Finset.mem_univ i)) ((Ts im).h/2) (by linarith) hsmall
  exact ⟨(Ts iH).c,(Ts iH).h,common_height_common_apex Ts hC _ hh iH,hh⟩

theorem convex_disjoint_congruent_fan_card_le_two {ι : Type*} [Fintype ι]
    (Ts : ι → FlatTriangle) (hC : Convex ℝ (unionCells Ts))
    (hdis : ∀ i j, i ≠ j → Disjoint (Ts i).core (Ts j).core)
    (hsum : ∀ i j, (Ts i).edgeSum = (Ts j).edgeSum)
    (harea : ∀ i j, (Ts i).areaSquare = (Ts j).areaSquare) :
    Fintype.card ι ≤ 2 := by
  classical
  by_cases hne : Nonempty ι
  · letI := hne
    obtain ⟨c,H,hc,hh⟩ := convex_disjoint_fan_common_apex Ts hC hdis
    exact FlatTriangle.fan_card_le_two Ts c H hc hh hdis hsum harea
  · haveI : IsEmpty ι := not_nonempty_iff.mp hne
    simp

end SupportedTiling

/- Independently written helper module: SplitConvex. -/

open Set
namespace SupportedTiling

def reflect (p : Plane) : Plane := (p.1,-p.2)

@[simp] theorem reflect_reflect (p : Plane) : reflect (reflect p) = p := by simp [reflect]

def reflectLinear : Plane →ₗ[ℝ] Plane where
  toFun := reflect
  map_add' p q := by apply Prod.ext <;> simp [reflect] <;> ring
  map_smul' s p := by apply Prod.ext <;> simp [reflect]

theorem reflect_image_twice (S : Set Plane) : reflect '' (reflect '' S) = S := by
  ext p
  constructor
  · rintro ⟨q,⟨r,hr,rfl⟩,rfl⟩
    simpa using hr
  · intro hp
    exact ⟨reflect p,⟨p,hp,rfl⟩,reflect_reflect p⟩

theorem convex_positive : Convex ℝ {p : Plane | 0 < p.2} := by
  intro p hp q hq s t hs ht hst
  change 0 < s*p.2+t*q.2
  by_cases hsp : 0 < s
  · exact add_pos_of_pos_of_nonneg (mul_pos hsp hp) (mul_nonneg ht hq.le)
  · have hz : s = 0 := le_antisymm (le_of_not_gt hsp) hs
    have htz : t = 1 := by linarith
    simpa [hz,htz] using hq

theorem positive_union_eq {ι κ : Type*} (A : ι → FlatTriangle) (B : κ → FlatTriangle) :
    (unionCells A ∪ reflect '' unionCells B) ∩ {p : Plane | 0 < p.2} =
      unionCells A ∩ {p : Plane | 0 < p.2} := by
  ext p
  constructor
  · rintro ⟨h,hp⟩
    rcases h with h | ⟨q,hq,rfl⟩
    · exact ⟨h,hp⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      have hz := hi.1
      change 0 < -q.2 at hp
      linarith
  · rintro ⟨hp,hpos⟩
    exact ⟨Or.inl hp,hpos⟩

theorem union_closure_positive {ι : Type*} [Fintype ι] (A : ι → FlatTriangle) :
    closure (unionCells A ∩ {p : Plane | 0 < p.2}) = unionCells A := by
  apply Subset.antisymm
  · exact closure_minimal inter_subset_left (isClosed_iUnion_of_finite (fun i => (A i).cell_closed))
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hs : (A i).cell ∩ {p : Plane | 0 < p.2} ⊆
        unionCells A ∩ {p : Plane | 0 < p.2} := by
      rintro q ⟨hq,hpos⟩
      exact ⟨mem_iUnion.mpr ⟨i,hq⟩,hpos⟩
    exact closure_mono hs ((A i).cell_subset_closure_positive hi)

theorem upper_fan_convex {ι κ : Type*} [Fintype ι]
    (A : ι → FlatTriangle) (B : κ → FlatTriangle)
    (hC : Convex ℝ (unionCells A ∪ reflect '' unionCells B)) :
    Convex ℝ (unionCells A) := by
  have hp := (hC.inter convex_positive).closure
  rw [positive_union_eq A B,union_closure_positive A] at hp
  exact hp

theorem lower_fan_convex {ι κ : Type*} [Fintype κ]
    (A : ι → FlatTriangle) (B : κ → FlatTriangle)
    (hC : Convex ℝ (unionCells A ∪ reflect '' unionCells B)) :
    Convex ℝ (unionCells B) := by
  have hr := hC.linear_image reflectLinear
  have he : reflectLinear '' (unionCells A ∪ reflect '' unionCells B) =
      unionCells B ∪ reflect '' unionCells A := by
    change reflect '' (unionCells A ∪ reflect '' unionCells B) = _
    rw [image_union,reflect_image_twice,union_comm]
  rw [he] at hr
  exact upper_fan_convex B A hr

theorem zero_in_closure_positive {C : Set Plane} (hC : Convex ℝ C)
    (q p : Plane) (hq : q ∈ C) (hp : p ∈ C) (hqpos : 0 < q.2) (hpzero : p.2 = 0) :
    p ∈ closure (C ∩ {r : Plane | 0 < r.2}) := by
  have ho : openSegment ℝ q p ⊆ C ∩ {r : Plane | 0 < r.2} := by
    rintro r ⟨s,t,hs,ht,hst,rfl⟩
    refine ⟨hC hq hp hs.le ht.le hst,?_⟩
    change 0 < s*q.2+t*p.2
    rw [hpzero,mul_zero,add_zero]
    exact mul_pos hs hqpos
  exact closure_mono ho (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))

theorem upper_base_eq_global {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (A : ι → FlatTriangle) (B : κ → FlatTriangle)
    (hC : Convex ℝ (unionCells A ∪ reflect '' unionCells B)) :
    {x : ℝ | (x,0) ∈ unionCells A} =
      {x : ℝ | (x,0) ∈ unionCells A ∪ reflect '' unionCells B} := by
  ext x
  constructor
  · exact Or.inl
  · intro hx
    let i := Classical.arbitrary ι
    have hq : ((A i).c,(A i).h) ∈ unionCells A ∪ reflect '' unionCells B :=
      Or.inl (mem_iUnion.mpr ⟨i,(A i).apex_mem⟩)
    have hp := zero_in_closure_positive hC ((A i).c,(A i).h) (x,0) hq hx (A i).hh rfl
    rw [positive_union_eq A B,union_closure_positive A] at hp
    exact hp

theorem common_base {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : ι → FlatTriangle) (B : κ → FlatTriangle)
    (hC : Convex ℝ (unionCells A ∪ reflect '' unionCells B)) :
    {x : ℝ | (x,0) ∈ unionCells A} = {x : ℝ | (x,0) ∈ unionCells B} := by
  have hr := hC.linear_image reflectLinear
  have he : reflectLinear '' (unionCells A ∪ reflect '' unionCells B) =
      unionCells B ∪ reflect '' unionCells A := by
    change reflect '' (unionCells A ∪ reflect '' unionCells B) = _
    rw [image_union,reflect_image_twice,union_comm]
  rw [he] at hr
  rw [upper_base_eq_global A B hC,upper_base_eq_global B A hr]
  ext x
  simp only [mem_setOf_eq,mem_union,mem_image]
  have hz : reflect (x,0) = (x,0) := by simp [reflect]
  constructor
  · rintro (h | ⟨q,hq,hqx⟩)
    · exact Or.inr ⟨(x,0),h,hz⟩
    · have heq : q = (x,0) := by
        have := congrArg reflect hqx
        simpa [hz] using this
      exact Or.inl (heq ▸ hq)
  · rintro (h | ⟨q,hq,hqx⟩)
    · exact Or.inr ⟨(x,0),h,hz⟩
    · have heq : q = (x,0) := by
        have := congrArg reflect hqx
        simpa [hz] using this
      exact Or.inl (heq ▸ hq)

end SupportedTiling

/- Independently written helper module: SupportedTriangle. -/

open Set
namespace SupportedTiling

def orientedVertices (up : Bool) (T : FlatTriangle) : Fin 3 → Plane :=
  if up then T.vertices else fun i => reflect (T.vertices i)

def orientedCell (up : Bool) (T : FlatTriangle) : Set Plane :=
  if up then T.cell else reflect '' T.cell

theorem nonzero_apex_height (P : Fin 3 → Plane) (hP : AffineIndependent ℝ P)
    (h₀ : (P 0).2 = 0) (h₁ : (P 1).2 = 0) : (P 2).2 ≠ 0 := by
  intro hz
  have hzero : ∀ i, (P i).2 = 0 := by intro i; fin_cases i <;> assumption
  apply (affineIndependent_iff_not_collinear.mp hP)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0,0),(1,0),?_⟩
  rintro q ⟨i,rfl⟩
  refine ⟨(P i).1,?_⟩
  apply Prod.ext <;> simp [hzero]

theorem ordered_flat_representation (P : Fin 3 → Plane)
    (h₀ : (P 0).2 = 0) (h₁ : (P 1).2 = 0)
    (hab : (P 0).1 < (P 1).1) (h₂ : (P 2).2 ≠ 0) :
    ∃ (T : FlatTriangle) (up : Bool), orientedVertices up T = P := by
  by_cases hp : 0 < (P 2).2
  · let T : FlatTriangle := ⟨(P 0).1,(P 1).1,(P 2).1,(P 2).2,hab,hp⟩
    refine ⟨T,true,?_⟩
    funext i
    fin_cases i <;> apply Prod.ext <;> simp [orientedVertices,FlatTriangle.vertices,T,h₀,h₁]
  · have hn : 0 < -(P 2).2 := by
      have hle := le_of_not_gt hp
      have hlt : (P 2).2 < 0 := lt_of_le_of_ne hle h₂
      linarith
    let T : FlatTriangle := ⟨(P 0).1,(P 1).1,(P 2).1,-(P 2).2,hab,hn⟩
    refine ⟨T,false,?_⟩
    funext i
    fin_cases i <;> apply Prod.ext <;> simp [orientedVertices,FlatTriangle.vertices,T,reflect,h₀,h₁]

theorem flat_representation (P : Fin 3 → Plane) (hP : AffineIndependent ℝ P)
    (h₀ : (P 0).2 = 0) (h₁ : (P 1).2 = 0) :
    ∃ (T : FlatTriangle) (up : Bool) (σ : Equiv.Perm (Fin 3)),
      orientedVertices up T = P ∘ σ := by
  have hne : (P 0).1 ≠ (P 1).1 := by
    intro he
    have hp : P 0 = P 1 := Prod.ext he (h₀.trans h₁.symm)
    exact (by decide : (0 : Fin 3) ≠ 1) (hP.injective hp)
  rcases lt_or_gt_of_ne hne with hl | hr
  · obtain ⟨T,up,he⟩ := ordered_flat_representation P h₀ h₁ hl
      (nonzero_apex_height P hP h₀ h₁)
    exact ⟨T,up,Equiv.refl _,he⟩
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hswap₂ : σ 2 = 2 := by decide
    have hs₀ : ((P ∘ σ) 0).2 = 0 := by simpa [σ] using h₁
    have hs₁ : ((P ∘ σ) 1).2 = 0 := by simpa [σ] using h₀
    have hsord : ((P ∘ σ) 0).1 < ((P ∘ σ) 1).1 := by simpa [σ] using hr
    have hs₂ : ((P ∘ σ) 2).2 ≠ 0 := by
      simpa only [Function.comp_apply,hswap₂] using nonzero_apex_height P hP h₀ h₁
    obtain ⟨T,up,he⟩ := ordered_flat_representation (P ∘ σ) hs₀ hs₁ hsord hs₂
    exact ⟨T,up,σ,he⟩

theorem orientedCell_eq_convexHull (up : Bool) (T : FlatTriangle) :
    orientedCell up T = convexHull ℝ (range (orientedVertices up T)) := by
  cases up
  · change reflect '' T.cell = convexHull ℝ (range (reflect ∘ T.vertices))
    rw [T.cell_eq_convexHull]
    rw [range_comp]
    exact LinearMap.image_convexHull reflectLinear _
  · exact T.cell_eq_convexHull

theorem pairDistSquare_reflect (p q : Plane) :
    pairDistSquare (reflect p) (reflect q) = pairDistSquare p q := by
  dsimp [pairDistSquare,reflect]
  ring

theorem pairMoment_oriented (n : ℕ) (up : Bool) (T : FlatTriangle) :
    pairMoment n (orientedVertices up T) = pairMoment n T.vertices := by
  cases up <;> simp [pairMoment,orientedVertices,pairDistSquare_reflect]

theorem pairMoment_perm (n : ℕ) (P : Fin 3 → Plane) (σ : Equiv.Perm (Fin 3)) :
    pairMoment n (P ∘ σ) = pairMoment n P := by
  exact double_sum_perm σ (fun i j => pairDistSquare (P i) (P j)^n)

theorem core_subset_oriented_interior (up : Bool) (T : FlatTriangle) :
    (if up then T.core else reflect '' T.core) ⊆ interior (orientedCell up T) := by
  cases up
  · have hr : IsOpenMap reflect := by
      let e : Plane ≃ₜ Plane :=
        { toFun := reflect, invFun := reflect,
          left_inv := reflect_reflect, right_inv := reflect_reflect,
          continuous_toFun := by change Continuous (fun p : Plane => (p.1,-p.2)); fun_prop,
          continuous_invFun := by change Continuous (fun p : Plane => (p.1,-p.2)); fun_prop }
      exact e.isOpenMap
    intro p hp
    change p ∈ interior (reflect '' T.cell)
    have hs : reflect '' T.core ⊆ reflect '' interior T.cell := image_mono T.core_subset_interior
    exact (hr.image_interior_subset T.cell) (hs hp)
  · exact T.core_subset_interior

end SupportedTiling

/- Independently written helper module: TriangleFrame. -/

open Set
namespace SupportedTiling

def cyclic (k : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i => k+i) (by fin_cases k <;> decide)

@[simp] theorem cyclic_apply (k i : Fin 3) : cyclic k i = k+i := rfl

theorem frame_segment_zero (X Y : EPlane) (hXY : X ≠ Y)
    (z : EPlane) (hz : z ∈ segment ℝ X Y) : (frameEquiv X Y hXY z).2 = 0 := by
  have hm : frameEquiv X Y hXY z ∈ segment ℝ (frameEquiv X Y hXY X) (frameEquiv X Y hXY Y) := by
    let f := (frameEquiv X Y hXY).toAffineMap
    have hi : f z ∈ f '' segment ℝ X Y := mem_image_of_mem f hz
    rw [image_segment ℝ f X Y] at hi
    exact hi
  rw [frameEquiv_left,frameEquiv_right] at hm
  obtain ⟨s,t,_,_,_,he⟩ := hm
  have h₂ := congrArg Prod.snd he
  simpa using h₂.symm

theorem frame_supported_triangle (P : Fin 3 → EPlane) (hP : AffineIndependent ℝ P)
    (X Y : EPlane) (hXY : X ≠ Y) (k : Fin 3)
    (hedge : segment ℝ (P k) (P (k+1)) ⊆ segment ℝ X Y) :
    ∃ (T : FlatTriangle) (up : Bool) (σ : Equiv.Perm (Fin 3)),
      orientedVertices up T = (frameEquiv X Y hXY ∘ P) ∘ σ := by
  let Q := (frameEquiv X Y hXY ∘ P) ∘ cyclic k
  have hQ : AffineIndependent ℝ Q :=
    (hP.map' (frameEquiv X Y hXY).toAffineMap (frameEquiv X Y hXY).injective).comp_embedding
      (cyclic k).toEmbedding
  have h₀ : (Q 0).2 = 0 := by
    apply frame_segment_zero X Y hXY
    simpa only [cyclic_apply,add_zero] using hedge (left_mem_segment ℝ (P k) (P (k+1)))
  have h₁ : (Q 1).2 = 0 := by
    apply frame_segment_zero X Y hXY
    exact hedge (right_mem_segment ℝ (P k) (P (k+1)))
  obtain ⟨T,up,σ,he⟩ := flat_representation Q hQ h₀ h₁
  refine ⟨T,up,σ.trans (cyclic k),?_⟩
  exact he

theorem frame_cell_eq (s : Affine.Triangle ℝ EPlane)
    (X Y : EPlane) (hXY : X ≠ Y) (T : FlatTriangle) (up : Bool)
    (σ : Equiv.Perm (Fin 3))
    (he : orientedVertices up T = (frameEquiv X Y hXY ∘ s.points) ∘ σ) :
    orientedCell up T = frameEquiv X Y hXY '' s.closedInterior := by
  rw [orientedCell_eq_convexHull,he,σ.surjective.range_comp]
  rw [range_comp]
  let f := (frameEquiv X Y hXY).toAffineMap
  change convexHull ℝ (f '' range s.points) = f '' s.closedInterior
  rw [← f.image_convexHull,s.convexHull_eq_closedInterior]

theorem frame_interior (X Y : EPlane) (hXY : X ≠ Y) (s : Set EPlane) :
    interior (frameEquiv X Y hXY '' s) = frameEquiv X Y hXY '' interior s := by
  have he : (frameHomeomorph X Y hXY : EPlane → Plane) = frameEquiv X Y hXY :=
    funext (frameHomeomorph_apply X Y hXY)
  have hi := (frameHomeomorph X Y hXY).image_interior s
  rw [he] at hi
  exact hi.symm

end SupportedTiling

/- Independently written helper module: FanCentre. -/

open Set
namespace SupportedTiling.FlatTriangle

theorem equal_width (T U : FlatTriangle) (hh : T.h = U.h)
    (ha : T.areaSquare = U.areaSquare) : T.b-T.a = U.b-U.a := by
  unfold areaSquare at ha
  rw [hh] at ha
  have hs : (T.b-T.a)^2 = (U.b-U.a)^2 :=
    mul_right_cancel₀ (pow_ne_zero 2 (ne_of_gt U.hh)) ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact he
  · have ht := T.hab
    have hu := U.hab
    linarith

theorem opposite_centres (T U : FlatTriangle) (c : ℝ)
    (hcT : T.c = c) (hcU : U.c = c) (hh : T.h = U.h)
    (he : T.edgeSum = U.edgeSum) (ha : T.areaSquare = U.areaSquare)
    (hd : Disjoint T.core U.core) : T.a+T.b+U.a+U.b = 4*c := by
  have hw := equal_width T U hh ha
  have ht := T.edgeSum_identity
  have hu := U.edgeSum_identity
  rw [hcT,hh] at ht
  rw [hcU] at hu
  have hs : (T.a+T.b-2*c)^2 = (U.a+U.b-2*c)^2 := by nlinarith [congrArg (fun x : ℝ => x^2) hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs
  · have hab : T.a = U.a ∧ T.b = U.b := by constructor <;> linarith
    have hcore : T.core = U.core := by
      ext p
      simp only [core,lower,upper,hab.1,hab.2,hcT,hcU,hh]
    obtain ⟨p,hp⟩ := T.core_nonempty
    exact False.elim (Set.disjoint_left.mp hd hp (hcore ▸ hp))
  · linarith

end FlatTriangle

theorem fan_apex_centered {ι : Type*} [Fintype ι]
    (Ts : ι → FlatTriangle) (c H : ℝ)
    (hc : ∀ i, (Ts i).c = c) (hh : ∀ i, (Ts i).h = H)
    (hdis : ∀ i j, i ≠ j → Disjoint (Ts i).core (Ts j).core)
    (hsum : ∀ i j, (Ts i).edgeSum = (Ts j).edgeSum)
    (harea : ∀ i j, (Ts i).areaSquare = (Ts j).areaSquare)
    (iL iR : ι) (hmin : ∀ i, (Ts iL).a ≤ (Ts i).a)
    (hmax : ∀ i, (Ts i).b ≤ (Ts iR).b) (hcard : 2 ≤ Fintype.card ι) :
    (Ts iL).a+(Ts iR).b = 2*c := by
  classical
  have hLR : iL ≠ iR := by
    intro heq
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card ι by omega) iL
    have hd := FlatTriangle.disjoint_base_of_disjoint_core _ _ (hdis iL j (Ne.symm hj))
    let x := ((Ts j).a+(Ts j).b)/2
    have hxj : x ∈ Ioo (Ts j).a (Ts j).b := by
      have h := (Ts j).hab
      constructor <;> dsimp [x] <;> linarith
    have hxi : x ∈ Ioo (Ts iL).a (Ts iL).b := by
      have hl := hmin j
      have hr := hmax j
      rw [← heq] at hr
      constructor <;> linarith [hxj.1,hxj.2]
    exact Set.disjoint_left.mp hd hxi hxj
  have hh' : (Ts iL).h = (Ts iR).h := (hh iL).trans (hh iR).symm
  have hw := FlatTriangle.equal_width _ _ hh' (harea iL iR)
  have hz := FlatTriangle.opposite_centres _ _ c (hc iL) (hc iR) hh'
    (hsum iL iR) (harea iL iR) (hdis iL iR hLR)
  linarith

end SupportedTiling

/- Independently written helper module: CellBounds. -/

namespace SupportedTiling.FlatTriangle

theorem lower_difference (T : FlatTriangle) (L y : ℝ) :
    T.lower y-L = (1-y/T.h)*(T.a-L)+(y/T.h)*(T.c-L) := by
  dsimp [lower]
  ring

theorem upper_difference (T : FlatTriangle) (R y : ℝ) :
    R-T.upper y = (1-y/T.h)*(R-T.b)+(y/T.h)*(R-T.c) := by
  dsimp [upper]
  ring

theorem x_bounds (T : FlatTriangle) (L R : ℝ)
    (ha : L ≤ T.a) (hb : T.b ≤ R) (hcL : L < T.c) (hcR : T.c < R)
    (p : Plane) (hp : p ∈ T.cell) : L ≤ p.1 ∧ p.1 ≤ R := by
  have ht : 0 ≤ p.2/T.h := div_nonneg hp.1 T.hh.le
  have ht' : p.2/T.h ≤ 1 := (div_le_iff₀ T.hh).mpr (by simpa using hp.2.1)
  have hl : 0 ≤ T.lower p.2-L := by
    rw [T.lower_difference]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha))
      (mul_nonneg ht (sub_nonneg.mpr hcL.le))
  have hr : 0 ≤ R-T.upper p.2 := by
    rw [T.upper_difference]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hb))
      (mul_nonneg ht (sub_nonneg.mpr hcR.le))
  exact ⟨by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩

theorem left_unique (T : FlatTriangle) (L : ℝ) (ha : L ≤ T.a) (hc : L < T.c)
    (p : Plane) (hp : p ∈ T.cell) (hx : p.1 = L) : p = (L,0) := by
  have hy : p.2 = 0 := by
    rcases eq_or_lt_of_le hp.1 with he | he
    · exact he.symm
    · have ht : 0 < p.2/T.h := div_pos he T.hh
      have ht' : p.2/T.h ≤ 1 := (div_le_iff₀ T.hh).mpr (by simpa using hp.2.1)
      have hl : 0 < T.lower p.2-L := by
        rw [T.lower_difference]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha))
          (mul_pos ht (sub_pos.mpr hc))
      exact False.elim (by linarith [hp.2.2.1])
  exact Prod.ext hx hy

theorem right_unique (T : FlatTriangle) (R : ℝ) (hb : T.b ≤ R) (hc : T.c < R)
    (p : Plane) (hp : p ∈ T.cell) (hx : p.1 = R) : p = (R,0) := by
  have hy : p.2 = 0 := by
    rcases eq_or_lt_of_le hp.1 with he | he
    · exact he.symm
    · have ht : 0 < p.2/T.h := div_pos he T.hh
      have ht' : p.2/T.h ≤ 1 := (div_le_iff₀ T.hh).mpr (by simpa using hp.2.1)
      have hr : 0 < R-T.upper p.2 := by
        rw [T.upper_difference]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hb))
          (mul_pos ht (sub_pos.mpr hc))
      exact False.elim (by linarith [hp.2.2.2])
  exact Prod.ext hx hy

theorem top_unique (T : FlatTriangle) (p : Plane) (hp : p ∈ T.cell)
    (hy : p.2 = T.h) : p = (T.c,T.h) := by
  have hl := hp.2.2.1
  have hr := hp.2.2.2
  rw [hy,T.lower_height] at hl
  rw [hy,T.upper_height] at hr
  exact Prod.ext (le_antisymm hr hl) hy

end SupportedTiling.FlatTriangle

/- Independently written helper module: FanData. -/

open Set
namespace SupportedTiling

structure FanData {ι : Type*} (Ts : ι → FlatTriangle) where
  L : ℝ
  R : ℝ
  c : ℝ
  H : ℝ
  hLR : L < R
  hH : 0 < H
  hmid : L+R = 2*c
  hc : ∀ i, (Ts i).c = c
  hh : ∀ i, (Ts i).h = H
  ha : ∀ i, L ≤ (Ts i).a
  hb : ∀ i, (Ts i).b ≤ R
  left_mem : (L,0) ∈ unionCells Ts
  right_mem : (R,0) ∈ unionCells Ts
  top_mem : (c,H) ∈ unionCells Ts

namespace FanData

theorem c_between {ι : Type*} {Ts : ι → FlatTriangle} (F : FanData Ts) :
    F.L < F.c ∧ F.c < F.R := by
  have h := F.hLR
  have hm := F.hmid
  constructor <;> linarith

theorem base_bounds {ι : Type*} {Ts : ι → FlatTriangle} (F : FanData Ts)
    (x : ℝ) (hx : (x,0) ∈ unionCells Ts) : F.L ≤ x ∧ x ≤ F.R := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hl := hi.2.2.1
  have hr := hi.2.2.2
  simp only [FlatTriangle.lower_zero,FlatTriangle.upper_zero] at hl hr
  exact ⟨(F.ha i).trans hl,hr.trans (F.hb i)⟩

theorem x_bounds {ι : Type*} {Ts : ι → FlatTriangle} (F : FanData Ts)
    (p : Plane) (hp : p ∈ unionCells Ts) : F.L ≤ p.1 ∧ p.1 ≤ F.R := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have hcL : F.L < (Ts i).c := by rw [F.hc i]; exact F.c_between.1
  have hcR : (Ts i).c < F.R := by rw [F.hc i]; exact F.c_between.2
  exact FlatTriangle.x_bounds _ _ _ (F.ha i) (F.hb i) hcL hcR p hi

theorem left_unique {ι : Type*} {Ts : ι → FlatTriangle} (F : FanData Ts)
    (p : Plane) (hp : p ∈ unionCells Ts) (hx : p.1 = F.L) : p = (F.L,0) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have hcL : F.L < (Ts i).c := by rw [F.hc i]; exact F.c_between.1
  exact FlatTriangle.left_unique _ _ (F.ha i) hcL p hi hx

theorem right_unique {ι : Type*} {Ts : ι → FlatTriangle} (F : FanData Ts)
    (p : Plane) (hp : p ∈ unionCells Ts) (hx : p.1 = F.R) : p = (F.R,0) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have hcR : (Ts i).c < F.R := by rw [F.hc i]; exact F.c_between.2
  exact FlatTriangle.right_unique _ _ (F.hb i) hcR p hi hx

theorem y_bounds {ι : Type*} {Ts : ι → FlatTriangle} (F : FanData Ts)
    (p : Plane) (hp : p ∈ unionCells Ts) : 0 ≤ p.2 ∧ p.2 ≤ F.H := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact ⟨hi.1,(F.hh i) ▸ hi.2.1⟩

theorem top_unique {ι : Type*} {Ts : ι → FlatTriangle} (F : FanData Ts)
    (p : Plane) (hp : p ∈ unionCells Ts) (hy : p.2 = F.H) : p = (F.c,F.H) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have htop := FlatTriangle.top_unique _ p hi (hy.trans (F.hh i).symm)
  simpa only [F.hc i,F.hh i] using htop

end FanData

theorem exists_fan_data {ι : Type*} [Fintype ι]
    (Ts : ι → FlatTriangle) (hC : Convex ℝ (unionCells Ts))
    (hdis : ∀ i j, i ≠ j → Disjoint (Ts i).core (Ts j).core)
    (hsum : ∀ i j, (Ts i).edgeSum = (Ts j).edgeSum)
    (harea : ∀ i j, (Ts i).areaSquare = (Ts j).areaSquare)
    (hcard : 2 ≤ Fintype.card ι) : Nonempty (FanData Ts) := by
  classical
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c,H,hc,hh⟩ := convex_disjoint_fan_common_apex Ts hC hdis
  obtain ⟨iL,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => (Ts i).a) Finset.univ_nonempty
  obtain ⟨iR,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => (Ts i).b) Finset.univ_nonempty
  have ha (i : ι) := hmin i (Finset.mem_univ i)
  have hb (i : ι) := hmax i (Finset.mem_univ i)
  have hmid := fan_apex_centered Ts c H hc hh hdis hsum harea iL iR ha hb hcard
  refine ⟨{
    L := (Ts iL).a
    R := (Ts iR).b
    c := c
    H := H
    hLR := (ha iR).trans_lt (Ts iR).hab
    hH := ?_
    hmid := hmid
    hc := hc
    hh := hh
    ha := ha
    hb := hb
    left_mem := mem_iUnion.mpr ⟨iL,(base_endpoints (Ts iL)).1⟩
    right_mem := mem_iUnion.mpr ⟨iR,(base_endpoints (Ts iR)).2⟩
    top_mem := ?_ }⟩
  · simpa only [hh iL] using (Ts iL).hh
  · exact mem_iUnion.mpr ⟨iL,by rw [← hc iL,← hh iL]; exact (Ts iL).apex_mem⟩

end SupportedTiling

/- Independently written helper module: FourExtremes. -/

open Set
namespace SupportedTiling

theorem unique_min_extreme {C : Set Plane} {p : Plane} (f : Plane →ₗ[ℝ] ℝ)
    (hp : p ∈ C) (hmin : ∀ q ∈ C, f p ≤ f q)
    (huniq : ∀ q ∈ C, f q = f p → q = p) : p ∈ C.extremePoints ℝ := by
  refine ⟨hp,?_⟩
  rintro q hq r hr ⟨s,t,hs,ht,hst,he⟩
  have hf := congrArg f he
  simp only [map_add,map_smul,smul_eq_mul] at hf
  apply huniq q hq
  have hq' := hmin q hq
  have hr' := hmin r hr
  have hnt : 0 ≤ t*(f r-f p) := mul_nonneg ht.le (sub_nonneg.mpr hr')
  by_contra hne
  have hlt : f p < f q := lt_of_le_of_ne hq' (Ne.symm hne)
  have hpos : 0 < s*(f q-f p) := mul_pos hs (sub_pos.mpr hlt)
  have hsum : s*(f q-f p)+t*(f r-f p) = 0 := by
    calc
      _ = s*f q+t*f r-(s+t)*f p := by ring
      _ = 0 := by rw [hf,hst]; ring
  linarith

theorem no_four_extremes_triangle (v : Fin 3 → Plane) (p : Fin 4 → Plane)
    (hp : Function.Injective p)
    (he : ∀ i, p i ∈ (convexHull ℝ (range v)).extremePoints ℝ) : False := by
  classical
  have him : (Finset.univ.image p) ⊆ (Finset.univ.image v) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj⟩ := extremePoints_convexHull_subset (he i)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj⟩
  have hc := (Finset.card_le_card him).trans (Finset.card_image_le)
  rw [Finset.card_image_of_injective _ hp,Finset.card_univ,Finset.card_univ] at hc
  norm_num at hc

end SupportedTiling

/- Independently written helper module: GluedFanExtremes. -/

open Set
namespace SupportedTiling

theorem fanData_same_bounds {ι κ : Type*} {A : ι → FlatTriangle} {B : κ → FlatTriangle}
    (F : FanData A) (G : FanData B)
    (hbase : {x : ℝ | (x,0) ∈ unionCells A} = {x : ℝ | (x,0) ∈ unionCells B}) :
    F.L = G.L ∧ F.R = G.R := by
  have hLA : (F.L,0) ∈ unionCells B := by
    change F.L ∈ {x : ℝ | (x,0) ∈ unionCells B}
    rw [← hbase]
    exact F.left_mem
  have hRA : (F.R,0) ∈ unionCells B := by
    change F.R ∈ {x : ℝ | (x,0) ∈ unionCells B}
    rw [← hbase]
    exact F.right_mem
  have hLB : (G.L,0) ∈ unionCells A := by
    change G.L ∈ {x : ℝ | (x,0) ∈ unionCells A}
    rw [hbase]
    exact G.left_mem
  have hRB : (G.R,0) ∈ unionCells A := by
    change G.R ∈ {x : ℝ | (x,0) ∈ unionCells A}
    rw [hbase]
    exact G.right_mem
  exact ⟨le_antisymm (F.base_bounds _ hLB).1 (G.base_bounds _ hLA).1,
    le_antisymm (G.base_bounds _ hRA).2 (F.base_bounds _ hRB).2⟩

theorem glued_fan_not_triangle {ι κ : Type*}
    (A : ι → FlatTriangle) (B : κ → FlatTriangle) (F : FanData A) (G : FanData B)
    (hL : F.L = G.L) (hR : F.R = G.R) (v : Fin 3 → Plane)
    (hull : unionCells A ∪ reflect '' unionCells B = convexHull ℝ (range v)) : False := by
  let C := unionCells A ∪ reflect '' unionCells B
  have hc : F.c = G.c := by linarith [F.hmid,G.hmid]
  have hxb (p : Plane) (hp : p ∈ C) : F.L ≤ p.1 ∧ p.1 ≤ F.R := by
    rcases hp with hp | ⟨q,hq,rfl⟩
    · exact F.x_bounds p hp
    · change F.L ≤ q.1 ∧ q.1 ≤ F.R
      rw [hL,hR]
      exact G.x_bounds q hq
  have hleft (p : Plane) (hp : p ∈ C) (hx : p.1 = F.L) : p = (F.L,0) := by
    rcases hp with hp | ⟨q,hq,rfl⟩
    · exact F.left_unique p hp hx
    · have he : q = (G.L,0) := G.left_unique q hq (hx.trans hL)
      rw [he]
      simp [reflect,← hL]
  have hright (p : Plane) (hp : p ∈ C) (hx : p.1 = F.R) : p = (F.R,0) := by
    rcases hp with hp | ⟨q,hq,rfl⟩
    · exact F.right_unique p hp hx
    · have he : q = (G.R,0) := G.right_unique q hq (hx.trans hR)
      rw [he]
      simp [reflect,← hR]
  have hyb (p : Plane) (hp : p ∈ C) : -G.H ≤ p.2 ∧ p.2 ≤ F.H := by
    rcases hp with hp | ⟨q,hq,rfl⟩
    · have hy := F.y_bounds p hp
      exact ⟨by linarith [G.hH],hy.2⟩
    · have hy := G.y_bounds q hq
      change -G.H ≤ -q.2 ∧ -q.2 ≤ F.H
      constructor <;> linarith [F.hH]
  have htop (p : Plane) (hp : p ∈ C) (hy : p.2 = F.H) : p = (F.c,F.H) := by
    rcases hp with hp | ⟨q,hq,rfl⟩
    · exact F.top_unique p hp hy
    · have hyq := (G.y_bounds q hq).1
      change -q.2 = F.H at hy
      exact False.elim (by linarith [F.hH])
  have hbottom (p : Plane) (hp : p ∈ C) (hy : p.2 = -G.H) : p = (F.c,-G.H) := by
    rcases hp with hp | ⟨q,hq,rfl⟩
    · have hyq := (F.y_bounds p hp).1
      exact False.elim (by linarith [G.hH])
    · have he : q = (G.c,G.H) := G.top_unique q hq (by change -q.2 = -G.H at hy; linarith)
      rw [he]
      simp [reflect,← hc]
  have hLm : (F.L,0) ∈ C := Or.inl F.left_mem
  have hRm : (F.R,0) ∈ C := Or.inl F.right_mem
  have hTm : (F.c,F.H) ∈ C := Or.inl F.top_mem
  have hBm : (F.c,-G.H) ∈ C := Or.inr ⟨(G.c,G.H),G.top_mem,by simp [reflect,← hc]⟩
  let fx : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let fy : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have hLe : (F.L,0) ∈ C.extremePoints ℝ := unique_min_extreme fx hLm
    (fun p hp => (hxb p hp).1) (fun p hp hx => hleft p hp hx)
  have hRe : (F.R,0) ∈ C.extremePoints ℝ := by
    apply unique_min_extreme (-fx) hRm
    · intro p hp
      change -F.R ≤ -p.1
      linarith [(hxb p hp).2]
    · intro p hp hx
      apply hright p hp
      change -p.1 = -F.R at hx
      linarith
  have hTe : (F.c,F.H) ∈ C.extremePoints ℝ := by
    apply unique_min_extreme (-fy) hTm
    · intro p hp
      change -F.H ≤ -p.2
      linarith [(hyb p hp).2]
    · intro p hp hy
      apply htop p hp
      change -p.2 = -F.H at hy
      linarith
  have hBe : (F.c,-G.H) ∈ C.extremePoints ℝ := unique_min_extreme fy hBm
    (fun p hp => (hyb p hp).1) (fun p hp hy => hbottom p hp hy)
  let pts : Fin 4 → Plane := ![(F.L,0),(F.R,0),(F.c,F.H),(F.c,-G.H)]
  have hinj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have hx := congrArg Prod.fst hij
      have hy := congrArg Prod.snd hij
      simp [pts] at hx hy
      exfalso
      linarith [F.hLR,F.hH,G.hH]
  have he : ∀ i, pts i ∈ C.extremePoints ℝ := by
    intro i
    fin_cases i
    · exact hLe
    · exact hRe
    · exact hTe
    · exact hBe
  change C = convexHull ℝ (range v) at hull
  rw [hull] at he
  exact no_four_extremes_triangle v pts hinj he

end SupportedTiling

/- Independently written helper module: GluedFanCount. -/

open Set
namespace SupportedTiling

theorem glued_fan_card_le_three {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → FlatTriangle) (B : κ → FlatTriangle)
    (hdisA : ∀ i j, i ≠ j → Disjoint (A i).core (A j).core)
    (hdisB : ∀ i j, i ≠ j → Disjoint (B i).core (B j).core)
    (hsumA : ∀ i j, (A i).edgeSum = (A j).edgeSum)
    (hsumB : ∀ i j, (B i).edgeSum = (B j).edgeSum)
    (hareaA : ∀ i j, (A i).areaSquare = (A j).areaSquare)
    (hareaB : ∀ i j, (B i).areaSquare = (B j).areaSquare)
    (v : Fin 3 → Plane)
    (hull : unionCells A ∪ reflect '' unionCells B = convexHull ℝ (range v)) :
    Fintype.card ι+Fintype.card κ ≤ 3 := by
  classical
  have hC : Convex ℝ (unionCells A ∪ reflect '' unionCells B) := by
    rw [hull]
    exact convex_convexHull ℝ _
  have hA := upper_fan_convex A B hC
  have hB := lower_fan_convex A B hC
  have ha := convex_disjoint_congruent_fan_card_le_two A hA hdisA hsumA hareaA
  have hb := convex_disjoint_congruent_fan_card_le_two B hB hdisB hsumB hareaB
  by_contra hsmall
  have hca : 2 ≤ Fintype.card ι := by omega
  have hcb : 2 ≤ Fintype.card κ := by omega
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F⟩ := exists_fan_data A hA hdisA hsumA hareaA hca
  obtain ⟨G⟩ := exists_fan_data B hB hdisB hsumB hareaB hcb
  obtain ⟨hL,hR⟩ := fanData_same_bounds F G (common_base A B hC)
  exact glued_fan_not_triangle A B F G hL hR v hull

end SupportedTiling

/- Independently written helper module: SupportedCount. -/

open Set
namespace SupportedTiling

theorem oriented_union_split {ι : Type*} (Ts : ι → FlatTriangle) (up : ι → Bool) :
    (⋃ i, orientedCell (up i) (Ts i)) =
      unionCells (fun i : {i // up i = true} => Ts i) ∪
      reflect '' unionCells (fun i : {i // ¬up i = true} => Ts i) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    by_cases h : up i = true
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,by simpa [orientedCell,h] using hi⟩)
    · have hh : p ∈ reflect '' (Ts i).cell := by simpa [orientedCell,h] using hi
      obtain ⟨q,hq,he⟩ := hh
      exact Or.inr ⟨q,mem_iUnion.mpr ⟨⟨i,h⟩,hq⟩,he⟩
  · rintro (h | ⟨q,hq,he⟩)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i,by simpa [orientedCell,i.property] using hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      simp only [orientedCell,if_neg i.property]
      exact ⟨q,hi,he⟩

theorem supported_card_le_three {ι : Type*} [Fintype ι]
    (Ts : ι → FlatTriangle) (up : ι → Bool)
    (hdis : ∀ i j, i ≠ j → up i = up j → Disjoint (Ts i).core (Ts j).core)
    (hsum : ∀ i j, (Ts i).edgeSum = (Ts j).edgeSum)
    (harea : ∀ i j, (Ts i).areaSquare = (Ts j).areaSquare)
    (v : Fin 3 → Plane)
    (hull : (⋃ i, orientedCell (up i) (Ts i)) = convexHull ℝ (range v)) :
    Fintype.card ι ≤ 3 := by
  classical
  let A := fun i : {i // up i = true} => Ts i
  let B := fun i : {i // ¬up i = true} => Ts i
  have hda : ∀ i j, i ≠ j → Disjoint (A i).core (A j).core := by
    intro i j hij
    exact hdis i j (fun h => hij (Subtype.ext h)) (i.property.trans j.property.symm)
  have hdb : ∀ i j, i ≠ j → Disjoint (B i).core (B j).core := by
    intro i j hij
    have hi : up i = false := by
      have hi := i.property
      cases h : up i <;> simp_all
    have hj : up j = false := by
      have hj := j.property
      cases h : up j <;> simp_all
    exact hdis i j (fun h => hij (Subtype.ext h)) (hi.trans hj.symm)
  have hh : unionCells A ∪ reflect '' unionCells B = convexHull ℝ (range v) := by
    rw [← oriented_union_split Ts up]
    exact hull
  have hcount := glued_fan_card_le_three A B hda hdb
    (fun i j => hsum i j) (fun i j => hsum i j)
    (fun i j => harea i j) (fun i j => harea i j) v hh
  have hc := Fintype.card_subtype_compl (fun i => up i = true)
  have hle := Fintype.card_subtype_le (fun i => up i = true)
  omega

end SupportedTiling

/- Independently written helper module: AllSupportedImpossible. -/

open Set
namespace SupportedTiling

theorem no_common_edge_segment (p : ℕ) (T M : Affine.Triangle ℝ EPlane)
    (Ts : Fin p → Affine.Triangle ℝ EPlane) (hp : 3 < p)
    (hcong : ∀ i, ∃ (f : EPlane ≃ᵢ EPlane) (σ : Equiv.Perm (Fin 3)),
      ∀ k, f ((Ts i).points k) = M.points (σ k))
    (hdis : Pairwise (fun i j => Disjoint (interior (Ts i).closedInterior)
      (interior (Ts j).closedInterior)))
    (hcover : (⋃ i, (Ts i).closedInterior) = T.closedInterior)
    (X Y : EPlane) :
    ¬∀ i, ∃ k : Fin 3, segment ℝ ((Ts i).points k) ((Ts i).points (k+1)) ⊆ segment ℝ X Y := by
  classical
  intro hs
  have hXY : X ≠ Y := by
    intro heq
    let i : Fin p := ⟨0,by omega⟩
    obtain ⟨k,hk⟩ := hs i
    rw [heq,segment_same] at hk
    have h₀ : (Ts i).points k = Y := hk (left_mem_segment ℝ _ _)
    have h₁ : (Ts i).points (k+1) = Y := hk (right_mem_segment ℝ _ _)
    have he : k = k+1 := (Ts i).independent.injective (h₀.trans h₁.symm)
    have hne : k ≠ k+1 := by fin_cases k <;> decide
    exact hne he
  choose k hk using hs
  have hex (i : Fin p) := frame_supported_triangle (Ts i).points (Ts i).independent
    X Y hXY (k i) (hk i)
  choose F up σ hrepr using hex
  have hcell (i : Fin p) := frame_cell_eq (Ts i) X Y hXY (F i) (up i) (σ i) (hrepr i)
  have hd (i j : Fin p) (hij : i ≠ j) :
      Disjoint (interior (orientedCell (up i) (F i))) (interior (orientedCell (up j) (F j))) := by
    rw [hcell i,hcell j,frame_interior,frame_interior]
    exact disjoint_image_of_injective (frameEquiv X Y hXY).injective (hdis hij)
  have hcore (i j : Fin p) (hij : i ≠ j) (hup : up i = up j) :
      Disjoint (F i).core (F j).core := by
    have hdo := (hd i j hij).mono (core_subset_oriented_interior (up i) (F i))
      (core_subset_oriented_interior (up j) (F j))
    rw [← hup] at hdo
    by_cases h : up i = true
    · simpa only [h,if_true] using hdo
    · have hr : Disjoint (reflect '' (F i).core) (reflect '' (F j).core) := by
        simpa only [if_neg h] using hdo
      exact hr.of_image
  have hmoment (n : ℕ) (i : Fin p) :
      pairMoment n (F i).vertices = normSquare (Y-X)^n * edgeMoment n M.points := by
    obtain ⟨f,τ,hf⟩ := hcong i
    calc
      _ = pairMoment n (orientedVertices (up i) (F i)) := (pairMoment_oriented n (up i) (F i)).symm
      _ = pairMoment n ((frameEquiv X Y hXY ∘ (Ts i).points) ∘ σ i) := by rw [hrepr i]
      _ = pairMoment n (frameEquiv X Y hXY ∘ (Ts i).points) := pairMoment_perm _ _ _
      _ = normSquare (Y-X)^n * edgeMoment n (Ts i).points := frame_pairMoment n _ X Y hXY
      _ = _ := by rw [congruent_edgeMoment n _ _ f τ hf]
  have hinvariants (i j : Fin p) :
      (F i).edgeSum = (F j).edgeSum ∧ (F i).areaSquare = (F j).areaSquare :=
    FlatTriangle.same_invariants_of_moments _ _
      ((hmoment 1 i).trans (hmoment 1 j).symm) ((hmoment 2 i).trans (hmoment 2 j).symm)
  have hhull : (⋃ i, orientedCell (up i) (F i)) =
      convexHull ℝ (range (frameEquiv X Y hXY ∘ T.points)) := by
    calc
      _ = ⋃ i, frameEquiv X Y hXY '' (Ts i).closedInterior := iUnion_congr hcell
      _ = frameEquiv X Y hXY '' (⋃ i, (Ts i).closedInterior) := by rw [image_iUnion]
      _ = frameEquiv X Y hXY '' T.closedInterior := by rw [hcover]
      _ = _ := by
        let f := (frameEquiv X Y hXY).toAffineMap
        change f '' T.closedInterior = convexHull ℝ (range (f ∘ T.points))
        rw [← T.convexHull_eq_closedInterior,f.image_convexHull,
          ← range_comp]
  have hcount := supported_card_le_three F up hcore
    (fun i j => (hinvariants i j).1) (fun i j => (hinvariants i j).2)
    (frameEquiv X Y hXY ∘ T.points) hhull
  simp only [Fintype.card_fin] at hcount
  omega

end SupportedTiling

theorem OMA.solution : OMA.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 :=
  SupportedTiling.no_common_edge_segment
