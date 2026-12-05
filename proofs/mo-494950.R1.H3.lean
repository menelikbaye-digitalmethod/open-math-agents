import OMAReductions.R_mo_494950_R1

/-! Exact coverings of the unit cube by congruent rectangular sheets. Two- and three-strip
templates handle even counts and multiples of three. The 5- and 7-grid certificates inflate
their central interval by 6h, proving every remaining prime-square construction. Finite
certificates verify whole parameter families by checking the intercept and slope of each
coordinate inequality. The surface cover, continuity and panel isometries are all verified. -/
namespace CubeStrip

open MeasureTheory Set
open scoped ENNReal MeasureTheory
noncomputable section
open OMA.S_mo_494950

private def box (l w : ℝ) : Set Plane :=
  WithLp.ofLp ⁻¹' (Set.Icc (0 : Fin 2 → ℝ) ![l,w])

private theorem box_mem {l w : ℝ} {x : Plane} :
    x ∈ box l w ↔ (0 ≤ x 0 ∧ x 0 ≤ l) ∧ (0 ≤ x 1 ∧ x 1 ≤ w) := by
  change ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ ![l,w] i) ↔ _
  simp [Fin.forall_fin_two,and_assoc,and_left_comm]

private theorem box_closed (l w : ℝ) : IsClosed (box l w) :=
  isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

private theorem box_compact (l w : ℝ) : IsCompact (box l w) := by
  exact (PiLp.homeomorph 2 _).isCompact_preimage.mpr isCompact_Icc

private theorem box_convex (l w : ℝ) : Convex ℝ (box l w) := by
  exact (convex_Icc _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

private theorem box_interior {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    (interior (box l w)).Nonempty := by
  let U : Set Plane := WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin 2 => Set.Ioo (0:ℝ) (![l,w] i))
  have hu : IsOpen U := (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
    (PiLp.continuous_ofLp 2 _)
  have sub : U ⊆ box l w := by
    intro x hx
    have h : ∀ i, 0 < x i ∧ x i < ![l,w] i := by simpa [U,Set.mem_pi] using hx
    exact box_mem.mpr ⟨⟨(h 0).1.le,(h 0).2.le⟩,⟨(h 1).1.le,(h 1).2.le⟩⟩
  apply (show U.Nonempty from ?_).mono ((interior_maximal sub hu))
  refine ⟨WithLp.toLp 2 ![l/2,w/2],?_⟩
  simp [U,Set.mem_pi,Fin.forall_fin_two,hl,hw]

private theorem box_area {l w : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) :
    (volume (box l w)).toReal=l*w := by
  unfold box
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi,Fin.prod_univ_two,hl,hw,ENNReal.toReal_mul]

private def shift (t : ℝ) : Plane := WithLp.toLp 2 ![t,0]

private theorem cut_fold {S R : Set Plane} {g : Plane → Space} (hg : Fold S g)
    (hR : IsClosed R) (hc : Convex ℝ R) (v : Plane) (sub : ∀ x ∈ R, x+v ∈ S) :
    Fold R (fun x => g (x+v)) := by
  classical
  obtain ⟨hg,P,hP,hgP⟩ := hg
  refine ⟨hg.comp (continuous_id.add continuous_const).continuousOn sub,?_⟩
  let part (C : Set Plane) := R ∩ (fun x : Plane => x+v) ⁻¹' C
  refine ⟨P.image part,?_,?_⟩
  · ext x
    simp only [Set.mem_iUnion,Finset.mem_image]
    constructor
    · intro hx
      have hs := sub x hx
      rw [hP] at hs
      obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hs
      obtain ⟨hm,hxC⟩ := Set.mem_iUnion.mp hC
      exact ⟨part C,⟨⟨C,hm,rfl⟩,hx,hxC⟩⟩
    · rintro ⟨_,⟨⟨C,_,rfl⟩,hx,_⟩⟩
      exact hx
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hd,hcD,hgD⟩ := hgP D hD
    refine ⟨hR.inter (hd.preimage (continuous_id.add continuous_const)),?_,?_⟩
    · apply hc.inter
      intro x hx y hy a b ha hb hab
      change (a • x + b • y)+v ∈ D
      have he : a • (x+v)+b • (y+v)=(a • x+b • y)+v := by
        rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
      rw [← he]
      exact hcD hx hy ha hb hab
    · intro x hx y hy
      exact (hgD _ hx.2 _ hy.2).trans (dist_add_right ..)

private theorem cut_mem {n : ℕ} (hn : 0 < n) {l w : ℝ} (hl : 0 < l) (hw : 0 < w)
    (x : Plane) (hx : x ∈ box (n*l) w) :
    ∃ j : Fin n, x-shift (j.val*l) ∈ box l w := by
  have split_intervals (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ m*l) :
      ∃ j : Fin m, j.val*l ≤ t ∧ t ≤ j.val*l+l := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m*l ≤ t
      · exact ⟨⟨m,Nat.lt_succ_self _⟩,h,by push_cast at hb; linarith⟩
      · have hm' : 0 < m := by
          by_contra! hz
          have he : m=0 := by omega
          subst m
          exact h (by simpa using ht)
        obtain ⟨j,hj⟩ := ih hm' (le_of_not_ge h)
        exact ⟨j.castSucc,hj⟩
  obtain ⟨⟨h0,h1⟩,h2⟩ := box_mem.mp hx
  obtain ⟨j,lo,hi⟩ := split_intervals n hn (x 0) h0 h1
  refine ⟨j,box_mem.mpr ?_⟩
  change (0 ≤ x 0-j.val*l ∧ x 0-j.val*l ≤ l) ∧ (0 ≤ x 1-0 ∧ x 1-0 ≤ w)
  exact ⟨⟨by linarith,by linarith⟩,by simpa using h2⟩


end

open OMA.S_mo_494950
open Set MeasureTheory
noncomputable section
private def triple (a b c : ℝ) : Space := WithLp.toLp 2 ![a,b,c]
private def point (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]
private def clamp (t : ℝ) : ℝ := max 0 (min 1 t)
private theorem clamp_zero {t : ℝ} (h : t ≤ 0) : clamp t=0 := by
  exact max_eq_left (min_le_of_right_le h)
private theorem clamp_one {t : ℝ} (h : 1 ≤ t) : clamp t=1 := by simp [clamp,min_eq_left h]
private theorem clamp_id {t : ℝ} (h : 0 ≤ t) (hh : t ≤ 1) : clamp t=t := by
  simp [clamp,min_eq_right hh,max_eq_right h]

private def base (p : Plane) : Space :=
  triple (clamp (p 0-1)) (clamp (1-p 0)+clamp (p 0-2)) (p 1)

private theorem base0 (p : Plane) (a : 0 ≤ p 0) (b : p 0 ≤ 1) :
    base p = triple 0 (1-p 0) (p 1) := by
  simp [base,clamp_zero (show p 0 -1 ≤ 0 by linarith),
    clamp_id (show 0 ≤ 1-p 0 by linarith) (show 1-p 0 ≤ 1 by linarith),
    clamp_zero (show p 0-2 ≤ 0 by linarith)]
private theorem base1 (p : Plane) (a : 1 ≤ p 0) (b : p 0 ≤ 2) :
    base p = triple (p 0-1) 0 (p 1) := by
  simp [base,clamp_id (show 0 ≤ p 0-1 by linarith) (show p 0-1 ≤ 1 by linarith),
    clamp_zero (show 1-p 0 ≤ 0 by linarith),clamp_zero (show p 0-2 ≤ 0 by linarith)]
private theorem base2 (p : Plane) (a : 2 ≤ p 0) (b : p 0 ≤ 3) :
    base p = triple 1 (p 0-2) (p 1) := by
  simp [base,clamp_one (show 1 ≤ p 0-1 by linarith),
    clamp_zero (show 1-p 0 ≤ 0 by linarith),
    clamp_id (show 0 ≤ p 0-2 by linarith) (show p 0-2 ≤ 1 by linarith)]

private theorem dist3 (a b c x y z : ℝ) :
    dist (triple a b c) (triple x y z)=Real.sqrt ((a-x)^2+(b-y)^2+(c-z)^2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [triple,Fin.sum_univ_three,Real.dist_eq,sq_abs,add_assoc]
private theorem dist2 (x y : Plane) :
    dist x y=Real.sqrt ((x 0-y 0)^2+(x 1-y 1)^2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two,Real.dist_eq,sq_abs]

private def panel (j : Fin 3) : Set Plane :=
  {p | (j.val:ℝ) ≤ p 0 ∧ p 0 ≤ j.val+1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

private theorem fold_base : Fold (box 3 1) base := by
  classical
  constructor
  · apply Continuous.continuousOn
    unfold base triple
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [clamp] <;> fun_prop
  · refine ⟨Finset.univ.image panel,?_,?_⟩
    · ext p
      simp only [Set.mem_iUnion,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · intro hp
        obtain ⟨⟨a,b⟩,h⟩ := box_mem.mp hp
        by_cases h₁ : p 0 ≤ 1
        · exact ⟨panel 0,⟨⟨0,rfl⟩,by exact ⟨by simpa using a,by simpa using h₁,h⟩⟩⟩
        by_cases h₂ : p 0 ≤ 2
        · exact ⟨panel 1,⟨⟨1,rfl⟩,by exact ⟨by simpa using le_of_not_ge h₁,by norm_num at *; assumption,h⟩⟩⟩
        · exact ⟨panel 2,⟨⟨2,rfl⟩,by exact ⟨by norm_num at *; linarith,by norm_num at *; assumption,h⟩⟩⟩
      · rintro ⟨_,⟨⟨j,rfl⟩,hp⟩⟩
        obtain ⟨a,b,h⟩ := hp
        apply box_mem.mpr
        fin_cases j <;> norm_num at * <;> exact ⟨⟨by linarith,by linarith⟩,h⟩
    · intro C hC
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hC
      refine ⟨?_,?_,?_⟩
      · have h0 : Continuous (fun x : Plane => x 0) := by fun_prop
        have h1 : Continuous (fun x : Plane => x 1) := by fun_prop
        exact (isClosed_le continuous_const h0).inter
          ((isClosed_le h0 continuous_const).inter
          ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))
      · intro x hx y hy a b ha hb hab
        obtain ⟨x0,x1,x2,x3⟩ := hx
        obtain ⟨y0,y1,y2,y3⟩ := hy
        change (j.val:ℝ) ≤ a*x 0+b*y 0 ∧ a*x 0+b*y 0 ≤ j.val+1 ∧
          0 ≤ a*x 1+b*y 1 ∧ a*x 1+b*y 1 ≤ 1
        refine ⟨?_,?_,?_,?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left x0 ha,mul_le_mul_of_nonneg_left y0 hb,
              congrArg (fun z : ℝ => z*(j.val:ℝ)) hab]
        · nlinarith [mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb,
              congrArg (fun z : ℝ => z*(j.val:ℝ)) hab]
        · positivity
        · nlinarith [mul_le_mul_of_nonneg_left x3 ha,mul_le_mul_of_nonneg_left y3 hb]
      · intro x hx y hy
        obtain ⟨a,b,_⟩ := hx
        obtain ⟨c,d,_⟩ := hy
        fin_cases j <;> norm_num at a b c d
        · rw [base0 x a b,base0 y c d,dist3,dist2];congr 1 <;> ring
        · rw [base1 x a b,base1 y c d,dist3,dist2];congr 1 <;> ring
        · rw [base2 x a b,base2 y c d,dist3,dist2];congr 1 <;> ring

private def turnA (p : Space) := triple (p 2) (1-p 1) (p 0)
private def turnB (p : Space) := triple (1-p 1) (p 2) (p 0)
private def turnC (p : Space) := triple (p 2) (1-p 0) (1-p 1)
private theorem turn_isos : Isometry turnA ∧ Isometry turnB ∧ Isometry turnC := by
  refine ⟨Isometry.of_dist_eq ?_,Isometry.of_dist_eq ?_,Isometry.of_dist_eq ?_⟩ <;> intro x y <;>
    simp only [turnA,turnB,turnC,dist3,EuclideanSpace.dist_eq x y,Fin.sum_univ_three,Real.dist_eq,sq_abs] <;>
    congr 1 <;> ring

private theorem post_fold {g : Plane → Space} {S : Set Plane} (hg : Fold S g)
    {f : Space → Space} (hf : Isometry f) : Fold S (f ∘ g) := by
  obtain ⟨hc,P,hP,hi⟩ := hg
  refine ⟨hf.continuous.comp_continuousOn hc,P,hP,?_⟩
  intro C hC
  obtain ⟨h1,h2,h3⟩ := hi C hC
  exact ⟨h1,h2, fun x hx y hy => (hf.dist_eq _ _).trans (h3 x hx y hy)⟩

end

open OMA.S_mo_494950
open Set MeasureTheory
noncomputable section

private def twoMap (j : Fin 2) : Plane → Space := ![base,turnA ∘ base] j
private def threeMap (j : Fin 3) : Plane → Space := ![base,turnB ∘ base,turnC ∘ base] j

private theorem fold_two (j : Fin 2) : Fold (box 3 1) (twoMap j) := by
  fin_cases j
  · exact fold_base
  · exact post_fold fold_base turn_isos.1

private theorem fold_three (j : Fin 3) : Fold (box 2 1) (threeMap j) := by
  have h : Fold (box 2 1) base := by
    have hs : ∀ x ∈ box 2 1, x+(0:Plane) ∈ box 3 1 := by
      intro x hx
      rw [add_zero]
      obtain ⟨⟨a,b⟩,c⟩ := box_mem.mp hx
      exact box_mem.mpr ⟨⟨a,by linarith⟩,c⟩
    simpa using cut_fold fold_base (box_closed 2 1) (box_convex 2 1) (0:Plane) hs
  fin_cases j
  · exact h
  · exact post_fold h turn_isos.2.1
  · exact post_fold h turn_isos.2.2

private theorem two_covers (y : Space) (hy : y ∈ surface) :
    ∃ j : Fin 2, ∃ p ∈ box 3 1, twoMap j p=y := by
  obtain ⟨bounds,i,hi⟩ := hy
  obtain ⟨a0,b0⟩ := bounds 0
  obtain ⟨a1,b1⟩ := bounds 1
  obtain ⟨a2,b2⟩ := bounds 2
  fin_cases i <;> rcases hi with hi|hi
  · let x := point (1-y 1) (y 2)
    have x0 : x 0=1-y 1 := rfl
    have x1 : x 1=y 2 := rfl
    refine ⟨0,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base0 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 0 = 0 at hi
    simp [twoMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (2+y 1) (y 2)
    have x0 : x 0=2+y 1 := rfl
    have x1 : x 1=y 2 := rfl
    refine ⟨0,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base2 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 0 = 1 at hi
    simp [twoMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (1+y 0) (y 2)
    have x0 : x 0=1+y 0 := rfl
    have x1 : x 1=y 2 := rfl
    refine ⟨0,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base1 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 1 = 0 at hi
    simp [twoMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (1+y 2) (y 0)
    have x0 : x 0=1+y 2 := rfl
    have x1 : x 1=y 0 := rfl
    refine ⟨1,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base1 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 1 = 1 at hi
    simp [twoMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (y 1) (y 0)
    have x0 : x 0=y 1 := rfl
    have x1 : x 1=y 0 := rfl
    refine ⟨1,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base0 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 2 = 0 at hi
    simp [twoMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (3-y 1) (y 0)
    have x0 : x 0=3-y 1 := rfl
    have x1 : x 1=y 0 := rfl
    refine ⟨1,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base2 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 2 = 1 at hi
    simp [twoMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith

private theorem three_covers (y : Space) (hy : y ∈ surface) :
    ∃ j : Fin 3, ∃ p ∈ box 2 1, threeMap j p=y := by
  obtain ⟨bounds,i,hi⟩ := hy
  obtain ⟨a0,b0⟩ := bounds 0
  obtain ⟨a1,b1⟩ := bounds 1
  obtain ⟨a2,b2⟩ := bounds 2
  fin_cases i <;> rcases hi with hi|hi
  · let x := point (1-y 1) (y 2)
    have x0 : x 0=1-y 1 := rfl
    have x1 : x 1=y 2 := rfl
    refine ⟨0,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base0 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 0 = 0 at hi
    simp [threeMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (1+y 2) (y 1)
    have x0 : x 0=1+y 2 := rfl
    have x1 : x 1=y 1 := rfl
    refine ⟨1,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base1 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 0 = 1 at hi
    simp [threeMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (1+y 0) (y 2)
    have x0 : x 0=1+y 0 := rfl
    have x1 : x 1=y 2 := rfl
    refine ⟨0,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base1 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 1 = 0 at hi
    simp [threeMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (y 2) (y 0)
    have x0 : x 0=y 2 := rfl
    have x1 : x 1=y 0 := rfl
    refine ⟨2,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base0 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 1 = 1 at hi
    simp [threeMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (y 0) (y 1)
    have x0 : x 0=y 0 := rfl
    have x1 : x 1=y 1 := rfl
    refine ⟨1,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base0 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 2 = 0 at hi
    simp [threeMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith
  · let x := point (2-y 1) (y 0)
    have x0 : x 0=2-y 1 := rfl
    have x1 : x 1=y 0 := rfl
    refine ⟨2,x,box_mem.mpr ⟨⟨by rw [x0]; linarith,by rw [x0]; linarith⟩,by rw [x1]; constructor <;> linarith⟩,?_⟩
    have hx := base1 x (by rw [x0]; linarith) (by rw [x0]; linarith)
    change y 2 = 1 at hi
    simp [threeMap,Function.comp_def,hx,turnA,turnB,turnC,triple,x0,x1]
    ext k
    fin_cases k <;> simp [triple] <;> linarith

private theorem split_templates {r m : ℕ} (hm : 0 < m) {l w : ℝ} (hl : 0 < l) (hw : 0 < w)
    (G : Fin r → Plane → Space) (folded : ∀ i, Fold (box (m*l) w) (G i))
    (covered : ∀ y ∈ surface, ∃ i, ∃ x ∈ box (m*l) w, G i x=y) :
    l*w ∈ feasible (r*m) := by
  let pair := (finProdFinEquiv (m:=r) (n:=m)).symm
  refine ⟨box l w,box_compact ..,box_convex ..,box_interior hl hw,box_area hl.le hw.le,
    fun j x => G (pair j).1 (x+shift ((pair j).2.val*l)),?_,?_⟩
  · intro i
    apply cut_fold (folded _) (box_closed ..) (box_convex ..)
    intro x hx
    obtain ⟨⟨h0,h1⟩,h2⟩ := box_mem.mp hx
    apply box_mem.mpr
    let j := (pair i).2
    change (0 ≤ x 0+j.val*l ∧ x 0+j.val*l ≤ m*l) ∧ (0 ≤ x 1+0 ∧ x 1+0 ≤ w)
    have hj : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    exact ⟨⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hj hl.le]⟩,by simpa using h2⟩
  · intro y hy
    obtain ⟨i,x,hx,rfl⟩ := covered y hy
    obtain ⟨j,hj⟩ := cut_mem hm hl hw x hx
    refine ⟨finProdFinEquiv (i,j),x-shift (j.val*l),hj,?_⟩
    simp [pair]

theorem two_or_three_attainment (n : ℕ) (hn : 0<n) (h : 2 ∣ n ∨ 3 ∣ n) :
    6/(n:ℝ) ∈ feasible n := by
  rcases h with ⟨m,rfl⟩|⟨m,rfl⟩
  · have hm : 0 < m := by omega
    have hr : 0 < (m:ℝ) := by exact_mod_cast hm
    have he : (m:ℝ)*(3/m)=3 := by field_simp
    have result := split_templates hm (by positivity : 0 < 3/(m:ℝ)) (by norm_num : (0:ℝ)<1)
      twoMap (by rw [he];exact fold_two) (by rw [he];exact two_covers)
    convert result using 1 <;> push_cast <;> field_simp <;> ring
  · have hm : 0 < m := by omega
    have hr : 0 < (m:ℝ) := by exact_mod_cast hm
    have he : (m:ℝ)*(2/m)=2 := by field_simp
    have result := split_templates hm (by positivity : 0 < 2/(m:ℝ)) (by norm_num : (0:ℝ)<1)
      threeMap (by rw [he];exact fold_three) (by rw [he];exact three_covers)
    convert result using 1 <;> push_cast <;> field_simp <;> ring

end

open OMA.S_mo_494950 Set
noncomputable section

private def hinge (x : Plane) : Space := triple (max 0 (x 0)) (max 0 (-x 0)) (x 1)

private theorem raw_hinge : Fold univ hinge := by
  classical
  have cont : Continuous hinge := by
    unfold hinge triple
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  let C (s : Bool) : Set Plane := if s then {x | 0 ≤ x 0} else {x | x 0 ≤ 0}
  refine ⟨cont.continuousOn,Finset.univ.image C,?_,?_⟩
  · ext x
    simp [C,le_total]
  · intro D hD
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hD
    cases s
    · change IsClosed {x : Plane | x 0 ≤ 0} ∧ Convex ℝ {x : Plane | x 0 ≤ 0} ∧ _
      refine ⟨isClosed_le (by fun_prop) continuous_const,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        change a*x 0+b*y 0 ≤ 0
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
      · intro x hx y hy
        change x 0 ≤ 0 at hx
        change y 0 ≤ 0 at hy
        simp [hinge,max_eq_left hx,max_eq_left hy,max_eq_right (neg_nonneg.mpr hx),
          max_eq_right (neg_nonneg.mpr hy),dist3,dist2]
        congr 1 <;> ring
    · change IsClosed {x : Plane | 0 ≤ x 0} ∧ Convex ℝ {x : Plane | 0 ≤ x 0} ∧ _
      refine ⟨isClosed_le continuous_const (by fun_prop),?_,?_⟩
      · intro x hx y hy a b ha hb hab
        change 0 ≤ a*x 0+b*y 0
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      · intro x hx y hy
        change 0 ≤ x 0 at hx
        change 0 ≤ y 0 at hy
        simp [hinge,max_eq_right hx,max_eq_right hy,max_eq_left (neg_nonpos.mpr hx),
          max_eq_left (neg_nonpos.mpr hy),dist3,dist2]

private def swapP (s : Bool) (p : Plane) : Plane :=
  if s then point (p 1) (p 0) else p

private theorem swap_fold (s : Bool) {g : Plane → Space} (hg : Fold univ g) :
    Fold univ (g ∘ swapP s) := by
  classical
  cases s
  · simpa [swapP,Function.comp_def] using hg
  obtain ⟨hc,P,hP,hi⟩ := hg
  let f := swapP true
  have c : Continuous f := by
    unfold f swapP point
    simp only [if_true]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨hc.comp c.continuousOn (fun _ _ => trivial),P.image (fun C => f ⁻¹' C),?_,?_⟩
  · ext x
    have h : f x ∈ ⋃ C ∈ P,C := hP ▸ Set.mem_univ _
    simpa using h
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨closed,cv,iso⟩ := hi D hD
    refine ⟨closed.preimage c,?_,?_⟩
    · intro x hx y hy a b ha hb hab
      have eq : f (a • x+b • y) = a • f x+b • f y := by
        ext i
        fin_cases i <;> rfl
      change f _ ∈ D
      rw [eq]
      exact cv hx hy ha hb hab
    · intro x hx y hy
      change dist (g (f x)) (g (f y)) = _
      rw [iso _ hx _ hy,dist2,dist2]
      simp [f,swapP,point,add_comm]

structure MeshPatch where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  fa : Bool
  fb : Bool
  t0 : ℤ
  u0 : ℤ
  swapped : Bool
deriving DecidableEq

private def flip (s : Bool) (x : ℝ) : ℝ := if s then 1-x else x
private theorem flip_sq (s : Bool) (a b : ℝ) : (flip s a-flip s b)^2=(a-b)^2 := by
  cases s <;> simp [flip] <;> ring
private def pull3 (d : MeshPatch) (y : Space) : Space :=
  triple (flip d.fa (y d.a)) (flip d.fb (y d.b)) (y d.c)
private def push3 (d : MeshPatch) (p : Space) : Space := WithLp.toLp 2 (fun i : Fin 3 =>
  if i=d.a then flip d.fa (p 0) else if i=d.b then flip d.fb (p 1) else p 2)

private theorem push_pull (d : MeshPatch) (hab : d.a≠d.b) (hbc : d.b≠d.c) (hca : d.c≠d.a)
    (y : Space) : push3 d (pull3 d y)=y := by
  rcases d with ⟨a,b,c,f,g,t,u,s⟩
  ext i
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;>
    simp_all [push3,pull3,triple,flip] <;> split_ifs <;> ring

private theorem push_iso (d : MeshPatch) (hab : d.a≠d.b) (hbc : d.b≠d.c) (hca : d.c≠d.a) :
    Isometry (push3 d) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
  congr 1
  obtain ⟨a,b,c,f,g,t,u,s⟩ := d
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [push3,Fin.sum_univ_three,Real.dist_eq,sq_abs,flip_sq,add_comm,add_left_comm,add_assoc]

private def model (m : ℕ) (d : MeshPatch) (p : Plane) : Space :=
  push3 d (hinge (swapP d.swapped p + point ((d.t0:ℝ)/m) ((d.u0:ℝ)/m)))


end

open OMA.S_mo_494950 Set
noncomputable section

private abbrev Band := ℤ × ℤ
private abbrev GridCell (m : ℕ) := (Fin 3 × Bool) × (Fin m × Fin m)
private def coordinateBands {m : ℕ} (z : GridCell m) : Fin 3 → Band :=
  let a := z.1.1
  let side : ℤ := if z.1.2 then m else 0
  a.insertNth (side,side) ![((z.2.1.val:ℤ),z.2.1.val+1),((z.2.2.val:ℤ),z.2.2.val+1)]

private def invertBand (m : ℕ) (s : Bool) (x : Band) : Band :=
  if s then ((m:ℤ)-x.2,(m:ℤ)-x.1) else x

private def inBand (m : ℕ) (b : Band) (x : ℝ) : Prop := b.1 ≤ m*x ∧ m*x ≤ b.2

private theorem flipped_band {m : ℕ} {b : Band} {x : ℝ} (h : inBand m b x) (s : Bool) :
    inBand m (invertBand m s b) (flip s x) := by
  obtain ⟨h0,h1⟩ := h
  cases s <;> simp [inBand,invertBand,flip] at * <;> constructor <;> linarith

private theorem square_index (m : ℕ) (hm : 0 < m) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ m) :
    ∃ i : Fin m, (i.val:ℝ) ≤ x ∧ x ≤ i.val+1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (m:ℝ) ≤ x
    · exact ⟨⟨m,Nat.lt_succ_self _⟩,h,by exact_mod_cast h1⟩
    · have hp : 0 < m := by
        by_contra! h'
        have he : m=0 := by omega
        subst m
        exact h (by simpa using h0)
      obtain ⟨i,hi⟩ := ih hp (le_of_not_ge h)
      exact ⟨i.castSucc,hi⟩


end

private def owner5 : Array (Fin 25) := #[
  0,0,0,1,1,
  0,0,0,2,2,
  3,3,3,2,2,
  3,3,3,2,2,
  4,4,5,5,5,
  22,22,23,23,19,
  22,22,23,23,19,
  22,22,23,23,21,
  17,24,24,24,21,
  17,24,24,24,21,
  6,6,6,1,1,
  6,6,6,1,1,
  15,14,14,13,13,
  15,14,14,13,13,
  15,14,14,13,13,
  4,4,5,5,5,
  4,4,11,11,11,
  12,12,11,11,11,
  12,12,20,20,20,
  12,12,20,20,20,
  7,7,7,8,8,
  7,7,7,8,8,
  15,16,16,8,8,
  15,16,16,17,17,
  15,16,16,17,17,
  9,9,10,10,10,
  9,9,10,10,10,
  9,9,18,18,18,
  19,19,18,18,18,
  19,19,21,21,21
]

private def lookup5 (z : GridCell 5) : Fin 25 :=
  owner5[((z.1.1.val*2+(if z.1.2 then 1 else 0))*5+z.2.1.val)*5+z.2.2.val]?.getD 0

private def owner7 : Array (Fin 49) := #[
  0,0,0,1,1,15,15,
  0,0,0,2,2,14,14,
  4,3,3,2,2,14,14,
  4,3,3,2,2,14,14,
  4,3,3,5,5,13,13,
  6,6,6,5,5,13,13,
  6,6,6,5,5,13,13,
  42,42,42,32,32,34,34,
  43,43,44,44,44,34,34,
  43,43,44,44,44,34,34,
  43,43,45,45,45,46,46,
  47,47,45,45,45,46,46,
  47,47,48,48,48,46,46,
  47,47,48,48,48,41,41,
  7,7,7,1,1,15,15,
  7,7,7,1,1,15,15,
  21,21,21,22,22,23,23,
  21,21,21,22,22,23,23,
  31,31,31,22,22,23,23,
  31,31,31,32,32,33,33,
  42,42,42,32,32,33,33,
  10,10,11,11,12,12,19,
  10,10,11,11,12,12,19,
  10,10,11,11,12,12,19,
  28,28,30,30,30,29,29,
  28,28,30,30,30,29,29,
  38,38,40,40,40,41,41,
  38,38,40,40,40,41,41,
  8,8,4,4,4,9,9,
  8,8,20,20,20,9,9,
  8,8,20,20,20,9,9,
  24,24,24,26,26,26,28,
  24,24,24,26,26,26,28,
  36,36,36,37,37,37,38,
  36,36,36,37,37,37,38,
  16,16,17,17,18,18,19,
  16,16,17,17,18,18,19,
  16,16,17,17,18,18,19,
  25,25,25,27,27,27,29,
  25,25,25,27,27,27,29,
  33,35,35,35,39,39,39,
  33,35,35,35,39,39,39
]

private def lookup7 (z : GridCell 7) : Fin 49 :=
  owner7[((z.1.1.val*2+(if z.1.2 then 1 else 0))*7+z.2.1.val)*7+z.2.2.val]?.getD 0

open OMA.S_mo_494950 Set
noncomputable section
private def acceptsBox (m l w : ℕ) (bands : Fin 3 → Band) (d : MeshPatch) : Bool := Id.run do
  let a := invertBand m d.fa (bands d.a)
  let b := invertBand m d.fb (bands d.b)
  let c := bands d.c
  return (d.a != d.b && d.b != d.c && d.c != d.a &&
    (a == (0,0) || b == (0,0)) && 0 ≤ a.1 && 0 ≤ b.1 &&
    d.t0 ≤ a.1-b.2 && a.2-b.1 ≤ d.t0+(if d.swapped then (w:ℤ) else (l:ℤ)) &&
    d.u0 ≤ c.1 && c.2 ≤ d.u0+(if d.swapped then (l:ℤ) else (w:ℤ)))

private theorem boxPreimage {m l w : ℕ} (hm : 0 < m) (d : MeshPatch) (bands : Fin 3 → Band)
    (h : acceptsBox m l w bands d=true) (y : Space) (hy : ∀ k, inBand m (bands k) (y k)) :
    ∃ x ∈ box ((l:ℝ)/m) ((w:ℝ)/m), model m d x=y := by
  let A := invertBand m d.fa (bands d.a)
  let B := invertBand m d.fb (bands d.b)
  let C := bands d.c
  have ok : d.a≠d.b ∧ d.b≠d.c ∧ d.c≠d.a ∧ (A=(0,0) ∨ B=(0,0)) ∧ 0≤A.1 ∧
      0≤B.1 ∧ d.t0 ≤ A.1-B.2 ∧ A.2-B.1 ≤ d.t0+(if d.swapped then (w:ℤ) else (l:ℤ)) ∧
      d.u0 ≤ C.1 ∧ C.2 ≤ d.u0+(if d.swapped then (l:ℤ) else (w:ℤ)) := by
    simpa [acceptsBox,A,B,C,and_assoc] using h
  obtain ⟨hab,hbc,hca,hz,ha,hb,ht0,ht1,hu0,hu1⟩ := ok
  let p := pull3 d y
  have hA : inBand m A (p 0) := flipped_band (hy d.a) d.fa
  have hB : inBand m B (p 1) := flipped_band (hy d.b) d.fb
  have hC : inBand m C (p 2) := hy d.c
  obtain ⟨a0,a1⟩ := hA
  obtain ⟨b0,b1⟩ := hB
  obtain ⟨c0,c1⟩ := hC
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  have pa : 0 ≤ p 0 := by
    have h' : (0:ℝ) ≤ A.1 := by exact_mod_cast ha
    by_contra! hn; nlinarith [mul_neg_of_pos_of_neg mr hn]
  have pb : 0 ≤ p 1 := by
    have h' : (0:ℝ) ≤ B.1 := by exact_mod_cast hb
    by_contra! hn; nlinarith [mul_neg_of_pos_of_neg mr hn]
  have pz : p 0=0 ∨ p 1=0 := by
    rcases hz with h|h
    · left; rw [h] at a0 a1;norm_num at a0 a1
      rcases mul_eq_zero.mp (le_antisymm a1 a0) with hm|hp
      · linarith
      · exact hp
    · right; rw [h] at b0 b1;norm_num at b0 b1
      rcases mul_eq_zero.mp (le_antisymm b1 b0) with hm|hp
      · linarith
      · exact hp
  let t : ℝ := p 0-p 1-(d.t0:ℝ)/m
  let u : ℝ := p 2-(d.u0:ℝ)/m
  have ht : 0 ≤ t ∧ t ≤ ((if d.swapped then (w:ℝ) else (l:ℝ)):ℝ)/m := by
    have low : (d.t0:ℝ) ≤ (A.1:ℝ)-B.2 := by exact_mod_cast ht0
    have v : (A.2:ℝ)-B.1 ≤ d.t0+((if d.swapped then (w:ℝ) else (l:ℝ)):ℝ) := by
      cases e : d.swapped <;> simp [e] at ht1 ⊢ <;> exact_mod_cast ht1
    dsimp [t]
    constructor
    · field_simp [mr.ne',mr] <;> nlinarith
    · field_simp [mr.ne',mr] <;> nlinarith
  have hu : 0 ≤ u ∧ u ≤ ((if d.swapped then (l:ℝ) else (w:ℝ)):ℝ)/m := by
    have low : (d.u0:ℝ) ≤ C.1 := by exact_mod_cast hu0
    have v : (C.2:ℝ) ≤ d.u0+((if d.swapped then (l:ℝ) else (w:ℝ)):ℝ) := by
      cases e : d.swapped <;> simp [e] at hu1 ⊢ <;> exact_mod_cast hu1
    dsimp [u]
    constructor
    · field_simp [mr.ne',mr] <;> nlinarith
    · field_simp [mr.ne',mr] <;> nlinarith
  refine ⟨swapP d.swapped (point t u),box_mem.mpr ?_,?_⟩
  · cases e : d.swapped <;> simp [e,swapP,point] at ht hu ⊢ <;> exact ⟨by assumption,by assumption⟩
  · have he : swapP d.swapped (swapP d.swapped (point t u)) + point ((d.t0:ℝ)/m) ((d.u0:ℝ)/m)
        = point (p 0-p 1) (p 2) := by
      cases e : d.swapped <;> ext i <;> fin_cases i <;> simp [swapP,point,t,u]
    rw [model,he]
    have h' : hinge (point (p 0-p 1) (p 2))=p := by
      ext i
      rcases pz with h|h <;> fin_cases i <;> simp [hinge,point,triple,h,pa,pb]
    rw [h']
    exact push_pull d hab hbc hca y

end

open OMA.S_mo_494950 Set
noncomputable section
private abbrev Param := ℤ × ℤ
private def ev (h : ℕ) (x : Param) : ℤ := x.1+x.2*h
private def padd (a b : Param) : Param := (a.1+b.1,a.2+b.2)
private def psub (a b : Param) : Param := (a.1-b.1,a.2-b.2)
private def ple (a b : Param) : Bool := a.1 ≤ b.1 && a.2 ≤ b.2
private theorem evadd (h : ℕ) (a b : Param) : ev h (padd a b)=ev h a+ev h b := by
  unfold ev padd;dsimp;ring
private theorem evsub (h : ℕ) (a b : Param) : ev h (psub a b)=ev h a-ev h b := by
  unfold ev psub;dsimp;ring
private theorem evle (h : ℕ) {a b : Param} (hyp : ple a b=true) : ev h a ≤ ev h b := by
  have hs : a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by simpa [ple] using hyp
  exact add_le_add hs.1 (mul_le_mul_of_nonneg_right hs.2 (by positivity))

private abbrev PBand := Param × Param
private def penlarge (m : ℕ) (x : ℤ) : Param := (x,if (m/2:ℕ) < x then 6 else 0)
private def spread (m : ℕ) (b : Band) : PBand := (penlarge m b.1,penlarge m b.2)
private def evalBand (h : ℕ) (b : PBand) : Band := (ev h b.1,ev h b.2)
private def reverseP (m : ℕ) (s : Bool) (b : PBand) : PBand :=
  if s then (psub (m,6) b.2,psub (m,6) b.1) else b
private theorem evalRev (m h : ℕ) (s : Bool) (b : PBand) :
    invertBand (m+6*h) s (evalBand h b)=evalBand h (reverseP m s b) := by
  cases s <;> simp [invertBand,reverseP,evalBand,ev,psub] <;> constructor <;> ring

private structure SeriesPatch where
  base : MeshPatch
  dt : ℤ
  du : ℤ
  nx : ℕ
  ny : ℕ
deriving DecidableEq
private def atTime (s : SeriesPatch) (h : ℕ) : MeshPatch :=
  { s.base with t0:=ev h (s.base.t0,s.dt),u0:=ev h (s.base.u0,s.du) }
private def grows {m : ℕ} (z : GridCell m) (s : SeriesPatch) : Bool := Id.run do
  let d:=s.base
  let bands := fun i => spread m (coordinateBands z i)
  let a := reverseP m d.fa (bands d.a)
  let b := reverseP m d.fb (bands d.b)
  let c := bands d.c
  let t : Param := (d.t0,s.dt)
  let u : Param := (d.u0,s.du)
  let l : Param := (2,2*s.nx)
  let w : Param := (3,3*s.ny)
  return (d.a != d.b && d.b != d.c && d.c != d.a &&
    (a == ((0,0),(0,0)) || b == ((0,0),(0,0))) && ple (0,0) a.1 && ple (0,0) b.1 &&
      ple t (psub a.1 b.2) && ple (psub a.2 b.1) (padd t (if d.swapped then w else l)) &&
      ple u c.1 && ple c.2 (padd u (if d.swapped then l else w)))

private theorem accepts_box_iff (m l w : ℕ) (bands : Fin 3 → Band) (d : MeshPatch) :
    acceptsBox m l w bands d=true ↔
    let a:=invertBand m d.fa (bands d.a)
    let b:=invertBand m d.fb (bands d.b)
    let c:=bands d.c
    d.a≠d.b ∧ d.b≠d.c ∧ d.c≠d.a ∧ (a=(0,0) ∨ b=(0,0)) ∧ 0≤a.1 ∧
      0≤b.1 ∧ d.t0 ≤ a.1-b.2 ∧ a.2-b.1 ≤ d.t0+(if d.swapped then (w:ℤ) else (l:ℤ)) ∧
      d.u0 ≤ c.1 ∧ c.2 ≤ d.u0+(if d.swapped then (l:ℤ) else (w:ℤ)) := by simp [acceptsBox,and_assoc]

private theorem for_all_sizes {m : ℕ} (h : ℕ) (z : GridCell m) (s : SeriesPatch) (verified : grows z s=true) :
    acceptsBox (m+6*h) (2*(1+s.nx*h)) (3*(1+s.ny*h))
      (fun k => evalBand h (spread m (coordinateBands z k))) (atTime s h)=true := by
  let d:=s.base
  let a:=reverseP m d.fa (spread m (coordinateBands z d.a))
  let b:=reverseP m d.fb (spread m (coordinateBands z d.b))
  let c:=spread m (coordinateBands z d.c)
  let t : Param := (d.t0,s.dt)
  let u : Param := (d.u0,s.du)
  let l : Param := (2,2*s.nx)
  let w : Param := (3,3*s.ny)
  have ok : d.a≠d.b ∧ d.b≠d.c ∧ d.c≠d.a ∧ (a=((0,0),(0,0)) ∨ b=((0,0),(0,0))) ∧
      ple (0,0) a.1=true ∧ ple (0,0) b.1=true ∧ ple t (psub a.1 b.2)=true ∧
      ple (psub a.2 b.1) (padd t (if d.swapped then w else l))=true ∧ ple u c.1=true ∧
      ple c.2 (padd u (if d.swapped then l else w))=true := by
    simpa [grows,a,b,c,t,u,l,w,d,and_assoc] using verified
  obtain ⟨hab,hbc,hca,hz,h1,h2,h3,h4,h5,h6⟩ := ok
  have L : ev h l=(2*(1+s.nx*h):ℕ) := by simp [l,ev];ring
  have W : ev h w=(3*(1+s.ny*h):ℕ) := by simp [w,ev];ring
  apply (accepts_box_iff ..).mpr
  simp only [evalRev]
  change d.a≠d.b ∧ d.b≠d.c ∧ d.c≠d.a ∧ (evalBand h a=(0,0) ∨ evalBand h b=(0,0)) ∧
    0 ≤ ev h a.1 ∧ 0 ≤ ev h b.1 ∧ ev h t ≤ ev h a.1-ev h b.2 ∧
    ev h a.2-ev h b.1 ≤ ev h t+(if d.swapped then ((3*(1+s.ny*h):ℕ):ℤ) else ((2*(1+s.nx*h):ℕ):ℤ)) ∧
    ev h u ≤ ev h c.1 ∧ ev h c.2 ≤ ev h u+(if d.swapped then ((2*(1+s.nx*h):ℕ):ℤ) else ((3*(1+s.ny*h):ℕ):ℤ))
  refine ⟨hab,hbc,hca,?_,by simpa [ev] using evle h h1,by simpa [ev] using evle h h2,
    by simpa [evsub] using evle h h3,?_,evle h h5,?_⟩
  · rcases hz with ha|hb
    · left;simp [ha,evalBand,ev]
    · right;simp [hb,evalBand,ev]
  · cases he : d.swapped <;> simpa [he,evsub,evadd,L,W] using evle h h4
  · cases he : d.swapped <;> simpa [he,evadd,L,W] using evle h h6

private theorem variable_index (m : ℕ) (hm : 0 < m) (F : ℕ → ℝ) (x : ℝ)
    (h0 : F 0 ≤ x) (h1 : x ≤ F m) : ∃ i : Fin m, F i.val ≤ x ∧ x ≤ F (i.val+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : F m ≤ x
    · exact ⟨⟨m,Nat.lt_succ_self _⟩,h,h1⟩
    · have hp : 0 < m := by
        by_contra! he;have e : m=0 := by omega
        subst m;exact h h0
      obtain ⟨j,hj⟩ := ih hp (le_of_not_ge h)
      exact ⟨j.castSucc,hj⟩

private theorem expanded_cell (m h : ℕ) (hm : 0 < m) {y : Space} (hy : y ∈ surface) :
    ∃ z : GridCell m, ∀ k, inBand (m+6*h) (evalBand h (spread m (coordinateBands z k))) (y k) := by
  obtain ⟨unit,a,ha⟩ := hy
  have hm' : (m/2:ℕ) < m := by omega
  have em : ev h (penlarge m m)=(m+6*h:ℕ) := by simp [penlarge,ev]; omega
  have ez : ev h (penlarge m 0)=0 := by simp [penlarge,ev]; omega
  let F (i : ℕ) : ℝ := ev h (penlarge m i)
  have ix (j : Fin 2) := variable_index m hm F (((m+6*h:ℕ):ℝ)*y (a.succAbove j))
    (by simpa [F,ez] using mul_nonneg (by positivity : 0 ≤ ((m+6*h:ℕ):ℝ)) (unit (a.succAbove j)).1)
    (by simpa [F,em] using mul_le_mul_of_nonneg_left (unit (a.succAbove j)).2 (show (0:ℝ) ≤ (m+6*h:ℕ) by positivity))
  obtain ⟨i,hi⟩ := ix 0
  obtain ⟨j,hj⟩ := ix 1
  let side:=decide (y a=1)
  refine ⟨((a,side),(i,j)),?_⟩
  intro k
  by_cases eq : k=a
  · subst k
    rcases ha with e|e <;> simp [inBand,coordinateBands,Fin.insertNth_apply_same,evalBand,spread,side,e,ez,em]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    fin_cases k
    · simpa [F,inBand,coordinateBands,Fin.insertNth_apply_succAbove,evalBand,spread] using hi
    · simpa [F,inBand,coordinateBands,Fin.insertNth_apply_succAbove,evalBand,spread] using hj

end

open OMA.S_mo_494950 Set
noncomputable section

private theorem cut_coordinate {c : ℕ} (hc : 0 < c) {l : ℝ} (hl : 0 < l) {x : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (c:ℝ)*l) : ∃ j : Fin c, 0 ≤ x-j.val*l ∧ x-j.val*l ≤ l := by
  have hi := square_index c hc (x/l) (div_nonneg hx.1 hl.le) ((div_le_iff₀ hl).mpr hx.2)
  obtain ⟨j,h1,h2⟩ := hi
  have a := (le_div_iff₀ hl).mp h1
  have b := (div_le_iff₀ hl).mp h2
  exact ⟨j,by linarith,by nlinarith⟩

private theorem patch_cover {m : ℕ} (hm : 0 < m) (h : ℕ)
    (pieces : Fin (m*m) → SeriesPatch) (owner : GridCell m → Fin (m*m))
    (axes : ∀ j, (pieces j).base.a≠(pieces j).base.b ∧ (pieces j).base.b≠(pieces j).base.c ∧ (pieces j).base.c≠(pieces j).base.a)
    (accepted : ∀ z, grows z (pieces (owner z))=true)
    (count : (∑ j, (1+(pieces j).nx*h)*(1+(pieces j).ny*h))=(m+6*h)*(m+6*h)) :
    ∃ G : Fin ((m+6*h)*(m+6*h)) → Plane → Space,
    (∀ i, Fold (box (2/((m+6*h:ℕ):ℝ)) (3/((m+6*h:ℕ):ℝ))) (G i)) ∧
    (∀ y ∈ surface, ∃ i, ∃ x ∈ box (2/((m+6*h:ℕ):ℝ)) (3/((m+6*h:ℕ):ℝ)), G i x=y) := by
  classical
  let M := m+6*h
  have pos : 0 < M := by dsimp [M];omega
  have mr : 0 < (M:ℝ) := by exact_mod_cast pos
  let nx (j : Fin (m*m)) := 1+(pieces j).nx*h
  let ny (j : Fin (m*m)) := 1+(pieces j).ny*h
  let I := (j : Fin (m*m)) × (Fin (nx j) × Fin (ny j))
  have card : Fintype.card I=M*M := by simpa [I,Fintype.card_sigma,Fintype.card_prod,nx,ny,M] using count
  let E := Fintype.equivFinOfCardEq card
  let trans (i : I) : Plane := point (i.2.1.val*(2/(M:ℝ))) (i.2.2.val*(3/(M:ℝ)))
  let geom (i : I) (x : Plane) := model M (atTime (pieces i.1) h) (x+trans i)
  refine ⟨fun k => geom (E.symm k),?_,?_⟩
  · intro k
    let i := E.symm k
    have hu := raw_hinge
    let d := atTime (pieces i.1) h
    let v := point ((d.t0:ℝ)/M) ((d.u0:ℝ)/M)
    have prep := cut_fold hu (R:=univ) isClosed_univ convex_univ v (fun _ _ => trivial)
    have everywhere := post_fold (swap_fold d.swapped prep) (push_iso d (axes _).1 (axes _).2.1 (axes _).2.2)
    have useIt := cut_fold everywhere (box_closed (2/(M:ℝ)) (3/(M:ℝ))) (box_convex ..) (trans i) (fun _ _ => trivial)
    exact useIt
  · intro y hy
    obtain ⟨z,hz⟩ := expanded_cell m h hm hy
    let j := owner z
    obtain ⟨x,hx,im⟩ := boxPreimage pos (atTime (pieces j) h) _
      (for_all_sizes h z (pieces j) (accepted z)) y hz
    obtain ⟨hx0,hx1⟩ := box_mem.mp hx
    have hx0' : 0 ≤ x 0 ∧ x 0 ≤ (nx j:ℝ)*(2/(M:ℝ)) := by
      convert hx0 using 1 <;> dsimp [nx] <;> push_cast <;> ring
    have hx1' : 0 ≤ x 1 ∧ x 1 ≤ (ny j:ℝ)*(3/(M:ℝ)) := by
      convert hx1 using 1 <;> dsimp [ny] <;> push_cast <;> ring
    obtain ⟨u,hu⟩ := cut_coordinate (c:=nx j) (by dsimp [nx];omega) (by positivity) hx0'
    obtain ⟨v,hv⟩ := cut_coordinate (c:=ny j) (by dsimp [ny];omega) (by positivity) hx1'
    let idx : I := ⟨j,u,v⟩
    refine ⟨E idx,x-trans idx,box_mem.mpr ⟨hu,hv⟩,?_⟩
    simpa [geom,idx] using im

private theorem poly_count {m : ℕ} (p : Fin (m*m) → SeriesPatch)
    (s1 : (∑ j : Fin (m*m), ((p j).nx+(p j).ny))=12*m) (s2 : (∑ j : Fin (m*m), ((p j).nx*(p j).ny))=36)
    (h : ℕ) : (∑ j, (1+(p j).nx*h)*(1+(p j).ny*h))=(m+6*h)*(m+6*h) := by
  have expand (j : Fin (m*m)) : (1+(p j).nx*h)*(1+(p j).ny*h)=
    1+((p j).nx+(p j).ny)*h+((p j).nx*(p j).ny)*(h*h) := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,s1,s2]
  simp
  ring

end

open OMA.S_mo_494950 Set
noncomputable section
private def seriesData5 : Array SeriesPatch := #[
  ⟨⟨0,1,2,false,false,(-2),0,false⟩,0,0,0,2⟩,
  ⟨⟨0,1,2,false,false,(-1),3,true⟩,0,6,0,0⟩,
  ⟨⟨0,1,2,false,false,(-4),3,true⟩,(-6),6,0,2⟩,
  ⟨⟨0,1,2,false,false,(-4),0,false⟩,(-6),0,3,2⟩,
  ⟨⟨0,1,2,false,true,(-1),0,true⟩,0,0,0,0⟩,
  ⟨⟨0,1,2,false,true,(-1),2,false⟩,0,0,0,2⟩,
  ⟨⟨1,0,2,false,false,(-2),0,false⟩,0,0,0,2⟩,
  ⟨⟨2,0,1,false,false,(-2),0,false⟩,0,0,0,2⟩,
  ⟨⟨2,0,1,false,false,(-3),3,true⟩,(-6),6,0,2⟩,
  ⟨⟨2,0,1,true,false,(-3),0,true⟩,(-6),0,0,2⟩,
  ⟨⟨2,0,1,true,false,(-2),2,false⟩,0,0,0,2⟩,
  ⟨⟨1,0,2,true,false,(-3),2,false⟩,(-6),0,3,2⟩,
  ⟨⟨1,0,2,true,false,(-5),0,true⟩,(-6),0,0,2⟩,
  ⟨⟨1,0,2,false,false,(-5),3,true⟩,(-6),6,0,2⟩,
  ⟨⟨1,0,2,false,false,(-5),1,true⟩,(-6),0,3,2⟩,
  ⟨⟨1,2,0,false,false,(-1),2,false⟩,0,0,0,2⟩,
  ⟨⟨2,0,1,false,false,(-5),1,true⟩,(-6),0,3,2⟩,
  ⟨⟨0,2,1,true,false,(-1),3,true⟩,0,6,0,0⟩,
  ⟨⟨2,0,1,true,false,(-4),2,false⟩,(-6),0,3,2⟩,
  ⟨⟨0,2,1,true,true,(-1),0,true⟩,0,0,0,0⟩,
  ⟨⟨1,0,2,true,false,(-5),2,false⟩,(-6),0,0,2⟩,
  ⟨⟨0,2,1,true,true,(-1),2,false⟩,0,0,0,2⟩,
  ⟨⟨0,1,2,true,false,(-3),0,true⟩,(-6),0,0,2⟩,
  ⟨⟨0,1,2,true,false,(-3),2,true⟩,(-6),0,3,2⟩,
  ⟨⟨0,1,2,true,false,(-5),1,false⟩,(-6),0,0,2⟩
]

private def series5 (k : Fin 25) : SeriesPatch :=
  seriesData5[k.val]?.getD ⟨⟨0,1,2,false,false,0,0,false⟩,0,0,0,0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem checked_family_5 : ∀ z : GridCell 5, grows z (series5 (lookup5 z))=true := by decide

set_option maxRecDepth 60000 in
private theorem squares_5 (h : ℕ) :
    ∃ G : Fin ((5+6*h)*(5+6*h)) → Plane → Space,
    (∀ i, Fold (box (2/((5+6*h:ℕ):ℝ)) (3/((5+6*h:ℕ):ℝ))) (G i)) ∧
    (∀ y ∈ surface, ∃ i, ∃ x ∈ box (2/((5+6*h:ℕ):ℝ)) (3/((5+6*h:ℕ):ℝ)), G i x=y) := by
  exact patch_cover (m:=5) (by decide) h series5 lookup5 (by decide) checked_family_5
    (poly_count (m:=5) series5 (by rw [← List.sum_ofFn]; decide)
      (by rw [← List.sum_ofFn]; decide) h)

private def seriesData7 : Array SeriesPatch := #[
  ⟨⟨0,1,2,false,false,(-2),0,false⟩,0,0,0,0⟩,
  ⟨⟨0,1,2,false,false,(-1),3,true⟩,0,0,3,0⟩,
  ⟨⟨0,1,2,false,false,(-4),3,true⟩,(-6),0,3,2⟩,
  ⟨⟨0,1,2,false,false,(-5),1,true⟩,(-6),0,0,2⟩,
  ⟨⟨0,2,1,false,false,(-1),2,false⟩,0,0,0,2⟩,
  ⟨⟨0,1,2,false,false,(-7),3,true⟩,(-6),0,3,0⟩,
  ⟨⟨0,1,2,false,false,(-7),0,false⟩,(-6),0,0,0⟩,
  ⟨⟨1,0,2,false,false,(-2),0,false⟩,0,0,0,0⟩,
  ⟨⟨2,0,1,false,false,(-3),0,true⟩,0,0,0,0⟩,
  ⟨⟨2,0,1,false,false,(-3),5,true⟩,0,6,0,0⟩,
  ⟨⟨1,0,2,true,false,(-3),0,true⟩,0,0,0,0⟩,
  ⟨⟨1,0,2,true,false,(-3),2,true⟩,0,0,3,0⟩,
  ⟨⟨1,0,2,true,false,(-3),4,true⟩,0,6,0,0⟩,
  ⟨⟨0,1,2,false,false,(-7),5,true⟩,(-6),6,0,0⟩,
  ⟨⟨0,1,2,false,false,(-4),5,true⟩,(-6),6,0,2⟩,
  ⟨⟨0,1,2,false,false,(-1),5,true⟩,0,6,0,0⟩,
  ⟨⟨2,0,1,true,false,(-3),0,true⟩,0,0,0,0⟩,
  ⟨⟨2,0,1,true,false,(-3),2,true⟩,0,0,3,0⟩,
  ⟨⟨2,0,1,true,false,(-3),4,true⟩,0,6,0,0⟩,
  ⟨⟨1,2,0,true,true,(-1),0,false⟩,0,0,0,0⟩,
  ⟨⟨2,0,1,false,false,(-3),2,false⟩,0,0,0,2⟩,
  ⟨⟨1,0,2,false,false,(-4),0,false⟩,(-6),0,3,0⟩,
  ⟨⟨1,0,2,false,false,(-5),3,true⟩,(-6),0,3,2⟩,
  ⟨⟨1,0,2,false,false,(-5),5,true⟩,(-6),6,0,2⟩,
  ⟨⟨2,0,1,false,false,(-5),0,false⟩,(-6),0,3,0⟩,
  ⟨⟨2,0,1,true,false,(-5),0,false⟩,(-6),0,3,0⟩,
  ⟨⟨2,0,1,false,false,(-5),3,false⟩,(-6),0,3,2⟩,
  ⟨⟨2,0,1,true,false,(-5),3,false⟩,(-6),0,3,2⟩,
  ⟨⟨1,2,0,true,false,(-2),3,true⟩,0,0,3,0⟩,
  ⟨⟨1,2,0,true,true,(-2),3,true⟩,0,0,3,0⟩,
  ⟨⟨1,0,2,true,false,(-5),2,false⟩,(-6),0,3,2⟩,
  ⟨⟨1,0,2,false,false,(-6),0,false⟩,(-6),0,0,0⟩,
  ⟨⟨0,1,2,true,false,(-1),3,true⟩,0,0,3,0⟩,
  ⟨⟨1,2,0,false,true,(-2),5,true⟩,0,6,0,0⟩,
  ⟨⟨0,1,2,true,false,(-3),5,true⟩,0,6,0,0⟩,
  ⟨⟨2,0,1,true,false,(-7),1,false⟩,(-6),0,0,2⟩,
  ⟨⟨2,0,1,false,false,(-7),0,false⟩,(-6),0,0,0⟩,
  ⟨⟨2,0,1,false,false,(-7),3,false⟩,(-6),0,0,2⟩,
  ⟨⟨1,2,0,true,false,(-2),5,true⟩,0,6,0,0⟩,
  ⟨⟨2,0,1,true,false,(-7),4,false⟩,(-6),6,0,0⟩,
  ⟨⟨1,0,2,true,false,(-7),2,false⟩,(-6),0,0,2⟩,
  ⟨⟨0,1,2,true,true,(-1),5,true⟩,0,6,0,0⟩,
  ⟨⟨0,1,2,true,false,(-1),0,false⟩,0,0,0,0⟩,
  ⟨⟨0,1,2,true,false,(-4),0,true⟩,(-6),0,0,2⟩,
  ⟨⟨0,1,2,true,false,(-3),2,false⟩,0,0,0,2⟩,
  ⟨⟨0,1,2,true,false,(-5),2,false⟩,(-6),0,3,2⟩,
  ⟨⟨0,1,2,true,false,(-6),5,true⟩,(-6),6,0,2⟩,
  ⟨⟨0,1,2,true,false,(-7),0,true⟩,(-6),0,0,0⟩,
  ⟨⟨0,1,2,true,false,(-7),2,false⟩,(-6),0,0,2⟩
]

private def series7 (k : Fin 49) : SeriesPatch :=
  seriesData7[k.val]?.getD ⟨⟨0,1,2,false,false,0,0,false⟩,0,0,0,0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem checked_family_7 : ∀ z : GridCell 7, grows z (series7 (lookup7 z))=true := by decide

set_option maxRecDepth 60000 in
private theorem squares_7 (h : ℕ) :
    ∃ G : Fin ((7+6*h)*(7+6*h)) → Plane → Space,
    (∀ i, Fold (box (2/((7+6*h:ℕ):ℝ)) (3/((7+6*h:ℕ):ℝ))) (G i)) ∧
    (∀ y ∈ surface, ∃ i, ∃ x ∈ box (2/((7+6*h:ℕ):ℝ)) (3/((7+6*h:ℕ):ℝ)), G i x=y) := by
  exact patch_cover (m:=7) (by decide) h series7 lookup7 (by decide) checked_family_7
    (poly_count (m:=7) series7 (by rw [← List.sum_ofFn]; decide)
      (by rw [← List.sum_ofFn]; decide) h)

end

open OMA.S_mo_494950 Set
noncomputable section

private theorem multiply_square (M k : ℕ) (hp : 0 < M) (hk : 0 < k)
    (wrap : ∃ G : Fin (M*M) → Plane → Space,
      (∀ i, Fold (box (2/(M:ℝ)) (3/(M:ℝ))) (G i)) ∧
      (∀ y ∈ surface, ∃ i, ∃ x ∈ box (2/(M:ℝ)) (3/(M:ℝ)), G i x=y)) :
    6/((M*M*k:ℕ):ℝ) ∈ feasible (M*M*k) := by
  obtain ⟨G,hf,hc⟩ := wrap
  have mr : (0:ℝ) < M := by exact_mod_cast hp
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have eq : (k:ℝ)*((2/(M:ℝ))/(k:ℝ))=2/(M:ℝ) := by field_simp
  have result := split_templates hk (by positivity : 0 < (2/(M:ℝ))/(k:ℝ)) (by positivity : 0 < 3/(M:ℝ)) G
    (by rw [eq];exact hf) (by rw [eq];exact hc)
  convert result using 1 <;> push_cast <;> field_simp <;> ring

theorem all_exact_counts (n : ℕ) (hn : 0 < n) (cond : 2 ∣ n ∨ 3 ∣ n ∨ ¬Squarefree n) :
    6/(n:ℝ) ∈ feasible n := by
  by_cases he : 2 ∣ n
  · exact two_or_three_attainment n hn (Or.inl he)
  by_cases ht : 3 ∣ n
  · exact two_or_three_attainment n hn (Or.inr ht)
  have hns : ¬ Squarefree n := cond.resolve_left he |>.resolve_left ht
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p,hprime,k,hk⟩ := hns
  have hpos := hprime.pos
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k=0 := by omega
    simp [hz] at hk
    omega
  have pp : p ∣ n := ⟨p*k,by simpa [Nat.mul_assoc] using hk⟩
  have p2 : ¬ 2 ∣ p := fun h => he (dvd_trans h pp)
  have p3 : ¬ 3 ∣ p := fun h => ht (dvd_trans h pp)
  have big := hprime.two_le
  have decomp := Nat.mod_add_div p 6
  have remBound := Nat.mod_lt p (by decide : 0 < 6)
  have casesP : (∃ h, p=5+6*h) ∨ ∃ h, p=7+6*h := by
    by_cases h : p%6=5
    · exact Or.inl ⟨p/6,by omega⟩
    · have h1 : p%6=1 := by
        by_contra nh
        have vals : p%6=0 ∨ p%6=2 ∨ p%6=3 ∨ p%6=4 := by omega
        rcases vals with h0|h2|h3|h4
        · exact p2 ⟨3*(p/6),by omega⟩
        · exact p2 ⟨3*(p/6)+1,by omega⟩
        · exact p3 ⟨2*(p/6)+1,by omega⟩
        · exact p2 ⟨3*(p/6)+2,by omega⟩
      exact Or.inr ⟨p/6-1,by omega⟩
  rcases casesP with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [hk]
    exact multiply_square _ k hpos hkpos (squares_5 h)
  · rw [hk]
    exact multiply_square _ k hpos hkpos (squares_7 h)

end

end CubeStrip

theorem OMA.solution : OMA.R_mo_494950_R1.H3 := CubeStrip.all_exact_counts
