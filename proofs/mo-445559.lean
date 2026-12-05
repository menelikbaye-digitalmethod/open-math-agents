import OMAStatements.S_mo_445559
import Mathlib

open OMA.S_mo_445559 Set Filter
open scoped Topology

/-- The 24 roots in lattice coordinates, with unit coordinate vectors added
for the interior argument. The change of coordinates is (T z)/2 below. -/
private def verts : Finset Z4 := [
  ![-2,-1,-1,2], ![-1,-2,-1,2], ![-1,-1,-2,2], ![-1,-1,0,0],
  ![-1,-1,0,2], ![-1,0,-1,0], ![-1,0,-1,2], ![-1,0,0,0],
  ![-1,0,1,0], ![-1,1,0,0], ![0,-1,-1,0], ![0,-1,-1,2],
  ![0,-1,0,0], ![0,-1,1,0], ![0,0,-1,0], ![0,0,0,-1],
  ![0,0,0,1], ![0,0,1,0], ![0,1,-1,0], ![0,1,0,0],
  ![0,1,1,-2], ![0,1,1,0], ![1,-1,0,0], ![1,0,-1,0],
  ![1,0,0,0], ![1,0,1,-2], ![1,0,1,0], ![1,1,0,-2],
  ![1,1,0,0], ![1,1,2,-2], ![1,2,1,-2], ![2,1,1,-2]].toFinset

private def T {R : Type*} [Ring R] (v : Fin 4 → R) (i : Fin 4) : R :=
  if i=3 then v 3 else 2*v i + v 3

private def good (x : R4) : Prop := (∀ i, |T x i| ≤ 2) ∧ ∑ i, |T x i| ≤ 4

private lemma axis : ∀ i : Fin 4, Pi.single i (1:ℤ) ∈ verts := by decide
private lemma symmV : ∀ z ∈ verts, -z ∈ verts := by decide

private lemma inside (x : R4) (hx : x ∈ poly verts) : good x := by
  have cv : Convex ℝ {y | good y} := by
    intro v hv w hw a b ha hb hab
    change good v at hv
    change good w at hw
    have e (i) : T (a • v + b • w) i = a*T v i+b*T w i := by
      by_cases h : i=3 <;> simp [T,h] <;> ring
    have bd (i) : |T (a • v+b • w) i| ≤ a*|T v i|+b*|T w i| := by
      rw [e]; simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*T v i) (b*T w i)
    constructor
    · intro i
      apply (bd i).trans
      nlinarith [mul_le_mul_of_nonneg_left (hv.1 i) ha, mul_le_mul_of_nonneg_left (hw.1 i) hb]
    · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bd i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      nlinarith [mul_le_mul_of_nonneg_left hv.2 ha, mul_le_mul_of_nonneg_left hw.2 hb]
  apply (cv.convexHull_subset_iff.mpr ?_) hx
  rintro _ ⟨z,hz,rfl⟩
  have h : ∀ v ∈ verts, (∀ i, |T v i| ≤ 2) ∧ ∑ i, |T v i| ≤ 4 := by decide
  have castT (i) : T (liftZ z) i = ((T z i : ℤ) : ℝ) := by by_cases e : i=3 <;> simp [T,liftZ,e]
  change (∀ i, |T (liftZ z) i| ≤ 2) ∧ ∑ i, |T (liftZ z) i| ≤ 4
  simp_rw [castT]
  exact_mod_cast h z hz

private lemma origin : (0 : R4) ∈ interior (poly verts) := by
  have mem (z : Z4) (hz : z ∈ verts) : liftZ z ∈ poly verts :=
    subset_convexHull ℝ _ ⟨z,hz,rfl⟩
  have cv := convex_convexHull ℝ (liftZ '' (verts : Set Z4))
  have seg (i : Fin 4) (t : ℝ) (ht : |t| ≤ 1) : Pi.single i t ∈ poly verts := by
    obtain ⟨l,u⟩ := abs_le.mp ht
    have he := cv (mem _ (axis i)) (mem _ (symmV _ (axis i)))
      (a := (1+t)/2) (b := (1-t)/2) (by linarith) (by linarith) (by ring)
    change _ ∈ poly verts at he
    convert he using 2
    funext j; by_cases h : j=i <;> simp [liftZ,Pi.single_apply,h] <;> ring
  rw [mem_interior_iff_mem_nhds]
  have near (i : Fin 4) : ∀ᶠ x : R4 in 𝓝 0, |4*x i| < 1 :=
    ((continuous_const.mul (continuous_apply i)).abs.continuousAt).eventually_lt continuousAt_const
      (by norm_num)
  filter_upwards [eventually_all.mpr near] with x hx
  have he := cv.sum_mem (t := Finset.univ) (w := fun _ : Fin 4 => (1/4:ℝ))
    (fun _ _ => by norm_num) (by norm_num) (fun i _ => seg i (4*x i) (hx i).le)
  change _ ∈ poly verts at he
  convert he using 2
  funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]

private lemma strictScale {a b c : ℝ} (hc : 1 < c) (hb : 0 < b) (h : c*a ≤ b) : a < b := by
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hc) (lt_of_lt_of_le hb hn)]

private noncomputable abbrev small : Finset Z4 := Finset.Icc (fun _ => -1) (fun _ => 1)

private lemma onlyOrigin {z : Z4} (hz : liftZ z ∈ interior (poly verts)) : z = 0 := by
  have near : ∀ᶠ c : ℝ in 𝓝 1, c • liftZ z ∈ poly verts :=
    (continuous_id.smul continuous_const).continuousAt (by simpa using mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨c,hc,hv⟩ := ((frequently_gt_nhds (1:ℝ)).and_eventually near).exists
  obtain ⟨h1,h2⟩ := inside _ hv
  have e (i) : |T (c • liftZ z) i| = c * |((T z i : ℤ):ℝ)| := by
    have he : T (c • liftZ z) i = c * ((T z i : ℤ):ℝ) := by
      by_cases h : i=3 <;> simp [T,liftZ,h] <;> ring
    rw [he,abs_mul,abs_of_pos (by linarith : 0 < c)]
  simp_rw [e] at h1 h2
  rw [← Finset.mul_sum] at h2
  have b1 (i) : |T z i| < 2 := by exact_mod_cast strictScale hc (by norm_num) (h1 i)
  have b2 : ∑ i, |T z i| < 4 := by exact_mod_cast strictScale hc (by norm_num) h2
  have bound (i : Fin 4) : -1 ≤ z i ∧ z i ≤ 1 := by
    have hi := abs_lt.mp (b1 i)
    have hj := abs_lt.mp (b1 3)
    by_cases h : i=3 <;> simp [T,h] at hi hj ⊢ <;> omega
  have hzsmall : z∈small := Finset.mem_Icc.mpr ⟨fun i => (bound i).1,fun i => (bound i).2⟩
  exact (show ∀ v ∈ small, (∀ i, |T v i| < 2) → (∑ i, |T v i| < 4) → v = 0 by decide) z hzsmall b1 b2

private def dotZ (a z : Z4) := ∑ i, a i * z i

theorem OMA.solution : type_of% @OMA.S_mo_445559.main := by
  have e0 : liftZ 0 = 0 := by funext i; change ((0:ℤ):ℝ) = 0; norm_num
  refine ⟨verts,symmV,fun z => ⟨onlyOrigin,fun h => by subst z; rw [e0]; exact origin⟩,?_⟩
  rintro ⟨A,t,hu,hA⟩
  have allzero (i : Fin 4) : A i = 0 := by
    have bounded (z) (hz : z ∈ verts) : |dotZ (A i) z| ≤ 1 := by
      have h1 := abs_le.mp (hA z hz i)
      have h2 := abs_le.mp (hA (-z) (symmV _ hz) i)
      change -1 ≤ dotZ (A i) z + t i ∧ dotZ (A i) z + t i ≤ 1 at h1
      change -1 ≤ dotZ (A i) (-z) + t i ∧ dotZ (A i) (-z) + t i ≤ 1 at h2
      have he : dotZ (A i) (-z) = -dotZ (A i) z := by simp [dotZ,Finset.sum_neg_distrib]
      rw [he] at h2
      exact abs_le.mpr ⟨by omega,by omega⟩
    have bd (j : Fin 4) : |A i j| ≤ 1 := by
      simpa [dotZ,Pi.single_apply,mul_ite] using bounded _ (axis j)
    have hs : A i ∈ small := Finset.mem_Icc.mpr ⟨fun j => (abs_le.mp (bd j)).1,fun j => (abs_le.mp (bd j)).2⟩
    exact (show ∀ a ∈ small, (∀ z ∈ verts, |dotZ a z| ≤ 1) → a = 0 by decide) (A i) hs bounded
  have hzero : A = 0 := funext allzero
  simp [hzero] at hu
