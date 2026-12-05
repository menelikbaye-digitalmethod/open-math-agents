import OMAStatements.S_oeis_a217513
import Mathlib

/-!
# Asymptotic size of a diamond-lattice cluster

Start from Andrew J. Morris's parity-restricted lattice formula for A217513.
The half-open boxes based at its scaled lattice points have side lengths 8, 4,
and 4. They tile space, and every point of a box is within 16 of its base.
The union of the boxes whose bases lie in the radius-R ball is therefore
sandwiched between balls of radii R−16 and R+16. Comparing their volumes
gives Václav Kotešovec's proposed leading term.
-/

namespace DiamondCount
open MeasureTheory Set Metric
open scoped ENNReal NNReal
abbrev Triple := ℤ × ℤ × ℤ
abbrev Space := Fin 3 → ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)
def point (p : Triple) : Space := ![4*(p.1:ℝ)+1, 4*(p.2.1:ℝ)+1, 4*(p.2.2:ℝ)+1]
def widths : Space := ![8,4,4]
def cell (p : Triple) : Set Space := Set.pi univ (fun i => Set.Ico (point p i) (point p i + widths i))
def evenPt (p : Triple) : Prop := Even (p.1+p.2.1+p.2.2)
def energy (p : Triple) : ℤ := (4*p.1+1)^2 + (4*p.2.1+1)^2 + (4*p.2.2+1)^2
noncomputable def pts (n : ℕ) : Finset Triple :=
  ((Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)) ×ˢ
        ((Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)) ×ˢ
          (Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)))).filter
    (fun p : ℤ × ℤ × ℤ =>
      (4 * p.1 + 1) ^ 2 + (4 * p.2.1 + 1) ^ 2 + (4 * p.2.2 + 1) ^ 2 ≤ 16 * (n : ℤ) + 3 ∧
        Even (p.1 + p.2.1 + p.2.2))
lemma a_eq (n : ℕ) : OMA.S_oeis_a217513.a n = 2*(pts n).card := rfl
lemma measurable_cell (p : Triple) : MeasurableSet (cell p) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)
lemma vol_cell (p : Triple) : volume (cell p) = 128 := by
  unfold cell
  rw [volume_pi_pi]
  norm_num [Fin.prod_univ_succ, widths,Real.volume_Ico]
lemma coord_bound {x : ℤ} {n : ℕ} (h : (4*x+1)^2 ≤ 16*(n:ℤ)+3) :
    -((n:ℤ)+1) ≤ x ∧ x ≤ (n:ℤ)+1 := by
  constructor <;> by_contra! hn
  · have : x ≤ -(n:ℤ)-2 := by omega
    nlinarith [mul_self_nonneg (x+1), sq_nonneg (x+1)]
  · have : (n:ℤ)+2 ≤ x := by omega
    nlinarith [sq_nonneg (x-1)]
lemma mem_pts (n : ℕ) (p : Triple) : p ∈ pts n ↔ energy p ≤ 16*(n:ℤ)+3 ∧ evenPt p := by
  classical
  simp only [pts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have he := h.1
    unfold energy at he
    refine ⟨⟨coord_bound ?_,coord_bound ?_,coord_bound ?_⟩,h⟩ <;> nlinarith [sq_nonneg (4*p.1+1),sq_nonneg (4*p.2.1+1),sq_nonneg (4*p.2.2+1)]
lemma cell_coords {u : Space} {p : Triple} (hu : u ∈ cell p) :
    (4*(p.1:ℝ)+1 ≤ u 0 ∧ u 0 < 4*(p.1:ℝ)+9) ∧
    (4*(p.2.1:ℝ)+1 ≤ u 1 ∧ u 1 < 4*(p.2.1:ℝ)+5) ∧
    (4*(p.2.2:ℝ)+1 ≤ u 2 ∧ u 2 < 4*(p.2.2:ℝ)+5) := by
  have h0 := hu 0 (mem_univ _)
  have h1 := hu 1 (mem_univ _)
  have h2 := hu 2 (mem_univ _)
  change _ ≤ _ ∧ _ < _ at h0 h1 h2
  change 4*(p.1:ℝ)+1 ≤ u 0 ∧ u 0 < 4*(p.1:ℝ)+1+8 at h0
  change 4*(p.2.1:ℝ)+1 ≤ u 1 ∧ u 1 < 4*(p.2.1:ℝ)+1+4 at h1
  change 4*(p.2.2:ℝ)+1 ≤ u 2 ∧ u 2 < 4*(p.2.2:ℝ)+1+4 at h2
  exact ⟨⟨h0.1,by linarith [h0.2]⟩,⟨h1.1,by linarith [h1.2]⟩,h2.1,by linarith [h2.2]⟩
lemma unique_cell {p q : Triple} (hp : evenPt p) (hq : evenPt q) {u : Space}
    (hup : u ∈ cell p) (huq : u ∈ cell q) : p = q := by
  obtain ⟨⟨h0,h0'⟩,⟨h1,h1'⟩,h2,h2'⟩ := cell_coords hup
  obtain ⟨⟨g0,g0'⟩,⟨g1,g1'⟩,g2,g2'⟩ := cell_coords huq
  have hnear (x y : ℤ) (b : ℝ) (a : 4*(x:ℝ)+1 ≤ b) (a' : b < 4*(y:ℝ)+5) : x ≤ y := by
    have : (x:ℝ) < (y:ℝ)+1 := by linarith
    have hxy : x < y+1 := by exact_mod_cast this
    omega
  have hy : p.2.1 = q.2.1 := le_antisymm (hnear _ _ _ h1 g1') (hnear _ _ _ g1 h1')
  have hz : p.2.2 = q.2.2 := le_antisymm (hnear _ _ _ h2 g2') (hnear _ _ _ g2 h2')
  obtain ⟨j,hj⟩ := hp
  obtain ⟨k,hk⟩ := hq
  have u1 : (p.1:ℝ) < (q.1:ℝ)+2 := by linarith
  have u2 : (q.1:ℝ) < (p.1:ℝ)+2 := by linarith
  have v1 : p.1 < q.1+2 := by exact_mod_cast u1
  have v2 : q.1 < p.1+2 := by exact_mod_cast u2
  exact Prod.ext (by omega) (Prod.ext hy hz)
end DiamondCount

namespace DiamondCount
open MeasureTheory Set Metric
open scoped ENNReal NNReal
lemma cover (u : Space) : ∃ p : Triple, evenPt p ∧ u ∈ cell p := by
  let j := fun i : Fin 3 => ⌊(u i-1)/4⌋
  let bit := (j 0 + j 1 + j 2) % 2
  have hb0 : 0 ≤ bit := Int.emod_nonneg _ (by decide)
  have hb2 : bit < 2 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨(j 0-bit,j 1,j 2),?_,?_⟩
  · change Even (j 0-bit + j 1+j 2)
    rw [Int.even_iff]; dsimp [bit]; omega
  · have lo (i) : 4*(j i:ℝ)+1 ≤ u i := by
      have h := Int.floor_le ((u i-1)/4); dsimp [j]; linarith
    have hi (i) : u i < 4*(j i:ℝ)+5 := by
      have h := Int.lt_floor_add_one ((u i-1)/4); dsimp [j]; linarith
    intro i _
    fin_cases i
    · change 4*((j 0-bit:ℤ):ℝ)+1 ≤ u 0 ∧ u 0 < 4*((j 0-bit:ℤ):ℝ)+1+8
      push_cast
      have b0 : 0 ≤ (bit:ℝ) := by exact_mod_cast hb0
      have b1 : (bit:ℝ) ≤ 1 := by exact_mod_cast (by omega : bit ≤ 1)
      constructor <;> linarith [lo 0,hi 0]
    · change 4*(j 1:ℝ)+1 ≤ u 1 ∧ u 1 < 4*(j 1:ℝ)+1+4
      exact ⟨lo _,by linarith [hi 1]⟩
    · change 4*(j 2:ℝ)+1 ≤ u 2 ∧ u 2 < 4*(j 2:ℝ)+1+4
      exact ⟨lo _,by linarith [hi 2]⟩

def embed (u : Space) : E := WithLp.toLp 2 u
lemma norm_sq (u : Space) : ‖embed u‖^2 = (u 0)^2 + (u 1)^2 + (u 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [embed,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]
lemma near {p : Triple} {u : Space} (hu : u ∈ cell p) : dist (embed u) (embed (point p)) ≤ 16 := by
  rw [dist_eq_norm]
  have he := norm_sq (u-point p)
  change ‖embed (u-point p)‖ ≤ 16
  obtain ⟨⟨l0,r0⟩,⟨l1,r1⟩,l2,r2⟩ := cell_coords hu
  change ‖embed (u-point p)‖^2 = (u 0-(4*(p.1:ℝ)+1))^2 +
    (u 1-(4*(p.2.1:ℝ)+1))^2 + (u 2-(4*(p.2.2:ℝ)+1))^2 at he
  have bound (x a c : ℝ) (l : a ≤ x) (r : x ≤ a+c) : (x-a)^2 ≤ c^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r), mul_nonneg (sub_nonneg.mpr r) (by linarith : 0 ≤ c)]
  have a0 := bound (u 0) _ 8 l0 (by linarith)
  have a1 := bound (u 1) _ 4 l1 (by linarith)
  have a2 := bound (u 2) _ 4 l2 (by linarith)
  nlinarith [sq_nonneg (‖embed (u-point p)‖-16)]
noncomputable def rad (n : ℕ) := Real.sqrt (16*(n:ℝ)+3)
lemma center_bound (p : Triple) (n : ℕ) :
    ‖embed (point p)‖ ≤ rad n ↔ energy p ≤ 16*(n:ℤ)+3 := by
  rw [rad, Real.le_sqrt (norm_nonneg _) (by positivity),norm_sq]
  change (4*(p.1:ℝ)+1)^2+(4*(p.2.1:ℝ)+1)^2+(4*(p.2.2:ℝ)+1)^2 ≤ _
    ↔ (4*p.1+1)^2+(4*p.2.1+1)^2+(4*p.2.2+1)^2 ≤ _
  norm_cast
end DiamondCount

namespace DiamondCount
open MeasureTheory Set Metric
open scoped ENNReal NNReal
def region (n : ℕ) : Set Space := ⋃ p ∈ pts n, cell p
def ballAt (r : ℝ) : Set Space := embed ⁻¹' closedBall 0 r
lemma vol_ballAt (r : ℝ) : volume (ballAt r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi*4/3) := by
  unfold ballAt embed
  rw [(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_closedBall.nullMeasurableSet]
  simp
lemma vol_region (n : ℕ) : volume (region n) = (pts n).card * 128 := by
  unfold region
  rw [measure_biUnion_finset]
  · simp [vol_cell]
  · intro p hp q hq hne
    exact Set.disjoint_left.mpr fun u hu hv => hne (unique_cell ((mem_pts _ _).mp hp).2 ((mem_pts _ _).mp hq).2 hu hv)
  · exact fun p _ => measurable_cell p
lemma squeeze_region (n : ℕ) :
    ballAt (rad n - 16) ⊆ region n ∧ region n ⊆ ballAt (rad n + 16) := by
  constructor
  · intro u hu
    obtain ⟨p, hp, hcell⟩ := cover u
    have hdist := near hcell
    have hu' : ‖embed u‖ ≤ rad n-16 := by simpa [ballAt,mem_closedBall,dist_zero_right] using hu
    have hnorm := norm_le_norm_add_const_of_dist_le (by simpa only [dist_comm] using hdist : dist (embed (point p)) (embed u) ≤ 16)
    have hc : ‖embed (point p)‖ ≤ rad n := by linarith
    exact Set.mem_iUnion₂.mpr ⟨p,(mem_pts _ _).mpr ⟨(center_bound _ _).mp hc,hp⟩,hcell⟩
  · intro u hu
    obtain ⟨p,hp,hcell⟩ := Set.mem_iUnion₂.mp hu
    have hc := (center_bound _ _).mpr ((mem_pts _ _).mp hp).1
    have hdist := near hcell
    have hnorm := norm_le_norm_add_const_of_dist_le hdist
    simpa [ballAt,mem_closedBall,dist_zero_right] using (show ‖embed u‖ ≤ rad n+16 by linarith)

lemma bounds (n : ℕ) (hn : 16 ≤ n) :
    Real.pi / 48 * (rad n-16)^3 ≤ (OMA.S_oeis_a217513.a n : ℝ) ∧
    (OMA.S_oeis_a217513.a n : ℝ) ≤ Real.pi / 48 * (rad n+16)^3 := by
  have h16 : 16 ≤ rad n := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have : (16:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨lo,hi⟩ := squeeze_region n
  have low := measure_mono (μ := volume) lo
  have high := measure_mono (μ := volume) hi
  rw [vol_region,vol_ballAt] at low high
  have l := ENNReal.toReal_mono (by finiteness) low
  have h := ENNReal.toReal_mono (by finiteness) high
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ rad n-16),ENNReal.toReal_ofReal (by linarith : 0 ≤ rad n+16),
    ENNReal.toReal_natCast] at l h
  rw [a_eq]; push_cast
  norm_num at l h
  constructor <;> linarith
end DiamondCount

namespace DiamondCount
open Filter Topology
noncomputable def scale (n : ℕ) : ℝ := Real.sqrt (16*(n:ℝ))
lemma scale_top : Tendsto scale atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
lemma scaled_lim (c : ℝ) : Tendsto (fun n : ℕ => ((rad n + c)/scale n)^3) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 3/(16*(n:ℝ))) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div] using (tendsto_const_div_atTop_nhds_zero_nat (3/16:ℝ))
  have hr : Tendsto (fun n : ℕ => rad n / scale n) atTop (𝓝 1) := by
    have h' := ((tendsto_const_nhds (x := (1:ℝ))).add h0).sqrt
    rw [add_zero,Real.sqrt_one] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [rad, scale]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hc : Tendsto (fun n : ℕ => c / scale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_top
  simpa only [add_div,add_zero,one_pow] using (hr.add hc).pow 3

lemma factor (n : ℕ) : (16*(n:ℝ))^((3:ℝ)/2) = (scale n)^3 := by
  rw [scale,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

end DiamondCount
open DiamondCount in
theorem OMA.solution : type_of% @OMA.S_oeis_a217513.main := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity)).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaled_lim (-16)) (scaled_lim 16)
  all_goals
    filter_upwards [Filter.eventually_ge_atTop 16] with n hn
    obtain ⟨hlo,hhi⟩ := bounds n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < scale n := by unfold scale; positivity
    simp only [Pi.div_apply,factor,div_pow]
    have hp := Real.pi_pos
    first
    | apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ scale n ^ 3)]
    | apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ scale n ^ 3)]
