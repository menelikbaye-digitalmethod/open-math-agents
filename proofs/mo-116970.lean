import OMAStatements.S_mo_116970
import Mathlib

/-!
# A star dominated by every longest tour on a circle

The longest tour dominates the cutoff counts of a star centered at one of the given points.
We use chord lengths' circular-cut decomposition, a canonical odd cycle / even ladder,
and one-dimensional uncrossing on the opposite halves of the even ladder.

Problem: https://mathoverflow.net/questions/116970
-/
/-! ## MonotoneNeighbor -/
/-! The ordered-neighbor lemma used in the even case of MO 116970. -/
namespace LongestCircleTour

private theorem q1 {x X y Y : ℝ} (hx : x ≤ X) (hy : y ≤ Y) :
    |x-y| + |X-Y| ≤ |x-Y| + |X-y| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private theorem q2 {k : ℕ} (d : Fin (k+1) → ℝ) :
    ∃ i, (∀ u, d i ≤ d u) ∧ (∀ u, d u ≤ d i → i ≤ u) := by
  classical
  obtain ⟨q, -, hq⟩ := (Finset.univ : Finset (Fin (k+1))).exists_min_image d
    ⟨0, Finset.mem_univ 0⟩
  let s := Finset.univ.filter fun i => d i ≤ d q
  have hs : s.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  let i := s.min' hs
  have hi : d i ≤ d q := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨i, fun u => hi.trans (hq u (Finset.mem_univ _)), fun u hu => ?_⟩
  exact s.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.trans hi⟩)

private theorem q3 {k : ℕ} (F : Fin (k+1) → Fin (k+1)) (hF : Monotone F) :
    ∃ i, F i = i := by
  classical
  let s := Finset.univ.filter fun i => i ≤ F i
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩⟩
  let i := s.max' hs
  have hi : i ≤ F i := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hm : F i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF hi⟩
  exact ⟨i, le_antisymm (s.le_max' _ hm) hi⟩

/-- Given two nondecreasing real lists and order-preserving neighbor choices,
there is a single position in the first list at least as far from each entry
of the second as its chosen neighbor. -/
theorem q4 {k : ℕ} (a b : Fin (k+1) → ℝ) (ha : Monotone a) (hb : Monotone b)
    (f : Fin (k+1) → Fin (k+1)) (hf : Monotone f) :
    ∃ j, ∀ i, |a (f i) - b i| ≤ |a j - b i| := by
  classical
  let W (j i : Fin (k+1)) : ℝ := |a j - b i| - |a (f i) - b i|
  have hm (j) := q2 (W j)
  choose h hmin hleast using hm
  have hh : Monotone h := by
    intro j l hjl
    by_contra! rev
    have hc := q1 (ha hjl) (hb rev.le)
    have h₁ := hmin j (h l)
    have h₂ := hmin l (h j)
    have ht : W j (h l) ≤ W j (h j) := by
      dsimp only [W] at h₁ h₂ ⊢
      linarith
    exact (not_le_of_gt rev) (hleast j (h l) ht)
  obtain ⟨j, hj⟩ := q3 (fun j => f (h j)) (hf.comp hh)
  refine ⟨j, fun i => ?_⟩
  have hi := hmin j i
  dsimp only [W] at hi
  rw [hj, sub_self] at hi
  exact sub_nonneg.mp hi

end LongestCircleTour

/-! ## EvenTransport -/
namespace LongestCircleTour

/-- The unit circle with real angles in radians. -/
noncomputable def q5 (a : ℝ) : ℂ := Complex.exp (Complex.I * (a : ℂ))

@[simp] theorem norm_point (a : ℝ) : ‖q5 a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem q6 (a b : ℝ) :
    ‖q5 a - q5 b‖ = |2 * Real.sin ((b-a)/2)| := by
  rw [norm_sub_rev]
  have he : q5 a * q5 (b-a) = q5 b := by
    unfold q5
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [show q5 b - q5 a = q5 a * (q5 (b-a) - 1) by
    rw [mul_sub, he, mul_one], norm_mul, norm_point, one_mul]
  exact Complex.norm_exp_I_mul_ofReal_sub_one _

theorem q7 {a b u v : ℝ} (h : |b-a| ≤ v-u) (hπ : v-u ≤ Real.pi) :
    ‖q5 a - q5 b‖ ≤ ‖q5 u - q5 v‖ := by
  have ordered {a b : ℝ} (hab : a ≤ b) (hab' : b-a ≤ v-u) :
      ‖q5 a - q5 b‖ ≤ ‖q5 u - q5 v‖ := by
    have hp := Real.pi_pos
    have hz : 0 ≤ Real.sin ((b-a)/2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hu : 0 ≤ Real.sin ((v-u)/2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hh : Real.sin ((b-a)/2) ≤ Real.sin ((v-u)/2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [q6, q6, abs_of_nonneg (mul_nonneg (by norm_num) hz),
        abs_of_nonneg (mul_nonneg (by norm_num) hu)]
    linarith
  by_cases hab : a ≤ b
  · exact ordered hab ((le_abs_self _).trans h)
  · rw [norm_sub_rev]
    exact ordered (le_of_not_ge hab) (by rw [abs_of_nonpos (by linarith : b-a ≤ 0)] at h; linarith)

theorem q8 {a y : ℝ} (h₀ : a ≤ y) (h₁ : y-a ≤ 2*Real.pi) :
    ‖q5 a - q5 y‖ = 2 * Real.cos (|a - (y-Real.pi)| / 2) := by
  have hsin : 0 ≤ Real.sin ((y-a)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [q6, abs_of_nonneg (mul_nonneg (by norm_num) hsin)]
  have e : |a - (y-Real.pi)| / 2 = |(a - (y-Real.pi))/2| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [e, Real.cos_abs, show (a - (y-Real.pi))/2 = Real.pi/2 - (y-a)/2 by ring,
    Real.cos_pi_div_two_sub]

/-- For two consecutive ordered blocks of circle points, monotone neighbor
choices in the first block imply a single input q5 whose distances to
the whole second block are termwise dominated by the chosen chords. -/
theorem q9 {k : ℕ} (a y : Fin (k+1) → ℝ)
    (ha : Monotone a) (hy : Monotone y) (h₀ : ∀ i j, a j ≤ y i)
    (h₁ : ∀ i j, y i - a j ≤ 2 * Real.pi)
    (f : Fin (k+1) → Fin (k+1)) (hf : Monotone f) :
    ∃ j, ∀ i, ‖q5 (a j) - q5 (y i)‖ ≤ ‖q5 (a (f i)) - q5 (y i)‖ := by
  obtain ⟨j,hj⟩ := q4 a (fun i => y i - Real.pi) ha
    (fun _ _ hij => sub_le_sub_right (hy hij) _) f hf
  refine ⟨j, fun i => ?_⟩
  rw [q8 (h₀ i j) (h₁ i j), q8 (h₀ i (f i)) (h₁ i (f i))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · have h := h₀ i j
    have h' := h₁ i j
    have hp := Real.pi_pos
    have h'' : |a j - (y i - Real.pi)| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · exact div_le_div_of_nonneg_right (hj i) (by norm_num)

/-- Finite threshold-count bookkeeping. Distances on the first block are
paid by the global lower bound; only the other block requires edge witnesses. -/
theorem q10 {n h : ℕ} (star len : Fin n → ℝ)
    (X Y : Fin h → Fin n) (e : Fin h → Fin n) (L : ℝ)
    (cover : ∀ v, (∃ i, X i = v) ∨ ∃ i, Y i = v)
    (hX : ∀ i, star (X i) ≤ L) (hL : ∀ u, L ≤ len u)
    (he : Function.Injective e) (pay : ∀ i, star (Y i) ≤ len (e i)) (t : ℝ) :
    (Finset.univ.filter (fun v => t ≤ star v)).card ≤
      (Finset.univ.filter (fun u => t ≤ len u)).card := by
  classical
  by_cases ht : t ≤ L
  · simpa [fun u => ht.trans (hL u)] using
      (Finset.card_le_card (Finset.filter_subset (fun v => t ≤ star v) Finset.univ))
  let S := Finset.univ.filter (fun i => t ≤ star (Y i))
  have hs : Finset.univ.filter (fun v => t ≤ star v) ⊆ S.image Y := by
    intro v hv
    have gv := (Finset.mem_filter.mp hv).2
    rcases cover v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (ht (gv.trans (hX i))).elim
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, gv⟩, rfl⟩
  calc
    _ ≤ (S.image Y).card := Finset.card_le_card hs
    _ ≤ S.card := Finset.card_image_le
    _ ≤ _ := Finset.card_le_card_of_injOn e
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hi).2).trans (pay i)⟩) he.injOn

/-- The complete transport-to-stars conclusion, parametrized only by the
geometric/combinatorial facts supplied by a shortest canonical ladder edge.
If len is an edge ordering with the same multiset as the input tour,
the conclusion is exactly the domination required by the OMA statement. -/
theorem q11 {n k : ℕ} (p : Fin n → ℂ) (len : Fin n → ℝ)
    (X Y : Fin (k+1) → Fin n) (e : Fin (k+1) → Fin n) (f : Fin (k+1) → Fin (k+1))
    (a y : Fin (k+1) → ℝ) (u v : ℝ)
    (cover : ∀ w, (∃ i, X i = w) ∨ ∃ i, Y i = w)
    (hX : ∀ i, p (X i) = q5 (a i)) (hY : ∀ i, p (Y i) = q5 (y i))
    (ha : Monotone a) (hy : Monotone y) (h₀ : ∀ i j, a j ≤ y i)
    (h₁ : ∀ i j, y i - a j ≤ 2*Real.pi)
    (hspan : ∀ i j, |a i-a j| ≤ v-u) (hπ : v-u ≤ Real.pi)
    (hlow : ∀ w, ‖q5 u - q5 v‖ ≤ len w)
    (hf : Monotone f) (he : Function.Injective e)
    (hedge : ∀ i, ‖p (X (f i)) - p (Y i)‖ ≤ len (e i)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ t : ℝ,
      (Finset.univ.filter (fun w => t ≤ ‖z - p w‖)).card ≤
        (Finset.univ.filter (fun w => t ≤ len w)).card := by
  obtain ⟨j, hj⟩ := q9 a y ha hy h₀ h₁ f hf
  refine ⟨q5 (a j), norm_point _, fun t => ?_⟩
  apply q10 (fun w => ‖q5 (a j) - p w‖) len X Y e ‖q5 u - q5 v‖ cover
  · intro i
    rw [hX i]
    exact q7 (hspan i j) hπ
  · exact hlow
  · exact he
  · intro i
    rw [hY i]
    apply (hj i).trans
    rw [← hX, ← hY]
    exact hedge i

end LongestCircleTour

/-! ## KalmansonGaps -/
/-! Exact nonnegative cut weights for Euclidean chord length in cyclic order. -/

namespace LongestCircleTour
open Real

private theorem q12 {a b : ℝ} (hab : a ≤ b) (hp : b-a ≤ 2*Real.pi) :
    ‖q5 a - q5 b‖ = 2*sin ((b-a)/2) := by
  rw [q6, abs_of_nonneg (mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))]

/-- The unscaled split coefficient of disjoint (possibly touching) gaps in
cyclic order. All angles are lifted to a single real period. -/
noncomputable def q13 (a b c d : ℝ) : ℝ :=
  ‖q5 a - q5 c‖ + ‖q5 b - q5 d‖ -
  ‖q5 a - q5 d‖ - ‖q5 b - q5 c‖

theorem q14 {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hp : d-a ≤ 2*Real.pi) :
    q13 a b c d =
      8*sin ((b-a)/4)*sin ((d-c)/4)*sin ((c+d-a-b)/4) := by
  have S (t : ℝ) : sin ((t-a)/2) - sin ((t-b)/2) =
      2*sin ((b-a)/4)*cos ((2*t-a-b)/4) := by
    rw [sin_sub_sin, show ((t-a)/2-(t-b)/2)/2 = (b-a)/4 by ring,
      show ((t-a)/2+(t-b)/2)/2 = (2*t-a-b)/4 by ring]
  have K : cos ((2*c-a-b)/4) - cos ((2*d-a-b)/4) =
      2*sin ((c+d-a-b)/4)*sin ((d-c)/4) := by
    rw [cos_sub_cos,
      show ((2*c-a-b)/4 + (2*d-a-b)/4)/2 = (c+d-a-b)/4 by ring,
      show ((2*c-a-b)/4 - (2*d-a-b)/4)/2 = -((d-c)/4) by ring, sin_neg]
    ring
  unfold q13
  rw [q12 (hab.trans hbc) (by linarith), q12 (hbc.trans hcd) (by linarith),
    q12 (hab.trans (hbc.trans hcd)) hp, q12 hbc (by linarith)]
  calc
    _ = 2*((sin ((c-a)/2)-sin ((c-b)/2))-(sin ((d-a)/2)-sin ((d-b)/2))) := by ring
    _ = 4*sin ((b-a)/4)*(cos ((2*c-a-b)/4)-cos ((2*d-a-b)/4)) := by rw [S,S]; ring
    _ = _ := by rw [K]; ring

theorem q15 {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hp : d-a ≤ 2*Real.pi) :
    0 ≤ q13 a b c d := by
  rw [q14 hab hbc hcd hp]
  have h₁ : 0 ≤ sin ((b-a)/4) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h₂ : 0 ≤ sin ((d-c)/4) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h₃ : 0 ≤ sin ((c+d-a-b)/4) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  positivity

theorem q16 {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hp : d-a ≤ 2*Real.pi) :
    0 < q13 a b c d := by
  rw [q14 hab.le hbc hcd.le hp]
  have h₁ : 0 < sin ((b-a)/4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h₂ : 0 < sin ((d-c)/4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h₃ : 0 < sin ((c+d-a-b)/4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Rectangle telescoping for the gap kernel of an arbitrary distance table. -/
theorem q17 (D : ℕ → ℕ → ℝ) (r s : ℕ) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
      (D i j + D (i+1) (j+1) - D i (j+1) - D (i+1) j)) =
    D 0 0 + D r s - D 0 s - D r 0 := by
  have C (i : ℕ) : (∑ j ∈ Finset.range s,
      (D i j + D (i+1) (j+1) - D i (j+1) - D (i+1) j)) =
      (D (i+1) s - D (i+1) 0) - (D i s - D i 0) := by
    calc
      _ = ∑ j ∈ Finset.range s, ((D (i+1) (j+1) - D (i+1) j) -
          (D i (j+1) - D i j)) := Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub]
  simp_rw [C]
  rw [Finset.sum_range_sub (fun i => D i s - D i 0)]
  ring

/-- Every chord is the sum of its separating split weights, rotated so
the first endpoint is at 0 and the second endpoint is at r.  We multiply
by two because q13 is the difference rather than its half. -/
theorem q18 (θ : ℕ → ℝ) (r s : ℕ)
    (hcycle : q5 (θ (r+s)) = q5 (θ 0)) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
      q13 (θ i) (θ (i+1)) (θ (r+j)) (θ (r+j+1))) =
    2 * ‖q5 (θ 0) - q5 (θ r)‖ := by
  have H := q17 (fun i j => ‖q5 (θ i) - q5 (θ (r+j))‖) r s
  simp only [← Nat.add_assoc, Nat.add_zero, hcycle, sub_self, norm_zero, sub_zero] at H
  unfold q13
  rw [H, norm_sub_rev (q5 (θ r)) (q5 (θ 0))]
  ring

end LongestCircleTour

/-! ## ThresholdCuts -/
namespace LongestCircleTour
open Finset

/-- Unscaled mixed difference across two gaps of a square table. -/
def q19 (D : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  D i j + D (i+1) (j+1) - D i (j+1) - D (i+1) j

/-- The physical edge [u,v] crosses the circular cut indexed by gaps i,j
exactly when one gap, but not the other, is between the two site ranks. -/
def q20 (u v i j : ℕ) : Prop :=
  ((min u v ≤ i ∧ i < max u v) ∧ ¬ (min u v ≤ j ∧ j < max u v)) ∨
  (¬ (min u v ≤ i ∧ i < max u v) ∧ (min u v ≤ j ∧ j < max u v))
instance (u v i j : ℕ) : Decidable (q20 u v i j) := by unfold q20; infer_instance

theorem q21 (u v i j : ℕ) :
    q20 u v i j ↔
      ((min i j < u ∧ u ≤ max i j) ∧ ¬ (min i j < v ∧ v ≤ max i j)) ∨
      (¬ (min i j < u ∧ u ≤ max i j) ∧ (min i j < v ∧ v ≤ max i j)) := by
  unfold q20; omega

private theorem q22 (D : ℕ → ℕ → ℝ) (sym : ∀ i j, D i j=D j i) (i j : ℕ) :
    q19 D i j = q19 D j i := by unfold q19; rw [sym i j,sym (i+1) (j+1),sym i (j+1),sym (i+1) j]; ring

private theorem q23 (D : ℕ → ℕ → ℝ) (i a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ico a b, q19 D i j) =
    (D (i+1) b-D (i+1) a) - (D i b-D i a) := by
  calc
    _ = ∑ j ∈ Ico a b, ((D (i+1) (j+1)-D (i+1) j) - (D i (j+1)-D i j)) :=
      sum_congr rfl (fun j _ => by unfold q19; ring)
    _ = _ := by rw [sum_sub_distrib, sum_Ico_sub _ hab, sum_Ico_sub _ hab]

private theorem q24 (D : ℕ → ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, ∑ j ∈ Ico a b, q19 D i j) = D b b - D b a - D a b + D a a := by
  simp_rw [q23 D _ a b hab]
  rw [sum_Ico_sub (fun i => D i b-D i a) hab]
  ring

private theorem q25 {α : Type*} [DecidableEq α] (U A : Finset α) (h : A⊆U) (g : α→ℝ) :
    (∑ i ∈ U, g i) = (∑ i ∈ A, g i) + ∑ i ∈ U \ A, g i := by
  rw [sum_sdiff_eq_sub h]
  ring

/-- A single common set of circular split coefficients reconstructs EVERY
table entry. Ordered gap pairs count each physical separating cut twice. -/
theorem q26 (D : ℕ → ℕ → ℝ) (N u v : ℕ)
    (hu : u ≤ N) (hv : v ≤ N) (sym : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i=0) (wrap : ∀ i, D i N=D i 0) :
    (∑ i ∈ range N, ∑ j ∈ range N, if q20 u v i j then q19 D i j else 0)
    = 4 * D u v := by
  classical
  let a := min u v
  let b := max u v
  let A := Ico a b
  let U := range N
  let B := U \ A
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have hAU : A⊆U := by
    intro i hi
    have hib := (mem_Ico.mp hi).2
    exact mem_range.mpr (lt_of_lt_of_le hib (max_le hu hv))
  have sA (i : ℕ) : i ∈ A ↔ a ≤ i ∧ i<b := mem_Ico
  have htot (i : ℕ) : (∑ j ∈ U, q19 D i j) = 0 := by
    have h := q23 D i 0 N (Nat.zero_le _)
    simpa [U, Nat.Ico_zero_eq_range, wrap] using h
  have hsB (i : ℕ) : (∑ j ∈ B, q19 D i j) = -(∑ j ∈ A, q19 D i j) := by
    dsimp only [B]; rw [sum_sdiff_eq_sub hAU, htot, zero_sub]
  let g i j := if q20 u v i j then q19 D i j else 0
  have hg (i j : ℕ) : q20 u v i j ↔ (i∈A ∧ j∉A) ∨ (i∉A ∧ j∈A) := by
    simp only [sA]; rfl
  have ha (i) (hi : i∈A) : (∑ j ∈ U, g i j) = ∑ j ∈ B, q19 D i j := by
    rw [q25 U A hAU]
    have h₁ : (∑ j ∈ A, g i j)=0 := sum_eq_zero (fun j hj => by simp [g,hg,hi,hj])
    rw [h₁,zero_add]
    exact sum_congr rfl (fun j hj => by simp [g,hg,hi,(mem_sdiff.mp hj).2])
  have hb (i) (hi : i∈B) : (∑ j ∈ U, g i j) = ∑ j ∈ A, q19 D i j := by
    rw [q25 U A hAU]
    have hnot := (mem_sdiff.mp hi).2
    have h₁ : (∑ j ∈ B, g i j)=0 := sum_eq_zero (fun j hj => by
      simp [g,hg,hnot,(mem_sdiff.mp hj).2])
    change (∑ j ∈ A, g i j) + (∑ j ∈ B, g i j) = _
    rw [h₁,add_zero]
    exact sum_congr rfl (fun j hj => by simp [g,hg,hnot,hj])
  have hs : (∑ i ∈ B, ∑ j ∈ A, q19 D i j) = ∑ i ∈ A, ∑ j ∈ B, q19 D i j := by
    rw [sum_comm]; exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => q22 D sym j i))
  change (∑ i ∈ U, ∑ j ∈ U, g i j) = _
  rw [q25 U A hAU]
  change (∑ i ∈ A, ∑ j ∈ U, g i j) + (∑ i ∈ B, ∑ j ∈ U, g i j) = _
  rw [sum_congr rfl ha, sum_congr rfl hb, hs]
  simp_rw [hsB]
  rw [sum_neg_distrib]
  have hsq := q24 D a b hab
  have heq : D a b = D u v := by
    rcases le_total u v with huv|hvu
    · simp [a,b,huv]
    · simp [a,b,hvu,sym v u]
  change -(∑ i ∈ Ico a b, ∑ j ∈ Ico a b, q19 D i j) + _ = _
  rw [hsq,diag,diag,sym b a,heq]
  ring

/-- A second, possibly signed system of weights transfers across a global
tie provided it vanishes wherever the positive weights are zero. -/
theorem q27 {γ : Type*} (G : Finset γ) (w q H C : γ → ℝ)
    (nonneg : ∀ g ∈ G, 0 ≤ w g) (dom : ∀ g ∈ G, H g ≤ C g)
    (optimal : (∑ g ∈ G, w g*C g) ≤ ∑ g ∈ G, w g*H g)
    (support : ∀ g ∈ G, w g=0 → q g=0) :
    (∑ g ∈ G, q g*H g) = ∑ g ∈ G, q g*C g := by
  have hterm (g) (hg : g ∈ G) : w g*H g ≤ w g*C g :=
    mul_le_mul_of_nonneg_left (dom g hg) (nonneg g hg)
  have hsum := le_antisymm (sum_le_sum hterm) optimal
  have heq := (sum_eq_sum_iff_of_le hterm).mp hsum
  apply sum_congr rfl
  intro g hg
  rcases (nonneg g hg).eq_or_lt with hz|hp
  · simp [support g hg hz.symm]
  · rw [mul_left_cancel₀ hp.ne' (heq g hg)]

/-- When a geometric mixed difference vanishes, every q34 chord matrix
also has zero mixed difference there; the mask need not be monotone. -/
theorem q28 (F : ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hp : d-a ≤ 2*Real.pi) (hzero : q13 a b c d = 0) :
    F ‖q5 a - q5 c‖ + F ‖q5 b - q5 d‖ -
      F ‖q5 a - q5 d‖ - F ‖q5 b - q5 c‖ = 0 := by
  rcases hab.eq_or_lt with rfl|hab'
  · ring
  rcases hcd.eq_or_lt with rfl|hcd'
  · ring
  exact (ne_of_gt (q16 hab' hbc hcd' hp) hzero).elim

end LongestCircleTour

/-! ## CutProfile -/
namespace LongestCircleTour
open Finset

/-- Finite family of oriented edges on natural-number ranks. -/
abbrev q29 (m : ℕ) := Fin m → ℕ × ℕ

/-- Number (as a real) of edges cut by the interval between two gaps. -/
def q30 {m : ℕ} (H : q29 m) (i j : ℕ) : ℝ :=
  ∑ e, if q20 (H e).1 (H e).2 i j then (1:ℝ) else 0

private theorem q31 {m : ℕ} (H : q29 m) (i : ℕ) : q30 H i i=0 := by
  unfold q30
  exact sum_eq_zero (fun e _ => if_neg (by unfold q20; tauto))

/-- Diagonal gap pairs never separate vertices; set their coefficient to zero. -/
def q32 (D : ℕ→ℕ→ℝ) (g : ℕ×ℕ) : ℝ :=
  if g.1=g.2 then 0 else q19 D g.1 g.2

theorem q33 {m : ℕ} (D : ℕ→ℕ→ℝ) (N : ℕ) (H : q29 m)
    (bound : ∀ e, (H e).1 ≤ N ∧ (H e).2 ≤ N)
    (sym : ∀ i j, D i j = D j i) (diag : ∀ i, D i i=0) (wrap : ∀ i, D i N=D i 0) :
    4*(∑ e, D (H e).1 (H e).2) =
    ∑ g ∈ (range N) ×ˢ (range N), q32 D g * q30 H g.1 g.2 := by
  classical
  let Z (e : Fin m) i j := if q20 (H e).1 (H e).2 i j then q19 D i j else 0
  rw [mul_sum]
  calc
    _ = ∑ e, ∑ i ∈ range N, ∑ j ∈ range N, Z e i j := sum_congr rfl (fun e _ =>
      (q26 D N _ _ (bound e).1 (bound e).2 sym diag wrap).symm)
    _ = ∑ i ∈ range N, ∑ e, ∑ j ∈ range N, Z e i j := sum_comm
    _ = ∑ i ∈ range N, ∑ j ∈ range N, ∑ e, Z e i j :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      by_cases h : i=j
      · subst j
        rw [q31, mul_zero]
        exact sum_eq_zero (fun e _ => if_neg (by unfold q20; tauto))
      · simp only [q32, h, if_false, q30, mul_sum]
        apply sum_congr rfl
        intro e _
        simp [Z, mul_ite]

noncomputable def q34 (F : ℝ→ℝ) (θ : ℕ→ℝ) (i j : ℕ) : ℝ := F ‖q5 (θ i)-q5 (θ j)‖

private theorem q35 (F : ℝ→ℝ) (θ : ℕ→ℝ) (i j : ℕ) :
    q34 F θ i j = q34 F θ j i := by simp only [q34, norm_sub_rev (q5 (θ i))]

private theorem q36 (F : ℝ→ℝ) (θ : ℕ→ℝ) (i j : ℕ) :
    q32 (q34 F θ) (i,j) = q32 (q34 F θ) (j,i) := by
  by_cases h : i=j
  · subst j; rfl
  simp only [q32,h,Ne.symm h,if_false,q19]
  rw [q35 F θ i j,q35 F θ (i+1) (j+1),q35 F θ i (j+1),q35 F θ (i+1) j]
  ring

private theorem q37 (F : ℝ→ℝ) (θ : ℕ→ℝ) (N : ℕ)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N - θ 0 ≤ 2*Real.pi)
    (i j : ℕ) (hi : i<N) (hj : j<N) :
    0 ≤ q32 (q34 id θ) (i,j) ∧
      (q32 (q34 id θ) (i,j)=0 → q32 (q34 F θ) (i,j)=0) := by
  have ordered (i j : ℕ) (hij : i<j) (hj : j<N) :
      0 ≤ q32 (q34 id θ) (i,j) ∧
      (q32 (q34 id θ) (i,j)=0 → q32 (q34 F θ) (i,j)=0) := by
    have hab := mon i (i+1) (by omega) (by omega)
    have hbc := mon (i+1) j (by omega) (by omega)
    have hcd := mon j (j+1) (by omega) (by omega)
    have hp : θ (j+1)-θ i ≤ 2*Real.pi := by
      have h₁ := mon 0 i (by omega) (by omega)
      have h₂ := mon (j+1) N (by omega) le_rfl
      linarith
    simp only [q32,hij.ne,if_false,q19,q34,id_eq]
    exact ⟨q15 hab hbc hcd hp, q28 F hab hbc hcd hp⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact ordered _ _ h hj
  · simp [q32]
  · rw [q36 id θ i j,q36 F θ i j]
    exact ordered _ _ h hi

/-- Cut domination implies the usual chord-length domination. -/
theorem q38 {m : ℕ} (θ : ℕ→ℝ) (N : ℕ) (H C : q29 m)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N-θ 0 ≤ 2*Real.pi)
    (wrap : q5 (θ N)=q5 (θ 0))
    (hH : ∀ e,(H e).1 ≤ N ∧ (H e).2 ≤ N) (hC : ∀ e,(C e).1 ≤ N ∧ (C e).2 ≤ N)
    (dom : ∀ i j, i<N → j<N → q30 H i j ≤ q30 C i j) :
    (∑ e, q34 id θ (H e).1 (H e).2) ≤ ∑ e, q34 id θ (C e).1 (C e).2 := by
  have T (E : q29 m) (hE : ∀ e, (E e).1 ≤ N ∧ (E e).2 ≤ N) :=
    q33 (q34 id θ) N E hE (q35 id θ)
      (by intro i; simp [q34]) (by intro i; simp [q34,wrap])
  have h : (∑ g ∈ (range N) ×ˢ (range N), q32 (q34 id θ) g * q30 H g.1 g.2) ≤
      ∑ g ∈ (range N) ×ˢ (range N), q32 (q34 id θ) g * q30 C g.1 g.2 := by
    apply sum_le_sum
    intro g hg
    have hi := mem_range.mp (mem_product.mp hg).1
    have hj := mem_range.mp (mem_product.mp hg).2
    exact mul_le_mul_of_nonneg_left (dom _ _ hi hj) (q37 id θ N mon width _ _ hi hj).1
  rw [← T H hH,← T C hC] at h
  linarith

/-- Equality of total Euclidean length for a pointwise cut-dominated family
forces equality for every q34 chord-length sum (including arbitrary
thresholds), even with repeated physical points. -/
theorem q39 {m : ℕ} (θ : ℕ→ℝ) (N : ℕ) (H C : q29 m)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N-θ 0 ≤ 2*Real.pi)
    (wrap : q5 (θ N)=q5 (θ 0))
    (hH : ∀ e, (H e).1 ≤ N ∧ (H e).2 ≤ N) (hC : ∀ e, (C e).1 ≤ N ∧ (C e).2 ≤ N)
    (dom : ∀ i j, i<N → j<N → q30 H i j ≤ q30 C i j)
    (opt : (∑ e, q34 id θ (C e).1 (C e).2) ≤ ∑ e, q34 id θ (H e).1 (H e).2)
    (F : ℝ→ℝ) (hF : F 0=0) :
    (∑ e, q34 F θ (H e).1 (H e).2) = ∑ e, q34 F θ (C e).1 (C e).2 := by
  classical
  let G := (range N) ×ˢ (range N)
  have T (W : ℝ→ℝ) (hW : W 0=0) (E : q29 m) (hE : ∀ e,(E e).1 ≤ N ∧ (E e).2 ≤ N) :
      4*(∑ e, q34 W θ (E e).1 (E e).2) =
      ∑ g ∈ G, q32 (q34 W θ) g * q30 E g.1 g.2 :=
    q33 _ _ E hE (q35 W θ) (by intro i; simp [q34,hW])
      (by intro i; simp [q34,wrap])
  have eqt := q27 G (q32 (q34 id θ)) (q32 (q34 F θ))
    (fun g => q30 H g.1 g.2) (fun g => q30 C g.1 g.2)
    (fun g hg => (q37 F θ N mon width _ _ (mem_range.mp (mem_product.mp hg).1)
      (mem_range.mp (mem_product.mp hg).2)).1)
    (fun g hg => dom _ _ (mem_range.mp (mem_product.mp hg).1) (mem_range.mp (mem_product.mp hg).2))
    (by rw [← T id rfl C hC, ← T id rfl H hH]; linarith)
    (fun g hg => (q37 F θ N mon width _ _ (mem_range.mp (mem_product.mp hg).1)
      (mem_range.mp (mem_product.mp hg).2)).2)
  rw [← T F hF H hH,← T F hF C hC] at eqt
  linarith

/-- The exact consequence for real thresholds and cardinalities, in the
form needed to transfer from a canonical even tour to an arbitrary longest
tour, including ties and repeated locations. -/
theorem q40 {m : ℕ} (θ : ℕ→ℝ) (N : ℕ) (H C : q29 m)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N-θ 0 ≤ 2*Real.pi)
    (wrap : q5 (θ N)=q5 (θ 0))
    (hH : ∀ e, (H e).1 ≤ N ∧ (H e).2 ≤ N) (hC : ∀ e, (C e).1 ≤ N ∧ (C e).2 ≤ N)
    (dom : ∀ i j, i<N → j<N → q30 H i j ≤ q30 C i j)
    (opt : (∑ e, q34 id θ (C e).1 (C e).2) ≤ ∑ e, q34 id θ (H e).1 (H e).2)
    (t : ℝ) :
    (Finset.univ.filter (fun e => t ≤ ‖q5 (θ (H e).1)-q5 (θ (H e).2)‖)).card =
    (Finset.univ.filter (fun e => t ≤ ‖q5 (θ (C e).1)-q5 (θ (C e).2)‖)).card := by
  classical
  by_cases ht : t ≤ 0
  · simp [fun x y => ht.trans (norm_nonneg (q5 x-q5 y))]
  let F (x : ℝ) : ℝ := if t ≤ x then 1 else 0
  have he := q39 θ N H C mon width wrap hH hC dom opt F (by simp [F,ht])
  have hs (E : q29 m) : (∑ e, q34 F θ (E e).1 (E e).2) =
      ((Finset.univ.filter (fun e => t ≤ ‖q5 (θ (E e).1)-q5 (θ (E e).2)‖)).card : ℝ) := by
    simp [q34,F]
  rw [hs,hs] at he
  exact_mod_cast he

end LongestCircleTour

/-! ## CircleChart -/
namespace LongestCircleTour

theorem q41 (x : ℝ) : q5 (x+2*Real.pi) = q5 x := by
  unfold q5
  have h : Complex.I * ((x+2*Real.pi : ℝ) : ℂ) =
      Complex.I*(x : ℂ) + 2*(Real.pi : ℂ)*Complex.I := by push_cast; ring
  rw [h,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem q42 (z : ℂ) (hz : ‖z‖=1) : q5 z.arg = z := by
  simpa [q5,hz,mul_comm] using Complex.norm_mul_exp_arg_mul_I z

/-- A one-turn ordered angular chart with rank N closing the circle again.
Repeated sites are kept as separate labels, ordered stably by angle. -/
structure q43 {m : ℕ} (p : Fin (m+1) → ℂ) where
  order : Equiv.Perm (Fin (m+1))
  θ : ℕ → ℝ
  mono : ∀ x y, x ≤ y → y ≤ m+1 → θ x ≤ θ y
  period : θ (m+1) = θ 0+2*Real.pi
  value : ∀ i : Fin (m+1), p (order i) = q5 (θ i.val)

noncomputable def q44 {m : ℕ} (p : Fin (m+1) → ℂ) (unit : ∀ i, ‖p i‖=1) :
    q43 p := by
  classical
  let A : Fin (m+1) → ℝ := fun i => (p i).arg
  let π := Tuple.sort A
  let θ (i : ℕ) := if hi : i < m+1 then A (π ⟨i,hi⟩) else A (π 0)+2*Real.pi
  refine ⟨π,θ,?_,?_,?_⟩
  · intro x y hxy hy
    by_cases h : y < m+1
    · have hx : x < m+1 := lt_of_le_of_lt hxy h
      simp only [θ,dif_pos h,dif_pos hx]
      exact Tuple.monotone_sort A (show (⟨x,hx⟩ : Fin (m+1)) ≤ ⟨y,h⟩ from hxy)
    by_cases hx : x < m+1
    · simp only [θ,dif_pos hx,dif_neg h]
      have hl := Complex.neg_pi_lt_arg (p (π 0))
      have hu := Complex.arg_le_pi (p (π ⟨x,hx⟩))
      dsimp only [A]; linarith
    · simp only [θ,dif_neg hx,dif_neg h,le_refl]
  · simp [θ]
  · intro i
    simp only [θ,dif_pos i.isLt]
    exact (q42 _ (unit _)).symm

/-- Radian angles for the rank order cyclically shifted forward by s.
Its inputs are used only for offsets 0,…,N. -/
noncomputable def q45 (θ : ℕ→ℝ) (N s i : ℕ) : ℝ :=
  if s+i < N then θ (s+i) else θ (s+i-N) + 2*Real.pi

theorem q46 (θ : ℕ→ℝ) (N s : ℕ) (hs : s<N)
    (mono : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y)
    (period : θ N = θ 0 + 2*Real.pi) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    q45 θ N s i ≤ q45 θ N s j := by
  unfold q45
  split <;> split
  · apply mono <;> omega
  · rename_i hx hy
    have h₁ := mono (s+i) N (by omega) le_rfl
    have h₂ := mono 0 (s+j-N) (Nat.zero_le _) (by omega)
    linarith
  · omega
  · apply add_le_add_left
    apply mono <;> omega

theorem q47 (θ : ℕ→ℝ) (N s : ℕ) (hs : s<N) :
    q45 θ N s N = q45 θ N s 0 + 2*Real.pi := by
  simp [q45,hs]

theorem q48 (θ : ℕ→ℝ) (N s i : ℕ) (hs : s<N) (hi : i ≤ N) :
    q5 (q45 θ N s i) = q5 (θ ((s+i)%N)) := by
  unfold q45
  split
  · rename_i h; rw [Nat.mod_eq_of_lt h]
  · rename_i h
    rw [q41, Nat.mod_eq_sub_mod (by omega : N ≤ s+i),
      Nat.mod_eq_of_lt (by omega : s+i-N < N)]

end LongestCircleTour

/-! ## AssignmentColumn -/
namespace LongestCircleTour
open Function

private theorem q49 {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    ∃ x, x ∈ periodicPts f := by
  classical
  let x := Classical.choice ‹Nonempty α›
  obtain ⟨m, n, he, hne⟩ : ∃ m n, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  have aux (m n : ℕ) (hmn : m<n) (h : f^[m] x=f^[n] x) : ∃ y, y ∈ periodicPts f := by
    refine ⟨f^[m] x, mk_mem_periodicPts (n := n-m) (by omega) ?_⟩
    change f^[n-m] (f^[m] x) = f^[m] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hmn.le, ← h]
  rcases lt_or_gt_of_ne hne with hl|hg
  · exact aux m n hl he
  · exact aux n m hg he.symm

/-- A finite matrix with maximum-weight diagonal has a column dominated
pointwise by the diagonal. -/
theorem q50 {α : Type*} [Fintype α] [Nonempty α] (W : α → α → ℝ)
    (hmax : ∀ σ : Equiv.Perm α, (∑ j, W (σ j) j) ≤ ∑ j, W j j) :
    ∃ j, ∀ i, W i j ≤ W i i := by
  classical
  by_contra! bad
  choose f hf using bad
  let S := periodicPts f
  let τ : Equiv.Perm S := Set.BijOn.equiv f (bijOn_periodicPts f)
  let σ : Equiv.Perm α := Equiv.Perm.ofSubtype τ
  have hon (j : α) (hj : j ∈ S) : σ j = f j := by
    apply (Equiv.Perm.ofSubtype_apply_of_mem τ hj).trans
    rfl
  have hoff (j : α) (hj : j ∉ S) : σ j = j :=
    Equiv.Perm.ofSubtype_apply_of_not_mem τ hj
  have hu (j : α) : W (σ j) (σ j) ≤ W (σ j) j := by
    by_cases h : j ∈ S
    · simpa only [hon j h] using (hf j).le
    · rw [hoff j h]
  obtain ⟨u,huS⟩ := q49 f
  have ht : W (σ u) (σ u) < W (σ u) u := by rw [hon u huS]; apply hf
  have hsum : (∑ j, W (σ j) (σ j)) < ∑ j, W (σ j) j :=
    Finset.sum_lt_sum (fun j _ => hu j) ⟨u, Finset.mem_univ _, ht⟩
  have heq : (∑ j, W (σ j) (σ j)) = ∑ j, W j j := Equiv.sum_comp σ (fun j => W j j)
  exact (not_lt_of_ge (hmax σ)) (heq ▸ hsum)

/-- The column lemma in the indexing convention of the original tour. -/
theorem q51 {α : Type*} [Fintype α] [Nonempty α]
    (W : α → α → ℝ) (π : Equiv.Perm α)
    (hmax : ∀ σ : Equiv.Perm α, (∑ i, W i (σ i)) ≤ ∑ i, W i (π i)) :
    ∃ j, ∀ i, W i j ≤ W i (π i) := by
  have hb (σ : Equiv.Perm α) : (∑ i, W (σ i) (π i)) ≤ ∑ i, W i (π i) := by
    have he := Equiv.sum_comp σ (fun i => W i (π (σ.symm i)))
    simpa using he.trans_le (hmax (σ.symm.trans π))
  obtain ⟨j,hj⟩ := q50 (fun i j => W i (π j)) hb
  exact ⟨π j, hj⟩

end LongestCircleTour

/-! ## TourGlue -/
namespace LongestCircleTour

/-- Rank-indexed directed edge list, arbitrary permutations are allowed. -/
def q52 {N : ℕ} (σ : Equiv.Perm (Fin N)) : q29 N := fun i => (i.val,(σ i).val)

/-- Edge list obtained by traversing rank order q(0),...,q(m),q(0). -/
def q53 {m : ℕ} (q : Equiv.Perm (Fin (m+1))) : q29 (m+1) :=
  fun i => ((q i).val,(q (i+1)).val)

/-- Reindexing edge slots has no effect on a cut q30. -/
theorem q54 {m : ℕ} (H : q29 m) (q : Equiv.Perm (Fin m)) (i j : ℕ) :
    q30 (H ∘ q) i j = q30 H i j := by
  exact Equiv.sum_comp q (fun e => if q20 (H e).1 (H e).2 i j then (1:ℝ) else 0)

/-- The permutation giving the successor of each rank in the tour q. -/
def q55 {m : ℕ} (q : Equiv.Perm (Fin (m+1))) : Equiv.Perm (Fin (m+1)) :=
  q.symm.trans ((finRotate (m+1)).trans q)

theorem q56 {m : ℕ} (q : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) :
    q55 q (q i) = q (i+1) := by simp [q55,finRotate_apply]

theorem q57 {m : ℕ} (q : Equiv.Perm (Fin (m+1))) (i j : ℕ) :
    q30 (q53 q) i j = q30 (q52 (q55 q)) i j := by
  have he : q53 q = q52 (q55 q) ∘ q := by
    funext x
    simp [q53,q52,q56]
  rw [he,q54]

noncomputable abbrev site (θ : ℕ→ℝ) {N : ℕ} (i : Fin N) := q5 (θ i.val)

noncomputable def q58 {N : ℕ} (θ : ℕ→ℝ) (H : q29 N) : ℝ :=
  ∑ e, q34 id θ (H e).1 (H e).2

/-- A family of single-cycle witnesses that dominates the cut profiles of
all assignments supplies the odd-case star conclusion for every longest q. -/
theorem q59 {m : ℕ} (θ : ℕ→ℝ)
    (mon : ∀ x y, x ≤ y → y ≤ m+1 → θ x ≤ θ y) (width : θ (m+1)-θ 0 ≤ 2*Real.pi)
    (wrap : q5 (θ (m+1))=q5 (θ 0))
    (q : Equiv.Perm (Fin (m+1)))
    (optimal : ∀ r : Equiv.Perm (Fin (m+1)), q58 θ (q53 r) ≤ q58 θ (q53 q))
    (realize : ∀ σ : Equiv.Perm (Fin (m+1)), ∃ r : Equiv.Perm (Fin (m+1)),
      ∀ i j, i < m+1 → j < m+1 → q30 (q52 σ) i j ≤ q30 (q53 r) i j) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (m+1) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (m+1) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  let W (i j : Fin (m+1)) := ‖site θ i-site θ j‖
  have hm (σ : Equiv.Perm (Fin (m+1))) : (∑ i, W i (σ i)) ≤ ∑ i, W i (q55 q i) := by
    obtain ⟨r,hr⟩ := realize σ
    have h₁ : q58 θ (q52 σ) ≤ q58 θ (q53 r) :=
      q38 θ _ (q52 σ) (q53 r) mon width wrap
        (fun i => ⟨i.isLt.le,(σ i).isLt.le⟩)
        (fun i => ⟨(r i).isLt.le,(r (i+1)).isLt.le⟩) hr
    have he := Equiv.sum_comp q (fun i => W i (q55 q i))
    simp only [q56] at he
    change (∑ i, W i (σ i)) ≤ _
    exact (h₁.trans (optimal r)).trans_eq he
  obtain ⟨j,hj⟩ := q51 W (q55 q) hm
  refine ⟨site θ j,norm_point _,fun t => Finset.card_le_card ?_⟩
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (by
    simpa only [W,q56,norm_sub_rev (site θ (q i)) (site θ j)] using hj (q i))⟩

end LongestCircleTour

/-! ## ShortestArc -/
namespace LongestCircleTour

/-- At least k forward rank steps of a short q66, whichever cyclic
orientation is geometrically shorter. The shortest chosen chord itself
is left unchanged, including the zero-length case. -/
theorem q60 {N k : ℕ} (θ : ℕ→ℝ) (u v : ℕ) (hu : u<N) (hv : v<N)
    (_mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y)
    (_period : θ N=θ 0+2*Real.pi)
    (hk₁ : k ≤ max u v-min u v) (hk₂ : k ≤ N-(max u v-min u v)) :
    ∃ s d, s<N ∧ d ≤ N ∧ k ≤ d ∧
    q45 θ N s d - q45 θ N s 0 ≤ Real.pi ∧
    ‖q5 (q45 θ N s 0) - q5 (q45 θ N s d)‖ =
        ‖q5 (θ u) - q5 (θ v)‖ := by
  let a := min u v
  let b := max u v
  have ha : a<N := lt_of_le_of_lt (min_le_left _ _) hu
  have hb : b<N := max_lt hu hv
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have normeq : ‖q5 (θ a)-q5 (θ b)‖=‖q5 (θ u)-q5 (θ v)‖ := by
    rcases le_total u v with h|h
    · simp [a,b,h]
    · simp [a,b,h,norm_sub_rev (q5 (θ v)) (q5 (θ u))]
  have hdir : a+(b-a)=b := by omega
  by_cases h : θ b-θ a ≤ Real.pi
  · refine ⟨a,b-a,ha,by omega,hk₁,?_,?_⟩
    · simpa [q45,hdir,ha,hb] using h
    · simpa [q45,hdir,ha,hb] using normeq
  · have hwr : b+(N-(b-a))-N=a := by omega
    have hn : ¬ b+(N-(b-a))<N := by omega
    refine ⟨b,N-(b-a),hb,by omega,hk₂,?_,?_⟩
    · simp [q45,hwr,hn,hb]; linarith
    · simp only [q45,Nat.add_zero,if_pos hb,if_neg hn,hwr,q41]
      exact (norm_sub_rev _ _).trans normeq

/-- Rank after cyclic shift, with the actual Fin N q5 type. -/
def q61 {N : ℕ} (s : Fin N) (i : ℕ) : Fin N :=
  ⟨(s.val+i)%N,Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

theorem q62 {k : ℕ} (s : Fin (2*(k+1))) (v : Fin (2*(k+1))) :
    (∃ i : Fin (k+1), q61 s i.val = v) ∨
    ∃ i : Fin (k+1), q61 s (k+1+i.val) = v := by
  have hs := s.isLt
  have hv := v.isLt
  obtain ⟨d,hd,he⟩ : ∃ d, d<2*(k+1) ∧ (s.val+d)%(2*(k+1))=v.val := by
    by_cases h : s.val ≤ v.val
    · refine ⟨v.val-s.val,by omega,?_⟩
      rw [show s.val+(v.val-s.val)=v.val by omega,Nat.mod_eq_of_lt hv]
    · refine ⟨2*(k+1)+v.val-s.val,by omega,?_⟩
      rw [show s.val+(2*(k+1)+v.val-s.val)=v.val+2*(k+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt hv]
  by_cases h : d<k+1
  · exact Or.inl ⟨⟨d,h⟩,Fin.ext he⟩
  · refine Or.inr ⟨⟨d-(k+1),by omega⟩,Fin.ext ?_⟩
    change (s.val+(k+1+(d-(k+1))))%(2*(k+1))=_
    rwa [show k+1+(d-(k+1))=d by omega]

private theorem q63 {α : Type*} [Fintype α] (q : Equiv.Perm α)
    (P : α→Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i => P (q i))).card=(Finset.univ.filter P).card := by
  classical
  simpa using Equiv.sum_comp q (fun i => if P i then (1:ℕ) else 0)

/-- The even-case reduction, parametrized by a completely finite canonical
traversal r, its rank separation, its crossing-edge selections on rotated
half blocks, and its q30 dominance over the given traversal q. -/
theorem q64 {k : ℕ} (θ : ℕ→ℝ) (q r : Equiv.Perm (Fin (2*(k+1))))
    (mon : ∀ x y, x ≤ y → y ≤ 2*(k+1) → θ x ≤ θ y)
    (period : θ (2*(k+1))=θ 0+2*Real.pi)
    (opt : q58 θ (q53 r) ≤ q58 θ (q53 q))
    (dom : ∀ i j, i<2*(k+1) → j<2*(k+1) → q30 (q53 q) i j ≤ q30 (q53 r) i j)
    (span : ∀ e, let uv := q53 r e
      k ≤ max uv.1 uv.2-min uv.1 uv.2 ∧ k ≤ 2*(k+1)-(max uv.1 uv.2-min uv.1 uv.2))
    (neighbor : ∀ s : Fin (2*(k+1)), ∃ f : Fin (k+1)→Fin (k+1), ∃ e : Fin (k+1)→Fin (2*(k+1)),
      Monotone f ∧ Function.Injective e ∧ ∀ i,
      (q53 r (e i) = ((q61 s (f i).val).val,(q61 s (k+1+i.val)).val)) ∨
      (q53 r (e i) = ((q61 s (k+1+i.val)).val,(q61 s (f i).val).val))) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  classical
  let N := 2*(k+1)
  let L (e : Fin N) := ‖q5 (θ (q53 r e).1)-q5 (θ (q53 r e).2)‖
  obtain ⟨e₀,-,he₀⟩ := (Finset.univ : Finset (Fin N)).exists_min_image L
    ⟨⟨0,by dsimp only [N]; omega⟩,Finset.mem_univ _⟩
  let uv := q53 r e₀
  have bnd (o : Equiv.Perm (Fin (2*(k+1)))) (i : Fin N) :
       (q53 o i).1<N ∧ (q53 o i).2<N := ⟨(o i).isLt,(o (i+1)).isLt⟩
  obtain ⟨s,d,hs,hd,hk,hδ,hL⟩ := q60 θ uv.1 uv.2
    (bnd r e₀).1 (bnd r e₀).2 mon period (span e₀).1 (span e₀).2
  let z₀ : Fin N := ⟨s,hs⟩
  let b := q45 θ N s
  let X (i : Fin (k+1)) := q61 z₀ i.val
  let Y (i : Fin (k+1)) := q61 z₀ (k+1+i.val)
  have bmono {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) : b x ≤ b y :=
    q46 θ N s hs mon period x y hxy hy
  have hθ (i : ℕ) (hi : i ≤ N) : site θ (q61 z₀ i) = q5 (b i) :=
    (q48 θ N s i hs hi).symm
  obtain ⟨f,e,hf,he,hE⟩ := neighbor z₀
  have XX (i : Fin (k+1)) : site θ (X i)=q5 (b i.val) := hθ _ (by have := i.isLt; dsimp [N]; omega)
  have YY (i : Fin (k+1)) : site θ (Y i)=q5 (b (k+1+i.val)) := hθ _ (by have := i.isLt; dsimp [N]; omega)
  obtain ⟨z,hz,hzstar⟩ := q11 (site θ) L X Y e f
    (fun i => b i.val) (fun i => b (k+1+i.val)) (b 0) (b d)
    (q62 z₀) XX YY
    (fun i j h => bmono h (by have := j.isLt; dsimp [N]; omega))
    (fun i j h => bmono (by have : i.val ≤ j.val := h; omega)
                         (by have := j.isLt; dsimp [N]; omega))
    (fun i j => bmono (by have := j.isLt; omega)
                      (by have := i.isLt; dsimp [N]; omega))
    (fun i j => by
      have h₁ := bmono (Nat.zero_le j.val) (by have := j.isLt; dsimp [N]; omega)
      have h₂ := bmono (show k+1+i.val ≤ N by have := i.isLt;dsimp [N];omega) (le_refl N)
      have h₃ : b N = b 0+2*Real.pi := q47 θ N s hs
      linarith)
    (fun i j => by
      have h₁ := bmono (show i.val ≤ d by have := i.isLt; omega) hd
      have h₂ := bmono (show j.val ≤ d by have := j.isLt; omega) hd
      have h₃ := bmono (Nat.zero_le i.val) (by have := i.isLt; dsimp [N]; omega)
      have h₄ := bmono (Nat.zero_le j.val) (by have := j.isLt; dsimp [N]; omega)
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
    hδ (fun w => hL.trans_le (he₀ w (Finset.mem_univ _))) hf he
    (fun i => by
      rcases hE i with ha|hb
      · simp only [L,ha,site,X,Y,le_refl]
      · simp only [L,hb,site,X,Y,norm_sub_rev (q5 (θ (q61 z₀ (f i).val).val))
            (q5 (θ (q61 z₀ (k+1+i.val)).val)),le_refl])
  refine ⟨z,hz,fun t => ?_⟩
  rw [q63 q (fun i => t ≤ ‖z-site θ i‖)]
  have eqc := q40 θ N (q53 q) (q53 r) mon
    (by rw [period]; linarith) (by rw [period,q41])
    (fun i => ⟨(bnd q i).1.le,(bnd q i).2.le⟩)
    (fun i => ⟨(bnd r i).1.le,(bnd r i).2.le⟩) dom opt t
  exact (hzstar t).trans_eq eqc.symm

end LongestCircleTour

/-! ## CanonicalTour -/
namespace LongestCircleTour
open Finset

/-- Forward displacement from the first rank of a cyclic interval. -/
def q65 (N a i : ℕ) : ℕ := if a ≤ i then i-a else N+i-a

/-- A cyclic interval contains precisely the ranks at forward displacement < r. -/
def q66 {N : ℕ} (a : Fin N) (r : ℕ) (i : Fin N) : Prop :=
  q65 N a.val i.val < r
instance {N : ℕ} (a : Fin N) (r : ℕ) (i : Fin N) : Decidable (q66 a r i) := by
  unfold q66; infer_instance

theorem q67 {N : ℕ} (a i : Fin N) :
    (finCycle a i).val = if i.val+a.val<N then i.val+a.val else i.val+a.val-N := by
  haveI := a.neZero
  change (i+a).val = _
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega : N ≤ i.val+a.val)]
    exact Nat.mod_eq_of_lt (by omega)

theorem q68 {N : ℕ} (a i : Fin N) :
    q65 N a.val (finCycle a i).val = i.val := by
  rw [q67]
  unfold q65
  split <;> split <;> omega

theorem q69 {N : ℕ} (a i : Fin N) :
    q65 N a.val i.val = ((finCycle a).symm i).val := by
  nth_rw 1 [← (finCycle a).apply_symm_apply i]
  exact q68 a _

theorem q70 {N : ℕ} (a : Fin N) (r : ℕ) (hr : r<N) (i : Fin N) :
    ¬ q66 a r i ↔ q66 (finCycle a ⟨r,hr⟩) (N-r) i := by
  have ha := a.isLt
  have hi := i.isLt
  unfold q66
  rw [q67]
  simp only [Fin.val_mk]
  unfold q65
  split <;> split <;> split <;> omega

/-- Rotation preserves symmetric bounds on both directions' rank separations. -/
theorem q71 {N l : ℕ} (a i j : Fin N)
    (h : l ≤ max i.val j.val-min i.val j.val)
    (h' : max i.val j.val-min i.val j.val ≤ N-l) :
    l ≤ max (finCycle a i).val (finCycle a j).val -
        min (finCycle a i).val (finCycle a j).val ∧
      max (finCycle a i).val (finCycle a j).val -
        min (finCycle a i).val (finCycle a j).val ≤ N-l := by
  rw [q67, q67]
  split <;> split <;> omega

theorem q72 {N l : ℕ} (a i j : Fin N)
    (h : l ≤ max i.val j.val - min i.val j.val)
    (h' : max i.val j.val - min i.val j.val ≤ N-l) :
    l ≤ max (q65 N a.val i.val) (q65 N a.val j.val) -
      min (q65 N a.val i.val) (q65 N a.val j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  have ha := a.isLt
  unfold q65
  split <;> split <;> omega

private def χ {α : Type*} (P : α → Prop) [DecidablePred P] (i : α) : ℕ :=
  if P i then 1 else 0

def q73 {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] : ℕ :=
  ∑ i, if ((P i ∧ ¬P (p i)) ∨ (¬P i ∧ P (p i))) then 1 else 0

def q74 {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] : ℕ :=
  ∑ i, if P i ∧ P (p i) then 1 else 0

theorem q75 {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] :
    q73 p (fun i => ¬ P i) = q73 p P := by
  unfold q73
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> by_cases h' : P (p i) <;> simp [h,h']

theorem q76 {N : ℕ} (p : Equiv.Perm (Fin N)) (P Q : Fin N → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q i) :
    q73 p P = q73 p Q := by
  unfold q73
  simp only [h]

theorem q77 {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] :
    q73 p P + 2 * q74 p P = 2 * ∑ i, χ P i := by
  unfold q73 q74
  rw [mul_sum, ← sum_add_distrib]
  have H : (∑ i, χ P (p i)) = ∑ i, χ P i := Equiv.sum_comp p _
  calc
    _ = ∑ i, (χ P i + χ P (p i)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : P i <;> by_cases h' : P (p i) <;> simp [χ,h,h']
    _ = _ := by rw [sum_add_distrib, H, two_mul]

theorem q78 {N : ℕ} (a : Fin N) (r : ℕ) (hr : r<N) :
    (∑ i, χ (q66 a r) i) = r := by
  rw [← Equiv.sum_comp (finCycle a) (χ (q66 a r))]
  simp only [χ, q66, q68]
  have he : (∑ i : Fin N, if i.val < r then 1 else 0 : ℕ) =
      (Iio (⟨r,hr⟩ : Fin N)).card := by
    have E : (univ.filter (fun i : Fin N => i.val < r)) = Iio (⟨r,hr⟩ : Fin N) := by
      ext i
      simp [Fin.lt_def]
    simpa [E] using (sum_boole (R := ℕ) (fun i : Fin N => i.val < r) (univ : Finset (Fin N)))
  rw [he]
  exact Fin.card_Iio _

theorem q79 {N : ℕ} (p : Equiv.Perm (Fin N)) (a : Fin N) (r : ℕ)
    (hr : r<N) :
    q73 p (q66 a r) + 2 * q74 p (q66 a r) = 2*r := by
  rw [q77, q78 _ _ hr]

theorem q80 {N l r : ℕ} (p : Equiv.Perm (Fin N)) (a : Fin N) (hr : r≤l)
    (span : ∀ i, l ≤ max i.val (p i).val-min i.val (p i).val ∧
      max i.val (p i).val-min i.val (p i).val ≤ N-l) :
    q74 p (q66 a r) = 0 := by
  unfold q74
  apply sum_eq_zero
  intro i _
  have h := q72 a i (p i) (span i).1 (span i).2
  by_cases hi : q66 a r i <;> by_cases hj : q66 a r (p i) <;>
    simp only [hi,hj,and_true,and_false,false_and,if_false,if_true]
  unfold q66 at hi hj
  omega


/-- Conjugation of the standard successor permutation by an order of visiting. -/
def q81 {N : ℕ} (o : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  o.symm.trans ((finRotate N).trans o)

theorem q82 {N : ℕ} (o : Equiv.Perm (Fin N)) (i : Fin N) :
    q81 o (o i) = o (finRotate N i) := by simp [q81]

theorem q83 {N : ℕ} (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by have := i.isLt; omega⟩
  have hi := i.isLt
  rw [coe_finRotate]
  by_cases h : i = Fin.last n
  · subst i; simp
  · have hm : i.val ≠ n := fun e => h (Fin.ext e)
    simp [h, show i.val+1 < n+1 by omega]

theorem q84 {N : ℕ} (o : Equiv.Perm (Fin N)) (hN : 2<N) (i : Fin N) :
    q81 o (q81 o i) ≠ i := by
  obtain ⟨t,rfl⟩ := o.surjective i
  rw [q82, q82]
  intro h
  have he := congrArg Fin.val (o.injective h)
  have hi := t.isLt
  rw [q83, q83] at he
  split at he <;> split at he <;> omega

/-- Two fully crossed cuts of a Hamiltonian tour are identical or complements. -/
theorem q85 {N : ℕ} (o : Equiv.Perm (Fin N)) (P Q : Fin N → Prop)
    (hP : ∀ i, P (q81 o i) ↔ ¬ P i)
    (hQ : ∀ i, Q (q81 o i) ↔ ¬ Q i) :
    (∀ i, P i ↔ Q i) ∨ ∀ i, P i ↔ ¬ Q i := by
  by_cases hN : N=0
  · subst N; exact Or.inl (fun i => i.elim0)
  have hNp : 0<N := Nat.pos_of_ne_zero hN
  let B : Fin N → Prop := fun t => (P (o t) ↔ Q (o t))
  have bt (i : Fin N) : B (finRotate N i) ↔ B i := by
    have pp := hP (o i)
    have qq := hQ (o i)
    rw [q82] at pp qq
    unfold B
    tauto
  have hb (t : ℕ) : ∀ (ht : t<N), B ⟨t,ht⟩ ↔ B ⟨0,hNp⟩ := by
    induction t with
    | zero => intro h; rfl
    | succ t ih =>
      intro ht
      let i : Fin N := ⟨t,by omega⟩
      have e : finRotate N i = ⟨t+1,ht⟩ := by
        apply Fin.ext
        rw [q83]
        simp [i,ht]
      exact (e ▸ bt i).trans (ih _)
  classical
  by_cases hh : B ⟨0,hNp⟩
  · left
    intro i
    obtain ⟨t,rfl⟩ := o.surjective i
    exact (hb t.val t.isLt).mpr hh
  · right
    intro i
    obtain ⟨t,rfl⟩ := o.surjective i
    have hh' : ¬ B t := fun h => hh ((hb t.val t.isLt).mp h)
    unfold B at hh'
    tauto

theorem q86 {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] : q73 p P=N ↔ ∀ i, P (p i) ↔ ¬ P i := by
  have E : (∑ i : Fin N, (1:ℕ)) = N := by simp
  unfold q73
  constructor
  · intro h
    have hw := sum_eq_sum_iff_of_le (s := (univ : Finset (Fin N)))
        (f := fun i => if P i ∧ ¬P (p i) ∨ ¬P i ∧ P (p i) then (1:ℕ) else 0)
        (g := fun _ => (1:ℕ)) (fun i _ => by split <;> omega)
    intro i
    have he := hw.mp (h.trans E.symm) i (mem_univ _)
    by_cases h₁ : P i <;> by_cases h₂ : P (p i) <;> simp_all
  · intro h
    apply Eq.trans _ E
    apply sum_congr rfl
    intro i _
    have hi := h i
    by_cases h₁ : P i <;> by_cases h₂ : P (p i) <;> simp_all

/-- The reflected traversal alternates halves while visiting every rank exactly once. -/
def q87 {k : ℕ} (t : Fin (2*k)) : Fin (2*k) :=
  ⟨(if t.val < k then t.val else 2*k-1-t.val) +
    (if t.val % 2 = 0 then 0 else k), by
      have ht := t.isLt
      split <;> split <;> omega⟩

theorem q88 {k : ℕ} : Function.Injective (@q87 k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [q87, Fin.val_mk] at he
  split at he <;> split at he <;> split at he <;> split at he <;> omega

noncomputable def q89 {k : ℕ} (a : Fin (2*k)) : Equiv.Perm (Fin (2*k)) :=
  (Equiv.ofBijective q87 (Finite.injective_iff_bijective.mp q88)).trans (finCycle a)

private theorem q90 {k : ℕ} (hK : 1<k) (t : Fin (2*k)) :
    (q87 t).val < k ↔ ¬ (q87 (finRotate _ t)).val < k := by
  have ht := t.isLt
  simp only [q87, Fin.val_mk, q83]
  split <;> split <;> split <;> split <;> split <;> omega

private theorem q91 {k : ℕ} (hK : 1<k) (t : Fin (2*k)) :
    k-1 ≤ max (q87 t).val (q87 (finRotate _ t)).val -
        min (q87 t).val (q87 (finRotate _ t)).val ∧
      max (q87 t).val (q87 (finRotate _ t)).val -
        min (q87 t).val (q87 (finRotate _ t)).val ≤ 2*k-(k-1) := by
  have ht := t.isLt
  simp only [q87, Fin.val_mk, q83]
  split <;> split <;> split <;> split <;> split <;> omega

theorem q92 {k : ℕ} (hK : 1<k) (a i : Fin (2*k)) :
    k-1 ≤ max i.val (q81 (q89 a) i).val -
      min i.val (q81 (q89 a) i).val ∧
    max i.val (q81 (q89 a) i).val -
      min i.val (q81 (q89 a) i).val ≤ 2*k-(k-1) := by
  obtain ⟨t,rfl⟩ := (q89 a).surjective i
  rw [q82]
  exact q71 a _ _ (q91 hK t).1 (q91 hK t).2

theorem q93 {k : ℕ} (hK : 1<k) (a : Fin (2*k)) :
    q73 (q81 (q89 a)) (q66 a k) = 2*k := by
  apply (q86 _ _).mpr
  intro i
  obtain ⟨t,rfl⟩ := (q89 a).surjective i
  rw [q82]
  change q66 a k (finCycle a (q87 (finRotate _ t))) ↔
      ¬q66 a k (finCycle a (q87 t))
  simp only [q66,q68]
  have h := q90 hK t
  tauto


private theorem q94 {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] (uniq : ∀ i j, (P i ∧ P (p i)) → (P j ∧ P (p j)) → i=j) :
    q74 p P ≤ 1 := by
  classical
  unfold q74
  by_cases h : ∃ i, P i ∧ P (p i)
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hn
      exact if_neg (fun hj => hn (uniq j i hj hi))
    · simp
  · rw [sum_eq_zero]
    · omega
    · exact fun i _ => if_neg (fun hi => h ⟨i,hi⟩)

theorem q95 {k : ℕ} (hK : 1<k) (a b : Fin (2*k)) :
    q74 (q81 (q89 a)) (q66 b k) ≤ 1 := by
  let p := q81 (q89 a)
  apply q94
  intro i j hi hj
  let r (u : Fin (2*k)) := q65 (2*k) b.val u.val
  have L (u : Fin (2*k)) :
      k-1 ≤ max (r u) (r (p u)) - min (r u) (r (p u)) :=
    q72 b u (p u) (q92 hK a u).1 (q92 hK a u).2
  have ep (u : Fin (2*k)) (h : q66 b k u ∧ q66 b k (p u)) :
      (r u=0 ∧ r (p u)=k-1) ∨ (r u=k-1 ∧ r (p u)=0) := by
    have h₁ : r u < k := h.1
    have h₂ : r (p u) < k := h.2
    have h₃ := L u
    omega
  have iq : Function.Injective r := by
    intro u v he
    have E : ((finCycle b).symm u).val = ((finCycle b).symm v).val := by
      simpa only [r, q69] using he
    exact (finCycle b).symm.injective (Fin.ext E)
  have hn := q84 (q89 a) (by omega)
  rcases ep i hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases ep j hj with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact iq (by omega)
  · have he₁ : p i=j := iq (by omega)
    have he₂ : p j=i := iq (by omega)
    exact (hn i (by change p (p i)=i; rw [he₁,he₂])).elim
  · have he₁ : p i=j := iq (by omega)
    have he₂ : p j=i := iq (by omega)
    exact (hn i (by change p (p i)=i; rw [he₁,he₂])).elim
  · exact iq (by omega)

theorem q96 {k : ℕ} (hK : 1<k) (o : Equiv.Perm (Fin (2*k))) :
    ∃ a : Fin (2*k), ∀ (b : Fin (2*k)) (r : ℕ), r≤k →
      q73 (q81 o) (q66 b r) ≤ q73 (q81 (q89 a)) (q66 b r) := by
  classical
  let H := q81 o
  have claim (a : Fin (2*k))
      (chosen : ∀ b, q73 H (q66 b k)=2*k →
        q73 (q81 (q89 a)) (q66 b k)=2*k) :
      ∀ (b : Fin (2*k)) (r : ℕ), r≤k →
      q73 H (q66 b r) ≤ q73 (q81 (q89 a)) (q66 b r) := by
    intro b r hr
    let C := q81 (q89 a)
    change q73 H (q66 b r) ≤ q73 C (q66 b r)
    have hHr := q79 H b r (by omega)
    have hCr := q79 C b r (by omega)
    by_cases hk : r=k
    · subst r
      by_cases hfull : q73 H (q66 b k)=2*k
      · rw [hfull, chosen b hfull]
      · have hinternal := q95 hK a b
        change q74 C (q66 b k) ≤ 1 at hinternal
        omega
    · have hz := q80 C b (by omega : r≤k-1) (q92 hK a)
      omega
  by_cases h : ∃ a, q73 H (q66 a k)=2*k
  · obtain ⟨a,ha⟩ := h
    refine ⟨a,claim a (fun b hb => ?_)⟩
    rcases q85 o (q66 b k) (q66 a k) ((q86 _ _).mp hb) ((q86 _ _).mp ha) with eq|opp
    · rw [q76 _ _ _ eq]; exact q93 hK a
    · rw [q76 _ _ _ opp, q75]; exact q93 hK a
  · exact ⟨⟨0,by omega⟩,claim _ (fun b hb => (h ⟨b,hb⟩).elim)⟩

def q97 {k : ℕ} (t : Fin (2*k+1)) : Fin (2*k+1) :=
  ⟨if t.val % 2 = 0 then (if t.val=0 then 0 else 2*k+1-t.val/2) else k-t.val/2, by
      have ht := t.isLt
      split <;> (try split) <;> omega⟩

theorem q98 {k : ℕ} : Function.Injective (@q97 k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [q97, Fin.val_mk] at he
  split at he <;> split at he <;> (try split at he) <;> (try split at he) <;> omega

noncomputable def q99 (k : ℕ) : Equiv.Perm (Fin (2*k+1)) :=
  Equiv.ofBijective q97 (Finite.injective_iff_bijective.mp q98)

theorem q100 {k : ℕ} (hk : 0<k) (t : Fin (2*k+1)) :
    q97 (finRotate _ t) = finCycle ⟨k,by omega⟩ (q97 t) := by
  have ht := t.isLt
  apply Fin.ext
  rw [q67]
  simp only [q97, Fin.val_mk, q83]
  split <;> split <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem q101 {k : ℕ} (hk : 0<k) (i : Fin (2*k+1)) :
    k ≤ max i.val (q81 (q99 k) i).val -
      min i.val (q81 (q99 k) i).val ∧
    max i.val (q81 (q99 k) i).val -
      min i.val (q81 (q99 k) i).val ≤ 2*k+1-k := by
  obtain ⟨t,rfl⟩ := (q99 k).surjective i
  rw [q82]
  change _ ≤ max (q97 t).val (q97 (finRotate _ t)).val -
    min (q97 t).val (q97 (finRotate _ t)).val ∧
      max (q97 t).val (q97 (finRotate _ t)).val -
      min (q97 t).val (q97 (finRotate _ t)).val ≤ 2*k+1-k
  rw [q100 hk t, q67]
  simp only [Fin.val_mk]
  have ht := (q97 t).isLt
  split <;> omega

theorem q102 {k : ℕ} (hk : 0<k) (H : Equiv.Perm (Fin (2*k+1)))
    (b : Fin (2*k+1)) (r : ℕ) (hr : r≤k) :
    q73 H (q66 b r) ≤ q73 (q81 (q99 k)) (q66 b r) := by
  have hh := q79 H b r (by omega)
  have hc := q79 (q81 (q99 k)) b r (by omega)
  rw [q80 _ b hr (q101 hk), mul_zero, add_zero] at hc
  omega

def q103 {N : ℕ} (p : Equiv.Perm (Fin N)) : q29 N :=
  fun i => (i.val,(p i).val)

theorem q104 {N : ℕ} (p : Equiv.Perm (Fin N)) (i j : ℕ) :
    q30 (q103 p) i j =
      (q73 p (fun u => min i j < u.val ∧ u.val ≤ max i j) : ℝ) := by
  unfold q30 q73
  push_cast
  simp only [q103,q21]

theorem q105 {N : ℕ} (l u : ℕ) (hl : l≤u) (hu : u<N) (x : Fin N) :
    q66 (finRotate N ⟨l,by omega⟩) (u-l) x ↔ (l<x.val ∧ x.val≤u) := by
  have hx := x.isLt
  unfold q66
  rw [q83]
  simp only [Fin.val_mk]
  unfold q65
  split <;> split <;> omega

theorem q106 {N k : ℕ} (hN : N=2*k ∨ N=2*k+1) (hp : 0<N)
    (H C : Equiv.Perm (Fin N))
    (dom : ∀ (b : Fin N) (r : ℕ), r≤k → q73 H (q66 b r) ≤ q73 C (q66 b r)) :
    ∀ i j, i<N → j<N → q30 (q103 H) i j ≤ q30 (q103 C) i j := by
  intro i j hi hj
  rw [q104,q104]
  norm_cast
  let l := min i j
  let u := max i j
  have hl : l≤u := by omega
  have hu : u<N := by omega
  have hr : u-l<N := by omega
  let b : Fin N := finRotate N ⟨l,by omega⟩
  have E (x : Fin N) : q66 b (u-l) x ↔ (l<x.val ∧ x.val≤u) := q105 l u hl hu x
  rw [← q76 H _ _ E, ← q76 C _ _ E]
  by_cases hs : u-l≤k
  · exact dom b _ hs
  · rw [← q75 H (q66 b (u-l)), ← q75 C (q66 b (u-l)),
        q76 H _ _ (q70 b (u-l) hr), q76 C _ _ (q70 b (u-l) hr)]
    exact dom _ _ (by omega)

theorem q107 {k : ℕ} (hk : 1<k) (o : Equiv.Perm (Fin (2*k))) :
    ∃ a : Fin (2*k), ∀ i j, i<2*k → j<2*k →
      q30 (q103 (q81 o)) i j ≤ q30 (q103 (q81 (q89 a))) i j := by
  obtain ⟨a,h⟩ := q96 hk o
  exact ⟨a,q106 (Or.inl rfl) (by omega) _ _ h⟩

theorem q108 {k : ℕ} (hk : 0<k) (H : Equiv.Perm (Fin (2*k+1))) :
    ∀ i j, i<2*k+1 → j<2*k+1 →
      q30 (q103 H) i j ≤ q30 (q103 (q81 (q99 k))) i j :=
  q106 (Or.inr rfl) (by omega) _ _ (q102 hk H)

end LongestCircleTour

/-! ## LadderSelection -/
namespace LongestCircleTour
/-- Relative to any split into two consecutive halves, every row of a
canonical circular ladder either has its opposite-index edge or has its
two adjacent-index edges wherever those indices exist; some row has the
opposite-index edge. These are enough to select a monotone neighbor. -/
theorem q109 {k : ℕ} (R : Fin (k+1) → Fin (k+1) → Prop)
    (pivot : ∃ s, R s s)
    (up : ∀ i j, j.val = i.val + 1 → ¬ R i i → R i j)
    (down : ∀ i j, i.val = j.val + 1 → ¬ R i i → R i j) :
    ∃ f : Fin (k+1) → Fin (k+1), Monotone f ∧ ∀ i, R i (f i) := by
  classical
  obtain ⟨s, hs⟩ := pivot
  let g (i : Fin (k+1)) : ℕ := if R i i then i.val else
    if i.val < s.val then i.val+1 else i.val-1
  have hbd (i : Fin (k+1)) : g i < k+1 := by
    have hi := i.isLt
    have hst := s.isLt
    dsimp only [g]; split <;> try omega
    split <;> omega
  let f (i : Fin (k+1)) : Fin (k+1) := ⟨g i,hbd i⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    have hi : i.val<j.val := hij
    change g i ≤ g j
    by_cases hist : i.val = s.val
    · have hh : i = s := Fin.ext hist
      subst i
      simp only [g, hs, if_true]
      split <;> (try split) <;> omega
    by_cases hjst : j.val = s.val
    · have hh : j = s := Fin.ext hjst
      subst j
      simp only [g, hs, if_true]
      split <;> omega
    dsimp only [g]
    split <;> split <;> (try split) <;> (try split) <;> omega
  · intro i
    by_cases h : R i i
    · have he : f i = i := Fin.ext (by simp [f,g,h])
      simpa [he] using h
    by_cases hlt : i.val < s.val
    · apply up i (f i) _ h
      simp only [f,g,if_neg h,if_pos hlt]
    · apply down i (f i) _ h
      have hne : i.val ≠ s.val := fun e => h (by simpa [Fin.ext e] using hs)
      have hg : (f i).val = i.val-1 := by simp only [f,g,if_neg h,if_neg hlt]
      omega

end LongestCircleTour

/-! ## CanonicalAdjacency -/
namespace LongestCircleTour

/-- The two halves starting at b. -/
def q110 {k : ℕ} (b : Fin (2*k)) (i : Fin k) : Fin (2*k) :=
  finCycle b ⟨i.val,by have := i.isLt; omega⟩
def q111 {k : ℕ} (b : Fin (2*k)) (i : Fin k) : Fin (2*k) :=
  finCycle b ⟨k+i.val,by have := i.isLt; omega⟩

theorem q112 {k : ℕ} (b : Fin (2*k)) : Function.Injective (q110 b) := by
  intro i j h
  have he : i.val=j.val := congrArg (fun x : Fin (2*k) => x.val) ((finCycle b).injective h)
  exact Fin.ext he

theorem q113 {k : ℕ} (b : Fin (2*k)) : Function.Injective (q111 b) := by
  intro i j h
  have e : k+i.val=k+j.val := congrArg Fin.val ((finCycle b).injective h)
  exact Fin.ext (by omega)

theorem q114 {k : ℕ} (b : Fin (2*k)) (i j : Fin k) : q110 b i ≠ q111 b j := by
  intro h
  have h' : i.val=k+j.val := congrArg Fin.val ((finCycle b).injective h)
  have := i.isLt
  omega

theorem q115 {k : ℕ} (b u : Fin (2*k)) :
    (∃ i, q110 b i=u) ∨ ∃ i, q111 b i=u := by
  obtain ⟨t,rfl⟩ := (finCycle b).surjective u
  have ht := t.isLt
  by_cases hi : t.val<k
  · exact Or.inl ⟨⟨t.val,hi⟩,by rfl⟩
  · right
    refine ⟨⟨t.val-k,by omega⟩,(finCycle b).congr_arg ?_⟩
    apply Fin.ext
    change k+(t.val-k)=t.val
    omega

private def q116 (k u : ℕ) : ℕ := if u<k then u else u-k
private def q117 (k t : ℕ) : ℕ := if t<k then t else 2*k-1-t

private theorem q118 {k : ℕ} (t : Fin (2*k)) :
    q116 k (q87 t).val = q117 k t.val := by
  have ht := t.isLt
  simp only [q116,q117,q87,Fin.val_mk]
  split <;> split <;> split <;> omega

private theorem q119 {k : ℕ} (t : Fin (2*k)) :
    (q87 t).val<k ↔ t.val % 2=0 := by
  have ht := t.isLt
  simp only [q87,Fin.val_mk]
  split <;> split <;> omega

private theorem q120 {k : ℕ} (u v : Fin (2*k))
    (lev : q116 k u.val=q116 k v.val) (side : u.val<k ↔ v.val<k) :
    u=v := by
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  unfold q116 at lev
  split at lev <;> split at lev <;> omega

private def q121 {k : ℕ} (u v : Fin (2*k)) : Prop :=
  ∃ t : Fin (2*k), (q87 t=u ∧ q87 (finRotate _ t)=v) ∨
                    (q87 t=v ∧ q87 (finRotate _ t)=u)

private theorem q122 {k : ℕ} {u v : Fin (2*k)} : q121 u v ↔ q121 v u := by
  unfold q121
  simp only [or_comm]

private theorem q123 {k : ℕ} (hk : 1<k) (u v : Fin (2*k))
    (sides : u.val<k ↔ ¬v.val<k) (inc : q116 k v.val=q116 k u.val+1) :
    q121 u v := by
  let l := q116 k u.val
  have lu : l < k := by
    have hu := u.isLt
    unfold l q116
    split <;> omega
  have lv : q116 k v.val < k := by
    have hv := v.isLt
    unfold q116
    split <;> omega
  have hl : l+1 < k := inc ▸ lv
  classical
  by_cases h : u.val<k ↔ l%2=0
  · let t : Fin (2*k) := ⟨l,by omega⟩
    have e : (finRotate _ t).val=l+1 := by
      rw [q83]
      change (if l+1<2*k then l+1 else 0)=l+1
      rw [if_pos (by omega)]
    refine ⟨t,Or.inl ⟨?_,?_⟩⟩
    · apply q120
      · simp [q118,q117,t,lu,l]
      · exact (q119 t).trans h.symm
    · apply q120
      · simp only [q118,q117,e,if_pos hl]
        exact inc.symm
      · rw [q119,e]
        omega
  · let t : Fin (2*k) := ⟨2*k-2-l,by omega⟩
    have e : (finRotate _ t).val=2*k-1-l := by
      rw [q83]
      simp only [t,Fin.val_mk]
      rw [if_pos (by omega)]
      omega
    refine ⟨t,Or.inr ⟨?_,?_⟩⟩
    · apply q120
      · rw [q118]
        change q117 k (2*k-2-l) = q116 k v.val
        unfold q117
        rw [if_neg (by omega)]
        omega
      · rw [q119]; change (2*k-2-l)%2=0 ↔ v.val<k; omega
    · apply q120
      · rw [q118,e]
        unfold q117
        rw [if_neg (by omega)]
        omega
      · rw [q119,e]; omega

private theorem q124 {k : ℕ} (hk : 1<k) (u v : Fin (2*k))
    (sides : u.val<k ↔ ¬v.val<k) (same : q116 k u.val=q116 k v.val)
    (atEnd : q116 k u.val=0 ∨ q116 k u.val=k-1) : q121 u v := by
  obtain ⟨t,ht₁,ht₂⟩ : ∃ t : Fin (2*k),
      q116 k (q87 t).val=q116 k u.val ∧
      q116 k (q87 (finRotate _ t)).val=q116 k u.val := by
    rcases atEnd with h0|hend
    · refine ⟨⟨2*k-1,by omega⟩, ?_, ?_⟩
      · rw [q118,h0]; simp only [Fin.val_mk]; unfold q117; split <;> omega
      · rw [q118,q83,h0]; simp only [Fin.val_mk]; unfold q117; split <;> split <;> omega
    · refine ⟨⟨k-1,by omega⟩, ?_, ?_⟩
      · rw [q118,hend]; simp only [Fin.val_mk]; unfold q117; split <;> omega
      · rw [q118,q83,hend]; simp only [Fin.val_mk]; unfold q117; split <;> split <;> omega
  have alternate : (q87 t).val<k ↔ ¬(q87 (finRotate _ t)).val<k := by
    rw [q119,q119,q83]
    have ht := t.isLt
    split <;> omega
  by_cases h : (q87 t).val<k ↔ u.val<k
  · exact ⟨t,Or.inl ⟨q120 _ _ ht₁ h,
      q120 _ _ (ht₂.trans same) (by tauto)⟩⟩
  · exact ⟨t,Or.inr ⟨q120 _ _ (ht₁.trans same) (by tauto),
      q120 _ _ ht₂ (by tauto)⟩⟩

private theorem q125 {k : ℕ} (a u v : Fin (2*k)) (h : q121 u v) :
    q81 (q89 a) (finCycle a u) = finCycle a v ∨
      q81 (q89 a) (finCycle a v) = finCycle a u := by
  obtain ⟨t,ht⟩ := h
  rcases ht with ⟨hu,hv⟩|⟨hu,hv⟩
  · have eu : (q89 a) t = finCycle a u := congrArg (finCycle a) hu
    have ev : (q89 a) (finRotate _ t) = finCycle a v := congrArg (finCycle a) hv
    exact Or.inl (by rw [← eu,q82,ev])
  · have eu : (q89 a) t = finCycle a v := congrArg (finCycle a) hu
    have ev : (q89 a) (finRotate _ t) = finCycle a u := congrArg (finCycle a) hv
    exact Or.inr (by rw [← eu,q82,ev])

private theorem q126 {N : ℕ} (a b x : Fin N) :
    finCycle a (finCycle ((finCycle a).symm b) x) = finCycle b x := by
  haveI := a.neZero
  have h : (finCycle a).symm b + a = b := (finCycle a).apply_symm_apply b
  change (x+(finCycle a).symm b)+a=x+b
  rw [add_assoc,h]

private theorem q127 {k : ℕ} (c : Fin (2*k)) (i : Fin k) :
    ((q110 c i).val < k ↔ ¬(q111 c i).val < k) ∧
      q116 k (q110 c i).val = q116 k (q111 c i).val := by
  have hc := c.isLt
  have hi := i.isLt
  unfold q110 q111
  rw [q67,q67]
  simp only [Fin.val_mk]
  unfold q116
  split <;> split <;> split <;> split <;> omega

private theorem q128 {k : ℕ} (c : Fin (2*k)) (i j : Fin k)
    (inc : j.val=i.val+1)
    (hend : q116 k (q110 c i).val ≠ k-1) :
    ((q110 c i).val < k ↔ (q110 c j).val < k) ∧
      q116 k (q110 c j).val = q116 k (q110 c i).val+1 := by
  have hc := c.isLt
  have hi := i.isLt
  have hj := j.isLt
  unfold q110 at *
  rw [q67] at hend
  rw [q67,q67]
  simp only [Fin.val_mk] at *
  unfold q116 at *
  split at hend <;> split at hend <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem q129 {k : ℕ} (c : Fin (2*k)) (i j : Fin k)
    (dec : i.val=j.val+1)
    (hzero : q116 k (q110 c i).val ≠ 0) :
    ((q110 c i).val < k ↔ (q110 c j).val < k) ∧
      q116 k (q110 c i).val = q116 k (q110 c j).val+1 := by
  have hc := c.isLt
  have hi := i.isLt
  have hj := j.isLt
  unfold q110 at *
  rw [q67] at hzero
  rw [q67,q67]
  simp only [Fin.val_mk] at *
  unfold q116 at *
  split at hzero <;> split at hzero <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

def q130 {k : ℕ} (a b : Fin (2*k)) (i j : Fin k) : Prop :=
  q81 (q89 a) (q110 b j) = q111 b i ∨
    q81 (q89 a) (q111 b i) = q110 b j

private theorem q131 {k : ℕ} (a b : Fin (2*k)) (i j : Fin k)
    (h : q121 (q110 ((finCycle a).symm b) j) (q111 ((finCycle a).symm b) i)) :
    q130 a b i j := by
  have he := q125 a _ _ h
  simpa only [q130,q110,q111,q126] using he

theorem q132 {k : ℕ} (hk : 1<k) (a b : Fin (2*k)) :
    (∃ s, q130 a b s s) ∧
    (∀ i j : Fin k, j.val=i.val+1 → ¬ q130 a b i i → q130 a b i j) ∧
    (∀ i j : Fin k, i.val=j.val+1 → ¬ q130 a b i i → q130 a b i j) := by
  let c := (finCycle a).symm b
  have hdiag (i : Fin k) (h : q116 k (q110 c i).val=0 ∨ q116 k (q110 c i).val=k-1) :
      q130 a b i i :=
    q131 a b i i (q124 hk _ _ (q127 c i).1 (q127 c i).2 h)
  refine ⟨?_,?_,?_⟩
  · let z : Fin (2*k) := ⟨0, by omega⟩
    have hz : q116 k z.val=0 := by simp [q116,z]
    rcases q115 c z with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨i,hdiag i (Or.inl (hi ▸ hz))⟩
    · have hi' := (q127 c i).2
      rw [hi,hz] at hi'
      exact ⟨i,hdiag i (Or.inl hi')⟩
  · intro i j hinc hnot
    have hi : q116 k (q110 c i).val≠k-1 := fun h => hnot (hdiag i (Or.inr h))
    have he := q128 c i j hinc hi
    have hs := (q127 c i).1
    have hl := (q127 c i).2
    apply q131
    apply q122.mpr
    apply q123 hk
    · tauto
    · rw [he.2,hl]
  · intro i j hdec hnot
    have hi : q116 k (q110 c i).val≠0 := fun h => hnot (hdiag i (Or.inl h))
    have he := q129 c i j hdec hi
    have hs := (q127 c i).1
    have hl := (q127 c i).2
    apply q131
    apply q123 hk
    · tauto
    · rw [← hl,he.2]

noncomputable def q133 {k : ℕ} (a b : Fin (2*k)) (i j : Fin k) : Fin (2*k) :=
  if q81 (q89 a) (q110 b j) = q111 b i then q110 b j else q111 b i

theorem q134 {k : ℕ} (a b : Fin (2*k)) (i j : Fin k) (h : q130 a b i j) :
    ((q133 a b i j) = q110 b j ∧
      q81 (q89 a) (q133 a b i j) = q111 b i) ∨
    ((q133 a b i j) = q111 b i ∧
      q81 (q89 a) (q133 a b i j) = q110 b j) := by
  unfold q133
  split
  · exact Or.inl ⟨rfl,‹_›⟩
  · exact Or.inr ⟨rfl,h.resolve_left ‹_›⟩

theorem q135 {k : ℕ} (a b : Fin (2*k)) (i j i' j' : Fin k)
    (h : q130 a b i j) (h' : q130 a b i' j')
    (e : q133 a b i j=q133 a b i' j') : i=i' := by
  rcases q134 a b i j h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
  rcases q134 a b i' j' h' with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact q113 b (h₂.symm.trans ((congrArg (q81 (q89 a)) e).trans h₄))
  · exact (q114 b j i' (h₁.symm.trans (e.trans h₃))).elim
  · exact (q114 b j' i (h₃.symm.trans (e.symm.trans h₁))).elim
  · exact q113 b (h₁.symm.trans (e.trans h₃))

end LongestCircleTour

/-! ## CanonicalConnect -/
namespace LongestCircleTour

theorem q136 {m : ℕ} (q : Equiv.Perm (Fin (m+1))) (i j : ℕ) :
    q30 (q53 q) i j = q30 (q103 (q81 q)) i j :=
  q57 q i j

theorem q137 {k : ℕ} (hk : 0<k) (θ : ℕ→ℝ)
    (mon : ∀ x y, x ≤ y → y ≤ 2*k+1 → θ x ≤ θ y)
    (period : θ (2*k+1)=θ 0+2*Real.pi)
    (q : Equiv.Perm (Fin (2*k+1)))
    (optimal : ∀ r : Equiv.Perm (Fin (2*k+1)), q58 θ (q53 r) ≤ q58 θ (q53 q)) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (2*k+1) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (2*k+1) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  apply q59 θ mon (by rw [period]; linarith) (by rw [period,q41]) q optimal
  intro σ
  refine ⟨q99 k, fun i j hi hj => ?_⟩
  rw [q136]
  exact q108 hk σ i j hi hj

private theorem q138 {k : ℕ} (s : Fin (2*k)) (j : Fin k) :
    q110 s j = q61 s j.val := by
  have := s.neZero
  apply Fin.ext
  simp only [q110,q61,finCycle_apply,Fin.val_add,Fin.val_mk, Nat.add_comm j.val s.val]

private theorem q139 {k : ℕ} (s : Fin (2*k)) (i : Fin k) :
    q111 s i = q61 s (k+i.val) := by
  have := s.neZero
  apply Fin.ext
  simp only [q111,q61,finCycle_apply,Fin.val_add,Fin.val_mk, Nat.add_comm (k+i.val) s.val]

theorem q140 {k : ℕ} (a s : Fin (2*(k+1))) (hk : 1<k+1) :
    ∃ f : Fin (k+1)→Fin (k+1), ∃ e : Fin (k+1)→Fin (2*(k+1)),
      Monotone f ∧ Function.Injective e ∧ ∀ i,
      (q53 (q89 a) (e i) =
        ((q61 s (f i).val).val,(q61 s (k+1+i.val)).val)) ∨
      (q53 (q89 a) (e i) =
        ((q61 s (k+1+i.val)).val,(q61 s (f i).val).val)) := by
  have hz := q132 hk a s
  obtain ⟨f,hf,hE⟩ := q109 (q130 a s) hz.1 hz.2.1 hz.2.2
  let r := q89 a
  let e (i : Fin (k+1)) := r.symm (q133 a s i (f i))
  refine ⟨f,e,hf, (fun {i j} hj => q135 a s i (f i) j (f j) (hE i) (hE j)
    (r.symm.injective hj)), ?_⟩
  intro i
  have h := q134 a s i (f i) (hE i)
  have he : r (e i)=q133 a s i (f i) := r.apply_symm_apply _
  have hs : q81 r (r (e i)) = r (finRotate _ (e i)) := q82 _ _
  rw [he,finRotate_apply] at hs
  have e₀ : r (e i+1)=q81 r (q133 a s i (f i)) := hs.symm
  change ((r (e i)).val,(r (e i+1)).val) = _ ∨ ((r (e i)).val,(r (e i+1)).val) = _
  rw [he,e₀]
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · left
    change q81 r (q133 a s i (f i)) = _ at hv
    rw [hv,hu,q138,q139]
  · right
    change q81 r (q133 a s i (f i)) = _ at hv
    rw [hv,hu,q138,q139]

theorem q141 {k : ℕ} (hk : 1<k+1) (θ : ℕ→ℝ)
    (mon : ∀ x y, x ≤ y → y ≤ 2*(k+1) → θ x ≤ θ y)
    (period : θ (2*(k+1))=θ 0+2*Real.pi)
    (q : Equiv.Perm (Fin (2*(k+1))))
    (optimal : ∀ r : Equiv.Perm (Fin (2*(k+1))), q58 θ (q53 r) ≤ q58 θ (q53 q)) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  obtain ⟨a,hDom⟩ := q107 hk q
  let r := q89 a
  apply q64 θ q r mon period (optimal r)
  · intro i j hi hj
    rw [q136,q136]
    exact hDom i j hi hj
  · intro e
    have hs := q92 hk a (r e)
    change _ ≤ max (r e).val (r (e+1)).val-min (r e).val (r (e+1)).val ∧
      _ ≤ _ - (max (r e).val (r (e+1)).val-min (r e).val (r (e+1)).val)
    have hn : q81 r (r e) = r (e+1) := (q82 r e).trans (by rw [finRotate_apply])
    rw [hn] at hs
    omega
  · intro s
    exact q140 a s hk

end LongestCircleTour

/-! ## SourceFinish -/
namespace LongestCircleTour

abbrev q142 {m : ℕ} (p : Fin (m+1) → ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ t : ℝ,
    (Finset.univ.filter (fun i => t ≤ ‖z-p i‖)).card ≤
      (Finset.univ.filter (fun i => t ≤ ‖p i-p (i+1)‖)).card

noncomputable def q143 {m : ℕ} (x : Fin (m+1) → ℂ) (π : Equiv.Perm (Fin (m+1))) : ℝ :=
  ∑ i, ‖x (π i)-x (π (i+1))‖

abbrev q144 (m : ℕ) : Prop :=
  ∀ (θ : ℕ → ℝ), (∀ x y, x ≤ y → y ≤ m+1 → θ x ≤ θ y) →
    θ (m+1) = θ 0+2*Real.pi → ∀ q : Equiv.Perm (Fin (m+1)),
    (∀ r : Equiv.Perm (Fin (m+1)), q58 θ (q53 r) ≤ q58 θ (q53 q)) →
    q142 (fun i => site θ (q i))

theorem q145 {m : ℕ} (h : m<2) (p : Fin (m+1) → ℂ) (unit : ∀ i, ‖p i‖=1) :
    q142 p := by
  refine ⟨p 0,unit _,fun t => Finset.card_le_card ?_⟩
  intro i hi
  have h₂ : i=0 ∨ i+1=0 := by
    rcases (by omega : m=0 ∨ m=1) with rfl|rfl
    · left; apply Fin.ext; have := i.isLt; simp at this; omega
    · fin_cases i <;> decide
  have hle : ‖p 0-p i‖ ≤ ‖p i-p (i+1)‖ := by
    rcases h₂ with rfl|hz
    · simp
    · rw [hz,norm_sub_rev (p i) (p 0)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hi).2).trans hle⟩

theorem q146
    (odd_case : ∀ k : ℕ, 0<k → q144 (2*k))
    (even_case : ∀ k : ℕ, 0<k → q144 (2*k+1)) : ∀ m, q144 m := by
  intro m
  by_cases hm : m<2
  · intro θ _ _ q _
    exact q145 hm _ (fun i => norm_point _)
  have he : (∃ k, m=2*k ∧ 0<k) ∨ (∃ k, m=2*k+1 ∧ 0<k) := by
    rcases Nat.mod_two_eq_zero_or_one m with h|h
    · exact Or.inl ⟨m/2,by omega,by omega⟩
    · exact Or.inr ⟨m/2,by omega,by omega⟩
  rcases he with ⟨k,rfl,hk⟩ | ⟨k,rfl,hk⟩
  · exact odd_case k hk
  · exact even_case k hk

/-- Transfer from sorted ranks, including arbitrary coincident inputs, to the
original labeled problem, with exactly its all-permutations maximality premise. -/
theorem q147 {m : ℕ} (rankedProof : q144 m) (p : Fin (m+1) → ℂ)
    (unit : ∀ i, ‖p i‖=1)
    (maxTour : ∀ π : Equiv.Perm (Fin (m+1)), q143 p π ≤ q143 p (Equiv.refl _)) :
    q142 p := by
  let T := q44 p unit
  let q := T.order.symm
  have vl (i : Fin (m+1)) : p i = site T.θ (q i) := by
    simpa [q,site] using T.value (q i)
  have hc (r : Equiv.Perm (Fin (m+1))) :
      q58 T.θ (q53 r)=q143 p (r.trans T.order) := by
    simp only [q58,q53,q34,q143,Equiv.trans_apply,T.value,id_eq]
  have hq : q143 p (Equiv.refl _) = q58 T.θ (q53 q) := by
    rw [hc]
    simp [q]
  have hs := rankedProof T.θ T.mono T.period q (fun r => (hc r).trans_le ((maxTour _).trans_eq hq))
  have fun_eq : (fun i => site T.θ (q i))=p := funext (fun i => (vl i).symm)
  rwa [fun_eq] at hs

end LongestCircleTour

/-! ## Result -/
namespace LongestCircleTour

/-- Sorted-star domination for an arbitrary longest closed labeled tour
on the complex unit circle. -/
theorem everyCircleTour (m : ℕ) (x : Fin (m+1) → ℂ) (hnorm : ∀ i, ‖x i‖=1)
    (hlong : ∀ π : Equiv.Perm (Fin (m+1)), q143 x π ≤ q143 x (Equiv.refl _)) :
    q142 x := by
  apply q147 _ x hnorm hlong
  apply q146 _ _ m
  · intro k hk θ mon period q opt
    exact q137 hk θ mon period q opt
  · intro k hk θ mon period q opt
    exact q141 (by omega : 1<k+1) θ mon period q opt

end LongestCircleTour

theorem OMA.solution : type_of% @OMA.S_mo_116970.main :=
  LongestCircleTour.everyCircleTour
