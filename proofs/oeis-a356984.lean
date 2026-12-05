import OMAStatements.S_oeis_a356984
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OEISA356984

open OMA.S_oeis_a356984
open scoped Classical

private noncomputable def param (n : ℕ) (k : Fin n) : ℝ :=
  ((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

private lemma param_pos (n : ℕ) (k : Fin n) : 0 < param n k := by
  unfold param; positivity

private lemma param_lt_one (n : ℕ) (k : Fin n) : param n k < 1 := by
  unfold param
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.succ_lt_succ k.2

private lemma param_strictMono (n : ℕ) : StrictMono (param n) := by
  intro j k hjk
  unfold param
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hjk) (by positivity)

/-! ### Affine homeomorphism from the equilateral triangle to the standard 2-simplex -/

private noncomputable def toSimp (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - p.2 / Real.sqrt 3, 2 * p.2 / Real.sqrt 3)

private noncomputable def fromSimp (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + q.2 / 2, q.2 * Real.sqrt 3 / 2)

private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

private lemma fromSimp_toSimp (p : ℝ × ℝ) : fromSimp (toSimp p) = p := by
  rcases p with ⟨x, y⟩
  have h3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  simp only [fromSimp, toSimp]
  ext
  · dsimp only; field_simp [h3]; ring
  · dsimp only; field_simp [h3]

private lemma toSimp_fromSimp (q : ℝ × ℝ) : toSimp (fromSimp q) = q := by
  rcases q with ⟨x, y⟩
  have h3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  simp only [fromSimp, toSimp]
  ext
  · dsimp only; field_simp [h3]; ring
  · dsimp only; field_simp [h3]

private lemma toSimp_injective : Function.Injective toSimp :=
  Function.LeftInverse.injective fromSimp_toSimp

private lemma toSimp_linear (u v : ℝ) (a b : ℝ × ℝ) :
    toSimp (u • a + v • b) = u • toSimp a + v • toSimp b := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
  ext <;> simp only [toSimp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

private lemma toSimp_mem_segment_iff (a b p : ℝ × ℝ) :
    toSimp p ∈ segment ℝ (toSimp a) (toSimp b) ↔ p ∈ segment ℝ a b := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, h⟩
    refine ⟨u, v, hu, hv, huv, toSimp_injective ?_⟩
    rw [toSimp_linear, h]
  · rintro ⟨u, v, hu, hv, huv, h⟩
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [← toSimp_linear, h]

private def simpCorner : Fin 3 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)

private lemma toSimp_corner (i : Fin 3) : toSimp (corner i) = simpCorner i := by
  have h3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  fin_cases i
  · simp [toSimp, corner, simpCorner]
  · simp [toSimp, corner, simpCorner]
  · simp only [toSimp, corner, simpCorner]
    ext
    · dsimp only; field_simp [h3]; ring
    · dsimp only; field_simp [h3]

private noncomputable def simpVert (n : ℕ) (k : Fin n) (i : Fin 3) : ℝ × ℝ :=
  (1 - param n k) • simpCorner i + param n k • simpCorner (i + 1)

private def simpEdge (n : ℕ) (k : Fin n) (i : Fin 3) : Set (ℝ × ℝ) :=
  segment ℝ (simpVert n k i) (simpVert n k (i + 1))

private lemma toSimp_innerVert (n : ℕ) (k : Fin n) (i : Fin 3) :
    toSimp (innerVert n k i) = simpVert n k i := by
  unfold innerVert simpVert param
  rw [toSimp_linear, toSimp_corner, toSimp_corner]

private lemma toSimp_mem_innerEdge_iff (n : ℕ) (k : Fin n) (i : Fin 3) (p : ℝ × ℝ) :
    toSimp p ∈ simpEdge n k i ↔ p ∈ innerEdge n k i := by
  unfold simpEdge innerEdge
  rw [← toSimp_innerVert n k i, ← toSimp_innerVert n k (i + 1)]
  exact toSimp_mem_segment_iff _ _ _

private def openSimp : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}

private lemma toSimp_mem_openSimp_iff (p : ℝ × ℝ) :
    toSimp p ∈ openSimp ↔ p ∈ openTri := by
  have h3 : 0 < Real.sqrt 3 := sqrt3_pos
  rcases p with ⟨x, y⟩
  simp only [openSimp, openTri, toSimp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3'⟩
    have hy : 0 < y := by
      have : 0 < 2 * y := (div_pos_iff_of_pos_right h3).1 h2
      linarith
    have hxy : y / Real.sqrt 3 < x := by linarith
    have hx1 : y < Real.sqrt 3 * x := by
      have := (div_lt_iff₀ h3).1 hxy
      linarith
    have hsum : x + y / Real.sqrt 3 < 1 := by
      have : 2 * y / Real.sqrt 3 = 2 * (y / Real.sqrt 3) := by ring
      linarith
    have hx2 : y < Real.sqrt 3 * (1 - x) := by
      have : y / Real.sqrt 3 < 1 - x := by linarith
      have := (div_lt_iff₀ h3).1 this
      linarith
    exact ⟨hy, hx1, hx2⟩
  · rintro ⟨hy, hx1, hx2⟩
    have h1 : y / Real.sqrt 3 < x := (div_lt_iff₀ h3).2 (by linarith)
    have h2 : y / Real.sqrt 3 < 1 - x := (div_lt_iff₀ h3).2 (by linarith)
    refine ⟨by linarith, div_pos (by linarith) h3, ?_⟩
    have : x - y / Real.sqrt 3 + 2 * y / Real.sqrt 3 = x + y / Real.sqrt 3 := by ring
    linarith

private lemma openSimp_isOpen : IsOpen openSimp := by
  have h1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {q : ℝ × ℝ | q.1 + q.2 < 1} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

private lemma convex_pos_comb {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have : b = 1 := by linarith
    rw [this]; linarith
  · have h1 : 0 < a * x := mul_pos ha' hx
    have h2 : 0 ≤ b * y := mul_nonneg hb hy.le
    linarith

private lemma openSimp_convex : Convex ℝ openSimp := by
  intro p hp q hq a b ha hb hab
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  rcases hp with ⟨hp1, hp2, hp3⟩; rcases hq with ⟨hq1, hq2, hq3⟩
  simp only [openSimp, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨convex_pos_comb ha hb hab hp1 hq1, convex_pos_comb ha hb hab hp2 hq2, ?_⟩
  have := convex_pos_comb ha hb hab (show 0 < 1 - (px + py) by linarith)
    (show 0 < 1 - (qx + qy) by linarith)
  nlinarith

/-! ### 120-degree cyclic symmetry in simplex coordinates -/

private def rot3 (q : ℝ × ℝ) : ℝ × ℝ := (1 - q.1 - q.2, q.1)
private def rot3Inv (q : ℝ × ℝ) : ℝ × ℝ := (q.2, 1 - q.1 - q.2)

private lemma rot3_rot3Inv (q : ℝ × ℝ) : rot3 (rot3Inv q) = q := by
  rcases q with ⟨x, y⟩; simp only [rot3, rot3Inv]
  ext
  · dsimp only; ring
  · rfl

private lemma rot3Inv_rot3 (q : ℝ × ℝ) : rot3Inv (rot3 q) = q := by
  rcases q with ⟨x, y⟩; simp only [rot3, rot3Inv]
  ext
  · rfl
  · dsimp only; ring

private lemma rot3_injective : Function.Injective rot3 :=
  Function.LeftInverse.injective rot3Inv_rot3

private lemma rot3_iter_rot3Inv_iter (m : ℕ) (q : ℝ × ℝ) :
    rot3^[m] (rot3Inv^[m] q) = q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, rot3_rot3Inv]

private lemma rot3_mem_segment_iff (a b q : ℝ × ℝ) :
    rot3 q ∈ segment ℝ (rot3 a) (rot3 b) ↔ q ∈ segment ℝ a b := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, h⟩
    refine ⟨u, v, hu, hv, huv, ?_⟩
    apply rot3_injective
    rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩; rcases q with ⟨qx, qy⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [rot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2
    ext <;> simp only [rot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      linarith
  · rintro ⟨u, v, hu, hv, huv, h⟩
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩; rcases q with ⟨qx, qy⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2
    ext <;> simp only [rot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      linarith

private lemma simpVert_zero (n : ℕ) (k : Fin n) : simpVert n k 0 = (param n k, 0) := by
  unfold simpVert
  rw [show (0 : Fin 3) + 1 = 1 by decide]
  simp only [simpCorner]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

private lemma simpVert_one (n : ℕ) (k : Fin n) : simpVert n k 1 = (1 - param n k, param n k) := by
  unfold simpVert
  rw [show (1 : Fin 3) + 1 = 2 by decide]
  simp only [simpCorner]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

private lemma simpVert_two (n : ℕ) (k : Fin n) : simpVert n k 2 = (0, 1 - param n k) := by
  unfold simpVert
  rw [show (2 : Fin 3) + 1 = 0 by decide]
  simp only [simpCorner]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

private lemma rot3_simpVert (n : ℕ) (k : Fin n) (i : Fin 3) :
    rot3 (simpVert n k i) = simpVert n k (i + 1) := by
  fin_cases i
  · change rot3 (simpVert n k 0) = simpVert n k 1
    rw [simpVert_zero, simpVert_one]
    ext
    · dsimp only [rot3]; ring
    · rfl
  · change rot3 (simpVert n k 1) = simpVert n k 2
    rw [simpVert_one, simpVert_two]
    ext
    · dsimp only [rot3]; ring
    · rfl
  · change rot3 (simpVert n k 2) = simpVert n k 0
    rw [simpVert_two, simpVert_zero]
    ext
    · dsimp only [rot3]; ring
    · rfl

private lemma rot3_mem_simpEdge_iff (n : ℕ) (k : Fin n) (i : Fin 3) (q : ℝ × ℝ) :
    rot3 q ∈ simpEdge n k (i + 1) ↔ q ∈ simpEdge n k i := by
  unfold simpEdge
  conv_lhs => rw [← rot3_simpVert n k i, ← rot3_simpVert n k (i + 1)]
  exact rot3_mem_segment_iff _ _ _

private lemma rot3Inv_mem_simpEdge_iff (n : ℕ) (k : Fin n) (i : Fin 3) (q : ℝ × ℝ) :
    rot3Inv q ∈ simpEdge n k (i - 1) ↔ q ∈ simpEdge n k i := by
  have h := rot3_mem_simpEdge_iff n k (i - 1) (rot3Inv q)
  rw [rot3_rot3Inv, sub_add_cancel] at h
  exact h.symm

private lemma fin3_ofNat_val (i : Fin 3) : Fin.ofNat 3 i.1 = i :=
  Fin.ext (Nat.mod_eq_of_lt i.2)

private lemma rot3Inv_iter_mem_simpEdge_iff (n : ℕ) (k : Fin n) (i : Fin 3) (r : ℕ) (q : ℝ × ℝ) :
    rot3Inv^[r] q ∈ simpEdge n k (i - Fin.ofNat 3 r) ↔ q ∈ simpEdge n k i := by
  induction r generalizing i q with
  | zero =>
    have h0 : Fin.ofNat 3 0 = 0 := rfl
    rw [h0, sub_zero, Function.iterate_zero_apply]
  | succ r ih =>
    have hsucc : i - Fin.ofNat 3 (r + 1) = (i - 1) - Fin.ofNat 3 r := by
      have : Fin.ofNat 3 (r + 1) = Fin.ofNat 3 r + 1 := by
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
      rw [this, sub_add_eq_sub_sub, sub_right_comm]
    rw [Function.iterate_succ_apply, hsucc, ih (i - 1) (rot3Inv q), rot3Inv_mem_simpEdge_iff]

private lemma rot3_iter_mem_simpEdge_iff (n : ℕ) (k : Fin n) (i : Fin 3) (r : ℕ) (q : ℝ × ℝ) :
    rot3^[r] q ∈ simpEdge n k (i + Fin.ofNat 3 r) ↔ q ∈ simpEdge n k i := by
  induction r generalizing i q with
  | zero =>
    have h0 : Fin.ofNat 3 0 = 0 := rfl
    rw [h0, add_zero, Function.iterate_zero_apply]
  | succ r ih =>
    have hsucc : i + Fin.ofNat 3 (r + 1) = (i + 1) + Fin.ofNat 3 r := by
      have : Fin.ofNat 3 (r + 1) = 1 + Fin.ofNat 3 r := by
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add, add_comm]
      rw [this, ← add_assoc]
    rw [Function.iterate_succ_apply, hsucc, ih (i + 1) (rot3 q), rot3_mem_simpEdge_iff]

private lemma rot3_mem_openSimp_iff (q : ℝ × ℝ) : rot3 q ∈ openSimp ↔ q ∈ openSimp := by
  rcases q with ⟨x, y⟩
  simp only [openSimp, rot3, Set.mem_ofPred_eq]
  constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma rot3Inv_mem_openSimp_iff (q : ℝ × ℝ) : rot3Inv q ∈ openSimp ↔ q ∈ openSimp := by
  have h := rot3_mem_openSimp_iff (rot3Inv q)
  rw [rot3_rot3Inv] at h
  exact h.symm

private lemma rot3Inv_iter_mem_openSimp_iff (r : ℕ) (q : ℝ × ℝ) :
    rot3Inv^[r] q ∈ openSimp ↔ q ∈ openSimp := by
  induction r generalizing q with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply, ih, rot3Inv_mem_openSimp_iff]

private lemma rot3_iter_mem_openSimp_iff (r : ℕ) (q : ℝ × ℝ) :
    rot3^[r] q ∈ openSimp ↔ q ∈ openSimp := by
  induction r generalizing q with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply, ih, rot3_mem_openSimp_iff]

/-! ### Edge equations and pairwise intersections in the open simplex -/

private lemma mem_simpEdge_zero_iff (n : ℕ) (k : Fin n) (q : ℝ × ℝ) :
    q ∈ simpEdge n k 0 ↔
      0 ≤ q.2 ∧ q.2 ≤ param n k ∧ param n k * q.1 + (2 * param n k - 1) * q.2 = param n k ^ 2 := by
  have ht0 := param_pos n k
  unfold simpEdge
  rw [show (0 : Fin 3) + 1 = 1 by decide, simpVert_zero, simpVert_one, segment_eq_image]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [← h1, ← h2]; ring
  · rintro ⟨hz0, hzt, heq⟩
    refine ⟨q.2 / param n k, ⟨div_nonneg hz0 ht0.le, (div_le_one ht0).2 hzt⟩, ?_⟩
    rcases q with ⟨y, z⟩
    simp only at hz0 hzt heq
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      field_simp [ht0.ne']; linarith
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp [ht0.ne']; ring

private lemma mem_simpEdge_zero_openSimp_iff (n : ℕ) (k : Fin n) (q : ℝ × ℝ) (hq : q ∈ openSimp) :
    q ∈ simpEdge n k 0 ↔ param n k * q.1 + (2 * param n k - 1) * q.2 = param n k ^ 2 := by
  rw [mem_simpEdge_zero_iff]
  have ht0 := param_pos n k
  have ht1 := param_lt_one n k
  constructor
  · exact fun h => h.2.2
  · intro heq
    refine ⟨hq.2.1.le, ?_, heq⟩
    have h1 : (1 - param n k) * q.2 + param n k * (1 - q.1 - q.2) = param n k * (1 - param n k) := by
      linarith
    have hpos : 0 < param n k * (1 - q.1 - q.2) := mul_pos ht0 (by linarith [hq.2.2])
    have hlt : (1 - param n k) * q.2 < (1 - param n k) * param n k := by linarith
    have : q.2 < param n k := by nlinarith
    exact this.le

private lemma simpEdge_same_k_disjoint_openSimp (n : ℕ) (k : Fin n) (i j : Fin 3) (hij : i ≠ j)
    (q : ℝ × ℝ) (hq : q ∈ openSimp) (hi : q ∈ simpEdge n k i) (hj : q ∈ simpEdge n k j) : False := by
  have hi0 : rot3Inv^[i.1] q ∈ simpEdge n k 0 := by
    have := (rot3Inv_iter_mem_simpEdge_iff n k i i.1 q).2 hi
    rwa [fin3_ofNat_val, sub_self] at this
  have hj' : rot3Inv^[i.1] q ∈ simpEdge n k (j - i) := by
    have := (rot3Inv_iter_mem_simpEdge_iff n k j i.1 q).2 hj
    rwa [fin3_ofNat_val] at this
  have hop : rot3Inv^[i.1] q ∈ openSimp := (rot3Inv_iter_mem_openSimp_iff i.1 q).2 hq
  set p := rot3Inv^[i.1] q
  have hd0 : j - i ≠ 0 := fun h => hij (sub_eq_zero.1 h).symm
  generalize hd : j - i = d at hj' hd0
  have hp0 := (mem_simpEdge_zero_openSimp_iff n k p hop).1 hi0
  set s := param n k
  have hpoly : 0 < 1 - 3 * s + 3 * s ^ 2 := by
    have : 1 - 3 * s + 3 * s ^ 2 = 3 * (s - 1 / 2) ^ 2 + 1 / 4 := by ring
    linarith [sq_nonneg (s - 1 / 2)]
  fin_cases d
  · exact hd0 rfl
  · have h1 : rot3Inv p ∈ simpEdge n k 0 := (rot3Inv_mem_simpEdge_iff n k 1 p).2 hj'
    have hr := (mem_simpEdge_zero_openSimp_iff n k _ ((rot3Inv_mem_openSimp_iff p).2 hop)).1 h1
    simp only [rot3Inv] at hr
    change s * p.2 + (2 * s - 1) * (1 - p.1 - p.2) = s ^ 2 at hr
    have hcomb : -(1 - 3 * s + 3 * s ^ 2) * (1 - p.1 - p.2) =
        s * (s * p.1 + (2 * s - 1) * p.2 - s ^ 2) +
        (1 - s) * (s * p.2 + (2 * s - 1) * (1 - p.1 - p.2) - s ^ 2) := by ring
    simp only [hp0, hr, sub_self, mul_zero, add_zero] at hcomb
    have hpos : 0 < (1 - 3 * s + 3 * s ^ 2) * (1 - p.1 - p.2) :=
      mul_pos hpoly (by linarith [hop.2.2])
    linarith
  · have h1 : rot3 p ∈ simpEdge n k 0 := by
      have := (rot3Inv_iter_mem_simpEdge_iff n k 2 2 p).2 hj'
      have h2 : (2 : Fin 3) - Fin.ofNat 3 2 = 0 := by decide
      rw [h2] at this
      have hrot : rot3Inv^[2] p = rot3 p := by
        rcases p with ⟨x, y⟩
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, rot3Inv, rot3]
        ext
        · rfl
        · dsimp only; ring
      rwa [hrot] at this
    have hr := (mem_simpEdge_zero_openSimp_iff n k _ ((rot3_mem_openSimp_iff p).2 hop)).1 h1
    simp only [rot3] at hr
    change s * (1 - p.1 - p.2) + (2 * s - 1) * p.1 = s ^ 2 at hr
    have hcomb : -(1 - 3 * s + 3 * s ^ 2) * p.2 =
        (1 - s) * (s * p.1 + (2 * s - 1) * p.2 - s ^ 2) +
        s * (s * (1 - p.1 - p.2) + (2 * s - 1) * p.1 - s ^ 2) := by ring
    simp only [hp0, hr, sub_self, mul_zero, add_zero] at hcomb
    have hpos : 0 < (1 - 3 * s + 3 * s ^ 2) * p.2 := mul_pos hpoly hop.2.1
    linarith

private lemma aux_pos_D {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < 1) :
    0 < 1 - 2 * s - t + 3 * s * t := by
  by_cases h3t : 2 ≤ 3 * t
  · nlinarith
  · have : 1 - 2 * s - t + 3 * s * t > 1 - 3 * t + 3 * t ^ 2 := by nlinarith
    have hq : 1 - 3 * t + 3 * t ^ 2 = 3 * (t - 1 / 2) ^ 2 + 1 / 4 := by ring
    linarith [sq_nonneg (t - 1 / 2)]

private lemma aux_pos_y {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (1 - s) ^ 2 - t * (1 - 2 * s) := by
  by_cases h2s : 1 ≤ 2 * s
  · have h1 : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ -t * (1 - 2 * s) := by nlinarith
    have h3 : 0 < (1 - s) ^ 2 ∨ 0 < -t * (1 - 2 * s) := by
      by_cases hs1 : s = 1
      · right; subst hs1; nlinarith
      · left; exact sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hs1))
    rcases h3 with h3 | h3 <;> linarith
  · have : (1 - s) ^ 2 - t * (1 - 2 * s) > s ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hs0]

private lemma aux_pos_x {s t : ℝ} (hs0 : 0 < s) (hst : s < t) :
    0 < (1 - t) ^ 2 + s * (2 * t - 1) := by
  by_cases h2t : 1 ≤ 2 * t
  · have h1 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ s * (2 * t - 1) := by nlinarith
    have h3 : 0 < (1 - t) ^ 2 ∨ 0 < s * (2 * t - 1) := by
      by_cases ht1 : t = 1
      · right; subst ht1; nlinarith
      · left; exact sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm ht1))
    rcases h3 with h3 | h3 <;> linarith
  · have : (1 - t) ^ 2 + s * (2 * t - 1) > 1 - 3 * t + 3 * t ^ 2 := by nlinarith
    have hq : 1 - 3 * t + 3 * t ^ 2 = 3 * (t - 1 / 2) ^ 2 + 1 / 4 := by ring
    linarith [sq_nonneg (t - 1 / 2)]

private noncomputable def pt00 (n : ℕ) (k₁ k₂ : Fin n) : ℝ × ℝ :=
  let s := param n k₁
  let t := param n k₂
  (s + t - 2 * s * t, s * t)

private noncomputable def pt02 (n : ℕ) (k₁ k₂ : Fin n) : ℝ × ℝ :=
  let s := param n k₁
  let t := param n k₂
  let d := 1 - 2 * s - t + 3 * s * t
  (t * ((1 - s) ^ 2 - t * (1 - 2 * s)) / d, s * (1 - t) * (t - s) / d)

private lemma pt00_mem_openSimp (n : ℕ) (k₁ k₂ : Fin n) : pt00 n k₁ k₂ ∈ openSimp := by
  have hs0 := param_pos n k₁; have hs1 := param_lt_one n k₁
  have ht0 := param_pos n k₂; have ht1 := param_lt_one n k₂
  simp only [pt00, openSimp, Set.mem_ofPred_eq]
  refine ⟨by nlinarith, by positivity, ?_⟩
  have : 1 - (param n k₁ + param n k₂ - 2 * param n k₁ * param n k₂ + param n k₁ * param n k₂) =
      (1 - param n k₁) * (1 - param n k₂) := by ring
  nlinarith

private lemma pt00_mem_edges (n : ℕ) (k₁ k₂ : Fin n) :
    pt00 n k₁ k₂ ∈ simpEdge n k₁ 0 ∧ pt00 n k₁ k₂ ∈ simpEdge n k₂ 0 := by
  have hop := pt00_mem_openSimp n k₁ k₂
  constructor
  · rw [mem_simpEdge_zero_openSimp_iff n k₁ _ hop]; simp only [pt00]; ring
  · rw [mem_simpEdge_zero_openSimp_iff n k₂ _ hop]; simp only [pt00]; ring

private lemma pt00_unique (n : ℕ) (k₁ k₂ : Fin n) (h : k₁ < k₂) (q : ℝ × ℝ)
    (hq : q ∈ openSimp) (h1 : q ∈ simpEdge n k₁ 0) (h2 : q ∈ simpEdge n k₂ 0) :
    q = pt00 n k₁ k₂ := by
  have hst : param n k₁ < param n k₂ := param_strictMono n h
  have e1 := (mem_simpEdge_zero_openSimp_iff n k₁ q hq).1 h1
  have e2 := (mem_simpEdge_zero_openSimp_iff n k₂ q hq).1 h2
  set s := param n k₁; set t := param n k₂
  rcases q with ⟨y, z⟩
  simp only [pt00] at e1 e2 ⊢
  ext
  · dsimp only
    have hy : (t - s) * (y - (s + t - 2 * s * t)) =
        (2 * t - 1) * (s * y + (2 * s - 1) * z - s ^ 2) -
        (2 * s - 1) * (t * y + (2 * t - 1) * z - t ^ 2) := by ring
    rw [e1, e2, sub_self, sub_self, mul_zero, mul_zero, sub_self] at hy
    rcases mul_eq_zero.1 hy with h0 | h0 <;> linarith
  · dsimp only
    have hz : (t - s) * (z - s * t) =
        s * (t * y + (2 * t - 1) * z - t ^ 2) -
        t * (s * y + (2 * s - 1) * z - s ^ 2) := by ring
    rw [e1, e2, sub_self, sub_self, mul_zero, mul_zero, sub_self] at hz
    rcases mul_eq_zero.1 hz with h0 | h0 <;> linarith

private lemma pt02_mem_openSimp (n : ℕ) (k₁ k₂ : Fin n) (h : k₁ < k₂) :
    pt02 n k₁ k₂ ∈ openSimp := by
  have hs0 := param_pos n k₁; have hs1 := param_lt_one n k₁
  have ht0 := param_pos n k₂; have ht1 := param_lt_one n k₂
  have hst : param n k₁ < param n k₂ := param_strictMono n h
  set s := param n k₁; set t := param n k₂
  set d := 1 - 2 * s - t + 3 * s * t
  have hd : 0 < d := aux_pos_D hs0 hst ht1
  have hynum : 0 < (1 - s) ^ 2 - t * (1 - 2 * s) := aux_pos_y hs0 ht0 ht1
  have hxnum : 0 < (1 - t) ^ 2 + s * (2 * t - 1) := aux_pos_x hs0 hst
  have h1s : 0 < 1 - s := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hts : 0 < t - s := by linarith
  simp only [pt02, openSimp, Set.mem_ofPred_eq]
  change 0 < t * ((1 - s) ^ 2 - t * (1 - 2 * s)) / d ∧
    0 < s * (1 - t) * (t - s) / d ∧
    t * ((1 - s) ^ 2 - t * (1 - 2 * s)) / d + s * (1 - t) * (t - s) / d < 1
  refine ⟨div_pos (by positivity) hd, div_pos (by positivity) hd, ?_⟩
  rw [← add_div, div_lt_one hd]
  have hdiff : d - (t * ((1 - s) ^ 2 - t * (1 - 2 * s)) + s * (1 - t) * (t - s)) =
      (1 - s) * ((1 - t) ^ 2 + s * (2 * t - 1)) := by dsimp only [d]; ring
  have hpos : 0 < (1 - s) * ((1 - t) ^ 2 + s * (2 * t - 1)) := by positivity
  linarith

private lemma mem_simpEdge_two_openSimp_iff (n : ℕ) (k : Fin n) (q : ℝ × ℝ) (hq : q ∈ openSimp) :
    q ∈ simpEdge n k 2 ↔ (1 - param n k) * q.1 + param n k * q.2 = param n k * (1 - param n k) := by
  have h1 : q ∈ simpEdge n k 2 ↔ rot3 q ∈ simpEdge n k 0 := by
    have := rot3_mem_simpEdge_iff n k 2 q
    have h2 : (2 : Fin 3) + 1 = 0 := by decide
    rw [h2] at this
    exact this.symm
  rw [h1, mem_simpEdge_zero_openSimp_iff n k _ ((rot3_mem_openSimp_iff q).2 hq)]
  simp only [rot3]
  constructor <;> intro h <;> linarith

private lemma pt02_mem_edges (n : ℕ) (k₁ k₂ : Fin n) (h : k₁ < k₂) :
    pt02 n k₁ k₂ ∈ simpEdge n k₁ 0 ∧ pt02 n k₁ k₂ ∈ simpEdge n k₂ 2 := by
  have hop := pt02_mem_openSimp n k₁ k₂ h
  have hs0 := param_pos n k₁; have ht1 := param_lt_one n k₂
  have hst : param n k₁ < param n k₂ := param_strictMono n h
  set s := param n k₁; set t := param n k₂
  set d := 1 - 2 * s - t + 3 * s * t
  have hd : d ≠ 0 := (aux_pos_D hs0 hst ht1).ne'
  constructor
  · rw [mem_simpEdge_zero_openSimp_iff n k₁ _ hop]
    simp only [pt02]
    change s * (t * ((1 - s) ^ 2 - t * (1 - 2 * s)) / d) +
      (2 * s - 1) * (s * (1 - t) * (t - s) / d) = s ^ 2
    field_simp [hd]; dsimp only [d]; ring
  · rw [mem_simpEdge_two_openSimp_iff n k₂ _ hop]
    simp only [pt02]
    change (1 - t) * (t * ((1 - s) ^ 2 - t * (1 - 2 * s)) / d) +
      t * (s * (1 - t) * (t - s) / d) = t * (1 - t)
    field_simp [hd]; dsimp only [d]; ring

private lemma pt02_unique (n : ℕ) (k₁ k₂ : Fin n) (h : k₁ < k₂) (q : ℝ × ℝ)
    (hq : q ∈ openSimp) (h1 : q ∈ simpEdge n k₁ 0) (h2 : q ∈ simpEdge n k₂ 2) :
    q = pt02 n k₁ k₂ := by
  have hs0 := param_pos n k₁; have ht1 := param_lt_one n k₂
  have hst : param n k₁ < param n k₂ := param_strictMono n h
  have e1 := (mem_simpEdge_zero_openSimp_iff n k₁ q hq).1 h1
  have e2 := (mem_simpEdge_two_openSimp_iff n k₂ q hq).1 h2
  set s := param n k₁; set t := param n k₂
  set d := 1 - 2 * s - t + 3 * s * t
  have hd : 0 < d := aux_pos_D hs0 hst ht1
  rcases q with ⟨y, z⟩
  simp only [pt02] at e1 e2 ⊢
  ext
  · dsimp only
    change y = t * ((1 - s) ^ 2 - t * (1 - 2 * s)) / d
    rw [eq_div_iff hd.ne']
    have hy : y * d - t * ((1 - s) ^ 2 - t * (1 - 2 * s)) =
        t * (s * y + (2 * s - 1) * z - s ^ 2) -
        (2 * s - 1) * ((1 - t) * y + t * z - t * (1 - t)) := by
      dsimp only [d]; ring
    rw [e1, e2, sub_self, sub_self, mul_zero, mul_zero, sub_self] at hy
    linarith
  · dsimp only
    change z = s * (1 - t) * (t - s) / d
    rw [eq_div_iff hd.ne']
    have hz : z * d - s * (1 - t) * (t - s) =
        -(1 - t) * (s * y + (2 * s - 1) * z - s ^ 2) +
        s * ((1 - t) * y + t * z - t * (1 - t)) := by
      dsimp only [d]; ring
    rw [e1, e2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at hz
    linarith

private lemma no_inter_01 (n : ℕ) (k₁ k₂ : Fin n) (h : k₁ < k₂) (q : ℝ × ℝ)
    (hq : q ∈ openSimp) (h1 : q ∈ simpEdge n k₁ 0) (h2 : q ∈ simpEdge n k₂ 1) : False := by
  have hs0 := param_pos n k₁; have hs1 := param_lt_one n k₁
  have ht0 := param_pos n k₂; have ht1 := param_lt_one n k₂
  have hst : param n k₁ < param n k₂ := param_strictMono n h
  have e1 := (mem_simpEdge_zero_openSimp_iff n k₁ q hq).1 h1
  unfold simpEdge at h2
  rw [show (1 : Fin 3) + 1 = 2 by decide, simpVert_one, simpVert_two] at h2
  rcases h2 with ⟨u, v, hu, hv, huv, hq_eq⟩
  set s := param n k₁; set t := param n k₂
  have hv1 : s * (1 - t) + (2 * s - 1) * t - s ^ 2 < 0 := by
    have : s * (1 - t) + (2 * s - 1) * t - s ^ 2 = -(1 - s) * (t - s) := by ring
    nlinarith
  have hv2 : s * 0 + (2 * s - 1) * (1 - t) - s ^ 2 < 0 := by
    have : s * 0 + (2 * s - 1) * (1 - t) - s ^ 2 = -((1 - s) ^ 2 - t * (1 - 2 * s)) := by ring
    linarith [aux_pos_y hs0 ht0 ht1]
  have hq1 := congrArg Prod.fst hq_eq
  have hq2 := congrArg Prod.snd hq_eq
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hq1 hq2
  have hcomb : s * q.1 + (2 * s - 1) * q.2 - s ^ 2 =
      u * (s * (1 - t) + (2 * s - 1) * t - s ^ 2) +
      v * (s * 0 + (2 * s - 1) * (1 - t) - s ^ 2) := by
    rw [← hq1, ← hq2]
    have hc : (u + v) * s ^ 2 = s ^ 2 := by rw [huv, one_mul]
    linarith
  have hneg : 0 < u * (-(s * (1 - t) + (2 * s - 1) * t - s ^ 2)) +
      v * (-(s * 0 + (2 * s - 1) * (1 - t) - s ^ 2)) :=
    convex_pos_comb hu hv huv (by linarith) (by linarith)
  linarith

private abbrev InterIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2} × Fin 3 × Bool

private def interEdge1 {n : ℕ} (idx : InterIdx n) : Fin n × Fin 3 :=
  (idx.1.1.1, idx.2.1)

private def interEdge2 {n : ℕ} (idx : InterIdx n) : Fin n × Fin 3 :=
  if idx.2.2 then (idx.1.1.2, idx.2.1 - 1) else (idx.1.1.2, idx.2.1)

private lemma interEdge1_ne_interEdge2 {n : ℕ} (idx : InterIdx n) :
    interEdge1 idx ≠ interEdge2 idx := by
  intro h
  have hk : idx.1.1.1 = idx.1.1.2 := by
    have := congrArg Prod.fst h
    cases hb : idx.2.2 <;> simpa [interEdge1, interEdge2, hb] using this
  exact (ne_of_lt idx.1.2) hk

private noncomputable def interPt {n : ℕ} (idx : InterIdx n) : ℝ × ℝ :=
  match idx.2.2 with
  | false => rot3^[idx.2.1.1] (pt00 n idx.1.1.1 idx.1.1.2)
  | true => rot3^[idx.2.1.1] (pt02 n idx.1.1.1 idx.1.1.2)

private lemma interPt_mem_openSimp {n : ℕ} (idx : InterIdx n) : interPt idx ∈ openSimp := by
  rcases idx with ⟨⟨⟨k₁, k₂⟩, hk⟩, i, b⟩
  cases b
  · exact (rot3_iter_mem_openSimp_iff i.1 _).2 (pt00_mem_openSimp n k₁ k₂)
  · exact (rot3_iter_mem_openSimp_iff i.1 _).2 (pt02_mem_openSimp n k₁ k₂ hk)

private lemma interPt_mem_edges {n : ℕ} (idx : InterIdx n) :
    interPt idx ∈ simpEdge n (interEdge1 idx).1 (interEdge1 idx).2 ∧
    interPt idx ∈ simpEdge n (interEdge2 idx).1 (interEdge2 idx).2 := by
  rcases idx with ⟨⟨⟨k₁, k₂⟩, hk⟩, i, b⟩
  cases b
  · simp only [interPt, interEdge1, interEdge2, Bool.false_eq_true, ↓reduceIte]
    have h0 := pt00_mem_edges n k₁ k₂
    have hi : (0 : Fin 3) + Fin.ofNat 3 i.1 = i := by rw [zero_add, fin3_ofNat_val]
    exact ⟨by simpa [hi] using (rot3_iter_mem_simpEdge_iff n k₁ 0 i.1 _).2 h0.1,
           by simpa [hi] using (rot3_iter_mem_simpEdge_iff n k₂ 0 i.1 _).2 h0.2⟩
  · simp only [interPt, interEdge1, interEdge2, ↓reduceIte]
    have h0 := pt02_mem_edges n k₁ k₂ hk
    have hi0 : (0 : Fin 3) + Fin.ofNat 3 i.1 = i := by rw [zero_add, fin3_ofNat_val]
    have hi2 : (2 : Fin 3) + Fin.ofNat 3 i.1 = i - 1 := by
      rw [fin3_ofNat_val]; fin_cases i <;> decide
    constructor
    · have h1 := (rot3_iter_mem_simpEdge_iff n k₁ 0 i.1 _).2 h0.1
      rwa [hi0] at h1
    · have h2 := (rot3_iter_mem_simpEdge_iff n k₂ 2 i.1 _).2 h0.2
      rwa [hi2] at h2

private lemma exists_interIdx_of_openSimp (n : ℕ) (q : ℝ × ℝ) (hq : q ∈ openSimp)
    (e₁ e₂ : Fin n × Fin 3) (hne : e₁ ≠ e₂)
    (h1 : q ∈ simpEdge n e₁.1 e₁.2) (h2 : q ∈ simpEdge n e₂.1 e₂.2) :
    ∃ idx : InterIdx n, interPt idx = q ∧
      ({interEdge1 idx, interEdge2 idx} : Set (Fin n × Fin 3)) = {e₁, e₂} := by
  have hk_ne : e₁.1 ≠ e₂.1 := by
    intro hk
    have hi_ne : e₁.2 ≠ e₂.2 := fun hi => hne (Prod.ext hk hi)
    rw [hk] at h1
    exact simpEdge_same_k_disjoint_openSimp n e₂.1 e₁.2 e₂.2 hi_ne q hq h1 h2
  suffices hord : ∀ (a b : Fin n × Fin 3), a.1 < b.1 →
      q ∈ simpEdge n a.1 a.2 → q ∈ simpEdge n b.1 b.2 →
      ∃ idx : InterIdx n, interPt idx = q ∧ interEdge1 idx = a ∧ interEdge2 idx = b by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · rcases hord e₁ e₂ hlt h1 h2 with ⟨idx, hq', he1, he2⟩
      exact ⟨idx, hq', by rw [he1, he2]⟩
    · rcases hord e₂ e₁ hgt h2 h1 with ⟨idx, hq', he1, he2⟩
      exact ⟨idx, hq', by rw [he1, he2, Set.pair_comm]⟩
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hlt ha hb
  have ha0 : rot3Inv^[i₁.1] q ∈ simpEdge n k₁ 0 := by
    have := (rot3Inv_iter_mem_simpEdge_iff n k₁ i₁ i₁.1 q).2 ha
    rwa [fin3_ofNat_val, sub_self] at this
  have hb' : rot3Inv^[i₁.1] q ∈ simpEdge n k₂ (i₂ - i₁) := by
    have := (rot3Inv_iter_mem_simpEdge_iff n k₂ i₂ i₁.1 q).2 hb
    rwa [fin3_ofNat_val] at this
  have hop' : rot3Inv^[i₁.1] q ∈ openSimp := (rot3Inv_iter_mem_openSimp_iff i₁.1 q).2 hq
  generalize hd : i₂ - i₁ = d at hb'
  fin_cases d
  · have hpt := pt00_unique n k₁ k₂ hlt (rot3Inv^[i₁.1] q) hop' ha0 hb'
    have hi2 : i₂ = i₁ := sub_eq_zero.1 hd
    refine ⟨(⟨(k₁, k₂), hlt⟩, i₁, false), ?_, rfl, ?_⟩
    · simp only [interPt, ← hpt, rot3_iter_rot3Inv_iter]
    · simp [interEdge2, hi2]
  · exact False.elim (no_inter_01 n k₁ k₂ hlt _ hop' ha0 hb')
  · have hpt := pt02_unique n k₁ k₂ hlt (rot3Inv^[i₁.1] q) hop' ha0 hb'
    have hi2 : i₂ = i₁ - 1 := by
      have : i₂ = i₁ + 2 := eq_add_of_sub_eq' hd
      rw [this]; fin_cases i₁ <;> decide
    refine ⟨(⟨(k₁, k₂), hlt⟩, i₁, true), ?_, rfl, ?_⟩
    · simp only [interPt, ← hpt, rot3_iter_rot3Inv_iter]
    · simp [interEdge2, hi2]

private lemma distinct_edges_inter_at_most_one (n : ℕ) (e₁ e₂ : Fin n × Fin 3) (hne : e₁ ≠ e₂)
    (p q : ℝ × ℝ) (hp : p ∈ openSimp) (hq : q ∈ openSimp)
    (hp1 : p ∈ simpEdge n e₁.1 e₁.2) (hp2 : p ∈ simpEdge n e₂.1 e₂.2)
    (hq1 : q ∈ simpEdge n e₁.1 e₁.2) (hq2 : q ∈ simpEdge n e₂.1 e₂.2) : p = q := by
  rcases exists_interIdx_of_openSimp n p hp e₁ e₂ hne hp1 hp2 with ⟨idx₁, rfl, hpair₁⟩
  rcases exists_interIdx_of_openSimp n q hq e₁ e₂ hne hq1 hq2 with ⟨idx₂, rfl, hpair₂⟩
  have heq_set : ({interEdge1 idx₁, interEdge2 idx₁} : Set (Fin n × Fin 3)) =
      {interEdge1 idx₂, interEdge2 idx₂} := hpair₁.trans hpair₂.symm
  have hlt1 : (interEdge1 idx₁).1 < (interEdge2 idx₁).1 := by
    cases hb : idx₁.2.2 <;> simp [interEdge1, interEdge2, hb, idx₁.1.2]
  have hlt2 : (interEdge1 idx₂).1 < (interEdge2 idx₂).1 := by
    cases hb : idx₂.2.2 <;> simp [interEdge1, interEdge2, hb, idx₂.1.2]
  have h1_in : interEdge1 idx₁ = interEdge1 idx₂ ∨ interEdge1 idx₁ = interEdge2 idx₂ := by
    have : interEdge1 idx₁ ∈ ({interEdge1 idx₂, interEdge2 idx₂} : Set _) := by
      rw [← heq_set]; exact Set.mem_insert _ _
    simpa using this
  have h2_in : interEdge2 idx₁ = interEdge1 idx₂ ∨ interEdge2 idx₁ = interEdge2 idx₂ := by
    have : interEdge2 idx₁ ∈ ({interEdge1 idx₂, interEdge2 idx₂} : Set _) := by
      rw [← heq_set]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simpa using this
  have hpair : interEdge1 idx₁ = interEdge1 idx₂ ∧ interEdge2 idx₁ = interEdge2 idx₂ := by
    rcases h1_in with h11 | h12 <;> rcases h2_in with h21 | h22
    · exact False.elim (interEdge1_ne_interEdge2 idx₁ (h11.trans h21.symm))
    · exact ⟨h11, h22⟩
    · exfalso; rw [h12, h21] at hlt1; exact lt_irrefl _ (lt_trans hlt1 hlt2)
    · exact False.elim (interEdge1_ne_interEdge2 idx₁ (h12.trans h22.symm))
  rcases idx₁ with ⟨⟨⟨k₁, k₂⟩, hk⟩, i₁, b₁⟩
  rcases idx₂ with ⟨⟨⟨k₁', k₂'⟩, hk'⟩, i₁', b₂⟩
  rcases hpair with ⟨h1', h2'⟩
  simp only [interEdge1, Prod.mk.injEq] at h1'
  rcases h1' with ⟨rfl, rfl⟩
  cases b₁ <;> cases b₂ <;> simp only [interEdge2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h2'
  · rcases h2' with ⟨rfl, _⟩; rfl
  · exfalso; have : i₁ = i₁ - 1 := h2'.2; fin_cases i₁ <;> simp at this
  · exfalso; have : i₁ - 1 = i₁ := h2'.2; fin_cases i₁ <;> simp at this
  · rcases h2' with ⟨rfl, _⟩; rfl

private lemma interPt_injective_of_simple (n : ℕ) (hsimple : OnlySimpleIntersections n) :
    Function.Injective (@interPt n) := by
  intro idx₁ idx₂ heq
  have h1 := interPt_mem_edges idx₁
  have h2 := interPt_mem_edges idx₂
  rw [heq] at h1
  have hsub : ∀ e ∈ ({interEdge1 idx₁, interEdge2 idx₁} : Set (Fin n × Fin 3)),
      e = interEdge1 idx₂ ∨ e = interEdge2 idx₂ := by
    intro e he
    by_contra hne
    push Not at hne
    have hpe : interPt idx₂ ∈ simpEdge n e.1 e.2 := by
      rcases he with rfl | rfl
      · exact h1.1
      · exact h1.2
    have hpe' : fromSimp (interPt idx₂) ∈ innerEdge n e.1 e.2 := by
      rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact hpe
    have h21' : fromSimp (interPt idx₂) ∈ innerEdge n (interEdge1 idx₂).1 (interEdge1 idx₂).2 := by
      rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact h2.1
    have h22' : fromSimp (interPt idx₂) ∈ innerEdge n (interEdge2 idx₂).1 (interEdge2 idx₂).2 := by
      rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact h2.2
    exact hsimple (fromSimp (interPt idx₂)) e (interEdge1 idx₂) (interEdge2 idx₂)
      hne.1 hne.2 (interEdge1_ne_interEdge2 idx₂) ⟨hpe', h21', h22'⟩
  have h1_in := hsub (interEdge1 idx₁) (Set.mem_insert _ _)
  have h2_in := hsub (interEdge2 idx₁) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hpair : interEdge1 idx₁ = interEdge1 idx₂ ∧ interEdge2 idx₁ = interEdge2 idx₂ := by
    have hlt1 : (interEdge1 idx₁).1 < (interEdge2 idx₁).1 := by
      cases hb : idx₁.2.2 <;> simp [interEdge1, interEdge2, hb, idx₁.1.2]
    have hlt2 : (interEdge1 idx₂).1 < (interEdge2 idx₂).1 := by
      cases hb : idx₂.2.2 <;> simp [interEdge1, interEdge2, hb, idx₂.1.2]
    rcases h1_in with h11 | h12 <;> rcases h2_in with h21 | h22
    · exact False.elim (interEdge1_ne_interEdge2 idx₁ (h11.trans h21.symm))
    · exact ⟨h11, h22⟩
    · exfalso; rw [h12, h21] at hlt1; exact lt_irrefl _ (lt_trans hlt1 hlt2)
    · exact False.elim (interEdge1_ne_interEdge2 idx₁ (h12.trans h22.symm))
  rcases idx₁ with ⟨⟨⟨k₁, k₂⟩, hk⟩, i₁, b₁⟩
  rcases idx₂ with ⟨⟨⟨k₁', k₂'⟩, hk'⟩, i₁', b₂⟩
  rcases hpair with ⟨h1', h2'⟩
  simp only [interEdge1, Prod.mk.injEq] at h1'
  rcases h1' with ⟨rfl, rfl⟩
  cases b₁ <;> cases b₂ <;> simp only [interEdge2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h2'
  · rcases h2' with ⟨rfl, _⟩; rfl
  · exfalso; have : i₁ = i₁ - 1 := h2'.2; fin_cases i₁ <;> simp at this
  · exfalso; have : i₁ - 1 = i₁ := h2'.2; fin_cases i₁ <;> simp at this
  · rcases h2' with ⟨rfl, _⟩; rfl

private lemma card_lt_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have h1 : Fintype.card {p : Fin n × Fin n // p.1 < p.2} =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have h2 : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1' : p₁.1 < p₁.2 := (Finset.mem_filter.1 hp₁).2
      have h2' : p₂.1 < p₂.2 := (Finset.mem_filter.1 hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
      · exact False.elim ((ne_of_lt h1') (h1a.trans h2a.symm))
      · exact Prod.ext h1a h2b
      · exfalso; rw [h1b, h2a] at h1'; exact lt_asymm h1' h2'
      · exact False.elim ((ne_of_lt h1') (h1b.trans h2b.symm))
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.1 hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

private lemma card_interIdx (n : ℕ) :
    Fintype.card (InterIdx n) = 3 * n * (n - 1) := by
  simp only [InterIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_lt_pairs]
  have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  rcases heven with ⟨q, hq⟩
  rw [mul_assoc 3 n (n - 1), hq]
  have : 2 * q / 2 = q := Nat.mul_div_right q (by norm_num)
  rw [this]
  ring

/-! ### Line-arrangement region counting in the open 2-simplex -/

private structure SimpLine where
  a : ℝ
  b : ℝ
  c : ℝ
  nondeg : a ≠ 0 ∨ b ≠ 0
  p0 : ℝ × ℝ
  p1 : ℝ × ℝ
  chord_mem : ∀ t : ℝ, 0 < t → t < 1 →
    (p0.1 + t * (p1.1 - p0.1), p0.2 + t * (p1.2 - p0.2)) ∈ openSimp ∧
    a * (p0.1 + t * (p1.1 - p0.1)) + b * (p0.2 + t * (p1.2 - p0.2)) + c = 0
  chord_surj : ∀ q ∈ openSimp, a * q.1 + b * q.2 + c = 0 →
    ∃! t : ℝ, 0 < t ∧ t < 1 ∧ q = (p0.1 + t * (p1.1 - p0.1), p0.2 + t * (p1.2 - p0.2))

private def SimpLine.fn (L : SimpLine) (q : ℝ × ℝ) : ℝ :=
  L.a * q.1 + L.b * q.2 + L.c

private def SimpLine.gamma (L : SimpLine) (t : ℝ) : ℝ × ℝ :=
  (L.p0.1 + t * (L.p1.1 - L.p0.1), L.p0.2 + t * (L.p1.2 - L.p0.2))

private lemma SimpLine.continuous_fn (L : SimpLine) : Continuous L.fn := by
  unfold SimpLine.fn; fun_prop

private lemma SimpLine.fn_affine (L : SimpLine) (p q : ℝ × ℝ) (u v : ℝ) (huv : u + v = 1) :
    L.fn (u • p + v • q) = u * L.fn p + v * L.fn q := by
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  simp only [SimpLine.fn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1 : (u + v) * L.c = L.c := by rw [huv, one_mul]
  linarith

private lemma SimpLine.fn_gamma_affine (L L' : SimpLine) (t : ℝ) :
    L'.fn (L.gamma t) =
      (L'.a * (L.p1.1 - L.p0.1) + L'.b * (L.p1.2 - L.p0.2)) * t + L'.fn L.p0 := by
  simp only [SimpLine.fn, SimpLine.gamma]; ring

private lemma SimpLine.gamma_injective (L : SimpLine) : Function.Injective L.gamma := by
  intro t₁ t₂ h
  have h1 : L.p0 ≠ L.p1 := by
    intro heq
    have hm1 := (L.chord_mem (1 / 3) (by norm_num) (by norm_num)).1
    have hm2 := (L.chord_mem (1 / 3) (by norm_num) (by norm_num)).2
    have huniq := L.chord_surj _ hm1 hm2
    have h13 : (1 / 3 : ℝ) = (2 / 3 : ℝ) := by
      have ha : 0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) < 1 ∧
          (L.p0.1 + 1 / 3 * (L.p1.1 - L.p0.1), L.p0.2 + 1 / 3 * (L.p1.2 - L.p0.2)) =
          (L.p0.1 + 1 / 3 * (L.p1.1 - L.p0.1), L.p0.2 + 1 / 3 * (L.p1.2 - L.p0.2)) :=
        ⟨by norm_num, by norm_num, rfl⟩
      have hb : 0 < (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) < 1 ∧
          (L.p0.1 + 1 / 3 * (L.p1.1 - L.p0.1), L.p0.2 + 1 / 3 * (L.p1.2 - L.p0.2)) =
          (L.p0.1 + 2 / 3 * (L.p1.1 - L.p0.1), L.p0.2 + 2 / 3 * (L.p1.2 - L.p0.2)) := by
        refine ⟨by norm_num, by norm_num, ?_⟩
        rw [heq]; ext <;> ring
      exact huniq.unique ha hb
    norm_num at h13
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  simp only [SimpLine.gamma] at hfst hsnd
  by_cases hx : L.p1.1 - L.p0.1 = 0
  · have hy : L.p1.2 - L.p0.2 ≠ 0 := by intro hy; apply h1; ext <;> linarith
    have : (t₁ - t₂) * (L.p1.2 - L.p0.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hy
  · have : (t₁ - t₂) * (L.p1.1 - L.p0.1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hx

private def SimpLine.rotL (L : SimpLine) : SimpLine where
  a := -L.b
  b := L.a - L.b
  c := L.b + L.c
  nondeg := by
    by_cases hb : L.b = 0
    · rcases L.nondeg with ha | hb'
      · exact Or.inr (by rw [hb, sub_zero]; exact ha)
      · exact absurd hb hb'
    · exact Or.inl (neg_ne_zero.2 hb)
  p0 := rot3 L.p0
  p1 := rot3 L.p1
  chord_mem := by
    intro t ht0 ht1
    have h := L.chord_mem t ht0 ht1
    have hpt : ((rot3 L.p0).1 + t * ((rot3 L.p1).1 - (rot3 L.p0).1),
        (rot3 L.p0).2 + t * ((rot3 L.p1).2 - (rot3 L.p0).2)) =
        rot3 (L.p0.1 + t * (L.p1.1 - L.p0.1), L.p0.2 + t * (L.p1.2 - L.p0.2)) := by
      ext
      · dsimp only [rot3]; ring
      · dsimp only [rot3]
    rw [hpt]
    refine ⟨(rot3_mem_openSimp_iff _).2 h.1, ?_⟩
    dsimp only [rot3]; linarith [h.2]
  chord_surj := by
    intro q hq heq
    have hq' : rot3Inv q ∈ openSimp := (rot3Inv_mem_openSimp_iff q).2 hq
    have heq' : L.a * (rot3Inv q).1 + L.b * (rot3Inv q).2 + L.c = 0 := by
      dsimp only [rot3Inv]; linarith
    rcases L.chord_surj (rot3Inv q) hq' heq' with ⟨t, ⟨ht0, ht1, ht_eq⟩, huniq⟩
    refine ⟨t, ⟨ht0, ht1, ?_⟩, ?_⟩
    · have := congrArg rot3 ht_eq
      rw [rot3_rot3Inv] at this
      rw [this]
      ext
      · dsimp only [rot3]; ring
      · dsimp only [rot3]
    · rintro t' ⟨ht0', ht1', ht_eq'⟩
      apply huniq t' ⟨ht0', ht1', ?_⟩
      have := congrArg rot3Inv ht_eq'
      rw [this]
      ext
      · dsimp only [rot3, rot3Inv]
      · dsimp only [rot3, rot3Inv]; ring

private lemma SimpLine.rotL_fn (L : SimpLine) (q : ℝ × ℝ) :
    L.rotL.fn q = L.fn (rot3Inv q) := by
  simp only [SimpLine.rotL, SimpLine.fn, rot3Inv]; ring

private noncomputable def simpLine0 (n : ℕ) (k : Fin n) : SimpLine where
  a := param n k
  b := 2 * param n k - 1
  c := -(param n k) ^ 2
  nondeg := Or.inl (param_pos n k).ne'
  p0 := (param n k, 0)
  p1 := (1 - param n k, param n k)
  chord_mem := by
    intro t ht0 ht1
    have hs0 := param_pos n k; have hs1 := param_lt_one n k
    refine ⟨⟨?_, by nlinarith, ?_⟩, by ring⟩
    · have : param n k + t * (1 - param n k - param n k) =
          (1 - t) * param n k + t * (1 - param n k) := by ring
      nlinarith
    · have : 1 - (param n k + t * (1 - param n k - param n k) + (0 + t * (param n k - 0))) =
          (1 - t) * (1 - param n k) := by ring
      nlinarith
  chord_surj := by
    intro q hq heq
    have hs0 := param_pos n k; have hs1 := param_lt_one n k
    have hqz : q.2 < param n k := by
      have h1 : (1 - param n k) * q.2 + param n k * (1 - q.1 - q.2) = param n k * (1 - param n k) := by
        linarith
      have hpos : 0 < param n k * (1 - q.1 - q.2) := mul_pos hs0 (by linarith [hq.2.2])
      nlinarith
    refine ⟨q.2 / param n k, ⟨div_pos hq.2.1 hs0, (div_lt_one hs0).2 hqz, ?_⟩, ?_⟩
    · ext
      · dsimp only; field_simp [hs0.ne']; linarith
      · dsimp only; field_simp [hs0.ne']; ring
    · rintro t' ⟨_, _, ht_eq⟩
      have hsnd := congrArg Prod.snd ht_eq
      dsimp only at hsnd
      rw [eq_div_iff hs0.ne']
      linarith

private noncomputable def edgeLine (n : ℕ) (e : Fin n × Fin 3) : SimpLine :=
  SimpLine.rotL^[e.2.1] (simpLine0 n e.1)

private lemma edgeLine_fn_zero_iff (n : ℕ) (e : Fin n × Fin 3) (q : ℝ × ℝ) (hq : q ∈ openSimp) :
    (edgeLine n e).fn q = 0 ↔ q ∈ simpEdge n e.1 e.2 := by
  have hrot : ∀ r : ℕ, ∀ L : SimpLine, ∀ q : ℝ × ℝ,
      (SimpLine.rotL^[r] L).fn q = L.fn (rot3Inv^[r] q) := by
    intro r
    induction r with
    | zero => intro L q; rfl
    | succ r ih =>
      intro L q
      rw [Function.iterate_succ_apply', SimpLine.rotL_fn, ih, Function.iterate_succ_apply]
  unfold edgeLine
  rw [hrot]
  have h0 : (simpLine0 n e.1).fn (rot3Inv^[e.2.1] q) = 0 ↔
      rot3Inv^[e.2.1] q ∈ simpEdge n e.1 0 := by
    rw [mem_simpEdge_zero_openSimp_iff n e.1 _ ((rot3Inv_iter_mem_openSimp_iff e.2.1 q).2 hq)]
    simp only [simpLine0, SimpLine.fn]
    constructor <;> intro h <;> linarith
  rw [h0]
  have := rot3Inv_iter_mem_simpEdge_iff n e.1 e.2 e.2.1 q
  rwa [fin3_ofNat_val, sub_self] at this

/-! ### General region counting for a list of `SimpLine`s -/

private def compOf (Ls : List SimpLine) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q ∈ openSimp ∧ ∀ L ∈ Ls, L.fn q ≠ 0}

private noncomputable def signVec (Ls : List SimpLine) (q : ℝ × ℝ) : Fin Ls.length → Bool :=
  fun i => decide (0 < (Ls.get i).fn q)

private noncomputable def realized (Ls : List SimpLine) : Finset (Fin Ls.length → Bool) :=
  Finset.univ.filter (fun σ => ∃ q ∈ compOf Ls, signVec Ls q = σ)

private def cellOf (Ls : List SimpLine) (σ : Fin Ls.length → Bool) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q ∈ compOf Ls ∧ signVec Ls q = σ}

private lemma cellOf_isOpen (Ls : List SimpLine) (σ : Fin Ls.length → Bool) :
    IsOpen (cellOf Ls σ) := by
  have hcell : cellOf Ls σ =
      openSimp ∩ ⋂ (i : Fin Ls.length),
        if σ i then {q : ℝ × ℝ | 0 < (Ls.get i).fn q}
        else {q : ℝ × ℝ | (Ls.get i).fn q < 0} := by
    ext q
    simp only [cellOf, compOf, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨⟨hq, hne⟩, hsig⟩
      refine ⟨hq, fun i => ?_⟩
      have hne_i : (Ls.get i).fn q ≠ 0 := hne _ (List.get_mem Ls i)
      have hsi : decide (0 < (Ls.get i).fn q) = σ i := congrFun hsig i
      cases hσ : σ i
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
        rw [hσ, decide_eq_false_iff_not] at hsi
        exact lt_of_le_of_ne (not_lt.1 hsi) hne_i
      · simp only [↓reduceIte, Set.mem_ofPred_eq]
        rw [hσ, decide_eq_true_eq] at hsi
        exact hsi
    · rintro ⟨hq, hall⟩
      refine ⟨⟨hq, fun L hL => ?_⟩, funext fun i => ?_⟩
      · rcases List.mem_iff_get.1 hL with ⟨i, rfl⟩
        have hi := hall i
        cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hi
        · exact ne_of_lt hi
        · exact ne_of_gt hi
      · have hi := hall i
        simp only [signVec]
        cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hi ⊢
        · exact decide_eq_false (not_lt.2 hi.le)
        · exact decide_eq_true hi
  rw [hcell]
  refine openSimp_isOpen.inter (isOpen_iInter_of_finite fun i => ?_)
  cases σ i
  · exact isOpen_lt (Ls.get i).continuous_fn continuous_const
  · exact isOpen_lt continuous_const (Ls.get i).continuous_fn

private lemma cellOf_convex (Ls : List SimpLine) (σ : Fin Ls.length → Bool) :
    Convex ℝ (cellOf Ls σ) := by
  intro p hp q hq a b ha hb hab
  have hsq : a • p + b • q ∈ openSimp := openSimp_convex hp.1.1 hq.1.1 ha hb hab
  have hsign : ∀ i : Fin Ls.length,
      (σ i = true → 0 < (Ls.get i).fn (a • p + b • q)) ∧
      (σ i = false → (Ls.get i).fn (a • p + b • q) < 0) := by
    intro i
    have hfp : decide (0 < (Ls.get i).fn p) = σ i := congrFun hp.2 i
    have hfq : decide (0 < (Ls.get i).fn q) = σ i := congrFun hq.2 i
    have hnep : (Ls.get i).fn p ≠ 0 := hp.1.2 _ (List.get_mem Ls i)
    have hneq : (Ls.get i).fn q ≠ 0 := hq.1.2 _ (List.get_mem Ls i)
    have haff := (Ls.get i).fn_affine p q a b hab
    constructor
    · intro htrue
      rw [htrue, decide_eq_true_eq] at hfp hfq
      rw [haff]
      exact convex_pos_comb ha hb hab hfp hfq
    · intro hfalse
      rw [hfalse, decide_eq_false_iff_not] at hfp hfq
      have hp' : 0 < -(Ls.get i).fn p := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hfp) hnep)
      have hq' : 0 < -(Ls.get i).fn q := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hfq) hneq)
      have hc := convex_pos_comb ha hb hab hp' hq'
      rw [haff]; linarith
  refine ⟨⟨hsq, fun L hL => ?_⟩, funext fun i => ?_⟩
  · rcases List.mem_iff_get.1 hL with ⟨i, rfl⟩
    cases hσ : σ i
    · exact ne_of_lt ((hsign i).2 hσ)
    · exact ne_of_gt ((hsign i).1 hσ)
  · simp only [signVec]
    cases hσ : σ i
    · exact decide_eq_false (not_lt.2 ((hsign i).2 hσ).le)
    · exact decide_eq_true ((hsign i).1 hσ)

private lemma connectedComponent_eq_iff_signVec (Ls : List SimpLine) (x y : compOf Ls) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔ signVec Ls x.1 = signVec Ls y.1 := by
  constructor
  · intro h
    set σ := signVec Ls x.1
    set U : Set (compOf Ls) := {z : compOf Ls | signVec Ls z.1 = σ}
    have hUopen : IsOpen U := by
      have hsub : U = Subtype.val ⁻¹' cellOf Ls σ := by ext z; simp [U, cellOf]
      rw [hsub]
      exact (cellOf_isOpen Ls σ).preimage continuous_subtype_val
    have hUclosed : IsClosed U := by
      rw [← isOpen_compl_iff]
      have hcompl : Uᶜ = ⋃ (τ ∈ (Finset.univ.erase σ : Finset (Fin Ls.length → Bool))),
          Subtype.val ⁻¹' cellOf Ls τ := by
        ext z
        simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
          cellOf, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hne; exact ⟨signVec Ls z.1, hne, z.2, rfl⟩
        · rintro ⟨τ, hne, _, rfl⟩; exact hne
      rw [hcompl]
      exact isOpen_biUnion fun τ _ => (cellOf_isOpen Ls τ).preimage continuous_subtype_val
    have hclopen : IsClopen U := ⟨hUclosed, hUopen⟩
    have hxU : x ∈ U := rfl
    have hsub : connectedComponent x ⊆ U :=
      isPreconnected_connectedComponent.subset_isClopen hclopen ⟨x, mem_connectedComponent, hxU⟩
    have hy : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.1 h.symm
    exact (hsub hy).symm
  · intro hsig
    set σ := signVec Ls x.1
    set S : Set (compOf Ls) := {z : compOf Ls | signVec Ls z.1 = σ}
    have hpre : IsPreconnected S := by
      have himg : Subtype.val '' S = cellOf Ls σ := by
        ext p
        simp only [Set.mem_image, S, Set.mem_ofPred_eq, cellOf]
        constructor
        · rintro ⟨⟨q, hq⟩, hqσ, rfl⟩; exact ⟨hq, hqσ⟩
        · rintro ⟨hp, hpσ⟩; exact ⟨⟨p, hp⟩, hpσ, rfl⟩
      have hconv : IsPreconnected (Subtype.val '' S) := by
        rw [himg]; exact (cellOf_convex Ls σ).isPreconnected
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 hconv
    have hxS : x ∈ S := rfl
    have hyS : y ∈ S := hsig.symm
    have hsub : S ⊆ connectedComponent x := hpre.subset_connectedComponent hxS
    exact (ConnectedComponents.coe_eq_coe'.2 (hsub hyS)).symm

private lemma card_connectedComponents_eq_realized (Ls : List SimpLine) :
    Nat.card (ConnectedComponents (compOf Ls)) = (realized Ls).card := by
  have heq : Nonempty (ConnectedComponents (compOf Ls) ≃ {σ // σ ∈ realized Ls}) := by
    let f : compOf Ls → {σ // σ ∈ realized Ls} :=
      fun x => ⟨signVec Ls x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.1, x.2, rfl⟩⟩
    have hf : ∀ x y : compOf Ls, ConnectedComponents.mk x = ConnectedComponents.mk y → f x = f y := by
      intro x y h
      exact Subtype.ext ((connectedComponent_eq_iff_signVec Ls x y).1 h)
    let g : ConnectedComponents (compOf Ls) → {σ // σ ∈ realized Ls} :=
      Quotient.lift f (fun x y h => hf x y (Quotient.sound h))
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ heq
      induction c₁ using Quotient.ind with | _ x =>
      induction c₂ using Quotient.ind with | _ y =>
      have hsig : signVec Ls x.1 = signVec Ls y.1 := congrArg Subtype.val heq
      exact (connectedComponent_eq_iff_signVec Ls x y).2 hsig
    have hg_surj : Function.Surjective g := by
      rintro ⟨σ, hσ⟩
      rcases (Finset.mem_filter.1 hσ).2 with ⟨p, hp, hsig⟩
      refine ⟨ConnectedComponents.mk ⟨p, hp⟩, Subtype.ext hsig⟩
    exact ⟨Equiv.ofBijective g ⟨hg_inj, hg_surj⟩⟩
  rw [Nat.card_congr heq.some, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma realized_nil : (realized []).card = 1 := by
  have hne : (1 / 3, 1 / 3) ∈ compOf [] := by
    refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun _ h => by simp at h⟩
  have h1 : realized [] = Finset.univ := by
    ext σ
    simp only [realized, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨(1 / 3, 1 / 3), hne, funext fun i => Fin.elim0 i⟩
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp

private def crossPts (L : SimpLine) (Ls : List SimpLine) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q ∈ openSimp ∧ L.fn q = 0 ∧ ∃ L' ∈ Ls, L'.fn q = 0}

private lemma distinct_lines_unique_root (L L' : SimpLine)
    (huniq : ∀ p q : ℝ × ℝ, p ∈ openSimp → q ∈ openSimp →
      L.fn p = 0 → L'.fn p = 0 → L.fn q = 0 → L'.fn q = 0 → p = q) :
    L'.a * (L.p1.1 - L.p0.1) + L'.b * (L.p1.2 - L.p0.2) ≠ 0 ∨ L'.fn L.p0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := L.chord_mem (1 / 3) (by norm_num) (by norm_num)
  have h2 := L.chord_mem (2 / 3) (by norm_num) (by norm_num)
  have hz1 : L'.fn (L.gamma (1 / 3)) = 0 := by
    rw [SimpLine.fn_gamma_affine, h.1, h.2]; ring
  have hz2 : L'.fn (L.gamma (2 / 3)) = 0 := by
    rw [SimpLine.fn_gamma_affine, h.1, h.2]; ring
  have heq : L.gamma (1 / 3) = L.gamma (2 / 3) := huniq _ _ h1.1 h2.1 h1.2 hz1 h2.2 hz2
  have := L.gamma_injective heq
  norm_num at this

private lemma slope_ne_zero_of_root (L L' : SimpLine)
    (huniq : ∀ p q : ℝ × ℝ, p ∈ openSimp → q ∈ openSimp →
      L.fn p = 0 → L'.fn p = 0 → L.fn q = 0 → L'.fn q = 0 → p = q)
    (t : ℝ) (ht : L'.fn (L.gamma t) = 0) :
    L'.a * (L.p1.1 - L.p0.1) + L'.b * (L.p1.2 - L.p0.2) ≠ 0 := by
  intro hsl
  have h0 : L'.fn L.p0 = 0 := by
    rw [SimpLine.fn_gamma_affine, hsl, zero_mul, zero_add] at ht
    exact ht
  rcases distinct_lines_unique_root L L' huniq with h1 | h2
  · exact h1 hsl
  · exact h2 h0

private lemma realized_cons_card (L : SimpLine) (Ls : List SimpLine)
    (huniq : ∀ L' ∈ Ls, ∀ p q : ℝ × ℝ, p ∈ openSimp → q ∈ openSimp →
      L.fn p = 0 → L'.fn p = 0 → L.fn q = 0 → L'.fn q = 0 → p = q) :
    (realized (L :: Ls)).card = (realized Ls).card + 1 + (crossPts L Ls).ncard := by
  let tailFn : (Fin (L :: Ls).length → Bool) → (Fin Ls.length → Bool) :=
    fun σ i => σ i.succ
  let consFn : Bool → (Fin Ls.length → Bool) → (Fin (L :: Ls).length → Bool) :=
    fun b σ i => Fin.cases b σ i
  have hcons_tail : ∀ τ : Fin (L :: Ls).length → Bool,
      consFn (τ 0) (tailFn τ) = τ := by
    intro τ; funext i; refine Fin.cases rfl (fun j => rfl) i
  have hsign_tail : ∀ p, tailFn (signVec (L :: Ls) p) = signVec Ls p := by
    intro p; funext i; rfl
  have hsign_head : ∀ p, signVec (L :: Ls) p 0 = decide (0 < L.fn p) := fun _ => rfl
  have hperturb : ∀ σ ∈ realized Ls, (∃ p ∈ cellOf Ls σ, L.fn p = 0) →
      consFn true σ ∈ realized (L :: Ls) ∧ consFn false σ ∈ realized (L :: Ls) := by
    rintro σ _ ⟨p, hp, hpL⟩
    have hopen := cellOf_isOpen Ls σ
    rw [Metric.isOpen_iff] at hopen
    rcases hopen p hp with ⟨ε, hε, hball⟩
    set M := Real.sqrt (L.a ^ 2 + L.b ^ 2) + 1
    have hMpos : 0 < M := by positivity
    have hab : 0 < L.a ^ 2 + L.b ^ 2 := by
      rcases L.nondeg with ha | hb <;> positivity
    set δ := ε / (2 * M)
    have hδpos : 0 < δ := by positivity
    have hdist : ∀ s : ℝ, |s| = δ → dist (p.1 + s * L.a, p.2 + s * L.b) p < ε := by
      intro s hs
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |(p.1 + s * L.a) - p.1| = δ * |L.a| := by
        rw [add_sub_cancel_left, abs_mul, hs]
      have h2 : |(p.2 + s * L.b) - p.2| = δ * |L.b| := by
        rw [add_sub_cancel_left, abs_mul, hs]
      have hLa : |L.a| < M := by
        have : |L.a| ≤ Real.sqrt (L.a ^ 2 + L.b ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg L.b])
        dsimp only [M]; linarith
      have hLb : |L.b| < M := by
        have : |L.b| ≤ Real.sqrt (L.a ^ 2 + L.b ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg L.a])
        dsimp only [M]; linarith
      rw [h1, h2, max_lt_iff]
      have hδM : δ * M = ε / 2 := by dsimp only [δ]; field_simp [hMpos.ne']
      exact ⟨by nlinarith, by nlinarith⟩
    have hp_plus : (p.1 + δ * L.a, p.2 + δ * L.b) ∈ cellOf Ls σ :=
      hball (hdist δ (abs_of_pos hδpos))
    have hp_minus : (p.1 + (-δ) * L.a, p.2 + (-δ) * L.b) ∈ cellOf Ls σ :=
      hball (hdist (-δ) (by rw [abs_neg, abs_of_pos hδpos]))
    have hfn_plus : 0 < L.fn (p.1 + δ * L.a, p.2 + δ * L.b) := by
      have : L.fn (p.1 + δ * L.a, p.2 + δ * L.b) = L.fn p + δ * (L.a ^ 2 + L.b ^ 2) := by
        simp only [SimpLine.fn]; ring
      rw [this, hpL, zero_add]; positivity
    have hfn_minus : L.fn (p.1 + (-δ) * L.a, p.2 + (-δ) * L.b) < 0 := by
      have : L.fn (p.1 + (-δ) * L.a, p.2 + (-δ) * L.b) = L.fn p - δ * (L.a ^ 2 + L.b ^ 2) := by
        simp only [SimpLine.fn]; ring
      rw [this, hpL, zero_sub]; nlinarith
    constructor
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (p.1 + δ * L.a, p.2 + δ * L.b), ?_, ?_⟩
      · refine ⟨hp_plus.1.1, fun L' hL' => ?_⟩
        rcases List.mem_cons.1 hL' with rfl | hmem
        · exact ne_of_gt hfn_plus
        · exact hp_plus.1.2 L' hmem
      · rw [← hcons_tail (signVec (L :: Ls) _), hsign_head, hsign_tail, hp_plus.2,
            decide_eq_true hfn_plus]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (p.1 + (-δ) * L.a, p.2 + (-δ) * L.b), ?_, ?_⟩
      · refine ⟨hp_minus.1.1, fun L' hL' => ?_⟩
        rcases List.mem_cons.1 hL' with rfl | hmem
        · exact ne_of_lt hfn_minus
        · exact hp_minus.1.2 L' hmem
      · rw [← hcons_tail (signVec (L :: Ls) _), hsign_head, hsign_tail, hp_minus.2,
            decide_eq_false (not_lt.2 hfn_minus.le)]
  have hsplit_iff : ∀ σ ∈ realized Ls,
      (consFn true σ ∈ realized (L :: Ls) ∧ consFn false σ ∈ realized (L :: Ls)) ↔
      (∃ p ∈ cellOf Ls σ, L.fn p = 0) := by
    intro σ hσ
    refine ⟨?_, hperturb σ hσ⟩
    rintro ⟨ht, hf⟩
    rcases (Finset.mem_filter.1 ht).2 with ⟨p, hp, hpsig⟩
    rcases (Finset.mem_filter.1 hf).2 with ⟨q, hq, hqsig⟩
    have hp_cell : p ∈ cellOf Ls σ :=
      ⟨⟨hp.1, fun L' hL' => hp.2 L' (List.mem_cons_of_mem L hL')⟩,
       by rw [← hsign_tail p, hpsig]; rfl⟩
    have hq_cell : q ∈ cellOf Ls σ :=
      ⟨⟨hq.1, fun L' hL' => hq.2 L' (List.mem_cons_of_mem L hL')⟩,
       by rw [← hsign_tail q, hqsig]; rfl⟩
    have hfp : 0 < L.fn p := by
      have h1 := congrFun hpsig 0
      simp only [signVec, consFn, Fin.cases_zero, decide_eq_true_eq] at h1
      exact h1
    have hfq : L.fn q < 0 := by
      have h1 := congrFun hqsig 0
      simp only [signVec, consFn, Fin.cases_zero, decide_eq_false_iff_not, not_lt] at h1
      exact lt_of_le_of_ne h1 (hq.2 L (List.mem_cons_self ..))
    set d := L.fn p - L.fn q
    have hd : 0 < d := by linarith
    set u := (-L.fn q) / d
    set v := L.fn p / d
    have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
    have hv : 0 ≤ v := div_nonneg hfp.le hd.le
    have huv : u + v = 1 := by
      dsimp only [u, v]
      rw [← add_div, div_eq_one_iff_eq hd.ne']
      dsimp only [d]; ring
    refine ⟨u • p + v • q, cellOf_convex Ls σ hp_cell hq_cell hu hv huv, ?_⟩
    rw [L.fn_affine p q u v huv]
    dsimp only [u, v]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have hnum : -L.fn q * L.fn p + L.fn p * L.fn q = 0 := by ring
    rw [hnum, zero_div]
  have hat_least_one : ∀ σ ∈ realized Ls,
      consFn true σ ∈ realized (L :: Ls) ∨ consFn false σ ∈ realized (L :: Ls) := by
    intro σ hσ
    rcases (Finset.mem_filter.1 hσ).2 with ⟨p, hp, hsig⟩
    by_cases h0 : L.fn p = 0
    · exact Or.inl (hperturb σ hσ ⟨p, ⟨hp, hsig⟩, h0⟩).1
    · by_cases hpos : 0 < L.fn p
      · left
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, p,
          ⟨hp.1, fun L' hL' => (List.mem_cons.1 hL').elim (fun h => h ▸ h0) (hp.2 L')⟩, ?_⟩
        rw [← hcons_tail (signVec (L :: Ls) p), hsign_head, hsign_tail, hsig, decide_eq_true hpos]
      · right
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, p,
          ⟨hp.1, fun L' hL' => (List.mem_cons.1 hL').elim (fun h => h ▸ h0) (hp.2 L')⟩, ?_⟩
        rw [← hcons_tail (signVec (L :: Ls) p), hsign_head, hsign_tail, hsig, decide_eq_false hpos]
  let splitSet : Finset (Fin Ls.length → Bool) :=
    (realized Ls).filter (fun σ => ∃ p ∈ cellOf Ls σ, L.fn p = 0)
  have hcard_step : (realized (L :: Ls)).card = (realized Ls).card + splitSet.card := by
    have hT : (realized (L :: Ls)).filter (fun τ => τ 0 = true) =
        ((realized Ls).filter (fun σ => consFn true σ ∈ realized (L :: Ls))).image (consFn true) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hτ, h0⟩
        refine ⟨tailFn τ, ⟨?_, ?_⟩, ?_⟩
        · rcases (Finset.mem_filter.1 hτ).2 with ⟨p, hp, hsig⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p,
            ⟨hp.1, fun L' hL' => hp.2 L' (List.mem_cons_of_mem L hL')⟩,
            by rw [← hsign_tail p, hsig]⟩
        · rw [← h0, hcons_tail]; exact hτ
        · rw [← h0, hcons_tail]
      · rintro ⟨σ, ⟨_, hmem⟩, rfl⟩
        exact ⟨hmem, rfl⟩
    have hF : (realized (L :: Ls)).filter (fun τ => τ 0 = false) =
        ((realized Ls).filter (fun σ => consFn false σ ∈ realized (L :: Ls))).image (consFn false) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hτ, h0⟩
        refine ⟨tailFn τ, ⟨?_, ?_⟩, ?_⟩
        · rcases (Finset.mem_filter.1 hτ).2 with ⟨p, hp, hsig⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p,
            ⟨hp.1, fun L' hL' => hp.2 L' (List.mem_cons_of_mem L hL')⟩,
            by rw [← hsign_tail p, hsig]⟩
        · rw [← h0, hcons_tail]; exact hτ
        · rw [← h0, hcons_tail]
      · rintro ⟨σ, ⟨_, hmem⟩, rfl⟩
        exact ⟨hmem, rfl⟩
    have hcons_inj : ∀ b, Function.Injective (consFn b) := by
      intro b σ₁ σ₂ h; funext i; exact congrFun h i.succ
    have hpart : (realized (L :: Ls)).card =
        ((realized (L :: Ls)).filter (fun τ => τ 0 = true)).card +
        ((realized (L :: Ls)).filter (fun τ => τ 0 = false)).card := by
      have hdisj : Disjoint ((realized (L :: Ls)).filter (fun τ => τ 0 = true))
          ((realized (L :: Ls)).filter (fun τ => τ 0 = false)) := by
        rw [Finset.disjoint_left]
        intro τ h1 h2
        have a1 := (Finset.mem_filter.1 h1).2
        have a2 := (Finset.mem_filter.1 h2).2
        rw [a1] at a2; exact Bool.noConfusion a2
      have hunion : (realized (L :: Ls)).filter (fun τ => τ 0 = true) ∪
          (realized (L :: Ls)).filter (fun τ => τ 0 = false) = realized (L :: Ls) := by
        ext τ
        simp only [Finset.mem_union, Finset.mem_filter]
        cases h0 : τ 0 <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hpart, hT, hF, Finset.card_image_of_injective _ (hcons_inj true),
        Finset.card_image_of_injective _ (hcons_inj false)]
    set A := (realized Ls).filter (fun σ => consFn true σ ∈ realized (L :: Ls))
    set B := (realized Ls).filter (fun σ => consFn false σ ∈ realized (L :: Ls))
    have hU : A ∪ B = realized Ls := by
      ext σ; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hat_least_one σ h with ht | hf
        · exact Or.inl ⟨h, ht⟩
        · exact Or.inr ⟨h, hf⟩
    have hI : A ∩ B = splitSet := by
      ext σ; simp only [A, B, splitSet, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h, ht⟩, ⟨_, hf⟩⟩; exact ⟨h, (hsplit_iff σ h).1 ⟨ht, hf⟩⟩
      · rintro ⟨h, hsp⟩; rcases (hsplit_iff σ h).2 hsp with ⟨ht, hf⟩; exact ⟨⟨h, ht⟩, ⟨h, hf⟩⟩
    have hUI := Finset.card_union_add_card_inter A B
    rw [hU, hI] at hUI
    omega
  have hcross_fin : (crossPts L Ls).Finite := by
    have hsub : crossPts L Ls ⊆ ⋃ L' ∈ Ls, {p ∈ openSimp | L.fn p = 0 ∧ L'.fn p = 0} := by
      rintro p ⟨hp, hpL, L', hL', hpL'⟩
      exact Set.mem_biUnion hL' ⟨hp, hpL, hpL'⟩
    refine Set.Finite.subset (Ls.finite_toSet.biUnion fun L' hL' => ?_) hsub
    exact Set.Subsingleton.finite fun p hp q hq => huniq L' hL' p q hp.1 hq.1 hp.2.1 hp.2.2 hq.2.1 hq.2.2
  let Tset : Set ℝ := {t : ℝ | 0 < t ∧ t < 1 ∧ ∃ L' ∈ Ls, L'.fn (L.gamma t) = 0}
  have hT_img : L.gamma '' Tset = crossPts L Ls := by
    ext p
    constructor
    · rintro ⟨t, ⟨ht0, ht1, L', hL', htL'⟩, rfl⟩
      have hm := L.chord_mem t ht0 ht1
      exact ⟨hm.1, hm.2, L', hL', htL'⟩
    · rintro ⟨hp, hpL, L', hL', hpL'⟩
      rcases L.chord_surj p hp hpL with ⟨t, ⟨ht0, ht1, rfl⟩, _⟩
      exact ⟨t, ⟨ht0, ht1, L', hL', hpL'⟩, rfl⟩
  have hT_fin : Tset.Finite :=
    Set.Finite.of_finite_image (hT_img.symm ▸ hcross_fin) (L.gamma_injective.injOn)
  let T : Finset ℝ := hT_fin.toFinset
  have hT_card : T.card = (crossPts L Ls).ncard := by
    rw [← hT_img, Set.ncard_image_of_injective Tset L.gamma_injective, Set.ncard_eq_toFinset_card _ hT_fin]
  let ts : List ℝ := T.sort (· ≤ ·)
  have hts_len : ts.length = T.card := Finset.length_sort (· ≤ ·)
  have hts_le : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hts_nodup : ts.Nodup := Finset.sort_nodup T (· ≤ ·)
  have hts_sorted : ts.Pairwise (· < ·) :=
    (hts_le.and hts_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hts_mem : ∀ x, x ∈ ts ↔ x ∈ T := fun x => Finset.mem_sort (· ≤ ·)
  have hts_bounds : ∀ i : Fin ts.length, 0 < ts.get i ∧ ts.get i < 1 := by
    intro i
    have hm : ts.get i ∈ Tset := by
      have : ts.get i ∈ T := (hts_mem _).1 (List.get_mem ts i)
      exact hT_fin.mem_toFinset.1 this
    exact ⟨hm.1, hm.2.1⟩
  let m := ts.length
  let bd : Fin (m + 2) → ℝ := fun r =>
    if h0 : r.1 = 0 then 0
    else if hm : r.1 ≤ m then ts.get ⟨r.1 - 1, by omega⟩
    else 1
  have hbd_zero : bd 0 = 0 := by simp [bd]
  have hbd_last : bd (Fin.last (m + 1)) = 1 := by simp [bd]
  have hbd_mono : StrictMono bd := by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    dsimp only [bd]
    split_ifs with ha0 ham hb0 hbm
    · omega
    · exact (hts_bounds ⟨b.1 - 1, by omega⟩).1
    · norm_num
    · omega
    · have hlt : (⟨a.1 - 1, by omega⟩ : Fin ts.length) < ⟨b.1 - 1, by omega⟩ := by
        show a.1 - 1 < b.1 - 1; omega
      exact List.pairwise_iff_get.1 hts_sorted _ _ hlt
    · exact (hts_bounds ⟨a.1 - 1, by omega⟩).2
    · omega
    · omega
    · omega
  let mid : Fin (m + 1) → ℝ := fun r => (bd r.castSucc + bd r.succ) / 2
  have hmid_gt : ∀ r : Fin (m + 1), bd r.castSucc < mid r := fun r => by
    dsimp only [mid]; linarith [hbd_mono r.castSucc_lt_succ]
  have hmid_lt : ∀ r : Fin (m + 1), mid r < bd r.succ := fun r => by
    dsimp only [mid]; linarith [hbd_mono r.castSucc_lt_succ]
  have hmid_unit : ∀ r : Fin (m + 1), 0 < mid r ∧ mid r < 1 := by
    intro r
    constructor
    · rw [← hbd_zero]
      exact lt_of_le_of_lt (hbd_mono.monotone (Fin.zero_le _)) (hmid_gt r)
    · rw [← hbd_last]
      exact lt_of_lt_of_le (hmid_lt r) (hbd_mono.monotone (Fin.le_last _))
  have hno_root_in_interval : ∀ r : Fin (m + 1), ∀ t : ℝ,
      bd r.castSucc < t → t < bd r.succ → ∀ L' ∈ Ls, L'.fn (L.gamma t) ≠ 0 := by
    intro r t hgt hlt L' hL' hzero
    have ht0 : 0 < t := lt_of_le_of_lt (hbd_zero ▸ hbd_mono.monotone (Fin.zero_le _)) hgt
    have ht1 : t < 1 := lt_of_lt_of_le hlt (hbd_last ▸ hbd_mono.monotone (Fin.le_last _))
    have ht_in : t ∈ ts := (hts_mem t).2 (hT_fin.mem_toFinset.2 ⟨ht0, ht1, L', hL', hzero⟩)
    rcases List.mem_iff_get.1 ht_in with ⟨idx, hidx⟩
    let j : Fin (m + 2) := ⟨idx.1 + 1, by omega⟩
    have hbdj : bd j = t := by
      have h1' : j.1 ≠ 0 := by dsimp only [j]; omega
      have h2' : j.1 ≤ m := by dsimp only [j]; omega
      simp only [bd, h1', ↓reduceDIte, h2']
      convert hidx using 2
      ext; dsimp only [j]; omega
    rw [← hbdj] at hgt hlt
    have hj1 : r.castSucc < j := hbd_mono.lt_iff_lt.1 hgt
    have hj2 : j < r.succ := hbd_mono.lt_iff_lt.1 hlt
    have : r.1 < j.1 ∧ j.1 < r.1 + 1 := ⟨hj1, hj2⟩
    omega
  let φ : Fin (m + 1) → Fin Ls.length → Bool := fun r => signVec Ls (L.gamma (mid r))
  have hφ_mem : ∀ r : Fin (m + 1), φ r ∈ splitSet := by
    intro r
    have hm := L.chord_mem (mid r) (hmid_unit r).1 (hmid_unit r).2
    have hcomp : L.gamma (mid r) ∈ compOf Ls :=
      ⟨hm.1, hno_root_in_interval r (mid r) (hmid_gt r) (hmid_lt r)⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, L.gamma (mid r), hcomp, rfl⟩,
      L.gamma (mid r), ⟨hcomp, rfl⟩, hm.2⟩
  have hφ_ne_of_lt : ∀ r₁ r₂ : Fin (m + 1), r₁ < r₂ → φ r₁ ≠ φ r₂ := by
    intro r₁ r₂ hlt heq
    have hle : r₁.succ ≤ r₂.castSucc := by
      show r₁.1 + 1 ≤ r₂.1; exact hlt
    have h1 : mid r₁ < bd r₁.succ := hmid_lt r₁
    have h2 : bd r₁.succ < mid r₂ := lt_of_le_of_lt (hbd_mono.monotone hle) (hmid_gt r₂)
    have hr1_ne0 : r₁.succ.1 ≠ 0 := by simp
    have hr1_lem : r₁.succ.1 ≤ m := by
      have : r₁.1 < r₂.1 := hlt
      have : r₂.1 < m + 1 := r₂.2
      simp; omega
    have hbd_in : bd r₁.succ ∈ Tset := by
      have hm_ts : bd r₁.succ ∈ ts := by
        simp only [bd, hr1_ne0, ↓reduceDIte, hr1_lem]
        exact List.get_mem ts _
      exact hT_fin.mem_toFinset.1 ((hts_mem _).1 hm_ts)
    rcases hbd_in with ⟨_, _, L', hL', hzero⟩
    rcases List.mem_iff_get.1 hL' with ⟨i, rfl⟩
    have hsl := slope_ne_zero_of_root L (Ls.get i) (huniq _ hL') (bd r₁.succ) hzero
    set sl := (Ls.get i).a * (L.p1.1 - L.p0.1) + (Ls.get i).b * (L.p1.2 - L.p0.2)
    have hv1 : (Ls.get i).fn (L.gamma (mid r₁)) = sl * (mid r₁ - bd r₁.succ) := by
      have ha := SimpLine.fn_gamma_affine L (Ls.get i) (mid r₁)
      have hb := SimpLine.fn_gamma_affine L (Ls.get i) (bd r₁.succ)
      dsimp only [sl] at *; linarith
    have hv2 : (Ls.get i).fn (L.gamma (mid r₂)) = sl * (mid r₂ - bd r₁.succ) := by
      have ha := SimpLine.fn_gamma_affine L (Ls.get i) (mid r₂)
      have hb := SimpLine.fn_gamma_affine L (Ls.get i) (bd r₁.succ)
      dsimp only [sl] at *; linarith
    have hsig_eq : decide (0 < (Ls.get i).fn (L.gamma (mid r₁))) =
        decide (0 < (Ls.get i).fn (L.gamma (mid r₂))) := congrFun heq i
    rcases lt_or_gt_of_ne hsl with hsl_neg | hsl_pos
    · have hp1 : 0 < (Ls.get i).fn (L.gamma (mid r₁)) := by rw [hv1]; nlinarith
      have hp2 : (Ls.get i).fn (L.gamma (mid r₂)) < 0 := by rw [hv2]; nlinarith
      rw [decide_eq_true hp1, decide_eq_false (not_lt.2 hp2.le)] at hsig_eq
      exact Bool.noConfusion hsig_eq
    · have hp1 : (Ls.get i).fn (L.gamma (mid r₁)) < 0 := by rw [hv1]; nlinarith
      have hp2 : 0 < (Ls.get i).fn (L.gamma (mid r₂)) := by rw [hv2]; nlinarith
      rw [decide_eq_false (not_lt.2 hp1.le), decide_eq_true hp2] at hsig_eq
      exact Bool.noConfusion hsig_eq
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hφ_ne_of_lt r₁ r₂ hlt heq
    · exact hφ_ne_of_lt r₂ r₁ hgt heq.symm
  have hφ_surj : ∀ σ ∈ splitSet, ∃ r : Fin (m + 1), φ r = σ := by
    intro σ hσ
    rcases (Finset.mem_filter.1 hσ).2 with ⟨p, ⟨hpcomp, hpsig⟩, hpL⟩
    rcases L.chord_surj p hpcomp.1 hpL with ⟨t, ⟨ht0, ht1, rfl⟩, _⟩
    have ht_not_bd : ∀ j : Fin (m + 2), bd j ≠ t := by
      intro j hjt
      dsimp only [bd] at hjt
      split_ifs at hjt with hj0 hjm
      · linarith
      · have hmem : t ∈ Tset := hT_fin.mem_toFinset.1 ((hts_mem t).1 (hjt ▸ List.get_mem ts _))
        rcases hmem with ⟨_, _, L', hL', hzero⟩
        exact hpcomp.2 L' hL' hzero
      · linarith
    have hex : (Finset.univ.filter (fun j : Fin (m + 2) => bd j < t)).Nonempty := by
      refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rwa [hbd_zero]
    let jmax := (Finset.univ.filter (fun j : Fin (m + 2) => bd j < t)).max' hex
    have hjmax_lt : bd jmax < t := (Finset.mem_filter.1 (Finset.max'_mem _ hex)).2
    have hjmax_ne_last : jmax.1 < m + 1 := by
      by_contra hge
      have hlt2 : jmax.1 < m + 2 := jmax.2
      have hjlast : jmax = Fin.last (m + 1) := Fin.ext (by simp; omega)
      rw [hjlast, hbd_last] at hjmax_lt
      linarith
    let r : Fin (m + 1) := ⟨jmax.1, hjmax_ne_last⟩
    have hr_gt : bd r.castSucc < t := hjmax_lt
    have hr_lt : t < bd r.succ := by
      rcases lt_or_gt_of_ne (ht_not_bd r.succ) with hlt' | hgt'
      · exfalso
        have hmem : r.succ ∈ Finset.univ.filter (fun j : Fin (m + 2) => bd j < t) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩
        have hle := Finset.le_max' _ r.succ hmem
        have : jmax.1 + 1 ≤ jmax.1 := hle
        omega
      · exact hgt'
    refine ⟨r, ?_⟩
    rw [← hpsig]
    funext i
    simp only [φ, signVec]
    have hno := hno_root_in_interval r
    have hL' : Ls.get i ∈ Ls := List.get_mem Ls i
    have h1 := hno (mid r) (hmid_gt r) (hmid_lt r) (Ls.get i) hL'
    have h2 := hno t hr_gt hr_lt (Ls.get i) hL'
    have hsame : (0 < (Ls.get i).fn (L.gamma (mid r))) ↔ (0 < (Ls.get i).fn (L.gamma t)) := by
      set f := fun u => (Ls.get i).fn (L.gamma u)
      have haff : ∀ u v a b : ℝ, a + b = 1 → f (a * u + b * v) = a * f u + b * f v := by
        intro u v a b hab
        dsimp only [f]
        rw [SimpLine.fn_gamma_affine, SimpLine.fn_gamma_affine, SimpLine.fn_gamma_affine]
        have hc : (a + b) * (Ls.get i).fn L.p0 = (Ls.get i).fn L.p0 := by rw [hab, one_mul]
        linarith
      constructor
      · intro hp1
        by_contra hp2
        have hneg2 : f t < 0 := lt_of_le_of_ne (not_lt.1 hp2) h2
        set d := f (mid r) - f t
        have hd : 0 < d := by linarith
        set a := (-f t) / d
        set b := f (mid r) / d
        have ha : 0 < a := div_pos (by linarith) hd
        have hb : 0 < b := div_pos hp1 hd
        have hab : a + b = 1 := by
          dsimp only [a, b]; rw [← add_div, div_eq_one_iff_eq hd.ne']; dsimp only [d]; ring
        set w := a * mid r + b * t
        have hw1 : bd r.castSucc < w := by
          have : bd r.castSucc = a * bd r.castSucc + b * bd r.castSucc := by
            rw [← add_mul, hab, one_mul]
          dsimp only [w]; nlinarith [hmid_gt r]
        have hw2 : w < bd r.succ := by
          have : bd r.succ = a * bd r.succ + b * bd r.succ := by
            rw [← add_mul, hab, one_mul]
          dsimp only [w]; nlinarith [hmid_lt r]
        have hfw : f w = 0 := by
          rw [haff (mid r) t a b hab]
          dsimp only [a, b]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
          have hnum : -f t * f (mid r) + f (mid r) * f t = 0 := by ring
          rw [hnum, zero_div]
        exact hno w hw1 hw2 (Ls.get i) hL' hfw
      · intro hp2
        by_contra hp1
        have hneg1 : f (mid r) < 0 := lt_of_le_of_ne (not_lt.1 hp1) h1
        set d := f t - f (mid r)
        have hd : 0 < d := by linarith
        set a := (-f (mid r)) / d
        set b := f t / d
        have ha : 0 < a := div_pos (by linarith) hd
        have hb : 0 < b := div_pos hp2 hd
        have hab : a + b = 1 := by
          dsimp only [a, b]; rw [← add_div, div_eq_one_iff_eq hd.ne']; dsimp only [d]; ring
        set w := a * t + b * mid r
        have hw1 : bd r.castSucc < w := by
          have : bd r.castSucc = a * bd r.castSucc + b * bd r.castSucc := by
            rw [← add_mul, hab, one_mul]
          dsimp only [w]; nlinarith [hmid_gt r]
        have hw2 : w < bd r.succ := by
          have : bd r.succ = a * bd r.succ + b * bd r.succ := by
            rw [← add_mul, hab, one_mul]
          dsimp only [w]; nlinarith [hmid_lt r]
        have hfw : f w = 0 := by
          rw [haff t (mid r) a b hab]
          dsimp only [a, b]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
          have hnum : -f (mid r) * f t + f t * f (mid r) = 0 := by ring
          rw [hnum, zero_div]
        exact hno w hw1 hw2 (Ls.get i) hL' hfw
    exact decide_eq_decide.2 hsame
  have hsplit_eq : splitSet = Finset.univ.image φ := by
    ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hφ_surj σ, fun ⟨r, hr⟩ => hr ▸ hφ_mem r⟩
  have hsplit_card : splitSet.card = m + 1 := by
    rw [hsplit_eq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  rw [hcard_step, hsplit_card]
  dsimp only [m]
  rw [hts_len, hT_card]
  omega

private lemma realized_list_simple (Ls : List SimpLine)
    (huniq : ∀ i j : Fin Ls.length, i ≠ j → ∀ p q : ℝ × ℝ, p ∈ openSimp → q ∈ openSimp →
      (Ls.get i).fn p = 0 → (Ls.get j).fn p = 0 →
      (Ls.get i).fn q = 0 → (Ls.get j).fn q = 0 → p = q)
    (hsimple : ∀ p ∈ openSimp, ∀ i j k : Fin Ls.length, i ≠ j → i ≠ k → j ≠ k →
      ¬ ((Ls.get i).fn p = 0 ∧ (Ls.get j).fn p = 0 ∧ (Ls.get k).fn p = 0)) :
    (realized Ls).card = 1 + Ls.length +
      ({p ∈ openSimp | ∃ i j : Fin Ls.length, i ≠ j ∧
        (Ls.get i).fn p = 0 ∧ (Ls.get j).fn p = 0}).ncard := by
  induction Ls with
  | nil =>
    rw [realized_nil]
    have hempty : ({p ∈ openSimp | ∃ i j : Fin ([] : List SimpLine).length, i ≠ j ∧
        (([] : List SimpLine).get i).fn p = 0 ∧ (([] : List SimpLine).get j).fn p = 0}) = ∅ := by
      ext p; simp
    rw [hempty, Set.ncard_empty]
    simp
  | cons L Ls ih =>
    have huniq_head : ∀ L' ∈ Ls, ∀ p q : ℝ × ℝ, p ∈ openSimp → q ∈ openSimp →
        L.fn p = 0 → L'.fn p = 0 → L.fn q = 0 → L'.fn q = 0 → p = q := by
      intro L' hL' p q hp hq hp1 hp2 hq1 hq2
      rcases List.mem_iff_get.1 hL' with ⟨j, rfl⟩
      exact huniq 0 j.succ (Fin.succ_ne_zero j).symm p q hp hq hp1 hp2 hq1 hq2
    have huniq_tail : ∀ i j : Fin Ls.length, i ≠ j → ∀ p q : ℝ × ℝ, p ∈ openSimp → q ∈ openSimp →
        (Ls.get i).fn p = 0 → (Ls.get j).fn p = 0 →
        (Ls.get i).fn q = 0 → (Ls.get j).fn q = 0 → p = q := by
      intro i j hij p q hp hq hp1 hp2 hq1 hq2
      exact huniq i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) p q hp hq hp1 hp2 hq1 hq2
    have hsimple_tail : ∀ p ∈ openSimp, ∀ i j k : Fin Ls.length, i ≠ j → i ≠ k → j ≠ k →
        ¬ ((Ls.get i).fn p = 0 ∧ (Ls.get j).fn p = 0 ∧ (Ls.get k).fn p = 0) := by
      intro p hp i j k hij hik hjk
      exact hsimple p hp i.succ j.succ k.succ
        (fun h => hij (Fin.succ_injective _ h))
        (fun h => hik (Fin.succ_injective _ h))
        (fun h => hjk (Fin.succ_injective _ h))
    rw [realized_cons_card L Ls huniq_head, ih huniq_tail hsimple_tail]
    set S_tail : Set (ℝ × ℝ) := {p ∈ openSimp | ∃ i j : Fin Ls.length, i ≠ j ∧
        (Ls.get i).fn p = 0 ∧ (Ls.get j).fn p = 0}
    set S_all : Set (ℝ × ℝ) := {p ∈ openSimp | ∃ i j : Fin (L :: Ls).length, i ≠ j ∧
        ((L :: Ls).get i).fn p = 0 ∧ ((L :: Ls).get j).fn p = 0}
    have hfin_cross : (crossPts L Ls).Finite := by
      have hsub : crossPts L Ls ⊆ ⋃ L' ∈ Ls, {p ∈ openSimp | L.fn p = 0 ∧ L'.fn p = 0} := by
        rintro p ⟨hp, hpL, L', hL', hpL'⟩; exact Set.mem_biUnion hL' ⟨hp, hpL, hpL'⟩
      exact Set.Finite.subset (Ls.finite_toSet.biUnion fun L' hL' =>
        Set.Subsingleton.finite fun p hp q hq =>
          huniq_head L' hL' p q hp.1 hq.1 hp.2.1 hp.2.2 hq.2.1 hq.2.2) hsub
    have hfin_tail : S_tail.Finite := by
      have hsub : S_tail ⊆ ⋃ (p : Fin Ls.length × Fin Ls.length), ⋃ (_ : p.1 ≠ p.2),
          {q ∈ openSimp | (Ls.get p.1).fn q = 0 ∧ (Ls.get p.2).fn q = 0} := by
        rintro q ⟨hq, i, j, hij, hi, hj⟩
        exact Set.mem_iUnion.2 ⟨(i, j), Set.mem_iUnion.2 ⟨hij, ⟨hq, hi, hj⟩⟩⟩
      refine Set.Finite.subset (Set.finite_iUnion fun p => Set.finite_iUnion fun hp => ?_) hsub
      exact Set.Subsingleton.finite fun x hx y hy =>
        huniq_tail p.1 p.2 hp x y hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2
    have hdisj : Disjoint S_tail (crossPts L Ls) := by
      rw [Set.disjoint_left]
      rintro p ⟨hp, i, j, hij, hi, hj⟩ ⟨_, hpL, _, _, _⟩
      exact hsimple p hp 0 i.succ j.succ
        (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
        (fun h => hij (Fin.succ_injective _ h)) ⟨hpL, hi, hj⟩
    have hunion : S_all = S_tail ∪ crossPts L Ls := by
      ext p
      constructor
      · rintro ⟨hp, i, j, hij, hi, hj⟩
        refine Fin.cases ?_ (fun i' => ?_) i hi hij
        · intro hi0 hij0
          refine Fin.cases (fun _ h0 => absurd rfl h0) (fun j' hj' _ => ?_) j hj hij0
          exact Or.inr ⟨hp, hi0, Ls.get j', List.get_mem Ls j', hj'⟩
        · intro hi' hij'
          refine Fin.cases ?_ (fun j' hj' hij'' => ?_) j hj hij'
          · intro hj0 _
            exact Or.inr ⟨hp, hj0, Ls.get i', List.get_mem Ls i', hi'⟩
          · exact Or.inl ⟨hp, i', j', fun h => hij'' (congrArg Fin.succ h), hi', hj'⟩
      · rintro (⟨hp, i, j, hij, hi, hj⟩ | ⟨hp, hpL, L', hL', hpL'⟩)
        · exact ⟨hp, i.succ, j.succ, fun h => hij (Fin.succ_injective _ h), hi, hj⟩
        · rcases List.mem_iff_get.1 hL' with ⟨j, rfl⟩
          exact ⟨hp, 0, j.succ, (Fin.succ_ne_zero j).symm, hpL, hpL'⟩
    rw [hunion, Set.ncard_union_eq hdisj hfin_tail hfin_cross, List.length_cons]
    omega

private lemma card_connectedComponents_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) :
    Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  have heq : Nonempty (ConnectedComponents X ≃ ConnectedComponents Y) := by
    let fwd : ConnectedComponents X → ConnectedComponents Y :=
      Quotient.lift (fun x => ConnectedComponents.mk (h x)) fun x y hxy => by
        have hmem : x ∈ connectedComponent y := by
          have : ConnectedComponents.mk x = ConnectedComponents.mk y := Quotient.sound hxy
          exact ConnectedComponents.coe_eq_coe'.1 this
        have hpre : IsPreconnected (h '' connectedComponent y) :=
          isPreconnected_connectedComponent.image h h.continuous.continuousOn
        have hsub : h '' connectedComponent y ⊆ connectedComponent (h y) :=
          hpre.subset_connectedComponent ⟨y, mem_connectedComponent, rfl⟩
        exact ConnectedComponents.coe_eq_coe'.2 (hsub ⟨x, hmem, rfl⟩)
    let bwd : ConnectedComponents Y → ConnectedComponents X :=
      Quotient.lift (fun y => ConnectedComponents.mk (h.symm y)) fun x y hxy => by
        have hmem : x ∈ connectedComponent y := by
          have : ConnectedComponents.mk x = ConnectedComponents.mk y := Quotient.sound hxy
          exact ConnectedComponents.coe_eq_coe'.1 this
        have hpre : IsPreconnected (h.symm '' connectedComponent y) :=
          isPreconnected_connectedComponent.image h.symm h.symm.continuous.continuousOn
        have hsub : h.symm '' connectedComponent y ⊆ connectedComponent (h.symm y) :=
          hpre.subset_connectedComponent ⟨y, mem_connectedComponent, rfl⟩
        exact ConnectedComponents.coe_eq_coe'.2 (hsub ⟨x, hmem, rfl⟩)
    refine ⟨⟨fwd, bwd, ?_, ?_⟩⟩
    · intro c; induction c using Quotient.ind with | _ x =>
      change ConnectedComponents.mk (h.symm (h x)) = ConnectedComponents.mk x
      rw [h.symm_apply_apply]
    · intro c; induction c using Quotient.ind with | _ y =>
      change ConnectedComponents.mk (h (h.symm y)) = ConnectedComponents.mk y
      rw [h.apply_symm_apply]
  exact Nat.card_congr heq.some

private lemma regionCount_of_simple (n : ℕ) (hsimple : OnlySimpleIntersections n) :
    regionCount n = 3 * n ^ 2 + 1 := by
  let edges : List (Fin n × Fin 3) := (Finset.univ : Finset (Fin n × Fin 3)).toList
  have hedges_nodup : edges.Nodup := Finset.nodup_toList _
  have hedges_mem : ∀ e : Fin n × Fin 3, e ∈ edges := fun e => Finset.mem_toList.2 (Finset.mem_univ e)
  have hedges_len : edges.length = 3 * n := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  let Ls : List SimpLine := edges.map (edgeLine n)
  have hLs_len : Ls.length = 3 * n := by rw [List.length_map, hedges_len]
  have hmem_iff : ∀ p : ℝ × ℝ, p ∈ complement n ↔ toSimp p ∈ compOf Ls := by
    intro p
    simp only [complement, compOf, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, not_exists]
    constructor
    · rintro ⟨hp, hall⟩
      have hqs : toSimp p ∈ openSimp := (toSimp_mem_openSimp_iff p).2 hp
      refine ⟨hqs, fun L hL => ?_⟩
      rcases List.mem_map.1 hL with ⟨e, _, rfl⟩
      intro h0
      have hse := (edgeLine_fn_zero_iff n e (toSimp p) hqs).1 h0
      exact hall e ((toSimp_mem_innerEdge_iff n e.1 e.2 p).1 hse)
    · rintro ⟨hqs, hall⟩
      have hp : p ∈ openTri := (toSimp_mem_openSimp_iff p).1 hqs
      refine ⟨hp, fun e he => ?_⟩
      exact hall (edgeLine n e) (List.mem_map_of_mem (hedges_mem e))
        ((edgeLine_fn_zero_iff n e (toSimp p) hqs).2 ((toSimp_mem_innerEdge_iff n e.1 e.2 p).2 he))
  have hcont_to : Continuous toSimp := by unfold toSimp; fun_prop
  have hcont_from : Continuous fromSimp := by unfold fromSimp; fun_prop
  let hhomeo : complement n ≃ₜ compOf Ls :=
    { toFun := fun x => ⟨toSimp x.1, (hmem_iff x.1).1 x.2⟩
      invFun := fun y => ⟨fromSimp y.1, (hmem_iff (fromSimp y.1)).2 (by rw [toSimp_fromSimp]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (fromSimp_toSimp x.1)
      right_inv := fun y => Subtype.ext (toSimp_fromSimp y.1)
      continuous_toFun := (hcont_to.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hcont_from.comp continuous_subtype_val).subtype_mk _ }
  unfold regionCount
  rw [card_connectedComponents_homeomorph hhomeo, card_connectedComponents_eq_realized Ls]
  have hget_edge : ∀ i : Fin Ls.length,
      Ls.get i = edgeLine n (edges.get (i.cast (List.length_map _))) := by
    intro i; simp [Ls]
  have hedge_inj : Function.Injective (fun i : Fin Ls.length =>
      edges.get (i.cast (List.length_map _))) := by
    intro i j h
    have hcast : i.cast (List.length_map _) = j.cast (List.length_map _) :=
      (List.Nodup.get_inj_iff hedges_nodup).1 h
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  have huniq : ∀ i j : Fin Ls.length, i ≠ j → ∀ p q : ℝ × ℝ, p ∈ openSimp → q ∈ openSimp →
      (Ls.get i).fn p = 0 → (Ls.get j).fn p = 0 →
      (Ls.get i).fn q = 0 → (Ls.get j).fn q = 0 → p = q := by
    intro i j hij p q hp hq hp1 hp2 hq1 hq2
    rw [hget_edge i, edgeLine_fn_zero_iff n _ p hp] at hp1
    rw [hget_edge j, edgeLine_fn_zero_iff n _ p hp] at hp2
    rw [hget_edge i, edgeLine_fn_zero_iff n _ q hq] at hq1
    rw [hget_edge j, edgeLine_fn_zero_iff n _ q hq] at hq2
    exact distinct_edges_inter_at_most_one n _ _ (fun h => hij (hedge_inj h)) p q hp hq hp1 hp2 hq1 hq2
  have hsimpleL : ∀ p ∈ openSimp, ∀ i j k : Fin Ls.length, i ≠ j → i ≠ k → j ≠ k →
      ¬ ((Ls.get i).fn p = 0 ∧ (Ls.get j).fn p = 0 ∧ (Ls.get k).fn p = 0) := by
    intro p hp i j k hij hik hjk ⟨hi, hj, hk⟩
    rw [hget_edge i, edgeLine_fn_zero_iff n _ p hp] at hi
    rw [hget_edge j, edgeLine_fn_zero_iff n _ p hp] at hj
    rw [hget_edge k, edgeLine_fn_zero_iff n _ p hp] at hk
    have hi' : fromSimp p ∈ innerEdge n (edges.get (i.cast (List.length_map _))).1
        (edges.get (i.cast (List.length_map _))).2 := by
      rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact hi
    have hj' : fromSimp p ∈ innerEdge n (edges.get (j.cast (List.length_map _))).1
        (edges.get (j.cast (List.length_map _))).2 := by
      rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact hj
    have hk' : fromSimp p ∈ innerEdge n (edges.get (k.cast (List.length_map _))).1
        (edges.get (k.cast (List.length_map _))).2 := by
      rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact hk
    exact hsimple (fromSimp p) _ _ _
      (fun h => hij (hedge_inj h)) (fun h => hik (hedge_inj h)) (fun h => hjk (hedge_inj h))
      ⟨hi', hj', hk'⟩
  rw [realized_list_simple Ls huniq hsimpleL]
  have hinter_eq : {p ∈ openSimp | ∃ i j : Fin Ls.length, i ≠ j ∧
      (Ls.get i).fn p = 0 ∧ (Ls.get j).fn p = 0} = Set.range (@interPt n) := by
    ext p
    constructor
    · rintro ⟨hp, i, j, hij, hi, hj⟩
      rw [hget_edge i, edgeLine_fn_zero_iff n _ p hp] at hi
      rw [hget_edge j, edgeLine_fn_zero_iff n _ p hp] at hj
      rcases exists_interIdx_of_openSimp n p hp _ _ (fun h => hij (hedge_inj h)) hi hj with ⟨idx, rfl, _⟩
      exact ⟨idx, rfl⟩
    · rintro ⟨idx, rfl⟩
      have hp := interPt_mem_openSimp idx
      have he := interPt_mem_edges idx
      rcases List.mem_iff_get.1 (hedges_mem (interEdge1 idx)) with ⟨i₁, hi₁⟩
      rcases List.mem_iff_get.1 (hedges_mem (interEdge2 idx)) with ⟨i₂, hi₂⟩
      let j₁ : Fin Ls.length := i₁.cast (List.length_map _).symm
      let j₂ : Fin Ls.length := i₂.cast (List.length_map _).symm
      refine ⟨hp, j₁, j₂, ?_, ?_, ?_⟩
      · intro h
        apply interEdge1_ne_interEdge2 idx
        rw [← hi₁, ← hi₂]
        have : i₁ = i₂ := Fin.ext (by simpa [j₁, j₂] using congrArg Fin.val h)
        rw [this]
      · rw [hget_edge j₁, edgeLine_fn_zero_iff n _ _ hp]
        have hj1 : j₁.cast (List.length_map _) = i₁ := Fin.ext rfl
        rw [hj1, hi₁]
        exact he.1
      · rw [hget_edge j₂, edgeLine_fn_zero_iff n _ _ hp]
        have hj2 : j₂.cast (List.length_map _) = i₂ := Fin.ext rfl
        rw [hj2, hi₂]
        exact he.2
  rw [hinter_eq, hLs_len, Set.ncard_range_of_injective (interPt_injective_of_simple n hsimple),
      Nat.card_eq_fintype_card, card_interIdx]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma not_simple_of_mod_three (n : ℕ) (h3 : 3 < n) (hmod : (n + 1) % 3 = 0) :
    ¬ OnlySimpleIntersections n := by
  intro hsimple
  set m := (n + 1) / 3
  have hnm : n + 1 = 3 * m := by dsimp only [m]; omega
  have hm2 : 2 ≤ m := by omega
  let k₁ : Fin n := ⟨0, by omega⟩
  let k₂ : Fin n := ⟨2 * m - 2, by omega⟩
  let k₃ : Fin n := ⟨2 * m - 1, by omega⟩
  have h12 : k₁ < k₂ := by show 0 < 2 * m - 2; omega
  set q := pt00 n k₁ k₂
  have hop : q ∈ openSimp := pt00_mem_openSimp n k₁ k₂
  have hq12 := pt00_mem_edges n k₁ k₂
  have hq3 : q ∈ simpEdge n k₃ 2 := by
    rw [mem_simpEdge_two_openSimp_iff n k₃ q hop]
    simp only [q, pt00]
    have hs1 : param n k₁ = 1 / ((3 * m : ℕ) : ℝ) := by
      simp [param, k₁, hnm]
    have hs2 : param n k₂ = ((2 * m - 1 : ℕ) : ℝ) / ((3 * m : ℕ) : ℝ) := by
      have h2m : 2 * m - 2 + 1 = 2 * m - 1 := by omega
      simp [param, k₂, hnm, h2m]
    have hs3 : param n k₃ = (2 : ℝ) / 3 := by
      have h2m : 2 * m - 1 + 1 = 2 * m := by omega
      simp only [param, k₃, hnm, h2m]
      have hmpos : (m : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hmpos]
    rw [hs1, hs2, hs3]
    have hden0 : ((3 * m : ℕ) : ℝ) ≠ 0 := by positivity
    have h2m_cast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      have hle : 1 ≤ 2 * m := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [h2m_cast]
    push_cast at hden0 ⊢
    field_simp [hden0]
    ring
  have hp1 : fromSimp q ∈ innerEdge n k₁ 0 := by
    rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact hq12.1
  have hp2 : fromSimp q ∈ innerEdge n k₂ 0 := by
    rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact hq12.2
  have hp3 : fromSimp q ∈ innerEdge n k₃ 2 := by
    rw [← toSimp_mem_innerEdge_iff, toSimp_fromSimp]; exact hq3
  have he12 : (k₁, (0 : Fin 3)) ≠ (k₂, (0 : Fin 3)) := fun h =>
    ne_of_lt h12 (congrArg Prod.fst h)
  have he13 : (k₁, (0 : Fin 3)) ≠ (k₃, (2 : Fin 3)) := fun h => by
    have := congrArg Prod.snd h; simp at this
  have he23 : (k₂, (0 : Fin 3)) ≠ (k₃, (2 : Fin 3)) := fun h => by
    have := congrArg Prod.snd h; simp at this
  exact hsimple (fromSimp q) (k₁, 0) (k₂, 0) (k₃, 2) he12 he13 he23 ⟨hp1, hp2, hp3⟩

end OEISA356984

theorem OMA.solution : type_of% @OMA.S_oeis_a356984.main :=
  ⟨OEISA356984.regionCount_of_simple, OEISA356984.not_simple_of_mod_three⟩
