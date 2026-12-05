import OMAStatements.S_mo_41068
import Mathlib

/-!
Disproof of the conjecture of MathOverflow 41068 as formalized.

Counterexample: the closed half-space `H = {v | 0 ≤ v 0}` of the real Hilbert space of
square-summable sequences. It is complete (closed in a complete space) and connected (convex).

Packing-homogeneity: for `x y` in `H` the map `v ↦ y + shift (v - x)`, where `shift` is the right
shift of sequences, is a distance-preserving self-map of `H` taking `x` to `y`. Since `H` is
convex, two open balls of radius `r` in `H` are disjoint iff their centers are at distance at
least `2 * r`, so this map carries packings at `x` to packings at `y` of the same cardinality.

Not homogeneous: no isometry takes the interior point `e0` to the boundary point `0`. Otherwise
let `a` be the preimage of `e0`; it is at distance `1` from `e0`, so its mirror image
`b = 2 e0 - a` also lies in `H`; the image `q` of `b` satisfies `‖q‖ = 1`, `‖q - e0‖ = 2`,
so `q = -e0` by the parallelogram law, which is not in `H`.
-/

namespace OMA.P_mo_41068

open OMA.S_mo_41068

/-- The real Hilbert space of square-summable sequences. -/
abbrev E : Type := lp (fun _ : ℕ => ℝ) 2

/-- The closed half-space. -/
def H : Set E := {v | 0 ≤ v 0}

/-- The counterexample space. -/
abbrev M : Type := ↥H

lemma two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-- Right shift of a sequence. -/
def shiftFun (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => v n

lemma shift_mem (v : E) : Memℓp (shiftFun v) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have h := (memℓp_gen_iff two_toReal_pos).1 v.2
  exact (summable_nat_add_iff 1).1 (by simpa [shiftFun] using h)

/-- Right shift on the Hilbert space. -/
def shift (v : E) : E := ⟨shiftFun v, shift_mem v⟩

lemma shift_apply_zero (v : E) : shift v 0 = 0 := rfl

lemma shift_apply_succ (v : E) (n : ℕ) : shift v (n + 1) = v n := rfl

lemma shift_zero : shift 0 = 0 := by
  ext n
  cases n with
  | zero => rfl
  | succ n => simp [shift_apply_succ]

lemma norm_shift_sub (u v : E) : ‖shift u - shift v‖ = ‖u - v‖ := by
  have h1 := lp.norm_rpow_eq_tsum two_toReal_pos (shift u - shift v)
  have h2 := lp.norm_rpow_eq_tsum two_toReal_pos (u - v)
  have hs : Summable fun n => ‖(shift u - shift v) n‖ ^ (2 : ENNReal).toReal :=
    (memℓp_gen_iff two_toReal_pos).1 (shift u - shift v).2
  rw [hs.tsum_eq_zero_add] at h1
  have e : ∀ n, ‖(shift u - shift v) (n + 1)‖ ^ (2 : ENNReal).toReal
      = ‖(u - v) n‖ ^ (2 : ENNReal).toReal := by
    intro n
    simp [lp.coeFn_sub, shift_apply_succ]
  have e0 : ‖(shift u - shift v) 0‖ ^ (2 : ENNReal).toReal = 0 := by
    simp [lp.coeFn_sub, shift_apply_zero]
  rw [e0, zero_add, tsum_congr e, ← h2] at h1
  have h3 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h3, Real.rpow_two, Real.rpow_two] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

lemma convex_H : Convex ℝ H := by
  intro u hu v hv a b ha hb _
  show 0 ≤ (a • u + b • v) 0
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

lemma abs_apply_sub_le (u v : E) : |u 0 - v 0| ≤ ‖u - v‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (u - v) 0
  simpa [lp.coeFn_sub] using h

lemma continuous_eval : Continuous fun v : E => v 0 := by
  have h : LipschitzWith 1 fun v : E => v 0 := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, dist_eq_norm]
    simpa using abs_apply_sub_le u v
  exact h.continuous

lemma isClosed_H : IsClosed H := isClosed_le continuous_const continuous_eval

instance : CompleteSpace M := isClosed_H.completeSpace_coe

instance : ConnectedSpace M :=
  isConnected_iff_connectedSpace.1
    (convex_H.isConnected ⟨0, by simp [H]⟩)

/-- In the half-space, open balls of radius `r` are disjoint iff the centers are `2 r` apart. -/
lemma disj_iff (c c' : M) {r : ℝ} (hr : 0 < r) :
    Disjoint (Metric.ball c r) (Metric.ball c' r) ↔ 2 * r ≤ dist c c' := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    let m : M := ⟨midpoint ℝ (c : E) c', convex_H.midpoint_mem c.2 c'.2⟩
    have hcc : dist (c : E) (c' : E) < 2 * r := hlt
    have h1 : m ∈ Metric.ball c r := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      show dist (midpoint ℝ (c : E) c') c < r
      rw [dist_midpoint_left]
      norm_num
      linarith
    have h2 : m ∈ Metric.ball c' r := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      show dist (midpoint ℝ (c : E) c') c' < r
      rw [dist_midpoint_right]
      norm_num
      linarith
    exact Set.disjoint_left.1 h h1 h2
  · intro h
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [Metric.mem_ball] at hz hz'
    have := dist_triangle_left c c' z
    linarith

/-- A distance-preserving self-map of the half-space taking `x` to `y`. -/
noncomputable def emb (x y : M) (v : M) : M :=
  ⟨(y : E) + shift ((v : E) - x), by
    show 0 ≤ ((y : E) + shift ((v : E) - x)) 0
    simp only [lp.coeFn_add, Pi.add_apply, shift_apply_zero, add_zero]
    exact y.2⟩

lemma emb_dist (x y v w : M) : dist (emb x y v) (emb x y w) = dist v w := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  show ‖((y : E) + shift ((v : E) - x)) - ((y : E) + shift ((w : E) - x))‖ = _
  rw [add_sub_add_left_eq_sub, norm_shift_sub]
  congr 1
  abel

lemma emb_self (x y : M) : emb x y x = y := by
  apply Subtype.ext
  show (y : E) + shift ((x : E) - x) = y
  rw [sub_self, shift_zero, add_zero]

lemma emb_injective (x y : M) : Function.Injective (emb x y) := by
  intro v w h
  have := emb_dist x y v w
  rw [h, dist_self] at this
  exact dist_eq_zero.1 this.symm

lemma packing_le (x y : M) (R r : ℝ) (hr : 0 < r) :
    packing M x R r ≤ packing M y R r := by
  unfold packing
  apply iSup_le
  rintro ⟨C, hC, hd⟩
  have hsub : emb x y '' C ⊆ Metric.ball y R := by
    rintro _ ⟨c, hc, rfl⟩
    have := hC hc
    rw [Metric.mem_ball] at this ⊢
    have h2 := emb_dist x y c x
    rw [emb_self] at h2
    rw [h2]
    exact this
  have hdis : (emb x y '' C).PairwiseDisjoint (fun c => Metric.ball c r) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne
    have hne' : c ≠ c' := fun h => hne (by rw [h])
    have h1 : Disjoint (Metric.ball c r) (Metric.ball c' r) := hd hc hc' hne'
    show Disjoint (Metric.ball (emb x y c) r) (Metric.ball (emb x y c') r)
    rw [disj_iff _ _ hr] at h1 ⊢
    rw [emb_dist]
    exact h1
  have hcard : (emb x y '' C).encard = C.encard := (emb_injective x y).encard_image C
  show C.encard ≤ _
  rw [← hcard]
  exact le_iSup
    (fun C : {C : Set M // C ⊆ Metric.ball y R ∧
      C.PairwiseDisjoint (fun c => Metric.ball c r)} => (C : Set M).encard)
    ⟨emb x y '' C, hsub, hdis⟩

/-- The unit vector in direction 0. -/
noncomputable def e0 : E := lp.single 2 0 (1 : ℝ)

lemma e0_apply : e0 0 = 1 :=
  lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 0 (1 : ℝ)

lemma norm_e0 : ‖e0‖ = 1 := by
  rw [e0, lp.norm_single (by norm_num)]
  simp

lemma not_homogeneous : ¬ ∀ x y : M, ∃ e : M ≃ᵢ M, e x = y := by
  intro h
  let yi : M := ⟨e0, by show 0 ≤ e0 0; rw [e0_apply]; norm_num⟩
  let z : M := ⟨0, by simp [H]⟩
  obtain ⟨e, he⟩ := h yi z
  let a : M := e.symm yi
  have hea : e a = yi := e.apply_symm_apply yi
  have hyz : dist yi z = 1 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    show ‖e0 - 0‖ = 1
    rw [sub_zero, norm_e0]
  have ha : dist a yi = 1 := by
    rw [← e.dist_eq a yi, hea, he, hyz]
  have haE : ‖(a : E) - e0‖ = 1 := by
    rw [← dist_eq_norm]
    exact ha
  have hcoord : (a : E) 0 ≤ 2 := by
    have h1 := abs_apply_sub_le (a : E) e0
    rw [haE, e0_apply] at h1
    have := (abs_le.1 h1).2
    linarith
  let b : M := ⟨(2 : ℝ) • e0 - (a : E), by
    show 0 ≤ ((2 : ℝ) • e0 - (a : E)) 0
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0_apply]
    linarith⟩
  have hb1 : dist b yi = 1 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    show ‖(2 : ℝ) • e0 - (a : E) - e0‖ = 1
    have : (2 : ℝ) • e0 - (a : E) - e0 = -((a : E) - e0) := by
      rw [two_smul]; abel
    rw [this, norm_neg, haE]
  have hb2 : dist b a = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    show ‖(2 : ℝ) • e0 - (a : E) - (a : E)‖ = 2
    have : (2 : ℝ) • e0 - (a : E) - (a : E) = (-2 : ℝ) • ((a : E) - e0) := by
      rw [two_smul, neg_smul, two_smul]; abel
    rw [this, norm_smul, haE]
    norm_num
  let q : M := e b
  have hq1 : ‖(q : E)‖ = 1 := by
    have h1 : dist q z = 1 := by
      rw [← he, e.dist_eq, hb1]
    rw [Subtype.dist_eq, dist_eq_norm] at h1
    have h2 : ‖(q : E) - 0‖ = 1 := h1
    rwa [sub_zero] at h2
  have hq2 : ‖(q : E) - e0‖ = 2 := by
    have h1 : dist q yi = 2 := by
      rw [← hea, e.dist_eq, hb2]
    rw [Subtype.dist_eq, dist_eq_norm] at h1
    exact h1
  have hpar := parallelogram_law_with_norm ℝ (q : E) e0
  rw [hq1, hq2, norm_e0] at hpar
  have hz : ‖(q : E) + e0‖ = 0 := by
    have : ‖(q : E) + e0‖ * ‖(q : E) + e0‖ = 0 := by linarith
    exact mul_self_eq_zero.1 this
  have hz' : (q : E) + e0 = 0 := norm_eq_zero.1 hz
  have hq0 : ((q : E) + e0) 0 = 0 := by rw [hz']; rfl
  rw [lp.coeFn_add, Pi.add_apply, e0_apply] at hq0
  have hqm : 0 ≤ (q : E) 0 := q.2
  linarith

end OMA.P_mo_41068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41068.main) := by
  intro h
  apply OMA.P_mo_41068.not_homogeneous
  apply h OMA.P_mo_41068.M
  intro x y R r _ hr
  exact le_antisymm (OMA.P_mo_41068.packing_le x y R r hr)
    (OMA.P_mo_41068.packing_le y x R r hr)
