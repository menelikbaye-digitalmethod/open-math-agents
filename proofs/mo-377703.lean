import OMAStatements.S_mo_377703

/-!
# mo-377703: a minimum spanning tree need not lie in any minimum weight triangulation

Four points in convex position: `A = (-10, 0)`, `B = (9, 7)`, `C = (10, 0)`, `D = (9, -7)`, with
`AC = 20`, `BD = 14`, `AB = AD = √410 > 20` and `BC = CD = √50 < 7.1`.

* The unique minimum spanning tree is `{AC, BC, CD}` (`T_isMST`, `mst_unique`). Any spanning tree
  has an edge at `A` (length ≥ 20, with equality only for `AC`) and two more edges (each at least
  `√50`, with equality only for `BC`, `CD`).
* The triangulations are the four sides plus one diagonal; the diagonals `AC` and `BD` cross at
  `(9, 0)`. The unique minimum weight triangulation uses `BD` (`M_isMWT`, `mwt_unique`).
* So the only MST and the only MWT share `2 < n - 1 = 3` edges, however ties are broken.
  Crossing facts use the segment-orientation library reused from mo-371803, with integer
  certificates checked by `decide`.
-/

namespace Sol377703

open Set OMA.S_mo_377703

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)`. -/
def pt2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

@[simp] lemma pt2_apply_zero (a b : ℝ) : pt2 a b 0 = a := by simp [pt2]
@[simp] lemma pt2_apply_one (a b : ℝ) : pt2 a b 1 = b := by simp [pt2]

/-! ### Segment-orientation library (proved for mo-371803; reused) -/


/-- Twice the signed area of the triangle `x y z`. -/
def orient (x y z : E2) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

/-- Segments strictly on the same side of the other segment's line are disjoint. -/
lemma orient_comb (a b c d : E2) (r s : ℝ) (hrs : r + s = 1) :
    orient a b (r • c + s • d) = r * orient a b c + s * orient a b d := by
  obtain rfl : s = 1 - r := by linarith
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma orient_on_seg (a b : E2) (r s : ℝ) (hrs : r + s = 1) :
    orient a b (r • a + s • b) = 0 := by
  rw [orient_comb a b a b r s hrs]
  simp only [orient]
  ring

lemma seg_disjoint_of_orient {a b c d x : E2} (h : 0 < orient a b c * orient a b d)
    (hx1 : x ∈ segment ℝ a b) (hx2 : x ∈ segment ℝ c d) : False := by
  obtain ⟨p, q, -, -, hpq, rfl⟩ := hx1
  obtain ⟨r, s, hr, hs, hrs, hx⟩ := hx2
  have h0 := orient_on_seg a b p q hpq
  rw [← hx, orient_comb a b c d r s hrs] at h0
  set A := orient a b c
  set B := orient a b d
  have e1 : (r * A + s * B) * A = 0 := by rw [h0]; ring
  have e2 : (r * A + s * B) * B = 0 := by rw [h0]; ring
  nlinarith [mul_nonneg hr (sq_nonneg A), mul_nonneg hs (sq_nonneg B)]

/-- Two segments from `s` in non-parallel directions meet only at `s`. -/
lemma seg_meet_of_orient_ne {s o₁ o₂ x : E2} (h : orient s o₁ o₂ ≠ 0)
    (hx1 : x ∈ segment ℝ s o₁) (hx2 : x ∈ segment ℝ s o₂) : x = s := by
  obtain ⟨p, q, -, -, hpq, rfl⟩ := hx1
  obtain ⟨r, t, -, -, hrt, hx⟩ := hx2
  have e0 := congrArg (· 0) hx
  have e1 := congrArg (· 1) hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  obtain rfl : p = 1 - q := by linarith
  obtain rfl : r = 1 - t := by linarith
  have hq : q * orient s o₁ o₂ = 0 := by
    simp only [orient]
    linear_combination (o₂ 0 - s 0) * e1 - (o₂ 1 - s 1) * e0
  have hq0 : q = 0 := by
    rcases mul_eq_zero.mp hq with h' | h'
    · exact h'
    · exact absurd h' h
  subst hq0
  simp

def px : Fin 4 → ℤ := ![-10, 9, 10, 9]
def py : Fin 4 → ℤ := ![0, 7, 0, -7]

/-- `A = (-10, 0)`, `B = (9, 7)`, `C = (10, 0)`, `D = (9, -7)`. -/
def P (i : Fin 4) : E2 := pt2 (px i) (py i)

/-- Integer orientation of three of the points. -/
def zo (a b c : Fin 4) : ℤ := (px b - px a) * (py c - py a) - (py b - py a) * (px c - px a)

lemma orient_P (a b c : Fin 4) : orient (P a) (P b) (P c) = (zo a b c : ℝ) := by
  simp [orient, P, zo]

/-- The minimum spanning tree `{AC, BC, CD}`. -/
def T : Finset (Sym2 (Fin 4)) := {s(0, 2), s(1, 2), s(2, 3)}

/-- The minimum weight triangulation: the four sides and the diagonal `BD`. -/
def M : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 3)}

/-! ### Basic geometry (worker G) -/

lemma pxy_inj : ∀ i j : Fin 4, px i = px j → py i = py j → i = j := by decide

lemma P_injective : Function.Injective P := by
  intro i j h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [P, pt2_apply_zero, pt2_apply_one, Int.cast_inj] at h0 h1
  exact pxy_inj i j h0 h1

lemma orient_eq_zero_of_collinear {x y z : E2} (h : Collinear ℝ {x, y, z}) :
    orient x y z = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := x) (by simp)).mp h
  obtain ⟨r, hr⟩ := hv y (by simp)
  obtain ⟨t, ht⟩ := hv z (by simp)
  rw [hr, ht]
  simp only [orient, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma zo_ne : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c → zo a b c ≠ 0 := by decide

lemma P_general : GeneralPosition P := by
  intro a b c hab hbc hac hcol
  have h := orient_eq_zero_of_collinear hcol
  rw [orient_P] at h
  exact zo_ne a b c hab hbc hac (by exact_mod_cast h)

/-- The diagonals `AC` and `BD` cross, at `(9, 0)`. -/
lemma not_nonCrossing_of_diagonals {E : Finset (Sym2 (Fin 4))} (h1 : s(0, 2) ∈ E)
    (h2 : s(1, 3) ∈ E) : ¬ NonCrossing P E := by
  intro h
  have hx1 : pt2 9 0 ∈ segment ℝ (P 0) (P 2) := by
    refine ⟨1 / 20, 19 / 20, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [P, px, py]
    norm_num
  have hx2 : pt2 9 0 ∈ segment ℝ (P 1) (P 3) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [P, px, py]
    norm_num
  obtain ⟨v, hv1, hv2, -⟩ := h 0 2 1 3 h1 h2 (by decide) (pt2 9 0) hx1 hx2
  rcases hv1 with rfl | rfl <;> rcases hv2 with hv | hv <;> exact absurd hv (by decide)

/-! ### Edge lengths (worker L) -/

lemma dist_pt2 (a b c d : ℝ) :
    dist (pt2 a b) (pt2 c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma len_P (i j : Fin 4) :
    len P s(i, j) = Real.sqrt (((px i : ℝ) - px j) ^ 2 + ((py i : ℝ) - py j) ^ 2) := by
  simp only [len, Sym2.lift_mk, P, dist_pt2]

lemma len_AC : len P s(0, 2) = 20 := by
  rw [len_P, show ((px 0 : ℝ) - px 2) ^ 2 + ((py 0 : ℝ) - py 2) ^ 2 = (20 : ℝ) ^ 2 by
    simp [px, py]; norm_num]
  exact Real.sqrt_sq (by norm_num)
lemma len_BD : len P s(1, 3) = 14 := by
  rw [len_P, show ((px 1 : ℝ) - px 3) ^ 2 + ((py 1 : ℝ) - py 3) ^ 2 = (14 : ℝ) ^ 2 by
    simp [px, py]; norm_num]
  exact Real.sqrt_sq (by norm_num)
lemma len_AB : len P s(0, 1) = Real.sqrt 410 := by
  rw [len_P]
  congr 1
  simp [px, py]; norm_num
lemma len_AD : len P s(3, 0) = Real.sqrt 410 := by
  rw [len_P]
  congr 1
  simp [px, py]; norm_num
lemma len_BC : len P s(1, 2) = Real.sqrt 50 := by
  rw [len_P]
  congr 1
  simp [px, py]; norm_num
lemma len_CD : len P s(2, 3) = Real.sqrt 50 := by
  rw [len_P]
  congr 1
  simp [px, py]; norm_num
lemma sqrt410_gt : 20 < Real.sqrt 410 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num
lemma sqrt50_lt : Real.sqrt 50 < 7.1 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
lemma sqrt50_gt : 7 < Real.sqrt 50 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-! ### Non-crossing pairs (worker N) -/

/-- Every ordered pair of distinct non-loop edges other than the two diagonals is separated by
a line or shares a vertex with the other ends not on one line through it. -/
lemma N_cert : ∀ a b c d : Fin 4, (a ≠ b ∧ c ≠ d ∧ ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c) ∧
    ¬ ((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∧
    ¬ ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) →
    (0 < zo a b c * zo a b d ∨ 0 < zo c d a * zo c d b ∨
      (a = c ∧ zo a b d ≠ 0) ∨ (a = d ∧ zo a b c ≠ 0) ∨
      (b = c ∧ zo b a d ≠ 0) ∨ (b = d ∧ zo b a c ≠ 0)) := by
  decide

lemma N_pair_of_cert {p q r t : Fin 4}
    (h : 0 < zo p q r * zo p q t ∨ 0 < zo r t p * zo r t q ∨
      (p = r ∧ zo p q t ≠ 0) ∨ (p = t ∧ zo p q r ≠ 0) ∨
      (q = r ∧ zo q p t ≠ 0) ∨ (q = t ∧ zo q p r ≠ 0)) :
    ∀ x ∈ segment ℝ (P p) (P q), x ∈ segment ℝ (P r) (P t) →
      ∃ v, (v = p ∨ v = q) ∧ (v = r ∨ v = t) ∧ x = P v := by
  intro x h1 h2
  rcases h with h | h | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩
  · exact (seg_disjoint_of_orient (by rw [orient_P, orient_P]; exact_mod_cast h) h1 h2).elim
  · exact (seg_disjoint_of_orient (by rw [orient_P, orient_P]; exact_mod_cast h) h2 h1).elim
  · rw [← he] at h2
    exact ⟨p, Or.inl rfl, Or.inl he,
      seg_meet_of_orient_ne (by rw [orient_P]; exact_mod_cast h) h1 h2⟩
  · rw [← he, segment_symm] at h2
    exact ⟨p, Or.inl rfl, Or.inr he,
      seg_meet_of_orient_ne (by rw [orient_P]; exact_mod_cast h) h1 h2⟩
  · rw [← he] at h2
    rw [segment_symm] at h1
    exact ⟨q, Or.inr rfl, Or.inl he,
      seg_meet_of_orient_ne (by rw [orient_P]; exact_mod_cast h) h1 h2⟩
  · rw [← he, segment_symm] at h2
    rw [segment_symm] at h1
    exact ⟨q, Or.inr rfl, Or.inr he,
      seg_meet_of_orient_ne (by rw [orient_P]; exact_mod_cast h) h1 h2⟩

/-- Every set of non-loop edges not containing both diagonals is non-crossing. -/
lemma nonCrossing_of_no_both_diagonals (E : Finset (Sym2 (Fin 4))) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (h : ¬ (s(0, 2) ∈ E ∧ s(1, 3) ∈ E)) : NonCrossing P E := by
  intro a b c d hab hcd hne x hx1 hx2
  have hab' : a ≠ b := fun he => hE _ hab (Sym2.mk_isDiag_iff.mpr he)
  have hcd' : c ≠ d := fun he => hE _ hcd (Sym2.mk_isDiag_iff.mpr he)
  refine N_pair_of_cert (N_cert a b c d ⟨hab', hcd', ?_, ?_, ?_, ?_⟩) x hx1 hx2
  · rintro ⟨rfl, rfl⟩
    exact hne rfl
  · rintro ⟨rfl, rfl⟩
    exact hne Sym2.eq_swap
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      exact h ⟨by first | assumption | (rw [Sym2.eq_swap]; assumption),
        by first | assumption | (rw [Sym2.eq_swap]; assumption)⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      exact h ⟨by first | assumption | (rw [Sym2.eq_swap]; assumption),
        by first | assumption | (rw [Sym2.eq_swap]; assumption)⟩

/-! ### The minimum spanning tree (worker S) -/

/-- A walk between distinct vertices starts with an edge. -/
lemma exists_adj_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (_ : G.Walk u v), u ≠ v → ∃ w, G.Adj u w
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h _, _ => ⟨_, h⟩

/-- Every non-loop edge has length at least `√50`. -/
lemma len_ge_sqrt50 (e : Sym2 (Fin 4)) (he : ¬ e.IsDiag) : Real.sqrt 50 ≤ len P e := by
  induction e using Sym2.ind with
  | _ a b =>
    have h1 := sqrt410_gt
    have h2 := sqrt50_lt
    have h3 := sqrt50_gt
    fin_cases a <;> fin_cases b <;> simp only [Fin.reduceFinMk, Fin.isValue] at he ⊢ <;> simp at he <;>
      first
        | (rw [len_AC] <;> linarith) | (rw [Sym2.eq_swap, len_AC] <;> linarith)
        | (rw [len_BD] <;> linarith) | (rw [Sym2.eq_swap, len_BD] <;> linarith)
        | (rw [len_AB] <;> linarith) | (rw [Sym2.eq_swap, len_AB] <;> linarith)
        | (rw [len_AD] <;> linarith) | (rw [Sym2.eq_swap, len_AD] <;> linarith)
        | (rw [len_BC]) | (rw [Sym2.eq_swap, len_BC])
        | (rw [len_CD]) | (rw [Sym2.eq_swap, len_CD])

/-- Every edge at `A` has length at least `20`. -/
lemma len_ge_20 (w : Fin 4) (hw : (0 : Fin 4) ≠ w) : 20 ≤ len P s(0, w) := by
  have h1 := sqrt410_gt
  fin_cases w <;> simp only [Fin.reduceFinMk, Fin.isValue] at hw ⊢ <;> simp at hw <;>
    first
      | (rw [len_AC])
      | (rw [len_AB]; linarith)
      | (rw [Sym2.eq_swap, len_AD]; linarith)

lemma weight_T : weight P T = 20 + 2 * Real.sqrt 50 := by
  unfold weight T
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    len_AC, len_BC, len_CD]
  ring

lemma T_isMST : IsMST P T := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨2, fun w => ?_⟩
    fin_cases w
    · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; decide)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; decide)
  · rintro T' ⟨hdiag, hcard, hconn⟩
    obtain ⟨p⟩ := hconn.preconnected 0 1
    obtain ⟨w, hw⟩ := exists_adj_of_walk p (by decide)
    rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hw
    obtain ⟨hmem, hne⟩ := hw
    have h2 : (T'.erase s(0, w)).card = 2 := by
      rw [Finset.card_erase_of_mem hmem, hcard]
    obtain ⟨y, z, hyz, hyzeq⟩ := Finset.card_eq_two.mp h2
    have hy : y ∈ T' := Finset.mem_of_mem_erase (by rw [hyzeq]; simp)
    have hz : z ∈ T' := Finset.mem_of_mem_erase (by rw [hyzeq]; simp)
    have ly := len_ge_sqrt50 y (hdiag y hy)
    have lz := len_ge_sqrt50 z (hdiag z hz)
    have l0 := len_ge_20 w hne
    rw [weight_T]
    unfold weight
    rw [← Finset.add_sum_erase T' (len P) hmem, hyzeq, Finset.sum_pair hyz]
    linarith

/-! ### The minimum weight triangulation (worker W) -/

lemma W_len_nonneg (e : Sym2 (Fin 4)) : 0 ≤ len P e := by
  induction e using Sym2.ind with
  | h a b => simp only [len, Sym2.lift_mk]; exact dist_nonneg

lemma W_weight_mono {A B : Finset (Sym2 (Fin 4))} (h : A ⊆ B) : weight P A ≤ weight P B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ => W_len_nonneg e)

lemma W_weight_M : weight P M = 2 * Real.sqrt 410 + 2 * Real.sqrt 50 + 14 := by
  simp only [weight, M]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, len_AB, len_BC, len_CD, len_AD, len_BD]
  · ring
  all_goals decide

lemma W_weight_M2 :
    weight P {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)} =
      2 * Real.sqrt 410 + 2 * Real.sqrt 50 + 20 := by
  simp only [weight]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, len_AB, len_BC, len_CD, len_AD, len_AC]
  · ring
  all_goals decide

lemma M_isTriangulation : IsTriangulation P M := by
  have hM : ∀ e ∈ M, ¬ e.IsDiag := by decide
  refine ⟨hM, nonCrossing_of_no_both_diagonals M hM (by decide), ?_⟩
  intro e he heM
  induction e using Sym2.ind with
  | h i j =>
    fin_cases i <;> fin_cases j <;> first
      | exact absurd (by decide) he
      | exact absurd (by decide) heM
      | exact not_nonCrossing_of_diagonals (by decide) (by decide)

/-- Every non-loop edge other than `BC` and `CD` is longer than `√50`. -/
lemma U1_len_gt_sqrt50 (e : Sym2 (Fin 4)) (he : ¬ e.IsDiag) (h1 : e ≠ s(1, 2))
    (h2 : e ≠ s(2, 3)) : Real.sqrt 50 < len P e := by
  induction e using Sym2.ind with
  | _ a b =>
    have h3 := sqrt410_gt
    have h4 := sqrt50_lt
    have h5 := sqrt50_gt
    fin_cases a <;> fin_cases b <;> simp only [Fin.reduceFinMk, Fin.isValue] at he h1 h2 ⊢ <;>
      first
        | exact (he (by decide)).elim
        | exact (h1 (by decide)).elim
        | exact (h2 (by decide)).elim
        | (rw [len_AC]; linarith) | (rw [Sym2.eq_swap, len_AC]; linarith)
        | (rw [len_BD]; linarith) | (rw [Sym2.eq_swap, len_BD]; linarith)
        | (rw [len_AB]; linarith) | (rw [Sym2.eq_swap, len_AB]; linarith)
        | (rw [len_AD]; linarith) | (rw [Sym2.eq_swap, len_AD]; linarith)

/-- Every edge at `A` other than `AC` is longer than `20`. -/
lemma U1_len_gt_20 (w : Fin 4) (hw : (0 : Fin 4) ≠ w) (h2 : w ≠ 2) : 20 < len P s(0, w) := by
  have h1 := sqrt410_gt
  fin_cases w <;> simp only [Fin.reduceFinMk, Fin.isValue] at hw h2 ⊢ <;>
    first
      | exact (hw (by decide)).elim
      | exact (h2 (by decide)).elim
      | (rw [len_AB]; linarith)
      | (rw [Sym2.eq_swap, len_AD]; linarith)

lemma mst_unique (T' : Finset (Sym2 (Fin 4))) (h : IsMST P T') : T' = T := by
  obtain ⟨⟨hdiag, hcard, hconn⟩, hmin⟩ := h
  have hle := hmin T T_isMST.1
  rw [weight_T] at hle
  obtain ⟨p⟩ := hconn.preconnected 0 1
  obtain ⟨w, hw⟩ := exists_adj_of_walk p (by decide)
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hw
  obtain ⟨hmem, hne⟩ := hw
  have h2 : (T'.erase s(0, w)).card = 2 := by
    rw [Finset.card_erase_of_mem hmem, hcard]
  obtain ⟨y, z, hyz, hyzeq⟩ := Finset.card_eq_two.mp h2
  have hy : y ∈ T' := Finset.mem_of_mem_erase (by rw [hyzeq]; simp)
  have hz : z ∈ T' := Finset.mem_of_mem_erase (by rw [hyzeq]; simp)
  have ly := len_ge_sqrt50 y (hdiag y hy)
  have lz := len_ge_sqrt50 z (hdiag z hz)
  have l0 := len_ge_20 w hne
  have hsum : weight P T' = len P s(0, w) + (len P y + len P z) := by
    unfold weight
    rw [← Finset.add_sum_erase T' (len P) hmem, hyzeq, Finset.sum_pair hyz]
  have hlt := sqrt50_lt
  have hw2 : w = 2 := by
    by_contra hw2
    have := U1_len_gt_20 w hne hw2
    linarith
  have hyBC : y = s(1, 2) ∨ y = s(2, 3) := by
    by_contra hn
    rw [not_or] at hn
    have := U1_len_gt_sqrt50 y (hdiag y hy) hn.1 hn.2
    linarith
  have hzBC : z = s(1, 2) ∨ z = s(2, 3) := by
    by_contra hn
    rw [not_or] at hn
    have := U1_len_gt_sqrt50 z (hdiag z hz) hn.1 hn.2
    linarith
  subst hw2
  have hT' : T' = insert s(0, 2) {y, z} := by
    rw [← hyzeq, Finset.insert_erase hmem]
  rw [hT']
  rcases hyBC with rfl | rfl <;> rcases hzBC with rfl | rfl <;>
    first
      | exact absurd rfl hyz
      | decide

/-- A triangulation contains the four sides and at least one diagonal. -/
lemma U2_sides_diag (M' : Finset (Sym2 (Fin 4))) (hM' : IsTriangulation P M') :
    s(0, 1) ∈ M' ∧ s(1, 2) ∈ M' ∧ s(2, 3) ∈ M' ∧ s(3, 0) ∈ M' ∧
      (s(0, 2) ∈ M' ∨ s(1, 3) ∈ M') := by
  obtain ⟨hD, hNC, hMax⟩ := hM'
  have hnb : ¬ (s(0, 2) ∈ M' ∧ s(1, 3) ∈ M') := fun h =>
    not_nonCrossing_of_diagonals h.1 h.2 hNC
  have hins : ∀ e, ¬ e.IsDiag → ¬ (s(0, 2) ∈ insert e M' ∧ s(1, 3) ∈ insert e M') →
      e ∈ M' := by
    intro e he h
    by_contra hn
    refine hMax e he hn (nonCrossing_of_no_both_diagonals _ ?_ h)
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact he
    · exact hD f hf
  have side : ∀ e, ¬ e.IsDiag → e ≠ s(0, 2) → e ≠ s(1, 3) → e ∈ M' := by
    intro e he h1 h2
    refine hins e he ?_
    rintro ⟨h02, h13⟩
    rw [Finset.mem_insert] at h02 h13
    exact hnb ⟨h02.resolve_left (Ne.symm h1), h13.resolve_left (Ne.symm h2)⟩
  refine ⟨side _ (by decide) (by decide) (by decide), side _ (by decide) (by decide) (by decide),
    side _ (by decide) (by decide) (by decide), side _ (by decide) (by decide) (by decide), ?_⟩
  by_contra hn
  rw [not_or] at hn
  refine hn.2 (hins _ (by decide) ?_)
  rintro ⟨h02, -⟩
  rw [Finset.mem_insert] at h02
  exact hn.1 (h02.resolve_left (by decide))

/-- Every non-loop edge other than `AC` lies in `M`. -/
lemma U2_mem_M : ∀ e : Sym2 (Fin 4), ¬ e.IsDiag → e ≠ s(0, 2) → e ∈ M := by
  decide

lemma mwt_unique (M' : Finset (Sym2 (Fin 4))) (h : IsMWT P M') : M' = M := by
  obtain ⟨hT, hmin⟩ := h
  have hle := hmin M M_isTriangulation
  obtain ⟨h01, h12, h23, h30, hdiag⟩ := U2_sides_diag M' hT
  have h02 : s(0, 2) ∉ M' := by
    intro h02
    have hsub : ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)} : Finset (Sym2 (Fin 4))) ⊆ M' := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h01, h12, h23, h30, h02⟩
    have hw := W_weight_mono hsub
    rw [W_weight_M2] at hw
    rw [W_weight_M] at hle
    linarith
  have h13 : s(1, 3) ∈ M' := hdiag.resolve_left h02
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    exact U2_mem_M e (hT.1 e he) (fun hx => h02 (by subst hx; exact he))
  · simp only [M, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h01, h12, h23, h30, h13⟩

end

end Sol377703

open Sol377703 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377703.main) := by
  intro h
  obtain ⟨T', M', hT', hM', hc⟩ := h 4 (by norm_num) P P_injective P_general
  rw [mst_unique T' hT', mwt_unique M' hM'] at hc
  have : (T ∩ M).card = 2 := by decide
  omega
