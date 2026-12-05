import OMAStatements.S_mo_58726

/-!
# A graph with an induced quadrilateral free of crossings

Take the complement of the once-subdivided complete graph on five vertices.
Two subsegments on independent original edges form a matching in the
subdivision. If they cross, they are the diagonals of an induced quadrilateral
whose sides do not cross. Thus a drawing in which every induced quadrilateral
crosses would separate all such subsegments.

In a drawing of the subdivided complete graph, replacing a bent edge by its
straight chord changes its crossing parity against a disjoint path by the
parity of that path's endpoints in the intervening triangle. The three
vertices outside each edge occur twice in these corrections, which cancel.
The straight drawing has odd independent-edge crossing parity, as in the
parity lemma for the complete graph on five vertices
(Cairns et al., Australasian Journal of Combinatorics 75, 2019,
https://ajc.maths.uq.edu.au/pdf/75/ajc_v75_p322.pdf).
The coordinate proof below checks the relevant sign identities and parity
computations in Lean.

Source: https://mathoverflow.net/questions/58726
-/

/-!
# The graph reduction for MathOverflow 58726

The complement of the once-subdivided `K₅` has a chordless quadrilateral on
the endpoints of any two subsegments belonging to independent original edges.
The two subsegments are the missing diagonals. A drawing that crosses every
chordless quadrilateral therefore separates those subsegments.
-/

namespace OMA.MO58726Graph

open OMA.S_mo_58726

abbrev Point := EuclideanSpace ℝ (Fin 2)

private def includeOriginal (v : Fin 5) : Fin 15 := ⟨v.val, by omega⟩

/-- First endpoints of the ten original edges in lexicographic order. -/
def origL (e : Fin 10) : Fin 15 :=
  includeOriginal ((![0, 0, 0, 0, 1, 1, 1, 2, 2, 3] : Fin 10 → Fin 5) e)

/-- Second endpoints of the ten original edges in lexicographic order. -/
def origR (e : Fin 10) : Fin 15 :=
  includeOriginal ((![1, 2, 3, 4, 2, 3, 4, 3, 4, 4] : Fin 10 → Fin 5) e)

/-- The subdivision vertex assigned to an original edge. -/
def bend (e : Fin 10) : Fin 15 := ⟨5 + e.val, by omega⟩

/-- The original vertex on the selected subsegment of edge `e`. -/
def endpoint (e : Fin 10) (right : Bool) : Fin 15 := if right then origR e else origL e

/-- Two original edges have no common endpoint. -/
def Independent (e f : Fin 10) : Prop :=
  origL e ≠ origL f ∧ origL e ≠ origR f ∧ origR e ≠ origL f ∧ origR e ≠ origR f

instance (e f : Fin 10) : Decidable (Independent e f) := by unfold Independent; infer_instance

private lemma endpoint_lt (e : Fin 10) (s : Bool) : (endpoint e s).val < 5 := by
  cases s
  · exact (show (_ : Fin 5).val < 5 from Fin.isLt _)
  · exact (show (_ : Fin 5).val < 5 from Fin.isLt _)

private lemma endpoint_ne_bend (e f : Fin 10) (s : Bool) : endpoint e s ≠ bend f := by
  intro eq
  have hh := congrArg Fin.val eq
  have hlt := endpoint_lt e s
  simp only [bend] at hh
  omega

private lemma bend_injective : Function.Injective bend := by
  intro e f h
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [bend] at hh
  omega

private lemma endpoint_ne_endpoint {e f : Fin 10} (h : Independent e f) (s t : Bool) :
    endpoint e s ≠ endpoint f t := by
  cases s <;> cases t
  · simpa only [endpoint, Bool.false_eq_true, if_false] using h.1
  · simpa only [endpoint, Bool.false_eq_true, if_false, if_true] using h.2.1
  · simpa only [endpoint, Bool.false_eq_true, if_false, if_true] using h.2.2.1
  · simpa only [endpoint, if_true] using h.2.2.2

private def SubAdj (a b : Fin 15) : Prop := ∃ e : Fin 10, ∃ s : Bool,
  (a = endpoint e s ∧ b = bend e) ∨ (b = endpoint e s ∧ a = bend e)

private lemma subAdj_symm {a b : Fin 15} (h : SubAdj a b) : SubAdj b a := by
  obtain ⟨e, s, h⟩ := h
  exact ⟨e, s, h.symm⟩

private lemma subAdj_endpoints_false (e f : Fin 10) (s t : Bool) :
    ¬ SubAdj (endpoint e s) (endpoint f t) := by
  rintro ⟨g, z, (⟨_, hg⟩ | ⟨_, hg⟩)⟩
  · exact endpoint_ne_bend f g t hg
  · exact endpoint_ne_bend e g s hg

private lemma subAdj_bends_false (e f : Fin 10) : ¬ SubAdj (bend e) (bend f) := by
  rintro ⟨g, z, (⟨hg, _⟩ | ⟨hg, _⟩)⟩
  · exact endpoint_ne_bend g e z hg.symm
  · exact endpoint_ne_bend g f z hg.symm

private lemma subAdj_endpoint_bend (e : Fin 10) (s : Bool) :
    SubAdj (endpoint e s) (bend e) := ⟨e, s, Or.inl ⟨rfl, rfl⟩⟩

private lemma subAdj_endpoint_bend_false {e f : Fin 10} (h : Independent e f) (s : Bool) :
    ¬ SubAdj (endpoint e s) (bend f) := by
  rintro ⟨g, z, (⟨ha, hb⟩ | ⟨hb, _⟩)⟩
  · have eq : f = g := bend_injective hb
    subst g
    exact endpoint_ne_endpoint h s z ha
  · exact endpoint_ne_bend g f z hb.symm

private lemma Independent.symm {e f : Fin 10} (h : Independent e f) : Independent f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- The complement of the once-subdivided complete graph on five vertices. -/
def graph : SimpleGraph (Fin 15) where
  Adj a b := a ≠ b ∧ ¬ SubAdj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun bad => h.2 (subAdj_symm bad)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma inducedQuad (a b c d : Fin 15)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ac : graph.Adj a c) (cb : graph.Adj c b) (bd : graph.Adj b d) (da : graph.Adj d a)
    (ab : ¬ graph.Adj a b) (cd : ¬ graph.Adj c d) :
    IsInducedCycle graph (![a, c, b, d] : Fin 4 → Fin 15) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · have ba : ¬ graph.Adj b a := fun h => ab h.symm
    have dc : ¬ graph.Adj d c := fun h => cd h.symm
    have ca := ac.symm
    have bc := cb.symm
    have db := bd.symm
    have ad := da.symm
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [nxt]

/-- No three vertices in the drawing are collinear. -/
def GeneralPosition (p : Fin 15 → Point) : Prop :=
  ∀ a b c : Fin 15, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({p a, p b, p c} : Set Point)

/-- A drawing separates all pairs of subsegments from independent original edges. -/
def Separated (p : Fin 15 → Point) : Prop :=
  ∀ e f : Fin 10, Independent e f → ∀ s t : Bool,
    ¬ (segment ℝ (p (endpoint e s)) (p (bend e)) ∩
      segment ℝ (p (endpoint f t)) (p (bend f))).Nonempty

/-- The Euclidean rule that crossing diagonals prevent crossings of opposite sides. -/
def DiagonalRule : Prop := ∀ {a b c d : Point},
  (¬ Collinear ℝ ({a,b,c} : Set Point)) → (¬ Collinear ℝ ({a,b,d} : Set Point)) →
  (¬ Collinear ℝ ({a,c,d} : Set Point)) → (¬ Collinear ℝ ({b,c,d} : Set Point)) →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  (segment ℝ a b ∩ segment ℝ c d).Nonempty →
  ¬ (segment ℝ a c ∩ segment ℝ b d).Nonempty ∧ ¬ (segment ℝ a d ∩ segment ℝ b c).Nonempty

/-- A positive answer would give a separated drawing of the once-subdivided `K₅`. -/
theorem exists_separated_of_main (diag : DiagonalRule)
    (answer : type_of% @OMA.S_mo_58726.main) :
    ∃ p : Fin 15 → Point, Function.Injective p ∧ GeneralPosition p ∧ Separated p := by
  obtain ⟨p, inj, pos, crosses⟩ := answer 15 graph
  refine ⟨p, inj, pos, ?_⟩
  intro e f h s t hit
  let a := endpoint e s
  let b := bend e
  let c := endpoint f t
  let d := bend f
  have hab : a ≠ b := endpoint_ne_bend e e s
  have hac : a ≠ c := endpoint_ne_endpoint h s t
  have had : a ≠ d := endpoint_ne_bend e f s
  have hbc : b ≠ c := (endpoint_ne_bend f e t).symm
  have hbd : b ≠ d := fun hEq => h.1 (congrArg origL (bend_injective hEq))
  have hcd : c ≠ d := endpoint_ne_bend f f t
  have ac : graph.Adj a c := ⟨hac, subAdj_endpoints_false e f s t⟩
  have cb : graph.Adj c b := ⟨hbc.symm, subAdj_endpoint_bend_false h.symm t⟩
  have bd : graph.Adj b d := ⟨hbd, subAdj_bends_false e f⟩
  have da : graph.Adj d a := ⟨had.symm, fun hSub => subAdj_endpoint_bend_false h s (subAdj_symm hSub)⟩
  have ab : ¬ graph.Adj a b := fun hAdj => hAdj.2 (subAdj_endpoint_bend e s)
  have cd : ¬ graph.Adj c d := fun hAdj => hAdj.2 (subAdj_endpoint_bend f t)
  have H := inducedQuad a b c d hab hac had hbc hbd hcd ac cb bd da ab cd
  obtain ⟨hn₁, hn₂⟩ := diag (pos a b c hab hbc hac) (pos a b d hab hbd had)
    (pos a c d hac hcd had) (pos b c d hbc hcd hbd)
    (fun hEq => hab (inj hEq)) (fun hEq => hac (inj hEq)) (fun hEq => had (inj hEq))
    (fun hEq => hbc (inj hEq)) (fun hEq => hbd (inj hEq)) (fun hEq => hcd (inj hEq)) hit
  obtain ⟨i, j, hn, hij, hji, cross⟩ := crosses 4 _ (by decide) H
  fin_cases i <;> fin_cases j <;>
    first
    | exact hn rfl
    | exact hij rfl
    | exact hji rfl
    | exact hn₁ (by simpa [nxt, Set.inter_comm, segment_symm] using cross)
    | exact hn₂ (by simpa [nxt, Set.inter_comm, segment_symm] using cross)

end OMA.MO58726Graph


namespace OMA.MO58726Geometry

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orientation (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem orientation_swap (a b c : Point) :
    orientation a c b = -orientation a b c := by
  unfold orientation
  ring

theorem orientation_cycle (a b c : Point) :
    orientation b c a = orientation a b c := by
  unfold orientation
  ring

theorem orientation_ne_zero {a b c : Point} (hab : a ≠ b)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Point)) : orientation a b c ≠ 0 := by
  intro hz
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · subst p
    exact ⟨0, by simp⟩
  · subst p
    exact ⟨1, by simp⟩
  · subst p
    unfold orientation at hz
    by_cases h₀ : b 0 - a 0 = 0
    · have h₁ : b 1 - a 1 ≠ 0 := by
        intro h
        apply hab
        apply PiLp.ext
        intro i
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> linarith
      have hc₀ : c 0 - a 0 = 0 := by
        rw [h₀, zero_mul, zero_sub, neg_eq_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_left h₁
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      apply PiLp.ext
      intro i
      change c i = (((c 1 - a 1) / (b 1 - a 1)) • (b - a) + a) i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        rw [h₀, mul_zero]
        linarith
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        rw [div_mul_cancel₀ _ h₁]
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      apply PiLp.ext
      intro i
      change c i = (((c 0 - a 0) / (b 0 - a 0)) • (b - a) + a) i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        rw [div_mul_cancel₀ _ h₀]
        ring
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp [h₀]
        linear_combination hz

private noncomputable def positiveSign (t : ℝ) : Bool := decide (0 < t)

private theorem positiveSign_neg {t : ℝ} (h : t ≠ 0) :
    positiveSign (-t) = !positiveSign t := by
  unfold positiveSign
  rcases lt_or_gt_of_ne h with hneg | hpos
  · simp [hneg, hneg.le]
  · simp [hpos, hpos.le]

noncomputable def side (a b c : Point) : Bool := positiveSign (orientation a b c)

theorem side_swap {a b c : Point} (h : orientation a b c ≠ 0) :
    side a c b = !side a b c := by
  unfold side
  rw [orientation_swap a b c]
  exact positiveSign_neg h

theorem side_cycle (a b c : Point) : side b c a = side a b c := by
  unfold side
  rw [orientation_cycle]

noncomputable def crosses (a b c d : Point) : Bool :=
  (side a b c ^^ side a b d) && (side c d a ^^ side c d b)

noncomputable def inside (a b c x : Point) : Bool :=
  (side a b x == side b c x) && (side b c x == side c a x)

private def blend (t : ℝ) (a b : Point) : Point := (1 - t) • a + t • b

private theorem orientation_blend (a b c d : Point) (t : ℝ) :
    orientation a b (blend t c d) =
      (1 - t) * orientation a b c + t * orientation a b d := by
  simp only [orientation, blend, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem orientation_self_left (a b : Point) : orientation a b a = 0 := by
  simp [orientation]

private theorem orientation_self_right (a b : Point) : orientation a b b = 0 := by
  unfold orientation
  ring

private theorem mem_segment_iff_blend (a b z : Point) :
    z ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ blend t a b = z := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ht, by linarith, ?_⟩
    simp only [blend, show 1 - t = s by linarith]
  · rintro ⟨t, ht, ht', rfl⟩
    exact ⟨1 - t, t, by linarith, ht, by ring, rfl⟩

private theorem opposite_of_blend_zero {u v t : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hz : (1 - t) * u + t * v = 0) : u * v < 0 := by
  have ht : 0 < t := by
    by_contra! h
    have ht : t = 0 := by linarith
    simp [ht, hu] at hz
  have ht' : 0 < 1 - t := by
    by_contra! h
    have ht : t = 1 := by linarith
    simp [ht, hv] at hz
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
  · linarith [mul_neg_of_pos_of_neg ht' hu, mul_neg_of_pos_of_neg ht hv]
  · exact mul_neg_of_neg_of_pos hu hv
  · exact mul_neg_of_pos_of_neg hu hv
  · linarith [mul_pos ht' hu, mul_pos ht hv]

private theorem xor_pos_eq_true_iff {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (decide (0 < u) ^^ decide (0 < v)) = true ↔ u * v < 0 := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
  · simp [not_lt_of_ge hu.le, not_lt_of_ge hv.le, not_lt_of_gt (mul_pos_of_neg_of_neg hu hv)]
  · simp [not_lt_of_ge hu.le, hv, mul_neg_of_neg_of_pos hu hv]
  · simp [hu, not_lt_of_ge hv.le, mul_neg_of_pos_of_neg hu hv]
  · simp [hu, hv, not_lt_of_gt (mul_pos hu hv)]

private theorem ratio_bounds {u v : ℝ} (h : u * v < 0) :
    0 < u / (u - v) ∧ u / (u - v) < 1 := by
  rcases mul_neg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hden : 0 < u - v := by linarith
    exact ⟨div_pos hu hden, (div_lt_one hden).mpr (by linarith)⟩
  · have hden : u - v < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hu hden, (div_lt_one_of_neg hden).mpr (by linarith)⟩

private theorem blend_intersection {a b c d : Point}
    (hab : orientation c d a * orientation c d b < 0)
    (hcd : orientation a b c * orientation a b d < 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  let t := orientation c d a / (orientation c d a - orientation c d b)
  let u := orientation a b c / (orientation a b c - orientation a b d)
  have ht := ratio_bounds hab
  have hu := ratio_bounds hcd
  have hd : orientation a b c - orientation a b d ≠ 0 := by
    intro h
    have he : orientation a b c = orientation a b d := by linarith
    rw [he] at hcd
    nlinarith [sq_nonneg (orientation a b d)]
  have hden : orientation c d a - orientation c d b =
      -(orientation a b c - orientation a b d) := by
    unfold orientation
    ring
  have he : blend t a b = blend u c d := by
    apply PiLp.ext
    intro i
    simp only [blend, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [t, u]
    rw [hden, div_neg]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      field_simp <;> unfold orientation <;> ring
  exact ⟨blend t a b,
    (mem_segment_iff_blend a b _).2 ⟨t, ht.1.le, ht.2.le, rfl⟩,
    (mem_segment_iff_blend c d _).2 ⟨u, hu.1.le, hu.2.le, he.symm⟩⟩

theorem crosses_iff_segment {a b c d : Point}
    (h₀ : orientation a b c ≠ 0) (h₁ : orientation a b d ≠ 0)
    (h₂ : orientation c d a ≠ 0) (h₃ : orientation c d b ≠ 0) :
    crosses a b c d = true ↔ (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  unfold crosses side positiveSign
  rw [Bool.and_eq_true, xor_pos_eq_true_iff h₀ h₁, xor_pos_eq_true_iff h₂ h₃]
  constructor
  · exact fun h => blend_intersection h.2 h.1
  · rintro ⟨z, hab, hcd⟩
    obtain ⟨t, ht₀, ht₁, ht⟩ := (mem_segment_iff_blend a b z).1 hab
    obtain ⟨u, hu₀, hu₁, hu⟩ := (mem_segment_iff_blend c d z).1 hcd
    have habz : orientation a b z = 0 := by
      rw [← ht, orientation_blend, orientation_self_left, orientation_self_right]
      ring
    have hcdz : orientation c d z = 0 := by
      rw [← hu, orientation_blend, orientation_self_left, orientation_self_right]
      ring
    rw [← hu, orientation_blend] at habz
    rw [← ht, orientation_blend] at hcdz
    exact ⟨opposite_of_blend_zero h₀ h₁ hu₀ hu₁ habz,
      opposite_of_blend_zero h₂ h₃ ht₀ ht₁ hcdz⟩

private def allThree (a b c : Bool) : Bool := (a == b) && (a == c)

private def allFour (a b c d : Bool) : Bool := allThree a b c && (a == d)

private theorem signs_of_zero_sum_three {x y z : ℝ} (h : x + y + z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    allThree (positiveSign x) (positiveSign y) (positiveSign z) = false := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;>
    rcases lt_or_gt_of_ne hz with hz | hz
  all_goals
    first | (exfalso; linarith) |
      simp_all [allThree, positiveSign, lt_asymm]

private theorem signs_of_zero_sum_four {w x y z : ℝ} (h : w + x + y + z = 0)
    (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    allFour (positiveSign w) (positiveSign x) (positiveSign y) (positiveSign z) = false := by
  rcases lt_or_gt_of_ne hw with hw | hw <;> rcases lt_or_gt_of_ne hx with hx | hx <;>
    rcases lt_or_gt_of_ne hy with hy | hy <;> rcases lt_or_gt_of_ne hz with hz | hz
  all_goals
    first | (exfalso; linarith) |
      simp_all [allFour, allThree, positiveSign, lt_asymm]

private theorem positiveSign_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    positiveSign (x * y) = (positiveSign x == positiveSign y) := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [positiveSign, not_lt_of_ge hx.le, not_lt_of_ge hy.le, mul_pos_of_neg_of_neg hx hy]
  · simp [positiveSign, not_lt_of_ge hx.le, hy, not_lt_of_ge (mul_neg_of_neg_of_pos hx hy).le]
  · simp [positiveSign, hx, not_lt_of_ge hy.le, not_lt_of_ge (mul_neg_of_pos_of_neg hx hy).le]
  · simp [positiveSign, hx, hy, mul_pos hx hy]

private theorem not_alternating (a b c d : Point)
    (h₀ : orientation a b c ≠ 0) (h₁ : orientation a b d ≠ 0)
    (h₂ : orientation a c d ≠ 0) (h₃ : orientation b c d ≠ 0) :
    allFour (side a b c) (!side a b d) (side a c d) (!side b c d) = false := by
  have h : orientation a b c + -orientation a b d + orientation a c d +
      -orientation b c d = 0 := by
    unfold orientation
    ring
  simpa only [positiveSign_neg h₁, positiveSign_neg h₃, side] using
    signs_of_zero_sum_four h h₀ (neg_ne_zero.mpr h₁) h₂ (neg_ne_zero.mpr h₃)

private theorem plucker_signs (p a b c d : Point)
    (hab : orientation p a b ≠ 0) (hac : orientation p a c ≠ 0)
    (had : orientation p a d ≠ 0) (hbc : orientation p b c ≠ 0)
    (hbd : orientation p b d ≠ 0) (hcd : orientation p c d ≠ 0) :
    allThree (side p a b == side p c d) (!(side p a c == side p b d))
      (side p a d == side p b c) = false := by
  have h : orientation p a b * orientation p c d +
      -(orientation p a c * orientation p b d) + orientation p a d * orientation p b c = 0 := by
    unfold orientation
    ring
  have habcd := mul_ne_zero hab hcd
  have hacbd := mul_ne_zero hac hbd
  have hadbc := mul_ne_zero had hbc
  simpa only [positiveSign_neg hacbd, positiveSign_mul hab hcd, positiveSign_mul hac hbd,
    positiveSign_mul had hbc, side] using
    signs_of_zero_sum_three h habcd (neg_ne_zero.mpr hacbd) hadbc

private theorem sign_table_four : ∀ a b c d : Bool,
    let x := (a ^^ b) && (c ^^ d)
    let y := ((!a) ^^ c) && (b ^^ (!d))
    let z := ((!b) ^^ (!c)) && (a ^^ d)
    (x ^^ y ^^ z) = !(a ^^ b ^^ c ^^ d) ∧
      (allFour a (!b) c (!d) = false → x = true → y = false ∧ z = false) := by
  decide +kernel

private theorem sign_table_triangle : ∀ a b c d e f g h i : Bool,
    allThree (a == f) (!(b == e)) (c == d) = false →
    allThree ((!a) == i) (!((!b) == h)) ((!c) == g) = false →
    (((a ^^ b) && (d ^^ g)) ^^ ((b ^^ c) && (f ^^ i)) ^^
      ((c ^^ a) && ((!e) ^^ (!h)))) =
      (((d == f) && (f == (!e))) ^^ ((g == i) && (i == (!h)))) := by
  decide +kernel

theorem crosses_symm (a b c d : Point) : crosses c d a b = crosses a b c d := by
  simp only [crosses, Bool.and_comm]

private theorem side_reverse {a b c : Point} (h : orientation a b c ≠ 0) :
    side c b a = !side a b c := by
  rw [side_cycle a c b, side_swap h]

private theorem side_flip_first {a b c : Point} (h : orientation a b c ≠ 0) :
    side b a c = !side a b c := by
  exact (side_cycle c b a).trans (side_reverse h)

private theorem orientation_cycle_ne {a b c : Point} (h : orientation a b c ≠ 0) :
    orientation b c a ≠ 0 := by rwa [orientation_cycle]

private theorem orientation_flip_ne {a b c : Point} (h : orientation a b c ≠ 0) :
    orientation a c b ≠ 0 := by rwa [orientation_swap, neg_ne_zero]

private theorem orientation_flip_first_ne {a b c : Point} (h : orientation a b c ≠ 0) :
    orientation b a c ≠ 0 :=
  orientation_cycle_ne (orientation_cycle_ne (orientation_flip_ne h))

private theorem four_canonical (a b c d : Point)
    (h₀ : orientation a b c ≠ 0) (h₁ : orientation a b d ≠ 0)
    (h₂ : orientation a c d ≠ 0) (h₃ : orientation b c d ≠ 0) :
    let x := crosses a b c d
    let y := crosses a c b d
    let z := crosses a d b c
    (x ^^ y ^^ z) = !(side a b c ^^ side a b d ^^ side a c d ^^ side b c d) ∧
      (x = true → y = false ∧ z = false) := by
  have h := sign_table_four (side a b c) (side a b d) (side a c d) (side b c d)
  have e₀ : crosses a b c d = ((side a b c ^^ side a b d) && (side a c d ^^ side b c d)) := by
    simp only [crosses, side_cycle a c d, side_cycle b c d]
  have e₁ : crosses a c b d = (((!side a b c) ^^ side a c d) &&
      (side a b d ^^ (!side b c d))) := by
    simp only [crosses, side_swap h₀, side_cycle a b d, side_swap h₃]
  have e₂ : crosses a d b c = (((!side a b d) ^^ (!side a c d)) &&
      (side a b c ^^ side b c d)) := by
    simp only [crosses, side_swap h₁, side_swap h₂, side_cycle a b c]
  simp only [e₀, e₁, e₂]
  exact ⟨h.1, h.2 (not_alternating a b c d h₀ h₁ h₂ h₃)⟩

theorem four_cross_parity (a b c d : Point)
    (h₀ : orientation a b c ≠ 0) (h₁ : orientation a b d ≠ 0)
    (h₂ : orientation a c d ≠ 0) (h₃ : orientation b c d ≠ 0) :
    (crosses a b c d ^^ crosses a c b d ^^ crosses a d b c) =
      !(side a b c ^^ side a b d ^^ side a c d ^^ side b c d) :=
  (four_canonical a b c d h₀ h₁ h₂ h₃).1

theorem diagonals_force_sides_disjoint {a b c d : Point}
    (h₀ : ¬ Collinear ℝ ({a,b,c} : Set Point))
    (h₁ : ¬ Collinear ℝ ({a,b,d} : Set Point))
    (h₂ : ¬ Collinear ℝ ({a,c,d} : Set Point))
    (h₃ : ¬ Collinear ℝ ({b,c,d} : Set Point))
    (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d)
    (hbc : b ≠ c) (_hbd : b ≠ d) (_hcd : c ≠ d)
    (hit : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    ¬ (segment ℝ a c ∩ segment ℝ b d).Nonempty ∧
      ¬ (segment ℝ a d ∩ segment ℝ b c).Nonempty := by
  have e₀ := orientation_ne_zero hab h₀
  have e₁ := orientation_ne_zero hab h₁
  have e₂ := orientation_ne_zero hac h₂
  have e₃ := orientation_ne_zero hbc h₃
  have hx := (crosses_iff_segment e₀ e₁ (orientation_cycle_ne e₂)
    (orientation_cycle_ne e₃)).2 hit
  have h := (four_canonical a b c d e₀ e₁ e₂ e₃).2 hx
  constructor
  · intro hy
    have he := (crosses_iff_segment (orientation_flip_ne e₀) e₂
      (orientation_cycle_ne e₁) (orientation_flip_ne e₃)).2 hy
    simp [he] at h
  · intro hz
    have he := (crosses_iff_segment (orientation_flip_ne e₁) (orientation_flip_ne e₂)
      (orientation_cycle_ne e₀) e₃).2 hz
    simp [he] at h

theorem triangle_parity (a b c d e : Point)
    (h₀ : orientation a b c ≠ 0) (h₁ : orientation a b d ≠ 0)
    (h₂ : orientation a b e ≠ 0) (h₃ : orientation a c d ≠ 0)
    (h₄ : orientation a c e ≠ 0) (h₅ : orientation a d e ≠ 0)
    (h₆ : orientation b c d ≠ 0) (h₇ : orientation b c e ≠ 0)
    (h₈ : orientation b d e ≠ 0) :
    (crosses a b c d ^^ crosses a b d e ^^ crosses a b e c) =
      (inside c d e a ^^ inside c d e b) := by
  have p := plucker_signs a b c d e h₀ h₁ h₂ h₃ h₄ h₅
  have q := plucker_signs b a c d e (orientation_flip_first_ne h₀)
    (orientation_flip_first_ne h₁) (orientation_flip_first_ne h₂) h₆ h₇ h₈
  simp only [side_flip_first h₀, side_flip_first h₁, side_flip_first h₂] at q
  have h := sign_table_triangle (side a b c) (side a b d) (side a b e)
    (side a c d) (side a c e) (side a d e) (side b c d) (side b c e) (side b d e) p q
  simpa only [crosses, inside, side_cycle a c d, side_cycle b c d, side_cycle a d e,
    side_cycle b d e, side_cycle a e c, side_cycle b e c, side_swap h₄, side_swap h₇] using h

theorem crosses_flip_right {a b c d : Point}
    (h₀ : orientation c d a ≠ 0) (h₁ : orientation c d b ≠ 0) :
    crosses a b d c = crosses a b c d := by
  simp only [crosses, side_flip_first h₀, side_flip_first h₁]
  cases side a b c <;> cases side a b d <;> cases side c d a <;> cases side c d b <;> decide

theorem crosses_flip_left {a b c d : Point}
    (h₀ : orientation a b c ≠ 0) (h₁ : orientation a b d ≠ 0) :
    crosses b a c d = crosses a b c d := by
  rw [← crosses_symm b a c d, crosses_flip_right h₀ h₁, crosses_symm]

end OMA.MO58726Geometry


namespace OMA.MO58726Geometry

/-- The parity of the 15 pairs of independent edges, in lexicographic order of their four vertices. -/
def k5Sum (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Bool) : Bool :=
  let onFour (a b c d : Fin 5) := f a b c d ^^ f a c b d ^^ f a d b c
  onFour 0 1 2 3 ^^ onFour 0 1 2 4 ^^ onFour 0 1 3 4 ^^ onFour 0 2 3 4 ^^ onFour 1 2 3 4

/-- Each sign is used twice. The five negations leave odd parity. -/
private theorem five_face_parity (abc abd abe acd ace ade bcd bce bde cde : Bool) :
    (!(abc ^^ abd ^^ acd ^^ bcd) ^^ !(abc ^^ abe ^^ ace ^^ bce) ^^
      !(abd ^^ abe ^^ ade ^^ bde) ^^ !(acd ^^ ace ^^ ade ^^ cde) ^^
      !(bcd ^^ bce ^^ bde ^^ cde)) = true := by
  revert abc abd abe acd ace ade bcd bce bde cde
  decide

/-- The independent-edge crossing count in a straight drawing of `K₅` is odd. -/
theorem straight_k5_parity (p : Fin 5 → Point)
    (hne : ∀ a b c : Fin 5, a < b → b < c → orientation (p a) (p b) (p c) ≠ 0) :
    k5Sum (fun a b c d => crosses (p a) (p b) (p c) (p d)) = true := by
  have four (a b c d : Fin 5) (hab : a < b) (hbc : b < c) (hcd : c < d) :=
    four_cross_parity (p a) (p b) (p c) (p d) (hne a b c hab hbc)
      (hne a b d hab (hbc.trans hcd)) (hne a c d (hab.trans hbc) hcd) (hne b c d hbc hcd)
  simp only [k5Sum]
  rw [four 0 1 2 3 (by decide) (by decide) (by decide),
    four 0 1 2 4 (by decide) (by decide) (by decide),
    four 0 1 3 4 (by decide) (by decide) (by decide),
    four 0 2 3 4 (by decide) (by decide) (by decide),
    four 1 2 3 4 (by decide) (by decide) (by decide)]
  exact five_face_parity _ _ _ _ _ _ _ _ _ _

end OMA.MO58726Geometry

namespace OMA.MO58726Geometry

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> revert h <;> decide

private theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem normalized_triangle (l : Fin 5 → Point)
    (nonzero : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → orientation (l i) (l j) (l k) ≠ 0) :
    bit (crosses (l 0) (l 1) (l 2) (l 3)) +
      bit (crosses (l 0) (l 1) (l 4) (l 3)) +
      bit (crosses (l 0) (l 1) (l 2) (l 4)) =
      bit (inside (l 2) (l 3) (l 4) (l 0)) + bit (inside (l 2) (l 3) (l 4) (l 1)) := by
  have hp := triangle_parity (l 0) (l 1) (l 2) (l 3) (l 4)
    (nonzero 0 1 2 (by decide) (by decide) (by decide))
    (nonzero 0 1 3 (by decide) (by decide) (by decide))
    (nonzero 0 1 4 (by decide) (by decide) (by decide))
    (nonzero 0 2 3 (by decide) (by decide) (by decide))
    (nonzero 0 2 4 (by decide) (by decide) (by decide))
    (nonzero 0 3 4 (by decide) (by decide) (by decide))
    (nonzero 1 2 3 (by decide) (by decide) (by decide))
    (nonzero 1 2 4 (by decide) (by decide) (by decide))
    (nonzero 1 3 4 (by decide) (by decide) (by decide))
  have h₀ := crosses_flip_right (a := l 0) (b := l 1)
    (nonzero 4 3 0 (by decide) (by decide) (by decide))
    (nonzero 4 3 1 (by decide) (by decide) (by decide))
  have h₁ := crosses_flip_right (a := l 0) (b := l 1)
    (nonzero 2 4 0 (by decide) (by decide) (by decide))
    (nonzero 2 4 1 (by decide) (by decide) (by decide))
  rw [h₀, h₁] at hp
  simpa only [bit_xor] using congrArg bit hp

private theorem nonzero_comp {m n : ℕ} {p : Fin n → Point}
    (h : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orientation (p a) (p b) (p c) ≠ 0)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c →
      orientation ((p ∘ f) a) ((p ∘ f) b) ((p ∘ f) c) ≠ 0 := by
  intro a b c hab hac hbc
  exact h _ _ _ (hf.ne hab) (hf.ne hac) (hf.ne hbc)

private noncomputable def fourSegments (a b u c d v : Point) : Bool :=
  crosses a u c v ^^ crosses a u d v ^^ crosses b u c v ^^ crosses b u d v

private theorem straighten_pair (l : Fin 6 → Point)
    (h : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → orientation (l i) (l j) (l k) ≠ 0) :
    bit (fourSegments (l 0) (l 1) (l 2) (l 3) (l 4) (l 5)) =
      bit (crosses (l 0) (l 1) (l 3) (l 4)) +
      bit (inside (l 0) (l 2) (l 1) (l 3)) + bit (inside (l 0) (l 2) (l 1) (l 4)) +
      bit (inside (l 3) (l 5) (l 4) (l 0)) + bit (inside (l 3) (l 5) (l 4) (l 1)) := by
  have a := normalized_triangle (l ∘ (![3, 5, 0, 2, 1] : Fin 5 → Fin 6))
    (nonzero_comp h (by decide))
  have b := normalized_triangle (l ∘ (![4, 5, 0, 2, 1] : Fin 5 → Fin 6))
    (nonzero_comp h (by decide))
  have c := normalized_triangle (l ∘ (![0, 1, 3, 5, 4] : Fin 5 → Fin 6))
    (nonzero_comp h (by decide))
  change bit (crosses (l 3) (l 5) (l 0) (l 2)) +
    bit (crosses (l 3) (l 5) (l 1) (l 2)) + bit (crosses (l 3) (l 5) (l 0) (l 1)) =
    bit (inside (l 0) (l 2) (l 1) (l 3)) + bit (inside (l 0) (l 2) (l 1) (l 5)) at a
  change bit (crosses (l 4) (l 5) (l 0) (l 2)) +
    bit (crosses (l 4) (l 5) (l 1) (l 2)) + bit (crosses (l 4) (l 5) (l 0) (l 1)) =
    bit (inside (l 0) (l 2) (l 1) (l 4)) + bit (inside (l 0) (l 2) (l 1) (l 5)) at b
  change bit (crosses (l 0) (l 1) (l 3) (l 5)) +
    bit (crosses (l 0) (l 1) (l 4) (l 5)) + bit (crosses (l 0) (l 1) (l 3) (l 4)) =
    bit (inside (l 3) (l 5) (l 4) (l 0)) + bit (inside (l 3) (l 5) (l 4) (l 1)) at c
  rw [crosses_symm (l 0) (l 2) (l 3) (l 5), crosses_symm (l 1) (l 2) (l 3) (l 5),
    crosses_symm (l 0) (l 1) (l 3) (l 5)] at a
  rw [crosses_symm (l 0) (l 2) (l 4) (l 5), crosses_symm (l 1) (l 2) (l 4) (l 5),
    crosses_symm (l 0) (l 1) (l 4) (l 5)] at b
  simp only [fourSegments, bit_xor]
  linear_combination a + b - c +
    bit_add_self (bit (inside (l 0) (l 2) (l 1) (l 5))) -
    bit_add_self (bit (inside (l 3) (l 5) (l 4) (l 0))) -
    bit_add_self (bit (inside (l 3) (l 5) (l 4) (l 1)))

end OMA.MO58726Geometry

namespace OMA.MO58726Geometry

open OMA.MO58726Graph (origL origR bend endpoint Independent Separated GeneralPosition)

private def original (v : Fin 5) : Fin 15 := ⟨v.val, by omega⟩

private def edgeIndex (a b : Fin 5) : Fin 10 :=
  (![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![0, 0, 0, 7, 8],
      ![0, 0, 0, 0, 9], ![0, 0, 0, 0, 0]] : Fin 5 → Fin 5 → Fin 10) a b

private def pairLabels (a b c d : Fin 5) : Fin 6 → Fin 15 :=
  ![original a, original b, bend (edgeIndex a b),
    original c, original d, bend (edgeIndex c d)]

private theorem pairLabels_zero (a b c d : Fin 5) : pairLabels a b c d 0 = original a := rfl
private theorem pairLabels_one (a b c d : Fin 5) : pairLabels a b c d 1 = original b := rfl
private theorem pairLabels_two (a b c d : Fin 5) : pairLabels a b c d 2 = bend (edgeIndex a b) := rfl
private theorem pairLabels_three (a b c d : Fin 5) : pairLabels a b c d 3 = original c := rfl
private theorem pairLabels_four (a b c d : Fin 5) : pairLabels a b c d 4 = original d := rfl
private theorem pairLabels_five (a b c d : Fin 5) : pairLabels a b c d 5 = bend (edgeIndex c d) := rfl

private def GoodPair (a b c d : Fin 5) : Prop :=
  a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

private instance (a b c d : Fin 5) : Decidable (GoodPair a b c d) := by
  unfold GoodPair
  infer_instance

private theorem endpoints_match : ∀ a b : Fin 5, a < b →
    origL (edgeIndex a b) = original a ∧ origR (edgeIndex a b) = original b := by
  decide +kernel

private theorem pair_labels_ok : ∀ a b c d : Fin 5, GoodPair a b c d →
    Independent (edgeIndex a b) (edgeIndex c d) ∧
      Function.Injective (pairLabels a b c d) := by
  decide +kernel

private theorem k5Sum_congr {f g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Bool}
    (h : ∀ a b c d, GoodPair a b c d → f a b c d = g a b c d) :
    k5Sum f = k5Sum g := by
  simp only [k5Sum,
    h 0 1 2 3 (by decide), h 0 2 1 3 (by decide), h 0 3 1 2 (by decide),
    h 0 1 2 4 (by decide), h 0 2 1 4 (by decide), h 0 4 1 2 (by decide),
    h 0 1 3 4 (by decide), h 0 3 1 4 (by decide), h 0 4 1 3 (by decide),
    h 0 2 3 4 (by decide), h 0 3 2 4 (by decide), h 0 4 2 3 (by decide),
    h 1 2 3 4 (by decide), h 1 3 2 4 (by decide), h 1 4 2 3 (by decide)]

private theorem cancel_endpoint_contributions
    (s : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Bool) (r : Fin 5 → Fin 5 → Fin 5 → Bool) :
    k5Sum (fun a b c d => s a b c d ^^ r a b c ^^ r a b d ^^ r c d a ^^ r c d b) =
      k5Sum s := by
  apply bit_injective
  simp only [k5Sum, bit_xor]
  abel_nf
  simp only [two_zsmul, bit_add_self, zero_add]

private theorem no_segments_hit (l : Fin 6 → Point)
    (nonzero : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → orientation (l i) (l j) (l k) ≠ 0)
    (j k r s : Fin 6) (hinj : Function.Injective (![j,k,r,s] : Fin 4 → Fin 6))
    (h : ¬ (segment ℝ (l j) (l k) ∩ segment ℝ (l r) (l s)).Nonempty) :
    crosses (l j) (l k) (l r) (l s) = false := by
  have nt := nonzero_comp nonzero hinj
  have res := crosses_iff_segment
    (nt 0 1 2 (by decide) (by decide) (by decide))
    (nt 0 1 3 (by decide) (by decide) (by decide))
    (nt 2 3 0 (by decide) (by decide) (by decide))
    (nt 2 3 1 (by decide) (by decide) (by decide))
  apply Bool.eq_false_of_not_eq_true
  intro ht
  exact h (res.mp ht)

private theorem separated_pair_false (p : Fin 15 → Point) (sep : Separated p)
    (nz : ∀ i j k : Fin 15, i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0)
    {a b c d : Fin 5} (h : GoodPair a b c d) :
    let l := p ∘ pairLabels a b c d
    fourSegments (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) = false := by
  let l := p ∘ pairLabels a b c d
  let e := edgeIndex a b
  let f := edgeIndex c d
  have ok := pair_labels_ok a b c d h
  have hne := nonzero_comp nz ok.2
  have ⟨el, er⟩ : origL e = original a ∧ origR e = original b := endpoints_match a b h.1
  have ⟨fl, fr⟩ : origL f = original c ∧ origR f = original d := endpoints_match c d h.2.1
  have disjoint (s t : Bool) := sep e f ok.1 s t
  have h00 : crosses (l 0) (l 2) (l 3) (l 5) = false := by
    apply no_segments_hit l hne 0 2 3 5 (by decide)
    change ¬ (segment ℝ (p (original a)) (p (bend e)) ∩
      segment ℝ (p (original c)) (p (bend f))).Nonempty
    rw [← el, ← fl]
    exact disjoint false false
  have h01 : crosses (l 0) (l 2) (l 4) (l 5) = false := by
    apply no_segments_hit l hne 0 2 4 5 (by decide)
    change ¬ (segment ℝ (p (original a)) (p (bend e)) ∩
      segment ℝ (p (original d)) (p (bend f))).Nonempty
    rw [← el, ← fr]
    exact disjoint false true
  have h10 : crosses (l 1) (l 2) (l 3) (l 5) = false := by
    apply no_segments_hit l hne 1 2 3 5 (by decide)
    change ¬ (segment ℝ (p (original b)) (p (bend e)) ∩
      segment ℝ (p (original c)) (p (bend f))).Nonempty
    rw [← er, ← fl]
    exact disjoint true false
  have h11 : crosses (l 1) (l 2) (l 4) (l 5) = false := by
    apply no_segments_hit l hne 1 2 4 5 (by decide)
    change ¬ (segment ℝ (p (original b)) (p (bend e)) ∩
      segment ℝ (p (original d)) (p (bend f))).Nonempty
    rw [← er, ← fr]
    exact disjoint true true
  change fourSegments (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) = false
  simp only [fourSegments, h00, h01, h10, h11, Bool.false_xor]

/-- A separated general-position drawing of the subdivided complete graph is impossible. -/
theorem separated_k5_impossible (p : Fin 15 → Point)
    (inj : Function.Injective p) (gp : GeneralPosition p) (sep : Separated p) : False := by
  have nz (i j k : Fin 15) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      orientation (p i) (p j) (p k) ≠ 0 :=
    orientation_ne_zero (inj.ne hij) (gp i j k hij hjk hik)
  let p₀ := p ∘ original
  let straight := fun a b c d => crosses (p₀ a) (p₀ b) (p₀ c) (p₀ d)
  let region := fun a b c => inside (p₀ a) (p (bend (edgeIndex a b))) (p₀ b) (p₀ c)
  let sub := fun a b c d =>
    let l := p ∘ pairLabels a b c d
    fourSegments (l 0) (l 1) (l 2) (l 3) (l 4) (l 5)
  have hodd : k5Sum straight = true := by
    apply straight_k5_parity
    intro a b c hab hbc
    have hin : Function.Injective original := by decide
    exact nz _ _ _ (hin.ne hab.ne) (hin.ne (hab.trans hbc).ne) (hin.ne hbc.ne)
  have heven : k5Sum sub = false := by
    have eq : k5Sum sub = k5Sum (fun _ _ _ _ => false) :=
      k5Sum_congr (fun _ _ _ _ h => separated_pair_false p sep nz h)
    simpa only [k5Sum, Bool.false_xor] using eq
  have hstraight : k5Sum sub =
      k5Sum (fun a b c d => straight a b c d ^^ region a b c ^^ region a b d ^^
        region c d a ^^ region c d b) := by
    apply k5Sum_congr
    intro a b c d h
    apply bit_injective
    simpa only [straight, region, sub, p₀, Function.comp_apply, pairLabels_zero,
      pairLabels_one, pairLabels_two, pairLabels_three, pairLabels_four, pairLabels_five, bit_xor] using
      straighten_pair (p ∘ pairLabels a b c d) (nonzero_comp nz (pair_labels_ok a b c d h).2)
  rw [cancel_endpoint_contributions straight region, hodd, heven] at hstraight
  exact Bool.noConfusion hstraight

end OMA.MO58726Geometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58726.main) := by
  intro h
  obtain ⟨p, hinj, hpos, hsep⟩ := OMA.MO58726Graph.exists_separated_of_main
    OMA.MO58726Geometry.diagonals_force_sides_disjoint h
  exact OMA.MO58726Geometry.separated_k5_impossible p hinj hpos hsep
