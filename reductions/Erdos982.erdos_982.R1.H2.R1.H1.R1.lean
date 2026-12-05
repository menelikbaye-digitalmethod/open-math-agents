import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1
import Mathlib

-- Reduction Erdos982.erdos_982.R1.H2.R1.H1.R1 of step Erdos982.erdos_982.R1.H2.R1.H1
-- Credit: @sprajs

/-! Erdős #982 for convex 12-gons: split by the smallest enclosing circle.

The finite encoding `gen 12 5` of the parent reductions (distance comparisons, half-plane rule, acute interior
angles) is satisfiable, so the certificate method of n = 8, 10 does not apply directly. The missing information is
metric: the smallest enclosing circle of the polygon touches it either in two antipodal vertices or in three vertices
of a non-obtuse triangle, and every other vertex then sees the chord "under" it at a non-acute angle (a Moser cap).

* `H1` is that geometric fact, in elementary form (inner products, no circle mentioned): there are vertices
  `a < b ≤ c` such that every vertex strictly between two cyclically consecutive ones of `a, b, c` sees them at a
  non-acute angle (`b = c` is the antipodal case).
* A cap gives unit clauses: for `x` in the cap of the chord `a b`, `a'` on the arc `[a, x)` and `b'` on the arc
  `(x, b]`, the angle `a' x b'` is non-acute too (cone lemma), so `|a' b'|` is strictly longer than `|a' x|`, `|b' x|`.
  `caseCnf b c` is `gen 12 5` with these unit clauses for the caps of `(0, b)`, `(b, c)`, `(c, 0)`.
* After a rotation of the labels 30 cases `(b, c)` remain. CaDiCaL refutes each: 26 of them at once (`H2`, some cap has
  five vertices: Moser's cap lemma), the caps of sizes (1,4,4), (2,3,4), (2,4,3) with about 9000 conflicts (`H3`) and
  (3,3,3) with about 9000 conflicts (`H4`). -/

open private E982C.genA E982C.asg E982C.Atom E982C.cp E982C.enc E982C.dec E982C.len E982C.o3 E982C.d2 E982C.dt
  E982C.cycP from OMAReductions.R_Erdos982_erdos_982_R1

open Std.Sat EuclideanGeometry

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1
open E982C

/-- `x` lies strictly inside the counterclockwise boundary arc from `a` to `b`. -/
private def inArc (a b x : Fin 12) : Bool :=
  decide (0 < (x.val + 12 - a.val) % 12) && decide ((x.val + 12 - a.val) % 12 < (b.val + 12 - a.val) % 12)

/-- The unit clauses of a cap: for `x` strictly inside the arc from `a` to `b`, `a'` on the arc `[a, x)` and `b'` on
the arc `(x, b]`, the chord `a' b'` is strictly longer than `a' x` and than `b' x`. -/
private def capLits (a b : Fin 12) : List (E982C.Atom 12 × Bool) :=
  (List.finRange 12).flatMap fun x => (List.finRange 12).flatMap fun a' => (List.finRange 12).flatMap fun b' =>
    if inArc a b x && (a' == a || inArc a x a') && (b' == b || inArc x b b') then
      [(E982C.Atom.L (E982C.cp a' x) (E982C.cp a' b'), true), (E982C.Atom.L (E982C.cp b' x) (E982C.cp a' b'), true)]
    else []

/-- `gen 12 5` together with the unit clauses of the caps of the chords `(0, b)`, `(b, c)`, `(c, 0)`. -/
private def caseCnf (b c : Fin 12) : CNF Nat :=
  (⟨((E982C.genA 12 5).clauses.toList ++ (capLits 0 b ++ capLits b c ++ capLits c 0).map fun l => [l]).toArray⟩ :
    CNF (E982C.Atom 12)).relabel E982C.enc

/-- Every vertex strictly inside the arc from `a` to `b` sees the chord `a b` at a non-acute angle. -/
private def Cap (p : Fin 12 → ℝ²) (a b : Fin 12) : Prop :=
  ∀ x : Fin 12, inArc a b x = true → inner ℝ (p a - p x) (p b - p x) ≤ 0

private def easyCases : List (Fin 12 × Fin 12) :=
  [(1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (7,7), (8,8), (9,9), (10,10), (11,11), (1,2), (1,3), (1,4), (1,5),
    (1,6), (1,7), (1,8), (1,9), (1,10), (2,4), (2,5), (2,6), (2,8), (2,9), (3,6)]

private def midCases : List (Fin 12 × Fin 12) := [(2,7), (3,7), (3,8)]

private theorem inner_eq_dt (a b c : ℝ²) : inner ℝ (a - b) (c - b) = E982C.dt a b c := by
  unfold E982C.dt
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem arc_nat {a b x a' b' : ℕ} (h1 : a < 12) (h2 : b < 12) (h3 : x < 12) (h4 : a' < 12) (h5 : b' < 12)
    (hx : 0 < (x + 12 - a) % 12 ∧ (x + 12 - a) % 12 < (b + 12 - a) % 12)
    (ha : a' = a ∨ 0 < (a' + 12 - a) % 12 ∧ (a' + 12 - a) % 12 < (x + 12 - a) % 12)
    (hb : b' = b ∨ 0 < (b' + 12 - x) % 12 ∧ (b' + 12 - x) % 12 < (b + 12 - x) % 12) :
    ((a' < x ∧ x < b') ∨ (x < b' ∧ b' < a') ∨ (b' < a' ∧ a' < x)) ∧
    ((a < x ∧ x < b') ∨ (x < b' ∧ b' < a) ∨ (b' < a ∧ a < x)) ∧
    (a' = a ∨ (a' < x ∧ x < a) ∨ (x < a ∧ a < a') ∨ (a < a' ∧ a' < x)) ∧
    (b' = b ∨ (b < x ∧ x < b') ∨ (x < b' ∧ b' < b) ∨ (b' < b ∧ b < x)) ∧
    ((a' < x ∧ x < b) ∨ (x < b ∧ b < a') ∨ (b < a' ∧ a' < x)) ∧ a ≠ x ∧ b ≠ x := by
  obtain ⟨hx1, hx2⟩ := hx
  rcases ha with ha | ⟨ha1, ha2⟩ <;> rcases hb with hb | ⟨hb1, hb2⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem arc_facts {a b x a' b' : Fin 12} (hx : inArc a b x = true) (ha : a' = a ∨ inArc a x a' = true)
    (hb : b' = b ∨ inArc x b b' = true) :
    E982C.cycP a' x b' ∧ E982C.cycP a x b' ∧ (a' = a ∨ E982C.cycP a' x a) ∧ (b' = b ∨ E982C.cycP b x b') ∧
      E982C.cycP a' x b ∧ a ≠ x ∧ b ≠ x := by
  simp only [inArc, Bool.and_eq_true, decide_eq_true_eq] at hx ha hb
  unfold E982C.cycP
  simp only [Fin.ext_iff, ne_eq] at ha hb ⊢
  exact arc_nat a.isLt b.isLt x.isLt a'.isLt b'.isLt hx ha hb

private theorem cap_lits {q : Fin 12 → ℝ²} (hinj : Function.Injective q) (hq : IsCcwConvexPolygon q)
    {a b : Fin 12} (hcap : Cap q a b) : ∀ l ∈ capLits a b, E982C.asg q l.1 = l.2 := by
  intro l hl
  simp only [capLits, List.mem_flatMap, List.mem_finRange, true_and] at hl
  obtain ⟨x, a', b', hl⟩ := hl
  split_ifs at hl with hc
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hx, ha⟩, hb⟩ := hc
    obtain ⟨c1, c2, c3, c4, c5, hax, hbx⟩ := arc_facts hx ha hb
    have hne := cycP_ne c1
    have hdt : E982C.dt (q a') (q x) (q b') ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hO := (orient hq hne.1 hne.2.1 hne.2.2).1 c1
      have h1 : 0 ≤ E982C.o3 (q a) (q x) (q b') := ((orient hq hax hne.2.1 (cycP_ne c2).2.2).1 c2).le
      have h2 : 0 ≤ E982C.o3 (q a') (q x) (q a) := by
        rcases c3 with rfl | c3
        · exact le_of_eq (by unfold E982C.o3; ring)
        · exact ((orient hq hne.1 (Ne.symm hax) (cycP_ne c3).2.2).1 c3).le
      have h3 : 0 ≤ E982C.o3 (q b) (q x) (q b') := by
        rcases c4 with rfl | c4
        · exact le_of_eq (by unfold E982C.o3; ring)
        · exact ((orient hq hbx hne.2.1 (cycP_ne c4).2.2).1 c4).le
      have h4 : 0 ≤ E982C.o3 (q a') (q x) (q b) := ((orient hq hne.1 (Ne.symm hbx) (cycP_ne c5).2.2).1 c5).le
      have hpos' := cone_pos hO hpos (fun h => hne.1 (hinj h)) (fun h => hne.2.1 (hinj h).symm)
        (fun h => hax (hinj h)) (fun h => hbx (hinj h)) h1 h2 h3 h4
      have hc := hcap x hx
      rw [inner_eq_dt] at hc
      linarith
    have hcos := cosine (q a') (q x) (q b')
    have hp1 : 0 < E982C.d2 (q x) (q b') := d2_pos (fun h => hne.2.1 (hinj h))
    have hp2 : 0 < E982C.d2 (q a') (q x) := d2_pos (fun h => hne.1 (hinj h))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp only [asg_L, len_cp, decide_eq_true_eq]
      rw [dist_lt_iff_d2]
      linarith
    · simp only [asg_L, len_cp, decide_eq_true_eq]
      rw [dist_lt_iff_d2]
      have := d2_comm (q b') (q x)
      linarith
  · simp at hl

private theorem rot_ccw {p : Fin 12 → ℝ²} (hp : IsCcwConvexPolygon p) (r : Fin 12) :
    IsCcwConvexPolygon (fun i => p (i + r)) := by
  intro i j k hij hjk
  have hc : E982C.cycP (i + r) (j + r) (k + r) := by
    unfold E982C.cycP
    simp only [Fin.val_add]
    have := i.isLt; have := j.isLt; have := k.isLt; have := r.isLt
    have h1 : i.val < j.val := hij
    have h2 : j.val < k.val := hjk
    omega
  have hne := cycP_ne hc
  have hpos := (orient hp hne.1 hne.2.1 hne.2.2).1 hc
  rw [sign_oangle_eq]
  exact sign_eq_one_iff.mpr hpos

private theorem cap_rot {p : Fin 12 → ℝ²} (r a b : Fin 12) (h : Cap p (a + r) (b + r)) :
    Cap (fun i => p (i + r)) a b := by
  intro x hx
  apply h (x + r)
  simp only [inArc, Bool.and_eq_true, decide_eq_true_eq, Fin.val_add] at hx ⊢
  have := a.isLt; have := b.isLt; have := x.isLt; have := r.isLt
  omega

private theorem dset_rot (p : Fin 12 → ℝ²) (r v : Fin 12) :
    {d : ℝ | ∃ j : Fin 12, j ≠ v ∧ d = dist (p (v + r)) (p (j + r))} =
      {d : ℝ | ∃ j : Fin 12, j ≠ v + r ∧ d = dist (p (v + r)) (p j)} := by
  ext d
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + r, fun h => hj (add_right_cancel h), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j - r, fun h => hj (by rw [← h, sub_add_cancel]), by rw [sub_add_cancel]⟩

/-- A polygon whose caps are those of a refuted case has a vertex with six distances. -/
private theorem refute_case {q : Fin 12 → ℝ²} (hinj : Function.Injective q) (hq : IsCcwConvexPolygon q)
    {b c : Fin 12} (hU : (caseCnf b c).Unsat) (h1 : Cap q 0 b) (h2 : Cap q b c) (h3 : Cap q c 0) :
    ∃ v : Fin 12, 6 ≤ {d : ℝ | ∃ j : Fin 12, j ≠ v ∧ d = dist (q v) (q j)}.ncard := by
  by_contra hno
  push Not at hno
  have hg := genA_eval (K := 5) (p := q) (by norm_num) hinj hq (fun v => by have := hno v; omega)
  have hU' := hU (fun x => E982C.asg q (E982C.dec x))
  unfold caseCnf at hU'
  rw [CNF.eval_relabel] at hU'
  have hcomp : ((fun x => E982C.asg q (E982C.dec x)) ∘ E982C.enc) = E982C.asg q := by
    funext x
    simp [dec_enc]
  rw [hcomp] at hU'
  have ht : (⟨((E982C.genA 12 5).clauses.toList ++
      (capLits 0 b ++ capLits b c ++ capLits c 0).map fun l => [l]).toArray⟩ :
      CNF (E982C.Atom 12)).eval (E982C.asg q) = true := by
    simp only [CNF.eval, List.all_toArray, List.all_append, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun cl hcl => (Array.all_eq_true_iff_forall_mem.mp hg) cl (by simpa using hcl), ?_⟩
    intro cl hcl
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hcl
    have hv : E982C.asg q l.1 = l.2 := by
      simp only [List.mem_append] at hl
      rcases hl with (hl | hl) | hl
      · exact cap_lits hinj hq h1 l hl
      · exact cap_lits hinj hq h2 l hl
      · exact cap_lits hinj hq h3 l hl
    simp [CNF.Clause.eval, hv]
  exact Bool.noConfusion (ht.symm.trans hU')

private theorem normal_form : ∀ a b c : Fin 12, a < b → b ≤ c →
    (b - a, c - a) ∈ easyCases ++ midCases ++ [(4,8)] ∨ (c - b, a - b) ∈ easyCases ++ midCases ++ [(4,8)] ∨
      (a - c, b - c) ∈ easyCases ++ midCases ++ [(4,8)] := by
  decide +kernel

/-- The smallest enclosing circle, in elementary form: there are vertices `a < b ≤ c` such that every other vertex
sees the two of `a, b, c` it lies between (cyclically) at a non-acute angle. -/
def H1 : Prop := ∀ p : Fin 12 → ℝ², Function.Injective p → IsCcwConvexPolygon p →
  ∃ a b c : Fin 12, a < b ∧ b ≤ c ∧ ∀ x : Fin 12,
    (a < x → x < b → inner ℝ (p a - p x) (p b - p x) ≤ 0) ∧
    (b < x → x < c → inner ℝ (p b - p x) (p c - p x) ≤ 0) ∧
    (x < a ∨ c < x → inner ℝ (p c - p x) (p a - p x) ≤ 0)

/-- The 26 cases in which some cap contains at least five vertices. -/
def H2 : Prop := ∀ bc ∈ ([(1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (7,7), (8,8), (9,9), (10,10), (11,11), (1,2),
    (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (2,4), (2,5), (2,6), (2,8), (2,9), (3,6)] :
    List (Fin 12 × Fin 12)), (caseCnf bc.1 bc.2).Unsat

/-- Caps of sizes (1,4,4), (2,3,4) and (2,4,3). -/
def H3 : Prop := ∀ bc ∈ ([(2,7), (3,7), (3,8)] : List (Fin 12 × Fin 12)), (caseCnf bc.1 bc.2).Unsat

/-- Caps of sizes (3,3,3). -/
def H4 : Prop := (caseCnf 4 8).Unsat

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos982_erdos_982_R1_H2_R1.H1 := by
  intro hgeo h2 h3 h4 p hinj hccw
  obtain ⟨a, b, c, hab, hbc, hx⟩ := hgeo p hinj hccw
  have hab' : a.val < b.val := hab
  have hbc' : b.val ≤ c.val := hbc
  have c1 : Cap p a b := by
    intro x hx'
    simp only [inArc, Bool.and_eq_true, decide_eq_true_eq] at hx'
    have := a.isLt; have := b.isLt; have := x.isLt
    exact (hx x).1 (show a.val < x.val by omega) (show x.val < b.val by omega)
  have c2 : Cap p b c := by
    intro x hx'
    simp only [inArc, Bool.and_eq_true, decide_eq_true_eq] at hx'
    have := c.isLt; have := b.isLt; have := x.isLt
    exact (hx x).2.1 (show b.val < x.val by omega) (show x.val < c.val by omega)
  have c3 : Cap p c a := by
    intro x hx'
    simp only [inArc, Bool.and_eq_true, decide_eq_true_eq] at hx'
    have := c.isLt; have := a.isLt; have := x.isLt
    refine (hx x).2.2 ?_
    rcases Nat.lt_or_ge x.val a.val with h | h
    · exact Or.inl h
    · exact Or.inr (show c.val < x.val by omega)
  have hall : ∀ bc ∈ easyCases ++ midCases ++ [(4,8)], (caseCnf bc.1 bc.2).Unsat := by
    intro bc hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | rfl
    · exact h2 bc hm
    · exact h3 bc hm
    · exact h4
  have key : ∀ r b' c' : Fin 12, (b', c') ∈ easyCases ++ midCases ++ [(4,8)] → Cap p r (b' + r) →
      Cap p (b' + r) (c' + r) → Cap p (c' + r) r →
      ∃ v : Fin 12, 6 ≤ {d : ℝ | ∃ j : Fin 12, j ≠ v ∧ d = dist (p v) (p j)}.ncard := by
    intro r b' c' hm k1 k2 k3
    obtain ⟨v, hv⟩ := refute_case (q := fun i => p (i + r)) (hinj.comp (add_left_injective r)) (rot_ccw hccw r)
      (hall _ hm) (cap_rot r 0 b' (by rwa [zero_add])) (cap_rot r b' c' k2) (cap_rot r c' 0 (by rwa [zero_add]))
    exact ⟨v + r, by rw [← dset_rot]; exact hv⟩
  rcases normal_form a b c hab hbc with h | h | h
  · exact key a (b - a) (c - a) h (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel, sub_add_cancel])
      (by rwa [sub_add_cancel])
  · exact key b (c - b) (a - b) h (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel, sub_add_cancel])
      (by rwa [sub_add_cancel])
  · exact key c (a - c) (b - c) h (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel, sub_add_cancel])
      (by rwa [sub_add_cancel])

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1
