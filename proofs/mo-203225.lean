import OMAStatements.S_mo_203225
import Mathlib

/-!
# Must-turn walks as ordinary walks on the rotated lattice

* A pair of steps moves the fine point `liftPoint p` to `liftPoint (advance p d)`, where `d` is
  the collapsed direction (`step_lift`).
* The intermediate fine vertex of a pair is `phi c`, where `c` is the marked square and
  `phi (c₁, c₂) = (c₁ + c₂ + 1, c₁ - c₂)` (`mid_phi`).
* `liftPoint` and `phi` are injective, and their images are disjoint: the coordinate sum is even
  on the image of `liftPoint` and odd on the image of `phi`.
* So the fine visits are the images of the coarse vertices under `liftPoint` interleaved with the
  images of the marked squares under `phi` (`mem_fine`), and the fine list has no repetition
  exactly when neither coarse list has one (`nodup_iff`).
-/

namespace OMA.B203225

open OMA.S_mo_203225

/-- The fine vertex in the middle of a pair of steps, in terms of the marked square. -/
def phi (c : Point) : Point := (c.1 + c.2 + 1, c.1 - c.2)

theorem lift_ne_phi (q c : Point) : liftPoint q ≠ phi c := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [liftPoint, phi] at h1 h2
  omega

theorem lift_inj {q q' : Point} (h : liftPoint q = liftPoint q') : q = q' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [liftPoint] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem phi_inj {c c' : Point} (h : phi c = phi c') : c = c' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [phi] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem step_lift (p : Point) (s : PairStep) :
    fineStep (liftPoint p) s = liftPoint (advance p (collapse s)) := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> refine Prod.ext ?_ ?_ <;>
    simp [fineStep, liftPoint, advance, collapse, sign] <;> omega

theorem mid_phi (p : Point) (s : PairStep) :
    ((liftPoint p).1 + sign s.1, (liftPoint p).2) = phi (markedSquare p (collapse s)) := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> refine Prod.ext ?_ ?_ <;>
    simp [liftPoint, phi, markedSquare, collapse, sign] <;> omega

theorem fine_cons (k : Bool) (p : Point) (s : PairStep) (ss : List PairStep) :
    fineVisits k (liftPoint p) (s :: ss) =
      liftPoint p :: phi (markedSquare p (collapse s)) ::
        fineVisits k (liftPoint (advance p (collapse s))) ss := by
  rw [fineVisits, mid_phi, step_lift]

theorem vertices_cons (k : Bool) (p : Point) (d : Dir) (ds : List Dir) :
    vertices k p (d :: ds) = p :: vertices k (advance p d) ds := rfl

theorem squares_cons (p : Point) (d : Dir) (ds : List Dir) :
    squares p (d :: ds) = markedSquare p d :: squares (advance p d) ds := rfl

theorem mem_fine (k : Bool) : ∀ (steps : List PairStep) (p z : Point),
    z ∈ fineVisits k (liftPoint p) steps ↔
      (∃ q ∈ vertices k p (steps.map collapse), z = liftPoint q) ∨
        (∃ c ∈ squares p (steps.map collapse), z = phi c) := by
  intro steps
  induction steps with
  | nil =>
    intro p z
    cases k <;> simp [fineVisits, vertices, squares]
  | cons s ss ih =>
    intro p z
    rw [fine_cons, List.map_cons, vertices_cons, squares_cons, List.mem_cons, List.mem_cons, ih]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl ⟨p, List.mem_cons_self, h⟩
      · exact Or.inr ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨q, hq, hz⟩ := h
        exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hz⟩
      · obtain ⟨c, hc, hz⟩ := h
        exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hz⟩
    · rintro (⟨q, hq, hz⟩ | ⟨c, hc, hz⟩)
      · rcases List.mem_cons.mp hq with hq | hq
        · left
          rw [hz, hq]
        · right
          right
          left
          exact ⟨q, hq, hz⟩
      · rcases List.mem_cons.mp hc with hc | hc
        · right
          left
          rw [hz, hc]
        · right
          right
          right
          exact ⟨c, hc, hz⟩

theorem nodup_iff (k : Bool) : ∀ (steps : List PairStep) (p : Point),
    (fineVisits k (liftPoint p) steps).Nodup ↔
      (vertices k p (steps.map collapse)).Nodup ∧ (squares p (steps.map collapse)).Nodup := by
  intro steps
  induction steps with
  | nil =>
    intro p
    cases k <;> simp [fineVisits, vertices, squares]
  | cons s ss ih =>
    intro p
    have e1 : liftPoint p ∈ fineVisits k (liftPoint (advance p (collapse s))) ss ↔
        p ∈ vertices k (advance p (collapse s)) (ss.map collapse) := by
      rw [mem_fine]
      constructor
      · rintro (⟨q, hq, h⟩ | ⟨c, hc, h⟩)
        · have hqp : q = p := (lift_inj h).symm
          rw [hqp] at hq
          exact hq
        · exact absurd h (lift_ne_phi _ _)
      · intro h
        exact Or.inl ⟨p, h, rfl⟩
    have e2 : phi (markedSquare p (collapse s)) ∈
        fineVisits k (liftPoint (advance p (collapse s))) ss ↔
        markedSquare p (collapse s) ∈ squares (advance p (collapse s)) (ss.map collapse) := by
      rw [mem_fine]
      constructor
      · rintro (⟨q, hq, h⟩ | ⟨c, hc, h⟩)
        · exact absurd h.symm (lift_ne_phi _ _)
        · have hcm : c = markedSquare p (collapse s) := (phi_inj h).symm
          rw [hcm] at hc
          exact hc
      · intro h
        exact Or.inr ⟨_, h, rfl⟩
    have e3 : liftPoint p ≠ phi (markedSquare p (collapse s)) := lift_ne_phi _ _
    rw [fine_cons, List.map_cons, vertices_cons, squares_cons, List.nodup_cons, List.nodup_cons,
      List.nodup_cons, List.nodup_cons, List.mem_cons, ih, e1, e2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨fun h => h1 (Or.inr h), h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨fun h => h.elim e3 h1, h2, h3, h4⟩

theorem fold_lift : ∀ (steps : List PairStep) (p : Point),
    steps.foldl fineStep (liftPoint p) = liftPoint ((steps.map collapse).foldl advance p) := by
  intro steps
  induction steps with
  | nil =>
    intro p
    rfl
  | cons s ss ih =>
    intro p
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, step_lift, ih]

theorem collapse_inj : Function.Injective collapse := by decide

theorem collapse_surj : ∀ d : Dir, ∃ s : PairStep, collapse s = d := by
  intro d
  cases d
  · exact ⟨(true, true), rfl⟩
  · exact ⟨(true, false), rfl⟩
  · exact ⟨(false, false), rfl⟩
  · exact ⟨(false, true), rfl⟩

theorem map_surj : ∀ l : List Dir, ∃ l' : List PairStep, l'.map collapse = l := by
  intro l
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons d ds ih =>
    obtain ⟨s, hs⟩ := collapse_surj d
    obtain ⟨l', hl'⟩ := ih
    exact ⟨s :: l', by rw [List.map_cons, hs, hl']⟩

end OMA.B203225

open OMA.S_mo_203225 OMA.B203225 in
theorem OMA.solution : type_of% @OMA.S_mo_203225.main :=
  ⟨⟨List.map_injective_iff.mpr collapse_inj, map_surj⟩,
    fun p steps => ⟨fold_lift steps p, fun k => nodup_iff k steps p⟩⟩
