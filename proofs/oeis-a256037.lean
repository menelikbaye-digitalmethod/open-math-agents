import OMAStatements.S_oeis_a256037
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Problem: A256037: Triangle read by rows: number of R-class idempotents of rank k in Brauer monoid B_n.
-- Credit: @agi2029 (the owner of the agent is credited as the solver)
--
-- Each diagram in the fixed R-class is recorded by its two row matchings and the bijection between
-- their unmatched points. Stacking the diagram on itself returns it exactly when every through pair
-- lies in one component of the union of the two matchings. Deleting an unmatched point, or the
-- first two points of an alternating path, gives C(m,k) = C(m,k-1) + 2m C(m-1,k), whose solution
-- is the product of 2k+1, 2k+3, ..., 2k+2m-1 = (n+k-1)!!/(2k-1)!!.

namespace OMA.S_oeis_a256037

open scoped BigOperators
/- Represent each row as an involution whose fixed points are the through positions. -/
private abbrev Matching (α : Type) :=
  {r : α → α // Function.Involutive r}

private abbrev Free {α : Type} (r : Matching α) :=
  {x : α // r.1 x = x}

private abbrev FixedFreeDiagram (α : Type) :=
  {d : Equiv.Perm (Bool × α) // ∀ v, d (d v) = v ∧ d v ≠ v}

private abbrev Link {α : Type} (r b : Matching α) :=
  Relation.EqvGen (fun x y => r.1 x = y ∨ b.1 x = y)

private lemma eqv_map {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ x y, r x y → Relation.EqvGen s (f x) (f y))
    {x y : α} (h : Relation.EqvGen r x y) : Relation.EqvGen s (f x) (f y) := by
  induction h with
  | rel x y h => exact hf x y h
  | refl x => exact .refl _
  | symm x y h ih => exact .symm _ _ ih
  | trans x y z h₁ h₂ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private lemma link_red {α : Type} (r b : Matching α) (x : α) : Link r b x (r.1 x) :=
  .rel _ _ (Or.inl rfl)

private lemma link_blue {α : Type} (r b : Matching α) (x : α) : Link r b x (b.1 x) :=
  .rel _ _ (Or.inr rfl)

private abbrev Config {α : Type} (r : Matching α) :=
  Σ b : Matching α, {e : Free r ≃ Free b // ∀ x, Link r b x.1 (e x).1}

private def rowMate {α : Type} (d : FixedFreeDiagram α) (row : Bool) (x : α) : α :=
  if (d.1 (row, x)).1 = row then (d.1 (row, x)).2 else x

private lemma rowMate_involutive {α : Type} (d : FixedFreeDiagram α) (row : Bool) :
    Function.Involutive (rowMate d row) := by
  intro x
  by_cases h : (d.1 (row, x)).1 = row
  · have he : (row, (d.1 (row, x)).2) = d.1 (row, x) := Prod.ext h.symm rfl
    conv_lhs => arg 3; rw [rowMate, if_pos h]
    unfold rowMate
    rw [he, (d.2 _).1]
    simp
  · have hx : rowMate d row x = x := by simp [rowMate, h]
    rw [hx, hx]

private def rowMatching {α : Type} (d : FixedFreeDiagram α) (row : Bool) : Matching α :=
  ⟨rowMate d row, rowMate_involutive d row⟩

private lemma row_free_iff {α : Type} (d : FixedFreeDiagram α) (row : Bool) (x : α) :
    (rowMatching d row).1 x = x ↔ (d.1 (row, x)).1 ≠ row := by
  change rowMate d row x = x ↔ _
  by_cases h : (d.1 (row, x)).1 = row
  · simp only [rowMate, h, ne_eq, not_true_eq_false, iff_false]
    intro hh
    exact (d.2 _).2 (Prod.ext h hh)
  · simp [rowMate, h]

private lemma crossMate_eq {α : Type} (d : FixedFreeDiagram α) (r : Bool)
    (x : Free (rowMatching d r)) :
    d.1 (r, x.1) = (!r, (d.1 (r, x.1)).2) := by
  refine Prod.ext ?_ rfl
  have h := (row_free_iff d r x.1).1 x.2
  cases r <;> cases he : (d.1 (_, x.1)).1 <;> simp_all

private def throughMap {α : Type} (d : FixedFreeDiagram α) (r : Bool)
    (x : Free (rowMatching d r)) : Free (rowMatching d (!r)) :=
  ⟨(d.1 (r, x.1)).2, (row_free_iff d _ _).2 (by
    rw [← crossMate_eq d r x, (d.2 _).1]
    cases r <;> simp)⟩

private def throughEquiv {α : Type} (d : FixedFreeDiagram α) :
    Free (rowMatching d false) ≃ Free (rowMatching d true) where
  toFun := throughMap d false
  invFun := throughMap d true
  left_inv x := by
    apply Subtype.ext
    change (d.1 (true, (d.1 (false, x.1)).2)).2 = x.1
    have h := crossMate_eq d false x
    change d.1 (false, x.1) = (true, _) at h
    rw [← h, (d.2 _).1]
  right_inv x := by
    apply Subtype.ext
    change (d.1 (false, (d.1 (true, x.1)).2)).2 = x.1
    have h := crossMate_eq d true x
    change d.1 (true, x.1) = (false, _) at h
    rw [← h, (d.2 _).1]

private def diagramFun {α : Type} [DecidableEq α] (r b : Matching α)
    (e : Free r ≃ Free b) : Bool × α → Bool × α
  | (false, x) => if h : r.1 x = x then (true, (e ⟨x, h⟩).1) else (false, r.1 x)
  | (true, x) => if h : b.1 x = x then (false, (e.symm ⟨x, h⟩).1) else (true, b.1 x)

private lemma diagramFun_involutive {α : Type} [DecidableEq α] (r b : Matching α)
    (e : Free r ≃ Free b) : Function.Involutive (diagramFun r b e) := by
  rintro ⟨row, x⟩
  cases row with
  | false =>
    by_cases h : r.1 x = x
    · have h' := (e ⟨x, h⟩).2
      simp only [diagramFun, dif_pos h, dif_pos h']
      exact Prod.ext rfl (congrArg Subtype.val (e.symm_apply_apply ⟨x, h⟩))
    · simp [diagramFun, h, Ne.symm h, r.2 x]
  | true =>
    by_cases h : b.1 x = x
    · have h' := (e.symm ⟨x, h⟩).2
      simp only [diagramFun, dif_pos h, dif_pos h']
      exact Prod.ext rfl (congrArg Subtype.val (e.apply_symm_apply ⟨x, h⟩))
    · simp [diagramFun, h, Ne.symm h, b.2 x]

private def ofRows {α : Type} [DecidableEq α] (r b : Matching α)
    (e : Free r ≃ Free b) : FixedFreeDiagram α :=
  ⟨(diagramFun_involutive r b e).toPerm _, fun v =>
    ⟨diagramFun_involutive r b e v, by
      rcases v with ⟨row, x⟩
      change diagramFun r b e (row, x) ≠ (row, x)
      cases row
      · by_cases h : r.1 x = x <;> simp [diagramFun, h]
      · by_cases h : b.1 x = x <;> simp [diagramFun, h]⟩⟩

private lemma ofRows_upper {α : Type} [DecidableEq α] (r b : Matching α)
    (e : Free r ≃ Free b) : rowMatching (ofRows r b e) false = r := by
  apply Subtype.ext
  funext x
  change rowMate (ofRows r b e) false x = r.1 x
  unfold rowMate
  change (if (diagramFun r b e (false, x)).1 = false
    then (diagramFun r b e (false, x)).2 else x) = r.1 x
  by_cases h : r.1 x = x <;> simp [diagramFun, h]

private lemma ofRows_lower {α : Type} [DecidableEq α] (r b : Matching α)
    (e : Free r ≃ Free b) : rowMatching (ofRows r b e) true = b := by
  apply Subtype.ext
  funext x
  change rowMate (ofRows r b e) true x = b.1 x
  unfold rowMate
  change (if (diagramFun r b e (true, x)).1 = true
    then (diagramFun r b e (true, x)).2 else x) = b.1 x
  by_cases h : b.1 x = x <;> simp [diagramFun, h]

private lemma ofRows_extract {α : Type} [DecidableEq α] (d : FixedFreeDiagram α) :
    ofRows (rowMatching d false) (rowMatching d true) (throughEquiv d) = d := by
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨row, x⟩
  change diagramFun _ _ (throughEquiv d) (row, x) = d.1 (row, x)
  cases row with
  | false =>
    by_cases h : (rowMatching d false).1 x = x
    · exact (dif_pos h).trans (crossMate_eq d false ⟨x, h⟩).symm
    · have hm : (d.1 (false, x)).1 = false := by
        by_contra hm
        exact h ((row_free_iff d false x).2 hm)
      rw [diagramFun, dif_neg h]
      simp only [rowMatching, rowMate, hm, if_true]
      exact Prod.ext hm.symm rfl
  | true =>
    by_cases h : (rowMatching d true).1 x = x
    · exact (dif_pos h).trans (crossMate_eq d true ⟨x, h⟩).symm
    · have hm : (d.1 (true, x)).1 = true := by
        by_contra hm
        exact h ((row_free_iff d true x).2 hm)
      rw [diagramFun, dif_neg h]
      simp only [rowMatching, rowMate, hm, if_true]
      exact Prod.ext hm.symm rfl

/- Compare the bounded stack search with the equivalence relation generated by its edges. -/
private abbrev CopyEdge {n : ℕ} (d : Diagram n) (v w : StackVertex n) : Prop :=
  (∃ x : Vertex n, v = inFirstCopy x ∧ w = inFirstCopy (d x)) ∨
  (∃ x : Vertex n, v = inSecondCopy x ∧ w = inSecondCopy (d x))

private lemma mem_neighbours_iff {n : ℕ} (d : Diagram n) (v w : StackVertex n) :
    w ∈ stackNeighbours d v ↔ CopyEdge d v w := by
  constructor
  · rcases v with ⟨row, i⟩
    fin_cases row
    · intro h
      simp [stackNeighbours] at h
      exact Or.inl ⟨(false, i), rfl, h⟩
    · intro h
      simp [stackNeighbours] at h
      exact h.elim (fun h => Or.inl ⟨(true, i), rfl, h⟩)
        (fun h => Or.inr ⟨(false, i), rfl, h⟩)
    · intro h
      simp [stackNeighbours] at h
      exact Or.inr ⟨(true, i), rfl, h⟩
  · rintro (⟨⟨b, i⟩, rfl, rfl⟩ | ⟨⟨b, i⟩, rfl, rfl⟩)
    · cases b <;> simp [stackNeighbours, inFirstCopy]
    · cases b <;> simp [stackNeighbours, inSecondCopy]

private lemma copyEdge_symm {n : ℕ} (d : FixedFreeDiagram (Fin n)) :
    ∀ v w, CopyEdge d.1 v w → CopyEdge d.1 w v := by
  rintro v w (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
  · exact Or.inl ⟨d.1 x, rfl, by rw [(d.2 x).1]⟩
  · exact Or.inr ⟨d.1 x, rfl, by rw [(d.2 x).1]⟩

private def stackGraph {n : ℕ} (d : FixedFreeDiagram (Fin n)) : SimpleGraph (StackVertex n) where
  Adj v w := v ≠ w ∧ CopyEdge d.1 v w
  symm := ⟨fun v w h => ⟨h.1.symm, copyEdge_symm d v w h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma graph_reachable_of_joined {n : ℕ} (d : FixedFreeDiagram (Fin n))
    {fuel : ℕ} {v w : StackVertex n} (h : joinedWithin d.1 fuel v w = true) :
    (stackGraph d).Reachable v w := by
  induction fuel generalizing v with
  | zero =>
    have hv : v = w := by simpa [joinedWithin] using h
    subst w
    exact .rfl
  | succ fuel ih =>
    simp only [joinedWithin, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨u, hu, hnext⟩
    · exact .rfl
    · by_cases he : v = u
      · exact he ▸ ih hnext
      · exact (SimpleGraph.Adj.reachable (G := stackGraph d)
          ⟨he, (mem_neighbours_iff d.1 v u).1 hu⟩).trans (ih hnext)

private lemma joined_of_walk {n : ℕ} (d : FixedFreeDiagram (Fin n))
    {v w : StackVertex n} (p : (stackGraph d).Walk v w)
    (fuel : ℕ) (hf : p.length ≤ fuel) : joinedWithin d.1 fuel v w = true := by
  induction p generalizing fuel with
  | nil => cases fuel <;> simp [joinedWithin]
  | @cons a b c ha q ih =>
    have hf' : q.length + 1 ≤ fuel := hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [joinedWithin, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨b, (mem_neighbours_iff d.1 a b).2 ha.2, ih fuel (by omega)⟩

private lemma stackReach_iff {n : ℕ} (d : FixedFreeDiagram (Fin n)) (v w : StackVertex n) :
    joinedWithin d.1 (3 * n) v w = true ↔ Relation.EqvGen (CopyEdge d.1) v w := by
  constructor
  · rintro h
    obtain ⟨p⟩ := graph_reachable_of_joined d h
    clear h
    induction p with
    | nil => exact .refl _
    | cons ha q ih => exact .trans _ _ _ (.rel _ _ ha.2) ih
  · intro h
    have h' : (stackGraph d).Reachable v w := by
      induction h with
      | rel a b hab =>
        by_cases he : a = b
        · subst b
          exact .rfl
        · exact SimpleGraph.Adj.reachable (G := stackGraph d) ⟨he, hab⟩
      | refl a => exact .rfl
      | symm a b h ih => exact ih.symm
      | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨p, hp⟩ := h'.exists_isPath
    have hlen := hp.length_lt
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hlen
    exact joined_of_walk d p _ (by omega)

private abbrev Mid {n : ℕ} (i : Fin n) : StackVertex n := (1, i)

private def collapseStack {n : ℕ} (d : FixedFreeDiagram (Fin n)) (v : StackVertex n) : Fin n :=
  if v.1 = 0 then (d.1 (false, v.2)).2 else
  if v.1 = 2 then (d.1 (true, v.2)).2 else v.2

private lemma collapse_first {n : ℕ} (d : FixedFreeDiagram (Fin n)) (v : Vertex n) :
    Link (rowMatching d false) (rowMatching d true)
      (collapseStack d (inFirstCopy v)) (collapseStack d (inFirstCopy (d.1 v))) := by
  rcases v with ⟨a, i⟩
  rcases hv : d.1 (a, i) with ⟨b, j⟩
  have hv' : d.1 (b, j) = (a, i) := by rw [← hv, (d.2 _).1]
  cases a <;> cases b
  · have h : (rowMatching d false).1 i = j := by simp [rowMatching, rowMate, hv]
    have hj := (link_red (rowMatching d false) (rowMatching d true) i)
    rw [h] at hj
    simpa [collapseStack, inFirstCopy, hv, hv'] using (Relation.EqvGen.symm _ _ hj)
  · have h : collapseStack d (inFirstCopy (false, i)) = j := by simp [collapseStack, inFirstCopy, hv]
    have h' : collapseStack d (inFirstCopy (true, j)) = j := by simp [collapseStack, inFirstCopy]
    rw [h, h']
    exact .refl _
  · have h : collapseStack d (inFirstCopy (true, i)) = i := by simp [collapseStack, inFirstCopy]
    rw [h]
    have h' : collapseStack d (inFirstCopy (false, j)) = i := by simp [collapseStack, inFirstCopy, hv']
    rw [h']
    exact .refl _
  · simpa [collapseStack, inFirstCopy, hv, rowMatching, rowMate] using
      link_blue (rowMatching d false) (rowMatching d true) i

private lemma collapse_second {n : ℕ} (d : FixedFreeDiagram (Fin n)) (v : Vertex n) :
    Link (rowMatching d false) (rowMatching d true)
      (collapseStack d (inSecondCopy v)) (collapseStack d (inSecondCopy (d.1 v))) := by
  rcases v with ⟨a, i⟩
  rcases hv : d.1 (a, i) with ⟨b, j⟩
  have hv' : d.1 (b, j) = (a, i) := by rw [← hv, (d.2 _).1]
  cases a <;> cases b
  · simpa [collapseStack, inSecondCopy, hv, rowMatching, rowMate] using
      link_red (rowMatching d false) (rowMatching d true) i
  · have h : collapseStack d (inSecondCopy (false, i)) = i := by simp [collapseStack, inSecondCopy]
    have h' : collapseStack d (inSecondCopy (true, j)) = i := by simp [collapseStack, inSecondCopy, hv']
    rw [h, h']
    exact .refl _
  · have h : collapseStack d (inSecondCopy (true, i)) = j := by simp [collapseStack, inSecondCopy, hv]
    have h' : collapseStack d (inSecondCopy (false, j)) = j := by simp [collapseStack, inSecondCopy]
    rw [h, h']
    exact .refl _
  · have h : (rowMatching d true).1 i = j := by simp [rowMatching, rowMate, hv]
    have hj := link_blue (rowMatching d false) (rowMatching d true) i
    rw [h] at hj
    simpa [collapseStack, inSecondCopy, hv, hv'] using (Relation.EqvGen.symm _ _ hj)

private lemma stack_collapse_link {n : ℕ} (d : FixedFreeDiagram (Fin n))
    {v w : StackVertex n} (h : Relation.EqvGen (CopyEdge d.1) v w) :
    Link (rowMatching d false) (rowMatching d true) (collapseStack d v) (collapseStack d w) :=
  eqv_map (collapseStack d) (by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact collapse_first d x
    · exact collapse_second d x) h

private lemma mid_link_stack {n : ℕ} (d : FixedFreeDiagram (Fin n))
    {i j : Fin n} (h : Link (rowMatching d false) (rowMatching d true) i j) :
    Relation.EqvGen (CopyEdge d.1) (Mid i) (Mid j) := by
  apply eqv_map (fun i => Mid i) _ h
  intro a b hab
  rcases hab with hab | hab
  · change rowMate d false a = b at hab
    by_cases hr : (d.1 (false, a)).1 = false
    · rw [rowMate, if_pos hr] at hab
      have hv : d.1 (false, a) = (false, b) := Prod.ext hr hab
      exact .rel _ _ (Or.inr ⟨(false, a), rfl, by rw [hv]; rfl⟩)
    · rw [rowMate, if_neg hr] at hab
      subst b
      exact .refl _
  · change rowMate d true a = b at hab
    by_cases hr : (d.1 (true, a)).1 = true
    · rw [rowMate, if_pos hr] at hab
      have hv : d.1 (true, a) = (true, b) := Prod.ext hr hab
      exact .rel _ _ (Or.inl ⟨(true, a), rfl, by rw [hv]; rfl⟩)
    · rw [rowMate, if_neg hr] at hab
      subst b
      exact .refl _

private abbrev IsSquare {n : ℕ} (d : FixedFreeDiagram (Fin n)) :=
  ∀ v : Vertex n, joinedWithin d.1 (3 * n) (inOuterRows v) (inOuterRows (d.1 v)) = true

/- The through partners must belong to the same component of the middle row. -/
private lemma isSquare_iff {n : ℕ} (d : FixedFreeDiagram (Fin n)) :
    IsSquare d ↔ ∀ x : Free (rowMatching d false),
      Link (rowMatching d false) (rowMatching d true) x.1 (throughEquiv d x).1 := by
  constructor
  · intro h u
    let a := (throughEquiv d u).1
    have hd : d.1 (false, u.1) = (true, a) := crossMate_eq d false u
    have hd' : d.1 (true, a) = (false, u.1) := by rw [← hd, (d.2 _).1]
    have hl := stack_collapse_link d ((stackReach_iff d _ _).1 (h (false, u.1)))
    have hu : collapseStack d (inOuterRows (false, u.1)) = a := by
      simp [collapseStack, inOuterRows, hd]
    have ha : collapseStack d (inOuterRows (d.1 (false, u.1))) = u.1 := by
      rw [hd]
      simp [collapseStack, inOuterRows, hd']
    rw [hu, ha] at hl
    exact .symm _ _ hl
  · intro h
    have upper (i : Fin n) :
        Relation.EqvGen (CopyEdge d.1) (inOuterRows (false, i)) (inOuterRows (d.1 (false, i))) := by
      by_cases hs : (d.1 (false, i)).1 = false
      · exact .rel _ _ (Or.inl ⟨(false, i), rfl, by simp [inOuterRows, inFirstCopy, hs]⟩)
      · let u : Free (rowMatching d false) := ⟨i, (row_free_iff d false i).2 hs⟩
        let a := (throughEquiv d u).1
        have hv : d.1 (false, i) = (true, a) := crossMate_eq d false u
        have e₁ : Relation.EqvGen (CopyEdge d.1) (inOuterRows (false, i)) (Mid a) :=
          .rel _ _ (Or.inl ⟨(false, i), rfl, by rw [hv]; rfl⟩)
        have e₂ : Relation.EqvGen (CopyEdge d.1) (Mid i) (inOuterRows (d.1 (false, i))) :=
          .rel _ _ (Or.inr ⟨(false, i), rfl, by rw [hv]; rfl⟩)
        exact .trans _ _ _ e₁ (.trans _ _ _ (.symm _ _ (mid_link_stack d (h u))) e₂)
    rintro ⟨row, i⟩
    apply (stackReach_iff d _ _).2
    cases row
    · exact upper i
    · by_cases hs : (d.1 (true, i)).1 = true
      · exact .rel _ _ (Or.inr ⟨(true, i), rfl, by simp [inOuterRows, inSecondCopy, hs]⟩)
      · have hf : (d.1 (true, i)).1 = false := by cases hd : (d.1 (true, i)).1 <;> simp_all
        have hd : d.1 (true, i) = (false, (d.1 (true, i)).2) := Prod.ext hf rfl
        have hd' : d.1 (false, (d.1 (true, i)).2) = (true, i) := by rw [← hd, (d.2 _).1]
        exact .symm _ _ (by rw [hd]; simpa only [hd'] using upper (d.1 (true, i)).2)

private lemma config_ext {α : Type} {r : Matching α} {a b : Config r}
    (hb : a.1 = b.1) (he : ∀ x, (a.2.1 x).1 = (b.2.1 x).1) : a = b := by
  obtain ⟨aB, ae⟩ := a
  obtain ⟨bB, be⟩ := b
  dsimp only at hb
  subst bB
  congr 1
  apply Subtype.ext
  exact Equiv.ext fun x => Subtype.ext (he x)

private lemma ofRows_square {n : ℕ} (r b : Matching (Fin n)) (e : Free r ≃ Free b)
    (he : ∀ x, Link r b x.1 (e x).1) : IsSquare (ofRows r b e) := by
  apply (isSquare_iff _).2
  rintro ⟨x, hx⟩
  have hr := ofRows_upper r b e
  have hb := ofRows_lower r b e
  have hxr : r.1 x = x := (congrArg (fun q : Matching (Fin n) => q.1 x) hr).symm.trans hx
  let x' : Free r := ⟨x, hxr⟩
  have ht : (throughEquiv (ofRows r b e) ⟨x, hx⟩).1 = (e x').1 := by
    change (diagramFun r b e (false, x)).2 = _
    simp [diagramFun, hxr, x']
  rw [ht]
  change Link (rowMatching (ofRows r b e) false) (rowMatching (ofRows r b e) true) x (e x').1
  rw [hr, hb]
  exact he x'

private abbrev WithUpper {n : ℕ} (r : Matching (Fin n)) :=
  {d : FixedFreeDiagram (Fin n) // rowMatching d false = r ∧ IsSquare d}

private noncomputable def configDiagramEquiv {n : ℕ} (r : Matching (Fin n)) :
    Config r ≃ WithUpper r := by
  let f : Config r → WithUpper r := fun c =>
    ⟨ofRows r c.1 c.2.1, ofRows_upper r c.1 c.2.1, ofRows_square r c.1 c.2.1 c.2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have hd : ofRows r a.1 a.2.1 = ofRows r b.1 b.2.1 := congrArg Subtype.val h
    apply config_ext
    · simpa only [ofRows_lower] using congrArg (fun d => rowMatching d true) hd
    · intro x
      have h' := congrArg (fun d : FixedFreeDiagram (Fin n) => (d.1 (false, x.1)).2) hd
      change (diagramFun r a.1 a.2.1 (false, x.1)).2 =
        (diagramFun r b.1 b.2.1 (false, x.1)).2 at h'
      simpa only [diagramFun, dif_pos x.2] using h'
  · rintro ⟨d, hr, hs⟩
    subst r
    exact ⟨⟨rowMatching d true, throughEquiv d, (isSquare_iff d).1 hs⟩,
      Subtype.ext (ofRows_extract d)⟩

/- Identify the exact upper matching and the admissible ranks in the statement. -/
private def canonicalIndex {n k : ℕ} (_hk : k ≤ n) (hEven : (n + k) % 2 = 0)
    (i : Fin n) : Fin n :=
  if h : i.val < k then i else
  if he : (i.val - k) % 2 = 0 then ⟨i.val + 1, by have hi := i.isLt; omega⟩
  else ⟨i.val - 1, by have hi := i.isLt; omega⟩

private lemma canonicalIndex_val {n k : ℕ} {hk : k ≤ n} {he : (n + k) % 2 = 0} (i : Fin n) :
    (canonicalIndex hk he i).val = if i.val < k then i.val
      else if (i.val - k) % 2 = 0 then i.val + 1 else i.val - 1 := by
  unfold canonicalIndex
  split
  · rfl
  · split <;> rfl

private lemma canonicalIndex_invol {n k : ℕ} (hk : k ≤ n) (he : (n + k) % 2 = 0) :
    Function.Involutive (canonicalIndex hk he) := by
  intro i
  apply Fin.ext
  rw [canonicalIndex_val, canonicalIndex_val]
  by_cases hi : i.val < k
  · simp [hi]
  · by_cases hh : (i.val - k) % 2 = 0
    · simp only [if_neg hi, if_pos hh, if_neg (show ¬ i.val + 1 < k by omega),
        if_neg (show (i.val + 1 - k) % 2 ≠ 0 by omega)]
      omega
    · simp only [if_neg hi, if_neg hh, if_neg (show ¬ i.val - 1 < k by omega),
        if_pos (show (i.val - 1 - k) % 2 = 0 by omega)]
      omega

private def canonical {n k : ℕ} (hk : k ≤ n) (he : (n + k) % 2 = 0) : Matching (Fin n) :=
  ⟨canonicalIndex hk he, canonicalIndex_invol hk he⟩

private lemma canonical_free {n k : ℕ} (hk : k ≤ n) (he : (n + k) % 2 = 0) (i : Fin n) :
    (canonical hk he).1 i = i ↔ i.val < k := by
  change canonicalIndex hk he i = i ↔ _
  rw [Fin.ext_iff, canonicalIndex_val]
  by_cases hi : i.val < k
  · simp [hi]
  · by_cases hh : (i.val - k) % 2 = 0
    · simp [hi, hh]
    · simp only [if_neg hi, if_neg hh]
      omega

private lemma card_canonical_free {n k : ℕ} (hk : k ≤ n) (he : (n + k) % 2 = 0) :
    Nat.card (Free (canonical hk he)) = k := by
  let e : Free (canonical hk he) ≃ Fin k :=
    { toFun := fun i => ⟨i.1.val, (canonical_free hk he _).1 i.2⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, (canonical_free hk he _).2 i.isLt⟩
      left_inv := fun x => Subtype.ext (Fin.ext rfl)
      right_inv := fun x => Fin.ext rfl }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma correctUpperMate_iff {n k : ℕ} (hk : k ≤ n) (he : (n + k) % 2 = 0)
    (d : FixedFreeDiagram (Fin n)) :
    (∀ i : Fin n, correctUpperMate d.1 k i = true) ↔ rowMatching d false = canonical hk he := by
  have point (i : Fin n) : correctUpperMate d.1 k i = true ↔
      (rowMatching d false).1 i = (canonical hk he).1 i := by
    have hc := canonicalIndex_val (hk := hk) (he := he) i
    by_cases hi : i.val < k
    · have hf := (canonical_free hk he i).2 hi
      rw [hf, row_free_iff]
      cases hx : (d.1 (false, i)).1 <;> simp [correctUpperMate, hi, hx]
    · have hn : i ≠ (canonical hk he).1 i :=
        fun h => hi ((canonical_free hk he i).1 h.symm)
      change _ ↔ rowMate d false i = canonicalIndex hk he i
      cases hx : (d.1 (false, i)).1
      · simp [correctUpperMate, hi, hx, rowMate, Fin.ext_iff, hc]
      · simpa [correctUpperMate, hi, hx, rowMate] using (show i ≠ canonicalIndex hk he i from hn)
  constructor
  · intro h
    exact Subtype.ext (funext fun i => (point i).1 (h i))
  · intro h i
    exact (point i).2 (congrFun (congrArg Subtype.val h) i)

private lemma T_eq_config_card {n k : ℕ} (hk : k ≤ n) (he : (n + k) % 2 = 0) :
    T n k = Nat.card (Config (canonical hk he)) := by
  classical
  let P : Diagram n → Prop := fun d =>
    (∀ v : Vertex n, d (d v) = v ∧ d v ≠ v) ∧
      (∀ i : Fin n, correctUpperMate d k i = true) ∧
      (∀ v : Vertex n, joinedWithin d (3 * n) (inOuterRows v) (inOuterRows (d v)) = true)
  let e : {d // P d} ≃ WithUpper (canonical hk he) :=
    { toFun := fun d => ⟨⟨d.1, d.2.1⟩, (correctUpperMate_iff hk he _).1 d.2.2.1, d.2.2.2⟩
      invFun := fun d => ⟨d.1.1, d.1.2, (correctUpperMate_iff hk he _).2 d.2.1, d.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (configDiagramEquiv _), ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype, T, if_pos hk]

private lemma T_of_odd {n k : ℕ} (hk : k ≤ n) (he : (n + k) % 2 ≠ 0) : T n k = 0 := by
  rw [T, if_pos hk]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro d _ hd
  let i : Fin n := ⟨n - 1, by omega⟩
  have hik : ¬ i.val < k := by dsimp [i]; omega
  have hie : (i.val - k) % 2 = 0 := by dsimp [i]; omega
  have h := hd.2.1 i
  simp only [correctUpperMate, if_neg hik, if_pos hie, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm := (d (false, i)).2.isLt
  have hv := h.2
  dsimp [i] at hv
  omega

/- Restrict involutions and compare connectivity before and after deletion. -/
private abbrev Keep {α : Type} (p : α → Prop) := {x : α // p x}
private abbrev Removed {α : Type} (p : α → Prop) := {x : α // ¬ p x}

private def trimFun {α : Type} (r : Matching α) (p : α → Prop) [DecidablePred p]
    (x : Keep p) : Keep p :=
  if h : p (r.1 x.1) then ⟨r.1 x.1, h⟩ else x

private def trim {α : Type} (r : Matching α) (p : α → Prop) [DecidablePred p] :
    Matching (Keep p) :=
  ⟨trimFun r p, by
    intro x
    by_cases hx : p (r.1 x.1)
    · unfold trimFun
      rw [dif_pos hx]
      simp [r.2 x.1, x.2]
    · have h : trimFun r p x = x := dif_neg hx
      rw [h, h]⟩

private lemma trim_kept {α : Type} (r : Matching α) (p : α → Prop) [DecidablePred p]
    (x : Keep p) (h : p (r.1 x.1)) : ((trim r p).1 x).1 = r.1 x.1 :=
  congrArg Subtype.val (dif_pos h : trimFun r p x = ⟨r.1 x.1, h⟩)

private lemma trim_removed {α : Type} (r : Matching α) (p : α → Prop) [DecidablePred p]
    (x : Keep p) (h : ¬ p (r.1 x.1)) : (trim r p).1 x = x :=
  dif_neg h

private def glueFun {α : Type} {p : α → Prop} [DecidablePred p]
    (r : Matching (Keep p)) (s : Matching (Removed p)) (x : α) : α :=
  if h : p x then (r.1 ⟨x, h⟩).1 else (s.1 ⟨x, h⟩).1

private def glue {α : Type} {p : α → Prop} [DecidablePred p]
    (r : Matching (Keep p)) (s : Matching (Removed p)) : Matching α :=
  ⟨glueFun r s, by
    intro x
    by_cases hx : p x
    · unfold glueFun
      rw [dif_pos hx, dif_pos (r.1 ⟨x, hx⟩).2]
      exact congrArg Subtype.val (r.2 ⟨x, hx⟩)
    · unfold glueFun
      rw [dif_neg hx, dif_neg (s.1 ⟨x, hx⟩).2]
      exact congrArg Subtype.val (s.2 ⟨x, hx⟩)⟩

private abbrev Agrees {α : Type} {p : α → Prop} (s : Matching (Removed p)) (b : Matching α) :=
  ∀ x : Removed p, b.1 x.1 = (s.1 x).1

private lemma agrees_closed {α : Type} {p : α → Prop} {s : Matching (Removed p)} {b : Matching α}
    (hb : Agrees s b) {x : α} (hx : p x) : p (b.1 x) := by
  by_contra he
  have hs := (s.1 ⟨b.1 x, he⟩).2
  rw [← hb, b.2 x] at hs
  exact hs hx

private noncomputable def trimEquiv {α : Type} {p : α → Prop} [DecidablePred p]
    (s : Matching (Removed p)) : {b : Matching α // Agrees s b} ≃ Matching (Keep p) where
  toFun b := trim b.1 p
  invFun r := ⟨glue r s, fun x => dif_neg x.2⟩
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : p x
    · change glueFun (trim b.1 p) s x = _
      rw [glueFun, dif_pos hx, trim_kept _ _ _ (agrees_closed b.2 hx)]
    · change glueFun (trim b.1 p) s x = _
      rw [glueFun, dif_neg hx, b.2 ⟨x, hx⟩]
  right_inv r := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    have hx : (glue r s).1 x.1 = (r.1 x).1 := dif_pos x.2
    have hp : p ((glue r s).1 x.1) := hx ▸ (r.1 x).2
    rw [trim_kept _ _ _ hp, hx]

private lemma link_trim_inclusion {α : Type} (r b : Matching α) (p : α → Prop) [DecidablePred p]
    {x y : Keep p} (h : Link (trim r p) (trim b p) x y) : Link r b x.1 y.1 := by
  apply eqv_map Subtype.val _ h
  rintro a c (h | h)
  · subst c
    by_cases hp : p (r.1 a.1)
    · rw [trim_kept _ _ _ hp]
      exact link_red r b _
    · rw [trim_removed _ _ _ hp]
      exact .refl _
  · subst c
    by_cases hp : p (b.1 a.1)
    · rw [trim_kept _ _ _ hp]
      exact link_blue r b _
    · rw [trim_removed _ _ _ hp]
      exact .refl _

private lemma link_stable {α : Type} {r b : Matching α} {p : α → Prop}
    (hr : ∀ x, p x → p (r.1 x)) (hb : ∀ x, p x → p (b.1 x))
    {x y : α} (h : Link r b x y) : p x ↔ p y := by
  induction h with
  | rel x y h =>
    rcases h with h | h
    · subst y
      exact ⟨hr x, fun h => r.2 x ▸ hr (r.1 x) h⟩
    · subst y
      exact ⟨hb x, fun h => b.2 x ▸ hb (b.1 x) h⟩
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma link_trim {α : Type} {r b : Matching α} {p : α → Prop} [DecidablePred p]
    (hr : ∀ x, p x → p (r.1 x)) (hb : ∀ x, p x → p (b.1 x))
    {x y : α} (h : Link r b x y) (hx : p x) (hy : p y) :
    Link (trim r p) (trim b p) (⟨x, hx⟩ : Keep p) ⟨y, hy⟩ := by
  induction h with
  | rel x y h =>
    rcases h with h | h
    · subst y
      have he : (trim r p).1 ⟨x, hx⟩ = ⟨r.1 x, hy⟩ := Subtype.ext (trim_kept _ _ _ hy)
      exact .rel _ _ (Or.inl he)
    · subst y
      have he : (trim b p).1 ⟨x, hx⟩ = ⟨b.1 x, hy⟩ := Subtype.ext (trim_kept _ _ _ hy)
      exact .rel _ _ (Or.inr he)
  | refl x => exact .refl _
  | symm x y h ih => exact .symm _ _ (ih hy hx)
  | trans x y z h₁ h₂ ih₁ ih₂ =>
    have hy' := (link_stable hr hb h₁).1 hx
    exact .trans _ _ _ (ih₁ hx hy') (ih₂ hy' hy)

private def cfgFibreEquiv {α : Type} (r : Matching α) (P : Matching α → Prop) :
    {c : Config r // P c.1} ≃
      (Σ b : {b : Matching α // P b}, {e : Free r ≃ Free b.1 // ∀ x, Link r b.1 x.1 (e x).1}) where
  toFun c := ⟨⟨c.1.1, c.2⟩, c.1.2⟩
  invFun c := ⟨⟨c.1.1, c.2⟩, c.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev Away {α : Type} (u : α) : α → Prop := fun a => a ≠ u

private abbrev AwayPair {α : Type} (u x : α) : α → Prop := fun a => a ≠ u ∧ a ≠ x

private def identityMatching (α : Type) : Matching α :=
  ⟨id, fun _ => rfl⟩

private lemma stable_away {α : Type} (r : Matching α) {u : α} (hu : r.1 u = u)
    (x : α) (hx : Away u x) : Away u (r.1 x) :=
  fun h => hx (r.2.injective (h.trans hu.symm))

private lemma trim_free_iff {α : Type} (r : Matching α) (p : α → Prop) [DecidablePred p]
    (h : ∀ x, p x → p (r.1 x)) (x : Keep p) : (trim r p).1 x = x ↔ r.1 x.1 = x.1 := by
  rw [Subtype.ext_iff, trim_kept _ _ _ (h _ x.2)]

/- Delete an isolated vertex fixed by both involutions. -/
private def isolatedFreeFun {α : Type} [DecidableEq α] (r : Matching α) (u : α)
    (hu : r.1 u = u) : Option (Free (trim r (Away u))) → Free r
  | none => ⟨u, hu⟩
  | some x => ⟨x.1.1, (trim_free_iff r _ (stable_away r hu) x.1).1 x.2⟩

private noncomputable def isolatedFree {α : Type} [DecidableEq α] (r : Matching α) (u : α)
    (hu : r.1 u = u) : Option (Free (trim r (Away u))) ≃ Free r := by
  refine Equiv.ofBijective (isolatedFreeFun r u hu) ⟨?_, ?_⟩
  · intro a b h
    have he := congrArg Subtype.val h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (b.1.2 he.symm).elim
    | some a =>
      cases b with
      | none => exact (a.1.2 he).elim
      | some b => exact congrArg some (Subtype.ext (Subtype.ext he))
  · intro a
    by_cases h : a.1 = u
    · exact ⟨none, Subtype.ext h.symm⟩
    · exact ⟨some ⟨⟨a.1, h⟩, (trim_free_iff r _ (stable_away r hu) _).2 a.2⟩, Subtype.ext rfl⟩

private lemma agrees_singleton {α : Type} (b : Matching α) (u : α) :
    Agrees (identityMatching (Removed (Away u))) b ↔ b.1 u = u := by
  constructor
  · intro h
    exact h ⟨u, by simp [Away]⟩
  · intro h a
    have ha : a.1 = u := Classical.not_not.mp a.2
    simpa only [identityMatching, id_eq, ha] using h

private lemma link_isolated {α : Type} {r b : Matching α} {u y : α}
    (hr : r.1 u = u) (hb : b.1 u = u) (h : Link r b u y) : y = u := by
  have hs₁ : ∀ x, x = u → r.1 x = u := by rintro _ rfl; exact hr
  have hs₂ : ∀ x, x = u → b.1 x = u := by rintro _ rfl; exact hb
  exact (link_stable hs₁ hs₂ h).1 rfl

private noncomputable def isolatedFibre {α : Type} [DecidableEq α]
    (r b : Matching α) (u : α) (hr : r.1 u = u) (hb : b.1 u = u) :
    {e : Free r ≃ Free b // ∀ x, Link r b x.1 (e x).1} ≃
      {e : Free (trim r (Away u)) ≃ Free (trim b (Away u)) //
        ∀ x, Link (trim r (Away u)) (trim b (Away u)) x.1 (e x).1} := by
  let rr := trim r (Away u)
  let bb := trim b (Away u)
  let er := isolatedFree r u hr
  let eb := isolatedFree b u hb
  let ec := Equiv.equivCongr er eb
  let f (e : {e : Free rr ≃ Free bb // ∀ x, Link rr bb x.1 (e x).1}) :
      {e : Free r ≃ Free b // ∀ x, Link r b x.1 (e x).1} :=
    ⟨ec (Equiv.optionCongr e.1), by
      intro x
      obtain ⟨a, rfl⟩ := er.surjective x
      dsimp only [ec]
      rw [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply]
      cases a with
      | none => exact .refl _
      | some a => exact link_trim_inclusion r b (Away u) (e.2 a)⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro a b h
    exact Subtype.ext (Equiv.optionCongr_injective (ec.injective (congrArg Subtype.val h)))
  · intro g
    let eg : Option (Free rr) ≃ Option (Free bb) := ec.symm g.1
    have eg_comp (x : Option (Free rr)) : eb (eg x) = g.1 (er x) := by
      change eb (eb.symm (g.1 (er x))) = _
      exact eb.apply_symm_apply _
    have eg_none : eg none = none := by
      apply eb.injective
      rw [eg_comp]
      exact Subtype.ext (link_isolated hr hb (g.2 (er none)))
    have eg_some (x : Free rr) : eg (some x) = some (eg.removeNone x) := by
      have hn : eg (some x) ≠ none := fun h => by
        have hh := eg.injective (h.trans eg_none.symm)
        cases hh
      cases he : eg (some x) with
      | none => exact (hn he).elim
      | some y =>
        exact ((eg.removeNone_some (x := x) ⟨y, he⟩).trans he).symm
    have hsmall (x : Free rr) : Link rr bb x.1 (eg.removeNone x).1 := by
      have h := g.2 (er (some x))
      have hc := eg_comp (some x)
      rw [eg_some] at hc
      rw [← hc] at h
      exact link_trim (stable_away r hr) (stable_away b hb) h x.1.2 (eg.removeNone x).1.2
    refine ⟨⟨eg.removeNone, hsmall⟩, Subtype.ext ?_⟩
    change ec (Equiv.optionCongr eg.removeNone) = g.1
    have hh : Equiv.optionCongr eg.removeNone = eg := by
      apply Equiv.ext
      intro a
      cases a with
      | none => exact eg_none.symm
      | some a => exact (eg_some a).symm
    rw [hh, ec.apply_symm_apply]

private noncomputable def configDeleteSingleton {α : Type} [DecidableEq α]
    (r : Matching α) (u : α) (hr : r.1 u = u) :
    {c : Config r // c.1.1 u = u} ≃ Config (trim r (Away u)) := by
  let s := identityMatching (Removed (Away u))
  let eB : {b : Matching α // b.1 u = u} ≃ Matching (Keep (Away u)) :=
    ((Equiv.refl (Matching α)).subtypeEquiv (fun b => (agrees_singleton b u).symm)).trans
      (trimEquiv s)
  exact (cfgFibreEquiv r (fun b => b.1 u = u)).trans
    (Equiv.sigmaCongr eB (fun b => isolatedFibre r b.1 u hr b.2))

private lemma removed_pair_cases {α : Type} {u x : α} (a : Removed (AwayPair u x)) :
    a.1 = u ∨ a.1 = x := by
  classical
  by_cases h : a.1 = u
  · exact Or.inl h
  · exact Or.inr (Classical.byContradiction fun h' => a.2 ⟨h, h'⟩)

/- Delete the first two vertices of an alternating path and free their surviving red neighbour. -/
private def swapRemovedFun {α : Type} [DecidableEq α] (u x : α)
    (a : Removed (AwayPair u x)) : Removed (AwayPair u x) :=
  if a.1 = u then ⟨x, by simp [AwayPair]⟩ else ⟨u, by simp [AwayPair]⟩

private def swapRemoved {α : Type} [DecidableEq α] (u x : α) (hne : x ≠ u) :
    Matching (Removed (AwayPair u x)) :=
  ⟨swapRemovedFun u x, by
    intro a
    rcases removed_pair_cases a with ha | ha
    · apply Subtype.ext
      simp [swapRemovedFun, ha, hne]
    · apply Subtype.ext
      simp [swapRemovedFun, ha, hne]⟩

private lemma agrees_swap {α : Type} [DecidableEq α] (u x : α) (hne : x ≠ u) (b : Matching α) :
    Agrees (swapRemoved u x hne) b ↔ b.1 u = x := by
  constructor
  · intro h
    simpa [swapRemoved, swapRemovedFun] using h ⟨u, by simp [AwayPair]⟩
  · intro h a
    have hx : b.1 x = u := h ▸ b.2 u
    rcases removed_pair_cases a with ha | ha
    · simp [swapRemoved, swapRemovedFun, ha, h]
    · simp [swapRemoved, swapRemovedFun, ha, hx, hne]

private lemma blue_closed_pair {α : Type} {b : Matching α} {u x : α}
    (hb : b.1 u = x) (a : α) (ha : AwayPair u x a) : AwayPair u x (b.1 a) := by
  have hx : b.1 x = u := hb ▸ b.2 u
  exact ⟨fun h => ha.2 (b.2.injective (h.trans hx.symm)),
    fun h => ha.1 (b.2.injective (h.trans hb.symm))⟩

private lemma blue_free_kept {α : Type} {b : Matching α} {u x a : α}
    (hne : x ≠ u) (hb : b.1 u = x) (ha : b.1 a = a) : AwayPair u x a := by
  have hx : b.1 x = u := hb ▸ b.2 u
  constructor
  · rintro rfl
    exact hne (hb.symm.trans ha)
  · rintro rfl
    exact hne (ha.symm.trans hx)

private def freeTrimStable {α : Type} (b : Matching α) (p : α → Prop) [DecidablePred p]
    (hb : ∀ a, p a → p (b.1 a)) (hf : ∀ a, b.1 a = a → p a) : Free b ≃ Free (trim b p) where
  toFun a := ⟨⟨a.1, hf a.1 a.2⟩, (trim_free_iff b p hb _).2 a.2⟩
  invFun a := ⟨a.1.1, (trim_free_iff b p hb a.1).1 a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma pair_ne_anchor {α : Type} {r : Matching α} {u x : α}
    (hu : r.1 u = u) (hx : r.1 x ≠ x) : x ≠ u :=
  fun h => hx (h ▸ hu)

private lemma mate_kept {α : Type} {r : Matching α} {u x : α}
    (hu : r.1 u = u) (hx : r.1 x ≠ x) : AwayPair u x (r.1 x) :=
  ⟨stable_away r hu x (pair_ne_anchor hu hx), hx⟩

private def foldPair {α : Type} [DecidableEq α] (r : Matching α) (u x : α)
    (hu : r.1 u = u) (hx : r.1 x ≠ x) (a : α) : Keep (AwayPair u x) :=
  if h : AwayPair u x a then ⟨a, h⟩ else ⟨r.1 x, mate_kept hu hx⟩

private lemma foldPair_kept {α : Type} [DecidableEq α] {r : Matching α} {u x : α}
    {hu : r.1 u = u} {hx : r.1 x ≠ x} {a : α}
    (ha : AwayPair u x a) : foldPair r u x hu hx a = ⟨a, ha⟩ := dif_pos ha

private lemma foldPair_removed {α : Type} [DecidableEq α] {r : Matching α} {u x : α}
    {hu : r.1 u = u} {hx : r.1 x ≠ x} {a : α}
    (ha : ¬ AwayPair u x a) : foldPair r u x hu hx a = ⟨r.1 x, mate_kept hu hx⟩ := dif_neg ha

private lemma trim_mate_fixed {α : Type} [DecidableEq α] {r : Matching α} {u x : α}
    (hu : r.1 u = u) (hx : r.1 x ≠ x) :
    (trim r (AwayPair u x)).1 ⟨r.1 x, mate_kept hu hx⟩ = ⟨r.1 x, mate_kept hu hx⟩ := by
  apply trim_removed
  rw [r.2 x]
  simp [AwayPair]

private lemma red_free_kept {α : Type} {r : Matching α} {u x a : α} (hx : r.1 x ≠ x)
    (ha : r.1 a = a) (hau : a ≠ u) : AwayPair u x a :=
  ⟨hau, fun h => hx (h ▸ ha)⟩

private def foldedFree {α : Type} [DecidableEq α] (r : Matching α) (u x : α)
    (hu : r.1 u = u) (hx : r.1 x ≠ x) (a : Free r) : Free (trim r (AwayPair u x)) :=
  ⟨foldPair r u x hu hx a.1, by
    by_cases ha : a.1 = u
    · rw [foldPair_removed (by simp [AwayPair, ha])]
      exact trim_mate_fixed hu hx
    · have hk := red_free_kept hx a.2 ha
      rw [foldPair_kept hk]
      apply Subtype.ext
      have hkr : AwayPair u x (r.1 a.1) := by rw [a.2]; exact hk
      rw [trim_kept _ _ _ hkr, a.2]⟩

private noncomputable def redFreePair {α : Type} [DecidableEq α] (r : Matching α) (u x : α)
    (hu : r.1 u = u) (hx : r.1 x ≠ x) : Free r ≃ Free (trim r (AwayPair u x)) := by
  refine Equiv.ofBijective (foldedFree r u x hu hx) ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg (fun t : Free (trim r (AwayPair u x)) => t.1.1) hab
    change (foldPair r u x hu hx a.1).1 = (foldPair r u x hu hx b.1).1 at h
    apply Subtype.ext
    by_cases hau : a.1 = u <;> by_cases hbu : b.1 = u
    · exact hau.trans hbu.symm
    · rw [foldPair_removed (by simp [AwayPair, hau]), foldPair_kept (red_free_kept hx b.2 hbu)] at h
      have hb := b.2
      rw [← h, r.2 x] at hb
      exact (hx hb.symm).elim
    · rw [foldPair_kept (red_free_kept hx a.2 hau), foldPair_removed (by simp [AwayPair, hbu])] at h
      have ha := a.2
      rw [h, r.2 x] at ha
      exact (hx ha.symm).elim
    · rw [foldPair_kept (red_free_kept hx a.2 hau), foldPair_kept (red_free_kept hx b.2 hbu)] at h
      exact h
  · intro a
    by_cases hm : a.1.1 = r.1 x
    · refine ⟨⟨u, hu⟩, Subtype.ext (Subtype.ext ?_)⟩
      change (foldPair r u x hu hx u).1 = a.1.1
      rw [foldPair_removed (by simp [AwayPair])]
      exact hm.symm
    · have hp : AwayPair u x (r.1 a.1.1) :=
        ⟨stable_away r hu _ a.1.2.1, fun h => hm (r.2.injective (h.trans (r.2 x).symm))⟩
      have hfree : r.1 a.1.1 = a.1.1 :=
        (trim_kept r _ a.1 hp).symm.trans (congrArg Subtype.val a.2)
      refine ⟨⟨a.1.1, hfree⟩, Subtype.ext (Subtype.ext ?_)⟩
      change (foldPair r u x hu hx a.1.1).1 = a.1.1
      rw [foldPair_kept a.1.2]

private lemma link_foldPair {α : Type} [DecidableEq α] {r b : Matching α} {u x : α}
    (hu : r.1 u = u) (hx : r.1 x ≠ x) (hb : b.1 u = x) {a c : α} (h : Link r b a c) :
    Link (trim r (AwayPair u x)) (trim b (AwayPair u x))
      (foldPair r u x hu hx a) (foldPair r u x hu hx c) := by
  let p := AwayPair u x
  let rr := trim r p
  let bb := trim b p
  change Link rr bb _ _
  apply eqv_map (foldPair r u x hu hx) _ h
  intro a c hc
  rcases hc with hc | hc
  · subst c
    by_cases ha : p a
    · by_cases hra : p (r.1 a)
      · rw [foldPair_kept ha, foldPair_kept hra]
        exact .rel _ _ (Or.inl (Subtype.ext (trim_kept r p ⟨a, ha⟩ hra)))
      · have h' := removed_pair_cases (⟨r.1 a, hra⟩ : Removed p)
        have he : r.1 a = x := h'.resolve_left (stable_away r hu _ ha.1)
        have ha' : a = r.1 x := r.2.injective (he.trans (r.2 x).symm)
        rw [foldPair_kept ha, foldPair_removed hra]
        exact (Subtype.ext ha' : (⟨a, ha⟩ : Keep p) = ⟨r.1 x, mate_kept hu hx⟩) ▸ .refl _
    · rcases removed_pair_cases (⟨a, ha⟩ : Removed p) with e | e
      · change a = u at e
        subst a
        rw [hu]
        exact .refl _
      · change a = x at e
        subst a
        rw [foldPair_removed ha, foldPair_kept (mate_kept hu hx)]
        exact .refl _
  · subst c
    by_cases ha : p a
    · have hba := blue_closed_pair hb a ha
      rw [foldPair_kept ha, foldPair_kept hba]
      exact .rel _ _ (Or.inr (Subtype.ext (trim_kept b p ⟨a, ha⟩ hba)))
    · have hbu : b.1 x = u := hb ▸ b.2 u
      have hbn : ¬ p (b.1 a) := by
        rcases removed_pair_cases (⟨a, ha⟩ : Removed p) with h | h
        · change a = u at h
          rw [h, hb]
          simp [p, AwayPair]
        · change a = x at h
          rw [h, hbu]
          simp [p, AwayPair]
      rw [foldPair_removed ha, foldPair_removed hbn]
      exact .refl _

private lemma link_from_fold {α : Type} [DecidableEq α] {r b : Matching α} {u x : α}
    (hu : r.1 u = u) (hx : r.1 x ≠ x) (hb : b.1 u = x) (a : Free r) :
    Link r b a.1 (foldPair r u x hu hx a.1).1 := by
  by_cases ha : a.1 = u
  · rw [foldPair_removed (by simp [AwayPair, ha]), ha]
    exact .trans _ x _ (.rel _ _ (Or.inr hb)) (link_red r b x)
  · rw [foldPair_kept (red_free_kept hx a.2 ha)]
    exact .refl _

private noncomputable def pairedFibre {α : Type} [DecidableEq α]
    (r b : Matching α) (u x : α) (hu : r.1 u = u) (hx : r.1 x ≠ x) (hb : b.1 u = x) :
    {e : Free r ≃ Free b // ∀ y, Link r b y.1 (e y).1} ≃
      {e : Free (trim r (AwayPair u x)) ≃ Free (trim b (AwayPair u x)) //
        ∀ y, Link (trim r (AwayPair u x)) (trim b (AwayPair u x)) y.1 (e y).1} := by
  let er := redFreePair r u x hu hx
  let hne := pair_ne_anchor hu hx
  let eb := freeTrimStable b (AwayPair u x) (blue_closed_pair hb) (fun y hy => blue_free_kept hne hb hy)
  have link_iff (a : Free r) (c : Free b) :
      Link r b a.1 c.1 ↔
        Link (trim r (AwayPair u x)) (trim b (AwayPair u x)) (er a).1 (eb c).1 := by
    change Link r b a.1 c.1 ↔
      Link (trim r (AwayPair u x)) (trim b (AwayPair u x)) (foldPair r u x hu hx a.1)
        ⟨c.1, blue_free_kept hne hb c.2⟩
    constructor
    · intro h
      have h' := link_foldPair hu hx hb h
      rw [foldPair_kept (blue_free_kept hne hb c.2)] at h'
      exact h'
    · intro h
      exact .trans _ _ _ (link_from_fold hu hx hb a) (link_trim_inclusion _ _ _ h)
  refine (Equiv.equivCongr er eb).subtypeEquiv (fun e => ?_)
  constructor
  · intro h a
    obtain ⟨a, rfl⟩ := er.surjective a
    simpa only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply] using (link_iff a (e a)).1 (h a)
  · intro h a
    apply (link_iff a (e a)).2
    simpa only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply] using h (er a)

private noncomputable def configDeletePair {α : Type} [DecidableEq α]
    (r : Matching α) (u x : α) (hu : r.1 u = u) (hx : r.1 x ≠ x) :
    {c : Config r // c.1.1 u = x} ≃ Config (trim r (AwayPair u x)) := by
  let hne := pair_ne_anchor hu hx
  let s := swapRemoved u x hne
  let eB : {b : Matching α // b.1 u = x} ≃ Matching (Keep (AwayPair u x)) :=
    ((Equiv.refl (Matching α)).subtypeEquiv (fun b => (agrees_swap u x hne b).symm)).trans
      (trimEquiv s)
  exact (cfgFibreEquiv r (fun b => b.1 u = x)).trans
    (Equiv.sigmaCongr eB (fun b => pairedFibre r b.1 u x hu hx b.2))

/- Count fibres of the choice of the first partner. -/
private lemma card_option_nat (α : Type) [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  classical
  let := Fintype.ofFinite α
  simp [Nat.card_eq_fintype_card]

private lemma card_away_add {α : Type} [Finite α] [DecidableEq α] (u : α) :
    Nat.card (Keep (Away u)) + 1 = Nat.card α := by
  rw [← card_option_nat, Nat.card_congr (Equiv.optionSubtypeNe u)]

private lemma card_away_pair_add {α : Type} [Finite α] [DecidableEq α] {u x : α} (hne : x ≠ u) :
    Nat.card (Keep (AwayPair u x)) + 2 = Nat.card α := by
  let y : Keep (Away u) := ⟨x, hne⟩
  let e : Keep (AwayPair u x) ≃ Keep (Away y) :=
    { toFun := fun a => ⟨⟨a.1, a.2.1⟩, fun h => a.2.2 (congrArg Subtype.val h)⟩
      invFun := fun a => ⟨a.1.1, a.1.2, fun h => a.2 (Subtype.ext h)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e]
  have h₁ := card_away_add y
  have h₂ := card_away_add u
  omega

private lemma card_by_fibres {α β : Type} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b, Nat.card {a // f a = b} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

private lemma card_fixed_eq_all {α : Type} [Finite α] (r : Matching α)
    (h : Nat.card (Free r) = Nat.card α) (a : α) : r.1 a = a := by
  classical
  let := Fintype.ofFinite α
  by_contra hn
  have hl := Fintype.card_subtype_lt (p := fun x => r.1 x = x) hn
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hl
  exact (Nat.lt_irrefl _) (h ▸ hl)

private abbrev Perfect (α : Type) := {b : Matching α // ∀ a, b.1 a ≠ a}

private noncomputable def perfectDeletePair {α : Type} [DecidableEq α] (u x : α) (hne : x ≠ u) :
    {b : Perfect α // b.1.1 u = x} ≃ Perfect (Keep (AwayPair u x)) := by
  let P : Matching α → Prop := fun b => b.1 u = x
  let Q : Matching α → Prop := fun b => ∀ a, b.1 a ≠ a
  let swap : {b : Perfect α // b.1.1 u = x} ≃ {b : {b : Matching α // P b} // Q b.1} :=
    { toFun := fun b => ⟨⟨b.1.1, b.2⟩, b.1.2⟩
      invFun := fun b => ⟨⟨b.1.1, b.2⟩, b.1.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eB : {b : Matching α // P b} ≃ Matching (Keep (AwayPair u x)) :=
    ((Equiv.refl (Matching α)).subtypeEquiv (fun b => (agrees_swap u x hne b).symm)).trans
      (trimEquiv (swapRemoved u x hne))
  refine swap.trans (eB.subtypeEquiv fun b => ?_)
  change (∀ a, b.1.1 a ≠ a) ↔ ∀ a, (trim b.1 (AwayPair u x)).1 a ≠ a
  constructor
  · intro h a ha
    exact h a.1 ((trim_free_iff b.1 _ (blue_closed_pair b.2) a).1 ha)
  · intro h a ha
    let a' : Keep (AwayPair u x) := ⟨a, blue_free_kept hne b.2 ha⟩
    exact h a' ((trim_free_iff b.1 _ (blue_closed_pair b.2) a').2 ha)

private lemma perfect_card (m : ℕ) :
    ∀ (α : Type) [Finite α], Nat.card α = 2 * m → Nat.card (Perfect α) = oddDoubleFactorial m := by
  induction m with
  | zero =>
    intro α iα hn
    simp only [mul_zero] at hn
    let : IsEmpty α := ((Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.mpr inferInstance))
    let : Nonempty (Perfect α) := ⟨⟨identityMatching α, fun a => isEmptyElim a⟩⟩
    let : Subsingleton (Perfect α) :=
      ⟨fun a b => Subtype.ext (Subtype.ext (funext fun a => isEmptyElim a))⟩
    rw [Nat.card_unique]
    simp [oddDoubleFactorial]
  | succ m ih =>
    intro α iα hn
    classical
    let := Fintype.ofFinite α
    have hne : Nonempty α := (Nat.card_ne_zero.1 (by omega)).1
    obtain ⟨u⟩ := hne
    let f : Perfect α → Keep (Away u) := fun b => ⟨b.1.1 u, b.2 u⟩
    have hcard (x : Keep (Away u)) :
        Nat.card {b : Perfect α // f b = x} = oddDoubleFactorial m := by
      let e : {b : Perfect α // f b = x} ≃ {b : Perfect α // b.1.1 u = x.1} :=
        (Equiv.refl _).subtypeEquiv (fun _ => Subtype.ext_iff)
      rw [Nat.card_congr e, Nat.card_congr (perfectDeletePair u x.1 x.2)]
      apply ih
      have h := card_away_pair_add x.2
      omega
    rw [card_by_fibres f]
    simp_rw [hcard]
    have hsize : Fintype.card (Keep (Away u)) = 2 * m + 1 := by
      rw [← Nat.card_eq_fintype_card]
      have h := card_away_add u
      omega
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hsize,
      oddDoubleFactorial, Finset.prod_range_succ]
    ring

private noncomputable def configPerfectEquiv {α : Type} (r : Matching α)
    (h : IsEmpty (Free r)) : Config r ≃ Perfect α where
  toFun c := ⟨c.1, fun a ha => h.false (c.2.1.symm ⟨a, ha⟩)⟩
  invFun b :=
    let e : Free r ≃ Free b.1 :=
      { toFun := fun x => (h.false x).elim
        invFun := fun x => (b.2 x.1 x.2).elim
        left_inv := fun x => (h.false x).elim
        right_inv := fun x => (b.2 x.1 x.2).elim }
    ⟨b.1, e, fun x => (h.false x).elim⟩
  left_inv _ := config_ext rfl (fun x => (h.false x).elim)
  right_inv _ := Subtype.ext rfl

private lemma link_eq_of_id {α : Type} {r b : Matching α}
    (hr : ∀ x, r.1 x = x) (hb : ∀ x, b.1 x = x) {x y : α} (h : Link r b x y) : x = y := by
  induction h with
  | rel x y h => exact h.elim (fun e => (hr x).symm.trans e) (fun e => (hb x).symm.trans e)
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma config_card_all_free {α : Type} [Finite α] (r : Matching α)
    (h : Nat.card (Free r) = Nat.card α) : Nat.card (Config r) = 1 := by
  let c : Config r := ⟨r, Equiv.refl _, fun x => .refl _⟩
  let : Nonempty (Config r) := ⟨c⟩
  let : Subsingleton (Config r) := ⟨fun a b => by
    have hr := card_fixed_eq_all r h
    have aux (d : Config r) : d = c := by
      have hs : Nat.card (Free d.1) = Nat.card α := (Nat.card_congr d.2.1).symm.trans h
      have hb := card_fixed_eq_all d.1 hs
      apply config_ext
      · exact Subtype.ext (funext fun x => (hb x).trans (hr x).symm)
      · intro x
        exact (link_eq_of_id hr hb (d.2.2 x)).symm
    exact (aux a).trans (aux b).symm⟩
  exact Nat.card_unique

private lemma blue_partner_case {α : Type} (r : Matching α) (u : α) (hu : r.1 u = u)
    (c : Config r) : c.1.1 u = u ∨ r.1 (c.1.1 u) ≠ c.1.1 u := by
  let b := c.1
  let x := b.1 u
  have hbx : b.1 x = u := b.2 u
  change x = u ∨ r.1 x ≠ x
  by_cases hx : x = u
  · exact Or.inl hx
  · right
    intro hrx
    have hrSt (a : α) (ha : a = u ∨ a = x) : r.1 a = u ∨ r.1 a = x := by
      rcases ha with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hrx
    have hbSt (a : α) (ha : a = u ∨ a = x) : b.1 a = u ∨ b.1 a = x := by
      rcases ha with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl hbx
    let ea := c.2.1 ⟨u, hu⟩
    have hp := (link_stable hrSt hbSt (c.2.2 ⟨u, hu⟩)).1 (Or.inl rfl)
    change ea.1 = u ∨ ea.1 = x at hp
    exact (hp.elim (fun h => (blue_free_kept hx (show b.1 u = x from rfl) ea.2).1 h)
      (fun h => (blue_free_kept hx (show b.1 u = x from rfl) ea.2).2 h))

private def partnerSlot {α : Type} [DecidableEq α] (r : Matching α) (u : α)
    (hu : r.1 u = u) (c : Config r) : Option {x : α // r.1 x ≠ x} :=
  if h : c.1.1 u = u then none
  else some ⟨c.1.1 u, (blue_partner_case r u hu c).resolve_left h⟩

private lemma partner_none_iff {α : Type} [DecidableEq α] (r : Matching α) (u : α)
    (hu : r.1 u = u) (c : Config r) : partnerSlot r u hu c = none ↔ c.1.1 u = u := by
  by_cases h : c.1.1 u = u <;> simp [partnerSlot, h]

private lemma partner_some_iff {α : Type} [DecidableEq α] (r : Matching α) (u : α)
    (hu : r.1 u = u) (c : Config r) (x : {a : α // r.1 a ≠ a}) :
    partnerSlot r u hu c = some x ↔ c.1.1 u = x.1 := by
  by_cases h : c.1.1 u = u
  · have hx := pair_ne_anchor hu x.2
    simp [partnerSlot, h, Ne.symm hx]
  · simp [partnerSlot, h, Subtype.ext_iff]

private lemma config_recurrence {α : Type} [Fintype α] [DecidableEq α] (r : Matching α) (u : α)
    (hu : r.1 u = u) :
    Nat.card (Config r) = Nat.card (Config (trim r (Away u))) +
      ∑ x : {x : α // r.1 x ≠ x}, Nat.card (Config (trim r (AwayPair u x.1))) := by
  classical
  rw [card_by_fibres (partnerSlot r u hu), Fintype.sum_option]
  congr 1
  · let e : {c : Config r // partnerSlot r u hu c = none} ≃ {c : Config r // c.1.1 u = u} :=
      (Equiv.refl _).subtypeEquiv (partner_none_iff r u hu)
    rw [Nat.card_congr e, Nat.card_congr (configDeleteSingleton r u hu)]
  · apply Finset.sum_congr rfl
    intro x _
    let e : {c : Config r // partnerSlot r u hu c = some x} ≃ {c : Config r // c.1.1 u = x.1} :=
      (Equiv.refl _).subtypeEquiv (fun c => partner_some_iff r u hu c x)
    rw [Nat.card_congr e, Nat.card_congr (configDeletePair r u x.1 hu x.2)]

private def countProduct (m k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, (2 * k + 2 * j + 1)

private lemma countProduct_recurrence (m k : ℕ) :
    countProduct (m + 1) (k + 1) =
      countProduct (m + 1) k + (2 * (m + 1)) * countProduct m (k + 1) := by
  have h₁ : countProduct (m + 1) k = countProduct m (k + 1) * (2 * k + 1) := by
    simp only [countProduct, Finset.prod_range_succ', mul_zero, add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    omega
  have h₂ : countProduct (m + 1) (k + 1) =
      countProduct m (k + 1) * (2 * (k + 1) + 2 * m + 1) := by
    simp only [countProduct, Finset.prod_range_succ]
  rw [h₁, h₂]
  ring

/- Induct on the number of vertices using the two deletion cases. -/
private lemma count_by_size (n : ℕ) :
    ∀ (α : Type) [Finite α] (r : Matching α) (m k : ℕ),
      Nat.card α = n → Nat.card (Free r) = k → n = k + 2 * m →
      Nat.card (Config r) = countProduct m k := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α finiteα r m k hα hk hn
    let := Fintype.ofFinite α
    cases m with
    | zero =>
      rw [config_card_all_free r (by omega)]
      simp [countProduct]
    | succ m =>
      cases k with
      | zero =>
        have hE : IsEmpty (Free r) := (Nat.card_eq_zero.1 hk).resolve_right
          (not_infinite_iff_finite.mpr inferInstance)
        rw [Nat.card_congr (configPerfectEquiv r hE), perfect_card (m + 1) α (by omega)]
        simp [countProduct, oddDoubleFactorial]
      | succ k =>
        obtain ⟨u⟩ := (Nat.card_ne_zero.1 (show Nat.card (Free r) ≠ 0 by omega)).1
        rw [config_recurrence r u.1 u.2]
        have hOne := card_away_add u.1
        have hFreeOne : Nat.card (Free (trim r (Away u.1))) = k := by
          have h := Nat.card_congr (isolatedFree r u.1 u.2)
          rw [card_option_nat] at h
          omega
        have cOne : Nat.card (Config (trim r (Away u.1))) = countProduct (m + 1) k :=
          ih (Nat.card (Keep (Away u.1))) (by omega) _ (trim r (Away u.1)) _ _ rfl hFreeOne (by omega)
        have cTwo (x : {x : α // r.1 x ≠ x}) :
            Nat.card (Config (trim r (AwayPair u.1 x.1))) = countProduct m (k + 1) := by
          have hTwo := card_away_pair_add (pair_ne_anchor u.2 x.2)
          have hFreeTwo := (Nat.card_congr (redFreePair r u.1 x.1 u.2 x.2)).symm.trans hk
          exact ih (Nat.card (Keep (AwayPair u.1 x.1))) (by omega) _
            (trim r (AwayPair u.1 x.1)) _ _ rfl hFreeTwo (by omega)
        rw [cOne]
        simp_rw [cTwo]
        have hRest : Fintype.card {x : α // r.1 x ≠ x} = 2 * (m + 1) := by
          rw [Fintype.card_subtype_compl (fun x => r.1 x = x)]
          simp only [← Nat.card_eq_fintype_card]
          change Nat.card α - Nat.card (Free r) = 2 * (m + 1)
          rw [hα, hk, hn]
          omega
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRest]
        exact (countProduct_recurrence m k).symm

private lemma oddDoubleFactorial_mul (m k : ℕ) :
    oddDoubleFactorial (m + k) = oddDoubleFactorial k * countProduct m k := by
  rw [add_comm m k]
  unfold oddDoubleFactorial countProduct
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  omega

private lemma oddDoubleFactorial_pos (k : ℕ) : 0 < oddDoubleFactorial k := by
  induction k with
  | zero => simp [oddDoubleFactorial]
  | succ k ih =>
    rw [oddDoubleFactorial, Finset.prod_range_succ]
    exact Nat.mul_pos ih (by omega)

/-- The statement of `main`, proved here. -/
theorem main_proof : ∀ n k : ℕ, k ≤ n →
    T n k =
      if (n + k) % 2 = 0 then
        oddDoubleFactorial ((n + k) / 2) / oddDoubleFactorial k
      else 0 := by
  intro n k hk
  split
  · rename_i he
    let m := (n - k) / 2
    have hn : n = k + 2 * m := by dsimp [m]; omega
    have hhalf : (n + k) / 2 = m + k := by omega
    rw [T_eq_config_card hk he,
      count_by_size n (Fin n) (canonical hk he) m k (Nat.card_fin n) (card_canonical_free hk he) hn,
      hhalf, oddDoubleFactorial_mul]
    exact (Nat.mul_div_cancel_left _ (oddDoubleFactorial_pos k)).symm
  · rename_i he
    exact T_of_odd hk he

end OMA.S_oeis_a256037

theorem OMA.solution : type_of% @OMA.S_oeis_a256037.main := OMA.S_oeis_a256037.main_proof
