import OMAReductions.R_Erdos583_erdos_583_R1
import Mathlib

/-!
# Lovász's path decomposition for graphs of odd degrees

The proof uses the exchange at a fixed vertex from L. Lovász, *On covering of graphs* (1968).
The path count forces each odd vertex to occur exactly once as an endpoint. Cutting paths at
the exchange vertex lets us reverse their arms along the forward orbit of the missing edge.
Subdividing an edge supplies the even vertex for the induction when all non-isolated vertices
have odd degree.
-/

open SimpleGraph
open scoped BigOperators

namespace OMA.OddPathDecomposition

noncomputable section

private abbrev K : SimpleGraph ℕ := ⊤

private structure Piece where
  a : ℕ
  b : ℕ
  walk : K.Walk a b
  path : walk.IsPath
  ne : a ≠ b

private def Piece.ends (p : Piece) (b : Bool) : ℕ := if b then p.b else p.a

private def Piece.edges (p : Piece) : Finset (Sym2 ℕ) := p.walk.edges.toFinset

@[simp] private theorem Piece.mem_edges (p : Piece) (e : Sym2 ℕ) :
    e ∈ p.edges ↔ e ∈ p.walk.edges := List.mem_toFinset

private theorem Piece.not_nil (p : Piece) : ¬ p.walk.Nil := fun h => p.ne h.eq

private def degree (E : Finset (Sym2 ℕ)) (v : ℕ) : ℕ := (E.filter (v ∈ ·)).card

private def vertices (E : Finset (Sym2 ℕ)) : Finset ℕ := E.biUnion Sym2.toFinset

@[simp] private theorem mem_vertices {E : Finset (Sym2 ℕ)} {v : ℕ} :
    v ∈ vertices E ↔ ∃ e ∈ E, v ∈ e := by
  simp [vertices]

private theorem degree_pos {E : Finset (Sym2 ℕ)} {v : ℕ} :
    0 < degree E v ↔ v ∈ vertices E := by
  rw [degree, Finset.card_pos, Finset.Nonempty, mem_vertices]
  simp only [Finset.mem_filter]

private def oddVertices (E : Finset (Sym2 ℕ)) : Finset ℕ :=
  (vertices E).filter fun v => Odd (degree E v)

@[simp] private theorem mem_oddVertices {E : Finset (Sym2 ℕ)} {v : ℕ} :
    v ∈ oddVertices E ↔ Odd (degree E v) := by
  rw [oddVertices, Finset.mem_filter, ← degree_pos]
  exact ⟨And.right, fun h => ⟨by obtain ⟨k, hk⟩ := h; omega, h⟩⟩

private structure Cover (E : Finset (Sym2 ℕ)) {m : ℕ} (p : Fin m → Piece) : Prop where
  subset : ∀ i, (p i).edges ⊆ E
  covers : ∀ e ∈ E, ∃ i, e ∈ (p i).edges
  unique : ∀ {e i j}, e ∈ (p i).edges → e ∈ (p j).edges → i = j

private def HasPaths (E : Finset (Sym2 ℕ)) : Prop :=
  ∃ (m : ℕ) (p : Fin m → Piece), Cover E p ∧ 2 * m ≤ (oddVertices E).card

private theorem degree_insert {E : Finset (Sym2 ℕ)} {e : Sym2 ℕ} (he : e ∉ E) (v : ℕ) :
    degree (insert e E) v = degree E v + if v ∈ e then 1 else 0 := by
  classical
  by_cases hv : v ∈ e
  · rw [degree, Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem]
    · simp [hv, degree]
    · simp [he]
  · simp [degree, Finset.filter_insert, hv]

private theorem degree_walk_mod {a b : ℕ} (p : K.Walk a b) (hp : p.IsPath) (v : ℕ) :
    degree p.edges.toFinset v % 2 =
      ((if v = a then 1 else 0) + (if v = b then 1 else 0)) % 2 := by
  induction p with
  | @nil u => by_cases h : v = u <;> simp [degree, h]
  | @cons a c b hac q ih =>
    have hq := (Walk.cons_isPath_iff _ _).mp hp
    have hn : s(a, c) ∉ q.edges.toFinset := by
      intro he
      exact hq.2 (q.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he))
    have ih := ih hq.1
    rw [Walk.edges_cons, List.toFinset_cons, degree_insert hn]
    have hne : a ≠ c := hac
    have hh : (if v ∈ s(a, c) then 1 else 0) =
        (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
      by_cases ha : v = a
      · have hc : v ≠ c := fun hc => hne (ha.symm.trans hc)
        exact (if_pos (Sym2.mem_iff.mpr (Or.inl ha))).trans (by rw [if_pos ha, if_neg hc, add_zero])
      · by_cases hc : v = c
        · rw [if_pos (Sym2.mem_iff.mpr (Or.inr hc)), if_neg ha, if_pos hc, zero_add]
        · rw [if_neg (fun h => (Sym2.mem_iff.mp h).elim ha hc), if_neg ha, if_neg hc, zero_add]
    rw [hh]
    omega

private def endpoint {m : ℕ} (p : Fin m → Piece) (j : Fin m × Bool) : ℕ :=
  (p j.1).ends j.2

private theorem Cover.odd_has_end {E : Finset (Sym2 ℕ)} {m : ℕ} {p : Fin m → Piece}
    (h : Cover E p) {v : ℕ} (hv : Odd (degree E v)) : ∃ j, endpoint p j = v := by
  classical
  by_contra! hno
  have hsum : degree E v = ∑ i, degree (p i).edges v := by
    have hE : E.filter (v ∈ ·) = Finset.univ.biUnion (fun i => (p i).edges.filter (v ∈ ·)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨he, hv⟩ => let ⟨i, hi⟩ := h.covers e he; ⟨i, hi, hv⟩,
        fun ⟨i, hi, hv⟩ => ⟨h.subset i hi, hv⟩⟩
    rw [degree, hE, Finset.card_biUnion]
    · rfl
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun _ hi hj =>
        hij (h.unique (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1)
  have heven : Even (degree E v) := by
    rw [hsum]
    apply Finset.even_sum
    intro i _
    have ha : v ≠ (p i).a := Ne.symm (hno (i, false))
    have hb : v ≠ (p i).b := Ne.symm (hno (i, true))
    rw [Nat.even_iff]
    simpa [Piece.edges, ha, hb] using degree_walk_mod (p i).walk (p i).path v
  exact (Nat.not_even_iff_odd.mpr hv) heven

private theorem Cover.ends_exact {E : Finset (Sym2 ℕ)} {m : ℕ} {p : Fin m → Piece}
    (h : Cover E p) (hb : 2 * m ≤ (oddVertices E).card) :
    Function.Injective (endpoint p) ∧ (∀ v, (∃ j, endpoint p j = v) ↔ Odd (degree E v)) := by
  classical
  let s := Finset.univ.image (endpoint p)
  have hsub : oddVertices E ⊆ s := by
    intro v hv
    obtain ⟨j, hj⟩ := h.odd_has_end (mem_oddVertices.mp hv)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have hs : s.card ≤ 2 * m := by
    simpa [mul_comm] using (Finset.card_image_le
      (s := (Finset.univ : Finset (Fin m × Bool))) (f := endpoint p))
  have heq : s = oddVertices E := (Finset.eq_of_subset_of_card_le hsub (hs.trans hb)).symm
  have hc : s.card = (Finset.univ : Finset (Fin m × Bool)).card := by
    have h := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  constructor
  · exact fun _ _ he => (Finset.card_image_iff.mp hc) (Finset.mem_univ _) (Finset.mem_univ _) he
  · intro v
    rw [← mem_oddVertices, ← heq]
    simp [s]

/-- An arm is the part of a path on one side of the vertex at which we switch edges. -/
private structure Arm (x : ℕ) where
  a : ℕ
  b : ℕ
  walk : K.Walk a b
  path : walk.IsPath
  avoids : x ∉ walk.support

private theorem Arm.a_ne {x : ℕ} (p : Arm x) : p.a ≠ x :=
  fun h => p.avoids (by simpa only [← h] using p.walk.start_mem_support)

private theorem Arm.b_ne {x : ℕ} (p : Arm x) : p.b ≠ x :=
  fun h => p.avoids (by simpa only [← h] using p.walk.end_mem_support)

private def Arm.reverse {x : ℕ} (p : Arm x) : Arm x :=
  ⟨p.b, p.a, p.walk.reverse, p.path.reverse, by simpa using p.avoids⟩

private def Arm.attach {x : ℕ} (p : Arm x) : K.Walk p.a x :=
  p.walk.concat p.b_ne

private theorem Arm.attach_path {x : ℕ} (p : Arm x) : p.attach.IsPath :=
  p.path.concat p.avoids _

private def Arm.turn {x : ℕ} (p : Arm x) (S : Finset ℕ) : Arm x :=
  if p.a ∈ S then p.reverse else p

@[simp] private theorem Arm.turn_b {x : ℕ} (p : Arm x) (S : Finset ℕ) :
    (p.turn S).b = if p.a ∈ S then p.a else p.b := by
  by_cases h : p.a ∈ S <;> simp [Arm.turn, Arm.reverse, h]

private theorem Arm.turn_support {x v : ℕ} (p : Arm x) (S : Finset ℕ) :
    v ∈ (p.turn S).walk.support ↔ v ∈ p.walk.support := by
  by_cases h : p.a ∈ S
  · rw [Arm.turn, if_pos h]
    change v ∈ p.walk.reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse]
  · rw [Arm.turn, if_neg h]

private theorem Arm.turn_edges {x : ℕ} (p : Arm x) (S : Finset ℕ) (e : Sym2 ℕ) :
    e ∈ (p.turn S).walk.edges ↔ e ∈ p.walk.edges := by
  by_cases h : p.a ∈ S
  · rw [Arm.turn, if_pos h]
    change e ∈ p.walk.reverse.edges ↔ _
    rw [Walk.edges_reverse, List.mem_reverse]
  · rw [Arm.turn, if_neg h]

private theorem Arm.no_incident {x : ℕ} (p : Arm x) {e : Sym2 ℕ} (he : e ∈ p.walk.edges) :
    x ∉ e := fun hx => p.avoids (Walk.mem_support_of_mem_edges he hx)

private def Arm.join {x : ℕ} (l r : Arm x) (hd : l.walk.support.Disjoint r.walk.support) :
    Piece where
  a := l.a
  b := r.a
  walk := l.attach.append r.attach.reverse
  path := by
    rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, Walk.support_reverse,
      Arm.attach, Walk.support_concat, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    have hr : r.attach.reverse.support.Nodup := r.attach_path.reverse.support_nodup
    rw [Walk.support_reverse] at hr
    refine List.nodup_append.mpr ⟨l.path.support_nodup, hr, ?_⟩
    intro v hv w hv' heq
    subst w
    rw [List.mem_reverse, Arm.attach, Walk.support_concat, List.mem_append,
      List.mem_singleton] at hv'
    exact hv'.elim (hd hv) (fun h => l.avoids (h ▸ hv))
  ne := fun h => hd l.walk.start_mem_support (h.symm ▸ r.walk.start_mem_support)

private theorem Arm.join_edges {x : ℕ} (l r : Arm x) (hd) (e : Sym2 ℕ) :
    e ∈ (l.join r hd).edges ↔
      (e ∈ l.walk.edges ∨ e ∈ r.walk.edges) ∨ e = s(x, l.b) ∨ e = s(x, r.b) := by
  simp only [Piece.mem_edges, Arm.join, Walk.edges_append, List.mem_append, Walk.edges_reverse,
    List.mem_reverse, Arm.attach, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
  rw [Sym2.eq_swap (a := l.b) (b := x), Sym2.eq_swap (a := r.b) (b := x)]
  tauto

private def Arm.ofWalk {a x : ℕ} (p : K.Walk a x) (hp : p.IsPath) (h : a ≠ x) : Arm x where
  a := a
  b := p.penultimate
  walk := p.dropLast
  path := hp.dropLast
  avoids := by
    have hs := hp.support_nodup
    rw [← p.support_dropLast_concat (fun hn => h hn.eq), List.nodup_append] at hs
    exact fun hx => hs.2.2 x hx x (by simp) rfl

private theorem Arm.attach_ofWalk {a x : ℕ} (p : K.Walk a x) (hp : p.IsPath) (h : a ≠ x) :
    (Arm.ofWalk p hp h).attach = p :=
  Walk.concat_dropLast ((Arm.ofWalk p hp h).b_ne)

private def Piece.left {x : ℕ} (p : Piece) (h : x ∉ p.walk.support) : Piece where
  a := x
  b := p.b
  walk := .cons (fun he : x = p.a => h (he ▸ p.walk.start_mem_support)) p.walk
  path := (Walk.cons_isPath_iff _ _).mpr ⟨p.path, h⟩
  ne := fun he => h (he ▸ p.walk.end_mem_support)

private def Piece.right {x : ℕ} (p : Piece) (h : x ∉ p.walk.support) : Piece where
  a := p.a
  b := x
  walk := p.walk.concat (fun he : p.b = x => h (he ▸ p.walk.end_mem_support))
  path := p.path.concat h _
  ne := fun he => h (he ▸ p.walk.start_mem_support)

private inductive Shape (x : ℕ) where
  | away (p : Piece) (h : x ∉ p.walk.support)
  | through (l r : Arm x) (h : l.walk.support.Disjoint r.walk.support)

private def Shape.piece {x : ℕ} : Shape x → Piece
  | .away p _ => p
  | .through l r h => l.join r h

private def Shape.before {x : ℕ} : Shape x → Bool → Option ℕ
  | .away _ _, _ => none
  | .through l r _, b => some (if b then r.b else l.b)

private theorem Piece.mk_eq {a b : ℕ} {p q : K.Walk a b} {hp : p.IsPath} {hq : q.IsPath}
    {hn : a ≠ b} (h : p = q) : Piece.mk a b p hp hn = Piece.mk a b q hq hn := by
  subst q
  rfl

private theorem Shape.exists_of_piece {x : ℕ} (p : Piece) (ha : p.a ≠ x) (hb : p.b ≠ x) :
    ∃ s : Shape x, s.piece = p := by
  classical
  by_cases hx : x ∈ p.walk.support
  · rcases p with ⟨a, b, p, hp, hn⟩
    obtain ⟨q, r, hq, hr, hqr⟩ := hp.mem_support_iff_exists_append.mp hx
    let l := Arm.ofWalk q hq ha
    let t := Arm.ofWalk r.reverse hr.reverse hb
    have hl : l.attach = q := Arm.attach_ofWalk q hq ha
    have ht₁ : t.attach = r.reverse := Arm.attach_ofWalk r.reverse hr.reverse hb
    have ht : t.attach.reverse = r := by
      exact (congrArg (fun w : K.Walk b x => w.reverse) ht₁).trans (Walk.reverse_reverse r)
    have hd : l.walk.support.Disjoint t.walk.support := by
      intro v hv hv'
      have hl' : l.walk.support ++ [x] = q.support := by
        have hs : l.attach.support = q.support := congrArg (fun w : K.Walk a x => w.support) hl
        rw [Arm.attach, Walk.support_concat] at hs
        exact hs
      have ht' : t.walk.support ++ [x] = r.reverse.support := by
        have hs : t.attach.support = r.reverse.support :=
          congrArg (fun w : K.Walk b x => w.support) ht₁
        rw [Arm.attach, Walk.support_concat] at hs
        exact hs
      have hvq : v ∈ q.support := by rw [← hl']; simp [hv]
      have hvr : v ∈ r.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, ← ht']; simp [hv']
      have hvx : v ≠ x := fun he => l.avoids (he ▸ hv)
      exact (hqr ▸ hp).ne_of_mem_support_of_append hvx hvq hvr rfl
    refine ⟨.through l t hd, ?_⟩
    change Piece.mk a b (l.attach.append t.attach.reverse) _ _ = _
    apply Piece.mk_eq
    exact (congrArg₂ (fun (u : K.Walk a x) (v : K.Walk x b) => u.append v) hl ht).trans hqr.symm
  · exact ⟨.away p hx, rfl⟩

private theorem eq_star {x u v : ℕ} : s(x, u) = s(x, v) ↔ u = v := by
  simp only [Sym2.eq_iff, true_and]
  exact ⟨fun h => h.elim id fun h => h.2.trans h.1, fun h => Or.inl h⟩

private theorem Shape.before_inj {x z : ℕ} (p : Shape x) {b c : Bool}
    (hb : p.before b = some z) (hc : p.before c = some z) : b = c := by
  cases p with
  | away => simp [Shape.before] at hb
  | through l r hd =>
    cases b <;> cases c <;> simp_all [Shape.before]
    · exact (hd l.walk.end_mem_support (by simpa [hb, hc] using r.walk.end_mem_support)).elim
    · exact (hd l.walk.end_mem_support (by simpa [hb, hc] using r.walk.end_mem_support)).elim

private theorem Shape.old_star {x z : ℕ} (p : Shape x) :
    s(x, z) ∈ p.piece.edges ↔ ∃ b, p.before b = some z := by
  cases p with
  | away p h =>
    simp only [Shape.piece, Shape.before, reduceCtorEq, exists_const, iff_false, Piece.mem_edges]
    exact fun hz => h (p.walk.fst_mem_support_of_mem_edges hz)
  | through l r hd =>
    rw [Shape.piece, Arm.join_edges]
    have h₁ : s(x, z) ∉ l.walk.edges := fun h => l.no_incident h (Sym2.mem_mk_left _ _)
    have h₂ : s(x, z) ∉ r.walk.edges := fun h => r.no_incident h (Sym2.mem_mk_left _ _)
    simp [h₁, h₂, l.b_ne.symm, r.b_ne.symm, Shape.before, Bool.exists_bool, eq_comm]

private theorem Arm.turn_disjoint {x : ℕ} {l r : Arm x}
    (hd : l.walk.support.Disjoint r.walk.support) (S : Finset ℕ) :
    (l.turn S).walk.support.Disjoint (r.turn S).walk.support :=
  fun _ hv hv' => hd ((l.turn_support S).mp hv) ((r.turn_support S).mp hv')

private def Shape.modify {x : ℕ} (p : Shape x) (S : Finset ℕ) : Piece :=
  match p with
  | .away p h => if p.a ∈ S then p.left h else if p.b ∈ S then p.right h else p
  | .through l r hd => (l.turn S).join (r.turn S) (Arm.turn_disjoint hd S)

private def Shape.after {x : ℕ} (p : Shape x) (S : Finset ℕ) (b : Bool) : Option ℕ :=
  if p.piece.ends b ∈ S then some (p.piece.ends b) else p.before b

private theorem Shape.modify_other {x : ℕ} (p : Shape x) (S : Finset ℕ) {e : Sym2 ℕ}
    (he : x ∉ e) : e ∈ (p.modify S).edges ↔ e ∈ p.piece.edges := by
  have hn (z : ℕ) : e ≠ s(x, z) := fun h => he (h ▸ Sym2.mem_mk_left x z)
  have hn' (z : ℕ) : e ≠ s(z, x) := fun h => he (h ▸ Sym2.mem_mk_right z x)
  cases p with
  | away p h =>
    by_cases ha : p.a ∈ S <;> by_cases hb : p.b ∈ S <;>
      simp [Shape.modify, Shape.piece, ha, hb, Piece.left, Piece.right, Walk.edges_concat,
        List.concat_eq_append, hn, hn']
  | through l r hd =>
    change e ∈ ((l.turn S).join (r.turn S) (Arm.turn_disjoint hd S)).edges ↔ e ∈ (l.join r hd).edges
    rw [Arm.join_edges, Arm.join_edges]
    simp only [hn, or_false, l.turn_edges S e, r.turn_edges S e]

private theorem Shape.modify_star {x z : ℕ} (p : Shape x) (S : Finset ℕ)
    (hS : ∀ (q : Piece) (hq : x ∉ q.walk.support), p = .away q hq → q.a ∈ S → q.b ∉ S) :
    s(x, z) ∈ (p.modify S).edges ↔ ∃ b, p.after S b = some z := by
  cases p with
  | away p h =>
    have hn : s(x, z) ∉ p.walk.edges := fun hz => h (p.walk.fst_mem_support_of_mem_edges hz)
    have hxa : x ≠ p.a := fun he => h (he ▸ p.walk.start_mem_support)
    have hxb : x ≠ p.b := fun he => h (he ▸ p.walk.end_mem_support)
    by_cases ha : p.a ∈ S
    · have hb := hS p h rfl ha
      simp [Shape.modify, Shape.after, Shape.piece, Shape.before, Piece.ends, Piece.left,
        Bool.exists_bool, ha, hb, hn, hxa, eq_comm]
    · by_cases hb : p.b ∈ S
      · simp [Shape.modify, Shape.after, Shape.piece, Shape.before, Piece.ends, Piece.right,
          Bool.exists_bool, ha, hb, hn, Walk.edges_concat, List.concat_eq_append,
          Sym2.eq_swap (a := p.b) (b := x), hxb, eq_comm]
      · simp [Shape.modify, Shape.after, Shape.piece, Shape.before, Piece.ends,
          Bool.exists_bool, ha, hb, hn]
  | through l r hd =>
    change s(x, z) ∈ ((l.turn S).join (r.turn S) (Arm.turn_disjoint hd S)).edges ↔ _
    rw [Arm.join_edges]
    simp only [eq_star]
    have h₁ : s(x, z) ∉ (l.turn S).walk.edges := fun h =>
      (l.turn S).no_incident h (Sym2.mem_mk_left _ _)
    have h₂ : s(x, z) ∉ (r.turn S).walk.edges := fun h =>
      (r.turn S).no_incident h (Sym2.mem_mk_left _ _)
    by_cases ha : l.a ∈ S <;> by_cases hb : r.a ∈ S <;>
      simp [h₁, h₂, Arm.turn_b, Shape.after, Shape.piece, Arm.join, Piece.ends,
        Shape.before, Bool.exists_bool, ha, hb, eq_comm]

/-- The forward orbit of a partial successor function has at most one terminal vertex. -/
private theorem successor_orbit {α : Type} [Fintype α] (f : α → Option α) (root : α)
    :
    ∃ S : Finset α, root ∈ S ∧
      (∀ {a b}, a ∈ S → f a = some b → b ∈ S) ∧
      (∀ {b}, b ∈ S → b ≠ root → ∃ a ∈ S, f a = some b) ∧
      (∀ {a b}, a ∈ S → b ∈ S → f a = none → f b = none → a = b) := by
  classical
  let R (a b : α) := f a = some b
  let S := Finset.univ.filter (Relation.ReflTransGen R root)
  have hs (a : α) : a ∈ S ↔ Relation.ReflTransGen R root a := by simp [S]
  have hclosed {a b : α} (ha : a ∈ S) (hab : f a = some b) : b ∈ S :=
    (hs b).mpr ((hs a).mp ha |>.tail hab)
  have hpred {b : α} (hb : b ∈ S) (hne : b ≠ root) : ∃ a ∈ S, f a = some b := by
    cases (hs b).mp hb with
    | refl => exact (hne rfl).elim
    | @tail a _ ha hab => exact ⟨a, (hs a).mpr ha, hab⟩
  have hS0 : root ∈ S := (hs root).mpr .refl
  have himg : (S.filter fun a => f a ≠ none).card ≥ (S.erase root).card := by
    choose g hg using fun (b : ↑(S.erase root)) =>
      hpred (Finset.mem_of_mem_erase b.property) (Finset.ne_of_mem_erase b.property)
    let g' (b : ↑(S.erase root)) : ↑(S.filter fun a => f a ≠ none) :=
      ⟨g b, Finset.mem_filter.mpr ⟨(hg b).1, by rw [(hg b).2]; simp⟩⟩
    have hgi : Function.Injective g' := by
      intro a b hab
      apply Subtype.ext
      have he := congrArg Subtype.val hab
      change g a = g b at he
      exact Option.some.inj ((hg a).2.symm.trans (he ▸ (hg b).2))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g' hgi
  refine ⟨S, hS0, hclosed, hpred, ?_⟩
  intro a b ha hb hfa hfb
  by_contra hab
  have h₂ : 2 ≤ (S.filter fun a => f a = none).card := by
    calc
      2 = ({a, b} : Finset α).card := (Finset.card_pair hab).symm
      _ ≤ _ := Finset.card_le_card (by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_filter.mpr ⟨ha, hfa⟩
        · rw [Finset.mem_singleton.mp hc]
          exact Finset.mem_filter.mpr ⟨hb, hfb⟩)
  have hsum : (S.filter fun a => f a = none).card +
      (S.filter fun a => f a ≠ none).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun a => f a = none)
  rw [Finset.card_erase_of_mem hS0] at himg
  omega

private theorem eq_star_of_mem {x : ℕ} {e : Sym2 ℕ} (h : x ∈ e) : ∃ z, e = s(x, z) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · exact ⟨v, rfl⟩
    · exact ⟨u, Sym2.eq_swap⟩

/-- Restore one edge at a vertex. The successor of an active endpoint is the old attachment
of its arm, when it has one. Switching the arms in the forward orbit restores exactly the
missing edge. -/
private theorem extend_cover {E : Finset (Sym2 ℕ)} {x y m : ℕ}
    (hy : s(x, y) ∉ E) (hx : Even (degree E x))
    (hodd : ∀ z, s(x, z) ∈ insert s(x, y) E → Odd (degree E z))
    {p : Fin m → Piece} (hp : Cover E p) (hcard : 2 * m ≤ (oddVertices E).card) :
    ∃ q : Fin m → Piece, Cover (insert s(x, y) E) q := by
  classical
  let F := insert s(x, y) E
  obtain ⟨hEndInj, hEnds⟩ := hp.ends_exact hcard
  have hno (j : Fin m × Bool) : endpoint p j ≠ x := fun h =>
    (Nat.not_odd_iff_even.mpr hx) ((hEnds x).mp ⟨j, h⟩)
  choose s hs using fun i => Shape.exists_of_piece (p i) (hno (i, false)) (hno (i, true))
  let before (j : Fin m × Bool) := (s j.1).before j.2
  have hold {i : Fin m} {z : ℕ} : s(x, z) ∈ (p i).edges ↔
      ∃ b, before (i, b) = some z := by
    rw [← hs i]
    exact (s i).old_star
  have hbefore {j : Fin m × Bool} {z : ℕ} (h : before j = some z) :
      s(x, z) ∈ (p j.1).edges := hold.mpr ⟨j.2, h⟩
  have hbinj {j k : Fin m × Bool} {z : ℕ} (hj : before j = some z) (hk : before k = some z) :
      j = k := by
    rcases j with ⟨i, b⟩
    rcases k with ⟨i', b'⟩
    have hh := hp.unique (hbefore hj) (hbefore hk)
    change i = i' at hh
    subst i'
    exact congrArg (Prod.mk i) ((s i).before_inj hj hk)
  let T := (vertices F).filter fun z => s(x, z) ∈ F
  have hT (z : ℕ) : z ∈ T ↔ s(x, z) ∈ F := by
    simp only [T, Finset.mem_filter, mem_vertices]
    exact ⟨And.right, fun hz => ⟨⟨_, hz, Sym2.mem_mk_right _ _⟩, hz⟩⟩
  let root : T := ⟨y, (hT y).mpr (Finset.mem_insert_self _ _)⟩
  choose select hselect using fun (z : T) => (hEnds z).mpr (hodd z ((hT z).mp z.property))
  have hT_before {j : Fin m × Bool} {z : ℕ} (h : before j = some z) : z ∈ T :=
    (hT z).mpr (Finset.mem_insert_of_mem (hp.subset j.1 (hbefore h)))
  let next (t : T) : Option T :=
    (before (select t)).pmap (fun z hz => (⟨z, hz⟩ : T)) (fun _ hz => hT_before hz)
  have hnext (u v : T) : next u = some v ↔ before (select u) = some (v : ℕ) := by
    change Option.pmap _ _ _ = _ ↔ _
    rw [Option.pmap_eq_some_iff]
    constructor
    · rintro ⟨z, hz, he, hv⟩
      exact he.trans (congrArg (fun t : T => some (t : ℕ)) hv.symm)
    · intro hv
      exact ⟨v, v.property, hv, rfl⟩
  have hnone (u : T) (h : before (select u) = none) : next u = none :=
    Option.pmap_eq_none_iff.mpr h
  obtain ⟨S, hroot, hclosed, hpred, hterminal⟩ := successor_orbit next root
  let A := S.image (fun z : T => (z : ℕ))
  have hA (t : T) : (t : ℕ) ∈ A ↔ t ∈ S := by
    change _ ∈ S.image _ ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, he⟩
      exact (Subtype.ext he : u = t) ▸ hu
    · intro ht
      exact ⟨t, ht, rfl⟩
  have hAT {z : ℕ} (hz : z ∈ A) : z ∈ T := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    exact u.property
  have hend (j : Fin m × Bool) : (s j.1).piece.ends j.2 = endpoint p j := by
    simp [endpoint, hs]
  have hchosen {j : Fin m × Bool} {z : T} (h : endpoint p j = z) : select z = j :=
    hEndInj ((hselect z).trans h.symm)
  have haway (i : Fin m) (r : Piece) (hr : x ∉ r.walk.support)
      (hsr : s i = .away r hr) (ha : r.a ∈ A) (hb : r.b ∈ A) : False := by
    let a : T := ⟨r.a, hAT ha⟩
    let b : T := ⟨r.b, hAT hb⟩
    have hsa : select a = (i, false) := hchosen (by
      rw [← hend]; simp [a, hsr, Shape.piece, Piece.ends])
    have hsb : select b = (i, true) := hchosen (by
      rw [← hend]; simp [b, hsr, Shape.piece, Piece.ends])
    have hna : next a = none := hnone a (by simp [hsa, before, hsr, Shape.before])
    have hnb : next b = none := hnone b (by simp [hsb, before, hsr, Shape.before])
    exact r.ne (congrArg Subtype.val (hterminal ((hA a).mp ha) ((hA b).mp hb) hna hnb))
  let q (i : Fin m) := (s i).modify A
  let after (j : Fin m × Bool) := (s j.1).after A j.2
  have hafter (j : Fin m × Bool) :
      after j = if endpoint p j ∈ A then some (endpoint p j) else before j := by
    change (if (s j.1).piece.ends j.2 ∈ A then _ else _) = _
    rw [hend]
  have hstar {i : Fin m} {z : ℕ} : s(x, z) ∈ (q i).edges ↔
      ∃ b, after (i, b) = some z := by
    exact (s i).modify_star A (haway i)
  have hother {i : Fin m} {e : Sym2 ℕ} (he : x ∉ e) :
      e ∈ (q i).edges ↔ e ∈ (p i).edges := by
    rw [← hs i]
    exact (s i).modify_other A he
  have hafterT {j : Fin m × Bool} {z : ℕ} (h : after j = some z) : z ∈ T := by
    rw [hafter] at h
    split at h
    next hj =>
      have he := Option.some.inj h
      rw [← he]
      exact hAT hj
    next => exact hT_before h
  have hfrom {j : Fin m × Bool} {z : T} (hb : before j = some (z : ℕ))
      (hj : endpoint p j ∈ A) : z ∈ S := by
    let t : T := ⟨endpoint p j, hAT hj⟩
    exact hclosed ((hA t).mp hj) ((hnext t z).mpr (by rw [hchosen (show endpoint p j = t from rfl)]; exact hb))
  have hcoverStar (z : T) : ∃! j, after j = some (z : ℕ) := by
    by_cases hz : z ∈ S
    · have hza := (hA z).mpr hz
      refine ⟨select z, ?_, ?_⟩
      · change after (select z) = some (z : ℕ)
        rw [hafter, hselect, if_pos hza]
      intro j hj
      change after j = some (z : ℕ) at hj
      rw [hafter] at hj
      by_cases haj : endpoint p j ∈ A
      · rw [if_pos haj] at hj
        exact (hchosen (Option.some.inj hj)).symm
      · rw [if_neg haj] at hj
        by_cases hzr : z = root
        · subst z
          exact (hy (hp.subset j.1 (hbefore hj))).elim
        · obtain ⟨u, hu, huz⟩ := hpred hz hzr
          have hju := hbinj hj ((hnext u z).mp huz)
          exact (haj (by rw [hju, hselect]; exact (hA u).mpr hu)).elim
    · have hzold : s(x, (z : ℕ)) ∈ E := by
        rcases Finset.mem_insert.mp ((hT z).mp z.property) with he | he
        · have hz' : z = root := Subtype.ext (eq_star.mp he)
          exact (hz (hz'.symm ▸ hroot)).elim
        · exact he
      obtain ⟨i, hi⟩ := hp.covers _ hzold
      obtain ⟨b, hb⟩ := hold.mp hi
      have hna : endpoint p (i, b) ∉ A := fun ha => hz (hfrom hb ha)
      refine ⟨(i, b), ?_, ?_⟩
      · change after (i, b) = some (z : ℕ)
        rw [hafter, if_neg hna, hb]
      intro j hj
      change after j = some (z : ℕ) at hj
      rw [hafter] at hj
      by_cases haj : endpoint p j ∈ A
      · rw [if_pos haj] at hj
        exact (hz ((hA z).mp ((Option.some.inj hj) ▸ haj))).elim
      · rw [if_neg haj] at hj
        exact hbinj hj hb
  refine ⟨q, ⟨?_, ?_, ?_⟩⟩
  · intro i e he
    by_cases hx : x ∈ e
    · obtain ⟨z, rfl⟩ := eq_star_of_mem hx
      obtain ⟨b, hb⟩ := hstar.mp he
      exact (hT z).mp (hafterT hb)
    · exact Finset.mem_insert_of_mem (hp.subset i ((hother hx).mp he))
  · intro e he
    by_cases hx : x ∈ e
    · obtain ⟨z, rfl⟩ := eq_star_of_mem hx
      obtain ⟨j, hj, _⟩ := hcoverStar ⟨z, (hT z).mpr he⟩
      exact ⟨j.1, hstar.mpr ⟨j.2, hj⟩⟩
    · have he' : e ∈ E := (Finset.mem_insert.mp he).resolve_left
        (fun h => hx (h ▸ Sym2.mem_mk_left x y))
      obtain ⟨i, hi⟩ := hp.covers e he'
      exact ⟨i, (hother hx).mpr hi⟩
  · intro e i j hi hj
    by_cases hx : x ∈ e
    · obtain ⟨z, rfl⟩ := eq_star_of_mem hx
      obtain ⟨b, hb⟩ := hstar.mp hi
      obtain ⟨c, hc⟩ := hstar.mp hj
      exact congrArg Prod.fst ((hcoverStar ⟨z, hafterT hb⟩).unique hb hc)
    · exact hp.unique ((hother hx).mp hi) ((hother hx).mp hj)

private def Arm.shortJoin {y : ℕ} (l r : Arm y) (hd : l.walk.support.Disjoint r.walk.support)
    (hn : l.b ≠ r.b) : Piece where
  a := l.a
  b := r.a
  walk := (l.walk.concat hn).append r.walk.reverse
  path := by
    rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, Walk.support_concat,
      List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    refine List.nodup_append.mpr ⟨l.path.support_nodup, r.path.reverse.support_nodup, ?_⟩
    intro v hv w hw he
    subst w
    exact hd hv (by simpa using hw)
  ne := fun h => hd l.walk.start_mem_support (h.symm ▸ r.walk.start_mem_support)

private theorem Arm.short_edges {y : ℕ} (l r : Arm y) (hd hn) (e : Sym2 ℕ) :
    e ∈ (l.shortJoin r hd hn).edges ↔
      (e ∈ l.walk.edges ∨ e ∈ r.walk.edges) ∨ e = s(l.b, r.b) := by
  simp only [Piece.mem_edges, Arm.shortJoin, Walk.edges_append, Walk.edges_concat,
    List.concat_eq_append, List.mem_append, List.mem_singleton, Walk.edges_reverse, List.mem_reverse]
  tauto

private theorem contract_cover {E : Finset (Sym2 ℕ)} {x y z m : ℕ}
    (hfresh : ∀ e ∈ E, y ∉ e) (hnew : s(x, z) ∉ E)
    {p : Fin m → Piece} (hp : Cover (insert s(x, y) (insert s(y, z) E)) p)
    (hy : Even (degree (insert s(x, y) (insert s(y, z) E)) y))
    (hcard : 2 * m ≤ (oddVertices (insert s(x, y) (insert s(y, z) E))).card) :
    ∃ q : Fin m → Piece, Cover (insert s(x, z) E) q := by
  classical
  have heven (j : Fin m × Bool) : endpoint p j ≠ y := fun h =>
    (Nat.not_odd_iff_even.mpr hy) (((hp.ends_exact hcard).2 y).mp ⟨j, h⟩)
  have heq : s(y, x) = s(x, y) := Sym2.eq_swap
  have hform : ∀ i, ∃ q : Piece, ∀ e, e ∈ q.edges ↔
      (e ∈ (p i).edges ∧ y ∉ e) ∨ (e = s(x, z) ∧ s(x, y) ∈ (p i).edges) := by
    intro i
    obtain ⟨s, hs⟩ := Shape.exists_of_piece (p i) (heven (i, false)) (heven (i, true))
    cases s with
    | away a ha =>
      rw [← hs]
      have havoid {e} (he : e ∈ a.edges) : y ∉ e := fun h =>
        ha (Walk.mem_support_of_mem_edges ((a.mem_edges e).mp he) h)
      have hno : s(x, y) ∉ a.edges := fun h => havoid h (Sym2.mem_mk_right _ _)
      exact ⟨a, fun e => by
        change e ∈ a.edges ↔ (e ∈ a.edges ∧ y ∉ e) ∨ (e = s(x, z) ∧ s(x, y) ∈ a.edges)
        simp only [hno, and_false, or_false]
        exact ⟨fun h => ⟨h, havoid h⟩, And.left⟩⟩
    | through l r hd =>
      rw [← hs]
      have hl : s(y, l.b) ∈ (p i).edges := by
        rw [← hs, Shape.piece, Arm.join_edges]
        exact Or.inr (Or.inl rfl)
      have hr : s(y, r.b) ∈ (p i).edges := by
        rw [← hs, Shape.piece, Arm.join_edges]
        exact Or.inr (Or.inr rfl)
      have hb (v : ℕ) (hv : s(y, v) ∈ (p i).edges) : v = x ∨ v = z := by
        have h := hp.subset i hv
        rw [← heq, Finset.mem_insert, Finset.mem_insert, eq_star, eq_star] at h
        exact h.imp_right fun h => h.resolve_right (fun he => hfresh _ he (Sym2.mem_mk_left _ _))
      have hn : l.b ≠ r.b := fun h => hd l.walk.end_mem_support (h.symm ▸ r.walk.end_mem_support)
      have hpair : (l.b = x ∧ r.b = z) ∨ (l.b = z ∧ r.b = x) := by
        rcases hb _ hl with h | h <;> rcases hb _ hr with h' | h'
        · exact (hn (h.trans h'.symm)).elim
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
        · exact (hn (h.trans h'.symm)).elim
      have hshort : s(l.b, r.b) = s(x, z) := by
        rcases hpair with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h, h']
        · rw [h, h', Sym2.eq_swap]
      have hxyi : s(x, y) ∈ (l.join r hd).edges := by
        rw [← heq, Arm.join_edges]
        rcases hpair with ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inr (Or.inl (by rw [h]))
        · exact Or.inr (Or.inr (by rw [h]))
      refine ⟨l.shortJoin r hd hn, fun e => ?_⟩
      change e ∈ (l.shortJoin r hd hn).edges ↔
        (e ∈ (l.join r hd).edges ∧ y ∉ e) ∨ (e = s(x, z) ∧ s(x, y) ∈ (l.join r hd).edges)
      rw [Arm.short_edges, hshort, and_iff_left hxyi, Arm.join_edges]
      have hnon : (e ∈ l.walk.edges ∨ e ∈ r.walk.edges) → y ∉ e :=
        fun h => h.elim l.no_incident r.no_incident
      have hleft : e = s(y, l.b) → y ∈ e := fun h => h ▸ Sym2.mem_mk_left _ _
      have hright : e = s(y, r.b) → y ∈ e := fun h => h ▸ Sym2.mem_mk_left _ _
      tauto
  choose q hq using hform
  have hrest {e : Sym2 ℕ} (he : e ∈ insert s(x, y) (insert s(y, z) E)) (hy' : y ∉ e) :
      e ∈ E := by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (hy' (Sym2.mem_mk_right _ _)).elim
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (hy' (Sym2.mem_mk_left _ _)).elim
    · exact he
  refine ⟨q, ⟨?_, ?_, ?_⟩⟩
  · intro i e he
    rcases (hq i e).mp he with ⟨h, hy'⟩ | ⟨rfl, _⟩
    · exact Finset.mem_insert_of_mem (hrest (hp.subset i h) hy')
    · exact Finset.mem_insert_self _ _
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · obtain ⟨i, hi⟩ := hp.covers _ (Finset.mem_insert_self _ _)
      exact ⟨i, (hq i _).mpr (Or.inr ⟨rfl, hi⟩)⟩
    · obtain ⟨i, hi⟩ := hp.covers _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
      exact ⟨i, (hq i _).mpr (Or.inl ⟨hi, hfresh e he⟩)⟩
  · intro e i j hi hj
    rcases (hq i e).mp hi with ⟨hi', hiy⟩ | ⟨hei, hi'⟩
    · rcases (hq j e).mp hj with ⟨hj', _⟩ | ⟨hej, _⟩
      · exact hp.unique hi' hj'
      · exact (hnew (hej ▸ hrest (hp.subset i hi') hiy)).elim
    · rcases (hq j e).mp hj with ⟨hj', hjy⟩ | ⟨_, hj'⟩
      · exact (hnew (hei ▸ hrest (hp.subset j hj') hjy)).elim
      · exact hp.unique hi' hj'


private theorem degree_insert_mk {E : Finset (Sym2 ℕ)} {x y : ℕ} (h : s(x, y) ∉ E)
    (v : ℕ) : degree (insert s(x, y) E) v = degree E v + if v = x ∨ v = y then 1 else 0 := by
  rw [degree_insert h]
  by_cases hv : v ∈ s(x, y)
  · rw [if_pos hv, if_pos (Sym2.mem_iff.mp hv)]
  · rw [if_neg hv, if_neg (fun h => hv (Sym2.mem_iff.mpr h))]

private theorem degree_erase_mk {E : Finset (Sym2 ℕ)} {x y : ℕ} (h : s(x, y) ∈ E)
    (v : ℕ) : degree E v = degree (E.erase s(x, y)) v + if v = x ∨ v = y then 1 else 0 := by
  have he := degree_insert_mk (Finset.notMem_erase (s := E) (a := s(x, y))) v
  rwa [Finset.insert_erase h] at he

private theorem degree_of_edge {E : Finset (Sym2 ℕ)} {e : Sym2 ℕ} {v : ℕ}
    (he : e ∈ E) (hv : v ∈ e) : 0 < degree E v :=
  degree_pos.mpr (mem_vertices.mpr ⟨e, he, hv⟩)

private theorem odd_card_add_edge {E : Finset (Sym2 ℕ)} {x y : ℕ} (hxy : x ≠ y)
    (he : s(x, y) ∉ E) (hx : ¬ Odd (degree E x)) :
    (oddVertices (insert s(x, y) E)).card =
      (oddVertices E).card + if Odd (degree E y) then 0 else 2 := by
  classical
  by_cases hy : Odd (degree E y)
  · have hs : oddVertices (insert s(x, y) E) = insert x ((oddVertices E).erase y) := by
      ext v
      by_cases hvx : v = x
      · subst v
        simp [degree_insert_mk he, Nat.odd_add_one, hx]
      · by_cases hvy : v = y
        · subst v
          simp [degree_insert_mk he, Nat.odd_add_one, hy, hvx]
        · simp [degree_insert_mk he, hvx, hvy]
    rw [hs, Finset.card_insert_of_notMem, Finset.card_erase_of_mem (mem_oddVertices.mpr hy),
      if_pos hy]
    · have hpos := Finset.card_pos.mpr ⟨_, mem_oddVertices.mpr hy⟩
      omega
    · simp [hx]
  · have hs : oddVertices (insert s(x, y) E) = insert x (insert y (oddVertices E)) := by
      ext v
      by_cases hvx : v = x
      · subst v
        simp [degree_insert_mk he, Nat.odd_add_one, hx]
      · by_cases hvy : v = y
        · subst v
          simp [degree_insert_mk he, Nat.odd_add_one, hy]
        · simp [degree_insert_mk he, hvx, hvy]
    have hy' : y ∉ oddVertices E := fun h => hy (mem_oddVertices.mp h)
    have hx' : x ∉ insert y (oddVertices E) := by simp [hxy, hx]
    rw [hs, Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy', if_neg hy]

private def Loopless (E : Finset (Sym2 ℕ)) : Prop := ∀ x, s(x, x) ∉ E

private def Exceptional (E : Finset (Sym2 ℕ)) (x : ℕ) : Prop :=
  0 < degree E x ∧ ¬ Odd (degree E x)

private def OneEven (E : Finset (Sym2 ℕ)) : Prop :=
  ∀ ⦃x y⦄, Exceptional E x → Exceptional E y → x = y

private theorem oneEven_of_except {E : Finset (Sym2 ℕ)} {x : ℕ}
    (h : ∀ z, z ≠ x → 0 < degree E z → Odd (degree E z)) : OneEven E := by
  have h' {z} (hz : Exceptional E z) : z = x := by
    by_contra ht
    exact hz.2 (h z ht hz.1)
  intro a b ha hb
  exact (h' ha).trans (h' hb).symm

private theorem loopless_insert {E : Finset (Sym2 ℕ)} {x y : ℕ} (hE : Loopless E) (hxy : x ≠ y) :
    Loopless (insert s(x, y) E) := by
  intro v hv
  rcases Finset.mem_insert.mp hv with he | he
  · rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨h', h⟩ <;> exact hxy (h.symm.trans h')
  · exact hE v he

private theorem HasPaths.add_single {E : Finset (Sym2 ℕ)} {x y : ℕ} (h : HasPaths E)
    (he : s(x, y) ∉ E) (hxy : x ≠ y) (hx : ¬ Odd (degree E x)) (hy : ¬ Odd (degree E y)) :
    HasPaths (insert s(x, y) E) := by
  classical
  obtain ⟨m, p, hp, hc⟩ := h
  let a : Piece := ⟨x, y, (show K.Adj x y from hxy).toWalk,
    (show K.Adj x y from hxy).isPath_toWalk, hxy⟩
  let q : Fin (m + 1) → Piece := Fin.cases a p
  have ha (e : Sym2 ℕ) : e ∈ (q 0).edges ↔ e = s(x, y) := by
    change e ∈ a.edges ↔ _
    simp [a]
  have hq (i : Fin m) : q i.succ = p i := rfl
  refine ⟨m + 1, q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i e hi
    refine Fin.cases (fun hi => ?_) (fun j hj => ?_) i hi
    · exact Finset.mem_insert.mpr (Or.inl ((ha e).mp hi))
    · exact Finset.mem_insert_of_mem (hp.subset j (by simpa only [hq] using hj))
  · intro e h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨0, (ha _).mpr rfl⟩
    · obtain ⟨i, hi⟩ := hp.covers _ h
      exact ⟨i.succ, hq i ▸ hi⟩
  · intro e i j hi hj
    refine Fin.cases (fun hi => ?_) (fun i hi => ?_) i hi <;>
      refine Fin.cases (fun hj => ?_) (fun j hj => ?_) j hj
    · rfl
    · exact (he ((ha e).mp hi ▸ hp.subset j (by simpa only [hq] using hj))).elim
    · exact (he ((ha e).mp hj ▸ hp.subset i (by simpa only [hq] using hi))).elim
    · exact congrArg Fin.succ (hp.unique (by simpa only [hq] using hi) (by simpa only [hq] using hj))
  · rw [odd_card_add_edge hxy he hx, if_neg hy]
    omega

private theorem HasPaths.restore {E : Finset (Sym2 ℕ)} {x y : ℕ} (h : HasPaths E)
    (hxy : x ≠ y) (he : s(x, y) ∉ E) (hx : ¬ Odd (degree E x))
    (hodd : ∀ z, s(x, z) ∈ insert s(x, y) E → Odd (degree E z)) :
    HasPaths (insert s(x, y) E) := by
  classical
  obtain ⟨m, p, hp, hc⟩ := h
  obtain ⟨q, hq⟩ := extend_cover he (Nat.not_odd_iff_even.mp hx) hodd hp hc
  refine ⟨m, q, hq, ?_⟩
  rw [odd_card_add_edge hxy he hx, if_pos (hodd y (Finset.mem_insert_self _ _)), add_zero]
  exact hc

set_option maxHeartbeats 600000 in
/-- Induction on the number of edges. Subdividing one edge gives the even vertex needed
for the exchange when every non-isolated vertex is odd. -/
private theorem hasPaths_of_oneEven (E : Finset (Sym2 ℕ)) (hE : Loopless E)
    (hOne : OneEven E) : HasPaths E := by
  classical
  generalize hec : E.card = k
  induction k using Nat.strong_induction_on generalizing E with
  | h k ih =>
    have evenCase (F : Finset (Sym2 ℕ)) (hF : Loopless F) (hFOne : OneEven F)
        (hFc : F.card = k) (y : ℕ) (hy : Exceptional F y) : HasPaths F := by
      obtain ⟨e, he, hye⟩ := mem_vertices.mp (degree_pos.mp hy.1)
      obtain ⟨x, hxe⟩ := eq_star_of_mem hye
      rw [hxe, Sym2.eq_swap (a := y) (b := x)] at he
      have hxy : x ≠ y := fun h => hF y (h ▸ he)
      have hOdd (v : ℕ) (hne : v ≠ y) (hv : 0 < degree F v) : Odd (degree F v) := by
        by_contra hn
        exact hne (hFOne ⟨hv, hn⟩ hy)
      let C := F.erase s(x, y)
      have hCn : s(x, y) ∉ C := Finset.notMem_erase _ _
      have hFC : insert s(x, y) C = F := Finset.insert_erase he
      have hd (v : ℕ) := degree_erase_mk he v
      have hCx : ¬ Odd (degree C x) := by
        have hxo := hOdd x hxy (degree_of_edge he (Sym2.mem_mk_left _ _))
        rw [hd x, if_pos (Or.inl rfl), Nat.odd_add_one] at hxo
        exact hxo
      have hCy : Odd (degree C y) := by
        have hy' := hy.2
        rw [hd y, if_pos (Or.inr rfl), Nat.odd_add_one, not_not] at hy'
        exact hy'
      have hOther (v : ℕ) (hvx : v ≠ x) (hvy : v ≠ y) : degree F v = degree C v := by
        simpa [hvx, hvy] using hd v
      have hCOne : OneEven C := oneEven_of_except fun v hv hpos => by
        by_cases hvy : v = y
        · simpa [hvy] using hCy
        · rw [← hOther v hv hvy]
          exact hOdd v hvy (by rw [hOther v hv hvy]; exact hpos)
      have hC : HasPaths C := ih C.card (by
        rw [← hFc]; exact Finset.card_erase_lt_of_mem he) C
        (fun v h => hF v (Finset.mem_of_mem_erase h)) hCOne rfl
      rw [← hFC]
      apply hC.restore hxy hCn hCx
      intro v hv
      rw [hFC] at hv
      have hvx : v ≠ x := fun h => hF x (h ▸ hv)
      by_cases hvy : v = y
      · rwa [hvy]
      · rw [← hOther v hvx hvy]
        exact hOdd v hvy (degree_of_edge hv (Sym2.mem_mk_right _ _))
    by_cases hEven : ∃ y, Exceptional E y
    · obtain ⟨y, hy⟩ := hEven
      exact evenCase E hE hOne hec y hy
    have hOdd (v : ℕ) (hv : 0 < degree E v) : Odd (degree E v) := by
      by_contra hn
      exact hEven ⟨v, hv, hn⟩
    by_cases hEmpty : E = ∅
    · subst E
      exact ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun e he => (Finset.notMem_empty e he).elim,
        fun {e i} => i.elim0⟩, Nat.zero_le _⟩
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    revert he
    induction e using Sym2.ind with
    | _ x z =>
      intro he
      have hxz : x ≠ z := fun h => hE z (h ▸ he)
      let C := E.erase s(x, z)
      have hCn : s(x, z) ∉ C := Finset.notMem_erase _ _
      have hCE : insert s(x, z) C = E := Finset.insert_erase he
      have hCL : Loopless C := fun v h => hE v (Finset.mem_of_mem_erase h)
      have hd (v : ℕ) := degree_erase_mk he v
      have hxd := degree_of_edge he (Sym2.mem_mk_left x z)
      have hdx : degree E x = degree C x + 1 := by
        have h := hd x
        rw [if_pos (Or.inl rfl)] at h
        exact h
      have hcx : ¬ Odd (degree C x) := by
        have h := hOdd x hxd
        rw [hd x, if_pos (Or.inl rfl), Nat.odd_add_one] at h
        exact h
      have hcz : ¬ Odd (degree C z) := by
        have h := hOdd z (degree_of_edge he (Sym2.mem_mk_right _ _))
        rw [hd z, if_pos (Or.inr rfl), Nat.odd_add_one] at h
        exact h
      have hOther (v : ℕ) (hx : v ≠ x) (hz : v ≠ z) : degree E v = degree C v := by
        simpa [hx, hz] using hd v
      by_cases hx1 : degree E x = 1
      · have hx0 : degree C x = 0 := by
          have h := hd x
          rw [if_pos (Or.inl rfl), hx1] at h
          omega
        have hCOne : OneEven C := oneEven_of_except fun v hv hpos => by
          have hvx : v ≠ x := fun h => by rw [h, hx0] at hpos; omega
          rw [← hOther v hvx hv]
          exact hOdd v (by rwa [hOther v hvx hv])
        have hC : HasPaths C := ih C.card (by
          rw [← hec]; exact Finset.card_erase_lt_of_mem he) C hCL hCOne rfl
        rw [← hCE]
        exact hC.add_single hCn hxz hcx hcz
      have hCpos : 0 < degree C x := by omega
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (vertices E)
      have hyFresh (e : Sym2 ℕ) (he : e ∈ E) : y ∉ e :=
        fun h => hy (mem_vertices.mpr ⟨e, he, h⟩)
      have hxy : x ≠ y := fun h => hyFresh _ he (h ▸ Sym2.mem_mk_left _ _)
      have hyz : y ≠ z := fun h => hyFresh _ he (h.symm ▸ Sym2.mem_mk_right _ _)
      have hyC (e : Sym2 ℕ) (he : e ∈ C) : y ∉ e := hyFresh e (Finset.mem_of_mem_erase he)
      have hyzC : s(y, z) ∉ C := fun h => hyC _ h (Sym2.mem_mk_left _ _)
      let F := insert s(y, z) C
      have hxyF : s(x, y) ∉ F := by
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hxy h
          · exact hxz h
        · exact hyC _ h (Sym2.mem_mk_right _ _)
      let H := insert s(x, y) F
      have hFd (v : ℕ) := degree_insert_mk hyzC v
      have hHd (v : ℕ) := degree_insert_mk hxyF v
      have hyE : degree E y = 0 := Nat.eq_zero_of_not_pos (by rwa [degree_pos])
      have hyC0 : degree C y = 0 := (hOther y hxy.symm hyz).symm.trans hyE
      have hFx : degree F x = degree C x := by simpa [hxy, hxz] using hFd x
      have hFy : degree F y = 1 := by simpa [hyC0] using hFd y
      have hFrest (v : ℕ) (hvx : v ≠ x) (hvy : v ≠ y) : degree F v = degree E v := by
        rw [hFd v, hd v]
        simp [hvx, hvy, C]
      have hFodd (v : ℕ) (hvx : v ≠ x) (hv : 0 < degree F v) : Odd (degree F v) := by
        by_cases hvy : v = y
        · subst v
          simp [hFy]
        · rw [hFrest v hvx hvy] at hv ⊢
          exact hOdd v hv
      have hFL : Loopless F := loopless_insert hCL hyz
      have hHL : Loopless H := loopless_insert hFL hxy
      have hFc : F.card = k := by
        rw [← hec, ← hCE, Finset.card_insert_of_notMem hCn, Finset.card_insert_of_notMem hyzC]
      have hFp : HasPaths F := evenCase F hFL (oneEven_of_except hFodd) hFc x
        ⟨hFx.symm ▸ hCpos, hFx.symm ▸ hcx⟩
      have hHp : HasPaths H := hFp.restore hxy hxyF (hFx.symm ▸ hcx) fun v hv => by
        have hvx : v ≠ x := by
          intro h
          subst v
          exact hHL x hv
        rcases Finset.mem_insert.mp hv with he | he
        · rw [eq_star.mp he, hFy]
          decide
        · exact hFodd v hvx (degree_of_edge he (Sym2.mem_mk_right _ _))
      have hHy : degree H y = 2 := by simpa [hFy] using hHd y
      have hHo : oddVertices H = oddVertices E := by
        ext v
        simp only [mem_oddVertices]
        by_cases hvx : v = x
        · subst v
          rw [hHd x, hd x, if_pos (Or.inl rfl), if_pos (Or.inl rfl), hFx]
        · by_cases hvy : v = y
          · subst v
            simp [hHy, hyE]
          · rw [hHd v, hFrest v hvx hvy]
            simp [hvx, hvy]
      obtain ⟨m, p, hp, hc⟩ := hHp
      obtain ⟨q, hq⟩ := contract_cover hyC hCn hp (by rw [hHy]; decide) hc
      exact ⟨m, q, hCE ▸ hq, hHo ▸ hc⟩

/-- A path in the image of an embedding lifts to a path in the original graph. -/
private theorem lift_piece {V : Type} {G : SimpleGraph V} (f : V ↪ ℕ) (p : Piece)
    (he : ∀ e ∈ p.edges, e ∈ (G.map f).edgeSet) :
    ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧
      ∀ e : Sym2 V, e ∈ q.edges ↔ Sym2.map f e ∈ p.edges := by
  let H := G.map f
  let φ : G ↪g H := SimpleGraph.Embedding.map f G
  let ψ := φ.isoInduceRange.symm
  let w := p.walk.transfer H (fun e h => he e ((p.mem_edges e).mpr h))
  have hs : ∀ v ∈ w.support, v ∈ Set.range φ := by
    intro v hv
    have hpv : v ∈ p.walk.support := by simpa only [w, Walk.support_transfer] using hv
    obtain ⟨e, he', hv'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil p.not_nil).mp hpv
    have hg := he e ((p.mem_edges e).mpr he')
    rw [SimpleGraph.edgeSet_map] at hg
    obtain ⟨e', _, rfl⟩ := hg
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hv'
    exact ⟨u, hu⟩
  let r := w.induce (Set.range φ) hs
  let q := r.map ψ.toHom
  have hw : w.IsPath := by simpa [w, Walk.isPath_def] using p.path
  have hr : r.IsPath := by
    apply (Walk.isPath_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (Set.range φ)).toHom) Subtype.val_injective).mp
    exact (congrArg (fun t : H.Walk p.a p.b => t.IsPath) (Walk.map_induce w hs)).mpr hw
  have hmap : q.edges.map (Sym2.map f) = p.walk.edges := by
    have h₁ : r.edges.map (Sym2.map Subtype.val) = w.edges := by
      have hh := congrArg (fun t => t.edges) (Walk.map_induce w hs)
      rw [Walk.edges_map] at hh
      exact hh
    have h₂ : (fun t : Set.range φ => f (ψ t)) = Subtype.val := by
      funext t
      exact congrArg Subtype.val (φ.isoInduceRange.apply_symm_apply t)
    change (r.map ψ.toHom).edges.map (Sym2.map f) = _
    rw [Walk.edges_map, List.map_map]
    have h₃ : (Sym2.map f ∘ Sym2.map ψ.toHom) = Sym2.map (Subtype.val : Set.range φ → ℕ) := by
      funext e
      exact (Sym2.map_map e).trans (congrArg (fun g => Sym2.map g e) h₂)
    rw [h₃, h₁, Walk.edges_transfer]
  refine ⟨_, _, q, hr.map ψ.injective, fun e => ?_⟩
  rw [Piece.mem_edges, ← hmap, List.mem_map]
  exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨e', he', hh⟩ =>
    (OMA.R_Erdos583_erdos_583_R1.sym2_map_injective f.injective hh) ▸ he'⟩

private theorem finite_odd_decomposition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hodd : ∀ v, Odd (G.degree v)) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      G.IsDecomposition D ∧ D.card ≤ (n + 1) / 2 := by
  classical
  let f : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let μ : Sym2 (Fin n) ↪ Sym2 ℕ :=
    ⟨Sym2.map f, OMA.R_Erdos583_erdos_583_R1.sym2_map_injective f.injective⟩
  let E := G.edgeFinset.map μ
  have hmem {v : Fin n} {e : Sym2 (Fin n)} : f v ∈ μ e ↔ v ∈ e := by
    change f v ∈ Sym2.map f e ↔ v ∈ e
    rw [Sym2.mem_map]
    exact ⟨fun ⟨u, hu, he⟩ => f.injective he ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
  have hdegree (v : Fin n) : degree E (f v) = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter]
    have hh : E.filter (f v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).map μ := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, hv⟩
        exact ⟨e', ⟨he', hmem.mp hv⟩, rfl⟩
      · rintro ⟨e', ⟨he', hv⟩, rfl⟩
        exact ⟨⟨e', he', rfl⟩, hmem.mpr hv⟩
    rw [degree, hh, Finset.card_map]
  have hloop : Loopless E := by
    intro x hx
    obtain ⟨e, he, hx⟩ := Finset.mem_map.mp hx
    have hn := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
    apply hn
    apply (Sym2.isDiag_map f.injective).mp
    change (μ e).IsDiag
    rw [hx, Sym2.mk_isDiag_iff]
  have hrange {v : ℕ} (hv : 0 < degree E v) : v ∈ Set.range f := by
    obtain ⟨e, he, hev⟩ := mem_vertices.mp (degree_pos.mp hv)
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨v', _, hv'⟩ := Sym2.mem_map.mp (show v ∈ Sym2.map f e' from hev)
    exact ⟨v', hv'⟩
  have hall {v : ℕ} (hv : 0 < degree E v) : Odd (degree E v) := by
    obtain ⟨u, rfl⟩ := hrange hv
    rw [hdegree]
    exact hodd u
  obtain ⟨m, p, hp, hc⟩ := hasPaths_of_oneEven E hloop (by
    intro x y hx _
    exact (hx.2 (hall hx.1)).elim)
  have hc' : (oddVertices E).card ≤ n := by
    calc
      _ ≤ (Finset.univ.image f).card := Finset.card_le_card (by
        intro v hv
        obtain ⟨u, hu⟩ := hrange (degree_pos.mpr (Finset.mem_filter.mp hv).1)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hedge {e : Sym2 ℕ} : e ∈ E ↔ e ∈ (G.map f).edgeSet := by
    rw [SimpleGraph.edgeSet_map]
    simp only [E, Finset.mem_map, Set.mem_image, SimpleGraph.mem_edgeFinset]
    rfl
  choose a b q hq hqe using fun i => lift_piece (G := G) f (p i) (fun e he =>
    hedge.mp (hp.subset i he))
  let D := Finset.univ.image (fun i => (q i).toSubgraph)
  have htrace {i : Fin m} {e : Sym2 (Fin n)} :
      e ∈ (q i).toSubgraph.edgeSet ↔ μ e ∈ (p i).edges := by
    rw [Walk.edgeSet_toSubgraph]
    exact hqe i e
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨a i, b i, q i, hq i, rfl⟩
  · intro H hH H' hH' hn
    change Disjoint H.edgeSet H'.edgeSet
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hH'
    exact Set.disjoint_left.mpr fun e hi hj =>
      hn (congrArg (fun k => (q k).toSubgraph) (hp.unique (htrace.mp hi) (htrace.mp hj)))
  · ext e
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      obtain ⟨i, hi⟩ := hp.covers (μ e) (Finset.mem_map.mpr ⟨e, SimpleGraph.mem_edgeFinset.mpr he, rfl⟩)
      exact ⟨(q i).toSubgraph, Finset.mem_image_of_mem _ (Finset.mem_univ _), htrace.mpr hi⟩
  · have hDm : D.card ≤ m := Finset.card_image_le.trans_eq (by simp)
    omega

end
end OMA.OddPathDecomposition

theorem OMA.solution : OMA.R_Erdos583_erdos_583_R1.H1 := by
  intro n _ G _ _ hodd
  exact OMA.OddPathDecomposition.finite_odd_decomposition G hodd
