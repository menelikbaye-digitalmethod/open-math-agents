import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A reduction using shortest paths in the subgraph of triangle edges. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2

open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R2
  (joinTerminalPaths noDyadic_commonNeighbor_unique)

private theorem powerInInterval (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, 2 ≤ k ∧ m + 2 ≤ 2 ^ k ∧ 2 ^ k ≤ m + m + 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 2 ≤ m
    · obtain ⟨k, hk, hlo, hhi⟩ := ih h
      by_cases next : m.succ + 2 ≤ 2 ^ k
      · exact ⟨k, hk, next, by omega⟩
      · refine ⟨k + 1, by omega, ?_, ?_⟩ <;> rw [pow_succ] <;> omega
    · refine ⟨2, le_rfl, ?_, ?_⟩ <;> norm_num <;> omega

private theorem expandShortest {U : Type*} {K : SimpleGraph U}
    (unique : ∀ {a b x y : U}, a ≠ b → K.Adj a x → K.Adj b x →
      K.Adj a y → K.Adj b y → x = y) :
    ∀ {u v : U} (p : K.Walk u v), p.length = K.dist u v →
      (∀ a b, s(a,b) ∈ p.edges → ∃ x, K.Adj a x ∧ K.Adj b x) →
      ∀ j : ℕ, j ≤ p.length →
        ∃ q : K.Walk u v, q.IsPath ∧ q.length = p.length + j ∧
          ∀ x ∈ q.support, K.dist x v ≤ p.length ∧
            (K.dist x v = p.length → x = u ∨
              ∃ y, K.Adj u x ∧ K.Adj u y ∧ K.Adj x y ∧ K.dist y v < p.length) := by
  intro u v p
  induction p with
  | nil =>
    intro _ _ j hj
    have hj0 : j = 0 := by simpa using hj
    subst j
    refine ⟨.nil, Walk.IsPath.nil, by simp, ?_⟩
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst x
    simp
  | @cons a b v ab p ih =>
    intro shortest triangles j hj
    simp only [Walk.length_cons] at hj
    have headDist : K.dist a v = p.length + 1 := by
      simpa only [Walk.length_cons] using shortest.symm
    have tailShortest : p.length = K.dist b v := by
      obtain ⟨r, hr⟩ := p.reachable.exists_walk_length_eq_dist
      have upper := SimpleGraph.dist_le p
      have lower := SimpleGraph.dist_le (r.cons ab)
      simp only [Walk.length_cons, hr] at lower
      omega
    have tailTriangles (x y : U) (he : s(x,y) ∈ p.edges) :
        ∃ t, K.Adj x t ∧ K.Adj y t :=
      triangles x y (by
        simp only [Walk.edges_cons, List.mem_cons]
        exact Or.inr he)
    by_cases hj' : j ≤ p.length
    · obtain ⟨q, hq, qlen, bound⟩ := ih tailShortest tailTriangles j hj'
      have fresh : a ∉ q.support := by
        intro ha
        have h := (bound a ha).1
        omega
      refine ⟨q.cons ab, hq.cons fresh, by simp only [Walk.length_cons, qlen] <;> omega, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with h | ht
      · subst t
        exact ⟨by omega, fun _ => Or.inl rfl⟩
      · have h := (bound t ht).1
        exact ⟨by omega, fun e => by omega⟩
    · obtain ⟨x, ax, bx⟩ := triangles a b (by simp)
      have hj'' : j - 1 ≤ p.length := by omega
      obtain ⟨q, hq, qlen, bound⟩ := ih tailShortest tailTriangles (j - 1) hj''
      have upper : K.dist x v ≤ p.length + 1 := by
        simpa only [Walk.length_cons] using SimpleGraph.dist_le (p.cons bx.symm)
      have lower : p.length ≤ K.dist x v := by
        obtain ⟨r, hr⟩ := (p.cons bx.symm).reachable.exists_walk_length_eq_dist
        have step := SimpleGraph.dist_le (r.cons ax)
        simp only [Walk.length_cons, hr] at step
        omega
      have freshX : x ∉ q.support := by
        intro hx
        obtain ⟨h, eqCase⟩ := bound x hx
        rcases eqCase (by omega) with e | ⟨y, _, by', xy, dy⟩
        · exact bx.ne e.symm
        · have e : a = y := unique bx.ne ab.symm ax.symm by' xy
          rw [← e, headDist] at dy
          omega
      have freshA : a ∉ (q.cons bx.symm).support := by
        simp only [Walk.support_cons, List.mem_cons, not_or]
        refine ⟨ax.ne, ?_⟩
        intro ha
        have h := (bound a ha).1
        omega
      refine ⟨.cons ax (.cons bx.symm q), (hq.cons freshX).cons freshA,
        by simp only [Walk.length_cons, qlen] <;> omega, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with h | h | ht
      · subst t
        exact ⟨by omega, fun _ => Or.inl rfl⟩
      · subst t
        exact ⟨by omega, fun _ =>
          Or.inr ⟨b, ax, ab, bx.symm, by rw [← tailShortest]; omega⟩⟩
      · have h := (bound t ht).1
        exact ⟨by omega, fun e => by omega⟩

private theorem adjacentTriangleNeighbors {V : Type*} (T : SimpleGraph V)
    (triangles : ∀ a b, T.Adj a b → ∃ x, T.Adj a x ∧ T.Adj b x)
    (absent : ¬ ∃ (k : ℕ) (w : V) (c : T.Walk w w),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (z : V) (a b : {x : V // x ≠ z})
    (za : T.Adj z a) (zb : T.Adj z b) (ab : a ≠ b)
    (reachable : (T.induce {x : V | x ≠ z}).Reachable a b) :
    T.Adj a b := by
  classical
  by_contra notAdj
  let U := {x : V // x ≠ z}
  let K : SimpleGraph U := T.induce {x : V | x ≠ z}
  change K.Reachable a b at reachable
  let P (n : ℕ) : Prop :=
    ∃ (u v : U) (p : K.Walk u v), T.Adj z u ∧ T.Adj z v ∧
      u ≠ v ∧ ¬ K.Adj u v ∧ p.length = n
  have existsLength : ∃ n, P n := by
    obtain ⟨p⟩ := reachable
    exact ⟨p.length, a, b, p, za, zb, ab, notAdj, rfl⟩
  obtain ⟨u, v, p, zu, zv, uv, nuv, plen⟩ := Nat.find_spec existsLength
  have minimal {x y : U} (r : K.Walk x y) (zx : T.Adj z x) (zy : T.Adj z y)
      (xy : x ≠ y) (nxy : ¬ K.Adj x y) : p.length ≤ r.length := by
    rw [plen]
    exact Nat.find_min' existsLength (show P r.length from ⟨x, y, r, zx, zy, xy, nxy, rfl⟩)
  have shortest : p.length = K.dist u v := by
    obtain ⟨r, hr⟩ := p.reachable.exists_walk_length_eq_dist
    apply le_antisymm _ (SimpleGraph.dist_le p)
    rw [← hr]
    exact minimal r zu zv uv nuv
  have long : 2 ≤ p.length := by
    by_contra h
    have small : p.length = 0 ∨ p.length = 1 := by omega
    rcases small with len | len
    · exact uv (Walk.eq_of_length_eq_zero len)
    · exact nuv (p.adj_of_length_eq_one len)
  have inside {x : U} (hx : x ∈ p.support) (xu : x ≠ u) (xv : x ≠ v) :
      ¬ T.Adj z x := by
    intro zx
    obtain ⟨r, s, _, _, split⟩ :=
      ((p.isPath_of_length_eq_dist shortest).mem_support_iff_exists_append).mp hx
    have rpos : 0 < r.length :=
      Nat.pos_of_ne_zero (fun h => xu (Walk.eq_of_length_eq_zero h).symm)
    have spos : 0 < s.length :=
      Nat.pos_of_ne_zero (fun h => xv (Walk.eq_of_length_eq_zero h))
    have sum := congrArg (fun d : K.Walk u v => d.length) split
    simp only [Walk.length_append] at sum
    have nux : ¬ K.Adj u x := by
      intro ux
      have xvadj : K.Adj x v := by
        by_contra h
        have le := minimal s zx zv xv h
        omega
      apply x.property
      exact noDyadic_commonNeighbor_unique absent
        (show (u : V) ≠ (v : V) from fun h => uv (Subtype.ext h))
        (show T.Adj (u : V) x from ux)
        (show T.Adj (v : V) x from xvadj.symm) zu.symm zv.symm
    have le := minimal r zu zx xu.symm nux
    omega
  have onPath (x y : U) (he : s(x,y) ∈ p.edges) :
      ∃ t, K.Adj x t ∧ K.Adj y t := by
    have xy := p.adj_of_mem_edges he
    obtain ⟨t, xt, yt⟩ := triangles x y xy
    have tz : t ≠ z := by
      intro e
      subst t
      have endpoint (w : U) (hw : w ∈ p.support) (zw : T.Adj z w) :
          w = u ∨ w = v := by
        by_cases hu : w = u
        · exact Or.inl hu
        · by_cases hv : w = v
          · exact Or.inr hv
          · exact (inside hw hu hv zw).elim
      rcases endpoint x (p.fst_mem_support_of_mem_edges he) xt.symm with hx | hx <;>
        rcases endpoint y (p.snd_mem_support_of_mem_edges he) yt.symm with hy | hy
      · exact xy.ne (hx.trans hy.symm)
      · exact nuv (by simpa only [hx, hy] using xy)
      · exact nuv (by simpa only [hx, hy] using xy.symm)
      · exact xy.ne (hx.trans hy.symm)
    exact ⟨⟨t, tz⟩, xt, yt⟩
  have unique {x y r s : U} (xy : x ≠ y) (xr : K.Adj x r) (yr : K.Adj y r)
      (xs : K.Adj x s) (ys : K.Adj y s) : r = s := by
    apply Subtype.ext
    exact noDyadic_commonNeighbor_unique absent
      (show (x : V) ≠ (y : V) from fun h => xy (Subtype.ext h)) xr yr xs ys
  obtain ⟨k, hk, hlo, hhi⟩ := powerInInterval p.length long
  obtain ⟨q, hq, qlen, _⟩ :=
    expandShortest unique p shortest onPath (2 ^ k - (p.length + 2)) (by omega)
  let hom : K →g T := ⟨Subtype.val, fun h => h⟩
  let r := q.map hom
  have rpath : r.IsPath := hq.map (f := hom) (fun _ _ h => Subtype.ext h)
  have rlen : r.length = q.length := Walk.length_map hom q
  have fresh : z ∉ r.support := by
    change z ∉ (q.map hom).support
    rw [Walk.support_map]
    intro hz
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hz
    exact x.property hx
  let c : T.Walk z z := .cons zu (r.concat zv.symm)
  have hc : c.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · change (Walk.cons zu (r.concat zv.symm)).tail.IsPath
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr (rpath.concat fresh zv.symm)
    · simp only [c, Walk.length_cons, Walk.length_concat]
      omega
  refine absent ⟨k, z, c, hk, hc, ?_⟩
  simp only [c, Walk.length_cons, Walk.length_concat]
  omega

private theorem reachableAfterDeleting {V : Type*} (G : SimpleGraph V)
    (cut : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    (z : V) (u v : {x : V // x ≠ z}) :
    (G.induce {x : V | x ≠ z}).Reachable u v := by
  classical
  let U := {x : V // x ≠ z}
  let K : SimpleGraph U := G.induce {x : V | x ≠ z}
  change K.Reachable u v
  by_contra h
  let S : Set V := {x | x = z ∨ ∃ w : U, (w : V) = x ∧ K.Reachable u w}
  have us : (u : V) ∈ S := Or.inr ⟨u, rfl, SimpleGraph.Reachable.refl u⟩
  have vs : (v : V) ∉ S := by
    rintro (e | ⟨w, hw, reach⟩)
    · exact v.property e
    · exact h ((Subtype.ext hw : w = v) ▸ reach)
  obtain ⟨x, xs, xz, y, ys, xy⟩ :=
    cut z S (Or.inl rfl) ⟨u, us, u.property⟩ ⟨v, vs⟩
  rcases xs with e | ⟨w, hw, reach⟩
  · exact xz e
  · have yz : y ≠ z := fun e => ys (Or.inl e)
    have wy : K.Adj w ⟨y, yz⟩ := by
      change G.Adj (w : V) y
      rwa [hw]
    exact ys (Or.inr ⟨⟨y, yz⟩, rfl, reach.trans wy.reachable⟩)

private theorem deleteMarkedEdge {V : Type*} {G : SimpleGraph V} {a b w : V}
    (c : G.Walk w w) (hc : c.IsCycle) (he : s(a,b) ∈ c.edges) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = c.length := by
  classical
  have hb := c.snd_mem_support_of_mem_edges he
  let d := c.rotate b hb
  have hd : d.IsCycle := hc.rotate hb
  have dlen : d.length = c.length := c.length_rotate b hb
  have mark : s(b,a) ∈ d.edges := (c.rotate_edges b hb).perm.mem_iff.mpr
    (by simpa only [show s(b,a) = s(a,b) from Sym2.eq_swap] using he)
  clear_value d
  cases d with
  | nil => simp at mark
  | @cons _ x _ bx p =>
    have hp := ((Walk.cons_isCycle_iff p bx).mp hd).1
    rw [Walk.length_cons] at dlen
    by_cases h : a = x
    · subst a
      exact ⟨p, hp, dlen⟩
    · have edge : s(b,a) ∈ p.edges := by
        rw [Walk.edges_cons, List.mem_cons] at mark
        exact mark.resolve_left (fun e => h (Sym2.congr_right.mp e))
      have pen : a = p.penultimate := hp.eq_penultimate_of_mem_edges edge
      have nonempty : ¬ p.Nil := fun hn => bx.ne hn.eq.symm
      let last := p.adj_penultimate nonempty
      have eq : p.dropLast.concat last = p := Walk.concat_dropLast last
      have hp' : (p.dropLast.concat last).IsPath := by rwa [eq]
      obtain ⟨hdrop, fresh⟩ := (Walk.concat_isPath_iff last).mp hp'
      have route : (p.dropLast.cons bx).IsPath := hdrop.cons fresh
      have len := p.length_dropLast_add_one nonempty
      refine ⟨((p.dropLast.cons bx).copy rfl pen.symm).reverse,
        ((Walk.isPath_copy _ _ _).mpr route).reverse, ?_⟩
      simp only [Walk.length_reverse, Walk.length_copy, Walk.length_cons]
      omega

private theorem commonNeighborOfLengthTwo {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (len : p.length = 2) : ∃ x, G.Adj a x ∧ G.Adj b x := by
  cases p with
  | nil => simp at len
  | @cons _ x _ ax r =>
    have one : r.length = 1 := by
      simp only [Walk.length_cons] at len
      omega
    exact ⟨x, ax, (r.adj_of_length_eq_one one).symm⟩

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (a b : {x : V // x ≠ z}),
      (G.induce {x : V | x ≠ z}).Reachable a b) →
    (∀ a b, G.Adj a b → ¬ ∃ x, G.Adj a x ∧ G.Adj b x) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (p : G.Walk a b),
      2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ a b (k : ℕ), G.Adj a b → 1 ≤ k → ∀ (p q : G.Walk a b),
      p.IsPath → q.IsPath → p.length = 2 ^ k → q.length = 2 ^ k →
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ≠ a ∧ x ≠ b) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G T : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (a b : {x : V // x ≠ z}),
      (G.induce {x : V | x ≠ z}).Reachable a b) →
    (∀ a b, T.Adj a b ↔ G.Adj a b ∧ ∃ x, G.Adj a x ∧ G.Adj b x) →
    (∃ a b, T.Adj a b) →
    (∃ a b, G.Adj a b ∧ ¬ T.Adj a b) →
    (∀ (z : V) (a b : {x : V // x ≠ z}), T.Adj z a → T.Adj z b → a ≠ b →
      (T.induce {x : V | x ≠ z}).Reachable a b → T.Adj a b) →
    (∀ a b, G.Adj a b → ¬ T.Adj a b → ∃ (k : ℕ) (p : G.Walk a b),
      2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ a b (k : ℕ), G.Adj a b → 1 ≤ k → ∀ (p q : G.Walk a b),
      p.IsPath → q.IsPath → p.length = 2 ^ k → q.length = 2 ^ k →
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ≠ a ∧ x ≠ b) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2.H1 := by
  intro h1 h2 V G _ _ degree cut cover
  classical
  by_contra absent
  have connected := reachableAfterDeleting G cut
  let T : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ ∃ x, G.Adj a x ∧ G.Adj b x
      symm := by
        try constructor
        rintro a b ⟨ab, x, ax, bx⟩
        exact ⟨ab.symm, x, bx, ax⟩
      loopless := by
        try constructor
        intro a h
        exact h.1.ne rfl }
  have layer (a b : V) : T.Adj a b ↔ G.Adj a b ∧ ∃ x, G.Adj a x ∧ G.Adj b x :=
    Iff.rfl
  have longDetour (a b : V) (ab : G.Adj a b) (outside : ¬ T.Adj a b) :
      ∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
    obtain ⟨k, w, c, hk, hc, len, edge⟩ := cover a b ab
    obtain ⟨p, hp, plen⟩ := deleteMarkedEdge c hc edge
    have power : p.length = 2 ^ k := by omega
    have hk' : 2 ≤ k := by
      by_contra h
      have e : k = 1 := by omega
      have two : p.length = 2 := by simpa [e] using power
      exact outside ((layer a b).mpr ⟨ab, commonNeighborOfLengthTwo p two⟩)
    exact ⟨k, p, hk', hp, power⟩
  have meet (a b : V) (k : ℕ) (ab : G.Adj a b) (hk : 1 ≤ k) (p q : G.Walk a b)
      (hp : p.IsPath) (hq : q.IsPath) (lp : p.length = 2 ^ k) (lq : q.length = 2 ^ k) :
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ≠ a ∧ x ≠ b := by
    by_contra h
    have overlap (x : V) (xp : x ∈ p.support) (xq : x ∈ q.support) : x = a ∨ x = b := by
      by_cases ha : x = a
      · exact Or.inl ha
      · by_cases hb : x = b
        · exact Or.inr hb
        · exact (h ⟨x, xp, xq, ha, hb⟩).elim
    have enough : 2 ≤ (2 : ℕ) ^ k := by
      have pos : ∀ n : ℕ, 0 < (2 : ℕ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          omega
      cases k with
      | zero => omega
      | succ n =>
        rw [pow_succ]
        have hn := pos n
        omega
    have distinct : a ≠ b := ab.ne
    obtain ⟨c, hc, len⟩ : ∃ c : G.Walk a a, c.IsCycle ∧
        c.length = p.length + q.length := by
      first
      | exact joinTerminalPaths p q hp hq overlap (by omega)
      | apply joinTerminalPaths <;> first | assumption | omega
    refine absent ⟨k + 1, a, c, by omega, hc, ?_⟩
    rw [len, lp, lq, pow_succ] <;> omega
  by_cases hasTriangle : ∃ a b, T.Adj a b
  · have closed (a b : V) (h : T.Adj a b) : ∃ x, T.Adj a x ∧ T.Adj b x := by
      obtain ⟨ab, x, ax, bx⟩ := (layer a b).mp h
      exact ⟨x, (layer a x).mpr ⟨ax, b, ab, bx.symm⟩,
        (layer b x).mpr ⟨bx, a, ab.symm, ax.symm⟩⟩
    have absentT : ¬ ∃ (k : ℕ) (w : V) (c : T.Walk w w),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      rintro ⟨k, w, c, hk, hc, len⟩
      let f : T →g G := ⟨id, fun h => ((layer _ _).mp h).1⟩
      refine absent ⟨k, w, c.map f, hk, ?_, ?_⟩
      · cases c with
        | nil =>
          have bad := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
          simp at bad
        | @cons _ x _ wx p =>
          obtain ⟨tailPath, lengthBound⟩ :=
            Walk.isCycle_iff_isPath_tail_and_le_length.mp hc
          rw [Walk.tail_cons] at tailPath
          have hp : p.IsPath := (Walk.isPath_copy _ _ _).mp tailPath
          have mapped : (p.map f).IsPath := hp.map (f := f) (fun _ _ h => h)
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          constructor
          · have edge := ((layer _ _).mp wx).1
            change (Walk.cons edge (p.map f)).tail.IsPath
            rw [Walk.tail_cons]
            exact (Walk.isPath_copy _ _ _).mpr mapped
          · simpa only [Walk.length_map] using lengthBound
      · simpa only [Walk.length_map] using len
    have adjacent := adjacentTriangleNeighbors T closed absentT
    have missing : ∃ a b, G.Adj a b ∧ ¬ T.Adj a b := by
      by_contra h
      have full (u v : V) (uv : G.Adj u v) : T.Adj u v := by
        by_contra e
        exact h ⟨u, v, uv, e⟩
      obtain ⟨z, a, hza⟩ := hasTriangle
      letI : Nonempty V := ⟨z⟩
      have za := ((layer z a).mp hza).1
      have cross (x : V) (zx : G.Adj z x) (xa : x ≠ a) : G.Adj a x := by
        let u : {y : V // y ≠ z} := ⟨a, za.ne.symm⟩
        let v : {y : V // y ≠ z} := ⟨x, zx.ne.symm⟩
        have uv : u ≠ v := fun e => xa (congrArg Subtype.val e).symm
        let f : (G.induce {y : V | y ≠ z}) →g (T.induce {y : V | y ≠ z}) :=
          ⟨id, fun e => full _ _ e⟩
        obtain ⟨p⟩ := connected z u v
        have linked : (T.induce {y : V | y ≠ z}).Reachable u v := ⟨p.map f⟩
        exact ((layer a x).mp (adjacent z u v hza (full z x zx) uv linked)).1
      have small : ((G.neighborFinset z).erase a).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨xa, xmem⟩ := Finset.mem_erase.mp hx
        obtain ⟨ya, ymem⟩ := Finset.mem_erase.mp hy
        have zx := (G.mem_neighborFinset ..).mp xmem
        have zy := (G.mem_neighborFinset ..).mp ymem
        exact noDyadic_commonNeighbor_unique absent za.ne zx (cross x zx xa) zy (cross y zy ya)
      have member : a ∈ G.neighborFinset z := (G.mem_neighborFinset ..).mpr za
      rw [Finset.card_erase_of_mem member, SimpleGraph.card_neighborFinset_eq_degree] at small
      have floor := degree.trans (G.minDegree_le_degree z)
      omega
    exact absent (h2 V G T degree connected layer hasTriangle missing adjacent longDetour meet)
  · have triangleFree (a b : V) (ab : G.Adj a b) :
        ¬ ∃ x, G.Adj a x ∧ G.Adj b x :=
      fun h => hasTriangle ⟨a, b, (layer a b).mpr ⟨ab, h⟩⟩
    exact absent (h1 V G degree connected triangleFree
      (fun a b ab => longDetour a b ab (fun h => hasTriangle ⟨a, b, h⟩)) meet)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2
