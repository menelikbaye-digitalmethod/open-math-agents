import OMAStatements.S_oeis_a354529

-- Problem: A354529: a(n) = M(P_3 x P_n), the disorder number of the 3 x n grid graph.
-- Upstream: statements/oeis-a354529.lean (declaration OMA.S_oeis_a354529.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- AI-assisted (Claude Code).

/-
Prior work. S. Fried, On a conjecture of McNeil, arXiv:2208.03788v4, Theorem 2(3), states the value
M(P_m x P_n) = mn(m+n)/2 - n/2 - 1 for m odd and n even (m, n >= 3), which for m = 3 is the even
case (3n^2+8n-2)/2 of this entry; the proofs of its Lemma 3 (upper bound) and Lemmas 5-8 (lower
bounds) are omitted there. For m and n both odd that paper only gives M in {r, r+1}, and for
P_2 x P_n likewise, so the odd case (the value is the lower one, r) and n = 2 (the value is 12,
not 13) are not settled there. The proof below is self-contained and covers every n >= 1.

Proof outline. Write d for the Manhattan distance on {0,1,2} x {0..n-1} (it is the graph distance
of the grid, `grid_dist`) and put  ph(i,j) = |2i - 2| + |2j + 1 - n|, twice the distance to the
centre of the grid.
1. Triangle inequality through the centre: 2 d(p,q) <= ph(p) + ph(q) (`dd_le`). Summing over the
   consecutive pairs of an ordering x_1, ..., x_N gives
     2 * length + ph(x_1) + ph(x_N) <= 2 * sum of ph over all vertices            (`key_le`),
   with equality when every consecutive pair is tight (`key_eq`).
2. The sum of ph over all vertices is S = 4n + 3 floor(n^2/2) (`sum_ph`, `U_closed`).
3. Endpoints: ph(p) + ph(q) >= 2 for p != q (`ph_ne`). For n even ph is odd; for n odd ph is even
   and vanishes only at the centre, and the two endpoints cannot both be the centre. Hence
   length <= S - 1, which is a(n) for n != 2 (`upper`, `a_eq`). For n odd this is one less than
   the bound obtained from the coordinates separately.
4. n = 2: here S - 1 = 13, and 13 is excluded by a finite check of the 720 orderings (`two_le`).
5. Lower bound for n >= 3: there is an ordering starting at a vertex (1,j) left of the centre in
   which all consecutive pairs are tight and ph(first) + ph(last) = 2 (`Q`). It is built by
   induction n -> n+2 (`Q_step`): shift the columns by one and insert the six vertices of the two
   new outer columns right after the first vertex, in the order
   (0,n+1), (2,0), (1,n+1), (0,0), (2,n+1), (1,0). Base cases n = 3, 4 are explicit.
-/

namespace OMA.P354529
open OMA.S_oeis_a354529 SimpleGraph

/-! ### Graph distance on the grid -/

lemma path_adj {n : ℕ} (u v : Fin n) :
    (pathGraph n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  simp only [pathGraph_adj]

lemma path_dist_ge {n : ℕ} : ∀ {u v : Fin n} (w : (pathGraph n).Walk u v),
    (u.val - v.val) + (v.val - u.val) ≤ w.length
  | _, _, .nil => by simp
  | _, _, .cons h w => by
      have h1 := path_dist_ge w
      rw [path_adj] at h
      simp only [Walk.length_cons]
      omega

lemma path_walk {n : ℕ} (k : ℕ) : ∀ u v : Fin n, (u.val - v.val) + (v.val - u.val) = k →
    ∃ w : (pathGraph n).Walk u v, w.length = k := by
  induction k with
  | zero =>
    intro u v h
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    by_cases huv : u.val < v.val
    · have hadj : (pathGraph n).Adj u ⟨u.val + 1, by omega⟩ := (path_adj _ _).2 (Or.inl rfl)
      obtain ⟨w, hw⟩ := ih ⟨u.val + 1, by omega⟩ v (by simp only []; omega)
      exact ⟨Walk.cons hadj w, by simp [hw]⟩
    · have hadj : (pathGraph n).Adj u ⟨u.val - 1, by omega⟩ :=
        (path_adj _ _).2 (Or.inr (by simp only []; omega))
      obtain ⟨w, hw⟩ := ih ⟨u.val - 1, by omega⟩ v (by simp only []; omega)
      exact ⟨Walk.cons hadj w, by simp [hw]⟩

lemma path_reach {n : ℕ} (u v : Fin n) : (pathGraph n).Reachable u v := by
  obtain ⟨w, _⟩ := path_walk _ u v rfl
  exact ⟨w⟩

lemma path_dist {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = (u.val - v.val) + (v.val - u.val) := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := path_walk _ u v rfl
    exact hw ▸ dist_le w
  · obtain ⟨w, hw⟩ := (path_reach u v).exists_walk_length_eq_dist
    rw [← hw]
    exact path_dist_ge w

/-- The Manhattan distance. -/
def dd {n : ℕ} (p q : Fin 3 × Fin n) : ℕ :=
  (p.1.val - q.1.val) + (q.1.val - p.1.val) + ((p.2.val - q.2.val) + (q.2.val - p.2.val))

lemma grid_dist {n : ℕ} (p q : Fin 3 × Fin n) :
    (pathGraph 3 □ pathGraph n).dist p q = dd p q := by
  show ((pathGraph 3 □ pathGraph n).edist p q).toNat = _
  rw [edist_boxProd, ENat.toNat_add (edist_ne_top_iff_reachable.2 (path_reach _ _))
    (edist_ne_top_iff_reachable.2 (path_reach _ _))]
  show (pathGraph 3).dist p.1 q.1 + (pathGraph n).dist p.2 q.2 = _
  rw [path_dist, path_dist]
  rfl

/-! ### Lists -/

/-- Length of the walk through a list, for a distance function `d`. -/
def len {α : Type} (d : α → α → ℕ) : List α → ℕ
  | a :: b :: l => d a b + len d (b :: l)
  | _ => 0

/-- Last entry of `x :: l`. -/
def lastOf {α : Type} : α → List α → α
  | x, [] => x
  | _, y :: l => lastOf y l

/-- Every consecutive pair attains `2 d(p,q) = φ p + φ q`. -/
def Tight {α : Type} (d : α → α → ℕ) (φ : α → ℕ) : List α → Prop
  | a :: b :: l => 2 * d a b = φ a + φ b ∧ Tight d φ (b :: l)
  | _ => True

lemma walkLength_eq {V : Type} (G : SimpleGraph V) : ∀ l : List V, walkLength G l = len G.dist l
  | [] => by simp [walkLength, len]
  | [_] => by simp [walkLength, len]
  | a :: b :: l => by
      have ih := walkLength_eq G (b :: l)
      simp only [walkLength, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
        len] at ih ⊢
      rw [ih]

lemma lastOf_mem {α : Type} : ∀ (l : List α) (x : α), lastOf x l ∈ x :: l
  | [], x => by simp [lastOf]
  | y :: l, x => List.mem_cons_of_mem _ (lastOf_mem l y)

lemma lastOf_map {α β : Type} (f : α → β) : ∀ (l : List α) (x : α),
    lastOf (f x) (l.map f) = f (lastOf x l)
  | [], _ => rfl
  | y :: l, _ => lastOf_map f l y

lemma tight_map {α β : Type} {d : α → α → ℕ} {φ : α → ℕ} {d' : β → β → ℕ} {φ' : β → ℕ}
    (f : α → β) (hd : ∀ p q, d' (f p) (f q) = d p q) (hφ : ∀ p, φ' (f p) = φ p) :
    ∀ l : List α, Tight d φ l → Tight d' φ' (l.map f)
  | [], _ => by simp [Tight]
  | [_], _ => by simp [Tight]
  | a :: b :: l, h => by
      simp only [Tight, List.map_cons] at h ⊢
      exact ⟨by rw [hd, hφ, hφ]; exact h.1, tight_map f hd hφ (b :: l) h.2⟩

lemma key_le {α : Type} {d : α → α → ℕ} {φ : α → ℕ} (hd : ∀ p q, 2 * d p q ≤ φ p + φ q) :
    ∀ (l : List α) (x : α),
      2 * len d (x :: l) + φ x + φ (lastOf x l) ≤ 2 * ((x :: l).map φ).sum
  | [], x => by simp [len, lastOf]; omega
  | y :: l, x => by
      have h1 := key_le hd l y
      have h2 := hd x y
      simp only [len, lastOf, List.map_cons, List.sum_cons] at h1 ⊢
      omega

lemma key_eq {α : Type} {d : α → α → ℕ} {φ : α → ℕ} :
    ∀ (l : List α) (x : α), Tight d φ (x :: l) →
      2 * len d (x :: l) + φ x + φ (lastOf x l) = 2 * ((x :: l).map φ).sum
  | [], x, _ => by simp [len, lastOf]; omega
  | y :: l, x, h => by
      simp only [Tight] at h
      have h1 := key_eq l y h.2
      have h2 := h.1
      simp only [len, lastOf, List.map_cons, List.sum_cons] at h1 ⊢
      omega

/-! ### The potential -/

/-- Twice the Manhattan distance to the centre of the grid. -/
def ph (n : ℕ) (p : Fin 3 × Fin n) : ℕ :=
  (2 * p.1.val - 2) + (2 - 2 * p.1.val) + ((2 * p.2.val + 1 - n) + (n - (2 * p.2.val + 1)))

lemma dd_le {n : ℕ} (p q : Fin 3 × Fin n) : 2 * dd p q ≤ ph n p + ph n q := by
  unfold dd ph
  omega

lemma ph_ne {n : ℕ} (p q : Fin 3 × Fin n) (h : p ≠ q) : 2 ≤ ph n p + ph n q := by
  have h' : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    exact h (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
  have h1 := p.1.isLt
  have h2 := q.1.isLt
  unfold ph
  omega

/-- The sum of `|2j + 1 - n|` over one row. -/
def U (n : ℕ) : ℕ := ∑ j : Fin n, ((2 * j.val + 1 - n) + (n - (2 * j.val + 1)))

lemma U_succ2 (n : ℕ) : U (n + 2) = U n + 2 * (n + 1) := by
  unfold U
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : ∀ i : Fin n, (2 * (i.castSucc.succ : Fin (n + 2)).val + 1 - (n + 2)) +
      (n + 2 - (2 * (i.castSucc.succ : Fin (n + 2)).val + 1)) =
      (2 * i.val + 1 - n) + (n - (2 * i.val + 1)) := by
    intro i
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [Finset.sum_congr rfl fun i _ => hmid i]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_last]
  omega

lemma U_closed : ∀ n : ℕ, 2 * U n + n % 2 = n * n
  | 0 => by simp [U]
  | 1 => by simp [U]
  | n + 2 => by
      have h := U_closed n
      have h2 : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
      rw [U_succ2]
      omega

lemma sum_ph (n : ℕ) : ∑ p : Fin 3 × Fin n, ph n p = 4 * n + 3 * U n := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [ph, U, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
  omega

lemma list_sum {n : ℕ} (l : List (Fin 3 × Fin n)) (hnd : l.Nodup) (hc : ∀ v, v ∈ l) :
    (l.map (ph n)).sum = 4 * n + 3 * U n := by
  rw [← List.sum_toFinset _ hnd, ← sum_ph]
  congr 1
  exact Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (hc v)

lemma a_eq (n : ℕ) (hn : 1 ≤ n) (h2 : n ≠ 2) : a n + 1 = 4 * n + 3 * U n := by
  have h := U_closed n
  have hsq : n ^ 2 = n * n := sq n
  by_cases h1 : n = 1
  · subst h1
    simp [a] at h ⊢
    omega
  · unfold a
    rw [if_neg h1, if_neg h2, hsq]
    split_ifs with he
    · have := Nat.even_iff.1 he
      omega
    · have := Nat.not_even_iff.1 he
      omega

/-! ### Upper bound -/

lemma upper {n : ℕ} (hn : 1 ≤ n) (l : List (Fin 3 × Fin n)) (hnd : l.Nodup) (hc : ∀ v, v ∈ l) :
    len dd l + 1 ≤ 4 * n + 3 * U n := by
  match l, hnd, hc with
  | [], _, hc => exact absurd (hc (0, ⟨0, hn⟩)) (by simp)
  | [x], _, hc =>
    have h0 := hc (0, ⟨0, hn⟩)
    have h1 := hc (1, ⟨0, hn⟩)
    simp only [List.mem_singleton] at h0 h1
    rw [← h1] at h0
    simp at h0
  | x :: y :: r, hnd, hc =>
    have h := key_le (dd_le (n := n)) (y :: r) x
    rw [list_sum _ hnd hc] at h
    have hne : lastOf x (y :: r) ≠ x := by
      intro he
      have hm : lastOf x (y :: r) ∈ y :: r := lastOf_mem r y
      rw [he] at hm
      exact (List.nodup_cons.1 hnd).1 hm
    have h3 := ph_ne _ _ hne
    omega

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
lemma two_le : ∀ p1 p2 : Fin 3 × Fin 2, p1 ≠ p2 → ∀ p3, p3 ≠ p1 → p3 ≠ p2 →
    ∀ p4, p4 ≠ p1 → p4 ≠ p2 → p4 ≠ p3 → ∀ p5, p5 ≠ p1 → p5 ≠ p2 → p5 ≠ p3 → p5 ≠ p4 →
    ∀ p6, p6 ≠ p1 → p6 ≠ p2 → p6 ≠ p3 → p6 ≠ p4 → p6 ≠ p5 →
    dd p1 p2 + (dd p2 p3 + (dd p3 p4 + (dd p4 p5 + dd p5 p6))) ≤ 12 := by
  decide

lemma upper_two (l : List (Fin 3 × Fin 2)) (hnd : l.Nodup) (hc : ∀ v, v ∈ l) :
    len dd l ≤ 12 := by
  have hlen : l.length = 6 := by
    rw [← List.toFinset_card_of_nodup hnd,
      Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (hc v)]
    rfl
  match l, hnd, hlen with
  | [p1, p2, p3, p4, p5, p6], hnd, _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩,
      h56⟩ := hnd
    simp only [len, add_zero]
    exact two_le p1 p2 h12 p3 (Ne.symm h13) (Ne.symm h23) p4 (Ne.symm h14) (Ne.symm h24)
      (Ne.symm h34) p5 (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) (Ne.symm h45) p6 (Ne.symm h16)
      (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56.1)

/-! ### Lower bound -/

/-- There is an ordering starting left of the centre in the middle row, all of whose consecutive
pairs are tight, and whose endpoints have total potential `2`. -/
def Q (n : ℕ) : Prop :=
  ∃ (j : Fin n) (v : Fin 3 × Fin n) (l : List (Fin 3 × Fin n)), 2 * j.val + 1 < n ∧
    (((1 : Fin 3), j) :: v :: l).Nodup ∧ (∀ w, w ∈ ((1 : Fin 3), j) :: v :: l) ∧
    Tight dd (ph n) (((1 : Fin 3), j) :: v :: l) ∧ ph n ((1 : Fin 3), j) + ph n (lastOf v l) = 2

lemma Q3 : Q 3 :=
  ⟨0, (0, 1), [(1, 2), (2, 0), (0, 2), (2, 1), (0, 0), (2, 2), (1, 1)], by decide, by decide,
    by decide, by simp only [Tight]; decide, by decide⟩

lemma Q4 : Q 4 :=
  ⟨1, (0, 3), [(1, 0), (2, 3), (0, 1), (2, 2), (0, 0), (1, 3), (2, 1), (0, 2), (2, 0), (1, 2)],
    by decide, by decide, by decide, by simp only [Tight]; decide, by decide⟩

/-- Shift the columns by one, into a grid with two more columns. -/
def sh {n : ℕ} (p : Fin 3 × Fin n) : Fin 3 × Fin (n + 2) := (p.1, p.2.castSucc.succ)

lemma sh_inj {n : ℕ} : Function.Injective (sh (n := n)) := by
  intro p q h
  simp only [sh, Prod.mk.injEq, Fin.succ_inj, Fin.castSucc_inj] at h
  exact Prod.ext h.1 h.2

lemma dd_sh {n : ℕ} (p q : Fin 3 × Fin n) : dd (sh p) (sh q) = dd p q := by
  simp only [dd, sh, Fin.val_succ, Fin.val_castSucc]
  omega

lemma ph_sh {n : ℕ} (p : Fin 3 × Fin n) : ph (n + 2) (sh p) = ph n p := by
  simp only [ph, sh, Fin.val_succ, Fin.val_castSucc]
  omega

lemma Q_step (n : ℕ) (h : Q n) : Q (n + 2) := by
  obtain ⟨j, v, l, hj, hnd, hc, ht, he⟩ := h
  rw [Tight] at ht
  obtain ⟨ht1, ht2⟩ := ht
  have hjlt := j.isLt
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  refine ⟨j.castSucc.succ, (0, Fin.last (n + 1)),
    (2, 0) :: (1, Fin.last (n + 1)) :: (0, 0) :: (2, Fin.last (n + 1)) :: (1, 0) ::
      (v :: l).map sh, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · refine (List.perm_middle (a := sh (1, j)) (l₁ := [(0, Fin.last (n + 1)), (2, 0),
      (1, Fin.last (n + 1)), (0, 0), (2, Fin.last (n + 1)), (1, 0)])
      (l₂ := (v :: l).map sh)).nodup_iff.1 ?_
    rw [List.nodup_append]
    refine ⟨by simp [Fin.ext_iff], hnd.map sh_inj, ?_⟩
    intro x hx y hy
    have hx' : x.2.val = 0 ∨ x.2.val = n + 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hy' : y ∈ ((1, j) :: v :: l).map sh := hy
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy'
    intro hxy
    have hw := w.2.isLt
    rw [hxy] at hx'
    simp only [sh, Fin.val_succ, Fin.val_castSucc] at hx'
    omega
  · rintro ⟨i, c⟩
    induction c using Fin.cases with
    | zero => fin_cases i <;> simp
    | succ c =>
      induction c using Fin.lastCases with
      | last => rw [Fin.succ_last]; fin_cases i <;> simp
      | cast k =>
        rcases List.mem_cons.1 (hc (i, k)) with hm | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right [(0, Fin.last (n + 1)), (2, 0),
            (1, Fin.last (n + 1)), (0, 0), (2, Fin.last (n + 1)), (1, 0)]
            (List.mem_map_of_mem (f := sh) hm))
  · simp only [Tight, List.map_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, tight_map sh dd_sh ph_sh (v :: l) ht2⟩
    all_goals
      simp only [dd, ph, sh, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_one,
        Fin.val_two, Fin.val_last] at ht1 ⊢
      omega
  · show ph (n + 2) (sh (1, j)) + ph (n + 2) (lastOf (sh v) (l.map sh)) = 2
    rw [lastOf_map, ph_sh, ph_sh]
    exact he

lemma Q_all : ∀ n : ℕ, 3 ≤ n → Q n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, _ => Q3
  | 4, _ => Q4
  | n + 5, _ => Q_step (n + 3) (Q_all (n + 3) (by omega))

lemma lower {n : ℕ} (hn : 3 ≤ n) : ∃ l : List (Fin 3 × Fin n), l.Nodup ∧ (∀ v, v ∈ l) ∧
    len dd l + 1 = 4 * n + 3 * U n := by
  obtain ⟨j, v, l, _, hnd, hc, ht, he⟩ := Q_all n hn
  refine ⟨_, hnd, hc, ?_⟩
  have h := key_eq (v :: l) (1, j) ht
  rw [list_sum _ hnd hc] at h
  simp only [lastOf] at h
  omega

end OMA.P354529

open OMA.P354529 OMA.S_oeis_a354529 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_oeis_a354529.main := by
  intro n hn
  apply IsGreatest.csSup_eq
  have hw : ∀ l : List (Fin 3 × Fin n), walkLength (pathGraph 3 □ pathGraph n) l = len dd l := by
    intro l
    rw [walkLength_eq]
    congr 1
    funext p q
    exact grid_dist p q
  constructor
  · by_cases h1 : n = 1
    · subst h1
      exact ⟨[(0, 0), (2, 0), (1, 0)], by decide, by decide, by rw [hw]; decide⟩
    by_cases h2 : n = 2
    · subst h2
      exact ⟨[(0, 0), (2, 1), (1, 0), (0, 1), (2, 0), (1, 1)], by decide, by decide,
        by rw [hw]; decide⟩
    obtain ⟨l, hnd, hc, hl⟩ := lower (n := n) (by omega)
    refine ⟨l, hnd, hc, ?_⟩
    rw [hw]
    have := a_eq n hn h2
    omega
  · rintro d ⟨l, hnd, hc, rfl⟩
    rw [hw]
    by_cases h2 : n = 2
    · subst h2
      exact upper_two l hnd hc
    · have h3 := upper hn l hnd hc
      have := a_eq n hn h2
      omega
