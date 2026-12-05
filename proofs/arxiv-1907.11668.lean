import OMAStatements.S_arxiv_1907_11668

namespace OMA.T0

open Classical

variable {n : ℕ} (D : Fin n → Fin n → Prop)

/-- number of arcs between `v` and the set `S` (both directions) -/
noncomputable def arcs (v : Fin n) (S : Finset (Fin n)) : ℕ :=
  (S.filter (fun y => D v y)).card + (S.filter (fun y => D y v)).card

lemma arcs_le (v : Fin n) (S : Finset (Fin n)) : arcs D v S ≤ 2 * S.card := by
  unfold arcs
  have h1 := Finset.card_filter_le S (fun y => D v y)
  have h2 := Finset.card_filter_le S (fun y => D y v)
  omega

lemma arcs_eq_sum (v : Fin n) (S : Finset (Fin n)) :
    arcs D v S = ∑ y ∈ S, ((if D v y then 1 else 0) + (if D y v then 1 else 0)) := by
  unfold arcs
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_add_distrib]

lemma arcs_union (v : Fin n) {S T : Finset (Fin n)} (h : Disjoint S T) :
    arcs D v (S ∪ T) = arcs D v S + arcs D v T := by
  simp_rw [arcs_eq_sum]
  exact Finset.sum_union h

lemma arcs_sum_comm (A B : Finset (Fin n)) :
    ∑ c ∈ A, arcs D c B = ∑ u ∈ B, arcs D u A := by
  simp_rw [arcs_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
  exact add_comm _ _

lemma arcs_biUnion {ι : Type} (v : Fin n) (s : Finset ι) (S : ι → Finset (Fin n))
    (h : (s : Set ι).PairwiseDisjoint S) :
    arcs D v (s.biUnion S) = ∑ i ∈ s, arcs D v (S i) := by
  simp_rw [arcs_eq_sum]
  exact Finset.sum_biUnion h

lemma arcs_erase (hirr : ∀ v, ¬ D v v) (v : Fin n) (S : Finset (Fin n)) :
    arcs D v (S.erase v) = arcs D v S := by
  simp_rw [arcs_eq_sum]
  by_cases hv : v ∈ S
  · rw [← Finset.add_sum_erase S _ hv]
    simp [hirr v]
  · rw [Finset.erase_eq_of_notMem hv]

lemma arcs_le_of_mem (hirr : ∀ v, ¬ D v v) {v : Fin n} {S : Finset (Fin n)} (hv : v ∈ S) :
    arcs D v S + 2 ≤ 2 * S.card := by
  rw [← arcs_erase D hirr]
  have h1 := arcs_le D v (S.erase v)
  rw [Finset.card_erase_of_mem hv] at h1
  have h2 : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma deg_eq (v : Fin n) : OMA.S_arxiv_1907_11668.deg D v = arcs D v Finset.univ := by
  unfold OMA.S_arxiv_1907_11668.deg arcs
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  congr 1 <;> (congr 1; ext w; simp)

/-- generalized directed cycle: a single vertex, a digon, or a directed cycle -/
def GC (c : List (Fin n)) : Prop :=
  c.Nodup ∧ ∃ a l, c = a :: l ∧ (l = [] ∨ List.IsChain D (a :: (l ++ [a])))

lemma GC_singleton (a : Fin n) : GC D [a] :=
  ⟨List.nodup_singleton a, a, [], rfl, Or.inl rfl⟩

lemma GC.length_pos {c : List (Fin n)} (h : GC D c) : 1 ≤ c.length := by
  obtain ⟨-, a, l, rfl, -⟩ := h
  simp

lemma GC.rot {l₁ l₂ : List (Fin n)} (h : GC D (l₁ ++ l₂)) : GC D (l₂ ++ l₁) := by
  rcases l₁ with _ | ⟨a, l₁⟩
  · simpa using h
  rcases l₂ with _ | ⟨b, l₂⟩
  · simpa using h
  obtain ⟨hnd, a', l', heq, hch⟩ := h
  have ha : a' = a ∧ l' = l₁ ++ b :: l₂ := by
    simp only [List.cons_append, List.cons.injEq] at heq
    exact ⟨heq.1.symm, heq.2.symm⟩
  obtain ⟨rfl, rfl⟩ := ha
  rcases hch with hch | hch
  · simp at hch
  refine ⟨List.nodup_append_comm.mp hnd, b, l₂ ++ a' :: l₁, by simp, Or.inr ?_⟩
  have h1 : List.IsChain D ((a' :: l₁) ++ b :: (l₂ ++ [a'])) := by simpa using hch
  rw [List.isChain_split] at h1
  have h2 : List.IsChain D ((b :: l₂) ++ a' :: (l₁ ++ [b])) := by
    rw [List.isChain_split]
    exact ⟨by simpa using h1.2, by simpa using h1.1⟩
  simpa using h2

lemma GC.repl {u x b : Fin n} {t : List (Fin n)} (h : GC D (u :: b :: t)) (hx : x ∉ u :: b :: t)
    (h1 : D ((b :: t).getLast (List.cons_ne_nil b t)) x) (h2 : D x b) : GC D (x :: b :: t) := by
  obtain ⟨hnd, a, l, heq, hch⟩ := h
  obtain ⟨rfl, rfl⟩ : u = a ∧ b :: t = l := by
    simp only [List.cons.injEq] at heq
    exact ⟨heq.1, by simpa using heq.2⟩
  rcases hch with hch | hch
  · simp at hch
  refine ⟨?_, x, b :: t, rfl, Or.inr ?_⟩
  · rw [List.nodup_cons] at hnd ⊢
    exact ⟨fun h => hx (List.mem_cons_of_mem _ h), hnd.2⟩
  · have h4 : List.IsChain D ((b :: t) ++ [u]) := by
      have h5 := hch
      simp only [List.cons_append, List.isChain_cons_cons] at h5
      simpa using h5.2
    have h5 : List.IsChain D (b :: t) := (List.isChain_append.mp h4).1
    have h6 : List.IsChain D ((b :: t) ++ [x]) := by
      refine List.isChain_append.mpr ⟨h5, List.isChain_singleton x, ?_⟩
      intro z hz y hy
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b t), Option.mem_def,
        Option.some.injEq] at hz
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hz, ← hy]
      exact h1
    simp only [List.cons_append, List.isChain_cons_cons]
    exact ⟨h2, by simpa using h6⟩

lemma GC.toCycle {c : List (Fin n)} (h : GC D c) (h2 : 2 ≤ c.length) :
    OMA.S_arxiv_1907_11668.IsDirectedCycle D c := by
  obtain ⟨hnd, a, l, rfl, hch⟩ := h
  rcases hch with rfl | hch
  · simp at h2
  have h4 : List.IsChain D ((a :: l) ++ [a]) := by simpa using hch
  rw [List.isChain_append] at h4
  refine ⟨hnd, h2, h4.1, ?_⟩
  intro z hz y hy
  rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  exact h4.2.2 z hz a (by simp)

lemma repl_aux {u x : Fin n} {t : List (Fin n)} (hG : GC D (u :: t)) (hx : x ∉ u :: t)
    (hm : u ∈ u :: t)
    (h : 2 ≤ (u :: t).length → D ((u :: t).prev u hm) x ∧ D x ((u :: t).next u hm)) :
    GC D (x :: t) := by
  rcases t with _ | ⟨b, t⟩
  · exact GC_singleton D x
  · have h' := h (by simp)
    rw [List.prev_cons_cons_eq, List.next_cons_cons_eq] at h'
    exact GC.repl D hG hx h'.1 h'.2

/-- total cyclic successor / predecessor on a list -/
noncomputable def nx (c : List (Fin n)) (v : Fin n) : Fin n :=
  if h : v ∈ c then c.next v h else v

noncomputable def pv (c : List (Fin n)) (v : Fin n) : Fin n :=
  if h : v ∈ c then c.prev v h else v

lemma nx_eq {c : List (Fin n)} {v : Fin n} (h : v ∈ c) : nx c v = c.next v h := by
  simp only [nx, dif_pos h]

lemma pv_eq {c : List (Fin n)} {v : Fin n} (h : v ∈ c) : pv c v = c.prev v h := by
  simp only [pv, dif_pos h]

lemma nx_mem {c : List (Fin n)} {v : Fin n} (h : v ∈ c) : nx c v ∈ c := by
  rw [nx_eq h]
  exact List.next_mem c v h

lemma pv_mem {c : List (Fin n)} {v : Fin n} (h : v ∈ c) : pv c v ∈ c := by
  rw [pv_eq h]
  exact List.prev_mem c v h

lemma pv_nx {c : List (Fin n)} (hnd : c.Nodup) {v : Fin n} (h : v ∈ c) : pv c (nx c v) = v := by
  rw [pv_eq (nx_mem h)]
  simp only [nx_eq h]
  exact List.prev_next c hnd v h

lemma nx_pv {c : List (Fin n)} (hnd : c.Nodup) {v : Fin n} (h : v ∈ c) : nx c (pv c v) = v := by
  rw [nx_eq (pv_mem h)]
  simp only [pv_eq h]
  exact List.next_prev c hnd v h

lemma card_pv_filter {c : List (Fin n)} (hnd : c.Nodup) (P : Fin n → Prop) :
    (c.toFinset.filter (fun u => P (pv c u))).card = (c.toFinset.filter (fun y => P y)).card := by
  apply Finset.card_nbij' (pv c) (nx c)
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hu ⊢
    exact ⟨pv_mem hu.1, hu.2⟩
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hy ⊢
    refine ⟨nx_mem hy.1, ?_⟩
    rw [pv_nx hnd hy.1]
    exact hy.2
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hu
    exact nx_pv hnd hu.1
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hy
    exact pv_nx hnd hy.1

lemma card_nx_filter {c : List (Fin n)} (hnd : c.Nodup) (P : Fin n → Prop) :
    (c.toFinset.filter (fun u => P (nx c u))).card = (c.toFinset.filter (fun y => P y)).card := by
  apply Finset.card_nbij' (nx c) (pv c)
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hu ⊢
    exact ⟨nx_mem hu.1, hu.2⟩
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hy ⊢
    refine ⟨pv_mem hy.1, ?_⟩
    rw [nx_pv hnd hy.1]
    exact hy.2
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hu
    exact pv_nx hnd hu.1
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hy
    exact nx_pv hnd hy.1

/-- inclusion-exclusion inside `S` -/
lemma card_filter_and (S : Finset (Fin n)) (P Q : Fin n → Prop) :
    (S.filter P).card + (S.filter Q).card ≤ (S.filter (fun u => P u ∧ Q u)).card + S.card := by
  have h1 := Finset.card_union_add_card_inter (S.filter P) (S.filter Q)
  have h2 : ((S.filter P) ∪ (S.filter Q)).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h3 : (S.filter P) ∩ (S.filter Q) = S.filter (fun u => P u ∧ Q u) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [h3] at h1
  omega

/-- the vertices of a cycle that `x` can replace are at least `arcs - length` many -/
lemma count_repl {c : List (Fin n)} (hnd : c.Nodup) (x : Fin n) :
    arcs D x c.toFinset ≤
      (c.toFinset.filter (fun u => D (pv c u) x ∧ D x (nx c u))).card + c.length := by
  have h1 := card_pv_filter hnd (fun y => D y x)
  have h2 := card_nx_filter hnd (fun y => D x y)
  have h3 := card_filter_and c.toFinset (fun u => D (pv c u) x) (fun u => D x (nx c u))
  have h4 : c.toFinset.card = c.length := List.toFinset_card_of_nodup hnd
  unfold arcs
  omega

/-- pigeonhole: more than `length` arcs gives an insertion position -/
lemma exists_insert_pos {c : List (Fin n)} (hnd : c.Nodup) (y : Fin n)
    (h : c.length < arcs D y c.toFinset) : ∃ u, u ∈ c ∧ D u y ∧ D y (nx c u) := by
  have h2 := card_nx_filter hnd (fun z => D y z)
  have h3 := card_filter_and c.toFinset (fun u => D u y) (fun u => D y (nx c u))
  have h4 : c.toFinset.card = c.length := List.toFinset_card_of_nodup hnd
  unfold arcs at h
  have h5 : 0 < (c.toFinset.filter (fun u => D u y ∧ D y (nx c u))).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp h5
  rw [Finset.mem_filter, List.mem_toFinset] at hu
  exact ⟨u, hu.1, hu.2.1, hu.2.2⟩

/-- disjointness is preserved when one cycle is replaced by a list avoiding the others -/
lemma update_disj {k : ℕ} (cyc : Fin k → List (Fin n)) (b : Fin k) (c' : List (Fin n))
    (hdisj : ∀ i j, i ≠ j → ∀ v, v ∈ cyc i → v ∉ cyc j)
    (h : ∀ v, v ∈ c' → ∀ j, j ≠ b → v ∉ cyc j) :
    ∀ i j, i ≠ j → ∀ v, v ∈ Function.update cyc b c' i → v ∉ Function.update cyc b c' j := by
  intro i j hij v hvi hvj
  by_cases hi : i = b
  · subst hi
    have hj : j ≠ i := fun e => hij e.symm
    rw [Function.update_self] at hvi
    rw [Function.update_of_ne hj] at hvj
    exact h v hvi j hj hvj
  · rw [Function.update_of_ne hi] at hvi
    by_cases hj : j = b
    · subst hj
      rw [Function.update_self] at hvj
      exact h v hvj i hi hvi
    · rw [Function.update_of_ne hj] at hvj
      exact hdisj i j hij v hvi hvj

-- rotations, peeling, surgery

lemma rot_split {l l' : List (Fin n)} (h : l ~r l') : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l' = l₂ ++ l₁ := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨l.take (k % l.length), l.drop (k % l.length), (List.take_append_drop _ _).symm,
    List.rotate_eq_drop_append_take_mod⟩

lemma GC.of_rot {c c' : List (Fin n)} (h : GC D c) (hr : c ~r c') : GC D c' := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := rot_split hr
  exact GC.rot D h

lemma nx_rot {c : List (Fin n)} (hnd : c.Nodup) {a b : Fin n} {q : List (Fin n)}
    (h : c ~r (a :: b :: q)) : nx c a = b := by
  have ha : a ∈ c := h.mem_iff.mpr List.mem_cons_self
  rw [nx_eq ha, List.isRotated_next_eq h hnd ha, List.next_cons_cons_eq]

lemma nx_single {c : List (Fin n)} {a : Fin n} (h : c ~r [a]) : nx c a = a := by
  have hc : c = [a] := List.perm_singleton.mp h.perm
  subst hc
  simp [nx]

lemma peel1 {c : List (Fin n)} {a : Fin n} (ha : a ∈ c) : ∃ t, c ~r (a :: t) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  exact ⟨l₂ ++ l₁, by simpa using List.isRotated_append (l := l₁) (l' := a :: l₂)⟩

lemma head_nx {c : List (Fin n)} (hnd : c.Nodup) {a : Fin n} {t : List (Fin n)}
    (h : c ~r (a :: t)) : (t ++ [a]).head? = some (nx c a) := by
  rcases t with _ | ⟨b, t⟩
  · simp [nx_single h]
  · simp [nx_rot hnd h]

lemma head_nx' {c : List (Fin n)} (hnd : c.Nodup) {a b : Fin n} {p r : List (Fin n)}
    (h : c ~r (a :: (p ++ b :: r))) : (r ++ [a]).head? = some (nx c b) := by
  have h2 : (a :: (p ++ b :: r)) ~r (b :: (r ++ a :: p)) := by
    simpa using List.isRotated_append (l := a :: p) (l' := b :: r)
  have h3 := head_nx hnd (h.trans h2)
  rcases r with _ | ⟨r0, r⟩
  · simpa using h3
  · simpa using h3

lemma peel2 {c : List (Fin n)} (hnd : c.Nodup) {a : Fin n} (ha : a ∈ c) (hL : 2 ≤ c.length) :
    ∃ r, c ~r (a :: nx c a :: r) ∧ (r ++ [a]).head? = some (nx c (nx c a)) := by
  obtain ⟨t, ht⟩ := peel1 ha
  have hlen := ht.perm.length_eq
  rcases t with _ | ⟨b, r⟩
  · simp at hlen
    omega
  · have hb : nx c a = b := nx_rot hnd ht
    rw [hb]
    exact ⟨r, ht, head_nx' hnd (p := []) ht⟩

lemma peel3 {c : List (Fin n)} (hnd : c.Nodup) {a : Fin n} (ha : a ∈ c) (hL : 3 ≤ c.length) :
    ∃ r, c ~r (a :: nx c a :: nx c (nx c a) :: r) ∧
      (r ++ [a]).head? = some (nx c (nx c (nx c a))) := by
  obtain ⟨t, ht, hh⟩ := peel2 hnd ha (by omega)
  have hlen := ht.perm.length_eq
  rcases t with _ | ⟨b, r⟩
  · simp at hlen
    omega
  · have hb : nx c (nx c a) = b := by
      have h1 : ((b :: r) ++ [a]).head? = some b := by simp
      rw [hh] at h1
      exact Option.some.inj h1
    rw [hb]
    exact ⟨r, ht, head_nx' hnd (p := [nx c a]) ht⟩

lemma peel4 {c : List (Fin n)} (hnd : c.Nodup) {a : Fin n} (ha : a ∈ c) (hL : 4 ≤ c.length) :
    ∃ r, c ~r (a :: nx c a :: nx c (nx c a) :: nx c (nx c (nx c a)) :: r) ∧
      (r ++ [a]).head? = some (nx c (nx c (nx c (nx c a)))) := by
  obtain ⟨t, ht, hh⟩ := peel3 hnd ha (by omega)
  have hlen := ht.perm.length_eq
  rcases t with _ | ⟨b, r⟩
  · simp at hlen
    omega
  · have hb : nx c (nx c (nx c a)) = b := by
      have h1 : ((b :: r) ++ [a]).head? = some b := by simp
      rw [hh] at h1
      exact Option.some.inj h1
    rw [hb]
    exact ⟨r, ht, head_nx' hnd (p := [nx c a, nx c (nx c a)]) ht⟩

/-- replace the window `w` after `a` by the list `m` -/
lemma surgery {c : List (Fin n)} (hG : GC D c) {a : Fin n} {w r m : List (Fin n)}
    (hrot : c ~r (a :: (w ++ r))) (hnd : (a :: (m ++ r)).Nodup)
    (hch : ∀ h ∈ (r ++ [a]).head?, List.IsChain D (a :: (m ++ [h]))) :
    GC D (a :: (m ++ r)) := by
  have hG' := GC.of_rot D hG hrot
  obtain ⟨-, a', l', heq, hl⟩ := hG'
  obtain ⟨rfl, rfl⟩ : a = a' ∧ w ++ r = l' := by simpa using heq
  have hr : List.IsChain D (r ++ [a]) := by
    rcases hl with hl | hl
    · have hr0 : r = [] := (List.append_eq_nil_iff.mp hl).2
      subst hr0
      simp
    · have h1 : List.IsChain D ((a :: w) ++ (r ++ [a])) := by simpa using hl
      exact (List.isChain_append.mp h1).2.1
  refine ⟨hnd, a, m ++ r, rfl, Or.inr ?_⟩
  obtain ⟨h0, hh0⟩ : ∃ h0, (r ++ [a]).head? = some h0 := by
    rcases r with _ | ⟨r0, r⟩ <;> simp
  have hc := hch h0 hh0
  have h1 : List.IsChain D ((a :: m) ++ [h0]) := by simpa using hc
  rw [List.isChain_append] at h1
  have h2 : List.IsChain D ((a :: m) ++ (r ++ [a])) := by
    rw [List.isChain_append]
    refine ⟨h1.1, hr, ?_⟩
    intro z hz y hy
    rw [hh0, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact h1.2.2 z hz _ (by simp)
  simpa using h2

lemma GC.arc {c : List (Fin n)} (hG : GC D c) (h2 : 2 ≤ c.length) {v : Fin n} (hv : v ∈ c) :
    D v (nx c v) := by
  obtain ⟨t, ht⟩ := peel1 hv
  have hG' := GC.of_rot D hG ht
  have hlen := ht.perm.length_eq
  rcases t with _ | ⟨b, t⟩
  · simp at hlen
    omega
  · rw [nx_rot hG.1 ht]
    obtain ⟨-, a', l', heq, hl⟩ := hG'
    obtain ⟨rfl, rfl⟩ : v = a' ∧ b :: t = l' := by simpa using heq
    rcases hl with hl | hl
    · simp at hl
    · simp only [List.cons_append, List.isChain_cons_cons] at hl
      exact hl.1

lemma GC.arc_pv {c : List (Fin n)} (hG : GC D c) (h2 : 2 ≤ c.length) {v : Fin n} (hv : v ∈ c) :
    D (pv c v) v := by
  have h := GC.arc D hG h2 (pv_mem hv)
  rwa [nx_pv hG.1 hv] at h

-- the vertices of `W` on a cycle

variable (W : Finset (Fin n))

noncomputable def skel (l : List (Fin n)) : List (Fin n) := l.filter (fun v => v ∈ W)

noncomputable def wc (l : List (Fin n)) : ℕ := (skel W l).length

lemma skel_append (l₁ l₂ : List (Fin n)) : skel W (l₁ ++ l₂) = skel W l₁ ++ skel W l₂ := by
  simp [skel]

lemma skel_cons_mem {a : Fin n} (h : a ∈ W) (l : List (Fin n)) : skel W (a :: l) = a :: skel W l := by
  simp [skel, h]

lemma skel_cons_not {a : Fin n} (h : a ∉ W) (l : List (Fin n)) : skel W (a :: l) = skel W l := by
  simp [skel, h]

lemma skel_eq_nil {w : List (Fin n)} (h : ∀ u ∈ w, u ∉ W) : skel W w = [] := by
  simp only [skel, List.filter_eq_nil_iff]
  intro u hu
  simpa using h u hu

lemma mem_skel {l : List (Fin n)} {v : Fin n} : v ∈ skel W l ↔ v ∈ l ∧ v ∈ W := by
  simp [skel]

lemma skel_nodup {l : List (Fin n)} (h : l.Nodup) : (skel W l).Nodup := h.filter _

lemma skel_rot {l l' : List (Fin n)} (h : l ~r l') : skel W l ~r skel W l' := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := rot_split h
  rw [skel_append, skel_append]
  exact List.isRotated_append

lemma wc_rot {l l' : List (Fin n)} (h : l ~r l') : wc W l = wc W l' :=
  (skel_rot W h).perm.length_eq

lemma wc_nil : wc W [] = 0 := by simp [wc, skel]

lemma wc_append (l₁ l₂ : List (Fin n)) : wc W (l₁ ++ l₂) = wc W l₁ + wc W l₂ := by
  simp [wc, skel_append]

lemma wc_cons_mem {a : Fin n} (h : a ∈ W) (l : List (Fin n)) : wc W (a :: l) = wc W l + 1 := by
  simp [wc, skel_cons_mem W h]

lemma wc_cons_not {a : Fin n} (h : a ∉ W) (l : List (Fin n)) : wc W (a :: l) = wc W l := by
  simp [wc, skel_cons_not W h]

lemma wc_eq_zero {w : List (Fin n)} (h : ∀ u ∈ w, u ∉ W) : wc W w = 0 := by
  simp [wc, skel_eq_nil W h]

lemma wc_eq_card {l : List (Fin n)} (hnd : l.Nodup) : (l.toFinset ∩ W).card = wc W l := by
  unfold wc
  rw [← List.toFinset_card_of_nodup (skel_nodup W hnd)]
  congr 1
  ext v
  simp [mem_skel]

lemma wc_le_length (l : List (Fin n)) : wc W l ≤ l.length := by
  unfold wc skel
  exact List.length_filter_le _ _

lemma split_nonW (t : List (Fin n)) :
    ∃ w r, t = w ++ r ∧ (∀ u ∈ w, u ∉ W) ∧ (∀ h ∈ r.head?, h ∈ W) := by
  induction t with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons t0 t ih =>
    by_cases h0 : t0 ∈ W
    · exact ⟨[], t0 :: t, rfl, by simp, by simpa using h0⟩
    · obtain ⟨w, r, rfl, hw, hr⟩ := ih
      refine ⟨t0 :: w, r, rfl, ?_, hr⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h0
      · exact hw u hu

lemma sigma_read {c : List (Fin n)} (hnd : c.Nodup) {v : Fin n} {w r : List (Fin n)}
    (hrot : c ~r (v :: (w ++ r))) (hv : v ∈ W) (hw : ∀ u ∈ w, u ∉ W)
    (hr : ∀ h ∈ r.head?, h ∈ W) :
    (r ++ [v]).head? = some (nx (skel W c) v) := by
  have h1 : skel W c ~r (v :: skel W r) := by
    have h := skel_rot W hrot
    rwa [skel_cons_mem W hv, skel_append, skel_eq_nil W hw, List.nil_append] at h
  have h2 := head_nx (skel_nodup W hnd) h1
  rcases r with _ | ⟨r0, r⟩
  · simpa [skel] using h2
  · have hr0 : r0 ∈ W := hr r0 (by simp)
    rw [skel_cons_mem W hr0] at h2
    simpa using h2

/-- the link of the cycle leaving the `W`-vertex `v` -/
lemma link_decomp {c : List (Fin n)} (hnd : c.Nodup) {v : Fin n} (hv : v ∈ c) (hvW : v ∈ W) :
    ∃ w r, c ~r (v :: (w ++ r)) ∧ (∀ u ∈ w, u ∉ W) ∧ (∀ h ∈ r.head?, h ∈ W) ∧
      (r ++ [v]).head? = some (nx (skel W c) v) ∧ (nx c v ∉ W → nx c v ∈ w) := by
  obtain ⟨t, ht⟩ := peel1 hv
  obtain ⟨w, r, rfl, hw, hr⟩ := split_nonW W t
  refine ⟨w, r, ht, hw, hr, sigma_read W hnd ht hvW hw hr, ?_⟩
  intro hu
  have h1 := head_nx hnd ht
  rcases w with _ | ⟨w0, w⟩
  · exfalso
    rcases r with _ | ⟨r0, r⟩
    · simp at h1
      exact hu (h1 ▸ hvW)
    · simp at h1
      exact hu (h1 ▸ hr r0 (by simp))
  · simp at h1
    simp [h1]

-- systems of cycles

def Sys0 {k : ℕ} (cyc : Fin k → List (Fin n)) : Prop :=
  (∀ i, GC D (cyc i)) ∧ ∀ i j, i ≠ j → ∀ v, v ∈ cyc i → v ∉ cyc j

lemma Sys0.upd1 {k : ℕ} {cyc : Fin k → List (Fin n)} (hs : Sys0 D cyc) (j : Fin k)
    {c' : List (Fin n)} (hG : GC D c') (hmem : ∀ v ∈ c', v ∈ cyc j ∨ ∀ i, v ∉ cyc i) :
    Sys0 D (Function.update cyc j c') := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · rw [hi, Function.update_self]
      exact hG
    · rw [Function.update_of_ne hi]
      exact hs.1 i
  · apply update_disj cyc j c' hs.2
    intro v hv i hi
    rcases hmem v hv with h | h
    · exact hs.2 j i (fun e => hi e.symm) v h
    · exact h i

lemma Sys0.upd2 {k : ℕ} {cyc : Fin k → List (Fin n)} (hs : Sys0 D cyc) {i j : Fin k} (hij : i ≠ j)
    {ci' cj' : List (Fin n)} (hGi : GC D ci') (hGj : GC D cj')
    (hmi : ∀ v ∈ ci', v ∈ cyc i ∨ v ∈ cyc j ∨ ∀ l, v ∉ cyc l)
    (hmj : ∀ v ∈ cj', v ∈ cyc i ∨ v ∈ cyc j ∨ ∀ l, v ∉ cyc l)
    (hd : ∀ v ∈ ci', v ∉ cj') :
    Sys0 D (Function.update (Function.update cyc i ci') j cj') := by
  have key : ∀ l, l ≠ i → l ≠ j → ∀ v, (v ∈ cyc i ∨ v ∈ cyc j ∨ ∀ l, v ∉ cyc l) → v ∉ cyc l := by
    intro l hli hlj v hv hvl
    rcases hv with h | h | h
    · exact hs.2 i l (fun e => hli e.symm) v h hvl
    · exact hs.2 j l (fun e => hlj e.symm) v h hvl
    · exact h l hvl
  have val : ∀ l, Function.update (Function.update cyc i ci') j cj' l =
      if l = j then cj' else if l = i then ci' else cyc l := by
    intro l
    by_cases hlj : l = j
    · rw [hlj, Function.update_self]
      simp
    · rw [Function.update_of_ne hlj]
      by_cases hli : l = i
      · rw [hli, Function.update_self]
        simp [hij]
      · rw [Function.update_of_ne hli]
        simp [hlj, hli]
  refine ⟨?_, ?_⟩
  · intro l
    rw [val l]
    split_ifs
    · exact hGj
    · exact hGi
    · exact hs.1 l
  · intro l l' hll v hv hv'
    rw [val l] at hv
    rw [val l'] at hv'
    by_cases h1 : l = j
    · rw [if_pos h1] at hv
      have h1' : l' ≠ j := fun e => hll (h1.trans e.symm)
      rw [if_neg h1'] at hv'
      by_cases h2 : l' = i
      · rw [if_pos h2] at hv'
        exact hd v hv' hv
      · rw [if_neg h2] at hv'
        exact key l' h2 h1' v (hmj v hv) hv'
    · rw [if_neg h1] at hv
      by_cases h2 : l = i
      · rw [if_pos h2] at hv
        by_cases h3 : l' = j
        · rw [if_pos h3] at hv'
          exact hd v hv hv'
        · rw [if_neg h3] at hv'
          have h4 : l' ≠ i := fun e => hll (h2.trans e.symm)
          rw [if_neg h4] at hv'
          exact key l' h4 h3 v (hmi v hv) hv'
      · rw [if_neg h2] at hv
        by_cases h3 : l' = j
        · rw [if_pos h3] at hv'
          exact key l h2 h1 v (hmj v hv') hv
        · rw [if_neg h3] at hv'
          by_cases h4 : l' = i
          · rw [if_pos h4] at hv'
            exact key l h2 h1 v (hmi v hv') hv
          · rw [if_neg h4] at hv'
            exact hs.2 l l' hll v hv hv'

lemma sum_len_update {k : ℕ} (cyc : Fin k → List (Fin n)) (j : Fin k) (c' : List (Fin n)) :
    ∑ l, (Function.update cyc j c' l).length + (cyc j).length =
      ∑ l, (cyc l).length + c'.length := by
  have h1 : ∑ l, (Function.update cyc j c' l).length =
      c'.length + ∑ l ∈ Finset.univ.erase j, (cyc l).length := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have h2 : ∑ l, (cyc l).length = (cyc j).length + ∑ l ∈ Finset.univ.erase j, (cyc l).length :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  omega

lemma sum_nx {c : List (Fin n)} (hnd : c.Nodup) (f : Fin n → ℕ) :
    ∑ v ∈ c.toFinset, f (nx c v) = ∑ v ∈ c.toFinset, f v := by
  apply Finset.sum_nbij' (nx c) (pv c)
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact nx_mem hu
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact pv_mem hu
  · intro u hu
    rw [List.mem_toFinset] at hu
    exact pv_nx hnd hu
  · intro u hu
    rw [List.mem_toFinset] at hu
    exact nx_pv hnd hu
  · intro u _
    rfl

lemma sum_pv {c : List (Fin n)} (hnd : c.Nodup) (f : Fin n → ℕ) :
    ∑ v ∈ c.toFinset, f (pv c v) = ∑ v ∈ c.toFinset, f v := by
  apply Finset.sum_nbij' (pv c) (nx c)
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact pv_mem hu
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact nx_mem hu
  · intro u hu
    rw [List.mem_toFinset] at hu
    exact nx_pv hnd hu
  · intro u hu
    rw [List.mem_toFinset] at hu
    exact pv_nx hnd hu
  · intro u _
    rfl

-- small facts about `nx`

lemma nx_ne {c : List (Fin n)} (hnd : c.Nodup) (h2 : 2 ≤ c.length) {v : Fin n} (hv : v ∈ c) :
    nx c v ≠ v := by
  obtain ⟨r, hr, -⟩ := peel2 hnd hv h2
  have h := (hr.perm.nodup_iff).mp hnd
  intro e
  rw [e] at h
  simp at h

lemma nx3_of_len3 {c : List (Fin n)} (hnd : c.Nodup) (h3 : c.length = 3) {v : Fin n} (hv : v ∈ c) :
    nx c (nx c (nx c v)) = v := by
  obtain ⟨r, hr, hh⟩ := peel3 hnd hv (by omega)
  have hlen := hr.perm.length_eq
  rcases r with _ | ⟨r0, r⟩
  · simp at hh
    exact hh.symm
  · simp at hlen
    omega

lemma adj_nx (hind : ∀ a b, D a b → a ∈ W ∨ b ∈ W) {c : List (Fin n)} (hG : GC D c)
    (h2 : 2 ≤ c.length) {v : Fin n} (hv : v ∈ c) (hvW : v ∉ W) : nx c v ∈ W :=
  (hind _ _ (GC.arc D hG h2 hv)).resolve_left hvW

lemma adj_pv (hind : ∀ a b, D a b → a ∈ W ∨ b ∈ W) {c : List (Fin n)} (hG : GC D c)
    (h2 : 2 ≤ c.length) {v : Fin n} (hv : v ∈ c) (hvW : v ∉ W) : pv c v ∈ W :=
  (hind _ _ (GC.arc_pv D hG h2 hv)).resolve_right hvW

lemma wc_cons (a : Fin n) (l : List (Fin n)) : wc W (a :: l) = wc W [a] + wc W l := by
  have h := wc_append W [a] l
  simpa using h

lemma wc_single_mem {a : Fin n} (h : a ∈ W) : wc W [a] = 1 := by
  rw [wc_cons_mem W h, wc_nil]

lemma wc_single_not {a : Fin n} (h : a ∉ W) : wc W [a] = 0 := by
  rw [wc_cons_not W h, wc_nil]

/-- `x` can replace `v` on its cycle -/
def Rp (c : List (Fin n)) (x v : Fin n) : Prop := D (pv c v) x ∧ D x (nx c v)

/-- the counting on one finished cycle -/
lemma cycle_count {c : List (Fin n)} (hnd : c.Nodup) (S : Finset (Fin n)) (x : Fin n)
    (dm dp : Fin n → ℕ)
    (hd : ∀ v, arcs D v S + dm v + dp v = 2 * S.card)
    (hadj : ∀ v ∈ c, v ∉ W → nx c v ∈ W)
    (h2 : ∀ v ∈ c, v ∈ W → Rp D c x v → S.card ≤ dm v + dp v)
    (hRa : ∀ v ∈ c, v ∉ W → Rp D c x v → ¬ D (pv c (pv c v)) x)
    (hRb : ∀ v ∈ c, v ∉ W → Rp D c x v → ¬ D x (nx c (nx c v)))
    (hR2 : ∀ v ∈ c, v ∉ W → Rp D c x v → nx c (nx c v) ∉ W → Rp D c x (nx c (nx c v)) → False)
    (hSW : ∀ v ∈ c, v ∉ W → Rp D c x v →
      S.card ≤ dp (pv c (pv c v)) + dm (pv c v) + dp (pv c v) + dm (nx c v))
    (hDS : ∀ v ∈ c, v ∉ W → Rp D c x v → pv c (pv c v) ∈ W → Rp D c x (pv c (pv c v)) →
      S.card ≤ dm (pv c v) + dp (pv c v)) :
    S.card * arcs D x c.toFinset + ∑ v ∈ c.toFinset, arcs D v S ≤ 3 * S.card * c.length := by
  obtain ⟨G1, hG1⟩ : ∃ G1 : Fin n → ℕ, ∀ u, G1 u =
      if (nx c (nx c u) ∉ W ∧ Rp D c x (nx c (nx c u))) ∧ ¬ Rp D c x u then dp u else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : Fin n → ℕ, ∀ u, G2 u =
      if (nx c u ∉ W ∧ Rp D c x (nx c u)) then dm u + dp u else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3 : Fin n → ℕ, ∀ u, G3 u =
      if (pv c u ∉ W ∧ Rp D c x (pv c u)) ∧ ¬ Rp D c x (pv c (pv c (pv c u))) then dm u else 0 :=
    ⟨_, fun _ => rfl⟩
  have hA : ∀ v ∈ c.toFinset, (if (v ∉ W ∧ Rp D c x v) then S.card else 0) ≤
      G1 (pv c (pv c v)) + G2 (pv c v) + G3 (nx c v) := by
    intro v hv
    rw [List.mem_toFinset] at hv
    by_cases hP : v ∉ W ∧ Rp D c x v
    · rw [if_pos hP]
      have hm1 : pv c v ∈ c := pv_mem hv
      have e1 : nx c (pv c v) = v := nx_pv hnd hv
      have e2 : nx c (nx c (pv c (pv c v))) = v := by rw [nx_pv hnd hm1, e1]
      have e3 : pv c (nx c v) = v := pv_nx hnd hv
      have g2 : G2 (pv c v) = dm (pv c v) + dp (pv c v) := by
        rw [hG2, e1, if_pos hP]
      by_cases hq : Rp D c x (pv c (pv c v))
      · have hW2 : pv c (pv c v) ∈ W := by
          by_contra hn
          have hm2 : pv c (pv c v) ∈ c := pv_mem hm1
          exact hR2 _ hm2 hn hq (by rw [e2]; exact hP.1) (by rw [e2]; exact hP.2)
        have h5 := hDS v hv hP.1 hP.2 hW2 hq
        rw [g2]
        omega
      · have g1 : G1 (pv c (pv c v)) = dp (pv c (pv c v)) := by
          rw [hG1, e2, if_pos ⟨hP, hq⟩]
        have g3 : G3 (nx c v) = dm (nx c v) := by
          rw [hG3, e3, if_pos ⟨hP, hq⟩]
        have h5 := hSW v hv hP.1 hP.2
        rw [g1, g2, g3]
        omega
    · rw [if_neg hP]
      exact Nat.zero_le _
  have hC : ∀ u ∈ c.toFinset,
      G1 u + G2 u + G3 u + (if (u ∈ W ∧ Rp D c x u) then S.card else 0) ≤ dm u + dp u := by
    intro u hu
    rw [List.mem_toFinset] at hu
    have hG1le : G1 u ≤ dp u := by
      rw [hG1]
      split_ifs <;> omega
    have hG3le : G3 u ≤ dm u := by
      rw [hG3]
      split_ifs <;> omega
    have hm1 : pv c u ∈ c := pv_mem hu
    have hn1 : nx c u ∈ c := nx_mem hu
    have e1 : nx c (pv c u) = u := nx_pv hnd hu
    have e3 : pv c (nx c u) = u := pv_nx hnd hu
    by_cases hPn : nx c u ∉ W ∧ Rp D c x (nx c u)
    · have hnRp : ¬ Rp D c x u := by
        intro h
        have h5 := hRa _ hn1 hPn.1 hPn.2
        rw [e3] at h5
        exact h5 h.1
      have g1 : G1 u = 0 := by
        rw [hG1, if_neg]
        intro h
        exact h.1.1 (hadj _ hn1 hPn.1)
      have g3 : G3 u = 0 := by
        rw [hG3, if_neg]
        intro h
        refine hR2 _ hm1 h.1.1 h.1.2 ?_ ?_
        · rw [e1]
          exact hPn.1
        · rw [e1]
          exact hPn.2
      have g2 : G2 u = dm u + dp u := by rw [hG2, if_pos hPn]
      have g4 : ¬ (u ∈ W ∧ Rp D c x u) := fun h => hnRp h.2
      rw [g1, g2, g3, if_neg g4]
      omega
    · have g2 : G2 u = 0 := by rw [hG2, if_neg hPn]
      by_cases hRW : u ∈ W ∧ Rp D c x u
      · have g1 : G1 u = 0 := by
          rw [hG1, if_neg]
          intro h
          exact h.2 hRW.2
        have g3 : G3 u = 0 := by
          rw [hG3, if_neg]
          intro h
          have h5 := hRb _ hm1 h.1.1 h.1.2
          rw [e1] at h5
          exact h5 hRW.2.2
        have h5 := h2 u hu hRW.1 hRW.2
        rw [g1, g2, g3, if_pos hRW]
        omega
      · rw [g2, if_neg hRW]
        omega
  have hB1 : ∑ v ∈ c.toFinset, G1 (pv c (pv c v)) = ∑ v ∈ c.toFinset, G1 v :=
    (sum_pv hnd (fun v => G1 (pv c v))).trans (sum_pv hnd G1)
  have hB2 : ∑ v ∈ c.toFinset, G2 (pv c v) = ∑ v ∈ c.toFinset, G2 v := sum_pv hnd G2
  have hB3 : ∑ v ∈ c.toFinset, G3 (nx c v) = ∑ v ∈ c.toFinset, G3 v := sum_nx hnd G3
  have hsumA := Finset.sum_le_sum hA
  have hsumC := Finset.sum_le_sum hC
  simp only [Finset.sum_add_distrib] at hsumA hsumC
  rw [hB1, hB2, hB3] at hsumA
  have hcardP : ∑ v ∈ c.toFinset, (if (v ∉ W ∧ Rp D c x v) then S.card else 0) =
      (c.toFinset.filter (fun v => v ∉ W ∧ Rp D c x v)).card * S.card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero]
  have hcardR : ∑ v ∈ c.toFinset, (if (v ∈ W ∧ Rp D c x v) then S.card else 0) =
      (c.toFinset.filter (fun v => v ∈ W ∧ Rp D c x v)).card * S.card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero]
  have hsplit : (c.toFinset.filter (fun u => D (pv c u) x ∧ D x (nx c u))).card =
      (c.toFinset.filter (fun v => v ∈ W ∧ Rp D c x v)).card +
      (c.toFinset.filter (fun v => v ∉ W ∧ Rp D c x v)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : v ∈ W <;> by_cases h3 : D (pv c v) x ∧ D x (nx c v) <;> simp [h1, h3, Rp]
  have hcr := count_repl D hnd x
  rw [hsplit] at hcr
  have hsumd : ∑ v ∈ c.toFinset, (arcs D v S + dm v + dp v) = c.toFinset.card * (2 * S.card) := by
    rw [Finset.sum_congr rfl (fun v _ => hd v), Finset.sum_const, smul_eq_mul]
  simp only [Finset.sum_add_distrib] at hsumd
  rw [List.toFinset_card_of_nodup hnd] at hsumd
  rw [hcardP] at hsumA
  rw [hcardR] at hsumC
  have hmul := Nat.mul_le_mul_left S.card hcr
  linarith [hmul, hsumA, hsumC, hsumd]

-- the standing assumptions and the finishing lemmas

lemma replace_cycle' {c : List (Fin n)} {u x : Fin n} (hc : GC D c) (hx : x ∉ c) (hu : u ∈ c)
    (h : 2 ≤ c.length → D (c.prev u hu) x ∧ D x (c.next u hu)) :
    ∃ c', GC D c' ∧ (∀ v, v ∈ c' ↔ v = x ∨ (v ∈ c ∧ v ≠ u)) ∧ c'.length = c.length ∧
      wc W c' + wc W [u] = wc W c + wc W [x] := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
  have hrot : (l₁ ++ u :: l₂) ~r (u :: (l₂ ++ l₁)) := by
    have h := List.isRotated_append (l := l₁) (l' := u :: l₂)
    simpa using h
  have hG : GC D (u :: (l₂ ++ l₁)) := by simpa using GC.rot D hc
  have hm : u ∈ u :: (l₂ ++ l₁) := List.mem_cons_self
  have hnx := List.isRotated_next_eq hrot hc.1 hu
  have hpv := List.isRotated_prev_eq hrot hc.1 hu
  rw [hnx, hpv] at h
  have hx' : x ∉ u :: (l₂ ++ l₁) := fun h => hx (hrot.mem_iff.mpr h)
  have hlen : (l₁ ++ u :: l₂).length = (u :: (l₂ ++ l₁)).length := by
    simp only [List.length_cons, List.length_append]
    omega
  rw [hlen] at h
  refine ⟨x :: (l₂ ++ l₁), repl_aux D hG hx' hm h, ?_, ?_, ?_⟩
  · intro v
    have hnd : (u :: (l₂ ++ l₁)).Nodup := hG.1
    rw [List.nodup_cons] at hnd
    have hnd1 := hnd.1
    simp only [List.mem_cons, List.mem_append] at hnd1 ⊢
    by_cases hvu : v = u
    · subst hvu
      tauto
    · tauto
  · simp only [List.length_cons, List.length_append]
    omega
  · rw [wc_cons W x (l₂ ++ l₁), wc_append, wc_append, wc_cons W u l₂]
    omega

/-- the standing assumptions of the inductive step -/
def Ctx {k : ℕ} (c : Fin k → ℕ) (cyc : Fin k → List (Fin n)) (b : Fin k) : Prop :=
  (∀ a a', D a a' → a ∈ W ∨ a' ∈ W) ∧ Sys0 D cyc ∧
  (∀ i, wc W (cyc i) + (if i = b then 1 else 0) = c i) ∧ 2 ≤ c b ∧ (∀ i, 1 ≤ c i) ∧
  (¬ ∃ cyc' : Fin k → List (Fin n), Sys0 D cyc' ∧ ∀ i, wc W (cyc' i) = c i) ∧
  (∀ (cyc' : Fin k → List (Fin n)) (b' : Fin k), 2 ≤ c b' → Sys0 D cyc' →
    (∀ i, wc W (cyc' i) + (if i = b' then 1 else 0) = c i) →
    ∑ i, (cyc i).length ≤ ∑ i, (cyc' i).length)

section moves

variable {k : ℕ} {c : Fin k → ℕ} {cyc : Fin k → List (Fin n)} {b : Fin k}

lemma Ctx.wc_pos (h : Ctx D W c cyc b) (i : Fin k) : 1 ≤ wc W (cyc i) := by
  obtain ⟨-, -, hwc, hb, h1, -, -⟩ := h
  have h2 := hwc i
  have h3 := h1 i
  by_cases hi : i = b
  · subst hi
    simp at h2
    omega
  · simp [hi] at h2
    omega

lemma two_upd (hs : Sys0 D cyc) {j b : Fin k} (hj : j ≠ b)
    {cj' cb' : List (Fin n)} (hGj : GC D cj') (hGb : GC D cb')
    (hmj : ∀ v ∈ cj', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hmb : ∀ v ∈ cb', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hd : ∀ v ∈ cj', v ∉ cb') :
    ∃ cyc' : Fin k → List (Fin n), Sys0 D cyc' ∧ cyc' j = cj' ∧ cyc' b = cb' ∧
      (∀ i, i ≠ j → i ≠ b → cyc' i = cyc i) ∧
      ∑ l, (cyc' l).length + (cyc j).length + (cyc b).length =
        ∑ l, (cyc l).length + cj'.length + cb'.length := by
  refine ⟨Function.update (Function.update cyc j cj') b cb',
    Sys0.upd2 D hs hj hGj hGb hmj hmb hd, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne hj, Function.update_self]
  · rw [Function.update_self]
  · intro i hij hib
    rw [Function.update_of_ne hib, Function.update_of_ne hij]
  · have h1 := sum_len_update (Function.update cyc j cj') b cb'
    have h2 := sum_len_update cyc j cj'
    rw [Function.update_of_ne (fun e => hj e.symm)] at h1
    omega

lemma fin1 (h : Ctx D W c cyc b) {c' : List (Fin n)} (hG : GC D c')
    (hmem : ∀ v ∈ c', v ∈ cyc b ∨ ∀ i, v ∉ cyc i) (hw : wc W c' = wc W (cyc b) + 1) : False := by
  obtain ⟨-, hs, hwc, -, -, hno, -⟩ := h
  apply hno
  refine ⟨Function.update cyc b c', Sys0.upd1 D hs b hG hmem, ?_⟩
  intro i
  have h1 := hwc i
  by_cases hi : i = b
  · rw [hi, Function.update_self, hw]
    rw [hi] at h1
    simpa using h1
  · rw [Function.update_of_ne hi]
    simpa [hi] using h1

lemma fin3 (h : Ctx D W c cyc b) (j : Fin k) {c' : List (Fin n)} (hG : GC D c')
    (hmem : ∀ v ∈ c', v ∈ cyc j ∨ ∀ i, v ∉ cyc i) (hw : wc W c' = wc W (cyc j))
    (hlen : c'.length < (cyc j).length) : False := by
  obtain ⟨-, hs, hwc, hb, -, -, hmin⟩ := h
  have h1 := hmin (Function.update cyc j c') b hb (Sys0.upd1 D hs j hG hmem) (by
    intro i
    by_cases hi : i = j
    · rw [hi, Function.update_self, hw]
      exact hwc j
    · rw [Function.update_of_ne hi]
      exact hwc i)
  have h2 := sum_len_update cyc j c'
  omega

lemma fin2 (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b)
    {cj' cb' : List (Fin n)} (hGj : GC D cj') (hGb : GC D cb')
    (hmj : ∀ v ∈ cj', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hmb : ∀ v ∈ cb', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hd : ∀ v ∈ cj', v ∉ cb')
    (hwj : wc W cj' = wc W (cyc j)) (hwb : wc W cb' = wc W (cyc b) + 1) : False := by
  obtain ⟨-, hs, hwc, -, -, hno, -⟩ := h
  obtain ⟨cyc', hs', ej, eb, eo, -⟩ := two_upd D hs hj hGj hGb hmj hmb hd
  apply hno
  refine ⟨cyc', hs', ?_⟩
  intro i
  have h1 := hwc i
  by_cases hi : i = b
  · rw [hi, eb, hwb]
    rw [hi] at h1
    simpa using h1
  · by_cases hij : i = j
    · rw [hij, ej, hwj]
      rw [hij] at h1
      simpa [hj] using h1
    · rw [eo i hij hi]
      simpa [hi] using h1

lemma fin4 (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b)
    {cj' cb' : List (Fin n)} (hGj : GC D cj') (hGb : GC D cb')
    (hmj : ∀ v ∈ cj', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hmb : ∀ v ∈ cb', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hd : ∀ v ∈ cj', v ∉ cb')
    (hwj : wc W cj' = wc W (cyc j)) (hwb : wc W cb' = wc W (cyc b))
    (hlen : cj'.length + cb'.length < (cyc j).length + (cyc b).length) : False := by
  obtain ⟨-, hs, hwc, hb, -, -, hmin⟩ := h
  obtain ⟨cyc', hs', ej, eb, eo, hsum⟩ := two_upd D hs hj hGj hGb hmj hmb hd
  have h1 := hmin cyc' b hb hs' (by
    intro i
    by_cases hi : i = b
    · rw [hi, eb, hwb]
      exact hwc b
    · by_cases hij : i = j
      · rw [hij, ej, hwj]
        exact hwc j
      · rw [eo i hij hi]
        exact hwc i)
  omega

lemma fin5 (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b)
    {cj' cb' : List (Fin n)} (hGj : GC D cj') (hGb : GC D cb')
    (hmj : ∀ v ∈ cj', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hmb : ∀ v ∈ cb', v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l)
    (hd : ∀ v ∈ cj', v ∉ cb')
    (hwj : wc W cj' + 1 = wc W (cyc j)) (hwb : wc W cb' = wc W (cyc b) + 1)
    (hj1 : 1 ≤ wc W cj')
    (hlen : cj'.length + cb'.length < (cyc j).length + (cyc b).length) : False := by
  obtain ⟨-, hs, hwc, hb, -, -, hmin⟩ := h
  obtain ⟨cyc', hs', ej, eb, eo, hsum⟩ := two_upd D hs hj hGj hGb hmj hmb hd
  have hcj := hwc j
  rw [if_neg hj, add_zero] at hcj
  have hcb := hwc b
  rw [if_pos rfl] at hcb
  have h1 := hmin cyc' j (by omega) hs' (by
    intro i
    by_cases hij : i = j
    · rw [hij, ej, if_pos rfl]
      omega
    · rw [if_neg hij, add_zero]
      by_cases hi : i = b
      · rw [hi, eb, hwb]
        exact hcb
      · rw [eo i hij hi]
        have h2 := hwc i
        rw [if_neg hi, add_zero] at h2
        exact h2)
  omega

lemma nodup_new {v : Fin n} {w r m : List (Fin n)} (h : (v :: (w ++ r)).Nodup) (hm : m.Nodup)
    (hv : v ∉ m) (hmr : ∀ u ∈ m, u ∉ r) : (v :: (m ++ r)).Nodup := by
  rw [List.nodup_cons] at h ⊢
  refine ⟨?_, ?_⟩
  · intro hin
    rcases List.mem_append.mp hin with hin | hin
    · exact hv hin
    · exact h.1 (List.mem_append_right _ hin)
  · exact List.Nodup.append hm (List.Nodup.of_append_right h.2) (fun u hu1 hu2 => hmr u hu1 hu2)

lemma nodup_window {a x : Fin n} {w r : List (Fin n)} (h : (a :: (w ++ r)).Nodup)
    (hx : x ∉ a :: (w ++ r)) : (a :: ([x] ++ r)).Nodup := by
  apply nodup_new h (List.nodup_singleton x)
  · intro hin
    rw [List.mem_singleton] at hin
    apply hx
    rw [hin]
    exact List.mem_cons_self
  · intro u hu hur
    rw [List.mem_singleton] at hu
    apply hx
    rw [← hu]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hur)

lemma nd2 {a c : Fin n} (h : a ≠ c) : [a, c].Nodup := by
  simp [h]

lemma nd3 {a c e : Fin n} (h1 : a ≠ c) (h2 : a ≠ e) (h3 : c ≠ e) : [a, c, e].Nodup := by
  simp [h1, h2, h3]

/-- no list with one `W`-vertex can be inserted into a link of the deficit cycle -/
lemma path_ins (h : Ctx D W c cyc b) {v : Fin n} (hv : v ∈ cyc b) (hvW : v ∈ W)
    (m : List (Fin n)) (hm : m.Nodup)
    (hmem : ∀ u ∈ m, (∀ i, u ∉ cyc i) ∨ (u ∉ W ∧ u = nx (cyc b) v))
    (hmw : wc W m = 1)
    (hch : List.IsChain D (v :: (m ++ [nx (skel W (cyc b)) v]))) : False := by
  have hG := h.2.1.1 b
  obtain ⟨w, r, hrot, hw, hr, hh, hu⟩ := link_decomp W hG.1 hv hvW
  have hnd0 : (v :: (w ++ r)).Nodup := (hrot.perm.nodup_iff).mp hG.1
  have hsub : ∀ u, u ∈ r → u ∈ cyc b := fun u hur => hrot.mem_iff.mpr (by simp [hur])
  have hnx : nx (cyc b) v ∈ cyc b := nx_mem hv
  have hG' : GC D (v :: (m ++ r)) := by
    apply surgery D hG hrot
    · apply nodup_new hnd0 hm
      · intro hin
        rcases hmem v hin with h1 | h1
        · exact h1 b hv
        · exact h1.1 hvW
      · intro u hu1 hu2
        rcases hmem u hu1 with h1 | h1
        · exact h1 b (hsub u hu2)
        · have h3 := hu (h1.2 ▸ h1.1)
          rw [← h1.2] at h3
          exact List.disjoint_of_nodup_append (List.nodup_cons.mp hnd0).2 h3 hu2
    · intro h0 hh0
      rw [hh, Option.mem_def, Option.some.injEq] at hh0
      rw [← hh0]
      exact hch
  apply fin1 D W h hG'
  · intro u hu'
    rcases List.mem_cons.mp hu' with rfl | hu'
    · exact Or.inl hv
    · rcases List.mem_append.mp hu' with hu' | hu'
      · rcases hmem u hu' with h1 | h1
        · exact Or.inr h1
        · rw [h1.2]
          exact Or.inl hnx
      · exact Or.inl (hsub u hu')
  · rw [wc_rot W hrot, wc_cons_mem W hvW, wc_cons_mem W hvW, wc_append, wc_append,
      wc_eq_zero W hw, hmw]
    omega

/-- `x` replaces `z` on its cycle and `z` is inserted into the deficit cycle: impossible -/
lemma repl_ins (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b) {x z : Fin n}
    (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W) (hz : z ∈ cyc j) (hzW : z ∈ W)
    (hrep : 2 ≤ (cyc j).length → D (pv (cyc j) z) x ∧ D x (nx (cyc j) z))
    {v : Fin n} (hv : v ∈ cyc b) (hvW : v ∈ W) (h1 : D v z)
    (h2 : D z (nx (skel W (cyc b)) v)) : False := by
  have hs := h.2.1
  have hGb := hs.1 b
  have hGj := hs.1 j
  rw [pv_eq hz, nx_eq hz] at hrep
  obtain ⟨cj', hGj', hmemj, -, hwj⟩ := replace_cycle' D W hGj (hx j) hz hrep
  obtain ⟨w, r, hrot, hw, hr, hh, -⟩ := link_decomp W hGb.1 hv hvW
  have hnd0 : (v :: (w ++ r)).Nodup := (hrot.perm.nodup_iff).mp hGb.1
  have hsub : ∀ u, u ∈ r → u ∈ cyc b := fun u hur => hrot.mem_iff.mpr (by simp [hur])
  have hzb : z ∉ cyc b := hs.2 j b hj z hz
  have hdj : ∀ u, u ∈ cyc j → u ∉ cyc b := fun u hu => hs.2 j b hj u hu
  have hxb := hx b
  have hxj := hx j
  have hGb' : GC D (v :: ([z] ++ r)) := by
    apply surgery D hGb hrot
    · exact nodup_window hnd0 (fun hin => hzb (hrot.mem_iff.mpr hin))
    · intro h0 hh0
      rw [hh, Option.mem_def, Option.some.injEq] at hh0
      rw [← hh0]
      simp [h1, h2]
  apply fin2 D W h hj hGj' hGb'
  · intro u hu
    rcases (hmemj u).mp hu with hux | ⟨hu1, -⟩
    · rw [hux]
      exact Or.inr (Or.inr hx)
    · exact Or.inl hu1
  · intro u hu
    simp only [List.mem_cons, List.singleton_append] at hu
    rcases hu with hu | hu | hu
    · rw [hu]
      exact Or.inr (Or.inl hv)
    · rw [hu]
      exact Or.inl hz
    · exact Or.inr (Or.inl (hsub u hu))
  · intro u hu hu'
    simp only [List.mem_cons, List.singleton_append] at hu'
    rcases (hmemj u).mp hu with hux | ⟨hu1, hu2⟩
    · rcases hu' with h5 | h5 | h5
      · exact hxb (by rw [← hux, h5]; exact hv)
      · exact hxj (by rw [← hux, h5]; exact hz)
      · exact hxb (by rw [← hux]; exact hsub u h5)
    · rcases hu' with h5 | h5 | h5
      · exact hdj u hu1 (by rw [h5]; exact hv)
      · exact hu2 h5
      · exact hdj u hu1 (hsub u h5)
  · rw [wc_single_mem W hzW, wc_single_mem W hxW] at hwj
    omega
  · rw [wc_rot W hrot, wc_cons_mem W hvW, wc_cons_mem W hvW, wc_append, wc_append,
      wc_eq_zero W hw, wc_single_mem W hzW]
    omega

/-- a cycle carrying a vertex outside `W` has at least three vertices -/
lemma no_wu (h : Ctx D W c cyc b) {j : Fin k} {u : Fin n} (hu : u ∈ cyc j) (huW : u ∉ W) :
    3 ≤ (cyc j).length := by
  by_contra hlt
  push Not at hlt
  have hs := h.2.1
  have hG := hs.1 j
  have hpos : 1 ≤ wc W (cyc j) := h.wc_pos D W j
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 ∈ skel W (cyc j) := by
    apply List.exists_mem_of_length_pos
    exact hpos
  rw [mem_skel] at hw0
  obtain ⟨t, ht⟩ := peel1 hw0.1
  have hlen := ht.perm.length_eq
  have hut : u ∈ w0 :: t := ht.mem_iff.mp hu
  have hne : u ≠ w0 := fun e => huW (e ▸ hw0.2)
  rcases List.mem_cons.mp hut with e | hut
  · exact hne e
  rcases t with _ | ⟨t0, t⟩
  · simp at hut
  rcases t with _ | ⟨t1, t⟩
  · have hu0 : u = t0 := by simpa using hut
    subst hu0
    apply fin3 D W h j (GC_singleton D w0)
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]
      exact Or.inl hw0.1
    · rw [wc_rot W ht, wc_cons_mem W hw0.2, wc_cons_mem W hw0.2, wc_cons_not W huW]
    · rw [hlen]
      simp
  · simp at hlen
    omega

lemma rig_a (h : Ctx D W c cyc b) {j : Fin k} {x u : Fin n} (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W)
    (hu : u ∈ cyc j) (huW : u ∉ W) (hP : Rp D (cyc j) x u) :
    ¬ D (pv (cyc j) (pv (cyc j) u)) x := by
  intro hD
  have hs := h.2.1
  have hG := hs.1 j
  have hnd := hG.1
  have hL := no_wu D W h hu huW
  have hm1 : pv (cyc j) u ∈ cyc j := pv_mem hu
  have hm2 : pv (cyc j) (pv (cyc j) u) ∈ cyc j := pv_mem hm1
  obtain ⟨r, hrot, hh⟩ := peel3 hnd hm2 hL
  rw [nx_pv hnd hm1, nx_pv hnd hu] at hrot hh
  have hyW : pv (cyc j) u ∈ W := adj_pv D W h.1 hG (by omega) hu huW
  have hnd0 := (hrot.perm.nodup_iff).mp hnd
  have hsub : ∀ v, v ∈ r → v ∈ cyc j := fun v hv => hrot.mem_iff.mpr (by simp [hv])
  have hxn : x ∉ pv (cyc j) (pv (cyc j) u) :: pv (cyc j) u :: u :: r :=
    fun hin => hx j (hrot.mem_iff.mpr hin)
  have hG' : GC D (pv (cyc j) (pv (cyc j) u) :: ([x] ++ r)) := by
    apply surgery D hG (w := [pv (cyc j) u, u]) hrot
    · exact nodup_window (w := [pv (cyc j) u, u]) hnd0 hxn
    · intro h0 hh0
      rw [hh, Option.mem_def, Option.some.injEq] at hh0
      rw [← hh0]
      simp [hD, hP.2]
  apply fin3 D W h j hG'
  · intro v hv
    simp only [List.mem_cons, List.singleton_append] at hv
    rcases hv with hv | hv | hv
    · rw [hv]
      exact Or.inl hm2
    · rw [hv]
      exact Or.inr hx
    · exact Or.inl (hsub v hv)
  · rw [wc_rot W hrot, wc_cons W _ ([x] ++ r), wc_cons W _ (pv (cyc j) u :: u :: r),
      wc_cons_mem W hyW, wc_cons_not W huW, wc_append, wc_single_mem W hxW]
    omega
  · rw [hrot.perm.length_eq]
    simp

lemma rig_b (h : Ctx D W c cyc b) {j : Fin k} {x u : Fin n} (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W)
    (hu : u ∈ cyc j) (huW : u ∉ W) (hP : Rp D (cyc j) x u) :
    ¬ D x (nx (cyc j) (nx (cyc j) u)) := by
  intro hD
  have hs := h.2.1
  have hG := hs.1 j
  have hnd := hG.1
  have hL := no_wu D W h hu huW
  have hm1 : pv (cyc j) u ∈ cyc j := pv_mem hu
  obtain ⟨r, hrot, hh⟩ := peel3 hnd hm1 hL
  rw [nx_pv hnd hu] at hrot hh
  have hnW : nx (cyc j) u ∈ W := adj_nx D W h.1 hG (by omega) hu huW
  have hnd0 := (hrot.perm.nodup_iff).mp hnd
  have hsub : ∀ v, v ∈ r → v ∈ cyc j := fun v hv => hrot.mem_iff.mpr (by simp [hv])
  have hxn : x ∉ pv (cyc j) u :: u :: nx (cyc j) u :: r :=
    fun hin => hx j (hrot.mem_iff.mpr hin)
  have hG' : GC D (pv (cyc j) u :: ([x] ++ r)) := by
    apply surgery D hG (w := [u, nx (cyc j) u]) hrot
    · exact nodup_window (w := [u, nx (cyc j) u]) hnd0 hxn
    · intro h0 hh0
      rw [hh, Option.mem_def, Option.some.injEq] at hh0
      rw [← hh0]
      simp [hD, hP.1]
  apply fin3 D W h j hG'
  · intro v hv
    simp only [List.mem_cons, List.singleton_append] at hv
    rcases hv with hv | hv | hv
    · rw [hv]
      exact Or.inl hm1
    · rw [hv]
      exact Or.inr hx
    · exact Or.inl (hsub v hv)
  · rw [wc_rot W hrot, wc_cons W _ ([x] ++ r), wc_cons W _ (u :: nx (cyc j) u :: r),
      wc_cons_not W huW, wc_cons_mem W hnW, wc_append, wc_single_mem W hxW]
    omega
  · rw [hrot.perm.length_eq]
    simp

lemma rig2 (h : Ctx D W c cyc b) {j : Fin k} {x u : Fin n} (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W)
    (hu : u ∈ cyc j) (huW : u ∉ W) (hP : Rp D (cyc j) x u)
    (hW2 : nx (cyc j) (nx (cyc j) u) ∉ W)
    (hP2 : Rp D (cyc j) x (nx (cyc j) (nx (cyc j) u))) : False := by
  have hs := h.2.1
  have hG := hs.1 j
  have hnd := hG.1
  have hL := no_wu D W h hu huW
  have hm1 : pv (cyc j) u ∈ cyc j := pv_mem hu
  have hn1 : nx (cyc j) u ∈ cyc j := nx_mem hu
  have hn2 : nx (cyc j) (nx (cyc j) u) ∈ cyc j := nx_mem hn1
  have hyW : pv (cyc j) u ∈ W := adj_pv D W h.1 hG (by omega) hu huW
  have hnW : nx (cyc j) u ∈ W := adj_nx D W h.1 hG (by omega) hu huW
  by_cases hL3 : (cyc j).length = 3
  · have e := nx3_of_len3 hnd hL3 hu
    have e' := pv_nx hnd hn2
    rw [e] at e'
    rw [← e'] at hW2
    exact hW2 hyW
  · obtain ⟨r, hrot, hh⟩ := peel4 hnd hm1 (by omega)
    rw [nx_pv hnd hu] at hrot hh
    have hnd0 := (hrot.perm.nodup_iff).mp hnd
    have hsub : ∀ v, v ∈ r → v ∈ cyc j := fun v hv => hrot.mem_iff.mpr (by simp [hv])
    have hxn : x ∉ pv (cyc j) u :: u :: nx (cyc j) u :: nx (cyc j) (nx (cyc j) u) :: r :=
      fun hin => hx j (hrot.mem_iff.mpr hin)
    have hG' : GC D (pv (cyc j) u :: ([x] ++ r)) := by
      apply surgery D hG (w := [u, nx (cyc j) u, nx (cyc j) (nx (cyc j) u)]) hrot
      · exact nodup_window (w := [u, nx (cyc j) u, nx (cyc j) (nx (cyc j) u)]) hnd0 hxn
      · intro h0 hh0
        rw [hh, Option.mem_def, Option.some.injEq] at hh0
        rw [← hh0]
        simp [hP.1, hP2.2]
    apply fin3 D W h j hG'
    · intro v hv
      simp only [List.mem_cons, List.singleton_append] at hv
      rcases hv with hv | hv | hv
      · rw [hv]
        exact Or.inl hm1
      · rw [hv]
        exact Or.inr hx
      · exact Or.inl (hsub v hv)
    · rw [wc_rot W hrot, wc_cons W _ ([x] ++ r),
        wc_cons W _ (u :: nx (cyc j) u :: nx (cyc j) (nx (cyc j) u) :: r),
        wc_cons_not W huW, wc_cons_mem W hnW, wc_cons_not W hW2, wc_append, wc_single_mem W hxW]
      omega
    · rw [hrot.perm.length_eq]
      simp

lemma sw_one (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b) {u : Fin n} (hu : u ∈ cyc j)
    (huW : u ∉ W) {s : Fin n} (hs' : s ∈ skel W (cyc b)) :
    ¬ (D (pv (cyc j) (pv (cyc j) u)) (nx (skel W (cyc b)) s) ∧
       D (nx (skel W (cyc b)) s) (nx (cyc j) u) ∧
       D s (pv (cyc j) u) ∧
       D (pv (cyc j) u) (nx (skel W (cyc b)) (nx (skel W (cyc b)) s))) := by
  rintro ⟨hD1, hD2, hD3, hD4⟩
  have hs := h.2.1
  have hGj := hs.1 j
  have hGb := hs.1 b
  have hndj := hGj.1
  have hL := no_wu D W h hu huW
  have hm1 : pv (cyc j) u ∈ cyc j := pv_mem hu
  have hm2 : pv (cyc j) (pv (cyc j) u) ∈ cyc j := pv_mem hm1
  obtain ⟨r, hrot, hh⟩ := peel3 hndj hm2 hL
  rw [nx_pv hndj hm1, nx_pv hndj hu] at hrot hh
  have hyW : pv (cyc j) u ∈ W := adj_pv D W h.1 hGj (by omega) hu huW
  have hnd0 := (hrot.perm.nodup_iff).mp hndj
  have hsubj : ∀ v, v ∈ r → v ∈ cyc j := fun v hv => hrot.mem_iff.mpr (by simp [hv])
  have hdj : ∀ v, v ∈ cyc j → v ∉ cyc b := fun v hv => hs.2 j b hj v hv
  obtain ⟨hsb, hsW⟩ := (mem_skel W).mp hs'
  have hc0 : nx (skel W (cyc b)) s ∈ skel W (cyc b) := nx_mem hs'
  obtain ⟨hc0b, hc0W⟩ := (mem_skel W).mp hc0
  have hlenj := hrot.perm.length_eq
  have hGj' : GC D (pv (cyc j) (pv (cyc j) u) :: ([nx (skel W (cyc b)) s] ++ r)) := by
    apply surgery D hGj (w := [pv (cyc j) u, u]) hrot
    · exact nodup_window (w := [pv (cyc j) u, u]) hnd0
        (fun hin => hdj _ (hrot.mem_iff.mpr hin) hc0b)
    · intro h0 hh0
      rw [hh, Option.mem_def, Option.some.injEq] at hh0
      rw [← hh0]
      simp [hD1, hD2]
  have hwj : wc W (pv (cyc j) (pv (cyc j) u) :: ([nx (skel W (cyc b)) s] ++ r)) =
      wc W (cyc j) := by
    rw [wc_rot W hrot, wc_cons W _ ([nx (skel W (cyc b)) s] ++ r),
      wc_cons W _ (pv (cyc j) u :: u :: r), wc_cons_mem W hyW, wc_cons_not W huW, wc_append,
      wc_single_mem W hc0W]
    omega
  have hmj : ∀ v ∈ pv (cyc j) (pv (cyc j) u) :: ([nx (skel W (cyc b)) s] ++ r),
      v ∈ cyc j ∨ v ∈ cyc b ∨ ∀ l, v ∉ cyc l := by
    intro v hv
    simp only [List.mem_cons, List.singleton_append] at hv
    rcases hv with hv | hv | hv
    · rw [hv]
      exact Or.inl hm2
    · rw [hv]
      exact Or.inr (Or.inl hc0b)
    · exact Or.inl (hsubj v hv)
  by_cases hp : (skel W (cyc b)).length = 1
  · apply fin4 D W h hj hGj' (GC_singleton D (pv (cyc j) u)) hmj
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]
      exact Or.inl hm1
    · intro v hv hvy
      rw [List.mem_singleton] at hvy
      rw [hvy] at hv
      simp only [List.mem_cons, List.singleton_append] at hv
      obtain ⟨ha1, hn1⟩ := List.nodup_cons.mp hnd0
      obtain ⟨hy1, -⟩ := List.nodup_cons.mp hn1
      rcases hv with h5 | h5 | h5
      · exact ha1 (by rw [← h5]; exact List.mem_cons_self)
      · exact hdj _ hm1 (by rw [h5]; exact hc0b)
      · exact hy1 (List.mem_cons_of_mem _ h5)
    · exact hwj
    · rw [wc_single_mem W hyW]
      exact hp.symm
    · have hbpos := GC.length_pos D hGb
      simp only [List.length_cons, List.length_append, List.length_nil] at hlenj ⊢
      omega
  · have hp2 : 2 ≤ (skel W (cyc b)).length := by
      have h5 := List.length_pos_of_mem hs'
      omega
    obtain ⟨w₁, r₁, hrot₁, hw₁, hr₁, hh₁, -⟩ := link_decomp W hGb.1 hsb hsW
    have hne : nx (skel W (cyc b)) s ≠ s := nx_ne (skel_nodup W hGb.1) hp2 hs'
    rcases r₁ with _ | ⟨r0, t₂⟩
    · simp at hh₁
      exact hne hh₁.symm
    have e0 : r0 = nx (skel W (cyc b)) s := by simpa using hh₁
    obtain ⟨w₂, r₂, rfl, hw₂, hr₂⟩ := split_nonW W t₂
    rw [e0] at hrot₁
    have hrot₂ : cyc b ~r (nx (skel W (cyc b)) s :: (w₂ ++ (r₂ ++ s :: w₁))) := by
      refine hrot₁.trans ?_
      have h5 := List.isRotated_append (l := s :: w₁)
        (l' := nx (skel W (cyc b)) s :: (w₂ ++ r₂))
      simpa using h5
    have hh₂ : (r₂ ++ [s]).head? = some (nx (skel W (cyc b)) (nx (skel W (cyc b)) s)) := by
      have h5 := sigma_read W hGb.1 hrot₂ hc0W hw₂ (by
        intro q hq
        rcases r₂ with _ | ⟨q0, r₂⟩
        · simp at hq
          rw [← hq]
          exact hsW
        · simp at hq
          rw [← hq]
          exact hr₂ q0 (by simp))
      rcases r₂ with _ | ⟨q0, r₂⟩
      · simpa using h5
      · simpa using h5
    have hrot₃ : cyc b ~r (s :: ((w₁ ++ nx (skel W (cyc b)) s :: w₂) ++ r₂)) := by
      simpa using hrot₁
    have hndb := (hrot₃.perm.nodup_iff).mp hGb.1
    have hsubb : ∀ v, v ∈ r₂ → v ∈ cyc b := fun v hv => hrot₃.mem_iff.mpr (by simp [hv])
    have hlenb := hrot₃.perm.length_eq
    have hGb' : GC D (s :: ([pv (cyc j) u] ++ r₂)) := by
      apply surgery D hGb hrot₃
      · exact nodup_window hndb (fun hin => hdj _ hm1 (hrot₃.mem_iff.mpr hin))
      · intro h0 hh0
        rw [hh₂, Option.mem_def, Option.some.injEq] at hh0
        rw [← hh0]
        simp [hD3, hD4]
    apply fin4 D W h hj hGj' hGb' hmj
    · intro v hv
      simp only [List.mem_cons, List.singleton_append] at hv
      rcases hv with hv | hv | hv
      · rw [hv]
        exact Or.inr (Or.inl hsb)
      · rw [hv]
        exact Or.inl hm1
      · exact Or.inr (Or.inl (hsubb v hv))
    · intro v hv hv'
      simp only [List.mem_cons, List.singleton_append] at hv hv'
      obtain ⟨ha1, hn1⟩ := List.nodup_cons.mp hnd0
      obtain ⟨hy1, -⟩ := List.nodup_cons.mp hn1
      have hc0r : nx (skel W (cyc b)) s ∉ r₂ := fun hin =>
        List.disjoint_of_nodup_append (List.nodup_cons.mp hndb).2 (by simp) hin
      have hA : (v ∈ cyc j ∧ v ≠ pv (cyc j) u) ∨ v = nx (skel W (cyc b)) s := by
        rcases hv with h5 | h5 | h5
        · left
          rw [h5]
          exact ⟨hm2, fun e => ha1 (by rw [e]; exact List.mem_cons_self)⟩
        · right
          exact h5
        · left
          exact ⟨hsubj v h5, fun e => hy1 (by rw [← e]; exact List.mem_cons_of_mem _ h5)⟩
      rcases hv' with h6 | h6 | h6
      · rcases hA with ⟨h7, -⟩ | h7
        · exact hdj v h7 (by rw [h6]; exact hsb)
        · exact hne (by rw [← h7, h6])
      · rcases hA with ⟨-, h7⟩ | h7
        · exact h7 h6
        · exact hdj _ hm1 (by rw [← h6, h7]; exact hc0b)
      · rcases hA with ⟨h7, -⟩ | h7
        · exact hdj v h7 (hsubb v h6)
        · exact hc0r (by rw [← h7]; exact h6)
    · exact hwj
    · rw [wc_rot W hrot₃, wc_cons_mem W hsW, wc_cons_mem W hsW, wc_append, wc_append, wc_append,
        wc_cons_mem W hc0W, wc_eq_zero W hw₁, wc_eq_zero W hw₂, wc_single_mem W hyW]
    · simp only [List.length_cons, List.length_append, List.length_nil] at hlenj hlenb ⊢
      omega

lemma sw (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b) {u : Fin n} (hu : u ∈ cyc j)
    (huW : u ∉ W) :
    (skel W (cyc b)).length ≤
      ((skel W (cyc b)).toFinset.filter (fun s => ¬ D (pv (cyc j) (pv (cyc j) u)) s)).card +
      ((skel W (cyc b)).toFinset.filter (fun s => ¬ D s (pv (cyc j) u))).card +
      ((skel W (cyc b)).toFinset.filter (fun s => ¬ D (pv (cyc j) u) s)).card +
      ((skel W (cyc b)).toFinset.filter (fun s => ¬ D s (nx (cyc j) u))).card := by
  have hnd := skel_nodup W (h.2.1.1 b).1
  have h1 : ∀ s ∈ (skel W (cyc b)).toFinset, 1 ≤
      (if ¬ D (pv (cyc j) (pv (cyc j) u)) (nx (skel W (cyc b)) s) then 1 else 0) +
      (if ¬ D (nx (skel W (cyc b)) s) (nx (cyc j) u) then 1 else 0) +
      (if ¬ D s (pv (cyc j) u) then 1 else 0) +
      (if ¬ D (pv (cyc j) u) (nx (skel W (cyc b)) (nx (skel W (cyc b)) s)) then 1 else 0) := by
    intro s hs
    have hno := sw_one D W h hj hu huW (List.mem_toFinset.mp hs)
    by_contra hlt
    push Not at hlt
    apply hno
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hA
      rw [if_pos hA] at hlt
      omega
    · by_contra hA
      rw [if_pos hA] at hlt
      omega
    · by_contra hA
      rw [if_pos hA] at hlt
      omega
    · by_contra hA
      rw [if_pos hA] at hlt
      omega
  have h2 := Finset.sum_le_sum h1
  simp only [Finset.sum_add_distrib] at h2
  rw [Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hnd] at h2
  have e1 := sum_nx hnd (fun s => if ¬ D (pv (cyc j) (pv (cyc j) u)) s then 1 else 0)
  have e2 := sum_nx hnd (fun s => if ¬ D s (nx (cyc j) u) then 1 else 0)
  have e4 := (sum_nx hnd
    (fun s => if ¬ D (pv (cyc j) u) (nx (skel W (cyc b)) s) then 1 else 0)).trans
    (sum_nx hnd (fun s => if ¬ D (pv (cyc j) u) s then 1 else 0))
  beta_reduce at e1 e2 e4
  rw [e1, e2, e4] at h2
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  omega

lemma ds (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b) {x u : Fin n} (hx : ∀ i, x ∉ cyc i)
    (hxW : x ∈ W) (hu : u ∈ cyc j) (huW : u ∉ W) (hP : Rp D (cyc j) x u)
    (hW2 : pv (cyc j) (pv (cyc j) u) ∈ W)
    (hq : Rp D (cyc j) x (pv (cyc j) (pv (cyc j) u))) :
    arcs D (pv (cyc j) u) (skel W (cyc b)).toFinset ≤ (skel W (cyc b)).length := by
  by_contra hgt
  push Not at hgt
  have hs := h.2.1
  have hGj := hs.1 j
  have hGb := hs.1 b
  have hndj := hGj.1
  obtain ⟨v, hv, hv1, hv2⟩ := exists_insert_pos D (skel_nodup W hGb.1) (pv (cyc j) u) hgt
  obtain ⟨hvb, hvW⟩ := (mem_skel W).mp hv
  have hL := no_wu D W h hu huW
  have hm1 : pv (cyc j) u ∈ cyc j := pv_mem hu
  have hm2 : pv (cyc j) (pv (cyc j) u) ∈ cyc j := pv_mem hm1
  have hm3 : pv (cyc j) (pv (cyc j) (pv (cyc j) u)) ∈ cyc j := pv_mem hm2
  have hyW : pv (cyc j) u ∈ W := adj_pv D W h.1 hGj (by omega) hu huW
  have hL4 : 4 ≤ (cyc j).length := by
    by_contra hlt
    have hL3 : (cyc j).length = 3 := by omega
    have e := nx3_of_len3 hndj hL3 hm2
    rw [nx_pv hndj hm1, nx_pv hndj hu] at e
    have h5 := hq.2
    rw [nx_pv hndj hm1] at h5
    have h6 := rig_b D W h hx hxW hu huW hP
    rw [e, nx_pv hndj hm1] at h6
    exact h6 h5
  obtain ⟨r, hrot, hh⟩ := peel4 hndj hm3 hL4
  rw [nx_pv hndj hm2, nx_pv hndj hm1, nx_pv hndj hu] at hrot hh
  have hnd0 := (hrot.perm.nodup_iff).mp hndj
  have hsubj : ∀ z, z ∈ r → z ∈ cyc j := fun z hz => hrot.mem_iff.mpr (by simp [hz])
  have hdj : ∀ z, z ∈ cyc j → z ∉ cyc b := fun z hz => hs.2 j b hj z hz
  have hxn : x ∉ pv (cyc j) (pv (cyc j) (pv (cyc j) u)) :: pv (cyc j) (pv (cyc j) u) ::
      pv (cyc j) u :: u :: r := fun hin => hx j (hrot.mem_iff.mpr hin)
  have hlenj := hrot.perm.length_eq
  have hGj' : GC D (pv (cyc j) (pv (cyc j) (pv (cyc j) u)) :: ([x] ++ r)) := by
    apply surgery D hGj (w := [pv (cyc j) (pv (cyc j) u), pv (cyc j) u, u]) hrot
    · exact nodup_window (w := [pv (cyc j) (pv (cyc j) u), pv (cyc j) u, u]) hnd0 hxn
    · intro h0 hh0
      rw [hh, Option.mem_def, Option.some.injEq] at hh0
      rw [← hh0]
      simp [hq.1, hP.2]
  obtain ⟨w, rb, hrotb, hw, hr, hhb, -⟩ := link_decomp W hGb.1 hvb hvW
  have hndb : (v :: (w ++ rb)).Nodup := (hrotb.perm.nodup_iff).mp hGb.1
  have hsubb : ∀ z, z ∈ rb → z ∈ cyc b := fun z hz => hrotb.mem_iff.mpr (by simp [hz])
  have hlenb := hrotb.perm.length_eq
  have hxb := hx b
  have hxj := hx j
  have hGb' : GC D (v :: ([pv (cyc j) u] ++ rb)) := by
    apply surgery D hGb hrotb
    · exact nodup_window hndb (fun hin => hdj _ hm1 (hrotb.mem_iff.mpr hin))
    · intro h0 hh0
      rw [hhb, Option.mem_def, Option.some.injEq] at hh0
      rw [← hh0]
      simp [hv1, hv2]
  apply fin5 D W h hj hGj' hGb'
  · intro z hz
    simp only [List.mem_cons, List.singleton_append] at hz
    rcases hz with hz | hz | hz
    · rw [hz]
      exact Or.inl hm3
    · rw [hz]
      exact Or.inr (Or.inr hx)
    · exact Or.inl (hsubj z hz)
  · intro z hz
    simp only [List.mem_cons, List.singleton_append] at hz
    rcases hz with hz | hz | hz
    · rw [hz]
      exact Or.inr (Or.inl hvb)
    · rw [hz]
      exact Or.inl hm1
    · exact Or.inr (Or.inl (hsubb z hz))
  · intro z hz hz'
    simp only [List.mem_cons, List.singleton_append] at hz hz'
    obtain ⟨ha1, hn1⟩ := List.nodup_cons.mp hnd0
    obtain ⟨-, hn2⟩ := List.nodup_cons.mp hn1
    obtain ⟨hy1, -⟩ := List.nodup_cons.mp hn2
    have hA : z ∉ cyc b ∧ z ≠ pv (cyc j) u := by
      rcases hz with h5 | h5 | h5
      · rw [h5]
        exact ⟨hdj _ hm3, fun e => ha1 (by rw [e]; simp)⟩
      · rw [h5]
        exact ⟨hxb, fun e => hxj (by rw [e]; exact hm1)⟩
      · exact ⟨hdj z (hsubj z h5),
          fun e => hy1 (by rw [← e]; exact List.mem_cons_of_mem _ h5)⟩
    rcases hz' with h6 | h6 | h6
    · exact hA.1 (by rw [h6]; exact hvb)
    · exact hA.2 h6
    · exact hA.1 (hsubb z h6)
  · rw [wc_rot W hrot, wc_cons W _ ([x] ++ r),
      wc_cons W _ (pv (cyc j) (pv (cyc j) u) :: pv (cyc j) u :: u :: r),
      wc_cons_mem W hW2, wc_cons_mem W hyW, wc_cons_not W huW, wc_append, wc_single_mem W hxW]
    omega
  · rw [wc_rot W hrotb, wc_cons_mem W hvW, wc_cons_mem W hvW, wc_append, wc_append,
      wc_eq_zero W hw, wc_single_mem W hyW]
    omega
  · rw [wc_cons W _ ([x] ++ r), wc_append, wc_single_mem W hxW]
    omega
  · simp only [List.length_cons, List.length_append, List.length_nil] at hlenj hlenb ⊢
    omega

lemma ins_bound (h : Ctx D W c cyc b) {y : Fin n} (hy : ∀ i, y ∉ cyc i) (hyW : y ∈ W) :
    arcs D y (skel W (cyc b)).toFinset ≤ (skel W (cyc b)).length := by
  by_contra hgt
  push Not at hgt
  obtain ⟨v, hv, hv1, hv2⟩ := exists_insert_pos D (skel_nodup W (h.2.1.1 b).1) y hgt
  obtain ⟨hvb, hvW⟩ := (mem_skel W).mp hv
  apply path_ins D W h hvb hvW [y] (List.nodup_singleton y)
  · intro u hu
    rw [List.mem_singleton] at hu
    rw [hu]
    exact Or.inl hy
  · exact wc_single_mem W hyW
  · simp [hv1, hv2]

lemma repl_bound (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b) {x z : Fin n}
    (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W) (hz : z ∈ cyc j) (hzW : z ∈ W)
    (hrep : 2 ≤ (cyc j).length → D (pv (cyc j) z) x ∧ D x (nx (cyc j) z)) :
    arcs D z (skel W (cyc b)).toFinset ≤ (skel W (cyc b)).length := by
  by_contra hgt
  push Not at hgt
  obtain ⟨v, hv, hv1, hv2⟩ := exists_insert_pos D (skel_nodup W (h.2.1.1 b).1) z hgt
  obtain ⟨hvb, hvW⟩ := (mem_skel W).mp hv
  exact repl_ins D W h hj hx hxW hz hzW hrep hvb hvW hv1 hv2

lemma card_filter_compl (S : Finset (Fin n)) (p : Fin n → Prop) :
    (S.filter p).card + (S.filter (fun s => ¬ p s)).card = S.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : p v <;> simp [h]

lemma arcs_compl (v : Fin n) (S : Finset (Fin n)) :
    arcs D v S + (S.filter (fun s => ¬ D s v)).card + (S.filter (fun s => ¬ D v s)).card =
      2 * S.card := by
  unfold arcs
  have h1 := card_filter_compl S (fun s => D v s)
  have h2 := card_filter_compl S (fun s => D s v)
  omega

/-- Claim 5: a finished cycle contributes at most `3 p L` -/
lemma cyc_bound (h : Ctx D W c cyc b) {j : Fin k} (hj : j ≠ b) {x : Fin n}
    (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W) :
    (skel W (cyc b)).length * arcs D x (cyc j).toFinset +
      ∑ v ∈ (cyc j).toFinset, arcs D v (skel W (cyc b)).toFinset ≤
      3 * (skel W (cyc b)).length * (cyc j).length := by
  have hs := h.2.1
  have hG := hs.1 j
  have hnd := hG.1
  have hndS := skel_nodup W (hs.1 b).1
  have hcard : (skel W (cyc b)).toFinset.card = (skel W (cyc b)).length :=
    List.toFinset_card_of_nodup hndS
  have key := cycle_count D W hnd (skel W (cyc b)).toFinset x
    (fun v => ((skel W (cyc b)).toFinset.filter (fun s => ¬ D s v)).card)
    (fun v => ((skel W (cyc b)).toFinset.filter (fun s => ¬ D v s)).card)
    (fun v => arcs_compl D v _)
    (fun v hv hvW => adj_nx D W h.1 hG (by have h3 := no_wu D W h hv hvW; omega) hv hvW)
    (by
      intro v hv hvW hP
      have h1 := repl_bound D W h hj hx hxW hv hvW (fun _ => hP)
      have h2 := arcs_compl D v (skel W (cyc b)).toFinset
      rw [hcard] at h2 ⊢
      omega)
    (fun v hv hvW hP => rig_a D W h hx hxW hv hvW hP)
    (fun v hv hvW hP => rig_b D W h hx hxW hv hvW hP)
    (fun v hv hvW hP hW2 hP2 => rig2 D W h hx hxW hv hvW hP hW2 hP2)
    (by
      intro v hv hvW hP
      have h1 := sw D W h hj hv hvW
      rw [hcard]
      omega)
    (by
      intro v hv hvW hP hW2 hq
      have h1 := ds D W h hj hx hxW hv hvW hP hW2 hq
      have h2 := arcs_compl D (pv (cyc j) v) (skel W (cyc b)).toFinset
      rw [hcard] at h2 ⊢
      omega)
  rw [hcard] at key
  exact key

lemma sigma_skip (hind : ∀ a a', D a a' → a ∈ W ∨ a' ∈ W) {c : List (Fin n)} (hG : GC D c)
    {v : Fin n} (hv : v ∈ c) (hvW : v ∈ W) (hu : nx c v ∉ W) :
    2 ≤ c.length ∧ nx (skel W c) v = nx c (nx c v) := by
  have hnd := hG.1
  have hL : 2 ≤ c.length := by
    by_contra hlt
    obtain ⟨t, ht⟩ := peel1 hv
    have hlen := ht.perm.length_eq
    rcases t with _ | ⟨t0, t⟩
    · have e := nx_single ht
      rw [e] at hu
      exact hu hvW
    · simp at hlen
      omega
  refine ⟨hL, ?_⟩
  obtain ⟨r, hrot, hh⟩ := peel2 hnd hv hL
  have htW : nx c (nx c v) ∈ W := adj_nx D W hind hG hL (nx_mem hv) hu
  have h1 := sigma_read W hnd (w := [nx c v]) (r := r) hrot hvW (by simpa using hu) (by
    intro q hq
    rcases r with _ | ⟨r0, r⟩
    · simp at hq
    · simp at hq hh
      rw [← hq, hh]
      exact htW)
  rw [hh] at h1
  exact (Option.some.inj h1).symm

lemma conn_arcs (hind : ∀ a a', D a a' → a ∈ W ∨ a' ∈ W) {c : List (Fin n)} (hG : GC D c)
    {v : Fin n} (hv : v ∈ c) (hvW : v ∈ W) (hu : nx c v ∉ W) :
    D v (nx c v) ∧ D (nx c v) (nx (skel W c) v) := by
  obtain ⟨hL, e⟩ := sigma_skip D W hind hG hv hvW hu
  rw [e]
  exact ⟨GC.arc D hG hL hv, GC.arc D hG hL (nx_mem hv)⟩

/-- the inequality of one link of the deficit cycle (Claim 4) -/
lemma link_ineq (h : Ctx D W c cyc b) {x : Fin n} (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W)
    (N : Finset (Fin n)) (hN : ∀ f ∈ N, (∀ i, f ∉ cyc i) ∧ f ∉ W ∧ D x f ∧ D f x)
    {s : Fin n} (hs' : s ∈ skel W (cyc b)) :
    (N.filter (fun f => D s f)).card + (N.filter (fun f => D f (nx (skel W (cyc b)) s))).card +
      (skel W (cyc b)).length *
        (if (nx (cyc b) s ∉ W ∧ D x (nx (cyc b) s) ∧ D (nx (cyc b) s) x) then 1 else 0) +
      ((skel W (cyc b)).length + 1) *
        ((if D s x then 1 else 0) + (if D x (nx (skel W (cyc b)) s) then 1 else 0)) ≤
      N.card + ((skel W (cyc b)).length + 1) := by
  obtain ⟨hsb, hsW⟩ := (mem_skel W).mp hs'
  have hG := h.2.1.1 b
  have hxb := hx b
  have fa : ¬ (D s x ∧ D x (nx (skel W (cyc b)) s)) := by
    rintro ⟨h1, h2⟩
    apply path_ins D W h hsb hsW [x] (List.nodup_singleton x)
    · intro u hu
      rw [List.mem_singleton] at hu
      rw [hu]
      exact Or.inl hx
    · exact wc_single_mem W hxW
    · simp [h1, h2]
  have fc1 : D s x → ∀ f ∈ N, ¬ D f (nx (skel W (cyc b)) s) := by
    intro h1 f hf h2
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hN f hf
    apply path_ins D W h hsb hsW [x, f] (nd2 (fun e => hf2 (by rw [← e]; exact hxW)))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Or.inl hx
      · rw [hu]
        exact Or.inl hf1
    · rw [wc_cons_mem W hxW, wc_single_not W hf2]
    · simp [h1, hf3, h2]
  have fc2 : D x (nx (skel W (cyc b)) s) → ∀ f ∈ N, ¬ D s f := by
    intro h2 f hf h1
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hN f hf
    apply path_ins D W h hsb hsW [f, x] (nd2 (fun e => hf2 (by rw [e]; exact hxW)))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Or.inl hf1
      · rw [hu]
        exact Or.inl hx
    · rw [wc_cons_not W hf2, wc_single_mem W hxW]
    · simp [h1, hf4, h2]
  have fd : ∀ f ∈ N, ∀ f' ∈ N, f ≠ f' → ¬ (D s f ∧ D f' (nx (skel W (cyc b)) s)) := by
    rintro f hf f' hf' hne ⟨h1, h2⟩
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hN f hf
    obtain ⟨hf1', hf2', hf3', hf4'⟩ := hN f' hf'
    apply path_ins D W h hsb hsW [f, x, f']
      (nd3 (fun e => hf2 (by rw [e]; exact hxW)) hne (fun e => hf2' (by rw [← e]; exact hxW)))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu
      · rw [hu]
        exact Or.inl hf1
      · rw [hu]
        exact Or.inl hx
      · rw [hu]
        exact Or.inl hf1'
    · rw [wc_cons_not W hf2, wc_cons_mem W hxW, wc_single_not W hf2']
    · simp [h1, hf4, hf3', h2]
  have hA_le : (N.filter (fun f => D s f)).card ≤ N.card := Finset.card_filter_le _ _
  have hB_le : (N.filter (fun f => D f (nx (skel W (cyc b)) s))).card ≤ N.card :=
    Finset.card_filter_le _ _
  have hAB : (N.filter (fun f => D s f)).card +
      (N.filter (fun f => D f (nx (skel W (cyc b)) s))).card ≤ N.card + 1 := by
    by_cases hA : (N.filter (fun f => D s f)) = ∅
    · rw [hA, Finset.card_empty]
      omega
    by_cases hB : (N.filter (fun f => D f (nx (skel W (cyc b)) s))) = ∅
    · rw [hB, Finset.card_empty]
      omega
    obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    obtain ⟨f', hf'⟩ := Finset.nonempty_iff_ne_empty.mpr hB
    rw [Finset.mem_filter] at hf hf'
    have h1 : (N.filter (fun f => D s f)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro g hg g' hg'
      rw [Finset.mem_filter] at hg hg'
      have e1 : g = f' := by
        by_contra hne
        exact fd g hg.1 f' hf'.1 hne ⟨hg.2, hf'.2⟩
      have e2 : g' = f' := by
        by_contra hne
        exact fd g' hg'.1 f' hf'.1 hne ⟨hg'.2, hf'.2⟩
      rw [e1, e2]
    have h2 : (N.filter (fun f => D f (nx (skel W (cyc b)) s))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro g hg g' hg'
      rw [Finset.mem_filter] at hg hg'
      have e1 : g = f := by
        by_contra hne
        exact fd f hf.1 g hg.1 (fun e => hne e.symm) ⟨hf.2, hg.2⟩
      have e2 : g' = f := by
        by_contra hne
        exact fd f hf.1 g' hg'.1 (fun e => hne e.symm) ⟨hf.2, hg'.2⟩
      rw [e1, e2]
    have h3 : 1 ≤ N.card := Finset.card_pos.mpr ⟨f, hf.1⟩
    omega
  by_cases hK : nx (cyc b) s ∉ W ∧ D x (nx (cyc b) s) ∧ D (nx (cyc b) s) x
  · obtain ⟨hK1, hK2, hK3⟩ := hK
    obtain ⟨ha1, ha2⟩ := conn_arcs D W h.1 hG hsb hsW hK1
    have hub : nx (cyc b) s ∈ cyc b := nx_mem hsb
    have g1 : ¬ D s x := by
      intro h1
      apply path_ins D W h hsb hsW [x, nx (cyc b) s]
        (nd2 (fun e => hK1 (by rw [← e]; exact hxW)))
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu
        · rw [hu]
          exact Or.inl hx
        · rw [hu]
          exact Or.inr ⟨hK1, rfl⟩
      · rw [wc_cons_mem W hxW, wc_single_not W hK1]
      · simp [h1, hK2, ha2]
    have g2 : ¬ D x (nx (skel W (cyc b)) s) := by
      intro h2
      apply path_ins D W h hsb hsW [nx (cyc b) s, x]
        (nd2 (fun e => hK1 (by rw [e]; exact hxW)))
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu
        · rw [hu]
          exact Or.inr ⟨hK1, rfl⟩
        · rw [hu]
          exact Or.inl hx
      · rw [wc_cons_not W hK1, wc_single_mem W hxW]
      · simp [ha1, hK3, h2]
    have g3 : (N.filter (fun f => D s f)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f hf h1
      obtain ⟨hf1, hf2, hf3, hf4⟩ := hN f hf
      have hfb := hf1 b
      apply path_ins D W h hsb hsW [f, x, nx (cyc b) s]
        (nd3 (fun e => hf2 (by rw [e]; exact hxW)) (fun e => hfb (by rw [e]; exact hub))
          (fun e => hK1 (by rw [← e]; exact hxW)))
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu | hu
        · rw [hu]
          exact Or.inl hf1
        · rw [hu]
          exact Or.inl hx
        · rw [hu]
          exact Or.inr ⟨hK1, rfl⟩
      · rw [wc_cons_not W hf2, wc_cons_mem W hxW, wc_single_not W hK1]
      · simp [h1, hf4, hK2, ha2]
    have g4 : (N.filter (fun f => D f (nx (skel W (cyc b)) s))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f hf h2
      obtain ⟨hf1, hf2, hf3, hf4⟩ := hN f hf
      have hfb := hf1 b
      apply path_ins D W h hsb hsW [nx (cyc b) s, x, f]
        (nd3 (fun e => hK1 (by rw [e]; exact hxW)) (fun e => hfb (by rw [← e]; exact hub))
          (fun e => hf2 (by rw [← e]; exact hxW)))
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu | hu
        · rw [hu]
          exact Or.inr ⟨hK1, rfl⟩
        · rw [hu]
          exact Or.inl hx
        · rw [hu]
          exact Or.inl hf1
      · rw [wc_cons_not W hK1, wc_cons_mem W hxW, wc_single_not W hf2]
      · simp [ha1, hK3, hf3, h2]
    rw [g3, g4, if_pos ⟨hK1, hK2, hK3⟩, if_neg g1, if_neg g2]
    simp only [Finset.card_empty, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    omega
  · rw [if_neg hK]
    by_cases h1 : D s x
    · have h2 : ¬ D x (nx (skel W (cyc b)) s) := fun h2 => fa ⟨h1, h2⟩
      have g4 : (N.filter (fun f => D f (nx (skel W (cyc b)) s))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f hf
        exact fc1 h1 f hf
      rw [g4, if_pos h1, if_neg h2]
      simp only [Finset.card_empty, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      omega
    · by_cases h2 : D x (nx (skel W (cyc b)) s)
      · have g3 : (N.filter (fun f => D s f)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f hf
          exact fc2 h2 f hf
        rw [g3, if_neg h1, if_pos h2]
        simp only [Finset.card_empty, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
        omega
      · rw [if_neg h1, if_neg h2]
        simp only [Nat.mul_zero, Nat.add_zero]
        omega

/-- Claim 4: unused vertices and the connectors of the deficit cycle -/
lemma claim4 (h : Ctx D W c cyc b) {x : Fin n} (hx : ∀ i, x ∉ cyc i) (hxW : x ∈ W)
    (T : Finset (Fin n))
    (hT : ∀ v ∈ T, v ≠ x ∧ ((∀ i, v ∉ cyc i) ∨ (v ∈ cyc b ∧ v ∉ W))) :
    (skel W (cyc b)).length * arcs D x T + ∑ v ∈ T, arcs D v (skel W (cyc b)).toFinset +
      ((skel W (cyc b)).length + 1) * arcs D x (skel W (cyc b)).toFinset ≤
      3 * (skel W (cyc b)).length * T.card +
        (skel W (cyc b)).length * ((skel W (cyc b)).length + 1) := by
  have hs := h.2.1
  have hGb := hs.1 b
  have hLb : ∀ u, u ∈ cyc b → u ∉ W → 3 ≤ (cyc b).length := fun u hu huW => no_wu D W h hu huW
  have hlink0 : ∀ (N : Finset (Fin n)), (∀ f ∈ N, (∀ i, f ∉ cyc i) ∧ f ∉ W ∧ D x f ∧ D f x) →
      ∀ s, s ∈ skel W (cyc b) → _ := fun N hN s hs' => link_ineq D W h hx hxW N hN hs'
  have hins : ∀ y, (∀ i, y ∉ cyc i) → y ∈ W →
      arcs D y (skel W (cyc b)).toFinset ≤ (skel W (cyc b)).length :=
    fun y hy hyW => ins_bound D W h hy hyW
  have hmsk : ∀ v, v ∈ skel W (cyc b) ↔ v ∈ cyc b ∧ v ∈ W := fun v => mem_skel W
  have hndS0 := skel_nodup W hGb.1
  obtain ⟨sk, hsk⟩ : ∃ sk, sk = skel W (cyc b) := ⟨_, rfl⟩
  rw [← hsk] at hlink0 hins hmsk hndS0 ⊢
  have hcard : sk.toFinset.card = sk.length := List.toFinset_card_of_nodup hndS0
  obtain ⟨N, hNdef⟩ : ∃ N, N = T.filter (fun v => (∀ i, v ∉ cyc i) ∧ v ∉ W ∧ D x v ∧ D v x) :=
    ⟨_, rfl⟩
  obtain ⟨Qx, hQdef⟩ : ∃ Qx, Qx = T.filter (fun v => v ∈ cyc b ∧ v ∉ W ∧ D x v ∧ D v x) :=
    ⟨_, rfl⟩
  have hN : ∀ f ∈ N, (∀ i, f ∉ cyc i) ∧ f ∉ W ∧ D x f ∧ D f x := by
    intro f hf
    rw [hNdef, Finset.mem_filter] at hf
    exact hf.2
  have hpt : ∀ v ∈ T, sk.length * ((if D x v then 1 else 0) + (if D v x then 1 else 0)) +
      arcs D v sk.toFinset +
      (if ((∀ i, v ∉ cyc i) ∧ v ∉ W ∧ D x v ∧ D v x) then sk.length else 0) ≤
      3 * sk.length +
      (if ((∀ i, v ∉ cyc i) ∧ v ∉ W ∧ D x v ∧ D v x) then arcs D v sk.toFinset else 0) +
      (if (v ∈ cyc b ∧ v ∉ W ∧ D x v ∧ D v x) then sk.length else 0) := by
    intro v hv
    obtain ⟨hvx, hvT⟩ := hT v hv
    have ha : arcs D v sk.toFinset ≤ 2 * sk.length := by
      have h5 := arcs_le D v sk.toFinset
      rw [hcard] at h5
      exact h5
    by_cases h1 : (∀ i, v ∉ cyc i) ∧ v ∉ W ∧ D x v ∧ D v x
    · have h2 : ¬ (v ∈ cyc b ∧ v ∉ W ∧ D x v ∧ D v x) := fun h2 => h1.1 b h2.1
      rw [if_pos h1, if_pos h1, if_neg h2, if_pos h1.2.2.1, if_pos h1.2.2.2]
      omega
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : v ∈ cyc b ∧ v ∉ W ∧ D x v ∧ D v x
      · rw [if_pos h2, if_pos h2.2.2.1, if_pos h2.2.2.2]
        omega
      · rw [if_neg h2]
        by_cases hvW : v ∈ W
        · have hvu : ∀ i, v ∉ cyc i := by
            rcases hvT with h3 | h3
            · exact h3
            · exact absurd hvW h3.2
          have h4 := hins v hvu hvW
          split_ifs <;> omega
        · have h5 : ¬ (D x v ∧ D v x) := by
            intro h5
            rcases hvT with h3 | h3
            · exact h1 ⟨h3, hvW, h5.1, h5.2⟩
            · exact h2 ⟨h3.1, hvW, h5.1, h5.2⟩
          by_cases h6 : D x v
          · have h7 : ¬ D v x := fun h7 => h5 ⟨h6, h7⟩
            rw [if_pos h6, if_neg h7]
            omega
          · rw [if_neg h6]
            split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib] at hsum
  have e1 : ∑ v ∈ T, sk.length * ((if D x v then 1 else 0) + (if D v x then 1 else 0)) =
      sk.length * arcs D x T := by
    rw [arcs_eq_sum, Finset.mul_sum]
  have e2 : ∑ v ∈ T, (if ((∀ i, v ∉ cyc i) ∧ v ∉ W ∧ D x v ∧ D v x) then sk.length else 0) =
      N.card * sk.length := by
    rw [hNdef, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero]
  have e3 : ∑ v ∈ T, (if ((∀ i, v ∉ cyc i) ∧ v ∉ W ∧ D x v ∧ D v x) then arcs D v sk.toFinset
      else 0) = ∑ v ∈ N, arcs D v sk.toFinset := by
    rw [hNdef, Finset.sum_filter]
  have e4 : ∑ v ∈ T, (if (v ∈ cyc b ∧ v ∉ W ∧ D x v ∧ D v x) then sk.length else 0) =
      Qx.card * sk.length := by
    rw [hQdef, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero]
  have e5 : ∑ v ∈ T, 3 * sk.length = T.card * (3 * sk.length) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [e1, e2, e3, e4, e5] at hsum
  -- the links
  have hlink : ∑ s ∈ sk.toFinset, ((N.filter (fun f => D s f)).card +
      (N.filter (fun f => D f (nx sk s))).card +
      sk.length * (if (nx (cyc b) s ∉ W ∧ D x (nx (cyc b) s) ∧ D (nx (cyc b) s) x) then 1 else 0) +
      (sk.length + 1) * ((if D s x then 1 else 0) + (if D x (nx sk s) then 1 else 0))) ≤
      ∑ s ∈ sk.toFinset, (N.card + (sk.length + 1)) := by
    apply Finset.sum_le_sum
    intro s hs
    exact hlink0 N hN s (List.mem_toFinset.mp hs)
  rw [Finset.sum_const (N.card + (sk.length + 1)), smul_eq_mul, hcard] at hlink
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hlink
  have eL3 : ∑ s ∈ sk.toFinset, sk.length *
      (if (nx (cyc b) s ∉ W ∧ D x (nx (cyc b) s) ∧ D (nx (cyc b) s) x) then 1 else 0) =
      sk.length * (sk.toFinset.filter
        (fun s => nx (cyc b) s ∉ W ∧ D x (nx (cyc b) s) ∧ D (nx (cyc b) s) x)).card := by
    rw [← Finset.mul_sum, Finset.card_filter]
  have eL4 : ∑ s ∈ sk.toFinset, (sk.length + 1) *
      ((if D s x then 1 else 0) + (if D x (nx sk s) then 1 else 0)) =
      (sk.length + 1) * arcs D x sk.toFinset := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have e := sum_nx hndS0 (fun s => if D x s then 1 else 0)
    beta_reduce at e
    rw [e]
    unfold arcs
    rw [Finset.card_filter, Finset.card_filter]
    ring
  have eL12 : ∑ s ∈ sk.toFinset, (N.filter (fun f => D s f)).card +
      ∑ s ∈ sk.toFinset, (N.filter (fun f => D f (nx sk s))).card =
      ∑ f ∈ N, arcs D f sk.toFinset := by
    have e := sum_nx hndS0 (fun s => (N.filter (fun f => D f s)).card)
    beta_reduce at e
    rw [e, ← arcs_sum_comm D sk.toFinset N, ← Finset.sum_add_distrib]
    rfl
  rw [eL3, eL4, eL12] at hlink
  -- the connectors of the deficit cycle that are joined to x both ways
  have hQ : Qx.card ≤ (sk.toFinset.filter
      (fun s => nx (cyc b) s ∉ W ∧ D x (nx (cyc b) s) ∧ D (nx (cyc b) s) x)).card := by
    apply Finset.card_le_card_of_injOn (pv (cyc b))
    · intro u hu
      have hu' : u ∈ Qx := hu
      rw [hQdef, Finset.mem_filter] at hu'
      obtain ⟨-, hub, huW, hu1, hu2⟩ := hu'
      have hL := hLb u hub huW
      have hpW : pv (cyc b) u ∈ W := adj_pv D W h.1 hGb (by omega) hub huW
      have e : nx (cyc b) (pv (cyc b) u) = u := nx_pv hGb.1 hub
      show pv (cyc b) u ∈ sk.toFinset.filter _
      rw [Finset.mem_filter, List.mem_toFinset, hmsk, e]
      exact ⟨⟨pv_mem hub, hpW⟩, huW, hu1, hu2⟩
    · intro u hu u' hu' e
      have hu1 : u ∈ Qx := hu
      have hu2 : u' ∈ Qx := hu'
      rw [hQdef, Finset.mem_filter] at hu1 hu2
      have e' := congrArg (nx (cyc b)) e
      rw [nx_pv hGb.1 hu1.2.1, nx_pv hGb.1 hu2.2.1] at e'
      exact e'
  have hQ' := Nat.mul_le_mul_left sk.length hQ
  linarith [hsum, hlink, hQ']

noncomputable def Psi (x : Fin n) (S : Finset (Fin n)) (p : ℕ) (A : Finset (Fin n)) : ℕ :=
  p * arcs D x A + ∑ v ∈ A, arcs D v S

lemma Psi_union (x : Fin n) (S : Finset (Fin n)) (p : ℕ) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) : Psi D x S p (A ∪ B) = Psi D x S p A + Psi D x S p B := by
  unfold Psi
  rw [arcs_union D x hAB, Finset.sum_union hAB]
  ring

lemma Psi_biUnion {ι : Type} (x : Fin n) (S : Finset (Fin n)) (p : ℕ) (s : Finset ι)
    (f : ι → Finset (Fin n)) (hd : (s : Set ι).PairwiseDisjoint f) :
    Psi D x S p (s.biUnion f) = ∑ i ∈ s, Psi D x S p (f i) := by
  unfold Psi
  rw [arcs_biUnion D x s f hd, Finset.sum_biUnion hd, Finset.mul_sum, Finset.sum_add_distrib]

/-- the inductive step: the standing assumptions are contradictory -/
lemma core (hirr : ∀ v, ¬ D v v) (hdeg : ∀ v ∈ W, 3 * n ≤ 2 * arcs D v Finset.univ + 3)
    (h : Ctx D W c cyc b) (hlt : ∑ i, c i ≤ W.card) : False := by
  have hs := h.2.1
  have hGC := hs.1
  have hdisj := hs.2
  have hwc := h.2.2.1
  have hcyc : ∀ i, i ≠ b → ∀ x, (∀ i, x ∉ cyc i) → x ∈ W → _ :=
    fun i hi x hx hxW => cyc_bound D W h hi hx hxW
  have hcl4 : ∀ x, (∀ i, x ∉ cyc i) → x ∈ W → ∀ T : Finset (Fin n), _ → _ :=
    fun x hx hxW T hT => claim4 D W h hx hxW T hT
  have hp1 : 1 ≤ (skel W (cyc b)).length := h.wc_pos D W b
  have hndS : (skel W (cyc b)).Nodup := skel_nodup W (hGC b).1
  have hmsk : ∀ v, v ∈ skel W (cyc b) ↔ v ∈ cyc b ∧ v ∈ W := fun v => mem_skel W
  obtain ⟨sk, hsk⟩ : ∃ sk, sk = skel W (cyc b) := ⟨_, rfl⟩
  rw [← hsk] at hcyc hcl4 hp1 hndS hmsk
  have hcard : sk.toFinset.card = sk.length := List.toFinset_card_of_nodup hndS
  have hSc : ∀ i, (cyc i).toFinset.card = (cyc i).length :=
    fun i => List.toFinset_card_of_nodup (hGC i).1
  have hSd : ∀ (s : Finset (Fin k)),
      (s : Set (Fin k)).PairwiseDisjoint (fun i => (cyc i).toFinset) := by
    intro s i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hdisj i j hij v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  obtain ⟨Cov, hCov⟩ : ∃ Cov : Finset (Fin n),
      Cov = Finset.univ.biUnion (fun i => (cyc i).toFinset) := ⟨_, rfl⟩
  have hmemCov : ∀ v, v ∈ Cov ↔ ∃ i, v ∈ cyc i := by
    intro v
    rw [hCov]
    simp
  obtain ⟨x, hxW, hxC⟩ : ∃ x, x ∈ W ∧ x ∉ Cov := by
    by_contra hall
    push Not at hall
    have hsub : W ⊆ Finset.univ.biUnion (fun i => (cyc i).toFinset ∩ W) := by
      intro v hv
      obtain ⟨i, hi⟩ := (hmemCov v).mp (hall v hv)
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hi, hv⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
      (t := fun i => (cyc i).toFinset ∩ W)
    have h3 : ∑ i, ((cyc i).toFinset ∩ W).card = ∑ i, wc W (cyc i) :=
      Finset.sum_congr rfl (fun i _ => wc_eq_card W (hGC i).1)
    have h4 : ∑ i, wc W (cyc i) + 1 = ∑ i, c i := by
      rw [← Finset.sum_congr rfl (fun i _ => hwc i), Finset.sum_add_distrib]
      simp
    omega
  have hx : ∀ i, x ∉ cyc i := fun i hi => hxC ((hmemCov x).mpr ⟨i, hi⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n),
      O = (Finset.univ.erase b).biUnion (fun i => (cyc i).toFinset) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin n), Q = (cyc b).toFinset.filter (fun v => v ∉ W) :=
    ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Finset (Fin n), R' = (Finset.univ \ Cov).erase x := ⟨_, rfl⟩
  have hCb : (cyc b).toFinset = sk.toFinset ∪ Q := by
    ext v
    rw [hQ]
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter, hmsk]
    tauto
  have hdSQ : Disjoint sk.toFinset Q := by
    rw [Finset.disjoint_left]
    intro v hv hvQ
    rw [List.mem_toFinset, hmsk] at hv
    rw [hQ, Finset.mem_filter] at hvQ
    exact hvQ.2 hv.2
  have hCovU : Cov = (cyc b).toFinset ∪ O := by
    ext v
    rw [hCov, hO, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, -, hi⟩
      by_cases hib : i = b
      · left
        rw [← hib]
        exact hi
      · right
        exact ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩, hi⟩
    · rintro (hv | ⟨i, -, hi⟩)
      · exact ⟨b, Finset.mem_univ b, hv⟩
      · exact ⟨i, Finset.mem_univ i, hi⟩
  have hdCO : Disjoint (cyc b).toFinset O := by
    rw [hO, Finset.disjoint_biUnion_right]
    intro i hi
    rw [Finset.disjoint_left]
    intro v hvb hvi
    exact hdisj b i (Finset.ne_of_mem_erase hi).symm v (List.mem_toFinset.mp hvb)
      (List.mem_toFinset.mp hvi)
  have hxR : x ∈ Finset.univ \ Cov := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, hxC⟩
  have hR : Finset.univ \ Cov = {x} ∪ R' := by
    rw [hR', ← Finset.insert_eq, Finset.insert_erase hxR]
  have hdxR : Disjoint ({x} : Finset (Fin n)) R' := by
    rw [hR', Finset.disjoint_singleton_left]
    exact Finset.notMem_erase x _
  have hU : (Finset.univ : Finset (Fin n)) = Cov ∪ (Finset.univ \ Cov) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ Cov)).symm
  have hdCR : Disjoint Cov (Finset.univ \ Cov) := Finset.disjoint_sdiff
  have hPsi : Psi D x sk.toFinset sk.length Finset.univ =
      Psi D x sk.toFinset sk.length sk.toFinset + Psi D x sk.toFinset sk.length Q +
      ∑ i ∈ Finset.univ.erase b, Psi D x sk.toFinset sk.length (cyc i).toFinset +
      (Psi D x sk.toFinset sk.length {x} + Psi D x sk.toFinset sk.length R') := by
    rw [hU, Psi_union D x _ _ hdCR, hR, Psi_union D x _ _ hdxR, hCovU, Psi_union D x _ _ hdCO,
      hCb, Psi_union D x _ _ hdSQ, hO, Psi_biUnion D x _ _ _ _ (hSd _)]
  have hn : n = sk.length + Q.card + ∑ i ∈ Finset.univ.erase b, (cyc i).length +
      (1 + R'.card) := by
    have h1 : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hU, Finset.card_union_of_disjoint hdCR, hR, Finset.card_union_of_disjoint hdxR, hCovU,
      Finset.card_union_of_disjoint hdCO, hCb, Finset.card_union_of_disjoint hdSQ, hO,
      Finset.card_biUnion (hSd _), hcard, Finset.card_singleton] at h1
    rw [Finset.sum_congr rfl (fun i _ => hSc i)] at h1
    omega
  have hdegsum : sk.length * (3 * n) ≤
      Psi D x sk.toFinset sk.length Finset.univ + 3 * sk.length := by
    have h1 : ∀ s ∈ sk.toFinset, 3 * n ≤ arcs D x Finset.univ + arcs D s Finset.univ + 3 := by
      intro s hs
      have hsW : s ∈ W := by
        rw [List.mem_toFinset, hmsk] at hs
        exact hs.2
      have h5 := hdeg s hsW
      have h6 := hdeg x hxW
      omega
    have h2 := Finset.sum_le_sum h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at h2
    rw [arcs_sum_comm D sk.toFinset Finset.univ] at h2
    unfold Psi
    linarith [h2]
  have hPx : Psi D x sk.toFinset sk.length {x} = arcs D x sk.toFinset := by
    unfold Psi
    rw [Finset.sum_singleton]
    have h0 : arcs D x {x} = 0 := by
      unfold arcs
      simp [hirr x]
    rw [h0]
    omega
  have hPS : Psi D x sk.toFinset sk.length sk.toFinset + 2 * sk.length ≤
      sk.length * arcs D x sk.toFinset + 2 * sk.length * sk.length := by
    unfold Psi
    have h1 : ∀ s ∈ sk.toFinset, arcs D s sk.toFinset + 2 ≤ 2 * sk.length := by
      intro s hs
      have h5 := arcs_le_of_mem D hirr hs
      rw [hcard] at h5
      exact h5
    have h2 := Finset.sum_le_sum h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at h2
    linarith [h2]
  have hPi : ∀ i ∈ Finset.univ.erase b, Psi D x sk.toFinset sk.length (cyc i).toFinset ≤
      3 * sk.length * (cyc i).length := by
    intro i hi
    exact hcyc i (Finset.ne_of_mem_erase hi) x hx hxW
  have hPO := Finset.sum_le_sum hPi
  rw [← Finset.mul_sum] at hPO
  have hdRQ : Disjoint R' Q := by
    rw [Finset.disjoint_left]
    intro v hv hvQ
    rw [hR', Finset.mem_erase, Finset.mem_sdiff] at hv
    rw [hQ, Finset.mem_filter, List.mem_toFinset] at hvQ
    exact hv.2.2 ((hmemCov v).mpr ⟨b, hvQ.1⟩)
  have hPT : Psi D x sk.toFinset sk.length (R' ∪ Q) + (sk.length + 1) * arcs D x sk.toFinset ≤
      3 * sk.length * (R' ∪ Q).card + sk.length * (sk.length + 1) := by
    apply hcl4 x hx hxW (R' ∪ Q)
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hv | hv
    · rw [hR', Finset.mem_erase, Finset.mem_sdiff] at hv
      exact ⟨hv.1, Or.inl (fun i hi => hv.2.2 ((hmemCov v).mpr ⟨i, hi⟩))⟩
    · rw [hQ, Finset.mem_filter, List.mem_toFinset] at hv
      exact ⟨fun e => hx b (e ▸ hv.1), Or.inr hv⟩
  rw [Psi_union D x _ _ hdRQ, Finset.card_union_of_disjoint hdRQ] at hPT
  have hn' : sk.length * (3 * n) = sk.length * (3 * (sk.length + Q.card +
      ∑ i ∈ Finset.univ.erase b, (cyc i).length + (1 + R'.card))) := by
    rw [← hn]
  linarith [hdegsum, hPsi, hPx, hPS, hPO, hPT, hn', hp1]

end moves

lemma GC.mono {D' : Fin n → Fin n → Prop} (hDD : ∀ a a', D' a a' → D a a') {c : List (Fin n)}
    (h : GC D' c) : GC D c := by
  obtain ⟨hnd, a, l, rfl, hl⟩ := h
  refine ⟨hnd, a, l, rfl, ?_⟩
  rcases hl with hl | hl
  · exact Or.inl hl
  · exact Or.inr (List.IsChain.imp (fun a a' hh => hDD a a' hh) hl)

lemma base_case_W (k : ℕ) (hk : k ≤ W.card) :
    ∃ cyc : Fin k → List (Fin n), Sys0 D cyc ∧ ∀ i, wc W (cyc i) = 1 := by
  refine ⟨fun i => [((W.equivFin.symm (Fin.castLE hk i)) : Fin n)],
    ⟨fun i => GC_singleton D _, ?_⟩, ?_⟩
  · intro i j hij v hvi hvj
    rw [List.mem_singleton] at hvi hvj
    apply hij
    have h1 : (W.equivFin.symm (Fin.castLE hk i) : Fin n) = W.equivFin.symm (Fin.castLE hk j) :=
      hvi.symm.trans hvj
    have h2 := Subtype.ext h1
    have h3 := W.equivFin.symm.injective h2
    exact Fin.castLE_injective hk h3
  · intro i
    exact wc_single_mem W (W.equivFin.symm (Fin.castLE hk i)).2

/-- If no arc joins two vertices outside `W` and every vertex of `W` has degree at least
`(3n-3)/2`, then for all `c i ≥ 1` with sum at most `|W|` there are disjoint generalized cycles
meeting `W` in exactly `c i` vertices. -/
theorem exists_sys (hirr : ∀ v, ¬ D v v) (hind : ∀ a a', D a a' → a ∈ W ∨ a' ∈ W)
    (hdeg : ∀ v ∈ W, 3 * n ≤ 2 * arcs D v Finset.univ + 3) (k : ℕ) :
    ∀ (m : ℕ) (c : Fin k → ℕ), (∀ i, 1 ≤ c i) → ∑ i, c i ≤ k + m → ∑ i, c i ≤ W.card →
      ∃ cyc : Fin k → List (Fin n), Sys0 D cyc ∧ ∀ i, wc W (cyc i) = c i := by
  intro m
  induction m with
  | zero =>
    intro c h1 hk hW
    have hall : ∀ i, c i = 1 := by
      by_contra hne
      push Not at hne
      obtain ⟨b, hb⟩ := hne
      have hb1 := h1 b
      have h2 : ∑ i, c i = c b + ∑ i ∈ Finset.univ.erase b, c i :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)).symm
      have h3 : ∑ i ∈ Finset.univ.erase b, (1 : ℕ) ≤ ∑ i ∈ Finset.univ.erase b, c i :=
        Finset.sum_le_sum fun i _ => h1 i
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_univ, Fintype.card_fin] at h3
      have hkpos : 0 < k := b.pos
      omega
    have hkW : k ≤ W.card := by
      have h2 : ∑ i : Fin k, c i = k := by simp [hall]
      omega
    obtain ⟨cyc, hs, hw⟩ := base_case_W D W k hkW
    exact ⟨cyc, hs, fun i => by rw [hw i, hall i]⟩
  | succ m ih =>
    intro c h1 hk hW
    by_cases hall : ∀ i, c i = 1
    · have hkW : k ≤ W.card := by
        have h2 : ∑ i : Fin k, c i = k := by simp [hall]
        omega
      obtain ⟨cyc, hs, hw⟩ := base_case_W D W k hkW
      exact ⟨cyc, hs, fun i => by rw [hw i, hall i]⟩
    · push Not at hall
      obtain ⟨b, hb⟩ := hall
      have hb1 := h1 b
      have hb2 : 2 ≤ c b := by omega
      by_contra hno
      have hc' : ∀ i, c i = Function.update c b (c b - 1) i + if i = b then 1 else 0 := by
        intro i
        by_cases hi : i = b
        · rw [hi, Function.update_self]
          simp
          omega
        · rw [Function.update_of_ne hi]
          simp [hi]
      have hsum : ∑ i, c i = ∑ i, Function.update c b (c b - 1) i + 1 := by
        rw [Finset.sum_congr rfl (fun i _ => hc' i), Finset.sum_add_distrib]
        simp
      obtain ⟨cyc0, hs0, hw0⟩ := ih (Function.update c b (c b - 1))
        (fun i => by
          by_cases hi : i = b
          · rw [hi, Function.update_self]
            omega
          · rw [Function.update_of_ne hi]
            exact h1 i)
        (by omega) (by omega)
      have hex : ∃ L, ∃ (cyc' : Fin k → List (Fin n)) (b' : Fin k), 2 ≤ c b' ∧ Sys0 D cyc' ∧
          (∀ i, wc W (cyc' i) + (if i = b' then 1 else 0) = c i) ∧
          ∑ i, (cyc' i).length = L :=
        ⟨_, cyc0, b, hb2, hs0, fun i => by rw [hw0 i]; exact (hc' i).symm, rfl⟩
      obtain ⟨cyc1, b1, hb1', hs1, hw1, hL1⟩ := Nat.find_spec hex
      have hmin : ∀ (cyc' : Fin k → List (Fin n)) (b' : Fin k), 2 ≤ c b' → Sys0 D cyc' →
          (∀ i, wc W (cyc' i) + (if i = b' then 1 else 0) = c i) →
          ∑ i, (cyc1 i).length ≤ ∑ i, (cyc' i).length := by
        intro cyc' b' h2 hs' hw'
        rw [hL1]
        exact Nat.find_min' hex ⟨cyc', b', h2, hs', hw', rfl⟩
      exact core D W hirr hdeg ⟨hind, hs1, hw1, hb1', h1, hno, hmin⟩ hW

/-- deleting the arcs between two vertices outside `W` does not change the degrees in `W` -/
lemma arcs_restrict {D' : Fin n → Fin n → Prop}
    (hD' : ∀ a a', D' a a' ↔ (D a a' ∧ (a ∈ W ∨ a' ∈ W))) {v : Fin n} (hv : v ∈ W) :
    arcs D' v Finset.univ = arcs D v Finset.univ := by
  have e1 : (Finset.univ.filter (fun y => D' v y)) = Finset.univ.filter (fun y => D v y) :=
    Finset.filter_congr (fun y _ => by
      rw [hD']
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hv⟩⟩)
  have e2 : (Finset.univ.filter (fun y => D' y v)) = Finset.univ.filter (fun y => D y v) :=
    Finset.filter_congr (fun y _ => by
      rw [hD']
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inr hv⟩⟩)
  unfold arcs
  rw [e1, e2]

end OMA.T0

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11668.main := by
  intro n D W hirr hdeg parts hlen hp hsum
  obtain ⟨D', hD'⟩ : ∃ D' : Fin n → Fin n → Prop,
      ∀ a a', D' a a' ↔ (D a a' ∧ (a ∈ W ∨ a' ∈ W)) := ⟨_, fun _ _ => Iff.rfl⟩
  have hirr' : ∀ v, ¬ D' v v := fun v hv => hirr v ((hD' v v).mp hv).1
  have hind' : ∀ a a', D' a a' → a ∈ W ∨ a' ∈ W := fun a a' h => ((hD' a a').mp h).2
  have hDD : ∀ a a', D' a a' → D a a' := fun a a' h => ((hD' a a').mp h).1
  have hdeg' : ∀ v ∈ W, 3 * n ≤ 2 * OMA.T0.arcs D' v Finset.univ + 3 := by
    intro v hv
    have h1 := hdeg v hv
    rw [OMA.T0.deg_eq] at h1
    have e := OMA.T0.arcs_restrict D W hD' hv
    rw [e]
    omega
  have hsum' : ∑ i : Fin parts.length, parts.get i = parts.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  obtain ⟨cyc, hs, hw⟩ := OMA.T0.exists_sys D' W hirr' hind' hdeg' parts.length parts.sum
    (fun i => parts.get i)
    (fun i => by
      have h1 := hp _ (List.get_mem parts i)
      omega)
    (by rw [hsum']; omega) (by rw [hsum']; omega)
  refine ⟨List.ofFn cyc, ?_, ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, ?_⟩
    intro i h1 h2
    have hwi := hw ⟨i, h2⟩
    have h3 : 3 ≤ parts.get ⟨i, h2⟩ := hp _ (List.get_mem parts ⟨i, h2⟩)
    have h4 : (List.ofFn cyc).get ⟨i, h1⟩ = cyc ⟨i, h2⟩ := by simp
    rw [h4]
    have hG : OMA.T0.GC D (cyc ⟨i, h2⟩) := OMA.T0.GC.mono D hDD (hs.1 ⟨i, h2⟩)
    have hle := OMA.T0.wc_le_length W (cyc ⟨i, h2⟩)
    refine ⟨OMA.T0.GC.toCycle D hG (by omega), ?_⟩
    rw [OMA.T0.wc_eq_card W hG.1]
    exact hwi
  · rw [List.pairwise_ofFn]
    intro i j hij v hvi hvj
    exact hs.2 i j (ne_of_lt hij) v hvi hvj

