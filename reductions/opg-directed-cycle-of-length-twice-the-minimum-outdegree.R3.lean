import OMAStatements.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-!
# Directed paths in a strongly connected outregular graph

We prove the requested path bound for k ≤ 4. Above this range, select k
outgoing arcs at each vertex and pass to a strongly connected component closed
under all outgoing arcs. Double counting separates the case of indegree k at
every vertex from the case with a vertex of indegree below k.

Bill Jackson, Long paths and cycles in oriented graphs (1981), proves the
balanced case by the minimum semidegree theorem. https://doi.org/10.1002/jgt.3190050204

The degree-four case was previously formalized in Rocq on October 2, 2026.
The Lean proof here uses direct seven- and eight-vertex obstruction certificates.
https://github.com/graph-theory-AI/graph-theory-rocq/blob/7000509641cf48eba1c44fca3c9e60d3d0a45071/digraph-theory/theories/applications/ck_path/ckpath_k4.v

The Rocq project also covers k = 5, 6, 7 in separate formalizations.
https://github.com/graph-theory-AI/graph-theory-rocq/tree/f76aabd6006e123be372321c41d5b6be6764f6da/digraph-theory/theories/applications/ck_path

Credit: @wchen-ai. Team notes #596872, #596905, #597068, #598273, #598327,
#601866, #601901 and #601964 develop the degree bounds and path rotations.
-/

/-! Extending short directed cycles in oriented graphs of minimum outdegree k. -/

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Every nonempty set closed under outgoing arcs contains at least `2*k+1` vertices. -/
theorem closed_set_card {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v)
    (s : Finset V) (hne : s.Nonempty)
    (closed : ∀ v ∈ s, ∀ w, G.Adj v w → w ∈ s) : 2 * k + 1 ≤ s.card := by
  classical
  let outs (v : V) := s.filter (G.Adj v)
  let ins (v : V) := s.filter (fun w => G.Adj w v)
  have bound (v : V) (hv : v ∈ s) : (outs v).card + (ins v).card + 1 ≤ s.card := by
    have dis : Disjoint (outs v) (ins v) := by
      apply Finset.disjoint_left.mpr
      intro w ho hi
      exact hor v w (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2
    have sub : outs v ∪ ins v ⊆ s.erase v := by
      intro w hw
      rcases Finset.mem_union.mp hw with ho | hi
      · obtain ⟨hs, ha⟩ := Finset.mem_filter.mp ho
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact hor v v ha ha, hs⟩
      · obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact hor v v ha ha, hs⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at h
    have he := Finset.card_erase_add_one hv
    omega
  have hsum := Finset.sum_le_sum (s := s) (fun v hv => bound v hv)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum
  have hio : (∑ v ∈ s, (ins v).card) = ∑ v ∈ s, (outs v).card := by
    simp only [ins, outs, Finset.card_filter]
    exact Finset.sum_comm
  rw [hio] at hsum
  have hlo : s.card * k ≤ ∑ v ∈ s, (outs v).card := by
    calc
      s.card * k = ∑ _v ∈ s, k := by simp [smul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        have eq : outs v = Finset.univ.filter (G.Adj v) := by
          ext w
          simp only [outs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨closed v hv w h, h⟩⟩
        simpa only [eq, outdegree] using hk v
  apply Nat.le_of_mul_le_mul_left _ hne.card_pos
  calc
    s.card * (2 * k + 1) = s.card * k + s.card * k + s.card := by ring
    _ ≤ (∑ v ∈ s, (outs v).card) + (∑ v ∈ s, (outs v).card) + s.card := by omega
    _ ≤ s.card * s.card := hsum

/-- Rotate a directed cycle to end at `i`, then append a vertex outside the cycle. -/
theorem rotate_and_extend {V : Type} (G : Digraph V) {n : ℕ} (p : Fin (n + 1) → V)
    (hinj : Function.Injective p) (cyc : ∀ j, G.Adj (p j) (p (j + 1)))
    (i : Fin (n + 1)) (w : V) (arc : G.Adj (p i) w) (fresh : w ∉ Set.range p) :
    HasDirectedPathOfLength G (n + 1) := by
  let q (j : Fin (n + 1)) := p (i - Fin.last n + j)
  have hq : Function.Injective q := fun a b h => add_left_cancel (hinj h)
  have hw : w ∉ Set.range q := fun ⟨j, h⟩ => fresh ⟨_, h⟩
  refine ⟨Fin.snoc q w, Fin.snoc_injective_iff.mpr ⟨hq, hw⟩, ?_⟩
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, q, sub_add_cancel]
    exact arc
  · rw [← Fin.castSucc_succ]
    simp only [Fin.snoc_castSucc, q]
    simpa only [add_assoc, Fin.coeSucc_eq_succ] using cyc (i - Fin.last n + r.castSucc)

/-- A directed cycle on at most `2*k` vertices yields a simple path on one more vertex. -/
theorem short_cycle_extends {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v) {n : ℕ}
    (p : Fin (n + 1) → V) (hinj : Function.Injective p)
    (cyc : ∀ j, G.Adj (p j) (p (j + 1))) (short : n < 2 * k) :
    HasDirectedPathOfLength G (n + 1) := by
  classical
  let s := Finset.univ.image p
  have mem_iff (w : V) : w ∈ s ↔ w ∈ Set.range p := by simp [s, Set.mem_range]
  by_contra noPath
  have closed : ∀ v ∈ s, ∀ w, G.Adj v w → w ∈ s := by
    intro v hv w hw
    obtain ⟨i, rfl⟩ := (mem_iff v).mp hv
    by_contra ho
    exact noPath (rotate_and_extend G p hinj cyc i w hw (fun h => ho ((mem_iff w).mpr h)))
  have hn : s.Nonempty := ⟨p 0, (mem_iff _).mpr ⟨0, rfl⟩⟩
  have bound := closed_set_card G k hor hk s hn closed
  have card : s.card = n + 1 := by
    simp [s, Finset.card_image_of_injective _ hinj]
  omega

/-- A path can be extended at its last vertex whenever an outgoing neighbour is new. -/
private theorem append_path {V : Type} (G : Digraph V) {n : ℕ} (p : Fin (n + 1) → V)
    (hinj : Function.Injective p) (harcs : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ))
    (w : V) (arc : G.Adj (p (Fin.last n)) w) (fresh : w ∉ Set.range p) :
    HasDirectedPathOfLength G (n + 1) := by
  refine ⟨Fin.snoc p w, Fin.snoc_injective_iff.mpr ⟨hinj, fresh⟩, ?_⟩
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using arc
  · rw [← Fin.castSucc_succ]
    simpa only [Fin.snoc_castSucc] using harcs r

/-- A short path with at least two arcs can be lengthened while its length is at most `k+1`. -/
theorem lengthen {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v) (hk2 : 2 ≤ k)
    {m : ℕ} (upper : m + 2 ≤ k + 1) :
    HasDirectedPathOfLength G (m + 2) → HasDirectedPathOfLength G (m + 3) := by
  classical
  rintro ⟨p, hinj, harcs⟩
  let first : Fin (m + 3) := 0
  let prev := (Fin.last (m + 1)).castSucc
  let last := Fin.last (m + 2)
  by_contra no
  by_cases back : G.Adj (p last) (p first)
  · have cyc (j : Fin (m + 3)) : G.Adj (p j) (p (j + 1)) := by
      refine Fin.lastCases ?_ (fun r => ?_) j
      · simpa [first, last] using back
      · simpa only [Fin.coeSucc_eq_succ] using harcs r
    exact no (short_cycle_extends G k hor hk p hinj cyc (by omega))
  · let s := Finset.univ.image p
    let a := Finset.univ.filter (G.Adj (p last))
    let b : Finset V := {p first, p prev, p last}
    have predArc : G.Adj (p prev) (p last) := by
      simpa [prev, last] using harcs (Fin.last (m + 1))
    have dis : Disjoint a b := by
      apply Finset.disjoint_left.mpr
      intro w hw hb
      have ha := (Finset.mem_filter.mp hw).2
      simp only [b, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact back ha
      · exact hor _ _ predArc ha
      · exact hor _ _ ha ha
    have ub : a ∪ b ⊆ s := by
      intro w hw
      rcases Finset.mem_union.mp hw with ha | hb
      · have arc := (Finset.mem_filter.mp ha).2
        by_contra outside
        apply no (append_path G p hinj harcs w arc ?_)
        rintro ⟨j, rfl⟩
        exact outside (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · simp only [b, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> apply Finset.mem_image.mpr <;> exact ⟨_, Finset.mem_univ _, rfl⟩
    have h01 : first ≠ prev := fun h => by simpa [first, prev] using congrArg Fin.val h
    have h02 : first ≠ last := fun h => by simpa [first, last] using congrArg Fin.val h
    have h12 : prev ≠ last := fun h => by simpa [prev, last] using congrArg Fin.val h
    have cb : b.card = 3 := by simp [b, hinj.ne h01, hinj.ne h02, hinj.ne h12]
    have cs : s.card = m + 3 := by simp [s, Finset.card_image_of_injective _ hinj]
    have count := Finset.card_le_card ub
    rw [Finset.card_union_of_disjoint dis, cb, cs] at count
    have lower : k ≤ a.card := hk (p last)
    omega

/-- Every finite oriented graph of minimum outdegree `k≥2` has a path with `k+2` arcs. -/
theorem outdegree_add_two {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v)
    (hk2 : 2 ≤ k) : HasDirectedPathOfLength G (k + 2) := by
  have two : HasDirectedPathOfLength G 2 := by
    obtain ⟨a⟩ := ‹Nonempty V›
    have neighbor (v : V) : ∃ w, G.Adj v w := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v by have := hk v; omega)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    obtain ⟨b, hab⟩ := neighbor a
    obtain ⟨c, hbc⟩ := neighbor b
    refine ⟨[a,b,c].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · simp
      grind [IsOriented]
    · intro i
      fin_cases i <;> assumption
  have aux (j : ℕ) : j ≤ k → HasDirectedPathOfLength G (j + 2) := by
    induction j with
    | zero => exact fun _ => two
    | succ j ih =>
      intro hj
      exact lengthen G k hor hk hk2 (by omega) (ih (by omega))
  exact aux k le_rfl

end DirectedPathBounds

namespace LocalDirectedPath

private theorem degree_conflict {n : ℕ} {R : Fin n → Fin n → Prop} [DecidableRel R]
    (v : Fin n) (allowed : Finset (Fin n)) (hc : allowed.card < 4)
    (hd : 4 ≤ (Finset.univ.filter (R v)).card) (h : ∀ w, R v w → w ∈ allowed) : False :=
  (not_lt_of_ge (hd.trans (Finset.card_le_card (fun _ hw => h _ (Finset.mem_filter.mp hw).2)))) hc


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem no_obstruction_7 (R : Fin 7 → Fin 7 → Prop) [DecidableRel R] : ¬ ((∀ a b, R a b → ¬ R b a) ∧
  (∀ a b : Fin 7, a.val + 1 = b.val → R a b) ∧
  ∀ (a b : Fin 7) (m : List (Fin 7)),
    (a :: (m ++ [b])).Perm (List.finRange 7) → (a :: (m ++ [b])).IsChain R →
    (¬ R b a) ∧ 4 ≤ (Finset.univ.filter (R b)).card ∧ ∃ w, R w a) := by
  rintro ⟨orient, spine, path⟩
  let exits (v : Fin 7) := 4 ≤ (Finset.univ.filter (R v)).card
  let enters (v : Fin 7) := ∃ w, R w v
  have c1 : R 0 1 → R 1 0 → False := by
    intro h0 h1
    exact orient 0 1 h0 h1
  have c7 : R 1 2 → R 2 1 → False := by
    intro h0 h1
    exact orient 1 2 h0 h1
  have c11 : R 1 6 → R 6 1 → False := by
    intro h0 h1
    exact orient 1 6 h0 h1
  have c12 : R 2 3 → R 3 2 → False := by
    intro h0 h1
    exact orient 2 3 h0 h1
  have c15 : R 2 6 → R 6 2 → False := by
    intro h0 h1
    exact orient 2 6 h0 h1
  have c16 : R 3 4 → R 4 3 → False := by
    intro h0 h1
    exact orient 3 4 h0 h1
  have c18 : R 3 6 → R 6 3 → False := by
    intro h0 h1
    exact orient 3 6 h0 h1
  have c20 : R 4 6 → R 6 4 → False := by
    intro h0 h1
    exact orient 4 6 h0 h1
  have c21 : R 5 6 → R 6 5 → False := by
    intro h0 h1
    exact orient 5 6 h0 h1
  have c22 : ¬ R 0 1 → False := by
    intro h0
    exact h0 (spine 0 1 (by decide))
  have c23 : ¬ R 1 2 → False := by
    intro h0
    exact h0 (spine 1 2 (by decide))
  have c24 : ¬ R 2 3 → False := by
    intro h0
    exact h0 (spine 2 3 (by decide))
  have c25 : ¬ R 3 4 → False := by
    intro h0
    exact h0 (spine 3 4 (by decide))
  have c26 : ¬ R 4 5 → False := by
    intro h0
    exact h0 (spine 4 5 (by decide))
  have c27 : ¬ R 5 6 → False := by
    intro h0
    exact h0 (spine 5 6 (by decide))
  have c48 : enters 0 → ¬ R 1 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    obtain ⟨w, hw⟩ := h0
    fin_cases w
    · exact orient 0 0 hw hw
    · exact h1 hw
    · exact h2 hw
    · exact h3 hw
    · exact h4 hw
    · exact h5 hw
    · exact h6 hw
  have c58 : exits 1 → ¬ R 1 0 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 1 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
  have c85 : exits 2 → ¬ R 2 1 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 2 {0, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
  have c109 : exits 3 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 3 {0, 1, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
  have c120 : exits 4 → ¬ R 4 0 → ¬ R 4 3 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 4 {1, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
  have c157 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c160 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {1, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c162 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {1, 2, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c163 : exits 6 → ¬ R 6 0 → ¬ R 6 4 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {1, 2, 3} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c175 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 6 [1, 2, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c176 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → ¬ enters 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 6 [1, 2, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.2
  have c177 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 6 [1, 2, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact hp.1 h6
  have c184 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 2, 3, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c186 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 2, 3, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact hp.1 h6
  have c223 : R 0 1 → R 1 2 → R 2 5 → R 5 6 → R 6 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 2, 5, 6, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c445 : R 0 1 → R 1 5 → R 5 6 → R 6 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 5, 6, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c6123 : R 3 4 → R 4 5 → R 5 6 → R 6 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 3 1 [4, 5, 6, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c7843 : R 4 5 → R 5 6 → R 6 3 → R 3 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 4 2 [5, 6, 3, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c9487 : R 5 6 → R 6 4 → R 4 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 5 3 [6, 4, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c10687 : R 6 4 → R 4 5 → R 5 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 6 3 [4, 5, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c10975 : R 1 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    exact c1 u0 h0
  have c10976 : R 2 1 → False := by
    intro h0
    have u0 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    exact c7 u0 h0
  have c10977 : R 3 2 → False := by
    intro h0
    have u0 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    exact c12 u0 h0
  have c10978 : R 4 3 → False := by
    intro h0
    have u0 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    exact c16 u0 h0
  have c10980 : R 6 5 → False := by
    intro h0
    have u0 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c21 u0 h0
  have c10981 : enters 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : ¬ R 1 0 := fun h => c10975 h
    exact c48 h0 u0 h1 h2 h3 h4 h5
  have c10987 : exits 1 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 1 0 := fun h => c10975 h
    exact c58 h0 u0 h1 h2
  have c10993 : exits 2 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 2 1 := fun h => c10976 h
    exact c85 h0 u0 h1 h2
  have c10999 : exits 3 → ¬ R 3 5 → ¬ R 3 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 3 2 := fun h => c10977 h
    exact c109 h0 u0 h1 h2
  have c11002 : exits 4 → ¬ R 4 0 → ¬ R 4 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 4 3 := fun h => c10978 h
    exact c120 h0 h1 u0 h2
  have c11012 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c157 h0 h1 h2 u0
  have c11013 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c160 h0 h1 h2 u0
  have c11014 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c162 h0 h1 h2 u0
  have c11015 : exits 6 → ¬ R 6 0 → ¬ R 6 4 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c163 h0 h1 h2 u0
  have c11022 : ¬ exits 6 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c175 u0 u1 u2 u3 u4 u5 h0
  have c11023 : ¬ enters 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c176 u0 u1 u2 u3 u4 u5 h0
  have c11024 : R 6 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c177 u0 u1 u2 u3 u4 u5 h0
  have c11025 : ¬ R 6 1 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11012 u1 u0 h0
  have c11026 : ¬ R 6 2 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11013 u1 u0 h0
  have c11027 : ¬ R 6 3 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11014 u1 u0 h0
  have c11028 : ¬ R 6 4 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11015 u1 u0 h0
  have c11029 : R 1 6 → False := by
    intro h0
    have u0 : R 6 1 := Classical.byContradiction (fun h => c11025 h)
    exact c11 h0 u0
  have c11030 : R 2 6 → False := by
    intro h0
    have u0 : R 6 2 := Classical.byContradiction (fun h => c11026 h)
    exact c15 h0 u0
  have c11031 : R 3 6 → False := by
    intro h0
    have u0 : R 6 3 := Classical.byContradiction (fun h => c11027 h)
    exact c18 h0 u0
  have c11032 : R 4 6 → False := by
    intro h0
    have u0 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    exact c20 h0 u0
  have c11033 : R 3 5 → ¬ exits 4 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u4 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    exact c184 u0 u1 u2 h0 u3 u4 h1
  have c11034 : R 3 5 → R 4 0 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u4 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    exact c186 u0 u1 u2 h0 u3 u4 h1
  have c11037 : R 2 5 → ¬ exits 4 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u3 : R 6 3 := Classical.byContradiction (fun h => c11027 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    exact c223 u0 u1 h0 u2 u3 u4 h1
  have c11049 : R 1 5 → ¬ exits 4 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u2 : R 6 2 := Classical.byContradiction (fun h => c11026 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    exact c445 u0 h0 u1 u2 u3 u4 h1
  have c11662 : R 2 0 → ¬ exits 1 → False := by
    intro h0 h1
    have u0 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u3 : R 6 2 := Classical.byContradiction (fun h => c11026 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    exact c6123 u0 u1 u2 u3 h0 u4 h1
  have c11852 : R 3 0 → ¬ exits 2 → False := by
    intro h0 h1
    have u0 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u2 : R 6 3 := Classical.byContradiction (fun h => c11027 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    exact c7843 u0 u1 u2 h0 u3 u4 h1
  have c12000 : R 4 0 → ¬ exits 3 → False := by
    intro h0 h1
    have u0 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u1 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    exact c9487 u0 u1 h0 u2 u3 u4 h1
  have c12420 : R 5 0 → ¬ exits 3 → False := by
    intro h0 h1
    have u0 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    exact c10687 u0 u1 h0 u2 u3 u4 h1
  have c12442 : R 4 0 → False := by
    intro h0
    have u0 : ¬ R 3 6 := fun h => c11031 h
    have u1 : ¬ R 3 5 := fun h => c11034 h h0
    have u2 : exits 3 := Classical.byContradiction (fun h => c12000 h0 h)
    exact c10999 u2 u1 u0
  have c12443 : exits 4 → False := by
    intro h0
    have u0 : ¬ R 4 0 := fun h => c12442 h
    have u1 : ¬ R 4 6 := fun h => c11032 h
    exact c11002 h0 u0 u1
  have c12444 : R 3 5 → False := by
    intro h0
    have u0 : ¬ exits 4 := fun h => c12443 h
    exact c11033 h0 u0
  have c12445 : R 2 5 → False := by
    intro h0
    have u0 : ¬ exits 4 := fun h => c12443 h
    exact c11037 h0 u0
  have c12446 : R 1 5 → False := by
    intro h0
    have u0 : ¬ exits 4 := fun h => c12443 h
    exact c11049 h0 u0
  have c12448 : exits 3 → False := by
    intro h0
    have u0 : ¬ R 3 5 := fun h => c12444 h
    have u1 : ¬ R 3 6 := fun h => c11031 h
    exact c10999 h0 u0 u1
  have c12449 : exits 2 → False := by
    intro h0
    have u0 : ¬ R 2 5 := fun h => c12445 h
    have u1 : ¬ R 2 6 := fun h => c11030 h
    exact c10993 h0 u0 u1
  have c12450 : exits 1 → False := by
    intro h0
    have u0 : ¬ R 1 5 := fun h => c12446 h
    have u1 : ¬ R 1 6 := fun h => c11029 h
    exact c10987 h0 u0 u1
  have c12454 : R 5 0 → False := by
    intro h0
    have u0 : ¬ exits 3 := fun h => c12448 h
    exact c12420 h0 u0
  have c12457 : R 3 0 → False := by
    intro h0
    have u0 : ¬ exits 2 := fun h => c12449 h
    exact c11852 h0 u0
  have c12459 : R 2 0 → False := by
    intro h0
    have u0 : ¬ exits 1 := fun h => c12450 h
    exact c11662 h0 u0
  have u0 : ¬ R 3 0 := fun h => c12457 h
  have u1 : ¬ R 2 0 := fun h => c12459 h
  have u2 : enters 0 := Classical.byContradiction (fun h => c11023 h)
  have u3 : ¬ R 4 0 := fun h => c12442 h
  have u4 : ¬ R 5 0 := fun h => c12454 h
  have u5 : ¬ R 6 0 := fun h => c11024 h
  exact c10981 u2 u1 u0 u3 u4 u5

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem no_obstruction_8 (R : Fin 8 → Fin 8 → Prop) [DecidableRel R] : ¬ ((∀ a b, R a b → ¬ R b a) ∧
  (∀ a b : Fin 8, a.val + 1 = b.val → R a b) ∧
  ∀ (a b : Fin 8) (m : List (Fin 8)),
    (a :: (m ++ [b])).Perm (List.finRange 8) → (a :: (m ++ [b])).IsChain R →
    (¬ R b a) ∧ 4 ≤ (Finset.univ.filter (R b)).card ∧ ∃ w, R w a) := by
  rintro ⟨orient, spine, path⟩
  let exits (v : Fin 8) := 4 ≤ (Finset.univ.filter (R v)).card
  let enters (v : Fin 8) := ∃ w, R w v
  have c1 : R 0 1 → R 1 0 → False := by
    intro h0 h1
    exact orient 0 1 h0 h1
  have c2 : R 0 2 → R 2 0 → False := by
    intro h0 h1
    exact orient 0 2 h0 h1
  have c8 : R 1 2 → R 2 1 → False := by
    intro h0 h1
    exact orient 1 2 h0 h1
  have c9 : R 1 3 → R 3 1 → False := by
    intro h0 h1
    exact orient 1 3 h0 h1
  have c10 : R 1 4 → R 4 1 → False := by
    intro h0 h1
    exact orient 1 4 h0 h1
  have c11 : R 1 5 → R 5 1 → False := by
    intro h0 h1
    exact orient 1 5 h0 h1
  have c12 : R 1 6 → R 6 1 → False := by
    intro h0 h1
    exact orient 1 6 h0 h1
  have c13 : R 1 7 → R 7 1 → False := by
    intro h0 h1
    exact orient 1 7 h0 h1
  have c14 : R 2 3 → R 3 2 → False := by
    intro h0 h1
    exact orient 2 3 h0 h1
  have c15 : R 2 4 → R 4 2 → False := by
    intro h0 h1
    exact orient 2 4 h0 h1
  have c16 : R 2 5 → R 5 2 → False := by
    intro h0 h1
    exact orient 2 5 h0 h1
  have c18 : R 2 7 → R 7 2 → False := by
    intro h0 h1
    exact orient 2 7 h0 h1
  have c19 : R 3 4 → R 4 3 → False := by
    intro h0 h1
    exact orient 3 4 h0 h1
  have c20 : R 3 5 → R 5 3 → False := by
    intro h0 h1
    exact orient 3 5 h0 h1
  have c21 : R 3 6 → R 6 3 → False := by
    intro h0 h1
    exact orient 3 6 h0 h1
  have c22 : R 3 7 → R 7 3 → False := by
    intro h0 h1
    exact orient 3 7 h0 h1
  have c23 : R 4 5 → R 5 4 → False := by
    intro h0 h1
    exact orient 4 5 h0 h1
  have c24 : R 4 6 → R 6 4 → False := by
    intro h0 h1
    exact orient 4 6 h0 h1
  have c25 : R 4 7 → R 7 4 → False := by
    intro h0 h1
    exact orient 4 7 h0 h1
  have c26 : R 5 6 → R 6 5 → False := by
    intro h0 h1
    exact orient 5 6 h0 h1
  have c27 : R 5 7 → R 7 5 → False := by
    intro h0 h1
    exact orient 5 7 h0 h1
  have c28 : R 6 7 → R 7 6 → False := by
    intro h0 h1
    exact orient 6 7 h0 h1
  have c29 : ¬ R 0 1 → False := by
    intro h0
    exact h0 (spine 0 1 (by decide))
  have c30 : ¬ R 1 2 → False := by
    intro h0
    exact h0 (spine 1 2 (by decide))
  have c31 : ¬ R 2 3 → False := by
    intro h0
    exact h0 (spine 2 3 (by decide))
  have c32 : ¬ R 3 4 → False := by
    intro h0
    exact h0 (spine 3 4 (by decide))
  have c33 : ¬ R 4 5 → False := by
    intro h0
    exact h0 (spine 4 5 (by decide))
  have c34 : ¬ R 5 6 → False := by
    intro h0
    exact h0 (spine 5 6 (by decide))
  have c35 : ¬ R 6 7 → False := by
    intro h0
    exact h0 (spine 6 7 (by decide))
  have c64 : exits 0 → ¬ R 0 2 → ¬ R 0 4 → ¬ R 0 6 → ¬ R 0 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 0 {1, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (orient 0 0 hw hw).elim
    · decide
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c66 : exits 0 → ¬ R 0 3 → ¬ R 0 4 → ¬ R 0 5 → ¬ R 0 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 0 {1, 2, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (orient 0 0 hw hw).elim
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c71 : enters 0 → ¬ R 1 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → ¬ R 7 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨w, hw⟩ := h0
    fin_cases w
    · exact orient 0 0 hw hw
    · exact h1 hw
    · exact h2 hw
    · exact h3 hw
    · exact h4 hw
    · exact h5 hw
    · exact h6 hw
    · exact h7 hw
  have c82 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 6, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
    · decide
  have c83 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 5, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · decide
  have c84 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c85 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c86 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c87 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c88 : exits 1 → ¬ R 1 0 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 3, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c89 : exits 1 → ¬ R 1 0 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c91 : exits 1 → ¬ R 1 0 → ¬ R 1 5 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c114 : exits 2 → ¬ R 2 0 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {3, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c116 : exits 2 → ¬ R 2 0 → ¬ R 2 1 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {3, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c134 : exits 2 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 7} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c135 : exits 2 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c136 : exits 2 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c137 : exits 2 → ¬ R 2 1 → ¬ R 2 5 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c147 : exits 3 → ¬ R 3 0 → ¬ R 3 1 → ¬ R 3 2 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {4, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · decide
    · decide
    · exact (h4 hw).elim
  have c158 : exits 3 → ¬ R 3 0 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {1, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c159 : exits 3 → ¬ R 3 0 → ¬ R 3 2 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {1, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c168 : exits 3 → ¬ R 3 1 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {0, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c177 : exits 3 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {0, 1, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c185 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 3 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {2, 5, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h4 hw).elim
    · decide
  have c186 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 3 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {2, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c191 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 3 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {1, 5, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h4 hw).elim
    · decide
  have c192 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 3 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {1, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c198 : exits 4 → ¬ R 4 0 → ¬ R 4 3 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {1, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c208 : exits 4 → ¬ R 4 1 → ¬ R 4 3 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {0, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c212 : exits 4 → ¬ R 4 2 → ¬ R 4 3 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {0, 1, 5} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c217 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 2 → ¬ R 5 4 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {3, 6, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · decide
  have c224 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {2, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c230 : exits 5 → ¬ R 5 0 → ¬ R 5 2 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {1, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c233 : exits 5 → ¬ R 5 0 → ¬ R 5 3 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {1, 2, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c240 : exits 5 → ¬ R 5 1 → ¬ R 5 2 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {0, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c243 : exits 5 → ¬ R 5 1 → ¬ R 5 3 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {0, 2, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c254 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 2 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {3, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c257 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 3 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {2, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c259 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 4 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {2, 3, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c263 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → ¬ R 6 3 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {1, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c268 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → ¬ R 6 4 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {1, 2, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c291 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 2 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {3, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c294 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 3 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {2, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c296 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 4 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {2, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c297 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c300 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 3 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c302 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 4 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c303 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c305 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 4 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c306 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 2, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c307 : exits 7 → ¬ R 7 0 → ¬ R 7 4 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 2, 3} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c324 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → ¬ exits 7 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 7 [1, 2, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c325 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → ¬ enters 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 7 [1, 2, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.2
  have c326 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 7 [1, 2, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c333 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 6 → R 6 7 → R 7 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 4, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c335 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 6 → R 6 7 → R 7 5 → R 5 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 4, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c336 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 7 → R 7 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 4, 7, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c338 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 7 → R 7 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 4, 7, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c351 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 7 → R 7 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 3, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c353 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 7 → R 7 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 3, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c372 : R 0 1 → R 1 2 → R 2 3 → R 3 6 → R 6 7 → R 7 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 6, 7, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c374 : R 0 1 → R 1 2 → R 2 3 → R 3 6 → R 6 7 → R 7 4 → R 4 5 → R 5 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 6, 7, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c378 : R 0 1 → R 1 2 → R 2 3 → R 3 7 → R 7 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 7, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c380 : R 0 1 → R 1 2 → R 2 3 → R 3 7 → R 7 4 → R 4 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 7, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c423 : R 0 1 → R 1 2 → R 2 4 → R 4 5 → R 5 6 → R 6 7 → R 7 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 2, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c425 : R 0 1 → R 1 2 → R 2 4 → R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 2, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c516 : R 0 1 → R 1 2 → R 2 5 → R 5 6 → R 6 7 → R 7 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 5, 6, 7, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c518 : R 0 1 → R 1 2 → R 2 5 → R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 5, 6, 7, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c594 : R 0 1 → R 1 2 → R 2 6 → R 6 7 → R 7 3 → R 3 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 6, 7, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c596 : R 0 1 → R 1 2 → R 2 6 → R 6 7 → R 7 3 → R 3 4 → R 4 5 → R 5 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 6, 7, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c606 : R 0 1 → R 1 2 → R 2 6 → R 6 7 → R 7 5 → R 5 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 6, 7, 5, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c612 : R 0 1 → R 1 2 → R 2 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 7, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c614 : R 0 1 → R 1 2 → R 2 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 7, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c641 : R 0 1 → R 1 2 → R 2 7 → R 7 4 → R 4 5 → R 5 6 → R 6 3 → R 3 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 2, 7, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c783 : R 0 1 → R 1 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 3, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c785 : R 0 1 → R 1 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 3, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c807 : R 0 1 → R 1 3 → R 3 4 → R 4 6 → R 6 7 → R 7 5 → R 5 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 3, 4, 6, 7, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1236 : R 0 1 → R 1 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 4, 5, 6, 7, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1238 : R 0 1 → R 1 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 4, 5, 6, 7, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c1503 : R 0 1 → R 1 5 → R 5 3 → R 3 4 → R 4 6 → R 6 7 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 5, 3, 4, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1674 : R 0 1 → R 1 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 5, 6, 7, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1676 : R 0 1 → R 1 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 5, 6, 7, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c1685 : R 0 1 → R 1 5 → R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 2 → R 2 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 5, 6, 7, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c1692 : R 0 1 → R 1 5 → R 5 7 → R 7 2 → R 2 3 → R 3 4 → R 4 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 5, 7, 2, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c2052 : R 0 1 → R 1 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 6, 7, 2, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c2106 : R 0 1 → R 1 6 → R 6 7 → R 7 5 → R 5 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 6, 7, 5, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c2223 : R 0 1 → R 1 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 7, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c5556 : R 0 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [3, 4, 5, 6, 7, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c8154 : R 0 4 → R 4 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [4, 5, 6, 7, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c8166 : R 0 4 → R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [4, 5, 6, 7, 3, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c10692 : R 0 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [5, 6, 7, 1, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c12486 : R 0 6 → R 6 4 → R 4 5 → R 5 7 → R 7 3 → R 3 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [6, 4, 5, 7, 3, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c12924 : R 0 6 → R 6 7 → R 7 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [6, 7, 1, 2, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c14196 : R 0 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [7, 3, 4, 5, 6, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c25716 : R 2 0 → R 0 1 → R 1 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 2 6 [0, 1, 7, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c35670 : R 3 0 → R 0 1 → R 1 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 3 2 [0, 1, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c40830 : R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 3 0 [4, 5, 6, 7, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c40832 : R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 3 1 [4, 5, 6, 7, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52620 : R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 0 → R 0 1 → R 1 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 3 [5, 6, 7, 2, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52628 : R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 1 [5, 6, 7, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52632 : R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 2 [5, 6, 7, 3, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52638 : R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 1 → R 1 2 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 0 [5, 6, 7, 3, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64292 : R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 1 [6, 7, 2, 3, 4, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64344 : R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 2 [6, 7, 3, 4, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64352 : R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 1 [6, 7, 3, 4, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64356 : R 5 6 → R 6 7 → R 7 4 → R 4 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 3 [6, 7, 4, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64388 : R 5 6 → R 6 7 → R 7 4 → R 4 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 1 [6, 7, 4, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75092 : R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 5 → R 5 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 2, 3, 4, 5, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75348 : R 6 7 → R 7 3 → R 3 4 → R 4 0 → R 0 1 → R 1 2 → R 2 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 5 [7, 3, 4, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75384 : R 6 7 → R 7 3 → R 3 4 → R 4 5 → R 5 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 2 [7, 3, 4, 5, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75392 : R 6 7 → R 7 3 → R 3 4 → R 4 5 → R 5 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 3, 4, 5, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75636 : R 6 7 → R 7 4 → R 4 5 → R 5 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 3 [7, 4, 5, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75668 : R 6 7 → R 7 4 → R 4 5 → R 5 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 4, 5, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75684 : R 6 7 → R 7 5 → R 5 0 → R 0 1 → R 1 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 4 [7, 5, 0, 1, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75812 : R 6 7 → R 7 5 → R 5 2 → R 2 3 → R 3 4 → R 4 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 5, 2, 3, 4, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c79412 : R 7 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 1 [2, 3, 4, 5, 6, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c81144 : R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 2 [3, 4, 5, 6, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c82836 : R 7 4 → R 4 5 → R 5 6 → R 6 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 3 [4, 5, 6, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c82868 : R 7 4 → R 4 5 → R 5 6 → R 6 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 1 [4, 5, 6, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c84324 : R 7 5 → R 5 6 → R 6 0 → R 0 1 → R 1 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 4 [5, 6, 0, 1, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c86004 : R 1 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c1 u0 h0
  have c86005 : R 2 1 → False := by
    intro h0
    have u0 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c8 u0 h0
  have c86006 : R 3 2 → False := by
    intro h0
    have u0 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c14 u0 h0
  have c86007 : R 4 3 → False := by
    intro h0
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c19 u0 h0
  have c86008 : R 5 4 → False := by
    intro h0
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c23 u0 h0
  have c86009 : R 6 5 → False := by
    intro h0
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c26 u0 h0
  have c86010 : R 7 6 → False := by
    intro h0
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c28 u0 h0
  have c86011 : enters 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → ¬ R 7 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c71 h0 u0 h1 h2 h3 h4 h5 h6
  have c86012 : exits 1 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c82 h0 u0 h1 h2 h3
  have c86013 : exits 1 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c83 h0 u0 h1 h2 h3
  have c86014 : exits 1 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c84 h0 u0 h1 h2 h3
  have c86015 : exits 1 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c85 h0 u0 h1 h2 h3
  have c86016 : exits 1 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c86 h0 u0 h1 h2 h3
  have c86017 : exits 1 → ¬ R 1 3 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c87 h0 u0 h1 h2 h3
  have c86018 : exits 1 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c88 h0 u0 h1 h2 h3
  have c86019 : exits 1 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c89 h0 u0 h1 h2 h3
  have c86021 : exits 1 → ¬ R 1 5 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c91 h0 u0 h1 h2 h3
  have c86024 : exits 2 → ¬ R 2 0 → ¬ R 2 4 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c114 h0 h1 u0 h2 h3
  have c86026 : exits 2 → ¬ R 2 0 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c116 h0 h1 u0 h2 h3
  have c86028 : exits 2 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c134 h0 u0 h1 h2 h3
  have c86029 : exits 2 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c135 h0 u0 h1 h2 h3
  have c86030 : exits 2 → ¬ R 2 4 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c136 h0 u0 h1 h2 h3
  have c86031 : exits 2 → ¬ R 2 5 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c137 h0 u0 h1 h2 h3
  have c86034 : exits 3 → ¬ R 3 0 → ¬ R 3 1 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c147 h0 h1 h2 u0 h3
  have c86036 : exits 3 → ¬ R 3 0 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c158 h0 h1 u0 h2 h3
  have c86037 : exits 3 → ¬ R 3 0 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c159 h0 h1 u0 h2 h3
  have c86039 : exits 3 → ¬ R 3 1 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c168 h0 h1 u0 h2 h3
  have c86041 : exits 3 → ¬ R 3 5 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c177 h0 u0 h1 h2 h3
  have c86043 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c185 h0 h1 h2 u0 h3
  have c86044 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c186 h0 h1 h2 u0 h3
  have c86045 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c191 h0 h1 h2 u0 h3
  have c86046 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c192 h0 h1 h2 u0 h3
  have c86047 : exits 4 → ¬ R 4 0 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c198 h0 h1 u0 h2 h3
  have c86050 : exits 4 → ¬ R 4 1 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c208 h0 h1 u0 h2 h3
  have c86051 : exits 4 → ¬ R 4 2 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c212 h0 h1 u0 h2 h3
  have c86052 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 2 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c217 h0 h1 h2 h3 u0
  have c86054 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c224 h0 h1 h2 u0 h3
  have c86056 : exits 5 → ¬ R 5 0 → ¬ R 5 2 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c230 h0 h1 h2 u0 h3
  have c86057 : exits 5 → ¬ R 5 0 → ¬ R 5 3 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c233 h0 h1 h2 u0 h3
  have c86059 : exits 5 → ¬ R 5 1 → ¬ R 5 2 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c240 h0 h1 h2 u0 h3
  have c86060 : exits 5 → ¬ R 5 1 → ¬ R 5 3 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c243 h0 h1 h2 u0 h3
  have c86062 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 2 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c254 h0 h1 h2 h3 u0
  have c86063 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c257 h0 h1 h2 h3 u0
  have c86064 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c259 h0 h1 h2 h3 u0
  have c86065 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → ¬ R 6 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c263 h0 h1 h2 h3 u0
  have c86067 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → ¬ R 6 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c268 h0 h1 h2 h3 u0
  have c86072 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 2 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c291 h0 h1 h2 h3 u0
  have c86073 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c294 h0 h1 h2 h3 u0
  have c86074 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c296 h0 h1 h2 h3 u0
  have c86075 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c297 h0 h1 h2 h3 u0
  have c86076 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c300 h0 h1 h2 h3 u0
  have c86077 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c302 h0 h1 h2 h3 u0
  have c86078 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c303 h0 h1 h2 h3 u0
  have c86079 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c305 h0 h1 h2 h3 u0
  have c86080 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c306 h0 h1 h2 h3 u0
  have c86081 : exits 7 → ¬ R 7 0 → ¬ R 7 4 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c307 h0 h1 h2 h3 u0
  have c86092 : ¬ exits 7 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u6 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c324 u0 u1 u2 u3 u4 u5 u6 h0
  have c86093 : ¬ enters 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u6 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c325 u0 u1 u2 u3 u4 u5 u6 h0
  have c86094 : R 7 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u6 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c326 u0 u1 u2 u3 u4 u5 u6 h0
  have c86095 : R 4 6 → R 7 5 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c333 u0 u1 u2 u3 h0 u4 h1 h2
  have c86096 : R 4 6 → R 7 5 → R 5 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c335 u0 u1 u2 u3 h0 u4 h1 h2
  have c86097 : R 4 7 → R 7 5 → ¬ exits 6 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c336 u0 u1 u2 u3 h0 h1 u4 h2
  have c86098 : R 4 7 → R 7 5 → R 6 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c338 u0 u1 u2 u3 h0 h1 u4 h2
  have c86099 : R 3 5 → R 7 4 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c351 u0 u1 u2 h0 u3 u4 h1 h2
  have c86100 : R 3 5 → R 7 4 → R 4 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c353 u0 u1 u2 h0 u3 u4 h1 h2
  have c86105 : R 3 6 → R 7 4 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c372 u0 u1 u2 h0 u3 h1 u4 h2
  have c86106 : R 3 6 → R 7 4 → R 5 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c374 u0 u1 u2 h0 u3 h1 u4 h2
  have c86107 : R 3 7 → R 7 4 → ¬ exits 6 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c378 u0 u1 u2 h0 h1 u3 u4 h2
  have c86108 : R 3 7 → R 7 4 → R 6 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c380 u0 u1 u2 h0 h1 u3 u4 h2
  have c86111 : R 2 4 → R 7 3 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c423 u0 u1 h0 u2 u3 u4 h1 h2
  have c86112 : R 2 4 → R 7 3 → R 3 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c425 u0 u1 h0 u2 u3 u4 h1 h2
  have c86135 : R 2 5 → R 7 3 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c516 u0 u1 h0 u2 u3 h1 u4 h2
  have c86136 : R 2 5 → R 7 3 → R 4 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c518 u0 u1 h0 u2 u3 h1 u4 h2
  have c86155 : R 2 6 → R 7 3 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c594 u0 u1 h0 u2 h1 u3 u4 h2
  have c86156 : R 2 6 → R 7 3 → R 5 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c596 u0 u1 h0 u2 h1 u3 u4 h2
  have c86159 : R 2 6 → R 7 5 → R 5 3 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c606 u0 u1 h0 u2 h1 h2 u3 h3
  have c86161 : R 2 7 → R 7 3 → ¬ exits 6 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c612 u0 u1 h0 h1 u2 u3 u4 h2
  have c86162 : R 2 7 → R 7 3 → R 6 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c614 u0 u1 h0 h1 u2 u3 u4 h2
  have c86170 : R 2 7 → R 7 4 → R 6 3 → R 3 0 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c641 u0 u1 h0 h1 u2 u3 h2 h3
  have c86183 : R 1 3 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c783 u0 h0 u1 u2 u3 u4 h1 h2
  have c86184 : R 1 3 → R 7 2 → R 2 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c785 u0 h0 u1 u2 u3 u4 h1 h2
  have c86191 : R 1 3 → R 4 6 → R 7 5 → R 5 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c807 u0 h0 u1 h1 u2 h2 h3 h4
  have c86295 : R 1 4 → R 7 2 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c1236 u0 h0 u1 u2 u3 h1 u4 h2
  have c86296 : R 1 4 → R 7 2 → R 3 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c1238 u0 h0 u1 u2 u3 h1 u4 h2
  have c86367 : R 1 5 → R 5 3 → R 4 6 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c1503 u0 h0 h1 u1 h2 u2 h3 h4
  have c86403 : R 1 5 → R 7 2 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1674 u0 h0 u1 u2 h1 u3 u4 h2
  have c86404 : R 1 5 → R 7 2 → R 4 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1676 u0 h0 u1 u2 h1 u3 u4 h2
  have c86406 : R 1 5 → R 7 3 → R 4 2 → R 2 0 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1685 u0 h0 u1 u2 h1 u3 h2 h3
  have c86409 : R 1 5 → R 5 7 → R 7 2 → R 4 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1692 u0 h0 h1 h2 u1 u2 h3 h4
  have c86497 : R 1 6 → R 7 2 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c2052 u0 h0 u1 h1 u2 u3 u4 h2
  have c86515 : R 1 6 → R 7 5 → R 5 2 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c2106 u0 h0 u1 h1 h2 u2 u3 h3
  have c86545 : R 1 7 → R 7 3 → R 6 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c2223 u0 h0 h1 u1 u2 u3 h2 h3
  have c87031 : R 0 3 → R 7 1 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c5556 h0 u0 u1 u2 u3 h1 u4 h2
  have c87403 : R 0 4 → R 7 1 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c8154 h0 u0 u1 u2 h1 u3 u4 h2
  have c87406 : R 0 4 → R 7 3 → R 3 1 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c8166 h0 u0 u1 u2 h1 h2 u3 h3
  have c87760 : R 0 5 → R 7 1 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c10692 h0 u0 u1 h1 u2 u3 u4 h2
  have c88063 : R 0 6 → R 6 4 → R 5 7 → R 7 3 → R 3 1 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c12486 h0 h1 u0 h2 h3 h4 u1 h5
  have c88083 : R 0 6 → R 7 1 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c12924 h0 u0 h1 u1 u2 u3 u4 h2
  have c88367 : R 0 7 → R 7 3 → R 6 1 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c14196 h0 h1 u0 u1 u2 h2 u3 h3
  have c90750 : R 2 0 → R 1 7 → R 7 3 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c25716 h0 u0 h1 h2 u1 u2 u3 h3
  have c92809 : R 3 0 → R 1 4 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c35670 h0 u0 h1 u1 u2 u3 h2 h3
  have c93833 : R 7 1 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c40830 u0 u1 u2 u3 h0 u4 h1 h2
  have c93835 : R 7 2 → R 2 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c40832 u0 u1 u2 u3 h0 h1 u4 h2
  have c96282 : R 7 2 → R 2 0 → R 1 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c52620 u0 u1 u2 h0 h1 u3 h2 h3
  have c96286 : R 7 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c52628 u0 u1 u2 h0 u3 h1 u4 h2
  have c96288 : R 7 3 → R 3 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c52632 u0 u1 u2 h0 h1 u3 u4 h2
  have c96290 : R 7 3 → R 3 1 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c52638 u0 u1 u2 h0 h1 u3 h2 h3
  have c98743 : R 7 2 → R 4 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c64292 u0 u1 h0 u2 u3 h1 u4 h2
  have c98767 : R 7 3 → R 4 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c64344 u0 u1 h0 u2 h1 u3 u4 h2
  have c98771 : R 7 3 → R 4 2 → R 2 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c64352 u0 u1 h0 u2 h1 h2 u3 h3
  have c98773 : R 7 4 → R 4 0 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c64356 u0 u1 h0 h1 u2 u3 u4 h2
  have c98789 : R 7 4 → R 4 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c64388 u0 u1 h0 h1 u2 h2 u3 h3
  have c101004 : R 7 2 → R 5 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75092 u0 h0 u1 u2 u3 h1 u4 h2
  have c101118 : R 7 3 → R 4 0 → R 2 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c75348 u0 h0 u1 h1 u2 u3 h2 h3
  have c101140 : R 7 3 → R 5 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c75384 u0 h0 u1 u2 h1 u3 u4 h2
  have c101144 : R 7 3 → R 5 2 → R 2 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75392 u0 h0 u1 u2 h1 h2 u3 h3
  have c101252 : R 7 4 → R 5 0 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c75636 u0 h0 u1 h1 u2 u3 u4 h2
  have c101268 : R 7 4 → R 5 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75668 u0 h0 u1 h1 u2 h2 u3 h3
  have c101274 : R 7 5 → R 5 0 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u2 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c75684 u0 h0 h1 u1 u2 u3 u4 h2
  have c101332 : R 7 5 → R 5 2 → R 4 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75812 u0 h0 h1 u1 u2 h2 u3 h3
  have c101956 : R 7 2 → R 6 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c79412 h0 u0 u1 u2 u3 h1 u4 h2
  have c102464 : R 7 3 → R 6 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c81144 h0 u0 u1 u2 h1 u3 u4 h2
  have c102948 : R 7 4 → R 6 0 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c82836 h0 u0 u1 h1 u2 u3 u4 h2
  have c102964 : R 7 4 → R 6 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c82868 h0 u0 u1 h1 u2 h2 u3 h3
  have c103366 : R 7 5 → R 6 0 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u2 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c84324 h0 u0 h1 u1 u2 u3 u4 h2
  have c103472 : ¬ R 4 6 → ¬ R 2 7 → R 7 3 → ¬ R 4 7 → exits 2 → exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : R 4 0 := Classical.byContradiction (fun h => c86047 h5 h h0 h3)
    have u1 : R 4 2 := Classical.byContradiction (fun h => c86051 h5 h h0 h3)
    have u2 : ¬ R 2 5 := fun h => c86136 h h2 u0
    have u3 : ¬ R 2 4 := fun h => c15 h u1
    exact c86029 h4 u3 u2 h1
  have c103473 : ¬ R 2 7 → R 7 3 → ¬ R 4 7 → R 7 5 → exits 2 → exits 3 → exits 4 → exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have u0 : ¬ R 3 7 := fun h => c22 h h1
    have u1 : ¬ R 5 7 := fun h => c27 h h3
    have u2 : R 4 6 := Classical.byContradiction (fun h => c103472 h h0 h1 h2 h4 h6)
    have u3 : ¬ R 5 0 := fun h => c86096 u2 h3 h
    have u4 : R 5 2 := Classical.byContradiction (fun h => c86056 h7 u3 h u1)
    have u5 : R 5 3 := Classical.byContradiction (fun h => c86057 h7 u3 h u1)
    have u6 : ¬ R 2 5 := fun h => c16 h u4
    have u7 : ¬ R 3 5 := fun h => c20 h u5
    have u8 : R 2 4 := Classical.byContradiction (fun h => c86029 h4 h u6 h0)
    have u9 : R 3 0 := Classical.byContradiction (fun h => c86036 h5 h u7 u0)
    exact c86112 u8 h1 u9
  have c103474 : R 4 6 → ¬ R 1 7 → ¬ R 6 0 → R 7 5 → exits 1 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have u0 : ¬ R 5 7 := fun h => c27 h h3
    have u1 : ¬ R 6 4 := fun h => c24 h0 h
    have u2 : ¬ R 5 0 := fun h => c86096 h0 h3 h
    have u3 : R 6 1 := Classical.byContradiction (fun h => c86064 h6 h2 h u1)
    have u4 : R 5 1 := Classical.byContradiction (fun h => c86054 h5 u2 h u0)
    have u5 : ¬ R 1 6 := fun h => c12 h u3
    have u6 : ¬ R 1 5 := fun h => c11 h u4
    exact c86021 h4 u6 u5 h1
  have c103475 : R 7 3 → R 7 4 → R 7 5 → exits 1 → exits 2 → exits 3 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7 h8
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 4 7 := fun h => c25 h h1
    have u3 : ¬ R 3 7 := fun h => c22 h h0
    have u4 : R 2 7 := Classical.byContradiction (fun h => c103473 h h0 u2 h2 h4 h5 h6 h7)
    have u5 : ¬ R 7 2 := fun h => c18 u4 h
    have u6 : ¬ R 6 0 := fun h => c86162 u4 h0 h
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86072 u1 u0 h u5)
    have u8 : ¬ R 1 7 := fun h => c13 h u7
    have u9 : ¬ R 4 6 := fun h => c103474 h u8 u6 h2 h3 h7 h8
    have u10 : R 4 0 := Classical.byContradiction (fun h => c86047 h6 h u9 u2)
    have u11 : R 4 1 := Classical.byContradiction (fun h => c86050 h6 h u9 u2)
    have u12 : ¬ R 3 5 := fun h => c86100 h h1 u10
    have u13 : ¬ R 1 4 := fun h => c10 h u11
    have u14 : R 3 1 := Classical.byContradiction (fun h => c86039 h5 h u12 u3)
    have u15 : R 1 3 := Classical.byContradiction (fun h => c86014 h3 h u13 u8)
    exact c9 u15 u14
  have c103476 : ¬ R 4 6 → ¬ R 1 7 → R 7 2 → ¬ R 4 7 → exits 1 → exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : R 4 0 := Classical.byContradiction (fun h => c86047 h5 h h0 h3)
    have u1 : R 4 1 := Classical.byContradiction (fun h => c86050 h5 h h0 h3)
    have u2 : ¬ R 1 5 := fun h => c86404 h h2 u0
    have u3 : ¬ R 1 4 := fun h => c10 h u1
    exact c86019 h4 u3 u2 h1
  have c103477 : R 7 4 → R 7 5 → exits 1 → exits 2 → exits 3 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 5 7 := fun h => c27 h h1
    have u3 : ¬ R 4 7 := fun h => c25 h h0
    have u4 : ¬ R 7 3 := fun h => c103475 h h0 h1 h2 h3 h4 h5 h6 h7
    have u5 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u4)
    have u6 : R 7 2 := Classical.byContradiction (fun h => c86076 u1 u0 h u4)
    have u7 : ¬ R 1 7 := fun h => c13 h u5
    have u8 : R 4 6 := Classical.byContradiction (fun h => c103476 h u7 u6 u3 h2 h5)
    have u9 : ¬ R 5 0 := fun h => c86096 u8 h1 h
    have u10 : R 6 0 := Classical.byContradiction (fun h => c103474 u8 u7 h h1 h2 h6 h7)
    have u11 : R 5 1 := Classical.byContradiction (fun h => c86054 h6 u9 h u2)
    have u12 : R 5 3 := Classical.byContradiction (fun h => c86057 h6 u9 h u2)
    have u13 : ¬ R 3 7 := fun h => c86108 h h0 u10
    have u14 : ¬ R 1 5 := fun h => c11 h u11
    have u15 : ¬ R 3 5 := fun h => c20 h u12
    have u16 : R 3 1 := Classical.byContradiction (fun h => c86039 h4 h u15 u13)
    have u17 : R 1 3 := Classical.byContradiction (fun h => c86016 h2 h u14 u7)
    exact c9 u17 u16
  have c103478 : ¬ R 1 5 → ¬ R 7 4 → exits 1 → exits 3 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 3 := Classical.byContradiction (fun h => c86079 u0 u1 h h1)
    have u3 : ¬ R 3 7 := fun h => c22 h u2
    have u4 : R 7 1 := Classical.byContradiction (fun h => c86074 u0 u1 h h1)
    have u5 : ¬ R 1 7 := fun h => c13 h u4
    have u6 : R 7 2 := Classical.byContradiction (fun h => c86077 u0 u1 h h1)
    have u7 : R 1 3 := Classical.byContradiction (fun h => c86016 h2 h h0 u5)
    have u8 : R 1 4 := Classical.byContradiction (fun h => c86019 h2 h h0 u5)
    have u9 : ¬ R 3 1 := fun h => c9 u7 h
    have u10 : ¬ R 3 0 := fun h => c86296 u8 u6 h
    exact c86034 h3 u10 u9 u3
  have c103479 : R 7 5 → exits 1 → exits 2 → exits 3 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 5 7 := fun h => c27 h h0
    have u3 : ¬ R 7 4 := fun h => c103477 h h0 h1 h2 h3 h4 h5 h6
    have u4 : R 7 1 := Classical.byContradiction (fun h => c86074 u1 u0 h u3)
    have u5 : R 7 2 := Classical.byContradiction (fun h => c86077 u1 u0 h u3)
    have u6 : R 7 3 := Classical.byContradiction (fun h => c86079 u1 u0 h u3)
    have u7 : ¬ R 1 7 := fun h => c13 h u4
    have u8 : ¬ R 2 7 := fun h => c18 h u5
    have u9 : R 4 7 := Classical.byContradiction (fun h => c103473 u8 u6 h h0 h2 h3 h4 h5)
    have u10 : ¬ R 6 0 := fun h => c86098 u9 h0 h
    have u11 : ¬ R 4 6 := fun h => c103474 h u7 u10 h0 h1 h5 h6
    have u12 : R 1 5 := Classical.byContradiction (fun h => c103478 h u3 h1 h3)
    have u13 : ¬ R 5 1 := fun h => c11 u12 h
    have u14 : ¬ R 4 0 := fun h => c86404 u12 u5 h
    have u15 : R 5 2 := Classical.byContradiction (fun h => c86059 h5 u13 h u2)
    have u16 : R 4 2 := Classical.byContradiction (fun h => c86045 h4 u14 h u11)
    have u17 : ¬ R 2 5 := fun h => c16 h u15
    have u18 : ¬ R 2 4 := fun h => c15 h u16
    exact c86029 h2 u18 u17 u8
  have c103480 : R 1 5 → ¬ R 7 5 → exits 2 → exits 4 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 4 := Classical.byContradiction (fun h => c86081 u0 u1 h h1)
    have u3 : ¬ R 4 7 := fun h => c25 h u2
    have u4 : R 7 2 := Classical.byContradiction (fun h => c86078 u0 u1 h h1)
    have u5 : ¬ R 2 7 := fun h => c18 h u4
    have u6 : R 7 3 := Classical.byContradiction (fun h => c86080 u0 u1 h h1)
    have u7 : ¬ R 4 0 := fun h => c86404 h0 u4 h
    have u8 : R 4 2 := Classical.byContradiction (fun h => c86046 h3 u7 h u3)
    have u9 : ¬ R 2 4 := fun h => c15 h u8
    have u10 : ¬ R 2 0 := fun h => c86406 h0 u6 u8 h
    exact c86024 h2 u10 u9 u5
  have c103481 : exits 1 → exits 2 → exits 6 → exits 3 → exits 4 → exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ R 7 5 := fun h => c103479 h h0 h1 h3 h4 h5 h2
    have u3 : R 7 1 := Classical.byContradiction (fun h => c86075 u0 u1 h u2)
    have u4 : R 7 2 := Classical.byContradiction (fun h => c86078 u0 u1 h u2)
    have u5 : R 7 3 := Classical.byContradiction (fun h => c86080 u0 u1 h u2)
    have u6 : ¬ R 1 7 := fun h => c13 h u3
    have u7 : ¬ R 3 7 := fun h => c22 h u5
    have u8 : ¬ R 1 5 := fun h => c103480 h u2 h1 h4
    have u9 : R 1 3 := Classical.byContradiction (fun h => c86016 h0 h u8 u6)
    have u10 : R 1 4 := Classical.byContradiction (fun h => c86019 h0 h u8 u6)
    have u11 : ¬ R 3 1 := fun h => c9 u9 h
    have u12 : ¬ R 3 0 := fun h => c86296 u10 u4 h
    exact c86034 h3 u12 u11 u7
  have c103482 : R 7 2 → ¬ exits 1 → False := by
    intro h0 h1
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ R 2 0 := fun h => c93835 h0 h h1
    have u3 : ¬ R 3 0 := fun h => c96286 h0 h h1
    have u4 : ¬ R 4 0 := fun h => c98743 h0 h h1
    have u5 : ¬ R 5 0 := fun h => c101004 h0 h h1
    have u6 : ¬ R 6 0 := fun h => c101956 h0 h h1
    exact c86011 u0 u2 u3 u4 u5 u6 u1
  have c103483 : ¬ R 3 0 → ¬ R 7 2 → exits 3 → exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 5 := Classical.byContradiction (fun h => c86078 u0 u1 h1 h)
    have u3 : ¬ R 5 7 := fun h => c27 h u2
    have u4 : R 7 3 := Classical.byContradiction (fun h => c86076 u0 u1 h1 h)
    have u5 : ¬ R 3 7 := fun h => c22 h u4
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86077 u0 u1 h1 h)
    have u7 : R 3 6 := Classical.byContradiction (fun h => c86037 h2 h0 h u5)
    have u8 : R 3 5 := Classical.byContradiction (fun h => c86036 h2 h0 h u5)
    have u9 : ¬ R 5 0 := fun h => c86106 u7 u6 h
    have u10 : ¬ R 5 3 := fun h => c20 u8 h
    exact c86057 h3 u9 u10 u3
  have c103484 : exits 2 → exits 3 → exits 6 → exits 5 → exits 4 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ exits 1 := fun h => c103481 h h0 h2 h1 h4 h3
    have u3 : ¬ R 7 2 := fun h => c103482 h u2
    have u4 : R 7 3 := Classical.byContradiction (fun h => c86076 u0 u1 u3 h)
    have u5 : R 7 4 := Classical.byContradiction (fun h => c86077 u0 u1 u3 h)
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86078 u0 u1 u3 h)
    have u7 : ¬ R 4 7 := fun h => c25 h u5
    have u8 : R 2 7 := Classical.byContradiction (fun h => c103473 h u4 u7 u6 h0 h1 h4 h3)
    have u9 : ¬ R 6 0 := fun h => c86162 u8 u4 h
    have u10 : R 3 0 := Classical.byContradiction (fun h => c103483 h u3 h1 h3)
    have u11 : ¬ R 6 2 := fun h => c102964 u5 h u10 u2
    have u12 : ¬ R 6 3 := fun h => c86170 u8 u5 h u10
    exact c86065 h2 u9 u11 u12
  have c103485 : ¬ R 7 2 → ¬ exits 2 → exits 3 → exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : R 7 3 := Classical.byContradiction (fun h => c86076 u1 u0 h0 h)
    have u3 : R 3 0 := Classical.byContradiction (fun h => c103483 h h0 h2 h3)
    exact c96288 u2 u3 h1
  have c103486 : R 3 0 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 1 3 := fun h => c86183 h h1 h2
    have u3 : exits 1 := Classical.byContradiction (fun h => c103482 h1 h)
    have u4 : ¬ R 1 4 := fun h => c92809 h0 h h1 h2
    have u5 : ¬ R 7 3 := fun h => c96288 h h0 h2
    have u6 : R 1 7 := Classical.byContradiction (fun h => c86014 u3 u2 u4 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u5)
    exact c13 u6 u7
  have c103487 : ¬ R 7 3 → ¬ R 1 3 → R 7 2 → exits 4 → exits 5 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 h2 h)
    have u3 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 h0 h)
    have u4 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 h0 h)
    have u5 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h h0)
    have u6 : ¬ R 4 7 := fun h => c25 h u3
    have u7 : ¬ R 5 7 := fun h => c27 h u4
    have u8 : ¬ R 1 7 := fun h => c13 h u5
    have u9 : R 4 6 := Classical.byContradiction (fun h => c103476 h u8 h2 u6 u2 h3)
    have u10 : R 1 5 := Classical.byContradiction (fun h => c86016 u2 h1 h u8)
    have u11 : ¬ R 5 0 := fun h => c86096 u9 u4 h
    have u12 : ¬ R 5 1 := fun h => c11 u10 h
    exact c86054 h4 u11 u12 u7
  have c103488 : exits 3 → exits 4 → exits 6 → exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ exits 2 := fun h => c103484 h h0 h2 h3 h1
    have u3 : R 7 2 := Classical.byContradiction (fun h => c103485 h u2 h0 h3)
    have u4 : ¬ R 1 3 := fun h => c86183 h u3 u2
    have u5 : ¬ R 3 0 := fun h => c103486 h u3 u2
    have u6 : R 7 3 := Classical.byContradiction (fun h => c103487 h u4 u3 h1 h3)
    have u7 : ¬ R 3 7 := fun h => c22 h u6
    have u8 : ¬ R 4 0 := fun h => c98767 u6 h u2
    have u9 : ¬ R 5 0 := fun h => c101140 u6 h u2
    have u10 : ¬ R 6 0 := fun h => c102464 u6 h u2
    have u11 : R 3 6 := Classical.byContradiction (fun h => c86037 h0 u5 h u7)
    have u12 : R 3 1 := Classical.byContradiction (fun h => c86034 h0 u5 h u7)
    have u13 : R 3 5 := Classical.byContradiction (fun h => c86036 h0 u5 h u7)
    have u14 : R 2 0 := Classical.byContradiction (fun h => c86011 u0 h u5 u8 u9 u10 u1)
    have u15 : ¬ R 6 3 := fun h => c21 u11 h
    have u16 : ¬ R 0 4 := fun h => c87406 h u6 u12 u2
    have u17 : ¬ R 5 3 := fun h => c20 u13 h
    have u18 : ¬ R 0 2 := fun h => c2 h u14
    have u19 : exits 0 := Classical.byContradiction (fun h => c96290 u6 u12 u14 h)
    have u20 : R 6 4 := Classical.byContradiction (fun h => c86067 h2 u10 u15 h)
    have u21 : R 6 1 := Classical.byContradiction (fun h => c86063 h2 u10 h u15)
    have u22 : R 5 7 := Classical.byContradiction (fun h => c86057 h3 u9 u17 h)
    have u23 : ¬ R 0 6 := fun h => c88063 h u20 u22 u6 u12 u2
    have u24 : ¬ R 0 7 := fun h => c88367 h u6 u21 u2
    exact c64 u19 u18 u16 u23 u24
  have c103489 : ¬ exits 2 → R 7 2 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : ¬ exits 3 := fun h => c103488 h h2 h4 h3
    have u1 : ¬ R 1 4 := fun h => c86295 h h1 u0
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 h1 h)
    have u3 : ¬ R 1 3 := fun h => c86183 h h1 h0
    have u4 : R 7 3 := Classical.byContradiction (fun h => c103487 h u3 h1 h2 h3)
    have u5 : R 1 7 := Classical.byContradiction (fun h => c86014 u2 u3 u1 h)
    have u6 : R 1 6 := Classical.byContradiction (fun h => c86013 u2 u3 u1 h)
    have u7 : ¬ R 6 0 := fun h => c102464 u4 h h0
    have u8 : ¬ R 6 2 := fun h => c86545 u5 u4 h h0
    have u9 : ¬ R 6 1 := fun h => c12 u6 h
    exact c86062 h4 u7 u9 u8
  have c103490 : R 7 3 → exits 2 → R 7 2 → ¬ exits 3 → exits 5 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : ¬ R 1 4 := fun h => c86295 h h2 h3
    have u1 : exits 1 := Classical.byContradiction (fun h => c103482 h2 h)
    have u2 : ¬ R 2 7 := fun h => c18 h h2
    have u3 : ¬ R 2 4 := fun h => c86111 h h0 h3
    have u4 : R 2 0 := Classical.byContradiction (fun h => c86024 h1 h u3 u2)
    have u5 : R 2 5 := Classical.byContradiction (fun h => c86029 h1 u3 h u2)
    have u6 : R 2 6 := Classical.byContradiction (fun h => c86030 h1 u3 h u2)
    have u7 : ¬ R 1 3 := fun h => c96282 h2 u4 h h3
    have u8 : ¬ R 5 2 := fun h => c16 u5 h
    have u9 : ¬ R 5 0 := fun h => c86156 u6 h0 h
    have u10 : R 1 5 := Classical.byContradiction (fun h => c86012 u1 u7 u0 h)
    have u11 : R 5 1 := Classical.byContradiction (fun h => c86052 h4 u9 h u8)
    exact c11 u10 u11
  have c103491 : R 7 2 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ exits 3 := fun h => c103488 h h1 h3 h2
    have u3 : exits 1 := Classical.byContradiction (fun h => c103482 h0 h)
    have u4 : exits 2 := Classical.byContradiction (fun h => c103489 h h0 h1 h2 h3)
    have u5 : ¬ R 7 3 := fun h => c103490 h u4 h0 u2 h2
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 u5 h)
    have u7 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 u5 h)
    have u8 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u5)
    have u9 : ¬ R 4 7 := fun h => c25 h u6
    have u10 : ¬ R 6 0 := fun h => c102948 u6 h u2
    have u11 : ¬ R 1 7 := fun h => c13 h u8
    have u12 : R 4 6 := Classical.byContradiction (fun h => c103476 h u11 h0 u9 u3 h1)
    exact c103474 u12 u11 u10 u7 u3 h2 h3
  have c103492 : exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u3 : ¬ exits 3 := fun h => c103488 h h0 h2 h1
    have u4 : ¬ R 7 2 := fun h => c103491 h h0 h1 h2
    have u5 : R 7 3 := Classical.byContradiction (fun h => c86076 u2 u1 u4 h)
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86077 u2 u1 u4 h)
    have u7 : R 7 5 := Classical.byContradiction (fun h => c86078 u2 u1 u4 h)
    have u8 : R 7 1 := Classical.byContradiction (fun h => c86072 u2 u1 h u4)
    have u9 : ¬ R 4 7 := fun h => c25 h u6
    have u10 : ¬ R 4 0 := fun h => c98773 u6 h u3
    have u11 : ¬ R 5 0 := fun h => c101252 u6 h u3
    have u12 : ¬ R 6 0 := fun h => c102948 u6 h u3
    have u13 : ¬ R 1 7 := fun h => c13 h u8
    have u14 : R 4 6 := Classical.byContradiction (fun h => c86047 h0 u10 h u9)
    have u15 : R 4 2 := Classical.byContradiction (fun h => c86046 h0 u10 h u9)
    have u16 : ¬ exits 1 := fun h => c103474 u14 u13 u12 u7 h h1 h2
    have u17 : ¬ R 2 0 := fun h => c98771 u5 u15 h u16
    have u18 : ¬ R 3 0 := fun h => c98789 u6 u15 h u16
    exact c86011 u0 u17 u18 u10 u11 u12 u1
  have c103493 : ¬ R 7 2 → ¬ exits 4 → exits 5 → False := by
    intro h0 h1 h2
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u3 : R 7 3 := Classical.byContradiction (fun h => c86076 u0 u1 h0 h)
    have u4 : R 7 4 := Classical.byContradiction (fun h => c86077 u0 u1 h0 h)
    have u5 : R 7 5 := Classical.byContradiction (fun h => c86078 u0 u1 h0 h)
    have u6 : R 7 1 := Classical.byContradiction (fun h => c86072 u0 u1 h h0)
    have u7 : ¬ R 5 7 := fun h => c27 h u5
    have u8 : ¬ R 5 0 := fun h => c101274 u5 h h1
    have u9 : ¬ R 6 0 := fun h => c103366 u5 h h1
    have u10 : ¬ R 1 7 := fun h => c13 h u6
    have u11 : R 5 1 := Classical.byContradiction (fun h => c86054 h2 u8 h u7)
    have u12 : R 5 2 := Classical.byContradiction (fun h => c86056 h2 u8 h u7)
    have u13 : ¬ R 1 5 := fun h => c11 h u11
    have u14 : ¬ R 1 6 := fun h => c86515 h u5 u12 h1
    have u15 : ¬ exits 1 := fun h => c86021 h u13 u14 u10
    have u16 : ¬ R 2 0 := fun h => c101144 u3 u12 h u15
    have u17 : ¬ R 3 0 := fun h => c101268 u4 u12 h u15
    have u18 : ¬ R 4 0 := fun h => c101332 u5 u12 h u15
    exact c86011 u2 u16 u17 u18 u8 u9 u1
  have c103494 : ¬ R 1 7 → ¬ R 3 7 → ¬ R 1 5 → R 7 2 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 1 := Classical.byContradiction (fun h => c103482 h3 h)
    have u1 : R 1 3 := Classical.byContradiction (fun h => c86016 u0 h h2 h0)
    have u2 : R 1 4 := Classical.byContradiction (fun h => c86019 u0 h h2 h0)
    have u3 : ¬ R 3 1 := fun h => c9 u1 h
    have u4 : exits 3 := Classical.byContradiction (fun h => c86295 u2 h3 h)
    have u5 : ¬ R 3 0 := fun h => c86296 u2 h3 h
    exact c86034 u4 u5 u3 h1
  have c103495 : R 7 3 → ¬ exits 4 → exits 5 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103493 h h1 h2)
    have u3 : ¬ R 1 5 := fun h => c86403 h u2 h1
    have u4 : exits 1 := Classical.byContradiction (fun h => c103482 u2 h)
    have u5 : ¬ R 2 7 := fun h => c18 h u2
    have u6 : ¬ R 3 7 := fun h => c22 h h0
    have u7 : ¬ R 2 5 := fun h => c86135 h h0 h1
    have u8 : R 1 7 := Classical.byContradiction (fun h => c103494 h u6 u3 u2)
    have u9 : ¬ R 7 1 := fun h => c13 u8 h
    have u10 : R 7 5 := Classical.byContradiction (fun h => c86075 u1 u0 u9 h)
    have u11 : ¬ R 5 7 := fun h => c27 h u10
    have u12 : ¬ R 5 0 := fun h => c101274 u10 h h1
    have u13 : R 5 2 := Classical.byContradiction (fun h => c86056 h2 u12 h u11)
    have u14 : R 5 3 := Classical.byContradiction (fun h => c86057 h2 u12 h u11)
    have u15 : ¬ R 1 6 := fun h => c86515 h u10 u13 h1
    have u16 : ¬ R 2 6 := fun h => c86159 h u10 u14 h1
    have u17 : R 1 3 := Classical.byContradiction (fun h => c86015 u4 h u3 u15)
    have u18 : ¬ exits 2 := fun h => c86031 h u7 u16 u5
    exact c86183 u17 u2 u18
  have c103496 : ¬ exits 4 → exits 5 → False := by
    intro h0 h1
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103493 h h0 h1)
    have u3 : exits 1 := Classical.byContradiction (fun h => c103482 u2 h)
    have u4 : ¬ R 1 5 := fun h => c86403 h u2 h0
    have u5 : ¬ R 7 3 := fun h => c103495 h h0 h1
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86080 u0 u1 u5 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86073 u0 u1 h u5)
    have u8 : ¬ R 5 7 := fun h => c27 h u6
    have u9 : ¬ R 5 0 := fun h => c101274 u6 h h0
    have u10 : ¬ R 1 7 := fun h => c13 h u7
    have u11 : R 5 2 := Classical.byContradiction (fun h => c86056 h1 u9 h u8)
    have u12 : R 1 6 := Classical.byContradiction (fun h => c86021 u3 u4 h u10)
    exact c86515 u12 u6 u11 h0
  have c103497 : exits 5 → exits 6 → False := by
    intro h0 h1
    have u0 : ¬ exits 4 := fun h => c103492 h h0 h1
    exact c103496 u0 h0
  have c103498 : R 7 2 → ¬ exits 4 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 h0 h)
    have u3 : ¬ R 1 6 := fun h => c86497 h h0 h2
    have u4 : ¬ R 1 5 := fun h => c86403 h h0 h1
    have u5 : R 1 7 := Classical.byContradiction (fun h => c86021 u2 u4 u3 h)
    have u6 : R 1 3 := Classical.byContradiction (fun h => c86015 u2 h u4 u3)
    have u7 : R 1 4 := Classical.byContradiction (fun h => c86018 u2 h u4 u3)
    have u8 : ¬ R 7 1 := fun h => c13 u5 h
    have u9 : ¬ R 3 1 := fun h => c9 u6 h
    have u10 : exits 3 := Classical.byContradiction (fun h => c86295 u7 h0 h)
    have u11 : ¬ R 3 0 := fun h => c86296 u7 h0 h
    have u12 : R 7 3 := Classical.byContradiction (fun h => c86073 u1 u0 u8 h)
    have u13 : R 3 7 := Classical.byContradiction (fun h => c86034 u10 u11 u9 h)
    exact c22 u13 u12
  have c103499 : ¬ exits 4 → ¬ exits 5 → False := by
    intro h0 h1
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u3 : ¬ R 7 2 := fun h => c103498 h h0 h1
    have u4 : R 7 3 := Classical.byContradiction (fun h => c86076 u2 u1 u3 h)
    have u5 : R 7 4 := Classical.byContradiction (fun h => c86077 u2 u1 u3 h)
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86078 u2 u1 u3 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86072 u2 u1 h u3)
    have u8 : ¬ R 3 7 := fun h => c22 h u4
    have u9 : ¬ R 2 6 := fun h => c86155 h u4 h1
    have u10 : ¬ R 2 5 := fun h => c86135 h u4 h0
    have u11 : ¬ R 3 6 := fun h => c86105 h u5 h1
    have u12 : ¬ R 3 5 := fun h => c86099 h u5 h0
    have u13 : ¬ R 5 0 := fun h => c101274 u6 h h0
    have u14 : ¬ R 6 0 := fun h => c103366 u6 h h0
    have u15 : ¬ R 0 5 := fun h => c87760 h u7 h0
    have u16 : ¬ R 0 6 := fun h => c88083 h u7 h1
    have u17 : ¬ exits 3 := fun h => c86041 h u12 u11 u8
    have u18 : ¬ R 2 4 := fun h => c86111 h u4 u17
    have u19 : ¬ R 4 0 := fun h => c98773 u5 h u17
    have u20 : ¬ R 0 4 := fun h => c87403 h u7 u17
    have u21 : ¬ exits 2 := fun h => c86028 h u18 u10 u9
    have u22 : ¬ R 3 0 := fun h => c96288 u4 h u21
    have u23 : ¬ R 0 3 := fun h => c87031 h u7 u21
    have u24 : R 2 0 := Classical.byContradiction (fun h => c86011 u0 h u22 u19 u13 u14 u1)
    have u25 : ¬ exits 0 := fun h => c66 h u23 u20 u15 u16
    exact c93833 u7 u24 u25
  have c103500 : ¬ R 7 2 → ¬ exits 5 → False := by
    intro h0 h1
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 4 := Classical.byContradiction (fun h => c103499 h h1)
    have u3 : R 7 3 := Classical.byContradiction (fun h => c86076 u1 u0 h0 h)
    have u4 : R 7 4 := Classical.byContradiction (fun h => c86077 u1 u0 h0 h)
    have u5 : R 7 5 := Classical.byContradiction (fun h => c86078 u1 u0 h0 h)
    have u6 : ¬ R 2 6 := fun h => c86155 h u3 h1
    have u7 : ¬ R 4 7 := fun h => c25 h u4
    have u8 : ¬ R 4 6 := fun h => c86095 h u5 h1
    have u9 : R 4 0 := Classical.byContradiction (fun h => c86047 u2 h u8 u7)
    have u10 : R 4 2 := Classical.byContradiction (fun h => c86051 u2 h u8 u7)
    have u11 : exits 2 := Classical.byContradiction (fun h => c98767 u3 u9 h)
    have u12 : ¬ R 2 5 := fun h => c101118 u3 u9 h h1
    have u13 : ¬ R 2 4 := fun h => c15 h u10
    exact c86028 u11 u13 u12 u6
  have c103501 : exits 2 → ¬ R 4 6 → R 7 3 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 6 := fun h => c86155 h h2 h3
    have u1 : R 7 2 := Classical.byContradiction (fun h => c103500 h h3)
    have u2 : ¬ R 2 7 := fun h => c18 h u1
    have u3 : exits 4 := Classical.byContradiction (fun h => c103499 h h3)
    have u4 : R 2 5 := Classical.byContradiction (fun h => c86031 h0 h u0 u2)
    have u5 : R 2 4 := Classical.byContradiction (fun h => c86030 h0 h u0 u2)
    have u6 : ¬ R 4 0 := fun h => c86136 u4 h2 h
    have u7 : ¬ R 4 2 := fun h => c15 u5 h
    exact c86045 u3 u6 u7 h1
  have c103502 : ¬ R 4 6 → R 7 3 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 7 2 := Classical.byContradiction (fun h => c103500 h h2)
    have u1 : ¬ R 1 6 := fun h => c86497 h u0 h2
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 u0 h)
    have u3 : exits 4 := Classical.byContradiction (fun h => c103499 h h2)
    have u4 : ¬ exits 2 := fun h => c103501 h h0 h1 h2
    have u5 : ¬ R 1 3 := fun h => c86183 h u0 u4
    have u6 : ¬ R 4 0 := fun h => c98767 h1 h u4
    have u7 : R 1 4 := Classical.byContradiction (fun h => c86013 u2 u5 h u1)
    have u8 : R 4 1 := Classical.byContradiction (fun h => c86043 u3 u6 h h0)
    exact c10 u7 u8
  have c103503 : R 7 3 → ¬ exits 5 → False := by
    intro h0 h1
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103500 h h1)
    have u3 : ¬ R 1 6 := fun h => c86497 h u2 h1
    have u4 : exits 1 := Classical.byContradiction (fun h => c103482 u2 h)
    have u5 : exits 4 := Classical.byContradiction (fun h => c103499 h h1)
    have u6 : ¬ R 3 7 := fun h => c22 h h0
    have u7 : R 4 6 := Classical.byContradiction (fun h => c103502 h h0 h1)
    have u8 : ¬ R 7 5 := fun h => c86095 u7 h h1
    have u9 : R 7 1 := Classical.byContradiction (fun h => c86075 u1 u0 h u8)
    have u10 : ¬ R 1 7 := fun h => c13 h u9
    have u11 : R 1 5 := Classical.byContradiction (fun h => c103494 u10 u6 h u2)
    have u12 : R 1 3 := Classical.byContradiction (fun h => c86017 u4 h u3 u10)
    have u13 : ¬ exits 2 := fun h => c103480 u11 u8 h u5
    exact c86183 u12 u2 u13
  have c103504 : ¬ exits 5 → False := by
    intro h0
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 4 := Classical.byContradiction (fun h => c103499 h h0)
    have u3 : R 7 2 := Classical.byContradiction (fun h => c103500 h h0)
    have u4 : exits 1 := Classical.byContradiction (fun h => c103482 u3 h)
    have u5 : ¬ R 7 3 := fun h => c103503 h h0
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 u5 h)
    have u7 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 u5 h)
    have u8 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u5)
    have u9 : ¬ R 4 7 := fun h => c25 h u6
    have u10 : ¬ R 4 6 := fun h => c86095 h u7 h0
    have u11 : ¬ R 1 7 := fun h => c13 h u8
    exact c103476 u10 u11 u3 u9 u4 u2
  have c103505 : exits 6 → False := by
    intro h0
    have u0 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    exact c103497 u0 h0
  have c103506 : ¬ exits 4 → False := by
    intro h0
    have u0 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    exact c103496 h0 u0
  have c103507 : ¬ R 7 3 → False := by
    intro h0
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    have u3 : ¬ exits 6 := fun h => c103505 h
    have u4 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    have u5 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 h0 h)
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 h0 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h h0)
    have u8 : R 7 2 := Classical.byContradiction (fun h => c86076 u1 u0 h h0)
    have u9 : R 1 3 := Classical.byContradiction (fun h => c103487 h0 h u8 u2 u4)
    have u10 : ¬ R 3 7 := fun h => c86107 h u5 u3
    have u11 : ¬ R 5 7 := fun h => c27 h u6
    have u12 : ¬ R 1 7 := fun h => c13 h u7
    have u13 : ¬ R 2 7 := fun h => c18 h u8
    have u14 : exits 2 := Classical.byContradiction (fun h => c86183 u9 u8 h)
    have u15 : ¬ R 2 0 := fun h => c86184 u9 u8 h
    have u16 : R 1 5 := Classical.byContradiction (fun h => c103494 u12 u10 h u8)
    have u17 : R 2 5 := Classical.byContradiction (fun h => c86026 u14 u15 h u13)
    have u18 : ¬ R 5 1 := fun h => c11 u16 h
    have u19 : ¬ R 5 2 := fun h => c16 u17 h
    exact c86059 u4 u18 u19 u11
  have c103508 : R 3 7 → False := by
    intro h0
    have u0 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    exact c22 h0 u0
  have c103509 : R 2 7 → False := by
    intro h0
    have u0 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    have u1 : ¬ exits 6 := fun h => c103505 h
    exact c86161 h0 u0 u1
  have c103510 : exits 2 → R 7 5 → False := by
    intro h0 h1
    have u0 : ¬ exits 6 := fun h => c103505 h
    have u1 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    have u2 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    have u3 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    have u4 : ¬ R 2 7 := fun h => c103509 h
    have u5 : ¬ R 4 7 := fun h => c86097 h h1 u0
    have u6 : ¬ R 5 7 := fun h => c27 h h1
    have u7 : R 4 6 := Classical.byContradiction (fun h => c103472 h u4 u2 u5 h0 u1)
    have u8 : ¬ exits 3 := fun h => c103473 u4 u2 u5 h1 h0 h u1 u3
    have u9 : ¬ R 5 0 := fun h => c86096 u7 h1 h
    have u10 : ¬ R 2 4 := fun h => c86111 h u2 u8
    have u11 : R 5 2 := Classical.byContradiction (fun h => c86056 u3 u9 h u6)
    have u12 : R 2 5 := Classical.byContradiction (fun h => c86029 h0 u10 h u4)
    exact c16 u12 u11
  have c103511 : R 7 5 → False := by
    intro h0
    have u0 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u3 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    have u4 : ¬ exits 6 := fun h => c103505 h
    have u5 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    have u6 : ¬ R 5 7 := fun h => c27 h h0
    have u7 : ¬ R 4 7 := fun h => c86097 h h0 u4
    have u8 : ¬ exits 2 := fun h => c103510 h h0
    have u9 : ¬ R 3 0 := fun h => c96288 u5 h u8
    have u10 : ¬ R 4 0 := fun h => c98767 u5 h u8
    have u11 : ¬ R 5 0 := fun h => c101140 u5 h u8
    have u12 : ¬ R 6 0 := fun h => c102464 u5 h u8
    have u13 : R 4 6 := Classical.byContradiction (fun h => c86047 u0 u10 h u7)
    have u14 : R 4 1 := Classical.byContradiction (fun h => c86044 u0 u10 h u7)
    have u15 : R 4 2 := Classical.byContradiction (fun h => c86046 u0 u10 h u7)
    have u16 : R 2 0 := Classical.byContradiction (fun h => c86011 u2 h u9 u10 u11 u12 u1)
    have u17 : R 5 2 := Classical.byContradiction (fun h => c86056 u3 u11 h u6)
    have u18 : ¬ R 1 4 := fun h => c10 h u14
    have u19 : ¬ R 1 7 := fun h => c90750 u16 h u5 u4
    have u20 : exits 1 := Classical.byContradiction (fun h => c98771 u5 u15 u16 h)
    have u21 : ¬ R 1 3 := fun h => c86191 h u13 h0 u17 u8
    exact c86014 u20 u21 u18 u19
  have c103512 : ¬ R 7 1 → False := by
    intro h0
    have u0 : ¬ R 7 5 := fun h => c103511 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 7 0 := fun h => c86094 h
    exact c86075 u1 u2 h0 u0
  have c103513 : ¬ R 7 2 → False := by
    intro h0
    have u0 : ¬ R 7 5 := fun h => c103511 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 7 0 := fun h => c86094 h
    exact c86078 u1 u2 h0 u0
  have c103514 : ¬ R 7 4 → False := by
    intro h0
    have u0 : ¬ R 7 5 := fun h => c103511 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 7 0 := fun h => c86094 h
    exact c86081 u1 u2 h0 u0
  have c103515 : R 1 7 → False := by
    intro h0
    have u0 : R 7 1 := Classical.byContradiction (fun h => c103512 h)
    exact c13 h0 u0
  have c103517 : ¬ exits 1 → False := by
    intro h0
    have u0 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    exact c103482 u0 h0
  have c103518 : R 4 7 → False := by
    intro h0
    have u0 : R 7 4 := Classical.byContradiction (fun h => c103514 h)
    exact c25 h0 u0
  have c103519 : ¬ R 1 5 → False := by
    intro h0
    have u0 : ¬ R 1 7 := fun h => c103515 h
    have u1 : ¬ R 3 7 := fun h => c103508 h
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    exact c103494 u0 u1 h0 u2
  have c103520 : ¬ R 4 6 → False := by
    intro h0
    have u0 : ¬ R 1 7 := fun h => c103515 h
    have u1 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    have u2 : ¬ R 4 7 := fun h => c103518 h
    have u3 : exits 1 := Classical.byContradiction (fun h => c103517 h)
    have u4 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    exact c103476 h0 u0 u1 u2 u3 u4
  have c103521 : R 5 1 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    exact c11 u0 h0
  have c103523 : R 5 7 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    have u1 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    have u2 : R 4 6 := Classical.byContradiction (fun h => c103520 h)
    have u3 : ¬ exits 6 := fun h => c103505 h
    exact c86409 u0 h0 u1 u2 u3
  have c103524 : exits 2 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    have u1 : ¬ R 7 5 := fun h => c103511 h
    have u2 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    exact c103480 u0 u1 h0 u2
  have c103525 : R 5 3 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    have u1 : R 4 6 := Classical.byContradiction (fun h => c103520 h)
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    have u3 : ¬ exits 2 := fun h => c103524 h
    exact c86367 u0 h0 u1 u2 u3
  have u0 : ¬ R 5 3 := fun h => c103525 h
  have u1 : ¬ R 5 1 := fun h => c103521 h
  have u2 : exits 5 := Classical.byContradiction (fun h => c103504 h)
  have u3 : ¬ R 5 7 := fun h => c103523 h
  exact c86060 u2 u1 u0 u3

end LocalDirectedPath

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- A uniform path bound can be realized using only vertices with a predecessor. -/
theorem path_on_nonsources (n : ℕ)
    (base : ∀ (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) [DecidableRel H.Adj],
      IsOriented H → (∀ w, 4 ≤ outdegree H w) → HasDirectedPathOfLength H n)
    {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v) :
    ∃ p : Fin (n + 1) → V, Function.Injective p ∧
      (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) ∧ ∀ i, ∃ u, G.Adj u (p i) := by
  classical
  let U := {w : V // ∃ u, G.Adj u w}
  let : Fintype U := Fintype.ofFinite U
  let : Nonempty U := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v by have := deg v; omega)
    exact ⟨⟨w, v, (Finset.mem_filter.mp hw).2⟩⟩
  let H : Digraph U := ⟨fun a b => G.Adj a.val b.val⟩
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hdeg (v : U) : 4 ≤ outdegree H v := by
    have heq : outdegree H v = outdegree G v.val := by
      apply Finset.card_nbij (fun w : U => w.val)
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · exact Subtype.val_injective.injOn
      · intro w hw
        have arc := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, v.val, arc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, arc⟩, rfl⟩
    exact heq ▸ deg v.val
  obtain ⟨p, inj, arcs⟩ := base U H (fun a b => hor a.val b.val) hdeg
  exact ⟨fun i => (p i).val, Subtype.val_injective.comp inj, arcs, fun i => (p i).property⟩

end DirectedPathBounds

namespace DirectedPathBounds

theorem order_of_chain {n : ℕ} {R : Fin (n + 1) → Fin (n + 1) → Prop}
    (a b : Fin (n + 1)) (m : List (Fin (n + 1)))
    (hperm : (a :: (m ++ [b])).Perm (List.finRange (n + 1)))
    (chain : (a :: (m ++ [b])).IsChain R) :
    ∃ q : Fin (n + 1) → Fin (n + 1), Function.Bijective q ∧ q 0 = a ∧
      q (Fin.last n) = b ∧ ∀ i : Fin n, R (q i.castSucc) (q i.succ) := by
  let l := a :: (m ++ [b])
  have len : l.length = n + 1 := hperm.length_eq.trans List.length_finRange
  have nd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
  let q (i : Fin (n + 1)) := l[i.val]'(len.symm ▸ i.isLt)
  have inj : Function.Injective q := by
    intro i j h
    exact Fin.ext ((List.Nodup.getElem_inj_iff nd).mp h)
  refine ⟨q, ⟨inj, Finite.surjective_of_injective inj⟩, rfl, ?_, ?_⟩
  · have hb : l.getLast (by simp [l]) = b := by
      change ((a :: m) ++ [b]).getLast _ = b
      simp
    have ix : l.length - 1 = n := by omega
    simpa only [List.getLast_eq_getElem, ix, q, Fin.val_last] using hb
  · intro i
    exact (List.isChain_iff_getElem.mp chain) i.val (by change i.val + 1 < l.length; omega)

end DirectedPathBounds

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

private theorem prepend_path {V : Type} (G : Digraph V) {n : ℕ} (p : Fin (n + 1) → V)
    (inj : Function.Injective p) (arcs : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ))
    (w : V) (arc : G.Adj w (p 0)) (fresh : w ∉ Set.range p) :
    HasDirectedPathOfLength G (n + 1) := by
  refine ⟨Fin.cons w p, Fin.cons_injective_iff.mpr ⟨fresh, inj⟩, ?_⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using arc
  · rw [Fin.castSucc_succ]
    simpa only [Fin.cons_succ] using arcs i

/-- If a short path cannot be lengthened, restricting the graph to its vertices
gives the finite obstruction ruled out by the exhaustive certificates. -/
private theorem obstruction_of_path {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v)
    {n : ℕ} (short : n < 8) (p : Fin (n+1) → V) (inj : Function.Injective p)
    (arcs : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ))
    (predecessors : ∀ i, ∃ v, G.Adj v (p i)) (no : ¬ HasDirectedPathOfLength G (n+1)) :
    ((∀ a b, (fun i j : Fin (n+1) => G.Adj (p i) (p j)) a b → ¬ (fun i j : Fin (n+1) => G.Adj (p i) (p j)) b a) ∧
  (∀ a b : Fin (n+1), a.val + 1 = b.val → (fun i j : Fin (n+1) => G.Adj (p i) (p j)) a b) ∧
  ∀ (a b : Fin (n+1)) (m : List (Fin (n+1))),
    (a :: (m ++ [b])).Perm (List.finRange (n+1)) → (a :: (m ++ [b])).IsChain (fun i j : Fin (n+1) => G.Adj (p i) (p j)) →
    (¬ (fun i j : Fin (n+1) => G.Adj (p i) (p j)) b a) ∧ 4 ≤ (Finset.univ.filter ((fun i j : Fin (n+1) => G.Adj (p i) (p j)) b)).card ∧ ∃ w, (fun i j : Fin (n+1) => G.Adj (p i) (p j)) w a) := by
  classical
  refine ⟨fun i j => hor (p i) (p j), ?_, ?_⟩
  · intro a b h
    let i : Fin n := ⟨a.val, by have := b.isLt; omega⟩
    have ha : i.castSucc = a := Fin.ext rfl
    have hb : i.succ = b := Fin.ext h
    simpa only [ha,hb] using arcs i
  · intro a b m perm chain
    obtain ⟨q,hq,qa,qb,hchain⟩ := order_of_chain a b m perm chain
    let r : Fin (n+1) → V := p ∘ q
    have hr : Function.Injective r := inj.comp hq.1
    have harc (i : Fin n) : G.Adj (r i.castSucc) (r i.succ) := hchain i
    have start : r 0 = p a := congrArg p qa
    have last : r (Fin.last n) = p b := congrArg p qb
    constructor
    · intro back
      have cyc (i : Fin (n+1)) : G.Adj (r i) (r (i+1)) := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.last_add_one, last, start] using back
        · simpa only [Fin.coeSucc_eq_succ] using harc j
      exact no (short_cycle_extends G 4 hor deg r hr cyc short)
    constructor
    · have contained (w : V) (hw : G.Adj (p b) w) : w ∈ Set.range r := by
        by_contra fresh
        exact no (append_path G r hr harc w (last.symm ▸ hw) fresh)
      have eq : (Finset.univ.filter (fun j => G.Adj (p b) (p j))).card = outdegree G (p b) := by
        apply Finset.card_nbij p
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · exact inj.injOn
        · intro w hw
          have arc := (Finset.mem_filter.mp hw).2
          obtain ⟨j,hj⟩ := contained w arc
          have hx : G.Adj (p b) (r j) := hj.symm ▸ arc
          exact ⟨q j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hj⟩
      exact eq.symm ▸ deg (p b)
    · obtain ⟨w, hw⟩ := predecessors a
      have inside : w ∈ Set.range r := by
        by_contra fresh
        exact no (prepend_path G r hr harc w (start.symm ▸ hw) fresh)
      obtain ⟨i,rfl⟩ := inside
      exact ⟨q i,hw⟩

private theorem improve_four {n : ℕ} (short : n < 8)
    (cert : ∀ (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R], ¬ ((∀ a b, R a b → ¬ R b a) ∧
  (∀ a b : Fin (n+1), a.val + 1 = b.val → R a b) ∧
  ∀ (a b : Fin (n+1)) (m : List (Fin (n+1))),
    (a :: (m ++ [b])).Perm (List.finRange (n+1)) → (a :: (m ++ [b])).IsChain R →
    (¬ R b a) ∧ 4 ≤ (Finset.univ.filter (R b)).card ∧ ∃ w, R w a))
    (base : ∀ (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) [DecidableRel H.Adj],
      IsOriented H → (∀ w, 4 ≤ outdegree H w) → HasDirectedPathOfLength H n)
    (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v) : HasDirectedPathOfLength G (n+1) := by
  obtain ⟨p, inj, arc, preds⟩ := path_on_nonsources n base G hor deg
  by_contra no
  exact cert _ (obstruction_of_path G hor deg short p inj arc preds no)

/-- Every finite nonempty oriented graph of minimum outdegree at least four has a simple
path of eight edges. -/
theorem outdegree_four {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v) :
    HasDirectedPathOfLength G 8 := by
  apply improve_four (n := 7) (by decide) LocalDirectedPath.no_obstruction_8 _ V G hor deg
  apply improve_four (n := 6) (by decide) LocalDirectedPath.no_obstruction_7
  intro W _ _ D _ ho hd
  exact outdegree_add_two D 4 ho hd (by decide)

end DirectedPathBounds

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- At minimum outdegree three, a five-edge path can be chosen with an incoming
arc at its first vertex by restricting to the vertices that have a predecessor. -/
theorem five_path_with_predecessor {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hor : IsOriented G) (hk : ∀ v, 3 ≤ outdegree G v) :
    ∃ p : Fin 6 → V, Function.Injective p ∧
      (∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ)) ∧ ∃ u, G.Adj u (p 0) := by
  classical
  let U := {w : V // ∃ u, G.Adj u w}
  let : Fintype U := Fintype.ofFinite U
  let : Nonempty U := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v by have := hk v; omega)
    exact ⟨⟨w, v, (Finset.mem_filter.mp hw).2⟩⟩
  let H : Digraph U := ⟨fun a b => G.Adj a.val b.val⟩
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hdeg (v : U) : 3 ≤ outdegree H v := by
    have heq : outdegree H v = outdegree G v.val := by
      apply Finset.card_nbij (fun w : U => w.val)
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · exact Subtype.val_injective.injOn
      · intro w hw
        have arc := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, v.val, arc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, arc⟩, rfl⟩
    exact heq ▸ hk v.val
  obtain ⟨p, inj, arcs⟩ := outdegree_add_two H 3 (fun a b => hor a.val b.val) hdeg (by decide)
  exact ⟨fun i => (p i).val, Subtype.val_injective.comp inj, arcs, (p 0).property⟩

end DirectedPathBounds

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

variable {V : Type} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- In a putative counterexample, the last vertex of each five-edge path points to
the three middle vertices. -/
private theorem endpoint (hor : IsOriented G) (deg : ∀ v, 3 ≤ outdegree G v)
    (no : ¬ HasDirectedPathOfLength G 6) {a b c d e f : V} (nd : [a,b,c,d,e,f].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f) :
    ¬ G.Adj f a ∧ G.Adj f b ∧ G.Adj f c ∧ G.Adj f d := by
  classical
  have back : ¬ G.Adj f a := by
    intro fa
    let p : Fin 6 → V := [a,b,c,d,e,f].get
    have cyc (i : Fin 6) : G.Adj (p i) (p (i+1)) := by fin_cases i <;> assumption
    exact no (short_cycle_extends G 3 hor deg p (List.nodup_iff_injective_get.mp nd) cyc (by decide))
  let A := Finset.univ.filter (G.Adj f)
  have sub : A ⊆ ({b,c,d} : Finset V) := by
    intro w hw
    have fw := (Finset.mem_filter.mp hw).2
    by_contra h
    have outside : w ∉ [a,b,c,d,e,f] := by
      simp at h ⊢
      grind [IsOriented]
    apply no
    refine ⟨[a,b,c,d,e,f,w].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · simpa using nd.concat outside
    · intro i
      fin_cases i <;> assumption
  have hsize : ({b,c,d} : Finset V).card ≤ A.card := by
    have hdeg : 3 ≤ A.card := deg f
    calc
      _ ≤ ({c,d} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({d} : Finset V).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ A.card := by simpa using hdeg
  have eq := Finset.eq_of_subset_of_card_le sub hsize
  have mem (v : V) (h : v ∈ ({b,c,d} : Finset V)) : G.Adj f v :=
    (Finset.mem_filter.mp (eq.symm ▸ h : v ∈ A)).2
  exact ⟨back, mem b (by simp), mem c (by simp), mem d (by simp)⟩

/-- A five-edge path starting at a vertex with a predecessor yields a six-edge path. -/
theorem six_of_five {p : Fin 6 → V} (inj : Function.Injective p)
    (chain : ∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ)) (pred : ∃ u, G.Adj u (p 0))
    (hor : IsOriented G) (deg : ∀ v, 3 ≤ outdegree G v) : HasDirectedPathOfLength G 6 := by
  classical
  by_contra no
  obtain ⟨u, hu⟩ := pred
  have nd (l : List (Fin 6)) (hl : l.Nodup) : (l.map p).Nodup := hl.map inj
  have nd0 := nd [0,1,2,3,4,5] (by decide)
  have h01 : G.Adj (p 0) (p 1) := chain 0
  have h12 : G.Adj (p 1) (p 2) := chain 1
  have h23 : G.Adj (p 2) (p 3) := chain 2
  have h34 : G.Adj (p 3) (p 4) := chain 3
  have h45 : G.Adj (p 4) (p 5) := chain 4
  obtain ⟨n50,h51,h52,h53⟩ := endpoint hor deg no (a := p 0) (b := p 1) (c := p 2)
    (d := p 3) (e := p 4) (f := p 5) nd0 h01 h12 h23 h34 h45
  have inside : u ∈ [p 0,p 1,p 2,p 3,p 4,p 5] := by
    by_contra fresh
    apply no
    refine ⟨[u,p 0,p 1,p 2,p 3,p 4,p 5].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fresh,nd0⟩
    · intro i
      fin_cases i <;> assumption
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hor _ _ hu hu
  · exact hor _ _ h01 hu
  · have force := endpoint hor deg no (a := p 3) (b := p 4) (c := p 5) (d := p 2)
        (e := p 0) (f := p 1) (nd [3,4,5,2,0,1] (by decide)) h34 h45 h52 hu h01
    exact hor _ _ h51 force.2.2.1
  · have force := endpoint hor deg no (a := p 4) (b := p 5) (c := p 2) (d := p 3)
        (e := p 0) (f := p 1) (nd [4,5,2,3,0,1] (by decide)) h45 h52 h23 hu h01
    exact hor _ _ h51 force.2.1
  · have first := endpoint hor deg no (a := p 5) (b := p 1) (c := p 2) (d := p 3)
        (e := p 4) (f := p 0) (nd [5,1,2,3,4,0] (by decide)) h51 h12 h23 h34 hu
    have second := endpoint hor deg no (a := p 5) (b := p 3) (c := p 4) (d := p 0)
        (e := p 1) (f := p 2) (nd [5,3,4,0,1,2] (by decide)) h53 h34 hu h01 h12
    exact hor _ _ first.2.2.1 second.2.2.2
  · exact n50 hu

end DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree in
theorem DirectedPathBounds.outdegree_three {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hor : IsOriented G)
    (deg : ∀ v, 3 ≤ outdegree G v) : HasDirectedPathOfLength G 6 := by
  obtain ⟨p, inj, arcs, pred⟩ := five_path_with_predecessor G hor deg
  exact six_of_five inj arcs pred hor deg

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Jackson's minimum semidegree theorem restricted to strongly connected regular graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    5 ≤ k → IsOriented G → (∀ x y, Relation.ReflTransGen G.Adj x y) →
    (∀ x, outdegree G x = k) →
    (∀ x, (Finset.univ.filter (fun y => G.Adj y x)).card = k) →
    HasDirectedPathOfLength G (2 * k)

/-- The remaining strongly connected outregular case has a vertex of indegree below k. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    5 ≤ k → IsOriented G → (∀ x y, Relation.ReflTransGen G.Adj x y) →
    (∀ x, outdegree G x = k) →
    (∃ x, (Finset.univ.filter (fun y => G.Adj y x)).card < k) →
    HasDirectedPathOfLength G (2 * k)

/-- A walk starting in a forward-closed set lifts to its induced digraph. -/
theorem reach_inside {V : Type} (A : V → V → Prop) (s : Finset V)
    (closed : ∀ {x y}, x ∈ s → A x y → y ∈ s) {x y : V}
    (hx : x ∈ s) (hxy : Relation.ReflTransGen A x y) :
    ∃ hy : y ∈ s, Relation.ReflTransGen (fun a b : ↥s => A a.val b.val) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | refl => exact ⟨hx, .refl⟩
  | tail h hstep ih =>
    obtain ⟨hp, path⟩ := ih
    exact ⟨closed hp hstep, path.tail hstep⟩

/-- Minimize the cardinality of a forward reachable set. Every vertex in it reaches the
same set, so it is a nonempty strongly connected component closed under outgoing arcs. -/
theorem sink_component {V : Type} [Fintype V] [Nonempty V] (A : V → V → Prop) :
    ∃ s : Finset V, s.Nonempty ∧ (∀ {x y}, x ∈ s → A x y → y ∈ s) ∧
      ∀ x y : ↥s, Relation.ReflTransGen (fun a b : ↥s => A a.val b.val) x y := by
  classical
  let reach (x : V) := Finset.univ.filter (Relation.ReflTransGen A x)
  have mem (x y : V) : y ∈ reach x ↔ Relation.ReflTransGen A x y := by simp [reach]
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ (fun x => (reach x).card)
    Finset.univ_nonempty
  have closed {x y : V} (hx : x ∈ reach z) (hxy : A x y) : y ∈ reach z :=
    (mem z y).2 (((mem z x).1 hx).tail hxy)
  refine ⟨reach z, ⟨z, (mem z z).2 .refl⟩, fun hx hxy => closed hx hxy, ?_⟩
  intro x y
  have sub : reach x.val ⊆ reach z := fun w hw =>
    (mem z w).2 (((mem z x.val).1 x.property).trans ((mem x.val w).1 hw))
  have eq := Finset.eq_of_subset_of_card_le sub (hz x.val (Finset.mem_univ _))
  have hy : y.val ∈ reach x.val := eq.symm ▸ y.property
  exact (reach_inside A (reach z) closed x.property ((mem _ _).1 hy)).choose_spec

/-- Count the same arcs at their head and their tail. -/
theorem balanced {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hout : ∀ v, outdegree G v = k)
    (hin : ∀ v, k ≤ (Finset.univ.filter (fun u => G.Adj u v)).card) :
    ∀ v, (Finset.univ.filter (fun u => G.Adj u v)).card = k := by
  have count : (∑ _v : V, k) = ∑ v : V, (Finset.univ.filter (fun u => G.Adj u v)).card := by
    calc
      (∑ _v : V, k) = ∑ v : V, outdegree G v := by simp [hout]
      _ = _ := by simp only [outdegree, Finset.card_filter]; exact Finset.sum_comm
  intro v
  exact ((Finset.sum_eq_sum_iff_of_le (fun u _ => hin u)).mp count v (Finset.mem_univ _)).symm

private theorem large (h1 : H1) (h2 : H2) {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 5 ≤ k) (hor : IsOriented G)
    (hdeg : ∀ v, k ≤ outdegree G v) : HasDirectedPathOfLength G (2 * k) := by
  classical
  choose outgoing included hcard using fun u =>
    Finset.exists_subset_card_eq (s := Finset.univ.filter (G.Adj u)) (hdeg u)
  let K : Digraph V := ⟨fun u v => v ∈ outgoing u⟩
  have lift_arc {u v : V} (h : K.Adj u v) : G.Adj u v := (Finset.mem_filter.mp (included u h)).2
  obtain ⟨s, ⟨v, hv⟩, closed, strong⟩ := sink_component K.Adj
  let : Nonempty ↥s := ⟨⟨v, hv⟩⟩
  let D : Digraph ↥s := ⟨fun x y => K.Adj x.val y.val⟩
  have oriented : IsOriented D := fun x y hxy hyx =>
    hor x.val y.val (lift_arc hxy) (lift_arc hyx)
  have regular (x : ↥s) : outdegree D x = k := by
    rw [← hcard x.val]
    apply Finset.card_bij (fun (y : ↥s) _ => y.val)
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      exact ⟨⟨y, closed x.property hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have path : HasDirectedPathOfLength D (2 * k) := by
    by_cases all_in : ∀ x : ↥s, k ≤ (Finset.univ.filter (fun y => D.Adj y x)).card
    · exact h1 _ D k hk oriented strong regular (balanced D k regular all_in)
    · push Not at all_in
      exact h2 _ D k hk oriented strong regular all_in
  obtain ⟨p, injective, arcs⟩ := path
  exact ⟨fun i => (p i).val, Subtype.val_injective.comp injective, fun i => lift_arc (arcs i)⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree.main := by
  intro h1 h2 V _ _ G _ k hor hdeg
  by_cases hk : 5 ≤ k
  · exact large h1 h2 G k hk hor hdeg
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · obtain ⟨a⟩ := ‹Nonempty V›
    exact ⟨fun _ => a, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      Fin.elim0⟩
  · have nextVertex (v : V) : ∃ w, G.Adj v w := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v from hdeg v)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨b, hab⟩ := nextVertex a
    obtain ⟨c, hbc⟩ := nextVertex b
    refine ⟨[a,b,c].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · simp
      grind [IsOriented]
    · intro i
      fin_cases i <;> assumption
  · exact DirectedPathBounds.outdegree_add_two G 2 hor hdeg (by decide)
  · exact DirectedPathBounds.outdegree_three G hor hdeg
  · exact DirectedPathBounds.outdegree_four G hor hdeg

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3
