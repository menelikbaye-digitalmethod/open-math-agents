import OMAReductions.R_mo_460794_R1
import Mathlib

-- Step mo-460794.R1.H1: hypothesis H1 of reduction mo-460794.R1
-- Credit: @t1c1
-- Thomason's lollipop theorem with one exceptional vertex. A Hamiltonian cycle is a bijection p from
-- Fin (m + 3) whose cyclically consecutive values are adjacent. Hamiltonian paths that start with the
-- first edge of the cycle are moved by reversing the part after a position j whose vertex is adjacent
-- to the last vertex. The move is an involution without fixed points, so the pairs (path, position)
-- cancel in ZMod 2. For a path whose last vertex has odd degree, the number of positions has the
-- parity of whether the path closes up. Hence the closing paths are even in number, and there is a
-- second cyclic arrangement q. Relabelling the cycle along q gives a cycle with an edge outside C.

-- A list of naturals, each at least one, has sum at least its length.
theorem OMA.Lolli.length_le_sum_map {α : Type} (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) (l : List α) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := hf a
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

-- If moreover some entry is at least two, the sum exceeds the length.
theorem OMA.Lolli.length_lt_sum_map {α : Type} (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) (l : List α)
    (h : ∃ a ∈ l, 2 ≤ f a) : l.length < (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    obtain ⟨b, hb, hb2⟩ := h
    have ha := hf a
    rcases List.mem_cons.mp hb with hba | hb'
    · rw [hba] at hb2
      have := OMA.Lolli.length_le_sum_map f hf l
      omega
    · have := ih ⟨b, hb', hb2⟩
      omega

-- Adding one in `Fin (n + 3)` when there is no wrap-around.
theorem OMA.Lolli.fin_add_one_eq {n : ℕ} (a b : Fin (n + 3)) (h : a.val + 1 = b.val) :
    a + 1 = b := by
  apply Fin.ext
  have h1 : ((1 : Fin (n + 3)) : ℕ) = 1 := Fin.val_one (n + 1)
  rw [Fin.val_add, h1, h]
  exact Nat.mod_eq_of_lt b.isLt

-- A cyclic arrangement all of whose consecutive pairs are edges of the cycle
-- parametrized by `p`, and which agrees with `p` at positions 0 and 1, equals `p`.
theorem OMA.Lolli.eq_of_consecutive_mem {V : Type} {m : ℕ} (E : Sym2 V → Prop)
    (p q : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (hq : ∀ i : Fin (m + 3), E s(q i, q (i + 1)))
    (h0 : q 0 = p 0) (h1 : q 1 = p 1) : q = p := by
  have key : ∀ n : ℕ, ∀ i : Fin (m + 3), i.val = n → q i = p i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have h01 : n = 0 ∨ n = 1 := by omega
        rcases h01 with h | h
        · have hi0 : i = 0 := Fin.ext (by rw [hi, h, Fin.val_zero])
          rw [hi0]; exact h0
        · have hi1 : i = 1 := Fin.ext (by rw [hi, h]; exact (Fin.val_one (m + 1)).symm)
          rw [hi1]; exact h1
      · obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
        have hi2 : t + 2 < m + 3 := hi ▸ i.isLt
        obtain ⟨j, hjv⟩ : ∃ j : Fin (m + 3), j.val = t := ⟨⟨t, by omega⟩, rfl⟩
        obtain ⟨j1, hj1v⟩ : ∃ j1 : Fin (m + 3), j1.val = t + 1 := ⟨⟨t + 1, by omega⟩, rfl⟩
        have hj : j + 1 = j1 := OMA.Lolli.fin_add_one_eq j j1 (by omega)
        have hj1 : j1 + 1 = i := OMA.Lolli.fin_add_one_eq j1 i (by omega)
        have qj : q j = p j := ih t (by omega) j hjv
        have qj1 : q j1 = p j1 := ih (t + 1) (by omega) j1 hj1v
        have hE := hq j1
        rw [hj1, qj1] at hE
        obtain ⟨l, hl⟩ := (hp _).mp hE
        rcases Sym2.eq_iff.mp hl with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hl1 : j1 = l := p.injective ha
          rw [hb, ← hl1, hj1]
        · have h3 : j1 = l + 1 := p.injective ha
          have h4 : l = j := add_right_cancel (h3.symm.trans hj.symm)
          have h5 : q i = q j := by rw [hb, h4, qj]
          have h6 : i = j := q.injective h5
          have h7 : i.val = j.val := congrArg Fin.val h6
          omega
  exact Equiv.ext fun i => key i.val i rfl

-- Relabel a cycle along a permutation that sends its edges to edges of `G`.
theorem OMA.Lolli.exists_relabel {V : Type} (G : SimpleGraph V) {v₀ : V}
    (C : G.Walk v₀ v₀) (hC : C.IsCycle) (σ : V ≃ V)
    (hσ : ∀ a b, s(a, b) ∈ C.edges → G.Adj (σ a) (σ b)) :
    ∃ D : G.Walk (σ v₀) (σ v₀), D.IsCycle ∧ D.edges = C.edges.map (Sym2.map σ) := by
  have hH : ∀ e, e ∈ C.edges →
      e ∈ (SimpleGraph.fromEdgeSet {e | e ∈ C.edges}).edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨he, fun hd => G.not_isDiag_of_mem_edgeSet (C.edges_subset_edgeSet he) hd⟩
  let φ : SimpleGraph.fromEdgeSet {e | e ∈ C.edges} →g G :=
    { toFun := σ
      map_rel' := fun {a b} hab => hσ a b (show s(a, b) ∈ C.edges ∧ a ≠ b from hab).1 }
  have hφ : Function.Injective φ := σ.injective
  refine ⟨(C.transfer _ hH).map φ, (hC.transfer hH).map hφ, ?_⟩
  rw [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_transfer]
  rfl

theorem OMA.Lolli.heavy_of_second {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = m + 3) (G : SimpleGraph V) {v₀ : V}
    (C : G.Walk v₀ v₀) (hC : C.IsHamiltonianCycle)
    (p q : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, e ∈ C.edges ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (hq : ∀ i : Fin (m + 3), G.Adj (q i) (q (i + 1)))
    (h0 : q 0 = p 0) (h1 : q 1 = p 1) (hne : q ≠ p) :
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum := by
  have hσp : ∀ i, (p.symm.trans q) (p i) = q i := fun i => by simp
  -- some edge of the relabelled cycle is not an edge of `C`
  have hbad : ∃ e ∈ C.edges, Sym2.map (p.symm.trans q) e ∉ C.edges := by
    by_contra hcon
    apply hne
    refine OMA.Lolli.eq_of_consecutive_mem (fun e => e ∈ C.edges) p q hp (fun i => ?_) h0 h1
    by_contra hi
    refine hcon ⟨s(p i, p (i + 1)), (hp _).mpr ⟨i, rfl⟩, ?_⟩
    rwa [Sym2.map_mk, hσp, hσp]
  -- the relabelled cycle
  have hadj : ∀ a b, s(a, b) ∈ C.edges →
      G.Adj ((p.symm.trans q) a) ((p.symm.trans q) b) := by
    intro a b hab
    obtain ⟨i, hi⟩ := (hp _).mp hab
    rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, hσp, hσp]; exact hq i
    · rw [ha, hb, hσp, hσp]; exact (hq i).symm
  obtain ⟨D, hD, hDe⟩ := OMA.Lolli.exists_relabel G C hC.isCycle (p.symm.trans q) hadj
  refine ⟨_, D, hD, ?_⟩
  have hlen : C.edges.length = Fintype.card V := by
    rw [SimpleGraph.Walk.length_edges, hC.length_eq]
  rw [hDe, List.map_map, ← hlen]
  apply OMA.Lolli.length_lt_sum_map
  · intro e
    simp only [Function.comp]
    split_ifs <;> omega
  · obtain ⟨e, he, hne'⟩ := hbad
    refine ⟨e, he, ?_⟩
    show 2 ≤ (if Sym2.map (p.symm.trans q) e ∈ C.edges then 1 else 2)
    rw [if_neg hne']

theorem OMA.Lolli.param_of_hamCycle {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = m + 3) (G : SimpleGraph V) {v₀ : V}
    (C : G.Walk v₀ v₀) (hC : C.IsHamiltonianCycle) (x : V) :
    ∃ p : Fin (m + 3) ≃ V, p 0 = x ∧
      ∀ e : Sym2 V, e ∈ C.edges ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)) := by
  have hlen : C.length = m + 3 := by rw [hC.length_eq, hcard]
  have hinj : Function.Injective (fun i : Fin (m + 3) => C.getVert i.val) := by
    intro i j hij
    apply Fin.ext
    have hi : i.val ≤ C.length - 1 := by have := i.isLt; omega
    have hj : j.val ≤ C.length - 1 := by have := j.isLt; omega
    exact hC.isCycle.getVert_injOn' hi hj hij
  have hbij : Function.Bijective (fun i : Fin (m + 3) => C.getVert i.val) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin (m + 3) ≃ V, ∀ i : Fin (m + 3), e₀ i = C.getVert i.val :=
    ⟨Equiv.ofBijective _ hbij, fun _ => rfl⟩
  have hsucc : ∀ i : Fin (m + 3), e₀ (i + 1) = C.getVert (i.val + 1) := by
    intro i
    rw [he₀, Fin.val_add_one]
    split_ifs with h
    · have hi : i.val = m + 2 := by rw [h]; rfl
      rw [hi, show m + 2 + 1 = C.length from hlen.symm,
        SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    · rfl
  have hedge : ∀ e : Sym2 V, e ∈ C.edges ↔ ∃ i : Fin (m + 3), e = s(e₀ i, e₀ (i + 1)) := by
    intro e
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < m + 3 := by rw [SimpleGraph.Walk.length_edges] at hk; omega
      refine ⟨⟨k, hk'⟩, ?_⟩
      rw [SimpleGraph.Walk.getElem_edges hk, hsucc, he₀]
    · rintro ⟨i, rfl⟩
      have hk : i.val < C.edges.length := by
        rw [SimpleGraph.Walk.length_edges]; have := i.isLt; omega
      refine ⟨i.val, hk, ?_⟩
      rw [SimpleGraph.Walk.getElem_edges hk, hsucc, he₀]
  refine ⟨(Equiv.addRight (e₀.symm x)).trans e₀, ?_, ?_⟩
  · simp
  · intro e
    rw [hedge]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i - e₀.symm x, ?_⟩
      have h1 : i - e₀.symm x + e₀.symm x = i := sub_add_cancel i (e₀.symm x)
      have h2 : i - e₀.symm x + 1 + e₀.symm x = i + 1 := by
        rw [add_right_comm, sub_add_cancel]
      simp only [Equiv.trans_apply, Equiv.coe_addRight, h1, h2]
    · rintro ⟨i, rfl⟩
      refine ⟨i + e₀.symm x, ?_⟩
      have h2 : i + 1 + e₀.symm x = i + e₀.symm x + 1 := add_right_comm i 1 (e₀.symm x)
      simp only [Equiv.trans_apply, Equiv.coe_addRight, h2]

namespace OMA.Lolli

open scoped Classical

theorem val_one (m : ℕ) : ((1 : Fin (m + 3)) : ℕ) = 1 := rfl

theorem val_succ {m : ℕ} (i : Fin (m + 3)) (h : i.val < m + 2) : (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, val_one]
  exact Nat.mod_eq_of_lt (by omega)

theorem last_succ (m : ℕ) : (Fin.last (m + 2) : Fin (m + 3)) + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, val_one, Fin.val_last]
  simp

/-- Reverse the positions after `j`. -/
def rev (m j : ℕ) (i : Fin (m + 3)) : Fin (m + 3) :=
  if h : i.val ≤ j then i else ⟨m + 3 + j - i.val, by have := i.isLt; omega⟩

theorem rev_of_le {m j : ℕ} {i : Fin (m + 3)} (h : i.val ≤ j) : rev m j i = i := by
  unfold rev; rw [dif_pos h]

theorem rev_val_of_lt {m j : ℕ} {i : Fin (m + 3)} (h : j < i.val) :
    (rev m j i).val = m + 3 + j - i.val := by
  unfold rev; rw [dif_neg (by omega)]

theorem rev_rev (m j : ℕ) (i : Fin (m + 3)) : rev m j (rev m j i) = i := by
  by_cases h : i.val ≤ j
  · rw [rev_of_le h, rev_of_le h]
  · have hi := i.isLt
    have h1 : j < i.val := by omega
    have h2 : j < (rev m j i).val := by rw [rev_val_of_lt h1]; omega
    apply Fin.ext
    rw [rev_val_of_lt h2, rev_val_of_lt h1]
    omega

/-- The lollipop move: keep positions up to `j`, reverse the rest. -/
def mv {V : Type} {m : ℕ} (q : Fin (m + 3) ≃ V) (j : ℕ) : Fin (m + 3) ≃ V :=
  (Function.Involutive.toPerm (rev m j) (rev_rev m j)).trans q

theorem mv_apply {V : Type} {m : ℕ} (q : Fin (m + 3) ≃ V) (j : ℕ) (i : Fin (m + 3)) :
    mv q j i = q (rev m j i) := rfl

theorem mv_mv {V : Type} {m : ℕ} (q : Fin (m + 3) ≃ V) (j : ℕ) : mv (mv q j) j = q := by
  apply Equiv.ext
  intro i
  rw [mv_apply, mv_apply, rev_rev]

theorem mv_ne {V : Type} {m : ℕ} (q : Fin (m + 3) ≃ V) {j : ℕ} (hjm : j ≤ m) : mv q j ≠ q := by
  intro h
  have h1 : mv q j (Fin.last (m + 2)) = q (Fin.last (m + 2)) := by rw [h]
  rw [mv_apply] at h1
  have h2 := congrArg Fin.val (q.injective h1)
  rw [rev_val_of_lt (by rw [Fin.val_last]; omega), Fin.val_last] at h2
  omega

/-- `q` is a Hamiltonian path with the same first two vertices as `p`. -/
def IsPath {V : Type} {m : ℕ} (G' : SimpleGraph V) (p q : Fin (m + 3) ≃ V) : Prop :=
  q 0 = p 0 ∧ q 1 = p 1 ∧ ∀ i : Fin (m + 3), i.val < m + 2 → G'.Adj (q i) (q (i + 1))

/-- Position `j` is a legal turning point for the path `q`. -/
def Valid {V : Type} {m : ℕ} (G' : SimpleGraph V) (q : Fin (m + 3) ≃ V) (j : Fin (m + 3)) : Prop :=
  1 ≤ j.val ∧ j.val ≤ m ∧ G'.Adj (q (Fin.last (m + 2))) (q j)

theorem isPath_mv {V : Type} {m : ℕ} {G' : SimpleGraph V} {p q : Fin (m + 3) ≃ V}
    (hq : IsPath G' p q) {j : Fin (m + 3)} (hj : Valid G' q j) : IsPath G' p (mv q j.val) := by
  obtain ⟨h0, h1, hadj⟩ := hq
  obtain ⟨hj1, hjm, hjadj⟩ := hj
  refine ⟨?_, ?_, ?_⟩
  · rw [mv_apply, rev_of_le (by simp), h0]
  · rw [mv_apply, rev_of_le (by rw [val_one]; exact hj1), h1]
  · intro i hi
    rw [mv_apply, mv_apply]
    have hs := val_succ i hi
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · have h' : (i + 1).val ≤ j.val := by rw [hs]; omega
      rw [rev_of_le (by omega), rev_of_le h']
      exact hadj i hi
    · have h' : j.val < (i + 1).val := by rw [hs]; omega
      have hr : rev m j.val (i + 1) = Fin.last (m + 2) := by
        apply Fin.ext
        rw [rev_val_of_lt h', hs, Fin.val_last]
        omega
      rw [rev_of_le (by omega), hr]
      have hij : i = j := Fin.ext heq
      rw [hij]
      exact hjadj.symm
    · have h' : j.val < (i + 1).val := by rw [hs]; omega
      have ha : (rev m j.val i).val = m + 3 + j.val - i.val := rev_val_of_lt hgt
      have hb : (rev m j.val (i + 1)).val = m + 3 + j.val - (i.val + 1) := by
        rw [rev_val_of_lt h', hs]
      have hk : (rev m j.val (i + 1)).val < m + 2 := by omega
      have hsucc : rev m j.val (i + 1) + 1 = rev m j.val i := by
        apply Fin.ext
        rw [val_succ _ hk, ha, hb]
        omega
      have hadj' := hadj (rev m j.val (i + 1)) hk
      rw [hsucc] at hadj'
      exact hadj'.symm

theorem valid_mv {V : Type} {m : ℕ} {G' : SimpleGraph V} {p q : Fin (m + 3) ≃ V}
    (hq : IsPath G' p q) {j : Fin (m + 3)} (hj : Valid G' q j) : Valid G' (mv q j.val) j := by
  obtain ⟨hj1, hjm, hjadj⟩ := hj
  refine ⟨hj1, hjm, ?_⟩
  rw [mv_apply, mv_apply, rev_of_le (le_refl _)]
  have hl : rev m j.val (Fin.last (m + 2)) = j + 1 := by
    apply Fin.ext
    rw [rev_val_of_lt (by rw [Fin.val_last]; omega), val_succ j (by omega), Fin.val_last]
    omega
  rw [hl]
  exact (hq.2.2 j (by omega)).symm

/-- The turning points of a path, counted modulo 2, see only whether the path closes up. -/
theorem inner_sum {V : Type} [Fintype V] {m : ℕ} (G' : SimpleGraph V)
    (p q : Fin (m + 3) ≃ V) (hq : IsPath G' p q)
    (hodd : Odd (G'.neighborSet (q (Fin.last (m + 2)))).ncard) :
    (∑ j : Fin (m + 3), (if Valid G' q j then (1 : ZMod 2) else 0)) =
      if G'.Adj (q (Fin.last (m + 2))) (q 0) then 1 else 0 := by
  have hn : (G'.neighborSet (q (Fin.last (m + 2)))).ncard =
      (Finset.univ.filter (fun v => G'.Adj (q (Fin.last (m + 2))) v)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborSet]
  have hdeg : (∑ i : Fin (m + 3),
      (if G'.Adj (q (Fin.last (m + 2))) (q i) then (1 : ZMod 2) else 0)) = 1 := by
    rw [Equiv.sum_comp q (fun v => if G'.Adj (q (Fin.last (m + 2))) v then (1 : ZMod 2) else 0)]
    have h1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
    rw [hn, Finset.card_filter] at h1
    push_cast at h1
    exact h1
  have hm1 : m + 1 < m + 3 := by omega
  have hpt : ∀ i : Fin (m + 3),
      (if G'.Adj (q (Fin.last (m + 2))) (q i) then (1 : ZMod 2) else 0) =
        (if i = 0 then (if G'.Adj (q (Fin.last (m + 2))) (q 0) then (1 : ZMod 2) else 0) else 0) +
        (if Valid G' q i then (1 : ZMod 2) else 0) +
        (if i = (⟨m + 1, hm1⟩ : Fin (m + 3)) then (1 : ZMod 2) else 0) := by
    intro i
    have hi := i.isLt
    have hcases : i.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ m) ∨ i.val = m + 1 ∨ i.val = m + 2 := by omega
    rcases hcases with h0 | hmid | hpre | hlast
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      have hv : ¬ Valid G' q (0 : Fin (m + 3)) := fun hv => by
        have := hv.1
        simp at this
      have hne : (0 : Fin (m + 3)) ≠ ⟨m + 1, hm1⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [if_pos rfl, if_neg hv, if_neg hne]
      simp
    · have hne0 : i ≠ 0 := by
        intro h; rw [h] at hmid; simp at hmid
      have hne1 : i ≠ ⟨m + 1, hm1⟩ := by
        intro h; rw [h] at hmid; simp at hmid
      rw [if_neg hne0, if_neg hne1]
      have hiff : Valid G' q i ↔ G'.Adj (q (Fin.last (m + 2))) (q i) :=
        ⟨fun h => h.2.2, fun h => ⟨hmid.1, hmid.2, h⟩⟩
      rw [if_congr hiff rfl rfl]
      simp
    · have hne0 : i ≠ 0 := by
        intro h; rw [h] at hpre; simp at hpre
      have hi1 : i = ⟨m + 1, hm1⟩ := Fin.ext hpre
      have hv : ¬ Valid G' q i := fun hv => by have := hv.2.1; omega
      have hsucc : i + 1 = Fin.last (m + 2) := by
        apply Fin.ext
        rw [val_succ i (by omega), Fin.val_last]
        omega
      have hadj : G'.Adj (q (Fin.last (m + 2))) (q i) := by
        have := hq.2.2 i (by omega)
        rw [hsucc] at this
        exact this.symm
      rw [if_pos hadj, if_neg hne0, if_neg hv, if_pos hi1]
      simp
    · have hil : i = Fin.last (m + 2) := Fin.ext (by rw [Fin.val_last]; exact hlast)
      have hne0 : i ≠ 0 := by
        intro h; rw [h] at hlast; simp at hlast
      have hne1 : i ≠ ⟨m + 1, hm1⟩ := by
        intro h; rw [h] at hlast; simp at hlast
      have hv : ¬ Valid G' q i := fun hv => by have := hv.2.1; omega
      have hnadj : ¬ G'.Adj (q (Fin.last (m + 2))) (q i) := by
        rw [hil]; exact G'.irrefl
      rw [if_neg hnadj, if_neg hne0, if_neg hv, if_neg hne1]
      simp
  have hsum : (∑ i : Fin (m + 3),
      (if G'.Adj (q (Fin.last (m + 2))) (q i) then (1 : ZMod 2) else 0)) =
        (if G'.Adj (q (Fin.last (m + 2))) (q 0) then (1 : ZMod 2) else 0) +
        (∑ j : Fin (m + 3), (if Valid G' q j then (1 : ZMod 2) else 0)) + 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  rw [hdeg] at hsum
  have hz : (if G'.Adj (q (Fin.last (m + 2))) (q 0) then (1 : ZMod 2) else 0) +
      (∑ j : Fin (m + 3), (if Valid G' q j then (1 : ZMod 2) else 0)) = 0 := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    calc (if G'.Adj (q (Fin.last (m + 2))) (q 0) then (1 : ZMod 2) else 0) +
          (∑ j : Fin (m + 3), (if Valid G' q j then (1 : ZMod 2) else 0))
        = ((if G'.Adj (q (Fin.last (m + 2))) (q 0) then (1 : ZMod 2) else 0) +
          (∑ j : Fin (m + 3), (if Valid G' q j then (1 : ZMod 2) else 0)) + 1) + 1 := by
            rw [add_assoc _ (1 : ZMod 2) 1, h2, add_zero]
      _ = 1 + 1 := by rw [← hsum]
      _ = 0 := h2
  exact (CharTwo.add_eq_zero.mp hz).symm

/-- Thomason's lollipop theorem with one exceptional vertex, for cyclic arrangements. -/
theorem lollipop {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (G' : SimpleGraph V) (x : V)
    (hodd : ∀ v, v ≠ x → Odd (G'.neighborSet v).ncard)
    (p : Fin (m + 3) ≃ V) (hp0 : p 0 = x) (hadj : ∀ i : Fin (m + 3), G'.Adj (p i) (p (i + 1))) :
    ∃ q : Fin (m + 3) ≃ V, q ≠ p ∧ q 0 = p 0 ∧ q 1 = p 1 ∧
      ∀ i : Fin (m + 3), G'.Adj (q i) (q (i + 1)) := by
  have hmemP : ∀ a : (Fin (m + 3) ≃ V) × Fin (m + 3),
      a ∈ (Finset.univ.filter (fun q : Fin (m + 3) ≃ V => IsPath G' p q)) ×ˢ
        (Finset.univ : Finset (Fin (m + 3))) → IsPath G' p a.1 := by
    intro a ha
    exact (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
  have hT : (∑ a ∈ (Finset.univ.filter (fun q : Fin (m + 3) ≃ V => IsPath G' p q)) ×ˢ
      (Finset.univ : Finset (Fin (m + 3))),
      (if Valid G' a.1 a.2 then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_involution
      (fun a _ => if Valid G' a.1 a.2 then (mv a.1 a.2.val, a.2) else a) ?_ ?_ ?_ ?_
    · intro a ha
      by_cases hv : Valid G' a.1 a.2
      · have hv' := valid_mv (hmemP a ha) hv
        simp only [if_pos hv, if_pos hv']
        decide
      · simp only [if_neg hv]
        simp
    · intro a ha hne
      have hv : Valid G' a.1 a.2 := by
        by_contra hv
        exact hne (if_neg hv)
      simp only [if_pos hv]
      intro heq
      exact mv_ne a.1 hv.2.1 (congrArg Prod.fst heq)
    · intro a ha
      by_cases hv : Valid G' a.1 a.2
      · simp only [if_pos hv]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPath_mv (hmemP a ha) hv⟩, Finset.mem_univ _⟩
      · simp only [if_neg hv]
        exact ha
    · intro a ha
      by_cases hv : Valid G' a.1 a.2
      · have hv' := valid_mv (hmemP a ha) hv
        simp only [if_pos hv, if_pos hv', mv_mv]
      · simp only [if_neg hv]
  rw [Finset.sum_product] at hT
  have hlast0 : (Fin.last (m + 2) : Fin (m + 3)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hT' : (∑ q ∈ Finset.univ.filter (fun q : Fin (m + 3) ≃ V => IsPath G' p q),
      (if G'.Adj (q (Fin.last (m + 2))) (q 0) then (1 : ZMod 2) else 0)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl (fun q hq => ?_)) hT
    have hqP : IsPath G' p q := (Finset.mem_filter.mp hq).2
    have hz : q (Fin.last (m + 2)) ≠ x := by
      intro h
      rw [← hp0, ← hqP.1] at h
      exact hlast0 (q.injective h)
    exact (inner_sum G' p q hqP (hodd _ hz)).symm
  have hc : (((Finset.univ.filter (fun q : Fin (m + 3) ≃ V => IsPath G' p q)).filter
      (fun q => G'.Adj (q (Fin.last (m + 2))) (q 0))).card : ZMod 2) = 0 := by
    rw [Finset.card_filter]
    push_cast
    exact hT'
  have heven := ZMod.natCast_eq_zero_iff_even.mp hc
  have hpP : IsPath G' p p := ⟨rfl, rfl, fun i _ => hadj i⟩
  have hpc : G'.Adj (p (Fin.last (m + 2))) (p 0) := by
    have := hadj (Fin.last (m + 2))
    rw [last_succ] at this
    exact this
  have hpmem : p ∈ (Finset.univ.filter (fun q : Fin (m + 3) ≃ V => IsPath G' p q)).filter
      (fun q => G'.Adj (q (Fin.last (m + 2))) (q 0)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpP⟩, hpc⟩
  have hpos := Finset.card_pos.mpr ⟨p, hpmem⟩
  have hone : 1 < ((Finset.univ.filter (fun q : Fin (m + 3) ≃ V => IsPath G' p q)).filter
      (fun q => G'.Adj (q (Fin.last (m + 2))) (q 0))).card := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨q, hq, hne⟩ := Finset.exists_mem_ne hone p
  obtain ⟨hq1, hqc⟩ := Finset.mem_filter.mp hq
  have hqP : IsPath G' p q := (Finset.mem_filter.mp hq1).2
  refine ⟨q, hne, hqP.1, hqP.2.1, fun i => ?_⟩
  by_cases hi : i.val < m + 2
  · exact hqP.2.2 i hi
  · have hil : i = Fin.last (m + 2) := by
      apply Fin.ext
      rw [Fin.val_last]
      have := i.isLt
      omega
    rw [hil, last_succ]
    exact hqc

end OMA.Lolli

theorem OMA.solution : OMA.R_mo_460794_R1.H1 := by
  unfold OMA.R_mo_460794_R1.H1
  intro V _ _ G v₀ C hC hQ
  obtain ⟨G', x, hle, hsub, hodd⟩ := hQ
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := by
    have h3 := hC.isCycle.three_le_length
    have hlen := hC.length_eq
    exact ⟨Fintype.card V - 3, by omega⟩
  obtain ⟨p, hp0, hp⟩ := OMA.Lolli.param_of_hamCycle hm G C hC x
  have hadj : ∀ i : Fin (m + 3), G'.Adj (p i) (p (i + 1)) := by
    intro i
    have hmem : s(p i, p (i + 1)) ∈ C.edges := (hp _).mpr ⟨i, rfl⟩
    exact (SimpleGraph.mem_edgeSet G').mp (hsub _ hmem)
  obtain ⟨q, hne, h0, h1, hq⟩ := OMA.Lolli.lollipop G' x hodd p hp0 hadj
  exact OMA.Lolli.heavy_of_second hm G C hC p q hp (fun i => hle (hq i)) h0 h1 hne
