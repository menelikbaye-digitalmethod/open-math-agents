import OMAStatements.S_mo_98899

/-!
Counterexample on five vertices: the arcs `0 → 1, 0 → 2`, `1 → 3, 1 → 4, 2 → 3, 2 → 4`,
`3 → 0, 4 → 0`. It is the union of the spanning trees `{01, 13, 23, 24}` and `{02, 14, 30, 40}`,
and no vertex set has exactly one arc leaving and exactly one arc entering. A connected (resp.
strongly connected) graph has an edge (resp. an arc) leaving every nonempty proper vertex set.
A subset `T` of the arc set is described by eight Booleans, and a finite check over the `2 ^ 8`
cases shows that no `T` with four arcs meets these cut conditions for `T`, for its complement and
for the digraph with `T` reversed.
-/

namespace MO98899

open OMA.S_mo_98899

def arcs : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 0), (4, 0)]

def E0 : Finset (Fin 5 × Fin 5) := arcs.toFinset

def T1 : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 3), (2, 3), (2, 4)}

def T2 : Finset (Fin 5 × Fin 5) := {(0, 2), (1, 4), (3, 0), (4, 0)}

theorem mem_E0 {e : Fin 5 × Fin 5} : e ∈ E0 ↔ e ∈ arcs := List.mem_toFinset

theorem arcs_nodup : arcs.Nodup := by decide

theorem cut_of_rtg {V : Type} (R : V → V → Prop) (P : V → Prop) {u v : V}
    (h : Relation.ReflTransGen R u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b, P a ∧ ¬ P b ∧ R a b := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c, hb, hv, hbc⟩
    · exact ih hb

theorem rtg_symm {V : Type} {R : V → V → Prop} (hs : ∀ a b, R a b → R b a) {u v : V}
    (h : Relation.ReflTransGen R u v) : Relation.ReflTransGen R v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih

theorem conn_of_zero {T : Finset (Fin 5 × Fin 5)}
    (h : ∀ v : Fin 5, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) 0 v) :
    UndirConnected T := by
  intro u v
  exact (rtg_symm (fun a b hab => hab.symm) (h u)).trans (h v)

theorem T1_tree : IsSpanningTree T1 := by
  have h1 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T1 ∨ (b, a) ∈ T1) 0 1 :=
    Relation.ReflTransGen.single (by decide)
  have h3 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T1 ∨ (b, a) ∈ T1) 0 3 :=
    h1.tail (by decide)
  have h2 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T1 ∨ (b, a) ∈ T1) 0 2 :=
    h3.tail (by decide)
  have h4 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T1 ∨ (b, a) ∈ T1) 0 4 :=
    h2.tail (by decide)
  refine ⟨conn_of_zero ?_, by decide⟩
  intro v
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem T2_tree : IsSpanningTree T2 := by
  have h2 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T2 ∨ (b, a) ∈ T2) 0 2 :=
    Relation.ReflTransGen.single (by decide)
  have h3 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T2 ∨ (b, a) ∈ T2) 0 3 :=
    Relation.ReflTransGen.single (by decide)
  have h4 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T2 ∨ (b, a) ∈ T2) 0 4 :=
    Relation.ReflTransGen.single (by decide)
  have h1 : Relation.ReflTransGen (fun a b : Fin 5 => (a, b) ∈ T2 ∨ (b, a) ∈ T2) 0 1 :=
    h4.tail (by decide)
  refine ⟨conn_of_zero ?_, by decide⟩
  intro v
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem hyp2 : ¬ ∃ X : Finset (Fin 5),
    (E0.filter (fun e => e.1 ∈ X ∧ e.2 ∉ X)).card = 1 ∧
      (E0.filter (fun e => e.1 ∉ X ∧ e.2 ∈ X)).card = 1 := by
  decide +kernel

/-- `X` is empty or contains every vertex. -/
def guard (X : List (Fin 5)) : Bool :=
  X.isEmpty || (List.finRange 5).all fun v => decide (v ∈ X)

/-- Some arc selected by `t` has exactly one end in `X`. -/
def crossU (t : Fin 5 × Fin 5 → Bool) (X : List (Fin 5)) : Bool :=
  arcs.any fun e => t e && (decide (e.1 ∈ X) != decide (e.2 ∈ X))

/-- Some arc leaves `X` once the arcs selected by `t` are reversed. -/
def crossD (t : Fin 5 × Fin 5 → Bool) (X : List (Fin 5)) : Bool :=
  arcs.any fun e => (!t e && decide (e.1 ∈ X) && !decide (e.2 ∈ X)) ||
    (t e && decide (e.2 ∈ X) && !decide (e.1 ∈ X))

def conds (t : Fin 5 × Fin 5 → Bool) : Bool :=
  (arcs.countP t == 4) &&
  ((List.finRange 5).sublists.all fun X => guard X || crossU t X) &&
  ((List.finRange 5).sublists.all fun X => guard X || crossU (fun e => !t e) X) &&
  ((List.finRange 5).sublists.all fun X => guard X || crossD t X)

def tv (t0 t1 t2 t3 t4 t5 t6 t7 : Bool) (e : Fin 5 × Fin 5) : Bool :=
  if e = (0, 1) then t0 else if e = (0, 2) then t1 else if e = (1, 3) then t2
  else if e = (1, 4) then t3 else if e = (2, 3) then t4 else if e = (2, 4) then t5
  else if e = (3, 0) then t6 else if e = (4, 0) then t7 else false

set_option maxHeartbeats 4000000 in
theorem conds_false : ∀ t0 t1 t2 t3 t4 t5 t6 t7 : Bool,
    conds (tv t0 t1 t2 t3 t4 t5 t6 t7) = false := by
  decide +kernel

theorem exists_of_guard {X : List (Fin 5)} (h : guard X = false) :
    (∃ u, u ∈ X) ∧ ∃ v, v ∉ X := by
  unfold guard at h
  rw [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · cases X with
    | nil => exact absurd h1 (by decide)
    | cons a l => exact ⟨a, List.mem_cons_self⟩
  · by_contra hcon
    have hall : ((List.finRange 5).all fun v => decide (v ∈ X)) = true :=
      List.all_eq_true.mpr fun v _ => decide_eq_true (by_contra fun hv => hcon ⟨v, hv⟩)
    rw [hall] at h2
    exact absurd h2 (by decide)

theorem crossU_of {T : Finset (Fin 5 × Fin 5)} (hTE : T ⊆ E0)
    (h : ∀ u v, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v)
    (X : List (Fin 5)) : (guard X || crossU (fun e => decide (e ∈ T)) X) = true := by
  cases hg : guard X with
  | true => rfl
  | false =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_of_guard hg
    obtain ⟨a, b, ha, hb, hR⟩ := cut_of_rtg _ (fun w => w ∈ X) (h u v) hu hv
    rw [Bool.false_or]
    unfold crossU
    rw [List.any_eq_true]
    rcases hR with hR | hR
    · exact ⟨(a, b), mem_E0.mp (hTE hR), by simp [hR, ha, hb]⟩
    · exact ⟨(b, a), mem_E0.mp (hTE hR), by simp [hR, ha, hb]⟩

theorem crossU_compl {T : Finset (Fin 5 × Fin 5)}
    (h : ∀ u v, Relation.ReflTransGen (fun a b => (a, b) ∈ E0 \ T ∨ (b, a) ∈ E0 \ T) u v)
    (X : List (Fin 5)) : (guard X || crossU (fun e => !decide (e ∈ T)) X) = true := by
  cases hg : guard X with
  | true => rfl
  | false =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_of_guard hg
    obtain ⟨a, b, ha, hb, hR⟩ := cut_of_rtg _ (fun w => w ∈ X) (h u v) hu hv
    rw [Bool.false_or]
    unfold crossU
    rw [List.any_eq_true]
    rcases hR with hR | hR
    · obtain ⟨hE, hT⟩ := Finset.mem_sdiff.mp hR
      exact ⟨(a, b), mem_E0.mp hE, by simp [hT, ha, hb]⟩
    · obtain ⟨hE, hT⟩ := Finset.mem_sdiff.mp hR
      exact ⟨(b, a), mem_E0.mp hE, by simp [hT, ha, hb]⟩

theorem crossD_of {T : Finset (Fin 5 × Fin 5)} (hTE : T ⊆ E0)
    (h : ∀ u v, Relation.ReflTransGen
      (fun a b => ((a, b) ∈ E0 ∧ (a, b) ∉ T) ∨ (b, a) ∈ T) u v)
    (X : List (Fin 5)) : (guard X || crossD (fun e => decide (e ∈ T)) X) = true := by
  cases hg : guard X with
  | true => rfl
  | false =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_of_guard hg
    obtain ⟨a, b, ha, hb, hR⟩ := cut_of_rtg _ (fun w => w ∈ X) (h u v) hu hv
    rw [Bool.false_or]
    unfold crossD
    rw [List.any_eq_true]
    rcases hR with ⟨hE, hT⟩ | hR
    · exact ⟨(a, b), mem_E0.mp hE, by simp [hT, ha, hb]⟩
    · exact ⟨(b, a), mem_E0.mp (hTE hR), by simp [hR, ha, hb]⟩

theorem card_eq {T : Finset (Fin 5 × Fin 5)} (hTE : T ⊆ E0) :
    arcs.countP (fun e => decide (e ∈ T)) = T.card := by
  have hT : T = (arcs.filter fun e => decide (e ∈ T)).toFinset := by
    ext e
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun he => ⟨mem_E0.mp (hTE he), he⟩, fun he => he.2⟩
  rw [List.countP_eq_length_filter]
  exact ((congrArg Finset.card hT).trans
    (List.toFinset_card_of_nodup (arcs_nodup.filter _))).symm

theorem t_eq {T : Finset (Fin 5 × Fin 5)} (hTE : T ⊆ E0) :
    (fun e => decide (e ∈ T)) = tv (decide ((0, 1) ∈ T)) (decide ((0, 2) ∈ T))
      (decide ((1, 3) ∈ T)) (decide ((1, 4) ∈ T)) (decide ((2, 3) ∈ T)) (decide ((2, 4) ∈ T))
      (decide ((3, 0) ∈ T)) (decide ((4, 0) ∈ T)) := by
  funext e
  unfold tv
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rw [h4]
  · rw [h5]
  · rw [h6]
  · rw [h7]
  · refine decide_eq_false fun he => ?_
    have hmem := mem_E0.mp (hTE he)
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    tauto

end MO98899

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98899.main) := by
  intro h
  obtain ⟨T, hTE, hT1, hT2, hS⟩ := h (Fin 5) MO98899.E0
    ⟨MO98899.T1, MO98899.T2, by decide, by decide, MO98899.T1_tree, MO98899.T2_tree⟩
    MO98899.hyp2
  have hc : MO98899.conds (fun e => decide (e ∈ T)) = true := by
    unfold MO98899.conds
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have h1 := hT1.2
      rw [Fintype.card_fin] at h1
      rw [beq_iff_eq, MO98899.card_eq hTE]
      omega
    · rw [List.all_eq_true]
      intro X _
      exact MO98899.crossU_of hTE hT1.1 X
    · rw [List.all_eq_true]
      intro X _
      exact MO98899.crossU_compl hT2.1 X
    · rw [List.all_eq_true]
      intro X _
      exact MO98899.crossD_of hTE hS X
  rw [MO98899.t_eq hTE, MO98899.conds_false] at hc
  exact absurd hc (by decide)
