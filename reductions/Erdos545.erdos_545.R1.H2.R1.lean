import OMAReductions.R_Erdos545_erdos_545_R1

/-! Monotonicity and the exact spanning-copy threshold for the Erdős–Graham comparison graph. -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos545_erdos_545_R1_H2_R1

open Filter

def H1 : Prop := ∀ᶠ edges : ℕ in atTop, ∀ n t : ℕ, t < n → edges = n.choose 2 + t →
  ∀ vertices : ℕ, vertices = n + 1 → vertices ≤ 2 * edges → ∀ graph : SimpleGraph (Fin vertices),
    (∀ vertex, t < graph.degree vertex) → graph.edgeSet.ncard = edges →
    diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

def H2 : Prop := ∀ᶠ edges : ℕ in atTop, ∀ n t : ℕ, t < n → edges = n.choose 2 + t →
  ∀ vertices : ℕ, n + 1 < vertices → vertices ≤ 2 * edges → ∀ graph : SimpleGraph (Fin vertices),
    (∀ vertex, 0 < graph.degree vertex) → graph.edgeSet.ncard = edges →
    diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

theorem toClique {V : Type*} [Fintype V] (graph : SimpleGraph V) {n t : ℕ} (size : Fintype.card V ≤ n) :
    graph.IsContained (Erdos545.knPlusTEdges n t) := by
  classical
  let numbering := Fintype.equivFin V
  let inside := fun vertex : V => Fin.castLE size (numbering vertex)
  have unique : Function.Injective inside := (Fin.castLE_injective size).comp numbering.injective
  let map : graph →g Erdos545.knPlusTEdges n t := ⟨fun vertex => some (inside vertex), by
    intro first second edge
    change inside first ≠ inside second
    exact fun same => edge.ne (unique same)⟩
  exact ⟨map.toCopy (fun _ _ same => unique (Option.some.inj same))⟩

theorem bulkNumbering {V : Type*} [Fintype V] (special : V) (graph : SimpleGraph V) [DecidableRel graph.Adj]
    {n t : ℕ} (size : Fintype.card V = n + 1) (deg : graph.degree special ≤ t) :
    ∃ numbering : {vertex : V // vertex ≠ special} → Fin n, Function.Injective numbering ∧
      ∀ vertex, graph.Adj special vertex.val → (numbering vertex).val < t := by
  classical
  let Bulk := {vertex : V // vertex ≠ special}
  let near := fun vertex : Bulk => graph.Adj special vertex.val
  let degN := Fintype.card {vertex : Bulk // near vertex}
  let farN := Fintype.card {vertex : Bulk // ¬ near vertex}
  have cardBulk : Fintype.card Bulk = n := by
    have equal := Fintype.card_congr (Equiv.optionSubtypeNe special)
    simp only [Fintype.card_option] at equal
    change Fintype.card Bulk + 1 = Fintype.card V at equal
    omega
  have sumSizes : degN + farN = n := by
    have equal := Fintype.card_congr (Equiv.sumCompl near)
    change Fintype.card ({vertex : Bulk // near vertex} ⊕ {vertex : Bulk // ¬ near vertex}) = Fintype.card Bulk at equal
    rw [Fintype.card_sum, cardBulk] at equal
    exact equal
  let lift : {vertex : Bulk // near vertex} ≃ {vertex : V // graph.Adj special vertex} :=
    ⟨fun vertex => ⟨vertex.val.val, vertex.property⟩, fun vertex => ⟨⟨vertex.val, vertex.property.ne.symm⟩, vertex.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have degEq : degN = graph.degree special := (Fintype.card_congr lift).trans (graph.card_neighborSet_eq_degree special)
  let front := Fintype.equivFin {vertex : Bulk // near vertex}
  let back := Fintype.equivFin {vertex : Bulk // ¬ near vertex}
  let numbering := fun vertex : Bulk => if yes : near vertex then
      (⟨(front ⟨vertex, yes⟩).val, by have less := (front ⟨vertex, yes⟩).isLt; change _ < degN at less; omega⟩ : Fin n)
    else ⟨degN + (back ⟨vertex, yes⟩).val, by have less := (back ⟨vertex, yes⟩).isLt; change _ < farN at less; omega⟩
  refine ⟨numbering, ?_, ?_⟩
  · intro first second equal
    have nums := congrArg Fin.val equal
    by_cases lf : near first <;> by_cases ls : near second
    · simp only [numbering, dif_pos lf, dif_pos ls] at nums
      exact congrArg Subtype.val (front.injective (Fin.ext nums))
    · simp only [numbering, dif_pos lf, dif_neg ls] at nums
      have low := (front ⟨first, lf⟩).isLt
      change _ < degN at low
      omega
    · simp only [numbering, dif_neg lf, dif_pos ls] at nums
      have low := (front ⟨second, ls⟩).isLt
      change _ < degN at low
      omega
    · simp only [numbering, dif_neg lf, dif_neg ls] at nums
      have equalBack : (back ⟨first, lf⟩).val = (back ⟨second, ls⟩).val := by omega
      exact congrArg Subtype.val (back.injective (Fin.ext equalBack))
  · intro vertex edge
    have yes : near vertex := edge
    simp only [numbering, dif_pos yes]
    have low := (front ⟨vertex, yes⟩).isLt
    change _ < degN at low
    omega

theorem spanningCopy {V : Type*} [Fintype V] (graph : SimpleGraph V) [DecidableRel graph.Adj]
    {n t : ℕ} (size : Fintype.card V = n + 1) (special : V) (small : graph.degree special ≤ t) :
    graph.IsContained (Erdos545.knPlusTEdges n t) := by
  classical
  obtain ⟨number, unique, head⟩ := bulkNumbering special graph size small
  let label := fun vertex : V => if yes : vertex = special then none else some (number ⟨vertex, yes⟩)
  have oneToOne : Function.Injective label := by
    intro first second same
    by_cases lf : first = special <;> by_cases ls : second = special
    · exact lf.trans ls.symm
    · simp [label, lf, ls] at same
    · simp [label, lf, ls] at same
    · simp only [label, dif_neg lf, dif_neg ls, Option.some.injEq] at same
      exact congrArg Subtype.val (unique same)
  let map : graph →g Erdos545.knPlusTEdges n t := ⟨label, by
    intro first second edge
    by_cases lf : first = special <;> by_cases ls : second = special
    · exact False.elim (edge.ne (lf.trans ls.symm))
    · simp only [label, dif_pos lf, dif_neg ls]
      exact head ⟨second, ls⟩ (lf ▸ edge)
    · simp only [label, dif_neg lf, dif_pos ls]
      exact head ⟨first, lf⟩ (ls ▸ edge.symm)
    · simp only [label, dif_neg lf, dif_neg ls]
      exact fun same => edge.ne (congrArg Subtype.val (unique same))⟩
  exact ⟨map.toCopy oneToOne⟩

theorem ramseyNonempty {V : Type*} [Fintype V] (graph : SimpleGraph V) :
    ∃ amount : ℕ, ∀ painting : SimpleGraph (Fin amount), graph.IsContained painting ∨ graph.IsContained paintingᶜ := by
  classical
  let card := Fintype.card V
  let amount := (card + card).choose card
  refine ⟨amount, ?_⟩
  intro painting
  let tint := fun pair : Finset (Fin amount) => decide (∃ first ∈ pair, ∃ second ∈ pair, painting.Adj first second)
  have pairTint {first second : Fin amount} : tint {first,second} = true ↔ painting.Adj first second := by
    simp [tint, painting.adj_comm]
  obtain h | h := Combinatorics.Diagonal.hasRamseyProperty_choose card card tint Finset.univ (by simp [amount])
  · obtain ⟨set, _, length, clear⟩ := h
    let perm : V ≃ ↥set := (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq (by simpa [card] using length : Fintype.card ↥set = Fintype.card V)).symm
    let assign := fun vertex : V => (perm vertex).val
    have unique := Subtype.val_injective.comp perm.injective
    let map : graph →g paintingᶜ := ⟨assign, by
      intro first second edge
      have notSame : assign first ≠ assign second := fun same => edge.ne (unique same)
      have color := clear {assign first, assign second} (Finset.insert_subset (perm first).property (Finset.singleton_subset_iff.mpr (perm second).property)) (by simp [notSame])
      exact ⟨notSame, fun painted => Bool.noConfusion (color.symm.trans (pairTint.mpr painted))⟩⟩
    exact .inr ⟨map.toCopy unique⟩
  · obtain ⟨set, _, length, painted⟩ := h
    let perm : V ≃ ↥set := (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq (by simpa [card] using length : Fintype.card ↥set = Fintype.card V)).symm
    let assign := fun vertex : V => (perm vertex).val
    have unique := Subtype.val_injective.comp perm.injective
    let map : graph →g painting := ⟨assign, by
      intro first second edge
      have notSame : assign first ≠ assign second := fun same => edge.ne (unique same)
      exact pairTint.mp (painted {assign first,assign second} (Finset.insert_subset (perm first).property (Finset.singleton_subset_iff.mpr (perm second).property)) (by simp [notSame]))⟩
    exact .inl ⟨map.toCopy unique⟩

theorem ramseyMonotone {V W : Type*} [Fintype V] [Fintype W] {graph : SimpleGraph V} {other : SimpleGraph W}
    (copy : graph.IsContained other) : diagonalGraphRamsey graph ≤ diagonalGraphRamsey other := by
  let good := {amount : ℕ | ∀ painting : SimpleGraph (Fin amount), other.IsContained painting ∨ other.IsContained paintingᶜ}
  have inhabited : good.Nonempty := ramseyNonempty other
  have works := Nat.sInf_mem inhabited
  apply Nat.sInf_le
  intro painting
  exact (works painting).imp (IsContained.trans copy) (IsContained.trans copy)

theorem smallOrSpanning {V : Type*} [Fintype V] (graph : SimpleGraph V) [DecidableRel graph.Adj] {n t : ℕ}
    (easy : Fintype.card V ≤ n ∨ Fintype.card V = n + 1 ∧ ∃ special : V, graph.degree special ≤ t) :
    diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t) := by
  apply ramseyMonotone
  rcases easy with small | ⟨size, vertex, deg⟩
  · exact toClique graph small
  · exact spanningCopy graph size vertex deg

theorem spanningIff {V : Type*} [Fintype V] (graph : SimpleGraph V) [DecidableRel graph.Adj] {n t : ℕ}
    (size : Fintype.card V = n + 1) : graph.IsContained (Erdos545.knPlusTEdges n t) ↔
    ∃ vertex : V, graph.degree vertex ≤ t := by
  classical
  constructor
  · rintro ⟨copy⟩
    have total : Fintype.card V = Fintype.card (Option (Fin n)) := by simpa using size
    have onto := ((Fintype.bijective_iff_injective_and_card (fun vertex => copy vertex)).mpr ⟨copy.injective, total⟩).2
    obtain ⟨special, noneEq⟩ := onto none
    let label := fun vertex : {vertex : V // graph.Adj special vertex} => copy vertex.val
    have adjacent (vertex : {vertex : V // graph.Adj special vertex}) : (Erdos545.knPlusTEdges n t).Adj none (label vertex) := by
      rw [← noneEq]
      exact copy.toHom.map_adj vertex.property
    have existsLabel (vertex : {vertex : V // graph.Adj special vertex}) :
        ∃ chosen : Fin t, ∃ idx : Fin n, label vertex = some idx ∧ idx.val = chosen.val := by
      cases e : label vertex with
      | none => have edge := adjacent vertex; rw [e] at edge; exact False.elim edge
      | some idx =>
        have edge := adjacent vertex
        rw [e] at edge
        exact ⟨⟨idx.val, edge⟩, idx, rfl, rfl⟩
    let position := fun vertex => (existsLabel vertex).choose
    have origin (vertex : {vertex : V // graph.Adj special vertex}) :
        ∃ idx : Fin n, label vertex = some idx ∧ idx.val = (position vertex).val := by
      exact (existsLabel vertex).choose_spec
    have inject : Function.Injective position := by
      intro first second equality
      obtain ⟨idx, lhs, leftVal⟩ := origin first
      obtain ⟨other, rhs, rightVal⟩ := origin second
      have idxEq : idx = other := Fin.ext (leftVal.trans ((congrArg Fin.val equality).trans rightVal.symm))
      subst other
      exact Subtype.ext (copy.injective (lhs.trans rhs.symm))
    refine ⟨special, ?_⟩
    have bound := Fintype.card_le_of_injective position inject
    rw [Fintype.card_fin] at bound
    exact (graph.card_neighborSet_eq_degree special).symm.trans_le bound
  · rintro ⟨vertex, degree⟩
    exact spanningCopy graph size vertex degree

theorem residualComparison (m n t : ℕ) :
    (∀ v : ℕ, v ≤ 2 * m → ∀ graph : SimpleGraph (Fin v), (∀ vertex, 0 < graph.degree vertex) →
      graph.edgeSet.ncard = m → diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)) ↔
    (∀ v : ℕ, v = n + 1 → v ≤ 2 * m → ∀ graph : SimpleGraph (Fin v), (∀ vertex, t < graph.degree vertex) →
      graph.edgeSet.ncard = m → diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)) ∧
    (∀ v : ℕ, n + 1 < v → v ≤ 2 * m → ∀ graph : SimpleGraph (Fin v), (∀ vertex, 0 < graph.degree vertex) →
      graph.edgeSet.ncard = m → diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)) := by
  classical
  constructor
  · intro all
    exact ⟨fun v _ room graph dense edges => all v room graph (fun vertex => Nat.zero_lt_of_lt (dense vertex)) edges,
      fun v _ room => all v room⟩
  · rintro ⟨spanning, wider⟩ v room graph nonisolated edges
    by_cases tiny : v ≤ n
    · exact smallOrSpanning graph (.inl (by simpa using tiny))
    by_cases size : v = n + 1
    · by_cases easy : ∃ vertex, graph.degree vertex ≤ t
      · exact smallOrSpanning graph (.inr ⟨by simpa using size, easy⟩)
      · push Not at easy
        exact spanning v size room graph easy edges
    · exact wider v (by omega) room graph nonisolated edges

theorem main : H1 → H2 → OMA.R_Erdos545_erdos_545_R1.H2 := by
  intro dense wide
  filter_upwards [dense, wide] with edges onSame onMore
  intro n t proper count
  exact (residualComparison edges n t).mpr ⟨onSame n t proper count, onMore n t proper count⟩

theorem necessary : OMA.R_Erdos545_erdos_545_R1.H2 → H1 ∧ H2 := by
  intro full
  constructor <;> filter_upwards [full] with edges solved <;> intro n t proper count
  · exact ((residualComparison edges n t).mp (solved n t proper count)).1
  · exact ((residualComparison edges n t).mp (solved n t proper count)).2

theorem exactReduction : OMA.R_Erdos545_erdos_545_R1.H2 ↔ H1 ∧ H2 := ⟨necessary, fun both => main both.1 both.2⟩

end OMA.R_Erdos545_erdos_545_R1_H2_R1
