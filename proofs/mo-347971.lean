import OMAStatements.S_mo_347971

namespace TitsCounterexample

open OMA.S_mo_347971

universe u v

private abbrev K := ULift.{u} (ZMod 2)
private abbrev V := ULift.{v} (Fin 3 → ZMod 2)
private abbrev Vertex₃ := Vertex K.{u} V.{v}
private abbrev Edge := Flag K.{u} V.{v} 2

private def pointCoords (i : Fin 4) : Fin 3 → ZMod 2 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]] i

private def point (i : Fin 4) : V :=
  ULift.up (pointCoords i)

private theorem point_nonzero : ∀ i : Fin 4, point.{v} i ≠ 0 := by
  have coordinates : ∀ i : Fin 4, ∃ k : Fin 3, pointCoords i k ≠ 0 := by decide
  intro i h
  obtain ⟨k, hk⟩ := coordinates i
  exact hk (congrArg (fun w : V.{v} => w.down k) h)

private theorem point_injective : Function.Injective point.{v} := by
  have coordinates : ∀ i j : Fin 4, (∀ k : Fin 3, pointCoords i k = pointCoords j k) → i = j := by
    decide
  intro i j h
  exact coordinates i j (fun k => congrArg (fun w : V.{v} => w.down k) h)

private theorem next_ne : ∀ i : Fin 4, i + 1 ≠ i := by decide

private def lineSpan (i : Fin 4) : Submodule K.{u} V :=
  Submodule.span K.{u} {point i}

private def planeSpan (i : Fin 4) : Submodule K.{u} V :=
  Submodule.span K.{u} {point i, point (i + 1)}

private theorem nonzero_mem_singleton {u v : V.{v}} (hu : u ≠ 0)
    (h : u ∈ Submodule.span K.{u} {v}) : u = v := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have hscalar : ∀ a : K.{u}, a = 0 ∨ a = 1 := by decide
  rcases hscalar a with hzero | hone
  · exact (hu (by simpa [hzero] using ha.symm)).elim
  · simpa [hone] using ha.symm

private theorem point_mem_line (i : Fin 4) : point.{v} i ∈ lineSpan.{u, v} i :=
  Submodule.subset_span (Set.mem_singleton _)

private theorem incidence (i j : Fin 4) :
    point.{v} j ∈ planeSpan.{u, v} i ↔ j = i ∨ j = i + 1 := by
  have coordinates : ∀ i j : Fin 4,
      (∃ a b : K.{u}, ∀ k : Fin 3, a.down * pointCoords i k + b.down * pointCoords (i + 1) k = pointCoords j k) ↔
        j = i ∨ j = i + 1 := by decide
  rw [planeSpan, Submodule.mem_span_pair, ← coordinates i j]
  refine exists_congr fun a => exists_congr fun b => ⟨?_, ?_⟩
  · intro h k
    exact congrArg (fun w : V.{v} => w.down k) h
  · intro h
    exact ULift.ext _ _ (funext h)

private theorem plane_ne_singleton (i : Fin 4) (v : V.{v}) :
    planeSpan.{u, v} i ≠ Submodule.span K.{u} {v} := by
  intro h
  have left : point i ∈ planeSpan i := (incidence i i).2 (Or.inl rfl)
  have right : point (i + 1) ∈ planeSpan i := (incidence i (i + 1)).2 (Or.inr rfl)
  rw [h] at left right
  exact next_ne i (point_injective ((nonzero_mem_singleton (point_nonzero _) right).trans
    (nonzero_mem_singleton (point_nonzero _) left).symm))

private def line (i : Fin 4) : Vertex₃ := ⟨lineSpan i, by
  constructor
  · exact bot_lt_iff_ne_bot.mpr fun h =>
      point_nonzero i ((Submodule.span_singleton_eq_bot).mp h)
  · apply lt_top_iff_ne_top.mpr
    intro h
    have hm : point (i + 1) ∈ lineSpan i := by rw [h]; exact Submodule.mem_top
    exact next_ne i (point_injective (nonzero_mem_singleton (point_nonzero _) hm))⟩

private def plane (i : Fin 4) : Vertex₃ := ⟨planeSpan i, by
  constructor
  · refine bot_lt_iff_ne_bot.mpr fun h => point_nonzero i ?_
    have hm := (incidence i i).2 (Or.inl rfl)
    rw [h] at hm
    exact (Submodule.mem_bot K.{u}).1 hm
  · apply lt_top_iff_ne_top.mpr
    intro h
    have hm : point (i + 2) ∈ planeSpan i := by rw [h]; exact Submodule.mem_top
    have excluded : ∀ i : Fin 4, ¬ (i + 2 = i ∨ i + 2 = i + 1) := by decide
    exact excluded i ((incidence i (i + 2)).1 hm)⟩

private theorem line_injective : Function.Injective line.{u, v} := by
  intro i j h
  have he : lineSpan i = lineSpan j := congrArg Subtype.val h
  have hm : point i ∈ lineSpan j := he ▸ point_mem_line i
  exact point_injective (nonzero_mem_singleton (point_nonzero i) hm)

private theorem plane_injective : Function.Injective plane.{u, v} := by
  have unique : ∀ i j : Fin 4, (i = j ∨ i = j + 1) →
      (i + 1 = j ∨ i + 1 = j + 1) → i = j := by decide
  intro i j h
  have he : planeSpan i = planeSpan j := congrArg Subtype.val h
  exact unique i j ((incidence j i).1 (he ▸ (incidence i i).2 (Or.inl rfl)))
    ((incidence j (i + 1)).1 (he ▸ (incidence i (i + 1)).2 (Or.inr rfl)))

private def red : Set Vertex₃ := Set.range line ∪ Set.range plane

private theorem line_lt_plane {i j : Fin 4} (h : j = i ∨ j = i + 1) :
    line.{u, v} j < plane i := by
  change lineSpan j < planeSpan i
  exact lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((incidence i j).2 h)))
    (plane_ne_singleton i (point j)).symm

private def edgeFlag {u v : Vertex₃.{u, v}} (h : u < v) : Edge :=
  OrderEmbedding.ofStrictMono ![u, v] (by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    exact h)

private def firstEdge (i : Fin 4) : Edge :=
  edgeFlag (line_lt_plane (i := i) (Or.inl rfl))

private def secondEdge (i : Fin 4) : Edge :=
  edgeFlag (line_lt_plane (i := i) (Or.inr rfl))

private noncomputable def cycle : Chain K.{u} V.{v} 2 :=
  ∑ i : Fin 4, (Finsupp.single (firstEdge i) 1 - Finsupp.single (secondEdge i) 1)

private def vertexFlag (v : Vertex₃.{u, v}) : Flag K.{u} V.{v} 1 :=
  OrderEmbedding.ofStrictMono (fun _ => v) (by intro i j hij; omega)

private theorem boundary_edge {u v : Vertex₃.{u, v}} (h : u < v) :
    boundary 1 (Finsupp.single (edgeFlag h) 1) =
      Finsupp.single (vertexFlag v) 1 - Finsupp.single (vertexFlag u) 1 := by
  have face₀ : (Fin.succAboveOrderEmb (0 : Fin 2)).trans (edgeFlag h) = vertexFlag v := by
    ext i
    fin_cases i
    rfl
  have face₁ : (Fin.succAboveOrderEmb (1 : Fin 2)).trans (edgeFlag h) = vertexFlag u := by
    ext i
    fin_cases i
    rfl
  simp [boundary, Finsupp.sum_single_index, Fin.sum_univ_two, face₀, face₁, sub_eq_add_neg]

private theorem cycle_is_cycle : IsCycle cycle.{u, v} := by
  change boundary 1 cycle = 0
  simp only [cycle, map_sum, map_sub, firstEdge, secondEdge, boundary_edge]
  let v (i : Fin 4) : Chain K.{u} V.{v} 1 := Finsupp.single (vertexFlag (line i)) 1
  calc
    _ = ∑ i : Fin 4, (v (i + 1) - v i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      abel
    _ = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) v)

private theorem edge_is_red {f : Edge.{u, v}} (h : (∃ i, firstEdge i = f) ∨ (∃ i, secondEdge i = f)) :
    ∀ j, f j ∈ red := by
  intro j
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases j
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl ⟨i + 1, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

private theorem cycle_is_red : IsRed red cycle.{u, v} := by
  classical
  intro f hf
  apply edge_is_red
  by_contra h
  push Not at h
  apply Finsupp.mem_support_iff.mp hf
  simp [cycle, h.1, h.2]

private theorem firstEdge_injective : Function.Injective firstEdge.{u, v} := by
  intro i j h
  exact plane_injective (congrArg (fun f : Edge.{u, v} => f 1) h)

private theorem secondEdge_ne_first (i j : Fin 4) : secondEdge.{u, v} i ≠ firstEdge j := by
  intro h
  have hij : i = j := plane_injective (congrArg (fun f : Edge.{u, v} => f 1) h)
  subst j
  exact next_ne i (line_injective (congrArg (fun f : Edge.{u, v} => f 0) h))

private theorem cycle_ne_zero : cycle.{u, v} ≠ 0 := by
  classical
  have coefficient : cycle.{u, v} (firstEdge 0) = 1 := by
    simp only [cycle, Finsupp.finsetSum_apply, Finsupp.sub_apply, Finsupp.single_apply,
      firstEdge_injective.eq_iff, secondEdge_ne_first, if_false, sub_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  intro h
  rw [h] at coefficient
  exact zero_ne_one coefficient

private theorem pair_proper (i j : Fin 3) : ({i, j} : Set (Fin 3)) ≠ Set.univ := by
  have third : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := third i j
  intro h
  have hk : k ∈ ({i, j} : Set (Fin 3)) := by rw [h]; trivial
  simp [hki, hkj] at hk

private theorem red_basis_point (b : Module.Basis (Fin 3) K.{u} V.{v}) (hb : RedBasis red b)
    (j : Fin 3) : ∃ i : Fin 4, b j = point i := by
  have proper : ({j} : Set (Fin 3)) ≠ Set.univ := by
    simpa only [Set.pair_eq_singleton] using pair_proper j j
  have hj := hb {j} ⟨j, rfl⟩ proper
  rw [Set.image_singleton] at hj
  obtain ⟨vertex, hv, he⟩ := hj
  rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨i, nonzero_mem_singleton (b.ne_zero j) ?_⟩
    change b j ∈ lineSpan i
    rw [show lineSpan i = Submodule.span K.{u} {b j} from he]
    exact Submodule.subset_span (Set.mem_singleton _)
  · exact (plane_ne_singleton i (b j) he).elim

private theorem red_basis_pair (b : Module.Basis (Fin 3) K.{u} V.{v}) (hb : RedBasis red b)
    {i j : Fin 3} (hij : i ≠ j) :
    ∃ p : Fin 4, b i ∈ planeSpan.{u, v} p ∧ b j ∈ planeSpan.{u, v} p := by
  have hp := hb {i, j} ⟨i, Or.inl rfl⟩ (pair_proper i j)
  rw [Set.image_insert_eq, Set.image_singleton] at hp
  obtain ⟨vertex, hv, he⟩ := hp
  have left : b i ∈ Submodule.span K.{u} ({b i, b j} : Set V.{v}) :=
    Submodule.subset_span (Or.inl rfl)
  have right : b j ∈ Submodule.span K.{u} ({b i, b j} : Set V.{v}) :=
    Submodule.subset_span (Or.inr rfl)
  rcases hv with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · change lineSpan p = _ at he
    rw [← he] at left right
    exact (hij (b.injective ((nonzero_mem_singleton (b.ne_zero i) left).trans
      (nonzero_mem_singleton (b.ne_zero j) right).symm))).elim
  · change planeSpan p = _ at he
    rw [← he] at left right
    exact ⟨p, left, right⟩

private def adjacent (i j : Fin 4) : Prop :=
  ∃ p : Fin 4, (i = p ∨ i = p + 1) ∧ (j = p ∨ j = p + 1)

private theorem no_red_basis (b : Module.Basis (Fin 3) K.{u} V.{v}) : ¬ RedBasis red b := by
  have no_triangle : ∀ i j k : Fin 4, i ≠ j → j ≠ k → k ≠ i →
      adjacent i j → adjacent j k → adjacent k i → False := by
    unfold adjacent
    decide
  intro hb
  choose p hp using red_basis_point b hb
  have injective : Function.Injective p := fun i j h =>
    b.injective ((hp i).trans (h ▸ (hp j).symm))
  have connected {i j : Fin 3} (hij : i ≠ j) : adjacent (p i) (p j) := by
    obtain ⟨q, hi, hj⟩ := red_basis_pair b hb hij
    rw [hp i] at hi
    rw [hp j] at hj
    exact ⟨q, (incidence q (p i)).1 hi, (incidence q (p j)).1 hj⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  exact no_triangle (p 0) (p 1) (p 2) (injective.ne h01) (injective.ne h12)
    (injective.ne h20) (connected h01) (connected h12) (connected h20)

private theorem finrank_three : Module.finrank K.{u} V.{v} = 3 := by
  let b := (Pi.basisFun (ZMod 2) (Fin 3)).map (ULift.moduleEquiv.symm :
    (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] V.{v})
  let lifted := b.mapCoeffs (ULift.ringEquiv : K.{u} ≃+* ZMod 2).symm (fun _ _ => rfl)
  exact Module.finrank_eq_card_basis lifted

end TitsCounterexample

open OMA.S_mo_347971 TitsCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347971.main) := by
  intro h
  have hc := h K V 2 finrank_three red cycle cycle_is_cycle cycle_is_red
  have empty_generators :
      {a | ∃ b : Module.Basis (Fin 3) _ _, RedBasis red b ∧ apartment b = a} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨b, hb, _⟩
    exact no_red_basis b hb
  rw [empty_generators, Submodule.span_empty] at hc
  exact cycle_ne_zero ((Submodule.mem_bot ℤ).1 hc)
