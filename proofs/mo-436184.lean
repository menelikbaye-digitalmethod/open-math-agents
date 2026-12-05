import OMAStatements.S_mo_436184
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
An inradius counterexample in the usual lamplighter Cayley graph. Partition
an interval into equally sized blocks and require that each block has a lit
lamp. One can clear the nearest block with a short walk, while the boundary
ratio grows exponentially in the block length. Every outside state can
move its cursor in an infinite ray entirely in the complement.
-/


namespace OMA.Lamplighter

open scoped Classical

universe u

private abbrev Lamp := ULift.{u} (Multiplicative (ZMod 2))
private abbrev Position := Multiplicative ℤ
private abbrev Wreath := Lamp.{u} ≀ᵣ Position

private def lit : Lamp.{u} := ULift.up (Multiplicative.ofAdd 1)

private theorem lit_ne_one : lit ≠ 1 := by decide
private theorem lit_mul_lit : lit * lit = 1 := by decide

private def rawState (s : Finset ℤ) (i : ℤ) : Wreath :=
  ⟨fun j => if j.toAdd ∈ s then lit else 1, Multiplicative.ofAdd i⟩

private def rawMove : Wreath := rawState ∅ 1
private def rawToggle : Wreath := rawState {0} 0

private def rawGenerators : Set Wreath := {rawMove, rawToggle}
private def generated : Subgroup Wreath := Subgroup.closure rawGenerators
private abbrev Lamplighter := ↥generated

private theorem rawMove_mem : rawMove ∈ generated :=
  Subgroup.subset_closure (by simp [rawGenerators])

private theorem rawToggle_mem : rawToggle ∈ generated :=
  Subgroup.subset_closure (by simp [rawGenerators])

private def move : Lamplighter := ⟨rawMove, rawMove_mem⟩
private def toggle : Lamplighter := ⟨rawToggle, rawToggle_mem⟩

private noncomputable def generators : Finset Lamplighter := {move, toggle}

private theorem generators_closure : Subgroup.closure (generators : Set Lamplighter) = ⊤ := by
  classical
  apply top_unique
  intro x _
  have hle : generated ≤ (Subgroup.closure (generators : Set Lamplighter)).map generated.subtype := by
    refine (Subgroup.closure_le _).2 ?_
    intro g hg
    simp only [rawGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨move, Subgroup.subset_closure (by simp [generators]), rfl⟩
    · exact ⟨toggle, Subgroup.subset_closure (by simp [generators]), rfl⟩
  obtain ⟨y, hy, heq⟩ := hle x.property
  exact (Subtype.ext heq) ▸ hy

private theorem rawState_mul_shift (s : Finset ℤ) (i z : ℤ) :
    rawState s i * rawState ∅ z = rawState s (i + z) := by
  apply RegularWreathProduct.ext
  · funext j
    simp [rawState]
  · rfl

private theorem raw_shift_mem (z : ℤ) : rawState ∅ z ∈ generated := by
  have hraw (j : ℤ) :
      rawState ∅ j = (RegularWreathProduct.inl (Multiplicative.ofAdd j) : Wreath) := by
    apply RegularWreathProduct.ext
    · funext x
      simp [rawState]
    · rfl
  have hz : (Multiplicative.ofAdd (1 : ℤ)) ^ z = Multiplicative.ofAdd z := by
    change Multiplicative.ofAdd (z • (1 : ℤ)) = Multiplicative.ofAdd z
    simp
  have heq : rawMove ^ z = rawState ∅ z := by
    rw [rawMove, hraw, ← map_zpow, hz, ← hraw]
  rw [← heq]
  exact generated.zpow_mem rawMove_mem z

private theorem rawState_mul_toggle (s : Finset ℤ) (i j : ℤ) :
    rawState s i * rawState {j - i} 0 =
      rawState (if j ∈ s then s.erase j else insert j s) i := by
  apply RegularWreathProduct.ext
  · funext x
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply, rawState, Finset.mem_singleton]
    change (if x.toAdd ∈ s then lit else 1) *
      (if -i + x.toAdd = j - i then lit else 1) = _
    have hshift : -i + x.toAdd = j - i ↔ x.toAdd = j := by omega
    by_cases hx : x.toAdd = j
    · have hzero : -i + j = j - i := by omega
      by_cases hj : j ∈ s <;> simp [hx, hzero, hj, lit_mul_lit]
    · have hx' := mt hshift.mp hx
      by_cases hj : j ∈ s <;> simp [hx', hx, hj, Finset.mem_erase]
  · change Multiplicative.ofAdd (i + 0) = Multiplicative.ofAdd i
    rw [add_zero]

private theorem raw_singleton_mem (j : ℤ) : rawState {j} 0 ∈ generated := by
  have hfirst : rawState ∅ j * rawState {0} 0 = rawState {j} j := by
    simpa using rawState_mul_toggle ∅ j j
  have hsecond : rawState {j} j * rawState ∅ (-j) = rawState {j} 0 := by
    simpa using rawState_mul_shift {j} j (-j)
  rw [← hsecond, ← hfirst]
  exact generated.mul_mem
    (generated.mul_mem (raw_shift_mem j) rawToggle_mem) (raw_shift_mem (-j))

private theorem rawState_mem (s : Finset ℤ) (i : ℤ) : rawState s i ∈ generated := by
  have hs : rawState s 0 ∈ generated := by
    induction s using Finset.induction_on with
    | empty => exact raw_shift_mem 0
    | @insert j t hj ht =>
      have heq := rawState_mul_toggle t 0 j
      simp [hj] at heq
      rw [← heq]
      exact generated.mul_mem ht (raw_singleton_mem j)
  simpa [rawState_mul_shift] using generated.mul_mem hs (raw_shift_mem i)

private def state (s : Finset ℤ) (i : ℤ) : Lamplighter :=
  ⟨rawState s i, rawState_mem s i⟩

private def cursor (x : Lamplighter) : ℤ := x.val.right.toAdd
private def lampState (x : Lamplighter) : Position → Lamp := x.val.left

private theorem state_cursor (s : Finset ℤ) (i : ℤ) : cursor (state s i) = i := rfl

private theorem state_shift (s : Finset ℤ) (i z : ℤ) :
    state s i * state ∅ z = state s (i + z) :=
  Subtype.ext (rawState_mul_shift s i z)

private theorem state_toggle (s : Finset ℤ) (i : ℤ) :
    state s i * toggle = state (if i ∈ s then s.erase i else insert i s) i := by
  apply Subtype.ext
  change rawState s i * rawState {0} 0 = rawState _ i
  simpa using rawState_mul_toggle s i i

private theorem cursor_shift (x : Lamplighter) (z : ℤ) :
    cursor (x * state ∅ z) = cursor x + z := rfl

private theorem lampState_shift (x : Lamplighter) (z : ℤ) :
    lampState (x * state ∅ z) = lampState x := by
  funext j
  simp [lampState, state, rawState]

private theorem state_inj : Function.Injective (fun v : Finset ℤ × ℤ => state v.1 v.2) := by
  intro x y h
  apply Prod.ext
  · ext j
    have hj := congrArg (fun x => lampState x (Multiplicative.ofAdd j)) h
    change (if j ∈ x.1 then lit else 1) = (if j ∈ y.1 then lit else 1) at hj
    by_cases hx : j ∈ x.1 <;> by_cases hy : j ∈ y.1 <;>
      simp_all [lit_ne_one, Ne.symm lit_ne_one]
  · exact congrArg cursor h

private theorem state_eq_fields {s t : Finset ℤ} {i j : ℤ} (h : state s i = state t j) : s = t ∧ i = j := by
  have hh : (s, i) = (t, j) := state_inj h
  exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩

private instance : Infinite Lamplighter :=
  Infinite.of_injective (state ∅) (fun _ _ h => congrArg cursor h)

open OMA.S_mo_436184

private noncomputable def graph : SimpleGraph Lamplighter := cayley generators

private theorem state_identity : state ∅ 0 = 1 := by
  apply Subtype.ext
  apply RegularWreathProduct.ext
  · funext i
    simp [state, rawState]
  · rfl

private theorem move_eq : move = state ∅ 1 := rfl

private theorem move_inv : move⁻¹ = state ∅ (-1) := by
  apply mul_left_cancel (a := move)
  rw [mul_inv_cancel, move_eq, state_shift]
  simpa using state_identity.symm

private theorem toggle_inv : toggle⁻¹ = toggle := by
  apply mul_left_cancel (a := toggle)
  rw [mul_inv_cancel]
  change 1 = state {0} 0 * toggle
  rw [state_toggle]
  simpa using state_identity.symm

private theorem toggle_ne_one : toggle ≠ 1 := by
  intro h
  have h' : state {0} 0 = state ∅ 0 := h.trans state_identity.symm
  have hs : ({0} : Finset ℤ) = ∅ := (state_eq_fields h').1
  simp at hs

private theorem adj_forward (x : Lamplighter) : graph.Adj x (x * move) := by
  refine ⟨?_, Or.inl ⟨move, by simp [generators], rfl⟩⟩
  intro h
  have heq := congrArg cursor h
  rw [move_eq, cursor_shift] at heq
  omega

private theorem adj_backward (x : Lamplighter) : graph.Adj x (x * move⁻¹) := by
  have h := (adj_forward (x * move⁻¹)).symm
  simpa [mul_assoc] using h

private theorem adj_toggle (x : Lamplighter) : graph.Adj x (x * toggle) := by
  refine ⟨?_, Or.inl ⟨toggle, by simp [generators], rfl⟩⟩
  intro h
  apply toggle_ne_one
  apply mul_left_cancel (a := x)
  simpa using h.symm

private theorem neighbor_cases {x y : Lamplighter} (h : graph.Adj x y) :
    y = x * move ∨ y = x * move⁻¹ ∨ y = x * toggle := by
  rcases h.2 with ⟨s, hs, hxy⟩ | ⟨s, hs, hyx⟩
  · simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Or.inl hxy.symm
    · exact Or.inr (Or.inr hxy.symm)
  · have hxy : y = x * s⁻¹ := by
      calc
        y = (y * s) * s⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [hyx]
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Or.inr (Or.inl hxy)
    · exact Or.inr (Or.inr (by simpa [toggle_inv] using hxy))

private theorem walk_shift {x : Lamplighter} {dir : ℤ}
    (hdir : dir = 1 ∨ dir = -1) (n : ℕ) :
    ∃ p : graph.Walk x (x * state ∅ (dir * n)), p.length = n := by
  induction n with
  | zero => simp [state_identity] <;> exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    have heq : x * state ∅ (dir * ((n + 1 : ℕ) : ℤ)) =
        (x * state ∅ (dir * n)) * state ∅ dir := by
      rw [mul_assoc, state_shift]
      push_cast
      ring_nf
    have hstep :
        graph.Adj (x * state ∅ (dir * n)) (x * state ∅ (dir * ((n + 1 : ℕ) : ℤ))) := by
      rw [heq]
      rcases hdir with rfl | rfl
      · rw [← move_eq]
        exact adj_forward _
      · rw [← move_inv]
        exact adj_backward _
    exact ⟨p.concat hstep, by simp [hp]⟩

/-- A finite set defined by an interval of cursor positions and a cursor-independent
condition on lamp configurations has only infinite complement components. -/
private theorem complement_infinite (A : Finset Lamplighter) (M : ℤ)
    (allowed : (Position → Lamp) → Prop)
    (hA : ∀ x, x ∈ A ↔ allowed (lampState x) ∧ 0 ≤ cursor x ∧ cursor x < M) :
    InfiniteComplementComponents graph A := by
  change ∀ x : ((A : Set Lamplighter)ᶜ : Set Lamplighter),
    Set.Infinite {y | (graph.induce ((A : Set Lamplighter)ᶜ)).Reachable x y}
  intro x
  let outside := (A : Set Lamplighter)ᶜ
  let dir : ℤ := if cursor x.val < 0 then -1 else 1
  have hstay (n : ℕ) : x.val * state ∅ (dir * n) ∈ outside := by
    change x.val * state ∅ (dir * n) ∉ A
    intro hx
    obtain ⟨hLamp, hleft, hright⟩ := (hA _).mp hx
    rw [lampState_shift] at hLamp
    rw [cursor_shift] at hleft hright
    by_cases hneg : cursor x.val < 0
    · simp [dir, hneg] at hleft
      omega
    · have hM : M ≤ cursor x.val := by
        by_contra h
        exact x.property ((hA _).mpr ⟨hLamp, by omega, by omega⟩)
      simp [dir, hneg] at hright
      omega
  let f (n : ℕ) : outside := ⟨x.val * state ∅ (dir * n), hstay n⟩
  have hzero : f 0 = x := Subtype.ext (by simp [f, state_identity])
  have hadj (n : ℕ) : (graph.induce outside).Adj (f n) (f (n + 1)) := by
    change graph.Adj (x.val * state ∅ (dir * n))
      (x.val * state ∅ (dir * ((n + 1 : ℕ) : ℤ)))
    have heq : dir * ((n + 1 : ℕ) : ℤ) = dir * n + dir := by push_cast; ring
    rw [heq, ← state_shift ∅, ← mul_assoc]
    by_cases hneg : cursor x.val < 0
    · have hd : state ∅ dir = move⁻¹ := by simp [dir, hneg, move_inv]
      rw [hd]
      exact adj_backward _
    · have hd : state ∅ dir = move := by simp [dir, hneg, move_eq]
      rw [hd]
      exact adj_forward _
  have hreach (n : ℕ) : (graph.induce outside).Reachable x (f n) := by
    induction n with
    | zero => rw [hzero]
    | succ n ih => exact ih.trans (hadj n).reachable
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg (fun z : outside => cursor z.val) hab
    change cursor (x.val * state ∅ (dir * a)) =
      cursor (x.val * state ∅ (dir * b)) at h
    rw [cursor_shift, cursor_shift] at h
    by_cases hneg : cursor x.val < 0 <;> simp [dir, hneg] at h <;> omega
  exact Set.infinite_of_injective_forall_mem hinj hreach

private abbrev Pattern (r : ℕ) := {s : Finset (Fin r) // s.Nonempty}

private theorem card_pattern (r : ℕ) : Fintype.card (Pattern r) = 2^r - 1 := by
  calc
    _ = Fintype.card {s : Finset (Fin r) // ¬ s = ∅} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.nonempty_iff_ne_empty)
    _ = _ := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_finset, Fintype.card_fin]

private def slot {b r : ℕ} (p : Fin b × Fin r) : ℤ :=
  ((finProdFinEquiv p).val : ℤ)

private theorem slot_val {b r : ℕ} (p : Fin b × Fin r) :
    slot p = (p.2.val : ℤ) + (r : ℤ) * (p.1.val : ℤ) := by
  change ((p.2.val + r * p.1.val : ℕ) : ℤ) = _
  simp only [Nat.cast_add, Nat.cast_mul]

private theorem slot_inj {b r : ℕ} : Function.Injective (slot (b := b) (r := r)) := by
  intro x y h
  apply finProdFinEquiv.injective
  apply Fin.ext
  unfold slot at h
  exact_mod_cast h

private def litSlots {b r : ℕ} (F : Fin b → Finset (Fin r)) : Finset ℤ :=
  Finset.univ.biUnion fun i => (F i).image fun j => slot (i, j)

private theorem mem_litSlots {b r : ℕ} (F : Fin b → Finset (Fin r)) (p : Fin b × Fin r) :
    slot p ∈ litSlots F ↔ p.2 ∈ F p.1 := by
  constructor
  · intro hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, hj, h⟩ := Finset.mem_image.mp hi
    have hp' : (i, j) = p := slot_inj h
    simpa [← hp'] using hj
  · intro hp
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun j => slot (p.1, j)) hp⟩

private theorem litSlots_in_interval {b r : ℕ} {F : Fin b → Finset (Fin r)} {j : ℤ}
    (hj : j ∈ litSlots F) : 0 ≤ j ∧ j < (b * r : ℕ) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨by unfold slot; positivity, by
    unfold slot
    exact_mod_cast (finProdFinEquiv (i, k)).isLt⟩

private theorem litSlots_inj {b r : ℕ} :
    Function.Injective (litSlots (b := b) (r := r)) := by
  intro F G h
  funext i
  ext j
  rw [← mem_litSlots F (i, j), h, mem_litSlots G (i, j)]

private def config {b r : ℕ} (F : Fin b → Pattern r) : Finset ℤ :=
  litSlots fun i => (F i).val

private def allowed {b r : ℕ} (F : Position → Lamp) : Prop :=
  ∃ C : Fin b → Pattern r, F = fun j => if j.toAdd ∈ config C then lit else 1

private def stateEmbedding (b r : ℕ) : ((Fin b → Pattern r) × Fin (b * r)) ↪ Lamplighter where
  toFun p := state (config p.1) (p.2.val : ℤ)
  inj' := by
    intro x y h
    have hh := state_eq_fields h
    apply Prod.ext
    · have heq := litSlots_inj (hh.1)
      funext i
      exact Subtype.ext (congrFun heq i)
    · apply Fin.ext
      exact_mod_cast hh.2

private noncomputable def region (b r : ℕ) : Finset Lamplighter :=
  Finset.univ.map (stateEmbedding b r)

private theorem region_card (b r : ℕ) :
    (region b r).card = b * r * (2^r - 1)^b := by
  simp [region, Fintype.card_prod, card_pattern, Nat.mul_comm]

private theorem mem_region {b r : ℕ} {x : Lamplighter} :
    x ∈ region b r ↔
      allowed (b := b) (r := r) (lampState x) ∧ 0 ≤ cursor x ∧ cursor x < (b * r : ℕ) := by
  constructor
  · intro hx
    obtain ⟨⟨C, p⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨⟨C, rfl⟩, by
      change 0 ≤ (p.val : ℤ)
      positivity, by
      change (p.val : ℤ) < ((b * r : ℕ) : ℤ)
      exact_mod_cast p.isLt⟩
  · rintro ⟨⟨C, hC⟩, h0, hM⟩
    let p : Fin (b * r) := ⟨(cursor x).toNat, by omega⟩
    refine Finset.mem_map.mpr ⟨(C, p), Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · exact hC.symm
    · change (p.val : ℤ) = cursor x
      exact Int.toNat_of_nonneg h0

private theorem region_complement (b r : ℕ) :
    InfiniteComplementComponents graph (region b r) :=
  complement_infinite _ (b * r : ℕ) (allowed (b := b) (r := r)) (fun _ => mem_region)
private theorem erase_step (s : Finset ℤ) (i : ℤ) :
    ∃ p : graph.Walk (state s i) (state (s.erase i) (i + 1)), p.length ≤ 2 := by
  have hmove (t : Finset ℤ) (j : ℤ) : graph.Adj (state t j) (state t (j + 1)) := by
    simpa [move_eq, state_shift] using adj_forward (state t j)
  by_cases hi : i ∈ s
  · have hflip : graph.Adj (state s i) (state (s.erase i) i) := by
      simpa [state_toggle, hi] using adj_toggle (state s i)
    exact ⟨(SimpleGraph.Walk.cons hflip SimpleGraph.Walk.nil).concat (hmove _ _), by simp⟩
  · have hkept : s.erase i = s := Finset.erase_eq_of_notMem hi
    rw [hkept]
    exact ⟨SimpleGraph.Walk.cons (hmove s i) SimpleGraph.Walk.nil, by simp⟩

private theorem clear_interval (s : Finset ℤ) (i : ℤ) (r : ℕ) :
    ∃ (t : Finset ℤ) (p : graph.Walk (state s i) (state t (i + r))),
      p.length ≤ 2 * r ∧ t ⊆ s ∧ ∀ j, i ≤ j → j < i + r → j ∉ t := by
  induction r generalizing s i with
  | zero =>
    have hzero : i + ((0 : ℕ) : ℤ) = i := by simp
    rw [hzero]
    exact ⟨s, SimpleGraph.Walk.nil, by simp, fun _ h => h,
      fun _ h₁ h₂ => (not_lt_of_ge h₁ h₂).elim⟩
  | succ r ih =>
    obtain ⟨p, hp⟩ := erase_step s i
    obtain ⟨t, q, hq, hsubset, hclear⟩ := ih (s.erase i) (i + 1)
    have hsum : i + ((r + 1 : ℕ) : ℤ) = i + 1 + (r : ℤ) := by omega
    rw [hsum]
    refine ⟨t, p.append q, ?_, hsubset.trans (Finset.erase_subset _ _), ?_⟩
    · rw [SimpleGraph.Walk.length_append]
      omega
    · intro j hj htop hjt
      by_cases heq : j = i
      · subst j
        exact Finset.notMem_erase i s (hsubset hjt)
      · exact hclear j (by omega) htop hjt

private theorem region_near_outside {b r : ℕ} {x : Lamplighter} (hx : x ∈ region b r) :
    ∃ y : Lamplighter, y ∉ region b r ∧ graph.dist x y ≤ 3 * r := by
  obtain ⟨⟨C, cursorSlot⟩, _, rfl⟩ := Finset.mem_map.mp hx
  let block := (finProdFinEquiv : Fin b × Fin r ≃ Fin (b * r)).symm cursorSlot
  let lo : ℤ := (r : ℤ) * (block.1.val : ℤ)
  have hpos : (cursorSlot.val : ℤ) = (block.2.val : ℤ) + lo := by
    have heq : slot block = (cursorSlot.val : ℤ) := by
      dsimp only [slot, block]
      rw [Equiv.apply_symm_apply]
    exact heq.symm.trans (slot_val block)
  have hshift :
      state (config C) (cursorSlot.val : ℤ) * state ∅ ((-1 : ℤ) * block.2.val) =
        state (config C) lo := by
    rw [state_shift]
    congr 1
    omega
  obtain ⟨p, hp⟩ : ∃ p : graph.Walk (state (config C) (cursorSlot.val : ℤ))
      (state (config C) lo), p.length = block.2.val := by
    have hw := walk_shift (x := state (config C) (cursorSlot.val : ℤ))
      (dir := -1) (Or.inr rfl) block.2.val
    rw [hshift] at hw
    exact hw
  obtain ⟨t, q, hq, _, hclear⟩ := clear_interval (config C) lo r
  refine ⟨state t (lo + r), ?_, ?_⟩
  · intro hout
    obtain ⟨⟨C', p'⟩, _, hy⟩ := Finset.mem_map.mp hout
    have ht : config C' = t := (state_eq_fields hy).1
    obtain ⟨j, hj⟩ := (C' block.1).property
    have hjmem : slot (block.1, j) ∈ config C' := (mem_litSlots _ _).mpr hj
    rw [ht] at hjmem
    apply hclear _ _ _ hjmem
    · rw [slot_val]
      dsimp [lo]
      omega
    · rw [slot_val]
      dsimp [lo]
      have hlt : (j.val : ℤ) < (r : ℤ) := by exact_mod_cast j.isLt
      omega
  · have hd := SimpleGraph.dist_le (p.append q)
    rw [SimpleGraph.Walk.length_append, hp] at hd
    exact hd.trans (by have hlt := block.2.isLt; omega)

private theorem region_inradius {b r : ℕ} (hne : (region.{u} b r).Nonempty) :
    inradius graph.{u} (region.{u} b r) ≤ 3 * r := by
  unfold inradius
  apply csSup_le
  · obtain ⟨x, hx⟩ := hne
    exact ⟨0, x, hx, fun w hw => (Nat.not_lt_zero _ hw).elim⟩
  · rintro n ⟨x, hx, hball⟩
    obtain ⟨y, hy, hdist⟩ := region_near_outside hx
    exact le_of_not_gt (fun h => hy (hball y (hdist.trans_lt h)))

private def flipSet {V : Type*} [DecidableEq V] (s : Finset V) (a : V) : Finset V :=
  if a ∈ s then s.erase a else insert a s

private theorem mem_flipSet {V : Type*} [DecidableEq V] (s : Finset V) (a x : V) :
    x ∈ flipSet s a ↔ if x = a then x ∉ s else x ∈ s := by
  by_cases h : x = a
  · subst x
    by_cases ha : a ∈ s <;> simp [flipSet, ha]
  · by_cases ha : a ∈ s <;> simp [flipSet, h, ha, Finset.mem_erase]

private theorem litSlots_flip {b r : ℕ} (F : Fin b → Finset (Fin r))
    (i : Fin b) (j : Fin r) :
    flipSet (litSlots F) (slot (i, j)) = litSlots (Function.update F i (flipSet (F i) j)) := by
  ext x
  by_cases hx : x ∈ Set.range (slot (b := b) (r := r))
  · obtain ⟨⟨i', j'⟩, rfl⟩ := hx
    by_cases hi' : i' = i
    · subst i'
      have heq : slot (i, j') = slot (i, j) ↔ j' = j :=
        ⟨fun h => congrArg Prod.snd (slot_inj h), fun h => by rw [h]⟩
      simp [mem_flipSet, heq, mem_litSlots]
    · have heq : slot (i', j') ≠ slot (i, j) := fun h =>
        hi' (congrArg Prod.fst (slot_inj h))
      simp [mem_flipSet, heq, mem_litSlots, Function.update_of_ne hi']
  · have hno (G : Fin b → Finset (Fin r)) : x ∉ litSlots G := by
      intro h
      obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hl
      exact hx ⟨(l, k), hk⟩
    have hne : x ≠ slot (i, j) := fun h => hx ⟨(i, j), h.symm⟩
    simp [mem_flipSet, hne, hno]

private noncomputable def moveBoundary (b r : ℕ) : Finset Lamplighter :=
  (Finset.univ : Finset ((Fin b → Pattern r) × Bool)).image fun x =>
    state (config x.1) (if x.2 then (b * r : ℕ) else -1)

private abbrev MissingBlock (b r : ℕ) :=
  Σ p : Fin b × Fin r, ({i : Fin b // i ≠ p.1} → Pattern r)

private def fromMissing {b r : ℕ} (m : MissingBlock b r) : Lamplighter :=
  state (litSlots fun i => if hi : i ≠ m.1.1 then (m.2 ⟨i, hi⟩).val else ∅) (slot m.1)

private noncomputable def toggleBoundary (b r : ℕ) : Finset Lamplighter :=
  Finset.univ.image (fromMissing (b := b) (r := r))

private theorem moveBoundary_card_le (b r : ℕ) :
    (moveBoundary b r).card ≤ 2 * (2^r - 1)^b := by
  calc
    _ ≤ (Finset.univ : Finset ((Fin b → Pattern r) × Bool)).card := Finset.card_image_le
    _ = _ := by simp [Fintype.card_prod, card_pattern, Nat.mul_comm]

private theorem toggleBoundary_card_le (b r : ℕ) :
    (toggleBoundary b r).card ≤ b * r * (2^r - 1)^(b-1) := by
  calc
    _ ≤ (Finset.univ : Finset (MissingBlock b r)).card := Finset.card_image_le
    _ = _ := by
      simp [MissingBlock, Fintype.card_sigma, Fintype.card_subtype_compl,
        card_pattern, Fintype.card_prod]

private theorem boundary_covered (b r : ℕ) :
    outerBoundary graph (region b r) ⊆ (↑(moveBoundary b r ∪ toggleBoundary b r) : Set Lamplighter) := by
  intro y hy
  obtain ⟨hnot, x, hx, hadj⟩ := hy
  obtain ⟨⟨C, p⟩, _, rfl⟩ := Finset.mem_map.mp hx
  change graph.Adj (state (config C) (p.val : ℤ)) y at hadj
  change y ∉ region b r at hnot
  change y ∈ moveBoundary b r ∪ toggleBoundary b r
  have hp : (p.val : ℤ) < (b * r : ℕ) := by exact_mod_cast p.isLt
  have hm (j : ℤ) (h0 : 0 ≤ j) (hj : j < (b * r : ℕ)) : state (config C) j ∈ region b r :=
    mem_region.mpr ⟨⟨C, rfl⟩, h0, hj⟩
  rcases neighbor_cases hadj with rfl | rfl | rfl
  · rw [move_eq, state_shift] at hnot ⊢
    have hpos : (p.val : ℤ) + 1 = (b * r : ℕ) := by
      by_contra h
      exact hnot (hm _ (by omega) (by omega))
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(C, true), Finset.mem_univ _, by simp [hpos]⟩
  · rw [move_inv, state_shift] at hnot ⊢
    have hpos : (p.val : ℤ) + -1 = -1 := by
      by_contra h
      exact hnot (hm _ (by omega) (by omega))
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(C, false), Finset.mem_univ _, by simp [hpos]⟩
  · let coord := (finProdFinEquiv : Fin b × Fin r ≃ Fin (b * r)).symm p
    have hpos : slot coord = (p.val : ℤ) := by
      dsimp only [slot, coord]
      rw [Equiv.apply_symm_apply]
    let new := flipSet (C coord.1).val coord.2
    let patterns := Function.update (fun i => (C i).val) coord.1 new
    have hstate : state (config C) (p.val : ℤ) * toggle =
        state (litSlots patterns) (slot coord) := by
      rw [state_toggle, ← hpos]
      change state (flipSet (litSlots (fun i => (C i).val)) (slot coord)) _ = _
      rw [litSlots_flip]
    have hnew : new = ∅ := by
      by_contra h
      let C' := Function.update C coord.1 ⟨new, Finset.nonempty_iff_ne_empty.mpr h⟩
      have hpat : (fun i => (C' i).val) = patterns := by
        funext i
        by_cases hi : i = coord.1
        · subst i
          simp [C', patterns]
        · simp [C', patterns, Function.update_of_ne hi]
      apply hnot
      rw [hstate, ← hpat, hpos]
      exact mem_region.mpr ⟨⟨C', rfl⟩, by simp [state_cursor], hp⟩
    apply Finset.mem_union_right
    let m : MissingBlock b r := ⟨coord, fun i => C i.val⟩
    refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩
    rw [hstate]
    unfold fromMissing
    change state (litSlots (fun i => if hi : i ≠ coord.1 then (C i).val else ∅)) (slot coord) = _
    congr 1
    apply congrArg litSlots
    funext i
    by_cases hi : i = coord.1
    · subst i
      simp [patterns, hnew]
    · simp [hi, patterns]

private theorem region_boundary (b r : ℕ) :
    (outerBoundary graph (region b r)).ncard ≤ 2 * (2^r - 1)^b + b * r * (2^r - 1)^(b-1) := by
  calc
    _ ≤ (↑(moveBoundary b r ∪ toggleBoundary b r) : Set Lamplighter).ncard :=
      Set.ncard_le_ncard (boundary_covered b r) (Finset.finite_toSet _)
    _ = (moveBoundary b r ∪ toggleBoundary b r).card := Set.ncard_coe_finset _
    _ ≤ (moveBoundary b r).card + (toggleBoundary b r).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (moveBoundary_card_le b r) (toggleBoundary_card_le b r)

open Filter

private theorem exponential_gap (K k : ℝ) (hK : 0 < K) :
    ∃ r : ℕ, 0 < r ∧ 3 * (K * (3 * (r : ℝ))^k) < ((2^r - 1 : ℕ) : ℝ) := by
  let D : ℝ := 12 * K * (3 : ℝ)^k
  have hD : 0 < D := by unfold D; positivity
  have hlo := isLittleO_rpow_exp_pos_mul_atTop k (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hEventually : ∀ᶠ r : ℕ in atTop,
      ‖(r : ℝ)^k‖ ≤ (1/D) * ‖Real.exp (Real.log 2 * (r : ℝ))‖ :=
    tendsto_natCast_atTop_atTop.eventually (hlo.bound (show 0 < 1/D from by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  let r := max N 1
  have hr : 0 < r := lt_of_lt_of_le (by decide : 0 < 1) (le_max_right _ _)
  refine ⟨r, hr, ?_⟩
  have hexp : Real.exp (Real.log 2 * (r : ℝ)) = (2 : ℝ)^r := by
    rw [← Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)), Real.rpow_natCast]
  have hbase := hN r (le_max_left _ _)
  have hnonneg : 0 ≤ (r : ℝ)^k := Real.rpow_nonneg (by positivity) _
  rw [hexp, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^r)] at hbase
  have hprod : (r : ℝ)^k * D ≤ (2 : ℝ)^r := (le_div_iff₀ hD).mp (by
    simpa [div_eq_mul_inv, mul_comm] using hbase)
  have hmul : 12 * (K * (3 * (r : ℝ))^k) ≤ (2 : ℝ)^r := by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) (by positivity)]
    simpa [D, mul_assoc, mul_left_comm, mul_comm] using hprod
  have htwo : 2 ≤ (2 : ℝ)^r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ r from hr)
  have hnat : 1 ≤ (2 : ℕ)^r := Nat.succ_le_of_lt (pow_pos (by decide) _)
  rw [Nat.cast_sub hnat, Nat.cast_pow]
  norm_num
  linarith

end OMA.Lamplighter

open OMA.Lamplighter OMA.S_mo_436184 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436184.main) := by
  intro h
  obtain ⟨K, k, hK, hk, hineq⟩ := h Lamplighter generators generators_closure
  obtain ⟨r, hr, hgap⟩ := exponential_gap K k hK
  let b : ℕ := 2^r - 1
  let A := region b r
  have hb : 0 < b := by
    have ht : 1 < (2 : ℕ)^r := one_lt_pow₀ (by decide) hr.ne'
    dsimp [b]
    omega
  have hcard : A.card = b * r * b^b := region_card b r
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hpow : b * b^(b-1) = b^b := by
    rw [← pow_succ']
    congr 1
    omega
  have hbd : (outerBoundary graph A).ncard ≤ (r+2) * b^b := by
    calc
      _ ≤ 2 * b^b + b * r * b^(b-1) := region_boundary b r
      _ = 2 * b^b + r * (b * b^(b-1)) := by ring
      _ = _ := by rw [hpow]; ring
  have hrad : (inradius graph A : ℝ)^k ≤ (3 * (r : ℝ))^k := by
    apply Real.rpow_le_rpow (by positivity) _ hk.le
    exact_mod_cast region_inradius hne
  let T : ℝ := K * (3 * (r : ℝ))^k
  have hT : 0 ≤ T := by unfold T; positivity
  have hbound : (A.card : ℝ) ≤ (T * ((r : ℝ) + 2)) * (b : ℝ)^b := by
    calc
      _ ≤ K * (inradius graph A : ℝ)^k * ((outerBoundary graph A).ncard : ℝ) :=
        hineq A hne (region_complement b r)
      _ ≤ T * (((r+2) * b^b : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrad hK.le) (by exact_mod_cast hbd)
          (by positivity) hT
      _ = _ := by push_cast; ring
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  have hsum : (r : ℝ) + 2 ≤ 3 * (r : ℝ) := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
    linarith
  have hlt : T * ((r : ℝ) + 2) < (b : ℝ) * (r : ℝ) := by
    calc
      _ ≤ T * (3 * (r : ℝ)) := mul_le_mul_of_nonneg_left hsum hT
      _ = (3 * T) * (r : ℝ) := by ring
      _ < _ := mul_lt_mul_of_pos_right hgap hrr
  have hcontra := mul_lt_mul_of_pos_right hlt (show 0 < (b : ℝ)^b by positivity)
  rw [hcard] at hbound
  push_cast at hbound
  exact (not_lt_of_ge hbound) hcontra
