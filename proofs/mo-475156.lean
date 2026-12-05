import OMAStatements.S_mo_475156

open Finset OMA.S_mo_475156

namespace EulerianWitness

private abbrev R := Fin 10
private abbrev C := Fin 11

private def lo (c : C) : ℕ :=
  if c.val = 0 then 1 else if c.val = 1 then 3 else if c.val = 2 then 5 else c.val - 2

private def hi (c : C) : ℕ :=
  if c.val = 0 then 2 else if c.val = 1 then 6 else if c.val = 2 then 8 else c.val - 2

private def arity (c : C) : ℕ := if c.val < 3 then 19 else 2

private def onRank (i : R) (c : C) : Prop := lo c ≤ i.val ∧ i.val ≤ hi c
private instance (i : R) (c : C) : Decidable (onRank i c) := inferInstanceAs
  (Decidable (lo c ≤ i.val ∧ i.val ≤ hi c))

private abbrev Vertex (i : R) := (c : {c : C // onRank i c}) → Fin (arity c.val)

private def agree {i j : R} (x : Vertex i) (y : Vertex j) : Prop :=
  ∀ c (a : onRank i c) (b : onRank j c), x ⟨c,a⟩ = y ⟨c,b⟩

private def related {i j : R} (x : Vertex i) (y : Vertex j) := i ≤ j ∧ agree x y

private def zeroLabel (c : C) : Fin (arity c) := ⟨0, by unfold arity; split <;> decide⟩

private abbrev Free (i j k : R) := {c : C // onRank k c ∧ ¬onRank i c ∧ ¬onRank j c}
private abbrev Values (i j k : R) := (c : Free i j k) → Fin (arity c.val)

private def fill {i j : R} (k : R) (x : Vertex i) (y : Vertex j) (u : Values i j k) :
    Vertex k := fun c =>
  if a : onRank i c.val then x ⟨c.val,a⟩
  else if b : onRank j c.val then y ⟨c.val,b⟩
  else u ⟨c.val,c.property,a,b⟩

private theorem fill_between {i j k : R} {x : Vertex i} {y : Vertex j}
    (h : agree x y) (u : Values i j k) :
    agree x (fill k x y u) ∧ agree (fill k x y u) y := by
  constructor
  · intro c a b
    simp [fill, a]
  · intro c a b
    by_cases hc : onRank i c
    · simpa [fill, hc] using h c hc b
    · simp [fill, hc, b]

private def poset : Ranked 8 where
  V := Vertex
  fin := fun _ => inferInstance
  rel := related
  mono := fun h => h.1
  same := by
    intro i x y
    constructor
    · intro h
      funext c
      exact h.2 c.val c.property c.property
    · rintro rfl
      exact ⟨le_rfl, fun _ _ _ => rfl⟩
  trans := by
    intro i j k x y z hxy hyz
    refine ⟨le_trans hxy.1 hyz.1, ?_⟩
    intro c a b
    have mid : onRank j c := ⟨le_trans a.1 hxy.1, le_trans hyz.1 b.2⟩
    exact (hxy.2 c a mid).trans (hyz.2 c mid b)
  bot := fun c => zeroLabel c.val
  top := fun c => zeroLabel c.val
  bot_le := by
    intro i x
    refine ⟨Fin.zero_le _, ?_⟩
    intro c a _
    have empty : ∀ t : C, ¬onRank 0 t := by decide
    exact (empty c a).elim
  le_top := by
    intro i x
    refine ⟨Fin.le_last _, ?_⟩
    intro c _ b
    have empty : ∀ t : C, ¬onRank (Fin.last 9) t := by decide
    exact (empty c b).elim
  interpolate := by
    intro i j k x y h a b
    let u : Values i j k := fun c => zeroLabel c.val
    obtain ⟨hx,hy⟩ := fill_between h.2 u
    exact ⟨fill k x y u, ⟨a,hx⟩, ⟨b,hy⟩⟩

private def fiberEquiv {i j k : R} (x : Vertex i) (y : Vertex j)
    (h : agree x y) (a : i ≤ k) (b : k ≤ j) :
    {z : Vertex k // related x z ∧ related z y} ≃ Values i j k where
  toFun z c := z.val ⟨c.val,c.property.1⟩
  invFun u := ⟨fill k x y u, ⟨a,(fill_between h u).1⟩, ⟨b,(fill_between h u).2⟩⟩
  left_inv := by
    intro z
    apply Subtype.ext
    funext c
    by_cases hc : onRank i c.val
    · simpa [fill, hc] using z.property.1.2 c.val hc c.property
    · by_cases hc' : onRank j c.val
      · simpa [fill, hc, hc'] using (z.property.2.2 c.val c.property hc').symm
      · simp [fill, hc, hc']
  right_inv := by
    intro u
    funext c
    simp [fill, c.property.2.1, c.property.2.2]

private def count (i j k : R) : ℕ :=
  if i ≤ k ∧ k ≤ j then ∏ c : Free i j k, arity c.val else 0

private theorem size_eq {i j : R} (x : Vertex i) (y : Vertex j) (h : related x y) (k : R) :
    intervalSize poset x y k = count i j k := by
  classical
  by_cases hk : i ≤ k ∧ k ≤ j
  · unfold intervalSize
    change Nat.card {z : Vertex k // related x z ∧ related z y} = _
    rw [Nat.card_congr (fiberEquiv x y h.2 hk.1 hk.2), Nat.card_eq_fintype_card,
      Fintype.card_pi]
    simp [count, hk]
  · haveI : IsEmpty {z : Vertex k // related x z ∧ related z y} :=
      ⟨fun z => hk ⟨z.property.1.1,z.property.2.1⟩⟩
    change Nat.card {z : Vertex k // related x z ∧ related z y} = _
    simp [count, hk]


private theorem predecessor_count {i j : R} (y : Vertex j) :
    Nat.card {x : Vertex i // poset.rel x y} = count 0 j i := by
  rw [← size_eq poset.bot y (poset.bot_le y) i]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun x => ⟨fun hx => ⟨poset.bot_le x, hx⟩, And.right⟩

private def paths : ℕ → R → ℕ
  | 0, _ => 1
  | m + 1, j => ∑ i : R, if 0 < i ∧ i < j then count 0 j i * paths m i else 0

private theorem chains_eq (m : ℕ) {j : Fin (8 + 2)} (y : poset.V j) :
    chains poset m y = paths m j := by
  classical
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [chains.eq_def poset (m + 1) y, paths]
    apply sum_congr rfl
    intro i _
    split_ifs
    · simp_rw [ih]
      rw [Finset.sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      exact congrArg (fun a : ℕ => a * paths m i) (predecessor_count (i := i) y)
    · rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem alternating : ∀ (i j : R), i < j →
    ∑ k : R, (-1 : ℤ) ^ k.val * count i j k = 0 := by decide

private theorem eulerian : Eulerian poset := by
  intro i j x y hij h
  simp_rw [size_eq x y h]
  exact alternating i j hij

private theorem coefficient : hEntry poset 4 = -125786 := by
  unfold hEntry
  simp_rw [chains_eq]
  decide

end EulerianWitness

open EulerianWitness in
theorem OMA.solution : type_of% @OMA.S_mo_475156.main := by
  refine ⟨8, poset, 4, eulerian, ?_⟩
  change hEntry poset 4 < 0
  rw [coefficient]
  decide
