import OMAStatements.S_arxiv_1905_05986

-- Reduce to systems with at most one vertex never prescribed as a leaf.
-- Credit: @BetaCatiz
namespace OMA.R_arxiv_1905_05986_R1

open Finset
open OMA.S_arxiv_1905_05986

@[simp] theorem mem_neverLeaves {k n : ℕ} {D : Fin k → Fin n → ℕ} {j : Fin n} :
    j ∈ (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1)) ↔ ∀ i, D i j ≠ 1 := by simp

@[simp] theorem dummyRow_eq_one {n : ℕ} (x y j : Fin n) :
    (if j = x ∨ j = y then (1 : ℕ) else 2) = 1 ↔ j = x ∨ j = y := by
  by_cases h : j = x ∨ j = y <;> simp [h]

theorem dummyRow_rowsum {n : ℕ} (x y : Fin n) (hxy : x ≠ y) :
    (∑ j, (if j = x ∨ j = y then (1 : ℕ) else 2)) + 2 = 2 * n := by
  have hpoint (j : Fin n) :
      (if j = x ∨ j = y then (1 : ℕ) else 2) + (if j = x then 1 else 0) + (if j = y then 1 else 0) = 2 := by
    by_cases hx : j = x <;> by_cases hy : j = y <;> simp_all
  have h := Finset.sum_congr (s₁ := univ) rfl (fun j _ => hpoint j)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] at h
  omega


@[simp] theorem pad_zero {k n : ℕ} (D : Fin k → Fin n → ℕ) (x y : Fin n) :
    (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) 0 = (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) := Fin.cons_zero ..

@[simp] theorem pad_succ {k n : ℕ} (D : Fin k → Fin n → ℕ) (x y : Fin n) (i : Fin k) :
    (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) i.succ = D i := Fin.cons_succ ..

theorem pad_pos {k n : ℕ} (D : Fin k → Fin n → ℕ) (x y : Fin n)
    (hpos : ∀ i j, 0 < D i j) : ∀ i j, 0 < (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) i j := by
  rw [Fin.forall_fin_succ]
  refine ⟨?_, by simpa using hpos⟩
  intro j
  simp only [Fin.cons_zero]
  split <;> decide

theorem pad_rowsum {k n : ℕ} (D : Fin k → Fin n → ℕ) (x y : Fin n) (hxy : x ≠ y)
    (hrow : ∀ i, (∑ j, D i j) + 2 = 2 * n) :
    ∀ i, (∑ j, (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) i j) + 2 = 2 * n := by
  rw [Fin.forall_fin_succ]
  exact ⟨by simpa using dummyRow_rowsum x y hxy, by simpa using hrow⟩

theorem pad_leaf_unique {k n : ℕ} (D : Fin k → Fin n → ℕ) (x y : Fin n)
    (hx : x ∈ (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1))) (hy : y ∈ (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1)))
    (hleaf : ∀ j i i', D i j = 1 → D i' j = 1 → i = i') :
    ∀ j i i', (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) i j = 1 → (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) i' j = 1 → i = i' := by
  intro j
  have hexcl (i : Fin k) (h : (if j = x ∨ j = y then (1 : ℕ) else 2) = 1) : D i j ≠ 1 := by
    rcases (dummyRow_eq_one x y j).mp h with rfl | rfl
    · exact mem_neverLeaves.mp hx i
    · exact mem_neverLeaves.mp hy i
  rw [Fin.forall_fin_succ]
  constructor
  · rw [Fin.forall_fin_succ]
    refine ⟨fun _ _ => rfl, ?_⟩
    intro i h₀ hi
    exact False.elim (hexcl i (by simpa only [pad_zero] using h₀) (by simpa using hi))
  · intro i
    rw [Fin.forall_fin_succ]
    constructor
    · intro hi h₀
      exact False.elim (hexcl i (by simpa only [pad_zero] using h₀) (by simpa using hi))
    · intro i' hi hi'
      exact congrArg Fin.succ (hleaf j i i' (by simpa using hi) (by simpa using hi'))

theorem neverLeaves_pad {k n : ℕ} (D : Fin k → Fin n → ℕ) (x y : Fin n) :
    (univ.filter (fun j : Fin n => ∀ i, (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) i j ≠ 1)) = (((univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1))).erase x).erase y := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_succ, pad_zero, pad_succ, ne_eq,
    dummyRow_eq_one, Finset.mem_erase]
  tauto

theorem neverLeaves_card_pad_lt {k n : ℕ} (D : Fin k → Fin n → ℕ) (x y : Fin n)
    (hx : x ∈ (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1))) : ((univ.filter (fun j : Fin n => ∀ i, (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) D) i j ≠ 1))).card < ((univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1))).card := by
  rw [neverLeaves_pad]
  exact Finset.card_erase_le.trans_lt (Finset.card_erase_lt_of_mem hx)

/-- Every vertex is prescribed as a leaf in one of the rows. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), 
    ((∀ i j, 0 < D i j) ∧ (∀ i, (∑ j, D i j) + 2 = 2 * n) ∧
      ∀ j i l, D i j = 1 → D l j = 1 → i = l) →
    (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1)).card = 0 →
    ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i j, deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet

/-- Exactly one vertex is never prescribed as a leaf. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), 
    ((∀ i j, 0 < D i j) ∧ (∀ i, (∑ j, D i j) + 2 = 2 * n) ∧
      ∀ j i l, D i j = 1 → D l j = 1 → i = l) →
    (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1)).card = 1 →
    ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i j, deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_05986.main := by
  intro h₀ h₁ n k D hpos hrow hleaf
  let admissible (r : ℕ) (A : Fin r → Fin n → ℕ) : Prop :=
    (∀ i j, 0 < A i j) ∧ (∀ i, (∑ j, A i j) + 2 = 2 * n) ∧
      ∀ j i l, A i j = 1 → A l j = 1 → i = l
  let packs (r : ℕ) (A : Fin r → Fin n → ℕ) : Prop :=
    ∃ T : Fin r → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i j, deg (T i) j = A i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet
  have fill (u : ℕ) : ∀ (k' : ℕ) (A : Fin k' → Fin n → ℕ),
      admissible k' A → (univ.filter (fun j : Fin n => ∀ i, A i j ≠ 1)).card = u → packs k' A := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro k' A ha hcount
      by_cases hz : u = 0
      · exact h₀ n k' A ha (hcount.trans hz)
      by_cases ho : u = 1
      · exact h₁ n k' A ha (hcount.trans ho)
      obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp
        (show 1 < (univ.filter (fun j : Fin n => ∀ i, A i j ≠ 1)).card by omega)
      let B : Fin (k' + 1) → Fin n → ℕ := (Fin.cons (α := fun _ => Fin n → ℕ) (fun j : Fin n => if j = x ∨ j = y then (1 : ℕ) else 2) A)
      have hpad : admissible (k' + 1) B :=
        ⟨pad_pos A x y ha.1, pad_rowsum A x y hxy ha.2.1,
          pad_leaf_unique A x y hx hy ha.2.2⟩
      have hlt := neverLeaves_card_pad_lt A x y hx
      obtain ⟨T, ht, hd, he⟩ := ih _ (hlt.trans_eq hcount) (k' + 1) B hpad rfl
      refine ⟨fun i => T i.succ, fun i => ht i.succ, ?_, ?_⟩
      · intro i j
        simpa only [B, Fin.cons_succ] using hd i.succ j
      · intro i l hil
        exact he i.succ l.succ (fun h => hil (Fin.succ_injective _ h))
  exact fill _ k D ⟨hpos, hrow, hleaf⟩ rfl

end OMA.R_arxiv_1905_05986_R1
