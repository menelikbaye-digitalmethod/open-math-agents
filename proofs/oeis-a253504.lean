import OMAStatements.S_oeis_a253504
import Mathlib

namespace OMA.Helpers_a253504

open OMA.S_oeis_a253504
open PowerSeries

private abbrev Row := Fin 4 → Fin 2

private def D2 (p q : Row) (j : ℕ) (hj : j < 3) : ℤ :=
  max ((p ⟨j, by omega⟩).val : ℤ) ((q ⟨j + 1, by omega⟩).val : ℤ) -
    min ((p ⟨j + 1, by omega⟩).val : ℤ) ((q ⟨j, by omega⟩).val : ℤ)

private def D3 (p q r : Row) (j : ℕ) (hj : j < 2) : ℤ :=
  max (max ((p ⟨j, by omega⟩).val : ℤ) ((q ⟨j + 1, by omega⟩).val : ℤ))
      ((r ⟨j + 2, by omega⟩).val : ℤ) -
    min (min ((p ⟨j + 2, by omega⟩).val : ℤ) ((q ⟨j + 1, by omega⟩).val : ℤ))
      ((r ⟨j, by omega⟩).val : ℤ)

private def H2 (p q : Row) : Prop :=
  D2 p q 0 (by omega) ≤ D2 p q 1 (by omega) ∧ D2 p q 1 (by omega) ≤ D2 p q 2 (by omega)

private def V2 (p q r : Row) : Prop :=
  D2 p q 0 (by omega) ≤ D2 q r 0 (by omega) ∧ D2 p q 1 (by omega) ≤ D2 q r 1 (by omega) ∧
    D2 p q 2 (by omega) ≤ D2 q r 2 (by omega)

private def H3 (p q r : Row) : Prop := D3 p q r 0 (by omega) ≤ D3 p q r 1 (by omega)

private def V3 (p q r s : Row) : Prop :=
  D3 p q r 0 (by omega) ≤ D3 q r s 0 (by omega) ∧ D3 p q r 1 (by omega) ≤ D3 q r s 1 (by omega)

/-- The conditions on the first three rows. -/
private def start (p q r : Row) : Prop := H2 p q ∧ H2 q r ∧ V2 p q r ∧ H3 p q r

private instance (p q r : Row) : Decidable (start p q r) := by
  unfold start H2 V2 H3; infer_instance

/-- The new conditions when the row s is added below the rows p, q, r. -/
private def next (p q r s : Row) : Prop := H2 r s ∧ V2 q r s ∧ H3 q r s ∧ V3 p q r s

private instance (p q r s : Row) : Decidable (next p q r s) := by
  unfold next H2 V2 H3 V3; infer_instance

private theorem next_start {p q r s : Row} (h : start p q r) (h' : next p q r s) : start q r s :=
  ⟨h.2.1, h'.1, h'.2.1, h'.2.2.1⟩

private theorem fin4_c3 (j j' j'' : Fin 4) (h1 : j'.val = j.val + 1) (h2 : j''.val = j'.val + 1) :
    (j = 0 ∧ j' = 1 ∧ j'' = 2) ∨ (j = 1 ∧ j' = 2 ∧ j'' = 3) := by
  fin_cases j <;> fin_cases j' <;> fin_cases j'' <;> simp_all

private theorem fin4_c2 (j j' : Fin 4) (h1 : j'.val = j.val + 1) :
    (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 3) := by
  fin_cases j <;> fin_cases j' <;> simp_all

private theorem fin4_c4 (j j' j'' j''' : Fin 4) (h1 : j'.val = j.val + 1)
    (h2 : j''.val = j'.val + 1) (h3 : j'''.val = j''.val + 1) :
    j = 0 ∧ j' = 1 ∧ j'' = 2 ∧ j''' = 3 := by
  fin_cases j <;> fin_cases j' <;> fin_cases j'' <;> fin_cases j''' <;> simp_all

private theorem hor2_iff {m : ℕ} (x : Fin (m + 1) → Row) :
    Horizontal2 x ↔ ∀ i : Fin m, H2 (x i.castSucc) (x i.succ) := by
  constructor
  · intro h i
    exact ⟨h i.castSucc i.succ (by simp) 0 1 2 rfl rfl, h i.castSucc i.succ (by simp) 1 2 3 rfl rfl⟩
  · intro h i i' hi j j' j'' hj hj'
    have hlt : i.val < m := by omega
    have e1 : i = (⟨i.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
    have e2 : i' = (⟨i.val, hlt⟩ : Fin m).succ := Fin.ext (by simp [hi])
    have hh := h ⟨i.val, hlt⟩
    rw [← e1, ← e2] at hh
    rcases fin4_c3 j j' j'' hj hj' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hh.1
    · exact hh.2

private theorem vert2_iff {m : ℕ} (x : Fin (m + 2) → Row) :
    Vertical2 x ↔ ∀ i : Fin m, V2 (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) := by
  constructor
  · intro h i
    have hs := fun j j' (hj : j'.val = j.val + 1) =>
      h i.castSucc.castSucc i.castSucc.succ i.succ.succ (by simp) (by simp) j j' hj
    exact ⟨hs 0 1 rfl, hs 1 2 rfl, hs 2 3 rfl⟩
  · intro h i i' i'' hi hi' j j' hj
    have hlt : i.val < m := by omega
    have e1 : i = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc := Fin.ext rfl
    have e2 : i' = (⟨i.val, hlt⟩ : Fin m).castSucc.succ := Fin.ext (by simp [hi])
    have e3 : i'' = (⟨i.val, hlt⟩ : Fin m).succ.succ := Fin.ext (by simp [hi', hi])
    have hh := h ⟨i.val, hlt⟩
    rw [← e1, ← e2, ← e3] at hh
    rcases fin4_c2 j j' hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2

private theorem hor3_iff {m : ℕ} (x : Fin (m + 2) → Row) :
    Horizontal3 x ↔ ∀ i : Fin m, H3 (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) := by
  constructor
  · intro h i
    exact h i.castSucc.castSucc i.castSucc.succ i.succ.succ (by simp) (by simp) 0 1 2 3 rfl rfl rfl
  · intro h i i' i'' hi hi' j j' j'' j''' hj hj' hj''
    have hlt : i.val < m := by omega
    have e1 : i = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc := Fin.ext rfl
    have e2 : i' = (⟨i.val, hlt⟩ : Fin m).castSucc.succ := Fin.ext (by simp [hi])
    have e3 : i'' = (⟨i.val, hlt⟩ : Fin m).succ.succ := Fin.ext (by simp [hi', hi])
    have hh := h ⟨i.val, hlt⟩
    rw [← e1, ← e2, ← e3] at hh
    obtain ⟨rfl, rfl, rfl, rfl⟩ := fin4_c4 j j' j'' j''' hj hj' hj''
    exact hh

private theorem vert3_iff {m : ℕ} (x : Fin (m + 3) → Row) :
    Vertical3 x ↔ ∀ i : Fin m, V3 (x i.castSucc.castSucc.castSucc) (x i.castSucc.castSucc.succ)
      (x i.castSucc.succ.succ) (x i.succ.succ.succ) := by
  constructor
  · intro h i
    have hs := fun j j' j'' (hj : j'.val = j.val + 1) (hj' : j''.val = j'.val + 1) =>
      h i.castSucc.castSucc.castSucc i.castSucc.castSucc.succ i.castSucc.succ.succ i.succ.succ.succ
        (by simp) (by simp) (by simp) j j' j'' hj hj'
    exact ⟨hs 0 1 2 rfl rfl, hs 1 2 3 rfl rfl⟩
  · intro h i i' i'' i''' hi hi' hi'' j j' j'' hj hj'
    have hlt : i.val < m := by omega
    have e1 : i = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc.castSucc := Fin.ext rfl
    have e2 : i' = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc.succ := Fin.ext (by simp [hi])
    have e3 : i'' = (⟨i.val, hlt⟩ : Fin m).castSucc.succ.succ := Fin.ext (by simp [hi', hi])
    have e4 : i''' = (⟨i.val, hlt⟩ : Fin m).succ.succ.succ := Fin.ext (by simp [hi'', hi', hi])
    have hh := h ⟨i.val, hlt⟩
    rw [← e1, ← e2, ← e3, ← e4] at hh
    rcases fin4_c3 j j' j'' hj hj' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hh.1
    · exact hh.2

private def good {n : ℕ} (p q r : Row) (x : Fin n → Row) : Prop :=
  ∀ i : Fin n,
    let y : Fin (n+3) → Row := Fin.cons p (Fin.cons q (Fin.cons r x))
    next (y i.castSucc.castSucc.castSucc) (y i.castSucc.castSucc.succ) (y i.castSucc.succ.succ) (x i)

private theorem array_iff {n : ℕ} (x : Fin (n+3) → Row) :
    (Horizontal2 x ∧ Vertical2 x ∧ Horizontal3 x ∧ Vertical3 x) ↔
      start (x 0) (x 1) (x 2) ∧ good (x 0) (x 1) (x 2) (fun i => x i.succ.succ.succ) := by
  have reconstruct : Fin.cons (x 0) (Fin.cons (x 1) (Fin.cons (x 2)
      (fun i : Fin n => x i.succ.succ.succ))) = x := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [hor2_iff, vert2_iff, hor3_iff, vert3_iff, good, reconstruct, next, start]
  simp only [Fin.forall_fin_succ]
  constructor
  · rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, d⟩
    exact ⟨⟨a0, a1, b0, c0⟩, fun i => ⟨a2 i, b1 i, c1 i, d i⟩⟩
  · rintro ⟨⟨a0, a1, b0, c0⟩, h⟩
    exact ⟨⟨a0, a1, fun i => (h i).1⟩, ⟨b0, fun i => (h i).2.1⟩, ⟨c0, fun i => (h i).2.2.1⟩,
      fun i => (h i).2.2.2⟩

private theorem split_good {n : ℕ} (p q r : Row) (x : Fin (n+1) → Row) :
    good p q r x ↔ next p q r (x 0) ∧ good q r (x 0) (fun i => x i.succ) := by
  simp only [good, Fin.forall_fin_succ]
  have reconstruct : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail _
  rw [reconstruct]
  exact Iff.rfl

private abbrev Chain (n : ℕ) (p q r : Row) := {x : Fin n → Row // good p q r x}

private noncomputable instance (n : ℕ) (p q r : Row) : Fintype (Chain n p q r) :=
  Fintype.ofFinite _

private def splitChain (n : ℕ) (p q r : Row) :
    Chain (n+1) p q r ≃ (Σ s : {s : Row // next p q r s}, Chain n q r s.val) where
  toFun x :=
    let h := (split_good p q r x.val).mp x.property
    ⟨⟨x.val 0, h.1⟩, ⟨fun i => x.val i.succ, h.2⟩⟩
  invFun y := ⟨Fin.cons y.1.val y.2.val, (split_good _ _ _ _).mpr (by
    simpa only [Fin.cons_zero, Fin.cons_succ] using And.intro y.1.property y.2.property)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail _)
  right_inv y := by rcases y with ⟨⟨s, hs⟩, ⟨x, hx⟩⟩; rfl

private abbrev Triple := {t : Row × Row × Row // start t.1 t.2.1 t.2.2}

private def splitArray (n : ℕ) :
    {x : Fin (n+3) → Row // Horizontal2 x ∧ Vertical2 x ∧ Horizontal3 x ∧ Vertical3 x} ≃
      (Σ t : Triple, Chain n t.val.1 t.val.2.1 t.val.2.2) where
  toFun x :=
    let h := (array_iff x.val).mp x.property
    ⟨⟨(x.val 0, x.val 1, x.val 2), h.1⟩, ⟨fun i => x.val i.succ.succ.succ, h.2⟩⟩
  invFun y := ⟨Fin.cons y.1.val.1 (Fin.cons y.1.val.2.1 (Fin.cons y.1.val.2.2 y.2.val)),
    (array_iff _).mpr ⟨y.1.property, y.2.property⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun j => ?_) j
    exact Fin.cases rfl (fun _ => rfl) j
  right_inv y := by rcases y with ⟨⟨⟨p, q, r⟩, hp⟩, ⟨x, hx⟩⟩; rfl

private noncomputable def v (n : ℕ) (p q r : Row) : ℤ := Fintype.card (Chain n p q r)

private def step (f : Row → Row → Row → ℤ) (p q r : Row) : ℤ :=
  ∑ s : {s : Row // next p q r s}, f q r s.val

private theorem succ_v (n : ℕ) : v (n+1) = step (v n) := by
  funext p q r
  simp [step, v, Fintype.card_congr (splitChain n p q r), Fintype.card_sigma]

private theorem zero_v : v 0 = fun _ _ _ => 1 := by
  funext p q r
  have : Unique (Chain 0 p q r) :=
    { default := ⟨Fin.elim0, fun i => i.elim0⟩
      uniq := fun _ => Subtype.ext (funext fun i => i.elim0) }
  simp [v]

private def total (f : Row → Row → Row → ℤ) : ℤ := ∑ t : Triple, f t.val.1 t.val.2.1 t.val.2.2

private theorem value (n : ℕ) : (a (n+1) : ℤ) = total (v n) := by
  have h := Fintype.card_congr (splitArray n)
  simp only [Fintype.card_sigma] at h
  unfold a total v
  rw [← Fintype.card_subtype, h]
  push_cast
  rfl

private def code (r : Row) : Fin 16 :=
  ⟨8 * (r 0).val + 4 * (r 1).val + 2 * (r 2).val + (r 3).val, by omega⟩

private def dec (i : Fin 16) : Row := fun j =>
  ⟨(i.val / 2 ^ (3 - j.val)) % 2, Nat.mod_lt _ (by norm_num)⟩

private theorem code_dec : ∀ i : Fin 16, code (dec i) = i := by decide +kernel

private theorem dec_code : ∀ r : Row, dec (code r) = r := by decide +kernel

private abbrev Idx := Fin 16 × Fin 16 × Fin 16

private def ok (t : Idx) : Prop := start (dec t.1) (dec t.2.1) (dec t.2.2)

private instance (t : Idx) : Decidable (ok t) := by unfold ok; infer_instance

private theorem total_eq (f : Row → Row → Row → ℤ) :
    total f = ∑ t : Idx, if ok t then f (dec t.1) (dec t.2.1) (dec t.2.2) else 0 := by
  unfold total
  rw [← Finset.sum_filter]
  let e : Triple ≃ {t : Idx // ok t} :=
    { toFun := fun t => ⟨(code t.val.1, code t.val.2.1, code t.val.2.2), by
        show start _ _ _
        rw [dec_code, dec_code, dec_code]; exact t.property⟩
      invFun := fun t => ⟨(dec t.val.1, dec t.val.2.1, dec t.val.2.2), t.property⟩
      left_inv := fun t => Subtype.ext (Prod.ext (dec_code _) (Prod.ext (dec_code _) (dec_code _)))
      right_inv := fun t => Subtype.ext (Prod.ext (code_dec _) (Prod.ext (code_dec _) (code_dec _))) }
  rw [Fintype.sum_equiv e _ (fun t => f (dec t.val.1) (dec t.val.2.1) (dec t.val.2.2)) (fun t => by
    show f t.val.1 t.val.2.1 t.val.2.2 =
      f (dec (code t.val.1)) (dec (code t.val.2.1)) (dec (code t.val.2.2))
    rw [dec_code, dec_code, dec_code])]
  symm
  apply Finset.sum_subtype
  intro t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def stepC (f : Fin 16 → Fin 16 → Fin 16 → ℤ) (i j k : Fin 16) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin 16 => next (dec i) (dec j) (dec k) (dec l)), f j k l

private def z16 : Fin 16 → ℤ := fun _ => 0

private def row0 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
private def row1 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row2 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def row3 : Fin 16 → ℤ := ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def row4 : Fin 16 → ℤ := ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
private def row5 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def row6 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]
private def row7 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0]
private def row8 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0]
private def row9 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0]
private def row10 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0]
private def row11 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0]
private def row12 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0]
private def row13 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]
private def row14 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0]
private def row15 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0]
private def row16 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4]
private def row17 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 6]
private def row18 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4]
private def row19 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 7, 0, 4]
private def row20 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 4]
private def row21 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 4]
private def row22 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10, 0, 4]
private def row23 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0, 4]
private def row24 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 12, 0, 4]
private def row25 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 9, 5, 40, 18]
private def row26 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 11, 7, 124, 22]
private def row27 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 12, 6, 80, 18]
private def row28 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 12, 8, 172, 22]
private def row29 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 13, 9, 222, 24]
private def row30 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 14, 10, 276, 26]
private def row31 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 15, 11, 334, 28]
private def row32 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 16, 12, 396, 30]
private def row33 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 8, 4, 12, 6]
private def row34 : Fin 16 → ℤ := ![0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row35 : Fin 16 → ℤ := ![0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row36 : Fin 16 → ℤ := ![0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row37 : Fin 16 → ℤ := ![0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row38 : Fin 16 → ℤ := ![0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row39 : Fin 16 → ℤ := ![0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row40 : Fin 16 → ℤ := ![0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row41 : Fin 16 → ℤ := ![0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row42 : Fin 16 → ℤ := ![0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def row43 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 9, 5, 0, 0]
private def row44 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 9, 5, 40, 38]
private def row45 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 11, 7, 0, 0]
private def row46 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 11, 7, 124, 198]
private def row47 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 12, 6, 0, 0]
private def row48 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 12, 6, 80, 96]
private def row49 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 12, 8, 0, 0]
private def row50 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 12, 8, 172, 344]
private def row51 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 13, 9, 0, 0]
private def row52 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 13, 9, 222, 540]
private def row53 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 14, 10, 0, 0]
private def row54 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 14, 10, 276, 788]
private def row55 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 15, 11, 0, 0]
private def row56 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 15, 11, 334, 1092]
private def row57 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 16, 12, 0, 0]
private def row58 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 16, 12, 396, 1456]
private def row59 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]
private def row60 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 8, 4, 0, 0]
private def row61 : Fin 16 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 8, 4, 12, 8]
private def row62 : Fin 16 → ℤ := ![8, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2]
private def row63 : Fin 16 → ℤ := ![16, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]
private def row64 : Fin 16 → ℤ := ![22, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]
private def row65 : Fin 16 → ℤ := ![28, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]
private def row66 : Fin 16 → ℤ := ![34, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]
private def row67 : Fin 16 → ℤ := ![40, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]
private def row68 : Fin 16 → ℤ := ![46, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]
private def row69 : Fin 16 → ℤ := ![52, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]
private def row70 : Fin 16 → ℤ := ![58, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]

private theorem step_eq (f : Row → Row → Row → ℤ) (i j k : Fin 16) :
    step f (dec i) (dec j) (dec k) = stepC (fun a b c => f (dec a) (dec b) (dec c)) i j k := by
  unfold step stepC
  let e : {r : Row // next (dec i) (dec j) (dec k) r} ≃
      {l : Fin 16 // next (dec i) (dec j) (dec k) (dec l)} :=
    { toFun := fun r => ⟨code r.val, by rw [dec_code]; exact r.property⟩
      invFun := fun l => ⟨dec l.val, l.property⟩
      left_inv := fun r => Subtype.ext (dec_code _)
      right_inv := fun l => Subtype.ext (code_dec l.val) }
  rw [Fintype.sum_equiv e _ (fun l => f (dec j) (dec k) (dec l.val)) (fun r => by
    show f (dec j) (dec k) r.val = f (dec j) (dec k) (dec (code r.val))
    rw [dec_code])]
  symm
  apply Finset.sum_subtype
  intro l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_succ {i j k l : Fin 16} (h : ok (i, j, k))
    (hl : l ∈ Finset.univ.filter (fun l : Fin 16 => next (dec i) (dec j) (dec k) (dec l))) :
    ok (j, k, l) := next_start h (Finset.mem_filter.mp hl).2

set_option maxRecDepth 100000 in
private def T1 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row62, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row62, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row34, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row7, z16, row59],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row7, z16, z16],
    ![row0, z16, row34, z16, z16, z16, z16, z16, row0, z16, row1, z16, row16, row7, row33, row60],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row16, row7, row33, row61],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row7, z16, row59],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row7, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row16, row7, row33, row60],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row16, row7, row33, row61]]

set_option maxRecDepth 100000 in
private def T2 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row63, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row63, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row35, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row8, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row8, z16, z16],
    ![row0, z16, row35, z16, z16, z16, z16, z16, row0, z16, row1, z16, row17, row8, row25, row43],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row17, row8, row25, row44],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row8, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row8, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row17, row8, row25, row43],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row17, row8, row25, row44]]

set_option maxRecDepth 100000 in
private def T3 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row64, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row64, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row36, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row9, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row9, z16, z16],
    ![row0, z16, row36, z16, z16, z16, z16, z16, row0, z16, row1, z16, row18, row9, row27, row47],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row18, row9, row27, row48],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row9, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row9, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row18, row9, row27, row47],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row18, row9, row27, row48]]

set_option maxRecDepth 100000 in
private def T4 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row65, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row65, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row37, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row10, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row10, z16, z16],
    ![row0, z16, row37, z16, z16, z16, z16, z16, row0, z16, row1, z16, row19, row10, row26, row45],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row19, row10, row26, row46],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row10, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row10, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row19, row10, row26, row45],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row19, row10, row26, row46]]

set_option maxRecDepth 100000 in
private def T5 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row66, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row66, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row38, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row11, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row11, z16, z16],
    ![row0, z16, row38, z16, z16, z16, z16, z16, row0, z16, row1, z16, row20, row11, row28, row49],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row20, row11, row28, row50],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row11, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row11, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row20, row11, row28, row49],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row20, row11, row28, row50]]

set_option maxRecDepth 100000 in
private def T6 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row67, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row67, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row39, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row12, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row12, z16, z16],
    ![row0, z16, row39, z16, z16, z16, z16, z16, row0, z16, row1, z16, row21, row12, row29, row51],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row21, row12, row29, row52],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row12, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row12, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row21, row12, row29, row51],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row21, row12, row29, row52]]

set_option maxRecDepth 100000 in
private def T7 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row68, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row68, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row40, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row13, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row13, z16, z16],
    ![row0, z16, row40, z16, z16, z16, z16, z16, row0, z16, row1, z16, row22, row13, row30, row53],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row22, row13, row30, row54],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row13, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row13, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row22, row13, row30, row53],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row22, row13, row30, row54]]

set_option maxRecDepth 100000 in
private def T8 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row69, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row69, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row41, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row14, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row14, z16, z16],
    ![row0, z16, row41, z16, z16, z16, z16, z16, row0, z16, row1, z16, row23, row14, row31, row55],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row23, row14, row31, row56],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row14, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row14, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row23, row14, row31, row55],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row23, row14, row31, row56]]

set_option maxRecDepth 100000 in
private def T9 : Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![![row70, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, row5],
    ![row70, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![row4, row3, row42, z16, z16, z16, z16, z16, row0, z16, row1, z16, z16, z16, z16, z16],
    ![row4, row3, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row15, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row15, z16, z16],
    ![row0, z16, row42, z16, z16, z16, z16, z16, row0, z16, row1, z16, row24, row15, row32, row57],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row24, row15, row32, row58],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row5],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, row1, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16, z16],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row15, z16, row6],
    ![z16, z16, z16, z16, z16, row2, z16, z16, z16, z16, z16, z16, z16, row15, z16, z16],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, row1, z16, row24, row15, row32, row57],
    ![row0, z16, z16, z16, z16, z16, z16, z16, row0, z16, z16, z16, row24, row15, row32, row58]]

private def T : Fin 10 → Fin 16 → Fin 16 → Fin 16 → ℤ :=
  ![fun _ _ _ => 1, T1, T2, T3, T4, T5, T6, T7, T8, T9]

private theorem table_step0 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 1 i j l = stepC (T 0) i j l := by decide +kernel

private theorem table_step1 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 2 i j l = stepC (T 1) i j l := by decide +kernel

private theorem table_step2 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 3 i j l = stepC (T 2) i j l := by decide +kernel

private theorem table_step3 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 4 i j l = stepC (T 3) i j l := by decide +kernel

private theorem table_step4 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 5 i j l = stepC (T 4) i j l := by decide +kernel

private theorem table_step5 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 6 i j l = stepC (T 5) i j l := by decide +kernel

private theorem table_step6 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 7 i j l = stepC (T 6) i j l := by decide +kernel

private theorem table_step7 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 8 i j l = stepC (T 7) i j l := by decide +kernel

private theorem table_step8 : ∀ i j l : Fin 16, ok (i, j, l) →
    T 9 i j l = stepC (T 8) i j l := by decide +kernel

private theorem table_step (k : Fin 9) : ∀ i j l : Fin 16, ok (i, j, l) →
    T k.succ i j l = stepC (T k.castSucc) i j l := by
  fin_cases k
  · exact table_step0
  · exact table_step1
  · exact table_step2
  · exact table_step3
  · exact table_step4
  · exact table_step5
  · exact table_step6
  · exact table_step7
  · exact table_step8

private theorem initial_eq (k : Fin 10) : ∀ i j l : Fin 16, ok (i, j, l) →
    v k.val (dec i) (dec j) (dec l) = T k i j l := by
  induction k using Fin.induction with
  | zero =>
    intro i j l _
    simp only [Fin.val_zero, zero_v]
    rfl
  | succ k ih =>
    intro i j l hijl
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, succ_v, step_eq, table_step k i j l hijl]
    unfold stepC
    exact Finset.sum_congr rfl fun m hm => ih j l m (mem_succ hijl hm)

set_option maxHeartbeats 4000000 in
private theorem differences (n : ℕ) : ∀ i j l : Fin 16, ok (i, j, l) →
    v (n+9) (dec i) (dec j) (dec l) = 4 * v (n+8) (dec i) (dec j) (dec l) -
      6 * v (n+7) (dec i) (dec j) (dec l) + 4 * v (n+6) (dec i) (dec j) (dec l) -
      v (n+5) (dec i) (dec j) (dec l) := by
  induction n with
  | zero =>
    intro i j l h
    have e5 : v 5 (dec i) (dec j) (dec l) = T 5 i j l := initial_eq 5 i j l h
    have e6 : v 6 (dec i) (dec j) (dec l) = T 6 i j l := initial_eq 6 i j l h
    have e7 : v 7 (dec i) (dec j) (dec l) = T 7 i j l := initial_eq 7 i j l h
    have e8 : v 8 (dec i) (dec j) (dec l) = T 8 i j l := initial_eq 8 i j l h
    have e9 : v 9 (dec i) (dec j) (dec l) = T 9 i j l := initial_eq 9 i j l h
    simp only [Nat.zero_add, e5, e6, e7, e8, e9]
    clear e5 e6 e7 e8 e9
    revert i j l h
    decide +kernel
  | succ n ih =>
    intro i j l h
    change v ((n+9)+1) (dec i) (dec j) (dec l) = _
    rw [succ_v (n+9), step_eq]
    unfold stepC
    rw [Finset.sum_congr rfl (fun m hm => ih j l m (mem_succ h hm))]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have sum_v (t : ℕ) :
        (∑ m ∈ Finset.univ.filter (fun m : Fin 16 => next (dec i) (dec j) (dec l) (dec m)),
          v t (dec j) (dec l) (dec m)) = v (t+1) (dec i) (dec j) (dec l) := by
      rw [succ_v, step_eq]; rfl
    simp only [sum_v]

private theorem initial_total (k : Fin 10) :
    total (v k.val) = ∑ t : Idx, if ok t then T k t.1 t.2.1 t.2.2 else 0 := by
  rw [total_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · exact initial_eq k t.1 t.2.1 t.2.2 h
  · rfl

private theorem count0 :
    (∑ t : Idx, if ok t then T 0 t.1 t.2.1 t.2.2 else 0) = 260 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t1 : a 1 = 260 := by
  have h : (a (0 + 1) : ℤ) = 260 := (value 0).trans ((initial_total 0).trans count0)
  exact_mod_cast h

private theorem count1 :
    (∑ t : Idx, if ok t then T 1 t.1 t.2.1 t.2.2 else 0) = 472 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t2 : a 2 = 472 := by
  have h : (a (1 + 1) : ℤ) = 472 := (value 1).trans ((initial_total 1).trans count1)
  exact_mod_cast h

private theorem count2 :
    (∑ t : Idx, if ok t then T 2 t.1 t.2.1 t.2.2 else 0) = 784 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t3 : a 3 = 784 := by
  have h : (a (2 + 1) : ℤ) = 784 := (value 2).trans ((initial_total 2).trans count2)
  exact_mod_cast h

private theorem count3 :
    (∑ t : Idx, if ok t then T 3 t.1 t.2.1 t.2.2 else 0) = 1196 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t4 : a 4 = 1196 := by
  have h : (a (3 + 1) : ℤ) = 1196 := (value 3).trans ((initial_total 3).trans count3)
  exact_mod_cast h

private theorem count4 :
    (∑ t : Idx, if ok t then T 4 t.1 t.2.1 t.2.2 else 0) = 1712 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t5 : a 5 = 1712 := by
  have h : (a (4 + 1) : ℤ) = 1712 := (value 4).trans ((initial_total 4).trans count4)
  exact_mod_cast h

private theorem count5 :
    (∑ t : Idx, if ok t then T 5 t.1 t.2.1 t.2.2 else 0) = 2340 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t6 : a 6 = 2340 := by
  have h : (a (5 + 1) : ℤ) = 2340 := (value 5).trans ((initial_total 5).trans count5)
  exact_mod_cast h

private theorem count6 :
    (∑ t : Idx, if ok t then T 6 t.1 t.2.1 t.2.2 else 0) = 3088 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t7 : a 7 = 3088 := by
  have h : (a (6 + 1) : ℤ) = 3088 := (value 6).trans ((initial_total 6).trans count6)
  exact_mod_cast h

private theorem count7 :
    (∑ t : Idx, if ok t then T 7 t.1 t.2.1 t.2.2 else 0) = 3964 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t8 : a 8 = 3964 := by
  have h : (a (7 + 1) : ℤ) = 3964 := (value 7).trans ((initial_total 7).trans count7)
  exact_mod_cast h

private theorem count8 :
    (∑ t : Idx, if ok t then T 8 t.1 t.2.1 t.2.2 else 0) = 4976 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

private theorem t9 : a 9 = 4976 := by
  have h : (a (8 + 1) : ℤ) = 4976 := (value 8).trans ((initial_total 8).trans count8)
  exact_mod_cast h



private theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℚ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  by_cases hs : n ≤ 9
  · interval_cases n <;> norm_num [t3, t4, t5, t6, t7, t8, t9]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have h : total (v (m+9)) = 4 * total (v (m+8)) - 6 * total (v (m+7)) + 4 * total (v (m+6)) -
      total (v (m+5)) := by
    simp only [total_eq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · exact differences m t.1 t.2.1 t.2.2 ht
    · ring
  have e0 := value (m+9)
  have e1 := value (m+8)
  have e2 := value (m+7)
  have e3 := value (m+6)
  have e4 := value (m+5)
  simp only [show m + 10 - 1 = m + 8 + 1 by omega, show m + 10 - 2 = m + 7 + 1 by omega,
    show m + 10 - 3 = m + 6 + 1 by omega, show m + 10 - 4 = m + 5 + 1 by omega,
    show m + 10 = m + 9 + 1 by omega]
  have : (a (m+9+1) : ℤ) = 4 * a (m+8+1) - 6 * a (m+7+1) + 4 * a (m+6+1) - a (m+5+1) := by
    rw [e0, e1, e2, e3, e4]; exact h
  exact_mod_cast this

private theorem generating :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 4) =
        4 * X * (65 - 142 * X + 114 * X ^ 2 - 37 * X ^ 3 + X ^ 4 + X ^ 5) := by
  let S := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  change S * _ = _
  have lhs : S * ((1 - X) ^ 4) =
      S - (4:ℕ) • (S * X ^ 1) + (6:ℕ) • (S * X ^ 2) - (4:ℕ) • (S * X ^ 3) + S * X ^ 4 := by
    simp only [nsmul_eq_mul]; ring
  have rhs : (4 * X * (65 - 142 * X + 114 * X ^ 2 - 37 * X ^ 3 + X ^ 4 + X ^ 5) : PowerSeries ℚ) =
      (260:ℕ) • X ^ 1 - (568:ℕ) • X ^ 2 + (456:ℕ) • X ^ 3 - (148:ℕ) • X ^ 4 + (4:ℕ) • X ^ 5 +
        (4:ℕ) • X ^ 6 := by
    simp only [nsmul_eq_mul]; ring
  rw [lhs, rhs]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, S, coeff_mk]
  by_cases h : 7 ≤ n
  · have recn := recurrence n h
    simp only [nsmul_eq_mul, if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n - 1 ≠ 0 by omega), if_neg (show n - 2 ≠ 0 by omega),
      if_neg (show n - 3 ≠ 0 by omega), if_neg (show n - 4 ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega)]
    norm_num
    linarith
  · interval_cases n <;> simp [t1, t2, t3, t4, t5, t6] <;> norm_num

theorem result : type_of% @OMA.S_oeis_a253504.main := ⟨generating, recurrence⟩

end OMA.Helpers_a253504

theorem OMA.solution : type_of% @OMA.S_oeis_a253504.main := OMA.Helpers_a253504.result
