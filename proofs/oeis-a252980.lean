import OMAStatements.S_oeis_a252980

namespace OMA.S_oeis_a252980

open PowerSeries

/-- The conditions of the entry on one row v with row index i. -/
def RA (i : ℕ) (v : Fin 5 → ℕ) : Prop :=
  (∀ j : Fin 5, i = 0 → j.val = 0 → v j = 0) ∧
  (∀ j j' : Fin 5, j'.val = j.val + 1 → step01 (v j) (v j'))

/-- The conditions of the entry between a row u and the row v below it. -/
def RB (u v : Fin 5 → ℕ) : Prop :=
  (∀ j : Fin 5, step01 (u j) (v j)) ∧
  (∀ j j' : Fin 5, j'.val = j.val + 1 → step01 (u j) (v j'))

theorem good_iff (n : ℕ) (x : Fin n → Fin 5 → ℕ) :
    good n x ↔ ((∀ i : Fin n, RA i.val (x i)) ∧
      ∀ i i' : Fin n, i'.val = i.val + 1 → RB (x i) (x i')) ∧
      ∀ i j, i.val + 1 = n → j.val + 1 = 5 → x i j + 2 = max i.val j.val := by
  constructor
  · rintro ⟨h1, h6, h3, h4, h5⟩
    exact ⟨⟨fun i => ⟨fun j hi hj => h1 i j hi hj, fun j j' hj => h3 i j j' hj⟩,
      fun i i' hi => ⟨fun j => h4 i i' j hi, fun j j' hj => h5 i i' j j' hi hj⟩⟩, h6⟩
  · rintro ⟨⟨hA, hB⟩, h6⟩
    exact ⟨fun i j hi hj => (hA i).1 j hi hj, h6, fun i j j' hj => (hA i).2 j j' hj,
      fun i i' j hi => (hB i i' hi).1 j, fun i i' j j' hi hj => (hB i i' hi).2 j j' hj⟩

/-- The steps from the upper left 0 keep every value at most its king-move distance. -/
theorem le_dist {n : ℕ} {x : Fin n → Fin 5 → ℕ} (h : good n x) :
    ∀ s, ∀ (i : Fin n) (j : Fin 5), i.val + j.val = s → x i j ≤ max i.val j.val := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i j hs
    have hi0 := i.isLt
    have hj0 := j.isLt
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · rw [h1 i j hi hj]
      exact Nat.zero_le _
    · have e := h3 i ⟨j.val - 1, by omega⟩ j (by simp only; omega)
      have p := ih (i.val + (j.val - 1)) (by omega) i ⟨j.val - 1, by omega⟩ rfl
      simp only [step01] at e
      simp only at p
      omega
    · have e := h4 ⟨i.val - 1, by omega⟩ i j (by simp only; omega)
      have p := ih ((i.val - 1) + j.val) (by omega) ⟨i.val - 1, by omega⟩ j rfl
      simp only [step01] at e
      simp only at p
      omega
    · have e := h5 ⟨i.val - 1, by omega⟩ i ⟨j.val - 1, by omega⟩ j (by simp only; omega)
        (by simp only; omega)
      have p := ih ((i.val - 1) + (j.val - 1)) (by omega) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ rfl
      simp only [step01] at e
      simp only at p
      omega

/-- The conditions on a row r of deficits (its values are max i j - r j) at a row index i, with
c = min i 6: every deficit is at most max i j, and every step right changes the value by 0 or 1. -/
def ZA (c : ℕ) (r : Fin 5 → Fin 7) : Bool :=
  (List.finRange 5).all (fun j => decide ((r j : ℕ) ≤ max c j.val)) &&
    (List.finRange 5).all (fun j => decide (∀ h : j.val + 1 < 5,
      (r ⟨j.val + 1, h⟩ : ℕ) = r j + (if c ≤ j.val then 1 else 0) ∨
        (r ⟨j.val + 1, h⟩ : ℕ) + 1 = r j + (if c ≤ j.val then 1 else 0)))

/-- The conditions between a row p of deficits at a row index i, with c = min i 6, and the row
r of deficits below it: every step down or diagonally down-right changes the value by 0 or 1. -/
def ZB (c : ℕ) (p r : Fin 5 → Fin 7) : Bool :=
  (List.finRange 5).all (fun j => decide ((r j : ℕ) = p j + (if j.val ≤ c then 1 else 0) ∨
      (r j : ℕ) + 1 = p j + (if j.val ≤ c then 1 else 0))) &&
    (List.finRange 5).all (fun j => decide (∀ h : j.val + 1 < 5,
      (r ⟨j.val + 1, h⟩ : ℕ) = p j ∨ (r ⟨j.val + 1, h⟩ : ℕ) = p j + 1))

theorem ZA_iff (c : ℕ) (r : Fin 5 → Fin 7) : ZA c r = true ↔
    (∀ j : Fin 5, (r j : ℕ) ≤ max c j.val) ∧
      ∀ j : Fin 5, ∀ h : j.val + 1 < 5,
        ((r ⟨j.val + 1, h⟩ : ℕ) = r j + (if c ≤ j.val then 1 else 0) ∨
          (r ⟨j.val + 1, h⟩ : ℕ) + 1 = r j + (if c ≤ j.val then 1 else 0)) := by
  simp only [ZA, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

theorem ZB_iff (c : ℕ) (p r : Fin 5 → Fin 7) : ZB c p r = true ↔
    (∀ j : Fin 5, (r j : ℕ) = p j + (if j.val ≤ c then 1 else 0) ∨
      (r j : ℕ) + 1 = p j + (if j.val ≤ c then 1 else 0)) ∧
      ∀ j : Fin 5, ∀ h : j.val + 1 < 5,
        ((r ⟨j.val + 1, h⟩ : ℕ) = p j ∨ (r ⟨j.val + 1, h⟩ : ℕ) = p j + 1) := by
  simp only [ZB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

/-- The values of a row r of deficits at row index i. -/
def vals (i : ℕ) (r : Fin 5 → Fin 7) : Fin 5 → ℕ := fun j => max i j.val - r j

theorem rowA (i : ℕ) (r : Fin 5 → Fin 7) :
    (RA i (vals i r) ∧ ∀ j : Fin 5, (r j : ℕ) ≤ max i j.val) ↔ ZA (min i 6) r = true := by
  rw [ZA_iff]
  simp only [RA, vals, step01]
  constructor
  · rintro ⟨⟨-, h3⟩, hb⟩
    refine ⟨fun j => ?_, fun j h => ?_⟩
    · have := hb j
      have := (r j).isLt
      omega
    · have e : max i (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - r j ∨
          max i (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - r j + 1 := h3 j ⟨j.val + 1, h⟩ rfl
      have b1 := hb j
      have b2 : (r ⟨j.val + 1, h⟩ : ℕ) ≤ max i (j.val + 1) := hb ⟨j.val + 1, h⟩
      have := (r j).isLt
      have := (r ⟨j.val + 1, h⟩).isLt
      split_ifs <;> omega
  · rintro ⟨hb, hs⟩
    refine ⟨⟨fun j hi hj => ?_, fun j j' hj => ?_⟩, fun j => ?_⟩
    · have := hb j
      omega
    · have h : j.val + 1 < 5 := by have := j'.isLt; omega
      have hj' : j' = ⟨j.val + 1, h⟩ := Fin.ext hj
      rw [hj']
      show max i (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - r j ∨
        max i (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - r j + 1
      have e := hs j h
      have b1 := hb j
      have b2 : (r ⟨j.val + 1, h⟩ : ℕ) ≤ max (min i 6) (j.val + 1) := hb ⟨j.val + 1, h⟩
      have := (r j).isLt
      have := (r ⟨j.val + 1, h⟩).isLt
      split_ifs at e <;> omega
    · have := (r j).isLt
      have := hb j
      omega

theorem rowB (i : ℕ) (p r : Fin 5 → Fin 7) (hp : ∀ j : Fin 5, (p j : ℕ) ≤ max i j.val)
    (hr : ∀ j : Fin 5, (r j : ℕ) ≤ max (i + 1) j.val) :
    RB (vals i p) (vals (i + 1) r) ↔ ZB (min i 6) p r = true := by
  rw [ZB_iff]
  simp only [RB, vals, step01]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j h => ?_⟩
    · have e := h1 j
      have := hp j
      have := hr j
      have := (p j).isLt
      have := (r j).isLt
      have := j.isLt
      split_ifs <;> omega
    · have e : max (i + 1) (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - p j ∨
          max (i + 1) (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - p j + 1 :=
        h2 j ⟨j.val + 1, h⟩ rfl
      have := hp j
      have b2 : (r ⟨j.val + 1, h⟩ : ℕ) ≤ max (i + 1) (j.val + 1) := hr ⟨j.val + 1, h⟩
      have := (p j).isLt
      have := (r ⟨j.val + 1, h⟩).isLt
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j j' hj => ?_⟩
    · have e := h1 j
      have := hp j
      have := hr j
      have := (p j).isLt
      have := (r j).isLt
      have := j.isLt
      split_ifs at e <;> omega
    · have h : j.val + 1 < 5 := by have := j'.isLt; omega
      have hj' : j' = ⟨j.val + 1, h⟩ := Fin.ext hj
      rw [hj']
      show max (i + 1) (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - p j ∨
        max (i + 1) (j.val + 1) - (r ⟨j.val + 1, h⟩ : ℕ) = max i j.val - p j + 1
      have e := h2 j h
      have := hp j
      have b2 : (r ⟨j.val + 1, h⟩ : ℕ) ≤ max (i + 1) (j.val + 1) := hr ⟨j.val + 1, h⟩
      have := (p j).isLt
      have := (r ⟨j.val + 1, h⟩).isLt
      omega

theorem bound_of_ZA {i : ℕ} {r : Fin 5 → Fin 7} (h : ZA (min i 6) r = true) (j : Fin 5) :
    (r j : ℕ) ≤ max i j.val :=
  ((rowA i r).2 h).2 j

/-- The deficit form of the conditions on an array of deficits. -/
def GZ (n : ℕ) (z : Fin n → Fin 5 → Fin 7) : Prop :=
  (∀ i : Fin n, ZA (min i.val 6) (z i) = true) ∧
    ∀ i i' : Fin n, i'.val = i.val + 1 → ZB (min i.val 6) (z i) (z i') = true

instance (n : ℕ) : DecidablePred (GZ n) := fun z => by unfold GZ; infer_instance

/-- In the last row every value is at least the lower right value minus the distance to it. -/
theorem last_row {n : ℕ} {x : Fin n → Fin 5 → ℕ} (h : good n x) (i : Fin n) :
    ∀ d, ∀ j : Fin 5, j.val + d = 4 → x i (Fin.last 4) ≤ x i j + d := by
  have h3 := h.2.2.1
  intro d
  induction d with
  | zero =>
    intro j hj
    have e : j = Fin.last 4 := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [e]
    omega
  | succ d ih =>
    intro j hj
    have hj1 : j.val + 1 < 5 := by omega
    have e := h3 i j ⟨j.val + 1, hj1⟩ rfl
    have := ih ⟨j.val + 1, hj1⟩ (by simp only; omega)
    simp only [step01] at e
    omega

/-- On and below the diagonal the deficit is at most 2 plus the distance to the last column. -/
theorem below_bound {n : ℕ} {x : Fin n → Fin 5 → ℕ} (h : good n x) :
    ∀ d, ∀ (i : Fin n) (j : Fin 5), i.val + d + 1 = n → j.val ≤ i.val →
      max i.val j.val ≤ x i j + (2 + (4 - j.val)) := by
  have h6 := h.2.1
  have h4 := h.2.2.2.1
  intro d
  induction d with
  | zero =>
    intro i j hi hj
    have hq := h6 i (Fin.last 4) (by omega) (by simp only [Fin.val_last])
    have hr := last_row h i (4 - j.val) j (by have := j.isLt; omega)
    simp only [Fin.val_last] at hq
    omega
  | succ d ih =>
    intro i j hi hj
    have hi1 : i.val + 1 < n := by omega
    have e := h4 i ⟨i.val + 1, hi1⟩ j rfl
    have := ih ⟨i.val + 1, hi1⟩ j (by simp only; omega) (by simp only; omega)
    simp only [step01] at e
    simp only at this
    omega

/-- The lower right condition bounds every deficit by 2 + 4. -/
theorem deficit_bound {n : ℕ} {x : Fin n → Fin 5 → ℕ} (h : good n x) (i : Fin n) (j : Fin 5) :
    max i.val j.val ≤ x i j + (2 + 4) := by
  by_cases hj : j.val ≤ i.val
  · have := below_bound h (n - 1 - i.val) i j (by have := i.isLt; omega) hj
    omega
  · have := j.isLt
    omega

/-- The lower right deficit is 2. -/
def LZ (n : ℕ) (z : Fin n → Fin 5 → Fin 7) : Prop :=
  ∀ i j, i.val + 1 = n → j.val + 1 = 5 → (z i j : ℕ) = 2

instance (n : ℕ) : DecidablePred (LZ n) := fun z => by unfold LZ; infer_instance

theorem set_eq (n : ℕ) : {x : Fin n → Fin 5 → ℕ | good n x} =
    (fun z : Fin n → Fin 5 → Fin 7 => fun i => vals i.val (z i)) '' {z | GZ n z ∧ LZ n z} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hx
    have hd : ∀ i j, x i j ≤ max i.val j.val := fun i j => le_dist hx (i.val + j.val) i j rfl
    have hq := hx.2.1
    let z : Fin n → Fin 5 → Fin 7 := fun i j =>
      ⟨max i.val j.val - x i j, by have := hd i j; have := deficit_bound hx i j; omega⟩
    have hv : ∀ i, vals i.val (z i) = x i := fun i => by
      funext j
      simp only [vals, z]
      have := hd i j
      omega
    have hb : ∀ i j, ((z i j : Fin 7) : ℕ) ≤ max i.val j.val := fun i j => by
      simp only [z]
      omega
    rw [good_iff] at hx
    refine ⟨z, ⟨⟨fun i => ?_, fun i i' hi => ?_⟩, fun i j hi hj => ?_⟩, funext hv⟩
    · rw [← rowA]
      exact ⟨by rw [hv]; exact hx.1.1 i, hb i⟩
    · have e : vals i'.val (z i') = vals (i.val + 1) (z i') := by rw [hi]
      rw [← rowB i.val (z i) (z i') (hb i) (fun j => by rw [← hi]; exact hb i' j), ← e, hv, hv]
      exact hx.1.2 i i' hi
    · have := hq i j hi hj
      have := hd i j
      simp only [z]
      omega
  · rintro ⟨z, ⟨hz, hl⟩, rfl⟩
    rw [good_iff]
    refine ⟨⟨fun i => ((rowA _ _).2 (hz.1 i)).1, fun i i' hi => ?_⟩, fun i j hi hj => ?_⟩
    · have e : vals i'.val (z i') = vals (i.val + 1) (z i') := by rw [hi]
      show RB (vals i.val (z i)) (vals i'.val (z i'))
      rw [e, rowB i.val (z i) (z i') (bound_of_ZA (hz.1 i))
        (fun j => by rw [← hi]; exact bound_of_ZA (hz.1 i') j)]
      exact hz.2 i i' hi
    · have := hl i j hi hj
      have := bound_of_ZA (hz.1 i) j
      simp only [vals]
      omega

theorem injOn (n : ℕ) :
    Set.InjOn (fun z : Fin n → Fin 5 → Fin 7 => fun i => vals i.val (z i)) {z | GZ n z ∧ LZ n z} := by
  intro z hz z' hz' h
  funext i j
  have e := congrFun (congrFun h i) j
  simp only [vals] at e
  have b := bound_of_ZA (hz.1.1 i) j
  have b' := bound_of_ZA (hz'.1.1 i) j
  exact Fin.ext (by omega)

theorem a_eq (n : ℕ) :
    a n = (Finset.univ.filter fun z : Fin n → Fin 5 → Fin 7 => GZ n z ∧ LZ n z).card := by
  unfold a
  rw [set_eq, Set.ncard_image_of_injOn (injOn n), ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp

theorem GZ_snoc (m : ℕ) (y : Fin (m + 1) → Fin 5 → Fin 7) (t : Fin 5 → Fin 7) :
    GZ (m + 1 + 1) (Fin.snoc y t) ↔
      GZ (m + 1) y ∧ ZA (min (m + 1) 6) t = true ∧ ZB (min m 6) (y (Fin.last m)) t = true := by
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨fun i => ?_, fun i i' h => ?_⟩, ?_, ?_⟩
    · have := hA (Fin.castSucc i)
      simpa only [Fin.snoc_castSucc, Fin.coe_castSucc] using this
    · have := hB (Fin.castSucc i) (Fin.castSucc i') (by simpa only [Fin.coe_castSucc] using h)
      simpa only [Fin.snoc_castSucc, Fin.coe_castSucc] using this
    · have := hA (Fin.last (m + 1))
      simpa only [Fin.snoc_last, Fin.val_last] using this
    · have := hB (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) (by simp)
      simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.coe_castSucc, Fin.val_last] using this
  · rintro ⟨⟨hA, hB⟩, ht, hl⟩
    refine ⟨fun i => ?_, fun i i' h => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last, Fin.val_last] using ht
      | cast i => simpa only [Fin.snoc_castSucc, Fin.coe_castSucc] using hA i
    · induction i' using Fin.lastCases with
      | last =>
        have hi : i = Fin.castSucc (Fin.last m) := by
          apply Fin.ext
          simp only [Fin.val_last] at h
          simp only [Fin.coe_castSucc, Fin.val_last]
          omega
        subst hi
        simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.coe_castSucc, Fin.val_last] using hl
      | cast i'' =>
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.val_last, Fin.coe_castSucc] at h
          have := i''.isLt
          omega
        | cast i =>
          have := hB i i'' (by simpa only [Fin.coe_castSucc] using h)
          simpa only [Fin.snoc_castSucc, Fin.coe_castSucc] using this

theorem GZ_one (z : Fin (0 + 1) → Fin 5 → Fin 7) : GZ (0 + 1) z ↔ ZA 0 (z 0) = true := by
  constructor
  · rintro ⟨hA, -⟩
    simpa using hA 0
  · intro h
    refine ⟨fun i => ?_, fun i i' hi => ?_⟩
    · have hi : i = 0 := by
        ext
        simp only [Fin.val_zero]
        have := i.isLt
        omega
      subst hi
      simpa using h
    · have := i.isLt
      have := i'.isLt
      omega

theorem sum_snoc (m : ℕ) (f : (Fin (m + 1 + 1) → Fin 5 → Fin 7) → ℕ) :
    ∑ z : Fin (m + 1 + 1) → Fin 5 → Fin 7, f z =
      ∑ t : Fin 5 → Fin 7, ∑ y : Fin (m + 1) → Fin 5 → Fin 7, f (Fin.snoc y t) := by
  rw [← (Fin.snocEquiv fun _ => Fin 5 → Fin 7).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The number of deficit arrays with m + 1 rows whose last row is r. -/
def Cnt (m : ℕ) (r : Fin 5 → Fin 7) : ℕ :=
  ∑ z : Fin (m + 1) → Fin 5 → Fin 7, if GZ (m + 1) z ∧ z (Fin.last m) = r then 1 else 0

theorem LZ_iff (n : ℕ) (z : Fin (n + 1) → Fin 5 → Fin 7) :
    LZ (n + 1) z ↔ (z (Fin.last n) 4 : ℕ) = 2 := by
  constructor
  · intro h
    exact h _ _ (by simp) rfl
  · intro h i j hi hj
    have e1 : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    have e2 : j = 4 := Fin.ext (by have : ((4 : Fin 5) : ℕ) = 4 := rfl; omega)
    rw [e1, e2]
    exact h

theorem a_succ (n : ℕ) : a (n + 1) = ∑ r : Fin 5 → Fin 7,
    if (r 4 : ℕ) = 2 then Cnt n r else 0 := by
  rw [a_eq, Finset.card_filter]
  simp only [LZ_iff]
  have h : ∀ r : Fin 5 → Fin 7, (if (r 4 : ℕ) = 2 then Cnt n r else 0) =
      ∑ z : Fin (n + 1) → Fin 5 → Fin 7,
        if (r 4 : ℕ) = 2 ∧ GZ (n + 1) z ∧ z (Fin.last n) = r then 1 else 0 := by
    intro r
    unfold Cnt
    by_cases hr : (r 4 : ℕ) = 2
    · rw [if_pos hr]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      simp only [hr, true_and]
    · rw [if_neg hr]
      symm
      refine Finset.sum_eq_zero (fun z _ => ?_)
      simp only [hr, false_and, if_false]
  rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_eq_single (z (Fin.last n))]
  · by_cases h1 : GZ (n + 1) z <;> by_cases h2 : (z (Fin.last n) 4 : ℕ) = 2 <;> simp [h1, h2]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem Cnt_zero (r : Fin 5 → Fin 7) : Cnt 0 r = if ZA 0 r = true then 1 else 0 := by
  unfold Cnt
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 5 → Fin 7)) _
    (fun t => if ZA 0 t = true ∧ t = r then 1 else 0) (fun z => by
      simp only [Equiv.funUnique_apply, GZ_one]
      rfl)]
  rw [Finset.sum_eq_single r]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

theorem Cnt_succ (m : ℕ) (r : Fin 5 → Fin 7) :
    Cnt (m + 1) r = ∑ p : Fin 5 → Fin 7,
      if (ZA (min (m + 1) 6) r && ZB (min m 6) p r) = true then Cnt m p else 0 := by
  have lhs : Cnt (m + 1) r = ∑ y : Fin (m + 1) → Fin 5 → Fin 7,
      if GZ (m + 1) y ∧ ZA (min (m + 1) 6) r = true ∧ ZB (min m 6) (y (Fin.last m)) r = true
      then 1 else 0 := by
    unfold Cnt
    rw [sum_snoc, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [GZ_snoc, Fin.snoc_last, and_true]
    · intro t _ ht
      refine Finset.sum_eq_zero (fun y _ => ?_)
      simp [Fin.snoc_last, ht]
    · simp
  have rhs : ∀ p : Fin 5 → Fin 7,
      (if (ZA (min (m + 1) 6) r && ZB (min m 6) p r) = true then Cnt m p else 0) =
        ∑ y : Fin (m + 1) → Fin 5 → Fin 7,
          if (ZA (min (m + 1) 6) r && ZB (min m 6) p r) = true ∧ GZ (m + 1) y ∧
            y (Fin.last m) = p then 1 else 0 := by
    intro p
    unfold Cnt
    split_ifs with h
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [h]
    · symm
      refine Finset.sum_eq_zero (fun y _ => ?_)
      simp [h]
  rw [lhs, Finset.sum_congr rfl (fun p _ => rhs p), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (y (Fin.last m))]
  · simp only [and_true, Bool.and_eq_true]
    by_cases h1 : GZ (m + 1) y <;> by_cases h2 : ZA (min (m + 1) 6) r = true <;>
      by_cases h3 : ZB (min m 6) (y (Fin.last m)) r = true <;> simp [h1, h2, h3]
  · intro p _ hp
    simp [Ne.symm hp]
  · simp

/-- From row 6 on the transfer does not depend on the row. -/
theorem Cnt_hom (m : ℕ) (hm : 6 ≤ m) (r : Fin 5 → Fin 7) :
    Cnt (m + 1) r = ∑ p : Fin 5 → Fin 7,
      if (ZA 6 r && ZB 6 p r) = true then Cnt m p else 0 := by
  rw [Cnt_succ, Nat.min_eq_right (by omega : 6 ≤ m + 1), Nat.min_eq_right hm]

theorem ZB_down {c : ℕ} {p r : Fin 5 → Fin 7} (h : ZB c p r = true) (j : Fin 5) :
    (r j : ℕ) = p j + (if j.val ≤ c then 1 else 0) ∨
      (r j : ℕ) + 1 = p j + (if j.val ≤ c then 1 else 0) := by
  exact ((ZB_iff c p r).1 h).1 j

/-- The candidate row above r for the choice e: the deficit r j + e j - 1 where the step down
raises the king-move distance (j ≤ c) and r j + e j elsewhere. -/
def pred (c : ℕ) (r : Fin 5 → Fin 7) (e : Fin 5 → Fin 2) : Fin 5 → Fin 7 :=
  fun j => ⟨min ((r j : ℕ) + e j - (if j.val ≤ c then 1 else 0)) 6, by omega⟩

/-- The choice e gives a candidate row above r without cutting off any value. -/
def valid (c : ℕ) (r : Fin 5 → Fin 7) (e : Fin 5 → Fin 2) : Bool :=
  (List.finRange 5).all (fun j => decide ((if j.val ≤ c then 1 else 0) ≤ (r j : ℕ) + e j ∧
    (r j : ℕ) + e j - (if j.val ≤ c then 1 else 0) ≤ 6))

theorem valid_iff (c : ℕ) (r : Fin 5 → Fin 7) (e : Fin 5 → Fin 2) : valid c r e = true ↔
    ∀ j : Fin 5, (if j.val ≤ c then 1 else 0) ≤ (r j : ℕ) + e j ∧
      (r j : ℕ) + e j - (if j.val ≤ c then 1 else 0) ≤ 6 := by
  simp only [valid, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

/-- The rows above r that a step down allows are the candidates `pred c r e`. -/
theorem sum_pred (c : ℕ) (r : Fin 5 → Fin 7) (f : (Fin 5 → Fin 7) → ℕ) :
    ∑ e : Fin 5 → Fin 2,
        (if (valid c r e && ZB c (pred c r e) r) = true then f (pred c r e) else 0) =
      ∑ p : Fin 5 → Fin 7, (if ZB c p r = true then f p else 0) := by
  apply Finset.sum_bij_ne_zero (fun e _ _ => pred c r e)
  · intro e _ _
    exact Finset.mem_univ _
  · intro e₁ _ h₁ e₂ _ h₂ he
    have v₁ : valid c r e₁ = true := by
      by_contra hv
      exact h₁ (by simp [hv])
    have v₂ : valid c r e₂ = true := by
      by_contra hv
      exact h₂ (by simp [hv])
    rw [valid_iff] at v₁ v₂
    funext j
    have hj := congrArg Fin.val (congrFun he j)
    simp only [pred] at hj
    have a1 := v₁ j
    have a2 := v₂ j
    have := (e₁ j).isLt
    have := (e₂ j).isLt
    apply Fin.ext
    split_ifs at a1 a2 hj <;> omega
  · intro p _ hp
    have hz : ZB c p r = true := by
      by_contra h
      exact hp (by simp [h])
    let e : Fin 5 → Fin 2 := fun j =>
      ⟨(p j : ℕ) + (if j.val ≤ c then 1 else 0) - r j, by
        have := ZB_down hz j
        split_ifs at this ⊢ <;> omega⟩
    have hv : valid c r e = true := by
      rw [valid_iff]
      intro j
      have hd := ZB_down hz j
      have := (p j).isLt
      simp only [e]
      split_ifs at hd ⊢ <;> omega
    have hpe : pred c r e = p := by
      funext j
      apply Fin.ext
      have hd := ZB_down hz j
      have := (p j).isLt
      simp only [pred, e]
      split_ifs at hd ⊢ <;> omega
    refine ⟨e, Finset.mem_univ _, ?_, hpe⟩
    rw [hpe]
    simpa [hv, hz] using hp
  · intro e _ h
    have v : valid c r e = true := by
      by_contra hv
      exact h (by simp [hv])
    simp [v]

/-- The contribution of the candidate `pred c r e` to the count of r. -/
def spTerm (c : ℕ) (f : (Fin 5 → Fin 7) → ℕ) (r : Fin 5 → Fin 7) (e : Fin 5 → Fin 2) : ℕ :=
  if (valid c r e && ZB c (pred c r e) r) = true then f (pred c r e) else 0

/-- The transfer with the rows above r restricted to the candidates. -/
theorem Cnt_sparse (m : ℕ) (r : Fin 5 → Fin 7) :
    Cnt (m + 1) r = if ZA (min (m + 1) 6) r = true then
      ∑ e : Fin 5 → Fin 2, spTerm (min m 6) (Cnt m) r e else 0 := by
  rw [Cnt_succ]
  split_ifs with h
  · simp only [spTerm]
    rw [sum_pred]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp [h]
  · refine Finset.sum_eq_zero (fun p _ => ?_)
    simp [h]

/-- The row with base-b digits of n, column j holding the digit of b ^ j (the kernel evaluates it by
arithmetic on numerals). -/
def dig (b : ℕ) (hb : 0 < b) (n : ℕ) : Fin 5 → Fin b := fun j => ⟨n / b ^ j.val % b, Nat.mod_lt _ hb⟩

theorem sum_dig (b : ℕ) (hb : 0 < b) (g : (Fin 5 → Fin b) → ℕ) :
    ∑ f, g f = ∑ n ∈ Finset.range (b ^ 5), g (dig b hb n) := by
  rw [← (finFunctionFinEquiv (m := b) (n := 5)).symm.sum_comp]
  exact Fin.sum_univ_eq_sum_range (fun n => g (dig b hb n)) _

/-- The position of a row of deficits in the tables. -/
def code (r : Fin 5 → Fin 7) : ℕ :=
  (r 0 : ℕ) + (r 1 : ℕ) * 7 + (r 2 : ℕ) * 49 + (r 3 : ℕ) * 343 + (r 4 : ℕ) * 2401

theorem dig_code (r : Fin 5 → Fin 7) : dig 7 (by norm_num) (code r) = r := by
  funext j
  apply Fin.ext
  simp only [dig, code]
  have := (r 0).isLt
  have := (r 1).isLt
  have := (r 2).isLt
  have := (r 3).isLt
  have := (r 4).isLt
  fin_cases j <;> simp <;> omega

/-- The sum of `Cnt_sparse` over the choices e, by their codes. -/
def spSum (c : ℕ) (f : (Fin 5 → Fin 7) → ℕ) (r : Fin 5 → Fin 7) : ℕ :=
  ∑ n ∈ Finset.range (2 ^ 5), spTerm c f r (dig 2 (by norm_num) n)

theorem Cnt_sp (m : ℕ) (r : Fin 5 → Fin 7) :
    Cnt (m + 1) r = if ZA (min (m + 1) 6) r = true then spSum (min m 6) (Cnt m) r else 0 := by
  rw [Cnt_sparse, sum_dig 2 (by norm_num)]
  rfl

/-- Packs a table of (code, count) pairs as 32-bit digits, the count of a code at its digit. -/
def pk (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun kv acc => acc + kv.2 <<< (32 * kv.1)) 0

/-- The nonzero counts Cnt 0 r, by the code of r. -/
def L0 : List (ℕ × ℕ) :=
  [(0, 1), (2401, 1), (2744, 1), (2793, 1), (2800, 1), (5145, 1), (5194, 1), (5201, 1),
    (5537, 1), (5544, 1), (5593, 1), (7938, 1), (7945, 1), (7994, 1), (8337, 1), (10738, 1)]

def t0 (r : Fin 5 → Fin 7) : ℕ := pk L0 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 1 r, by the code of r. -/
def L1 : List (ℕ × ℕ) :=
  [(0, 2), (1, 2), (2401, 3), (2402, 3), (2744, 4), (2745, 4), (2793, 4), (2794, 4), (2801, 2),
    (5145, 4), (5146, 4), (5194, 6), (5195, 6), (5202, 3), (5537, 6), (5538, 6), (5545, 4),
    (5594, 2), (7938, 5), (7939, 5), (7946, 4), (7995, 3), (8338, 2), (10739, 1)]

def t1 (r : Fin 5 → Fin 7) : ℕ := pk L1 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 2 r, by the code of r. -/
def L2 : List (ℕ × ℕ) :=
  [(0, 5), (1, 5), (8, 10), (9, 5), (2401, 11), (2402, 11), (2409, 22), (2410, 11), (2744, 18),
    (2745, 18), (2752, 36), (2753, 18), (2801, 25), (2802, 15), (2809, 5), (5145, 21),
    (5146, 21), (5153, 42), (5154, 21), (5202, 45), (5203, 28), (5210, 11), (5545, 35),
    (5546, 24), (5553, 13), (5602, 5), (7946, 20), (7947, 15), (7954, 10), (8003, 6), (8346, 3),
    (10747, 1)]

def t2 (r : Fin 5 → Fin 7) : ℕ := pk L2 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 3 r, by the code of r. -/
def L3 : List (ℕ × ℕ) :=
  [(0, 16), (1, 16), (8, 32), (9, 16), (57, 64), (58, 48), (65, 48), (66, 16), (2401, 50),
    (2402, 50), (2409, 100), (2410, 50), (2458, 200), (2459, 150), (2466, 150), (2467, 50),
    (2801, 226), (2802, 187), (2809, 230), (2810, 82), (2858, 129), (2859, 59), (2866, 16),
    (5202, 184), (5203, 163), (5210, 230), (5211, 88), (5259, 201), (5260, 101), (5267, 34),
    (5602, 128), (5603, 73), (5610, 34), (5659, 11), (8003, 55), (8004, 35), (8011, 20),
    (8060, 10), (8403, 4), (10804, 1)]

def t3 (r : Fin 5 → Fin 7) : ℕ := pk L3 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 4 r, by the code of r. -/
def L4 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 810), (2802, 760), (2809, 1260), (2810, 550), (2858, 1720), (2859, 1110), (2866, 830),
    (2867, 220), (3201, 1550), (3202, 1140), (3209, 1120), (3210, 330), (3258, 540), (3259, 210),
    (3266, 50), (5602, 961), (5603, 777), (5610, 911), (5611, 297), (5659, 681), (5660, 297),
    (5667, 88), (6002, 366), (6003, 183), (6010, 75), (6059, 21), (8403, 125), (8404, 70),
    (8411, 35), (8460, 15), (8803, 5), (11204, 1)]

def t4 (r : Fin 5 → Fin 7) : ℕ := pk L4 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 5 r, by the code of r. -/
def L5 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 1866), (2802, 1800), (2809, 3220), (2810, 1486), (2858, 5140), (2859, 3538),
    (2866, 2998), (2867, 880), (3201, 6860), (3202, 5522), (3209, 6620), (3210, 2320),
    (3258, 4980), (3259, 2600), (3266, 1380), (3267, 286), (5602, 7061), (5603, 6251),
    (5610, 9068), (5611, 3577), (5659, 10119), (5660, 5888), (5667, 3708), (5668, 847),
    (6002, 7680), (6003, 5169), (6010, 4386), (6011, 1134), (6059, 1866), (6060, 645),
    (6067, 138), (8403, 3821), (8404, 2860), (8411, 2930), (8412, 847), (8460, 1920),
    (8461, 748), (8468, 198), (8803, 890), (8804, 399), (8811, 146), (8860, 36), (11204, 251),
    (11205, 126), (11212, 56), (11261, 21), (11604, 6), (14005, 1)]

def t5 (r : Fin 5 → Fin 7) : ℕ := pk L5 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 6 r, by the code of r. -/
def L6 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 2922), (2802, 2856), (2809, 5316), (2810, 2526), (2858, 9196), (2859, 6538),
    (2866, 5894), (2867, 1816), (3201, 14336), (3202, 11942), (3209, 15364), (3210, 5684),
    (3258, 12996), (3259, 7196), (3266, 4208), (3267, 946), (5602, 25947), (5603, 24081),
    (5610, 39078), (5611, 16797), (5659, 53058), (5660, 33997), (5667, 25463), (5668, 6777),
    (6002, 56481), (6003, 42560), (6010, 45172), (6011, 14385), (6059, 28675), (6060, 13576),
    (6067, 6221), (6068, 1133), (8403, 44000), (8404, 36939), (8411, 48182), (8412, 17494),
    (8460, 46561), (8461, 24941), (8468, 13852), (8469, 2828), (8803, 30632), (8804, 19131),
    (8811, 14476), (8812, 3374), (8860, 5515), (8861, 1729), (8868, 336), (11204, 12672),
    (11205, 8851), (11212, 8111), (11213, 2120), (11261, 4734), (11262, 1673), (11269, 400),
    (11604, 1925), (11605, 784), (11612, 259), (11661, 57), (14005, 461), (14006, 210),
    (14013, 84), (14062, 28), (14405, 7), (16806, 1)]

def t6 (r : Fin 5 → Fin 7) : ℕ := pk L6 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 7 r, by the code of r. -/
def L7 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 3978), (2802, 3912), (2809, 7428), (2810, 3582), (2858, 13404), (2859, 9690),
    (2866, 9030), (2867, 2856), (3201, 22600), (3202, 19150), (3209, 25556), (3210, 9724),
    (3258, 22948), (3259, 13092), (3266, 8040), (3267, 1882), (5602, 60573), (5603, 57651),
    (5610, 99882), (5611, 45087), (5659, 152376), (5660, 102897), (5667, 84633), (5668, 24297),
    (6002, 196802), (6003, 156519), (6010, 184170), (6011, 63674), (6059, 136918), (6060, 70864),
    (6067, 37394), (6068, 7723), (8403, 242645), (8404, 216698), (8411, 322910), (8412, 130293),
    (8460, 385852), (8461, 232313), (8468, 157473), (8469, 38656), (8803, 348570),
    (8804, 248089), (8811, 238986), (8812, 70396), (8860, 133826), (8861, 58590), (8868, 24034),
    (11204, 218986), (11205, 174986), (11212, 208464), (11213, 70417), (11261, 179227),
    (11262, 89362), (11269, 44761), (11604, 104122), (11605, 60818), (11612, 41732),
    (11661, 14387), (14005, 36754), (14006, 24082), (14013, 20018), (14062, 10530),
    (14405, 3808), (16806, 791)]

def t7 (r : Fin 5 → Fin 7) : ℕ := pk L7 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 8 r, by the code of r. -/
def L8 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 5034), (2802, 4968), (2809, 9540), (2810, 4638), (2858, 17628), (2859, 12858),
    (2866, 12198), (2867, 3912), (3201, 31032), (3202, 26526), (3209, 36084), (3210, 13932),
    (3258, 33444), (3259, 19380), (3266, 12216), (3267, 2922), (5602, 111895), (5603, 107917),
    (5610, 194078), (5611, 90073), (5659, 317536), (5660, 220959), (5667, 192135), (5668, 57667),
    (6002, 460736), (6003, 377563), (6010, 471562), (6011, 170800), (6059, 383986),
    (6060, 208662), (6067, 118852), (6068, 26179), (8403, 809929), (8404, 749356),
    (8411, 1212906), (8412, 521201), (8460, 1659650), (8461, 1067827), (8468, 809977),
    (8469, 218264), (8803, 1842514), (8804, 1403067), (8811, 1526994), (8812, 497144),
    (8860, 1020814), (8861, 498044), (8868, 241246), (11204, 1735661), (11205, 1493016),
    (11212, 2061999), (11213, 785681), (11261, 2213719), (11262, 1260311), (11269, 784392),
    (11604, 1751134), (11605, 1183578), (11612, 1049268), (11661, 529800), (14005, 922539),
    (14006, 703553), (14013, 773246), (14062, 600876), (14405, 312443), (16806, 95983)]

def t8 (r : Fin 5 → Fin 7) : ℕ := pk L8 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 9 r, by the code of r. -/
def L9 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 6090), (2802, 6024), (2809, 11652), (2810, 5694), (2858, 21852), (2859, 16026),
    (2866, 15366), (2867, 4968), (3201, 39480), (3202, 33918), (3209, 46644), (3210, 18156),
    (3258, 44004), (3259, 25716), (3266, 16440), (3267, 3978), (5602, 180097), (5603, 175063),
    (5610, 322034), (5611, 151939), (5659, 550216), (5660, 389661), (5667, 350277),
    (5668, 107917), (6002, 858512), (6003, 715585), (6010, 925486), (6011, 344344),
    (6059, 795670), (6060, 444690), (6067, 264940), (6068, 60589), (8403, 2002091),
    (8404, 1890196), (8411, 3220230), (8412, 1437951), (8460, 4812682), (8461, 3224481),
    (8468, 2626271), (8469, 749668), (8803, 6125688), (8804, 4855023), (8811, 5696594),
    (8812, 1968490), (8860, 4248954), (8861, 2205318), (8868, 1173272), (11204, 8010016),
    (11205, 7200087), (11212, 10935842), (11213, 4485111), (11261, 13600705), (11262, 8362880),
    (11269, 5900059), (11604, 13297784), (11605, 9719609), (11612, 9864706), (11661, 6018526),
    (14005, 10178068), (14006, 8442407), (14013, 10882514), (14062, 10641740), (14405, 7513994),
    (16806, 3408640)]

def t9 (r : Fin 5 → Fin 7) : ℕ := pk L9 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 10 r, by the code of r. -/
def L10 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 7146), (2802, 7080), (2809, 13764), (2810, 6750), (2858, 26076), (2859, 19194),
    (2866, 18534), (2867, 6024), (3201, 47928), (3202, 41310), (3209, 57204), (3210, 22380),
    (3258, 54564), (3259, 32052), (3266, 20664), (3267, 5034), (5602, 265195), (5603, 259105),
    (5610, 483782), (5611, 230701), (5659, 850480), (5660, 609051), (5667, 559107),
    (5668, 175063), (6002, 1391456), (6003, 1171879), (6010, 1548370), (6011, 585472),
    (6059, 1376314), (6060, 782094), (6067, 478612), (6068, 111895), (8403, 4088013),
    (8404, 3907916), (8411, 6880234), (8412, 3147381), (8460, 10902254), (8461, 7491435),
    (8468, 6386205), (8469, 1890212), (8803, 15220452), (8804, 12359849), (8811, 15205534),
    (8812, 5451466), (8860, 12168734), (8861, 6560382), (8868, 3701468), (11204, 26060903),
    (11205, 24058812), (11212, 38886158), (11213, 16717542), (11261, 53486684),
    (11262, 34538298), (11269, 26461976), (11604, 60672909), (11605, 46537205),
    (11612, 51503894), (11661, 35491188), (14005, 63222502), (14006, 55212486),
    (14013, 79022406), (14062, 90248732), (14405, 79045354), (16806, 51067363)]

def t10 (r : Fin 5 → Fin 7) : ℕ := pk L10 >>> (32 * code r) % 4294967296

/-- The nonzero counts Cnt 11 r, by the code of r. -/
def L11 : List (ℕ × ℕ) :=
  [(0, 66), (1, 66), (8, 132), (9, 66), (57, 264), (58, 198), (65, 198), (66, 66), (400, 528),
    (401, 462), (408, 660), (409, 264), (457, 660), (458, 396), (465, 264), (466, 66),
    (2801, 8202), (2802, 8136), (2809, 15876), (2810, 7806), (2858, 30300), (2859, 22362),
    (2866, 21702), (2867, 7080), (3201, 56376), (3202, 48702), (3209, 67764), (3210, 26604),
    (3258, 65124), (3259, 38388), (3266, 24888), (3267, 6090), (5602, 367189), (5603, 360043),
    (5610, 679322), (5611, 326359), (5659, 1218328), (5660, 879129), (5667, 818625),
    (5668, 259105), (6002, 2059568), (6003, 1746445), (6010, 2340214), (6011, 894184),
    (6059, 2125918), (6060, 1220874), (6067, 759868), (6068, 180097), (8403, 7338031),
    (8404, 7072836), (8411, 12733278), (8412, 5919547), (8460, 21006506), (8461, 14676557),
    (8468, 12895627), (8469, 3907916), (8803, 31266436), (8804, 25786967), (8811, 32713554),
    (8812, 12006382), (8860, 27416914), (8861, 15138346), (8868, 8866924), (11204, 67059772),
    (11205, 62971759), (11212, 106121320), (11213, 47057477), (11261, 156571602),
    (11262, 104387993), (11269, 84537117), (11604, 197447126), (11605, 156165771),
    (11612, 183014798), (11661, 136917542), (14005, 266387968), (14006, 240327065),
    (14013, 369273784), (14062, 470658360), (14405, 481911322), (16806, 417818843)]

def t11 (r : Fin 5 → Fin 7) : ℕ := pk L11 >>> (32 * code r) % 4294967296

set_option maxHeartbeats 10000000 in
lemma Cnt0 (r : Fin 5 → Fin 7) : Cnt 0 r = t0 r := by
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA 0 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then 1 else 0) = t0 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_zero, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt1 (r : Fin 5 → Fin 7) : Cnt 1 r = t1 r := by
  have hf : Cnt 0 = t0 := funext Cnt0
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 1 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 0 6) t0 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t1 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt2 (r : Fin 5 → Fin 7) : Cnt 2 r = t2 r := by
  have hf : Cnt 1 = t1 := funext Cnt1
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 2 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 1 6) t1 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t2 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt3 (r : Fin 5 → Fin 7) : Cnt 3 r = t3 r := by
  have hf : Cnt 2 = t2 := funext Cnt2
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 3 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 2 6) t2 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t3 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt4 (r : Fin 5 → Fin 7) : Cnt 4 r = t4 r := by
  have hf : Cnt 3 = t3 := funext Cnt3
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 4 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 3 6) t3 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t4 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt5 (r : Fin 5 → Fin 7) : Cnt 5 r = t5 r := by
  have hf : Cnt 4 = t4 := funext Cnt4
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 5 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 4 6) t4 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t5 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt6 (r : Fin 5 → Fin 7) : Cnt 6 r = t6 r := by
  have hf : Cnt 5 = t5 := funext Cnt5
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 6 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 5 6) t5 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t6 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt7 (r : Fin 5 → Fin 7) : Cnt 7 r = t7 r := by
  have hf : Cnt 6 = t6 := funext Cnt6
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 7 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 6 6) t6 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t7 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt8 (r : Fin 5 → Fin 7) : Cnt 8 r = t8 r := by
  have hf : Cnt 7 = t7 := funext Cnt7
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 8 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 7 6) t7 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t8 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt9 (r : Fin 5 → Fin 7) : Cnt 9 r = t9 r := by
  have hf : Cnt 8 = t8 := funext Cnt8
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 9 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 8 6) t8 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t9 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt10 (r : Fin 5 → Fin 7) : Cnt 10 r = t10 r := by
  have hf : Cnt 9 = t9 := funext Cnt9
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 10 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 9 6) t9 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t10 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
lemma Cnt11 (r : Fin 5 → Fin 7) : Cnt 11 r = t11 r := by
  have hf : Cnt 10 = t10 := funext Cnt10
  have h : ∀ c0 c1 c2 c3 c4 : Fin 7,
      (if ZA (min 11 6) (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) = true then spSum (min 10 6) t10 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) else 0) =
        t11 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
    decide +kernel
  rw [Cnt_sp, hf, ← dig_code r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

set_option maxHeartbeats 10000000 in
/-- The difference equation of order 3 on the deficit rows ending with at most 2 (the
others never reach the lower right condition), from m = 8 on. -/
theorem Cnt_rec (m : ℕ) : ∀ r : Fin 5 → Fin 7, (r 4 : ℕ) ≤ 2 →
    (Cnt (m + 11) r : ℤ) = 3 * Cnt (m + 10) r - 3 * Cnt (m + 9) r + Cnt (m + 8) r := by
  induction m with
  | zero =>
    intro r hr
    simp only [Nat.zero_add, Cnt8, Cnt9, Cnt10, Cnt11]
    have h : ∀ c0 c1 c2 c3 c4 : Fin 7, ((dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) 4 : ℕ) ≤ 2 →
        (t11 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) : ℤ) = 3 * t10 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) - 3 * t9 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) + t8 (dig 7 (by norm_num) ((c0 : ℕ) + (c1 : ℕ) * 7 + (c2 : ℕ) * 49 + (c3 : ℕ) * 343 + (c4 : ℕ) * 2401)) := by
      decide +kernel
    rw [← dig_code r] at hr ⊢
    exact h (r 0) (r 1) (r 2) (r 3) (r 4) hr
  | succ m ih =>
    intro r hr
    rw [show m + 1 + 11 = m + 11 + 1 by omega, show m + 1 + 10 = m + 10 + 1 by omega,
      show m + 1 + 9 = m + 9 + 1 by omega, show m + 1 + 8 = m + 8 + 1 by omega,
      Cnt_hom (m + 11) (by omega), Cnt_hom (m + 10) (by omega), Cnt_hom (m + 9) (by omega),
      Cnt_hom (m + 8) (by omega)]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs with hT
    · apply ih p
      rw [Bool.and_eq_true] at hT
      have hd := ZB_down hT.2 4
      have : ((4 : Fin 5) : ℕ) = 4 := rfl
      split_ifs at hd <;> omega
    · simp

/-- The recurrence of a, for n >= 12. -/
theorem a_rec (m : ℕ) :
    (a (m + 11 + 1) : ℤ) = 3 * a (m + 10 + 1) - 3 * a (m + 9 + 1) + a (m + 8 + 1) := by
  rw [a_succ, a_succ, a_succ, a_succ]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs with hq
  · exact Cnt_rec m r (le_of_eq hq)
  · simp

set_option maxHeartbeats 10000000 in
lemma v1 : a 1 = 6 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt0]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v2 : a 2 = 41 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt1]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v3 : a 3 = 266 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt2]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v4 : a 4 = 1247 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt3]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v5 : a 5 = 4657 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt4]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v6 : a 6 = 67537 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt5]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v7 : a 7 = 433401 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt6]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v8 : a 8 = 1481460 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt7]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v9 : a 9 = 3510600 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt8]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v10 : a 10 = 6637020 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt9]
  decide +kernel

set_option maxHeartbeats 10000000 in
lemma v11 : a 11 = 10878576 := by
  rw [a_succ, sum_dig 7 (by norm_num)]
  simp only [Cnt10]
  decide +kernel

/-- Barker's recurrence, for n > 11. -/
theorem recurrence (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 + 3 + 1 := ⟨n - 12, by omega⟩
  rw [show m + 8 + 3 + 1 - 1 = m + 10 + 1 by omega, show m + 8 + 3 + 1 - 2 = m + 9 + 1 by omega,
    show m + 8 + 3 + 1 - 3 = m + 8 + 1 by omega, show m + 8 + 3 + 1 = m + 11 + 1 by omega]
  exact a_rec m

/-- Barker's g.f., as A(x) (1 - x)^3 = its numerator in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 3 =
    X * (6 + 23 * X + 161 * X ^ 2 + 566 * X ^ 3 + 1673 * X ^ 4 + 57041 * X ^ 5 +
      243514 * X ^ 6 + 379211 * X ^ 7 + 298886 * X ^ 8 + 116199 * X ^ 9 + 17856 * X ^ 10) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 3 = A - C 3 * (A * X ^ 1) + C 3 * (A * X ^ 2) - A * X ^ 3 := by
    simp only [map_ofNat]; ring
  have e2 : (X * (6 + 23 * X + 161 * X ^ 2 + 566 * X ^ 3 + 1673 * X ^ 4 + 57041 * X ^ 5 +
      243514 * X ^ 6 + 379211 * X ^ 7 + 298886 * X ^ 8 + 116199 * X ^ 9 + 17856 * X ^ 10) : ℤ⟦X⟧) =
      X ^ 1 * C 6 + X ^ 2 * C 23 + X ^ 3 * C 161 + X ^ 4 * C 566 + X ^ 5 * C 1673 + X ^ 6 * C 57041 + X ^ 7 * C 243514 + X ^ 8 * C 379211 + X ^ 9 * C 298886 + X ^ 10 * C 116199 + X ^ 11 * C 17856 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 12 with hn | hn
  · interval_cases n <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 12 := ⟨n - 12, by omega⟩
    have h := recurrence (q + 12) (by omega)
    simp only [show q + 12 - 1 = q + 11 by omega, show q + 12 - 2 = q + 10 by omega,
      show q + 12 - 3 = q + 9 by omega] at h ⊢
    simp only [show ¬ q + 12 = 0 by omega, show 1 ≤ q + 12 by omega, show ¬ q + 11 = 0 by omega,
      show 2 ≤ q + 12 by omega, show ¬ q + 10 = 0 by omega, show 3 ≤ q + 12 by omega,
      show ¬ q + 9 = 0 by omega, show ¬ q + 12 = 1 by omega, show ¬ q + 12 = 2 by omega, show ¬ q + 12 = 3 by omega, show ¬ q + 12 = 4 by omega, show ¬ q + 12 = 5 by omega, show ¬ q + 12 = 6 by omega, show ¬ q + 12 = 7 by omega, show ¬ q + 12 = 8 by omega, show ¬ q + 12 = 9 by omega, show ¬ q + 12 = 10 by omega, show ¬ q + 12 = 11 by omega, if_true, if_false]
    rw [h]
    ring

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 3 =
      X * (6 + 23 * X + 161 * X ^ 2 + 566 * X ^ 3 + 1673 * X ^ 4 + 57041 * X ^ 5 +
        243514 * X ^ 6 + 379211 * X ^ 7 + 298886 * X ^ 8 + 116199 * X ^ 9 + 17856 * X ^ 10) ∧
    ∀ n : ℕ, 11 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) :=
  ⟨gf, recurrence⟩

end OMA.S_oeis_a252980

theorem OMA.solution : type_of% @OMA.S_oeis_a252980.main :=
  OMA.S_oeis_a252980.conjecture

