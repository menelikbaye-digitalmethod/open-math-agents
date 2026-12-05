import OMAStatements.S_oeis_a252831

namespace OMA.S_oeis_a252831

open PowerSeries

/-- The conditions of the entry on one row v with row index i. -/
def RA (i : ℕ) (v : Fin 3 → ℕ) : Prop :=
  (∀ j : Fin 3, i = 0 → j.val = 0 → v j = 0) ∧
  (∀ j : Fin 3, max i j.val ≤ v j + 2 ∧ v j ≤ max i j.val + 2) ∧
  (∀ j j' : Fin 3, j'.val = j.val + 1 → step01 (v j) (v j'))

/-- The conditions of the entry between a row u and the row v below it. -/
def RB (u v : Fin 3 → ℕ) : Prop :=
  (∀ j : Fin 3, step01 (u j) (v j)) ∧
  (∀ j j' : Fin 3, j'.val = j.val + 1 → step01 (u j) (v j'))

theorem good_iff (n : ℕ) (x : Fin n → Fin 3 → ℕ) :
    good n x ↔ (∀ i : Fin n, RA i.val (x i)) ∧
      ∀ i i' : Fin n, i'.val = i.val + 1 → RB (x i) (x i') := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun i => ⟨fun j hi hj => h1 i j hi hj, fun j => h2 i j, fun j j' hj => h3 i j j' hj⟩,
      fun i i' hi => ⟨fun j => h4 i i' j hi, fun j j' hj => h5 i i' j j' hi hj⟩⟩
  · rintro ⟨hA, hB⟩
    exact ⟨fun i j hi hj => (hA i).1 j hi hj, fun i j => (hA i).2.1 j,
      fun i j j' hj => (hA i).2.2 j j' hj, fun i i' j hi => (hB i i' hi).1 j,
      fun i i' j j' hi hj => (hB i i' hi).2 j j' hj⟩

/-- The steps from the upper left 0 keep every value at most its king-move distance. -/
theorem le_dist {n : ℕ} {x : Fin n → Fin 3 → ℕ} (h : good n x) :
    ∀ s, ∀ (i : Fin n) (j : Fin 3), i.val + j.val = s → x i j ≤ max i.val j.val := by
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
c = min i 2: every deficit is at most max i j, and every step right changes the value by 0 or 1. -/
def ZA (c : ℕ) (r : Fin 3 → Fin 3) : Bool :=
  decide ((∀ j : Fin 3, (r j : ℕ) ≤ max c j.val) ∧
    ∀ j j' : Fin 3, j'.val = j.val + 1 →
      ((r j' : ℕ) = r j + (if c ≤ j.val then 1 else 0) ∨
        (r j' : ℕ) + 1 = r j + (if c ≤ j.val then 1 else 0)))

/-- The conditions between a row p of deficits at a row index i, with c = min i 2, and the row
r of deficits below it: every step down or diagonally down-right changes the value by 0 or 1. -/
def ZB (c : ℕ) (p r : Fin 3 → Fin 3) : Bool :=
  decide ((∀ j : Fin 3, (r j : ℕ) = p j + (if j.val ≤ c then 1 else 0) ∨
      (r j : ℕ) + 1 = p j + (if j.val ≤ c then 1 else 0)) ∧
    ∀ j j' : Fin 3, j'.val = j.val + 1 → ((r j' : ℕ) = p j ∨ (r j' : ℕ) = p j + 1))

/-- The values of a row r of deficits at row index i. -/
def vals (i : ℕ) (r : Fin 3 → Fin 3) : Fin 3 → ℕ := fun j => max i j.val - r j

theorem rowA (i : ℕ) (r : Fin 3 → Fin 3) :
    (RA i (vals i r) ∧ ∀ j : Fin 3, (r j : ℕ) ≤ max i j.val) ↔ ZA (min i 2) r = true := by
  simp only [RA, ZA, vals, step01, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, -, h3⟩, hb⟩
    refine ⟨fun j => ?_, fun j j' hj => ?_⟩
    · have := hb j
      have := (r j).isLt
      omega
    · have e := h3 j j' hj
      have b1 := hb j
      have b2 := hb j'
      have := (r j).isLt
      have := (r j').isLt
      have := j'.isLt
      split_ifs <;> omega
  · rintro ⟨hb, hs⟩
    refine ⟨⟨fun j hi hj => ?_, fun j => ?_, fun j j' hj => ?_⟩, fun j => ?_⟩
    · have := hb j
      omega
    · have := (r j).isLt
      have := hb j
      omega
    · have e := hs j j' hj
      have b1 := hb j
      have b2 := hb j'
      have := (r j).isLt
      have := (r j').isLt
      have := j'.isLt
      split_ifs at e <;> omega
    · have := (r j).isLt
      have := hb j
      omega

theorem rowB (i : ℕ) (p r : Fin 3 → Fin 3) (hp : ∀ j : Fin 3, (p j : ℕ) ≤ max i j.val)
    (hr : ∀ j : Fin 3, (r j : ℕ) ≤ max (i + 1) j.val) :
    RB (vals i p) (vals (i + 1) r) ↔ ZB (min i 2) p r = true := by
  simp only [RB, ZB, vals, step01, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j j' hj => ?_⟩
    · have e := h1 j
      have := hp j
      have := hr j
      have := (p j).isLt
      have := (r j).isLt
      have := j.isLt
      split_ifs <;> omega
    · have e := h2 j j' hj
      have := hp j
      have := hr j'
      have := (p j).isLt
      have := (r j').isLt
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
    · have e := h2 j j' hj
      have := hp j
      have := hr j'
      have := (p j).isLt
      have := (r j').isLt
      omega

theorem bound_of_ZA {i : ℕ} {r : Fin 3 → Fin 3} (h : ZA (min i 2) r = true) (j : Fin 3) :
    (r j : ℕ) ≤ max i j.val :=
  ((rowA i r).2 h).2 j

/-- The deficit form of the conditions on an array of deficits. -/
def GZ (n : ℕ) (z : Fin n → Fin 3 → Fin 3) : Prop :=
  (∀ i : Fin n, ZA (min i.val 2) (z i) = true) ∧
    ∀ i i' : Fin n, i'.val = i.val + 1 → ZB (min i.val 2) (z i) (z i') = true

instance (n : ℕ) : DecidablePred (GZ n) := fun z => by unfold GZ; infer_instance

theorem set_eq (n : ℕ) : {x : Fin n → Fin 3 → ℕ | good n x} =
    (fun z : Fin n → Fin 3 → Fin 3 => fun i => vals i.val (z i)) '' {z | GZ n z} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hx
    have hd : ∀ i j, x i j ≤ max i.val j.val := fun i j => le_dist hx (i.val + j.val) i j rfl
    have hw := hx.2.1
    let z : Fin n → Fin 3 → Fin 3 := fun i j =>
      ⟨max i.val j.val - x i j, by have := hd i j; have := (hw i j).1; omega⟩
    have hv : ∀ i, vals i.val (z i) = x i := fun i => by
      funext j
      simp only [vals, z]
      have := hd i j
      omega
    have hb : ∀ i j, ((z i j : Fin 3) : ℕ) ≤ max i.val j.val := fun i j => by
      simp only [z]
      omega
    rw [good_iff] at hx
    refine ⟨z, ⟨fun i => ?_, fun i i' hi => ?_⟩, funext hv⟩
    · rw [← rowA]
      exact ⟨by rw [hv]; exact hx.1 i, hb i⟩
    · have e : vals i'.val (z i') = vals (i.val + 1) (z i') := by rw [hi]
      rw [← rowB i.val (z i) (z i') (hb i) (fun j => by rw [← hi]; exact hb i' j), ← e, hv, hv]
      exact hx.2 i i' hi
  · rintro ⟨z, hz, rfl⟩
    rw [good_iff]
    refine ⟨fun i => ((rowA _ _).2 (hz.1 i)).1, fun i i' hi => ?_⟩
    have e : vals i'.val (z i') = vals (i.val + 1) (z i') := by rw [hi]
    show RB (vals i.val (z i)) (vals i'.val (z i'))
    rw [e, rowB i.val (z i) (z i') (bound_of_ZA (hz.1 i))
      (fun j => by rw [← hi]; exact bound_of_ZA (hz.1 i') j)]
    exact hz.2 i i' hi

theorem injOn (n : ℕ) :
    Set.InjOn (fun z : Fin n → Fin 3 → Fin 3 => fun i => vals i.val (z i)) {z | GZ n z} := by
  intro z hz z' hz' h
  funext i j
  have e := congrFun (congrFun h i) j
  simp only [vals] at e
  have b := bound_of_ZA (hz.1 i) j
  have b' := bound_of_ZA (hz'.1 i) j
  exact Fin.ext (by omega)

theorem a_eq (n : ℕ) :
    a n = (Finset.univ.filter fun z : Fin n → Fin 3 → Fin 3 => GZ n z).card := by
  unfold a
  rw [set_eq, Set.ncard_image_of_injOn (injOn n), ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp

theorem GZ_snoc (m : ℕ) (y : Fin (m + 1) → Fin 3 → Fin 3) (t : Fin 3 → Fin 3) :
    GZ (m + 1 + 1) (Fin.snoc y t) ↔
      GZ (m + 1) y ∧ ZA (min (m + 1) 2) t = true ∧ ZB (min m 2) (y (Fin.last m)) t = true := by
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

theorem GZ_one (z : Fin (0 + 1) → Fin 3 → Fin 3) : GZ (0 + 1) z ↔ ZA 0 (z 0) = true := by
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

theorem sum_snoc (m : ℕ) (f : (Fin (m + 1 + 1) → Fin 3 → Fin 3) → ℕ) :
    ∑ z : Fin (m + 1 + 1) → Fin 3 → Fin 3, f z =
      ∑ t : Fin 3 → Fin 3, ∑ y : Fin (m + 1) → Fin 3 → Fin 3, f (Fin.snoc y t) := by
  rw [← (Fin.snocEquiv fun _ => Fin 3 → Fin 3).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The number of deficit arrays with m + 1 rows whose last row is r. -/
def Cnt (m : ℕ) (r : Fin 3 → Fin 3) : ℕ :=
  ∑ z : Fin (m + 1) → Fin 3 → Fin 3, if GZ (m + 1) z ∧ z (Fin.last m) = r then 1 else 0

theorem a_succ (n : ℕ) : a (n + 1) = ∑ r : Fin 3 → Fin 3, Cnt n r := by
  rw [a_eq, Finset.card_filter]
  unfold Cnt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_eq_single (z (Fin.last n))]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem Cnt_zero (r : Fin 3 → Fin 3) : Cnt 0 r = if ZA 0 r = true then 1 else 0 := by
  unfold Cnt
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3 → Fin 3)) _
    (fun t => if ZA 0 t = true ∧ t = r then 1 else 0) (fun z => by
      simp only [Equiv.funUnique_apply, GZ_one]
      rfl)]
  rw [Finset.sum_eq_single r]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

theorem Cnt_succ (m : ℕ) (r : Fin 3 → Fin 3) :
    Cnt (m + 1) r = ∑ p : Fin 3 → Fin 3,
      if (ZA (min (m + 1) 2) r && ZB (min m 2) p r) = true then Cnt m p else 0 := by
  have lhs : Cnt (m + 1) r = ∑ y : Fin (m + 1) → Fin 3 → Fin 3,
      if GZ (m + 1) y ∧ ZA (min (m + 1) 2) r = true ∧ ZB (min m 2) (y (Fin.last m)) r = true
      then 1 else 0 := by
    unfold Cnt
    rw [sum_snoc, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [GZ_snoc, Fin.snoc_last, and_true]
    · intro t _ ht
      refine Finset.sum_eq_zero (fun y _ => ?_)
      simp [Fin.snoc_last, ht]
    · simp
  have rhs : ∀ p : Fin 3 → Fin 3,
      (if (ZA (min (m + 1) 2) r && ZB (min m 2) p r) = true then Cnt m p else 0) =
        ∑ y : Fin (m + 1) → Fin 3 → Fin 3,
          if (ZA (min (m + 1) 2) r && ZB (min m 2) p r) = true ∧ GZ (m + 1) y ∧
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
    by_cases h1 : GZ (m + 1) y <;> by_cases h2 : ZA (min (m + 1) 2) r = true <;>
      by_cases h3 : ZB (min m 2) (y (Fin.last m)) r = true <;> simp [h1, h2, h3]
  · intro p _ hp
    simp [Ne.symm hp]
  · simp

/-- From row 2 on the transfer does not depend on the row. -/
theorem Cnt_hom (m : ℕ) (hm : 2 ≤ m) (r : Fin 3 → Fin 3) :
    Cnt (m + 1) r = ∑ p : Fin 3 → Fin 3,
      if (ZA 2 r && ZB 2 p r) = true then Cnt m p else 0 := by
  rw [Cnt_succ, Nat.min_eq_right (by omega : 2 ≤ m + 1), Nat.min_eq_right hm]

theorem sum_pi_succ {m : ℕ} (g : (Fin (m + 1) → Fin 3) → ℕ) :
    ∑ p, g p = ∑ c : Fin 3, ∑ q : Fin m → Fin 3, g (Fin.cons c q) := by
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_pi_zero (g : (Fin 0 → Fin 3) → ℕ) : ∑ p, g p = g ![] := by
  rw [Fintype.sum_unique]
  exact congrArg g (Subsingleton.elim _ _)

theorem row_eta (r : Fin 3 → Fin 3) : ![r 0, r 1, r 2] = r := by
  funext j
  fin_cases j <;> rfl

/-- The position of a row of deficits in the tables. -/
def code (r : Fin 3 → Fin 3) : ℕ := (r 0 : ℕ) * 9 + (r 1 : ℕ) * 3 + (r 2 : ℕ)

/-- The table of Cnt 0: the base 2^11 digit at position `code r` is Cnt 0 r. -/
def t0 (r : Fin 3 → Fin 3) : ℕ :=
  36046389205010433 / 2048 ^ code r % 2048

/-- The table of Cnt 1: the base 2^11 digit at position `code r` is Cnt 1 r. -/
def t1 (r : Fin 3 → Fin 3) : ℕ :=
  22858263828497784210368612578415369912580052994 / 2048 ^ code r % 2048

/-- The table of Cnt 2: the base 2^11 digit at position `code r` is Cnt 2 r. -/
def t2 (r : Fin 3 → Fin 3) : ℕ :=
  124512934311135244223164809790789382649519349485240130279854214483106940595464363311109 / 2048 ^ code r % 2048

/-- The table of Cnt 3: the base 2^11 digit at position `code r` is Cnt 3 r. -/
def t3 (r : Fin 3 → Fin 3) : ℕ :=
  2364106625033117805814637266107095504599105271984346665629804787145209359772614576308229 / 2048 ^ code r % 2048

/-- The table of Cnt 4: the base 2^11 digit at position `code r` is Cnt 4 r. -/
def t4 (r : Fin 3 → Fin 3) : ℕ :=
  12685870699845850031575718046914347529185267915639404402218900299788666326601081773096965 / 2048 ^ code r % 2048

/-- The table of Cnt 5: the base 2^11 digit at position `code r` is Cnt 5 r. -/
def t5 (r : Fin 3 → Fin 3) : ℕ :=
  32705559301455185887433685132953782405661990650270183387617121600124342166691775118311429 / 2048 ^ code r % 2048

/-- The table of Cnt 6: the base 2^11 digit at position `code r` is Cnt 6 r. -/
def t6 (r : Fin 3 → Fin 3) : ℕ :=
  62671712631260254586399297181929634084147836400847916721824622438323207947033135974187013 / 2048 ^ code r % 2048

/-- The table of Cnt 7: the base 2^11 digit at position `code r` is Cnt 7 r. -/
def t7 (r : Fin 3 → Fin 3) : ℕ :=
  102584330689261056128472554193841902564642805167372604404841402814385263667625164340723717 / 2048 ^ code r % 2048

lemma Cnt0 (r : Fin 3 → Fin 3) : Cnt 0 r = t0 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 0 ![c0, c1, c2] = t0 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

lemma Cnt1 (r : Fin 3 → Fin 3) : Cnt 1 r = t1 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 1 ![c0, c1, c2] = t1 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_succ]
    simp only [Cnt0, sum_pi_succ, sum_pi_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

lemma Cnt2 (r : Fin 3 → Fin 3) : Cnt 2 r = t2 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 2 ![c0, c1, c2] = t2 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_succ]
    simp only [Cnt1, sum_pi_succ, sum_pi_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

lemma Cnt3 (r : Fin 3 → Fin 3) : Cnt 3 r = t3 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 3 ![c0, c1, c2] = t3 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_succ]
    simp only [Cnt2, sum_pi_succ, sum_pi_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

lemma Cnt4 (r : Fin 3 → Fin 3) : Cnt 4 r = t4 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 4 ![c0, c1, c2] = t4 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_succ]
    simp only [Cnt3, sum_pi_succ, sum_pi_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

lemma Cnt5 (r : Fin 3 → Fin 3) : Cnt 5 r = t5 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 5 ![c0, c1, c2] = t5 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_succ]
    simp only [Cnt4, sum_pi_succ, sum_pi_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

lemma Cnt6 (r : Fin 3 → Fin 3) : Cnt 6 r = t6 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 6 ![c0, c1, c2] = t6 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_succ]
    simp only [Cnt5, sum_pi_succ, sum_pi_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

lemma Cnt7 (r : Fin 3 → Fin 3) : Cnt 7 r = t7 r := by
  have h : ∀ c0 c1 c2 : Fin 3, Cnt 7 ![c0, c1, c2] = t7 ![c0, c1, c2] := by
    intro c0 c1 c2
    rw [Cnt_succ]
    simp only [Cnt6, sum_pi_succ, sum_pi_zero]
    revert c0 c1 c2
    decide +kernel
  rw [← row_eta r]
  exact h _ _ _

/-- The difference equation of order 3 on every deficit row, from m = 4 on. -/
theorem Cnt_rec (m : ℕ) : ∀ r : Fin 3 → Fin 3, (Cnt (m + 7) r : ℤ) = 3 * Cnt (m + 6) r - 3 * Cnt (m + 5) r + Cnt (m + 4) r := by
  induction m with
  | zero =>
    intro r
    simp only [Nat.zero_add, Cnt4, Cnt5, Cnt6, Cnt7]
    have h : ∀ c0 c1 c2 : Fin 3, (t7 ![c0, c1, c2] : ℤ) = 3 * t6 ![c0, c1, c2] - 3 * t5 ![c0, c1, c2] + t4 ![c0, c1, c2] := by
      decide +kernel
    rw [← row_eta r]
    exact h _ _ _
  | succ m ih =>
    intro r
    rw [show m + 1 + 7 = m + 7 + 1 by omega, show m + 1 + 6 = m + 6 + 1 by omega, show m + 1 + 5 = m + 5 + 1 by omega, show m + 1 + 4 = m + 4 + 1 by omega,
      Cnt_hom (m + 7) (by omega), Cnt_hom (m + 6) (by omega), Cnt_hom (m + 5) (by omega), Cnt_hom (m + 4) (by omega)]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs
    · exact ih p
    · simp

/-- The recurrence of a, for n >= 8. -/
theorem a_rec (m : ℕ) : (a (m + 7 + 1) : ℤ) = 3 * a (m + 6 + 1) - 3 * a (m + 5 + 1) + a (m + 4 + 1) := by
  rw [a_succ, a_succ, a_succ, a_succ]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun r _ => Cnt_rec m r)

lemma v1 : a 1 = 4 := by
  rw [a_succ]
  simp only [Cnt0, sum_pi_succ, sum_pi_zero]
  decide +kernel

lemma v2 : a 2 = 13 := by
  rw [a_succ]
  simp only [Cnt1, sum_pi_succ, sum_pi_zero]
  decide +kernel

lemma v3 : a 3 = 44 := by
  rw [a_succ]
  simp only [Cnt2, sum_pi_succ, sum_pi_zero]
  decide +kernel

lemma v4 : a 4 = 127 := by
  rw [a_succ]
  simp only [Cnt3, sum_pi_succ, sum_pi_zero]
  decide +kernel

lemma v5 : a 5 = 288 := by
  rw [a_succ]
  simp only [Cnt4, sum_pi_succ, sum_pi_zero]
  decide +kernel

lemma v6 : a 6 = 529 := by
  rw [a_succ]
  simp only [Cnt5, sum_pi_succ, sum_pi_zero]
  decide +kernel

lemma v7 : a 7 = 850 := by
  rw [a_succ]
  simp only [Cnt6, sum_pi_succ, sum_pi_zero]
  decide +kernel

/-- Barker's recurrence, for n > 6. -/
theorem recurrence (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n
    · show (a 7 : ℤ) = 3 * a 6 - 3 * a 5 + a 4
      rw [v7, v6, v5, v4]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 + 3 + 1 := ⟨n - 8, by omega⟩
    rw [show m + 4 + 3 + 1 - 1 = m + 6 + 1 by omega, show m + 4 + 3 + 1 - 2 = m + 5 + 1 by omega, show m + 4 + 3 + 1 - 3 = m + 4 + 1 by omega]
    rw [show m + 4 + 3 + 1 = m + 7 + 1 by omega]
    exact a_rec m

/-- Barker's g.f., as A(x) (1 - x)^3 = its numerator in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 3 =
    X * (4 + X + 17 * X ^ 2 + 30 * X ^ 3 + 26 * X ^ 4 + 2 * X ^ 5) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 3 = A - C 3 * (A * X ^ 1) + C 3 * (A * X ^ 2) - A * X ^ 3 := by
    simp only [map_ofNat]; ring
  have e2 : (X * (4 + X + 17 * X ^ 2 + 30 * X ^ 3 + 26 * X ^ 4 + 2 * X ^ 5) : ℤ⟦X⟧) =
      X ^ 1 * C 4 + X ^ 2 + X ^ 3 * C 17 + X ^ 4 * C 30 + X ^ 5 * C 26 + X ^ 6 * C 2 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> simp [v1, v2, v3, v4, v5, v6]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 7 := ⟨n - 7, by omega⟩
    have h := recurrence (q + 7) (by omega)
    simp only [show q + 7 - 1 = q + 6 by omega, show q + 7 - 2 = q + 5 by omega, show q + 7 - 3 = q + 4 by omega] at h ⊢
    simp only [ show ¬ q + 7 = 0 by omega, show 1 ≤ q + 7 by omega, show ¬ q + 6 = 0 by omega,
      show 2 ≤ q + 7 by omega, show ¬ q + 5 = 0 by omega, show 3 ≤ q + 7 by omega,
      show ¬ q + 4 = 0 by omega, show ¬ q + 7 = 1 by omega, show ¬ q + 7 = 2 by omega,
      show ¬ q + 7 = 3 by omega, show ¬ q + 7 = 4 by omega, show ¬ q + 7 = 5 by omega,
      show ¬ q + 7 = 6 by omega, if_true, if_false]
    rw [h]
    ring

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 3 =
      X * (4 + X + 17 * X ^ 2 + 30 * X ^ 3 + 26 * X ^ 4 + 2 * X ^ 5) ∧
    ∀ n : ℕ, 6 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) :=
  ⟨gf, recurrence⟩

end OMA.S_oeis_a252831

theorem OMA.solution : type_of% @OMA.S_oeis_a252831.main :=
  OMA.S_oeis_a252831.conjecture
