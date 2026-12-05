import OMAStatements.S_oeis_a183901

/-!
Proof of Barker's conjectures for A183901 (nondecreasing arrangements of n+3 numbers in 0..6 with
each number being the sum mod 7 of three others).

* Whether the condition holds at a position `i` depends only on the value `f i` and on the
  counts `cnt f w = #{k | f k = w}`: three other positions exist iff some values `x, y, z` with
  `x + y + z ≡ f i (mod 7)` fit into the counts together with `f i` (`E_iff`). In explicit form
  this is membership of a threshold vector in the table `tab` (`Qg_iff`), so
  `Good f ↔ Monotone f ∧ P' (cnt f)` (`good_iff`).
* A nondecreasing arrangement is determined by its counts, so the good arrangements of length `N`
  are in bijection with the count vectors `c : Fin 7 → ℕ` of sum `N` that satisfy `P'`
  (`card_good`). There are `C(N + 6, 6)` count vectors in all (`card_anti`).
* `P'` only sees each count capped at 4. The bad vectors are sorted by their capped pattern
  (`bad_card`); a bad pattern has at most three entries equal to 4 (`bad_facts`, a finite check),
  and then the number of vectors of sum `N` with that pattern is explicit (`fibK`). Summing up
  gives twice the number of bad vectors as `0 N^2 + 462 N + 3394 - 0 N - 4524` for `N ≥ 7`
  (`bd_eq`), hence the closed form `a_closedZ` for `n ≥ 4`; the earlier values are computed
  directly.
* The recurrence and the generating function follow by comparing coefficients.

Controls proved from the definition: `a(1) = 1`, `a(2) = 1`, `a(3) = 136`, `a(4) = 664`, `a(5) = 1720`, `a(6) = 3491`, `a(7) = 6263`, `a(8) = 10400`, `a(9) = 16357`, `a(10) = 24694`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a183901 Finset

/-- Indicator of `v = w`. -/
def ind (v w : Fin 7) : ℕ := if v = w then 1 else 0

/-- The number of positions holding `w`. -/
def cnt {N : ℕ} (f : Fin N → Fin 7) (w : Fin 7) : ℕ := #{k | f k = w}

/-- The existential of the definition, at the position `i`. -/
def E {N : ℕ} (x : Fin N → Fin 7) (i : Fin N) : Prop :=
  ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
    ((x j₁ : ℕ) + (x j₂ : ℕ) + (x j₃ : ℕ)) % 7 = (x i : ℕ)

theorem good_iff_E {N : ℕ} (x : Fin N → Fin 7) : Good x ↔ Monotone x ∧ ∀ i, E x i := Iff.rfl

theorem finC : ∀ v : Fin 7, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by decide

/-- Four distinct positions: the values there are counted with multiplicity. -/
theorem cnt_ge {N : ℕ} (f : Fin N → Fin 7) (i j₁ j₂ j₃ : Fin N) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i)
    (h3 : j₃ ≠ i) (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (w : Fin 7) :
    ind (f i) w + ind (f j₁) w + ind (f j₂) w + ind (f j₃) w ≤ #{k | f k = w} := by
  have hsub : ({i, j₁, j₂, j₃} : Finset (Fin N)).filter (fun k => f k = w) ⊆
      univ.filter (fun k => f k = w) := filter_subset_filter _ (subset_univ _)
  refine le_trans (le_of_eq ?_) (card_le_card hsub)
  rw [card_filter, sum_insert, sum_insert, sum_insert, sum_singleton]
  · simp only [ind, add_assoc]
  · simpa using h23
  · simp [h12, h13]
  · simp [h1.symm, h2.symm, h3.symm]

/-- Erasing a position from a set of positions holding `w` loses at most one element, and only
when that position holds `w`. -/
theorem card_erase_ge {N : ℕ} (f : Fin N → Fin 7) (w : Fin 7) (s : Finset (Fin N))
    (hs : ∀ k ∈ s, f k = w) (a : Fin N) : #s ≤ #(s.erase a) + ind (f a) w := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h, ind, if_pos (hs a h)]
    have := card_pos.2 ⟨a, h⟩
    omega
  · rw [erase_eq_of_notMem h]
    omega

/-- Picking three other positions holding `x, y, z`, when the counts allow it. -/
theorem pick {N : ℕ} (f : Fin N → Fin 7) (i : Fin N) (x y z : Fin 7)
    (hs : ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (f i : ℕ))
    (hx : 1 + ind (f i) x ≤ #{k | f k = x})
    (hy : 1 + ind (f i) y + ind x y ≤ #{k | f k = y})
    (hz : 1 + ind (f i) z + ind x z + ind y z ≤ #{k | f k = z}) : E f i := by
  have hX := card_erase_ge f x (univ.filter (fun k => f k = x)) (by simp) i
  obtain ⟨j₁, hj₁⟩ := card_pos.1 (show 0 < #((univ.filter (fun k => f k = x)).erase i) by omega)
  rw [mem_erase, mem_filter] at hj₁
  obtain ⟨h1, -, hf1⟩ := hj₁
  have hY1 := card_erase_ge f y (univ.filter (fun k => f k = y)) (by simp) i
  have hY2 := card_erase_ge f y ((univ.filter (fun k => f k = y)).erase i)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2) j₁
  rw [hf1] at hY2
  obtain ⟨j₂, hj₂⟩ := card_pos.1
    (show 0 < #(((univ.filter (fun k => f k = y)).erase i).erase j₁) by omega)
  rw [mem_erase, mem_erase, mem_filter] at hj₂
  obtain ⟨h12, h2, -, hf2⟩ := hj₂
  have hZ1 := card_erase_ge f z (univ.filter (fun k => f k = z)) (by simp) i
  have hZ2 := card_erase_ge f z ((univ.filter (fun k => f k = z)).erase i)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2) j₁
  have hZ3 := card_erase_ge f z (((univ.filter (fun k => f k = z)).erase i).erase j₁)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2.2) j₂
  rw [hf1] at hZ2
  rw [hf2] at hZ3
  obtain ⟨j₃, hj₃⟩ := card_pos.1
    (show 0 < #((((univ.filter (fun k => f k = z)).erase i).erase j₁).erase j₂) by omega)
  rw [mem_erase, mem_erase, mem_erase, mem_filter] at hj₃
  obtain ⟨h23, h13, h3, -, hf3⟩ := hj₃
  refine ⟨j₁, j₂, j₃, h1, h2, h3, fun h => h12 h.symm, fun h => h13 h.symm,
    fun h => h23 h.symm, ?_⟩
  rw [hf1, hf2, hf3]
  exact hs

/-- The condition at a position holding `v`, in terms of the count function: three values with the
right sum that fit into the counts together with `v`. -/
def Qg (v : Fin 7) (c : Fin 7 → ℕ) : Prop :=
  ∃ x y z : Fin 7, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (v : ℕ) ∧
    ∀ w : Fin 7, ind v w + ind x w + ind y w + ind z w ≤ c w

/-- The existential at `i` holds iff the counts satisfy the condition for `f i`. -/
theorem E_iff {N : ℕ} (f : Fin N → Fin 7) (i : Fin N) : E f i ↔ Qg (f i) (cnt f) := by
  constructor
  · rintro ⟨j₁, j₂, j₃, h1, h2, h3, h12, h13, h23, hs⟩
    exact ⟨f j₁, f j₂, f j₃, hs, fun w => cnt_ge f i j₁ j₂ j₃ h1 h2 h3 h12 h13 h23 w⟩
  · rintro ⟨x, y, z, hs, hw⟩
    have hx := hw x
    have hy := hw y
    have hz := hw z
    have e1 : ind x x = 1 := if_pos rfl
    have e2 : ind y y = 1 := if_pos rfl
    have e3 : ind z z = 1 := if_pos rfl
    unfold cnt at hx hy hz
    exact pick f i x y z hs (by omega) (by omega) (by omega)

theorem all_iff {N : ℕ} (f : Fin N → Fin 7) :
    (∀ i, Qg (f i) (cnt f)) ↔ ∀ v : Fin 7, 1 ≤ cnt f v → Qg v (cnt f) := by
  constructor
  · intro h v hv
    unfold cnt at hv
    obtain ⟨k, hk⟩ := card_pos.1 (show 0 < #{k | f k = v} by omega)
    rw [mem_filter] at hk
    have := h k
    rw [hk.2] at this
    exact this
  · intro h i
    have h1 : 0 < #{k | f k = f i} := card_pos.2 ⟨i, by rw [mem_filter]; exact ⟨mem_univ _, rfl⟩⟩
    have h2 : 1 ≤ cnt f (f i) := by
      unfold cnt
      omega
    exact h (f i) h2

/-- For the value `v`: the count vectors of the multisets `{v, x, y, z}` with `x + y + z ≡ v`
modulo 7. -/
def tab : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0 => [(4, 0, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 0, 1), (2, 0, 1, 0, 0, 1, 0),
      (2, 0, 0, 1, 1, 0, 0), (1, 2, 0, 0, 0, 1, 0), (1, 1, 1, 0, 1, 0, 0),
      (1, 1, 0, 2, 0, 0, 0), (1, 0, 2, 1, 0, 0, 0), (1, 0, 1, 0, 0, 0, 2),
      (1, 0, 0, 1, 0, 1, 1), (1, 0, 0, 0, 2, 0, 1), (1, 0, 0, 0, 1, 2, 0)]
  | 1 => [(2, 2, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 1), (1, 1, 0, 1, 0, 1, 0),
      (1, 1, 0, 0, 2, 0, 0), (0, 3, 0, 0, 0, 0, 1), (0, 2, 1, 0, 0, 1, 0),
      (0, 2, 0, 1, 1, 0, 0), (0, 1, 2, 0, 1, 0, 0), (0, 1, 1, 2, 0, 0, 0),
      (0, 1, 0, 1, 0, 0, 2), (0, 1, 0, 0, 1, 1, 1), (0, 1, 0, 0, 0, 3, 0)]
  | 2 => [(2, 0, 2, 0, 0, 0, 0), (1, 2, 1, 0, 0, 0, 0), (1, 0, 1, 1, 0, 0, 1),
      (1, 0, 1, 0, 1, 1, 0), (0, 1, 2, 0, 0, 0, 1), (0, 1, 1, 1, 0, 1, 0),
      (0, 1, 1, 0, 2, 0, 0), (0, 0, 3, 0, 0, 1, 0), (0, 0, 2, 1, 1, 0, 0),
      (0, 0, 1, 3, 0, 0, 0), (0, 0, 1, 0, 1, 0, 2), (0, 0, 1, 0, 0, 2, 1)]
  | 3 => [(2, 0, 0, 2, 0, 0, 0), (1, 1, 1, 1, 0, 0, 0), (1, 0, 0, 1, 1, 0, 1),
      (1, 0, 0, 1, 0, 2, 0), (0, 3, 0, 1, 0, 0, 0), (0, 1, 0, 2, 0, 0, 1),
      (0, 1, 0, 1, 1, 1, 0), (0, 0, 2, 1, 0, 0, 1), (0, 0, 1, 2, 0, 1, 0),
      (0, 0, 1, 1, 2, 0, 0), (0, 0, 0, 3, 1, 0, 0), (0, 0, 0, 1, 0, 1, 2)]
  | 4 => [(2, 0, 0, 0, 2, 0, 0), (1, 1, 0, 1, 1, 0, 0), (1, 0, 2, 0, 1, 0, 0),
      (1, 0, 0, 0, 1, 1, 1), (0, 2, 1, 0, 1, 0, 0), (0, 1, 0, 0, 2, 0, 1),
      (0, 1, 0, 0, 1, 2, 0), (0, 0, 1, 1, 1, 0, 1), (0, 0, 1, 0, 2, 1, 0),
      (0, 0, 0, 2, 1, 1, 0), (0, 0, 0, 1, 3, 0, 0), (0, 0, 0, 0, 1, 0, 3)]
  | 5 => [(2, 0, 0, 0, 0, 2, 0), (1, 1, 0, 0, 1, 1, 0), (1, 0, 1, 1, 0, 1, 0),
      (1, 0, 0, 0, 0, 1, 2), (0, 2, 0, 1, 0, 1, 0), (0, 1, 2, 0, 0, 1, 0),
      (0, 1, 0, 0, 0, 2, 1), (0, 0, 1, 0, 1, 1, 1), (0, 0, 1, 0, 0, 3, 0),
      (0, 0, 0, 2, 0, 1, 1), (0, 0, 0, 1, 1, 2, 0), (0, 0, 0, 0, 3, 1, 0)]
  | _ => [(2, 0, 0, 0, 0, 0, 2), (1, 1, 0, 0, 0, 1, 1), (1, 0, 1, 0, 1, 0, 1),
      (1, 0, 0, 2, 0, 0, 1), (0, 2, 0, 0, 1, 0, 1), (0, 1, 1, 1, 0, 0, 1),
      (0, 1, 0, 0, 0, 0, 3), (0, 0, 3, 0, 0, 0, 1), (0, 0, 1, 0, 0, 1, 2),
      (0, 0, 0, 1, 1, 0, 2), (0, 0, 0, 1, 0, 2, 1), (0, 0, 0, 0, 2, 1, 1)]

/-- The condition at a position holding `v`, in terms of the counts. -/
def Qe (v y0 y1 y2 y3 y4 y5 y6 : ℕ) : Prop :=
  ∃ t ∈ tab v, t.1 ≤ y0 ∧ t.2.1 ≤ y1 ∧ t.2.2.1 ≤ y2 ∧ t.2.2.2.1 ≤ y3 ∧ t.2.2.2.2.1 ≤ y4 ∧ t.2.2.2.2.2.1 ≤ y5 ∧ t.2.2.2.2.2.2 ≤ y6

instance (v y0 y1 y2 y3 y4 y5 y6 : ℕ) : Decidable (Qe v y0 y1 y2 y3 y4 y5 y6) :=
  inferInstanceAs (Decidable (∃ t ∈ tab v, t.1 ≤ y0 ∧ t.2.1 ≤ y1 ∧ t.2.2.1 ≤ y2 ∧ t.2.2.2.1 ≤ y3 ∧ t.2.2.2.2.1 ≤ y4 ∧ t.2.2.2.2.2.1 ≤ y5 ∧ t.2.2.2.2.2.2 ≤ y6))

/-- The whole arrangement is good when the condition holds for every value that occurs. -/
def P (y0 y1 y2 y3 y4 y5 y6 : ℕ) : Prop :=
  (1 ≤ y0 → Qe 0 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y1 → Qe 1 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y2 → Qe 2 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y3 → Qe 3 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y4 → Qe 4 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y5 → Qe 5 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y6 → Qe 6 y0 y1 y2 y3 y4 y5 y6)

instance (y0 y1 y2 y3 y4 y5 y6 : ℕ) : Decidable (P y0 y1 y2 y3 y4 y5 y6) := inferInstanceAs (Decidable (_ ∧ _))

/-- The count vector of the multiset `{v, x, y, z}`. -/
def needT (v x y z : Fin 7) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (ind v 0 + ind x 0 + ind y 0 + ind z 0,
    ind v 1 + ind x 1 + ind y 1 + ind z 1,
    ind v 2 + ind x 2 + ind y 2 + ind z 2,
    ind v 3 + ind x 3 + ind y 3 + ind z 3,
    ind v 4 + ind x 4 + ind y 4 + ind z 4,
    ind v 5 + ind x 5 + ind y 5 + ind z 5,
    ind v 6 + ind x 6 + ind y 6 + ind z 6)

theorem key_fin : ∀ v x y z : Fin 7, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (v : ℕ) →
    needT v x y z ∈ tab (v : ℕ) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem tab_sound : ∀ v : Fin 7, ∀ t ∈ tab (v : ℕ), ∃ x y z : Fin 7,
    ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (v : ℕ) ∧ needT v x y z = t := by
  decide +kernel

theorem Qg_iff (v : Fin 7) (c : Fin 7 → ℕ) :
    Qg v c ↔ Qe (v : ℕ) (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  constructor
  · rintro ⟨x, y, z, hs, hw⟩
    exact ⟨needT v x y z, key_fin v x y z hs, hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6⟩
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨x, y, z, hs, rfl⟩ := tab_sound v t ht
    refine ⟨x, y, z, hs, fun w => ?_⟩
    rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5, h6]

/-- `P` for a count function. -/
def P' (c : Fin 7 → ℕ) : Prop := P (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)

instance (c : Fin 7 → ℕ) : Decidable (P' c) := inferInstanceAs (Decidable (P _ _ _ _ _ _ _))

theorem P'_iff (c : Fin 7 → ℕ) : (∀ v : Fin 7, 1 ≤ c v → Qg v c) ↔ P' c := by
  unfold P' P
  constructor
  · intro h
    exact ⟨fun h0 => (Qg_iff 0 c).1 (h 0 h0), fun h1 => (Qg_iff 1 c).1 (h 1 h1), fun h2 => (Qg_iff 2 c).1 (h 2 h2), fun h3 => (Qg_iff 3 c).1 (h 3 h3), fun h4 => (Qg_iff 4 c).1 (h 4 h4), fun h5 => (Qg_iff 5 c).1 (h 5 h5), fun h6 => (Qg_iff 6 c).1 (h 6 h6)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ v hv
    rw [Qg_iff]
    rcases finC v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0 hv, h1 hv, h2 hv, h3 hv, h4 hv, h5 hv, h6 hv]

/-- Whether an arrangement is good depends only on monotonicity and on the counts. -/
theorem good_iff {N : ℕ} (f : Fin N → Fin 7) : Good f ↔ Monotone f ∧ P' (cnt f) := by
  rw [good_iff_E]
  exact and_congr Iff.rfl
    ((forall_congr' fun i => E_iff f i).trans ((all_iff f).trans (P'_iff (cnt f))))

theorem fin_le0 : ∀ v : Fin 7, v ≤ 0 ↔ v = 0 := by decide
theorem fin_le1 : ∀ v : Fin 7, v ≤ 1 ↔ v ≤ 0 ∨ v = 1 := by decide
theorem fin_le2 : ∀ v : Fin 7, v ≤ 2 ↔ v ≤ 1 ∨ v = 2 := by decide
theorem fin_le3 : ∀ v : Fin 7, v ≤ 3 ↔ v ≤ 2 ∨ v = 3 := by decide
theorem fin_le4 : ∀ v : Fin 7, v ≤ 4 ↔ v ≤ 3 ∨ v = 4 := by decide
theorem fin_le5 : ∀ v : Fin 7, v ≤ 5 ↔ v ≤ 4 ∨ v = 5 := by decide
theorem fin_not_le : ∀ v : Fin 7, v = 6 ↔ ¬ v ≤ 5 := by decide
theorem fin_ite : ∀ v : Fin 7,
    (if v ≤ 0 then 0 else if v ≤ 1 then 1 else if v ≤ 2 then 2 else if v ≤ 3 then 3 else if v ≤ 4 then 4 else if v ≤ 5 then 5 else 6) = v := by
  decide

theorem card_le_step {N : ℕ} (f : Fin N → Fin 7) (u v : Fin 7)
    (h : ∀ x : Fin 7, x ≤ v ↔ x ≤ u ∨ x = v) (hn : ¬ v ≤ u) :
    #{k | f k ≤ v} = #{k | f k ≤ u} + #{k | f k = v} := by
  rw [filter_congr (fun k _ => h (f k)), filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  intro k _ h1 h2
  rw [h2] at h1
  exact hn h1

/-- The cumulative counts in terms of the counts. -/
theorem cum {N : ℕ} (f : Fin N → Fin 7) :
    #{k | f k ≤ 0} = cnt f 0 ∧
      #{k | f k ≤ 1} = cnt f 0 + cnt f 1 ∧
      #{k | f k ≤ 2} = cnt f 0 + cnt f 1 + cnt f 2 ∧
      #{k | f k ≤ 3} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 ∧
      #{k | f k ≤ 4} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 ∧
      #{k | f k ≤ 5} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 + cnt f 5 ∧
      cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 + cnt f 5 + cnt f 6 = N := by
  have h0 : #{k | f k ≤ 0} = #{k | f k = 0} := by rw [filter_congr (fun k _ => fin_le0 (f k))]
  have h1 := card_le_step f 0 1 fin_le1 (by decide)
  have h2 := card_le_step f 1 2 fin_le2 (by decide)
  have h3 := card_le_step f 2 3 fin_le3 (by decide)
  have h4 := card_le_step f 3 4 fin_le4 (by decide)
  have h5 := card_le_step f 4 5 fin_le5 (by decide)
  have hlast : #{k | f k ≤ 5} + #{k | f k = 6} = N := by
    rw [filter_congr (fun k _ => fin_not_le (f k)), card_filter_add_card_filter_not, card_univ,
      Fintype.card_fin]
  unfold cnt
  omega

/-- The arrangement with `c 0` zeros, then `c 1` ones, and so on. -/
def g (N : ℕ) (c : Fin 7 → ℕ) : Fin N → Fin 7 := fun k =>
  if (k : ℕ) < c 0 then 0
  else if (k : ℕ) < c 0 + c 1 then 1
  else if (k : ℕ) < c 0 + c 1 + c 2 then 2
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 then 3
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4 then 4
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4 + c 5 then 5
  else 6

theorem g_le (N : ℕ) (c : Fin 7 → ℕ) (k : Fin N) :
    (g N c k ≤ 0 ↔ (k : ℕ) < c 0) ∧
      (g N c k ≤ 1 ↔ (k : ℕ) < c 0 + c 1) ∧
      (g N c k ≤ 2 ↔ (k : ℕ) < c 0 + c 1 + c 2) ∧
      (g N c k ≤ 3 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3) ∧
      (g N c k ≤ 4 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4) ∧
      (g N c k ≤ 5 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4 + c 5) := by
  unfold g
  split_ifs
  all_goals
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    all_goals omega

theorem g_mono (N : ℕ) (c : Fin 7 → ℕ) : Monotone (g N c) := by
  intro k l hkl
  have hkl' : (k : ℕ) ≤ l := hkl
  unfold g
  split_ifs <;> first | decide | (exfalso; omega)

theorem card_g {N : ℕ} (c : Fin 7 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = N) :
    #{k | g N c k ≤ 0} = c 0 ∧
      #{k | g N c k ≤ 1} = c 0 + c 1 ∧
      #{k | g N c k ≤ 2} = c 0 + c 1 + c 2 ∧
      #{k | g N c k ≤ 3} = c 0 + c 1 + c 2 + c 3 ∧
      #{k | g N c k ≤ 4} = c 0 + c 1 + c 2 + c 3 + c 4 ∧
      #{k | g N c k ≤ 5} = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [filter_congr (fun k _ => (g_le N c k).1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.2.2), Fin.card_filter_val_lt]
    omega

theorem cnt_g {N : ℕ} (c : Fin 7 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = N) :
    cnt (g N c) = c := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := card_g c hc
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := cum (g N c)
  funext w
  rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem g_inv {N : ℕ} (f : Fin N → Fin 7) (hf : Monotone f) : g N (cnt f) = f := by
  obtain ⟨b0, b1, b2, b3, b4, b5, -⟩ := cum f
  funext k
  have h0 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (0 : Fin 7)) hf
  have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (1 : Fin 7)) hf
  have h2 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (2 : Fin 7)) hf
  have h3 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (3 : Fin 7)) hf
  have h4 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (4 : Fin 7)) hf
  have h5 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (5 : Fin 7)) hf
  unfold g
  rw [← b5, ← b4, ← b3, ← b2, ← b1, ← b0]
  simp only [h0, h1, h2, h3, h4, h5]
  exact fin_ite (f k)

/-- The count vectors of the good arrangements of length `N`. -/
def T (N : ℕ) : Finset (Fin 7 → ℕ) := (Finset.Nat.antidiagonalTuple 7 N).filter (fun c => P' c)

/-- The count vectors of sum `N` that fail the condition. -/
def Bd (N : ℕ) : Finset (Fin 7 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 7 N).filter (fun c => ¬ P' c)

theorem mem_T (N : ℕ) (c : Fin 7 → ℕ) :
    c ∈ T N ↔ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = N ∧ P' c := by
  rw [T, mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_seven]

theorem card_good (N : ℕ) [DecidablePred (fun f : Fin N → Fin 7 => Good f)] :
    #(univ.filter (fun f : Fin N → Fin 7 => Good f)) = #(T N) := by
  apply card_nbij' (cnt (N := N)) (g N)
  · intro f hf
    rw [mem_coe, mem_filter] at hf
    obtain ⟨-, hP⟩ := (good_iff f).1 hf.2
    obtain ⟨-, -, -, -, -, -, blast⟩ := cum f
    rw [mem_coe, mem_T]
    exact ⟨blast, hP⟩
  · intro c hc
    rw [mem_coe, mem_T] at hc
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, (good_iff _).2 ⟨g_mono N c, ?_⟩⟩
    rw [cnt_g c hc.1]
    exact hc.2
  · intro f hf
    rw [mem_coe, mem_filter] at hf
    exact g_inv f ((good_iff f).1 hf.2).1
  · intro c hc
    rw [mem_coe, mem_T] at hc
    exact cnt_g c hc.1

theorem a_eq (n : ℕ) : a n = #(T (n + 3)) := by
  classical
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_good]

/-- Stars and bars: the number of count vectors of sum `N`. -/
theorem card_anti (N : ℕ) : #(Finset.Nat.antidiagonalTuple 7 N) = (N + 6).choose 6 := by
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple N 7, ← Finset.map_sym_eq_piAntidiag,
    card_map, sym_univ, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have e : 7 + N - 1 = N + 6 := by omega
  rw [e]
  exact Nat.choose_symm_add

theorem T_add_Bd (N : ℕ) : #(T N) + #(Bd N) = (N + 6).choose 6 := by
  have h := card_filter_add_card_filter_not (s := Finset.Nat.antidiagonalTuple 7 N)
    (fun c : Fin 7 → ℕ => P' c)
  rw [card_anti] at h
  exact h

theorem choose2 (N : ℕ) : 2 * (N + 2).choose 2 = (N + 1) * (N + 2) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 3).choose 2 = (N + 2).choose 1 + (N + 2).choose 2 :=
      Nat.choose_succ_succ' (N + 2) 1
    have h1 : (N + 2).choose 1 = N + 2 := by simp
    show 2 * (N + 3).choose 2 = (N + 2) * (N + 3)
    rw [h, h1]
    linarith

theorem choose3 (N : ℕ) : 6 * (N + 3).choose 3 = (N + 1) * (N + 2) * (N + 3) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 4).choose 3 = (N + 3).choose 2 + (N + 3).choose 3 :=
      Nat.choose_succ_succ' (N + 3) 2
    have h1 : 2 * (N + 3).choose 2 = (N + 2) * (N + 3) := choose2 (N + 1)
    show 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4)
    rw [h]
    linarith

theorem choose4 (N : ℕ) : 24 * (N + 4).choose 4 = (N + 1) * (N + 2) * (N + 3) * (N + 4) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 5).choose 4 = (N + 4).choose 3 + (N + 4).choose 4 :=
      Nat.choose_succ_succ' (N + 4) 3
    have h1 : 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4) := choose3 (N + 1)
    show 24 * (N + 5).choose 4 = (N + 2) * (N + 3) * (N + 4) * (N + 5)
    rw [h]
    linarith

theorem choose5 (N : ℕ) : 120 * (N + 5).choose 5 = (N + 1) * (N + 2) * (N + 3) * (N + 4) * (N + 5) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 6).choose 5 = (N + 5).choose 4 + (N + 5).choose 5 :=
      Nat.choose_succ_succ' (N + 5) 4
    have h1 : 24 * (N + 5).choose 4 = (N + 2) * (N + 3) * (N + 4) * (N + 5) := choose4 (N + 1)
    show 120 * (N + 6).choose 5 = (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6)
    rw [h]
    linarith

theorem choose6 (N : ℕ) : 720 * (N + 6).choose 6 = (N + 1) * (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 7).choose 6 = (N + 6).choose 5 + (N + 6).choose 6 :=
      Nat.choose_succ_succ' (N + 6) 5
    have h1 : 120 * (N + 6).choose 5 = (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6) := choose5 (N + 1)
    show 720 * (N + 7).choose 6 = (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6) * (N + 7)
    rw [h]
    linarith

/-- The count vectors of sum `N` whose counts capped at 4 are `t`. -/
def Fib (t : Fin 7 → ℕ) (N : ℕ) : Finset (Fin 7 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 7 N).filter (fun c => ∀ w, min (c w) 4 = t w)

theorem mem_Fib (t : Fin 7 → ℕ) (N : ℕ) (c : Fin 7 → ℕ) :
    c ∈ Fib t N ↔ ∑ w, c w = N ∧ ∀ w, min (c w) 4 = t w := by
  rw [Fib, mem_filter, Finset.Nat.mem_antidiagonalTuple]

theorem sum1 (c : Fin 7 → ℕ) (i : Fin 7) : ∑ w, c w = c i + ∑ w ∈ univ.erase i, c w :=
  (add_sum_erase univ c (mem_univ i)).symm

theorem sum2 (c : Fin 7 → ℕ) (i j : Fin 7) (hij : i ≠ j) :
    ∑ w, c w = c i + c j + ∑ w ∈ (univ.erase i).erase j, c w := by
  have h1 := add_sum_erase univ c (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) c (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  omega

theorem sum3 (c : Fin 7 → ℕ) (i j l : Fin 7) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∑ w, c w = c i + c j + c l + ∑ w ∈ ((univ.erase i).erase j).erase l, c w := by
  have h1 := add_sum_erase univ c (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) c (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  have h3 := add_sum_erase ((univ.erase i).erase j) c
    (mem_erase.2 ⟨hjl.symm, mem_erase.2 ⟨hil.symm, mem_univ l⟩⟩)
  omega

theorem rest1_congr (c t : Fin 7 → ℕ) (i : Fin 7) (h : ∀ w, w ≠ i → c w = t w) :
    ∑ w ∈ univ.erase i, c w = ∑ w ∈ univ.erase i, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 hw).1)

theorem rest2_congr (c t : Fin 7 → ℕ) (i j : Fin 7) (h : ∀ w, w ≠ i → w ≠ j → c w = t w) :
    ∑ w ∈ (univ.erase i).erase j, c w = ∑ w ∈ (univ.erase i).erase j, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 (mem_erase.1 hw).2).1 (mem_erase.1 hw).1)

theorem rest3_congr (c t : Fin 7 → ℕ) (i j l : Fin 7)
    (h : ∀ w, w ≠ i → w ≠ j → w ≠ l → c w = t w) :
    ∑ w ∈ ((univ.erase i).erase j).erase l, c w = ∑ w ∈ ((univ.erase i).erase j).erase l, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 (mem_erase.1 (mem_erase.1 hw).2).2).1
    (mem_erase.1 (mem_erase.1 hw).2).1 (mem_erase.1 hw).1)

/-- No count reaches 4: the pattern is the vector itself. -/
theorem fib0 (t : Fin 7 → ℕ) (N : ℕ) (h : ∀ w, t w < 4) :
    #(Fib t N) = if ∑ w, t w = N then 1 else 0 := by
  split_ifs with hN
  · rw [card_eq_one]
    refine ⟨t, ?_⟩
    ext c
    rw [mem_Fib, mem_singleton]
    constructor
    · rintro ⟨-, hc⟩
      funext w
      have := hc w
      have := h w
      omega
    · intro hct
      rw [hct]
      exact ⟨hN, fun w => by have := h w; omega⟩
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    apply hN
    rw [← hc]
    exact sum_congr rfl (fun w _ => by have := hcap w; have := h w; omega)

/-- The vector with pattern `t` and sum `N` when only the count at `i` is capped. -/
def cand1 (t : Fin 7 → ℕ) (i : Fin 7) (N : ℕ) : Fin 7 → ℕ :=
  fun w => if w = i then N + 4 - (∑ w, t w) else t w

/-- Exactly one count is capped: it is determined by the sum. -/
theorem fib1 (t : Fin 7 → ℕ) (N : ℕ) (i : Fin 7) (hi : t i = 4) (h : ∀ w, w ≠ i → t w < 4) :
    #(Fib t N) = if ∑ w, t w ≤ N then 1 else 0 := by
  have hst := sum1 t i
  have ci : cand1 t i N i = N + 4 - (∑ w, t w) := by simp [cand1]
  have cn : ∀ w, w ≠ i → cand1 t i N w = t w := fun w hw => by simp [cand1, hw]
  split_ifs with hN
  · rw [card_eq_one]
    refine ⟨cand1 t i N, ?_⟩
    ext c
    rw [mem_Fib, mem_singleton]
    constructor
    · rintro ⟨hs, hc⟩
      have hsc := sum1 c i
      have hr := rest1_congr c t i (fun w hw => by have := hc w; have := h w hw; omega)
      have hci := hc i
      funext w
      by_cases hw : w = i
      · rw [hw, ci]
        omega
      · rw [cn w hw]
        have := hc w
        have := h w hw
        omega
    · intro hcc
      rw [hcc]
      refine ⟨?_, fun w => ?_⟩
      · have e := sum1 (cand1 t i N) i
        have hr := rest1_congr (cand1 t i N) t i cn
        omega
      · by_cases hw : w = i
        · rw [hw, ci]
          omega
        · rw [cn w hw]
          have := h w hw
          omega
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    have hsc := sum1 c i
    have hr := rest1_congr c t i (fun w hw => by have := hcap w; have := h w hw; omega)
    have hci := hcap i
    omega

/-- The vectors with pattern `t` and sum `N` when the counts at `i` and `j` are capped. -/
def cand2 (t : Fin 7 → ℕ) (i j : Fin 7) (N u : ℕ) : Fin 7 → ℕ :=
  fun w => if w = i then 4 + u else if w = j then N + 4 - (∑ w, t w) - u else t w

/-- Exactly two counts are capped: one of them is free. -/
theorem fib2 (t : Fin 7 → ℕ) (N : ℕ) (i j : Fin 7) (hij : i ≠ j) (hi : t i = 4) (hj : t j = 4)
    (h : ∀ w, w ≠ i → w ≠ j → t w < 4) : #(Fib t N) = N + 1 - ∑ w, t w := by
  have hst := sum2 t i j hij
  have ci : ∀ u, cand2 t i j N u i = 4 + u := fun u => by simp [cand2]
  have cj : ∀ u, cand2 t i j N u j = N + 4 - (∑ w, t w) - u := fun u => by
    simp [cand2, hij.symm]
  have cn : ∀ u w, w ≠ i → w ≠ j → cand2 t i j N u w = t w := fun u w h1 h2 => by
    simp [cand2, h1, h2]
  rw [← card_range (N + 1 - ∑ w, t w)]
  apply card_nbij' (fun c => c i - 4) (cand2 t i j N)
  · intro c hc
    rw [mem_coe, mem_Fib] at hc
    obtain ⟨hs, hc⟩ := hc
    have hsc := sum2 c i j hij
    have hr := rest2_congr c t i j (fun w h1 h2 => by have := hc w; have := h w h1 h2; omega)
    have hci := hc i
    have hcj := hc j
    show c i - 4 ∈ range (N + 1 - ∑ w, t w)
    rw [mem_range]
    omega
  · intro u hu
    rw [mem_coe, mem_range] at hu
    rw [mem_coe, mem_Fib]
    refine ⟨?_, fun w => ?_⟩
    · have e := sum2 (cand2 t i j N u) i j hij
      have hr := rest2_congr (cand2 t i j N u) t i j (cn u)
      have e1 := ci u
      have e2 := cj u
      omega
    · by_cases h1 : w = i
      · rw [h1, ci]
        omega
      · by_cases h2 : w = j
        · rw [h2, cj]
          omega
        · rw [cn u w h1 h2]
          have := h w h1 h2
          omega
  · intro c hc
    rw [mem_coe, mem_Fib] at hc
    obtain ⟨hs, hc⟩ := hc
    have hsc := sum2 c i j hij
    have hr := rest2_congr c t i j (fun w h1 h2 => by have := hc w; have := h w h1 h2; omega)
    have hci := hc i
    have hcj := hc j
    show cand2 t i j N (c i - 4) = c
    funext w
    by_cases h1 : w = i
    · rw [h1, ci]
      omega
    · by_cases h2 : w = j
      · rw [h2, cj]
        omega
      · rw [cn _ w h1 h2]
        have := hc w
        have := h w h1 h2
        omega
  · intro u hu
    show cand2 t i j N u i - 4 = u
    rw [ci]
    omega

/-- Pairs `p ≤ q ≤ M`. -/
def V (M : ℕ) : Finset (ℕ × ℕ) := ((range (M + 1)) ×ˢ (range (M + 1))).filter (fun x => x.1 ≤ x.2)

theorem card_V (M : ℕ) : 2 * #(V M) = (M + 1) * (M + 2) := by
  induction M with
  | zero => decide
  | succ M ih =>
    have h : V (M + 1) = V M ∪ (range (M + 2)) ×ˢ {M + 1} := by
      ext ⟨p, q⟩
      simp only [V, mem_filter, mem_product, mem_range, mem_union, mem_singleton]
      omega
    have hd : Disjoint (V M) ((range (M + 2)) ×ˢ {M + 1}) := by
      rw [disjoint_left]
      rintro ⟨p, q⟩ h1 h2
      simp only [V, mem_filter, mem_product, mem_range, mem_singleton] at h1 h2
      omega
    rw [h, card_union_of_disjoint hd, card_product, card_range, card_singleton, mul_add, ih]
    ring

/-- The triangular numbers `(M + 1)(M + 2)/2`. -/
def tri : ℕ → ℕ
  | 0 => 1
  | (M + 1) => tri M + (M + 2)

theorem two_tri (M : ℕ) : 2 * tri M = (M + 1) * (M + 2) := by
  induction M with
  | zero => decide
  | succ M ih =>
    show 2 * (tri M + (M + 2)) = (M + 1 + 1) * (M + 1 + 2)
    linarith

theorem card_V_tri (M : ℕ) : #(V M) = tri M := by
  have h1 := card_V M
  have h2 := two_tri M
  omega

/-- The vectors with pattern `t` and sum `N` when the counts at `i`, `j` and `l` are capped. -/
def cand3 (t : Fin 7 → ℕ) (i j l : Fin 7) (N : ℕ) (x : ℕ × ℕ) : Fin 7 → ℕ :=
  fun w => if w = i then 4 + x.1 else if w = j then 4 + (x.2 - x.1)
    else if w = l then N + 4 - (∑ w, t w) - x.2 else t w

/-- Exactly three counts are capped: two of them are free. -/
theorem fib3 (t : Fin 7 → ℕ) (N : ℕ) (i j l : Fin 7) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : t i = 4) (hj : t j = 4) (hl : t l = 4) (h : ∀ w, w ≠ i → w ≠ j → w ≠ l → t w < 4) :
    #(Fib t N) = if ∑ w, t w ≤ N then tri (N - ∑ w, t w) else 0 := by
  have hst := sum3 t i j l hij hil hjl
  split_ifs with hN
  · rw [← card_V_tri]
    have ci : ∀ x, cand3 t i j l N x i = 4 + x.1 := fun x => by simp [cand3]
    have cj : ∀ x, cand3 t i j l N x j = 4 + (x.2 - x.1) := fun x => by simp [cand3, hij.symm]
    have cl : ∀ x, cand3 t i j l N x l = N + 4 - (∑ w, t w) - x.2 := fun x => by
      simp [cand3, hil.symm, hjl.symm]
    have cn : ∀ x w, w ≠ i → w ≠ j → w ≠ l → cand3 t i j l N x w = t w :=
      fun x w h1 h2 h3 => by simp [cand3, h1, h2, h3]
    apply card_nbij' (fun c => (c i - 4, c i - 4 + (c j - 4))) (cand3 t i j l N)
    · intro c hc
      rw [mem_coe, mem_Fib] at hc
      obtain ⟨hs, hc⟩ := hc
      have hsc := sum3 c i j l hij hil hjl
      have hr := rest3_congr c t i j l
        (fun w h1 h2 h3 => by have := hc w; have := h w h1 h2 h3; omega)
      have hci := hc i
      have hcj := hc j
      have hcl := hc l
      show (c i - 4, c i - 4 + (c j - 4)) ∈ V (N - ∑ w, t w)
      simp only [V, mem_filter, mem_product, mem_range]
      omega
    · intro x hx
      have hx' : x ∈ V (N - ∑ w, t w) := hx
      simp only [V, mem_filter, mem_product, mem_range] at hx'
      rw [mem_coe, mem_Fib]
      refine ⟨?_, fun w => ?_⟩
      · have e := sum3 (cand3 t i j l N x) i j l hij hil hjl
        have hr := rest3_congr (cand3 t i j l N x) t i j l (cn x)
        have e1 := ci x
        have e2 := cj x
        have e3 := cl x
        omega
      · by_cases h1 : w = i
        · rw [h1, ci]
          omega
        · by_cases h2 : w = j
          · rw [h2, cj]
            omega
          · by_cases h3 : w = l
            · rw [h3, cl]
              omega
            · rw [cn x w h1 h2 h3]
              have := h w h1 h2 h3
              omega
    · intro c hc
      rw [mem_coe, mem_Fib] at hc
      obtain ⟨hs, hc⟩ := hc
      have hsc := sum3 c i j l hij hil hjl
      have hr := rest3_congr c t i j l
        (fun w h1 h2 h3 => by have := hc w; have := h w h1 h2 h3; omega)
      have hci := hc i
      have hcj := hc j
      have hcl := hc l
      show cand3 t i j l N (c i - 4, c i - 4 + (c j - 4)) = c
      funext w
      by_cases h1 : w = i
      · rw [h1, ci]
        show 4 + (c i - 4) = c i
        omega
      · by_cases h2 : w = j
        · rw [h2, cj]
          show 4 + (c i - 4 + (c j - 4) - (c i - 4)) = c j
          omega
        · by_cases h3 : w = l
          · rw [h3, cl]
            show N + 4 - (∑ w, t w) - (c i - 4 + (c j - 4)) = c l
            omega
          · rw [cn _ w h1 h2 h3]
            have := hc w
            have := h w h1 h2 h3
            omega
    · intro x hx
      have hx' : x ∈ V (N - ∑ w, t w) := hx
      simp only [V, mem_filter, mem_product, mem_range] at hx'
      show (cand3 t i j l N x i - 4, cand3 t i j l N x i - 4 + (cand3 t i j l N x j - 4)) = x
      rw [ci, cj]
      refine Prod.ext ?_ ?_
      · show 4 + x.1 - 4 = x.1
        omega
      · show 4 + x.1 - 4 + (4 + (x.2 - x.1) - 4) = x.2
        omega
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    have hsc := sum3 c i j l hij hil hjl
    have hr := rest3_congr c t i j l
      (fun w h1 h2 h3 => by have := hcap w; have := h w h1 h2 h3; omega)
    have hci := hcap i
    have hcj := hcap j
    have hcl := hcap l
    omega

/-- The number of capped counts of a pattern. -/
def kf (t : Fin 7 → ℕ) : ℕ := #(univ.filter (fun w : Fin 7 => t w = 4))

/-- The number of vectors of sum `N` with pattern `t`, when at most three counts are capped. -/
def Fv (t : Fin 7 → ℕ) (N : ℕ) : ℕ :=
  if kf t = 0 then (if ∑ w, t w = N then 1 else 0)
  else if kf t = 1 then (if ∑ w, t w ≤ N then 1 else 0)
  else if kf t = 2 then N + 1 - ∑ w, t w
  else (if ∑ w, t w ≤ N then tri (N - ∑ w, t w) else 0)

theorem fibK (t : Fin 7 → ℕ) (N : ℕ) (h4 : ∀ w, t w ≤ 4) (hk : kf t ≤ 3) :
    #(Fib t N) = Fv t N := by
  have ne4 : ∀ w, t w ≠ 4 → t w < 4 := fun w hw => by have := h4 w; omega
  unfold Fv
  obtain h | h | h | h : kf t = 0 ∨ kf t = 1 ∨ kf t = 2 ∨ kf t = 3 := by omega
  · rw [if_pos h]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 0 := h
    have h0 := filter_eq_empty_iff.1 (card_eq_zero.1 h')
    exact fib0 t N (fun w => ne4 w (h0 (mem_univ w)))
  · rw [if_neg (show ¬ kf t = 0 by omega), if_pos h]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 1 := h
    obtain ⟨i, hi⟩ := card_eq_one.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hi]
      exact mem_singleton_self i
    refine fib1 t N i (mem_filter.1 hi').2 (fun w hw => ne4 w (fun hw4 => hw ?_))
    have hm : w ∈ univ.filter (fun w : Fin 7 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hi, mem_singleton] at hm
    exact hm
  · rw [if_neg (show ¬ kf t = 0 by omega), if_neg (show ¬ kf t = 1 by omega), if_pos h]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 2 := h
    obtain ⟨i, j, hij, hB⟩ := card_eq_two.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_self i _
    have hj' : j ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_singleton_self j)
    refine fib2 t N i j hij (mem_filter.1 hi').2 (mem_filter.1 hj').2
      (fun w h1 h2 => ne4 w (fun hw4 => ?_))
    have hm : w ∈ univ.filter (fun w : Fin 7 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hB, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm
    · exact h1 hm
    · exact h2 hm
  · rw [if_neg (show ¬ kf t = 0 by omega), if_neg (show ¬ kf t = 1 by omega),
      if_neg (show ¬ kf t = 2 by omega)]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 3 := h
    obtain ⟨i, j, l, hij, hil, hjl, hB⟩ := card_eq_three.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_self i _
    have hj' : j ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_insert_self j _)
    have hl' : l ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self l))
    refine fib3 t N i j l hij hil hjl (mem_filter.1 hi').2 (mem_filter.1 hj').2
      (mem_filter.1 hl').2 (fun w h1 h2 h3 => ne4 w (fun hw4 => ?_))
    have hm : w ∈ univ.filter (fun w : Fin 7 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hB, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact h1 hm
    · exact h2 hm
    · exact h3 hm

/-- The pattern of a count vector: every count capped at 4. -/
def capT (c : Fin 7 → ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (min (c 0) 4, min (c 1) 4, min (c 2) 4, min (c 3) 4, min (c 4) 4, min (c 5) 4, min (c 6) 4)

/-- All patterns of the last counts. -/
def R' : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5

/-- All patterns. -/
def R : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := range 5 ×ˢ R'

/-- A pattern as a function. -/
def vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 7 → ℕ := fun w =>
  if w = 0 then x.1 else if w = 1 then x.2.1 else if w = 2 then x.2.2.1 else if w = 3 then x.2.2.2.1 else if w = 4 then x.2.2.2.2.1 else if w = 5 then x.2.2.2.2.2.1
  else x.2.2.2.2.2.2

/-- `P` for a pattern. -/
def Pt (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Pt x) := inferInstanceAs (Decidable (P _ _ _ _ _ _ _))

/-- The number of capped counts of a pattern. -/
def kT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (if x.1 = 4 then 1 else 0) +
    (if x.2.1 = 4 then 1 else 0) +
    (if x.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.2.2 = 4 then 1 else 0)

/-- The sum of a pattern. -/
def sT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2.1 + x.2.2.2.2.2.2

/-- The number of vectors of sum `N` with the pattern `x`. -/
def FT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  if kT x = 0 then (if sT x = N then 1 else 0)
  else if kT x = 1 then (if sT x ≤ N then 1 else 0)
  else if kT x = 2 then N + 1 - sT x
  else (if sT x ≤ N then tri (N - sT x) else 0)

theorem kf_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : kf (vec x) = kT x := by
  unfold kf kT
  rw [card_filter, Fin.sum_univ_seven]
  rfl

theorem sum_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ∑ w, vec x w = sT x := by
  rw [Fin.sum_univ_seven]
  rfl

theorem Fv_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : Fv (vec x) N = FT x N := by
  unfold Fv FT
  rw [kf_vec, sum_vec]

theorem vec_le (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (w : Fin 7) : vec x w ≤ 4 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  simp only [R, R', mem_product, mem_range] at hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hx
  rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show x0 ≤ 4
    omega
  · show x1 ≤ 4
    omega
  · show x2 ≤ 4
    omega
  · show x3 ≤ 4
    omega
  · show x4 ≤ 4
    omega
  · show x5 ≤ 4
    omega
  · show x6 ≤ 4
    omega

theorem capT_eq_iff (c : Fin 7 → ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    capT c = x ↔ ∀ w, min (c w) 4 = vec x w := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  constructor
  · intro h
    simp only [capT, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    intro w
    rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5, h6]
  · intro h
    simp only [capT, Prod.mk.injEq]
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

theorem tab_le : ∀ v < 7, ∀ t ∈ tab v,
    t.1 ≤ 4 ∧ t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 4 ∧ t.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.2.2 ≤ 4 := by
  decide +kernel

theorem Qe_cap (v : ℕ) (hv : v < 7) (y0 y1 y2 y3 y4 y5 y6 : ℕ) :
    Qe v (min y0 4) (min y1 4) (min y2 4) (min y3 4) (min y4 4) (min y5 4) (min y6 4) ↔ Qe v y0 y1 y2 y3 y4 y5 y6 := by
  constructor
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := tab_le v hv t ht
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The condition only sees the counts capped at 4. -/
theorem P_cap (y0 y1 y2 y3 y4 y5 y6 : ℕ) :
    P (min y0 4) (min y1 4) (min y2 4) (min y3 4) (min y4 4) (min y5 4) (min y6 4) ↔ P y0 y1 y2 y3 y4 y5 y6 := by
  have e1 : ∀ x : ℕ, 1 ≤ min x 4 ↔ 1 ≤ x := fun x => by omega
  unfold P
  rw [Qe_cap 0 (by norm_num), Qe_cap 1 (by norm_num), Qe_cap 2 (by norm_num), Qe_cap 3 (by norm_num), Qe_cap 4 (by norm_num), Qe_cap 5 (by norm_num), Qe_cap 6 (by norm_num),
    e1 y0, e1 y1, e1 y2, e1 y3, e1 y4, e1 y5, e1 y6]

/-- Coefficient of `N * N` in twice the number of vectors with a bad pattern, for large `N`. -/
def q2 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 3 then 1 else 0

/-- Coefficient of `N`. -/
def q1 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then 2 else 0

/-- Constant term. -/
def q0 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if kT x = 1 then 2 else if kT x = 2 then 2 else if kT x = 3 then (sT x - 1) * (sT x - 2) else 0

/-- Coefficient of `N` in what is subtracted. -/
def r1 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 3 then 2 * sT x - 3 else 0

/-- Constant term of what is subtracted. -/
def r0 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then 2 * sT x else 0

/-- What a bad pattern satisfies: at most three capped counts, and a small sum. -/
def BF (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  ¬ Pt x → kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 11 ∧ (1 ≤ kT x ∨ sT x < 11)

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (BF x) :=
  inferInstanceAs (Decidable (¬ Pt x → kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 11 ∧
    (1 ≤ kT x ∨ sT x < 11)))

/-- A sum over `0..n-1` by structural recursion, cheap for the kernel. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | (n + 1), f => sumTo n f + f n

theorem sum_range_eq (n : ℕ) (f : ℕ → ℕ) : ∑ k ∈ range n, f k = sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sum_range_succ, ih]
    rfl

/-- The sum over all patterns of the last counts, as nested structural sums. -/
def nsum' (G : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x1 => sumTo 5 (fun x2 => sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => sumTo 5 (fun x6 => G (x1, x2, x3, x4, x5, x6)))))))

theorem sumR' (G : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ∑ y ∈ R', G y = nsum' G := by
  unfold R' nsum'
  simp only [sum_product, sum_range_eq]

/-- The sum over all patterns, cut by the first count. -/
theorem sumR (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ∑ x ∈ R, F x = nsum' (fun y => F (0, y)) + nsum' (fun y => F (1, y)) + nsum' (fun y => F (2, y)) + nsum' (fun y => F (3, y)) + nsum' (fun y => F (4, y)) := by
  unfold R
  rw [sum_product]
  simp only [sumR']
  simp only [sum_range_succ, sum_range_zero, zero_add]

/-- The sum over all patterns from the five sums cut by the first count. Stated with the five
values as variables, so that no closed term has to be evaluated when it is used. -/
theorem sumR5 (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (v0 v1 v2 v3 v4 : ℕ)
    (h0 : nsum' (fun y => F (0, y)) = v0) (h1 : nsum' (fun y => F (1, y)) = v1)
    (h2 : nsum' (fun y => F (2, y)) = v2) (h3 : nsum' (fun y => F (3, y)) = v3)
    (h4 : nsum' (fun y => F (4, y)) = v4) : ∑ x ∈ R, F x = v0 + v1 + v2 + v3 + v4 := by
  rw [sumR, h0, h1, h2, h3, h4]

/-- The sum over the patterns of all counts but the first two, as nested structural sums. -/
def nsum'' (H : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x2 => sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => sumTo 5 (fun x6 => H (x2, x3, x4, x5, x6))))))

theorem sumTo5 (f : ℕ → ℕ) : sumTo 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h : sumTo 5 f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 := rfl
  rw [h, zero_add]

theorem nsum'_cut (G : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : nsum' G = nsum'' (fun z => G (0, z)) + nsum'' (fun z => G (1, z)) + nsum'' (fun z => G (2, z)) + nsum'' (fun z => G (3, z)) + nsum'' (fun z => G (4, z)) := by
  have h : nsum' G = sumTo 5 (fun x1 => nsum'' (fun z => G (x1, z))) := rfl
  exact h.trans (sumTo5 _)

/-- The sum over the patterns of all counts but the first three, as nested structural sums. -/
def nsum''' (K : ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => sumTo 5 (fun x6 => K (x3, x4, x5, x6)))))

theorem nsum''_cut (H : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : nsum'' H = nsum''' (fun u => H (0, u)) + nsum''' (fun u => H (1, u)) + nsum''' (fun u => H (2, u)) + nsum''' (fun u => H (3, u)) + nsum''' (fun u => H (4, u)) := by
  have h : nsum'' H = sumTo 5 (fun x2 => nsum''' (fun u => H (x2, u))) := rfl
  exact h.trans (sumTo5 _)

/-- The sum over all patterns from the 125 sums cut by the first three counts. Stated with the
values as variables, so that no closed term has to be evaluated when it is used. -/
theorem sumR125 (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ)
    (v000 v001 v002 v003 v004 v010 v011 v012 v013 v014 v020 v021 v022 v023 v024 v030 v031 v032 v033 v034 v040 v041 v042 v043 v044
    v100 v101 v102 v103 v104 v110 v111 v112 v113 v114 v120 v121 v122 v123 v124 v130 v131 v132 v133 v134 v140 v141 v142 v143 v144
    v200 v201 v202 v203 v204 v210 v211 v212 v213 v214 v220 v221 v222 v223 v224 v230 v231 v232 v233 v234 v240 v241 v242 v243 v244
    v300 v301 v302 v303 v304 v310 v311 v312 v313 v314 v320 v321 v322 v323 v324 v330 v331 v332 v333 v334 v340 v341 v342 v343 v344
    v400 v401 v402 v403 v404 v410 v411 v412 v413 v414 v420 v421 v422 v423 v424 v430 v431 v432 v433 v434 v440 v441 v442 v443 v444 : ℕ)
    (h000 : nsum''' (fun u => F (0, 0, 0, u)) = v000) (h001 : nsum''' (fun u => F (0, 0, 1, u)) = v001) (h002 : nsum''' (fun u => F (0, 0, 2, u)) = v002) (h003 : nsum''' (fun u => F (0, 0, 3, u)) = v003) (h004 : nsum''' (fun u => F (0, 0, 4, u)) = v004)
    (h010 : nsum''' (fun u => F (0, 1, 0, u)) = v010) (h011 : nsum''' (fun u => F (0, 1, 1, u)) = v011) (h012 : nsum''' (fun u => F (0, 1, 2, u)) = v012) (h013 : nsum''' (fun u => F (0, 1, 3, u)) = v013) (h014 : nsum''' (fun u => F (0, 1, 4, u)) = v014)
    (h020 : nsum''' (fun u => F (0, 2, 0, u)) = v020) (h021 : nsum''' (fun u => F (0, 2, 1, u)) = v021) (h022 : nsum''' (fun u => F (0, 2, 2, u)) = v022) (h023 : nsum''' (fun u => F (0, 2, 3, u)) = v023) (h024 : nsum''' (fun u => F (0, 2, 4, u)) = v024)
    (h030 : nsum''' (fun u => F (0, 3, 0, u)) = v030) (h031 : nsum''' (fun u => F (0, 3, 1, u)) = v031) (h032 : nsum''' (fun u => F (0, 3, 2, u)) = v032) (h033 : nsum''' (fun u => F (0, 3, 3, u)) = v033) (h034 : nsum''' (fun u => F (0, 3, 4, u)) = v034)
    (h040 : nsum''' (fun u => F (0, 4, 0, u)) = v040) (h041 : nsum''' (fun u => F (0, 4, 1, u)) = v041) (h042 : nsum''' (fun u => F (0, 4, 2, u)) = v042) (h043 : nsum''' (fun u => F (0, 4, 3, u)) = v043) (h044 : nsum''' (fun u => F (0, 4, 4, u)) = v044)
    (h100 : nsum''' (fun u => F (1, 0, 0, u)) = v100) (h101 : nsum''' (fun u => F (1, 0, 1, u)) = v101) (h102 : nsum''' (fun u => F (1, 0, 2, u)) = v102) (h103 : nsum''' (fun u => F (1, 0, 3, u)) = v103) (h104 : nsum''' (fun u => F (1, 0, 4, u)) = v104)
    (h110 : nsum''' (fun u => F (1, 1, 0, u)) = v110) (h111 : nsum''' (fun u => F (1, 1, 1, u)) = v111) (h112 : nsum''' (fun u => F (1, 1, 2, u)) = v112) (h113 : nsum''' (fun u => F (1, 1, 3, u)) = v113) (h114 : nsum''' (fun u => F (1, 1, 4, u)) = v114)
    (h120 : nsum''' (fun u => F (1, 2, 0, u)) = v120) (h121 : nsum''' (fun u => F (1, 2, 1, u)) = v121) (h122 : nsum''' (fun u => F (1, 2, 2, u)) = v122) (h123 : nsum''' (fun u => F (1, 2, 3, u)) = v123) (h124 : nsum''' (fun u => F (1, 2, 4, u)) = v124)
    (h130 : nsum''' (fun u => F (1, 3, 0, u)) = v130) (h131 : nsum''' (fun u => F (1, 3, 1, u)) = v131) (h132 : nsum''' (fun u => F (1, 3, 2, u)) = v132) (h133 : nsum''' (fun u => F (1, 3, 3, u)) = v133) (h134 : nsum''' (fun u => F (1, 3, 4, u)) = v134)
    (h140 : nsum''' (fun u => F (1, 4, 0, u)) = v140) (h141 : nsum''' (fun u => F (1, 4, 1, u)) = v141) (h142 : nsum''' (fun u => F (1, 4, 2, u)) = v142) (h143 : nsum''' (fun u => F (1, 4, 3, u)) = v143) (h144 : nsum''' (fun u => F (1, 4, 4, u)) = v144)
    (h200 : nsum''' (fun u => F (2, 0, 0, u)) = v200) (h201 : nsum''' (fun u => F (2, 0, 1, u)) = v201) (h202 : nsum''' (fun u => F (2, 0, 2, u)) = v202) (h203 : nsum''' (fun u => F (2, 0, 3, u)) = v203) (h204 : nsum''' (fun u => F (2, 0, 4, u)) = v204)
    (h210 : nsum''' (fun u => F (2, 1, 0, u)) = v210) (h211 : nsum''' (fun u => F (2, 1, 1, u)) = v211) (h212 : nsum''' (fun u => F (2, 1, 2, u)) = v212) (h213 : nsum''' (fun u => F (2, 1, 3, u)) = v213) (h214 : nsum''' (fun u => F (2, 1, 4, u)) = v214)
    (h220 : nsum''' (fun u => F (2, 2, 0, u)) = v220) (h221 : nsum''' (fun u => F (2, 2, 1, u)) = v221) (h222 : nsum''' (fun u => F (2, 2, 2, u)) = v222) (h223 : nsum''' (fun u => F (2, 2, 3, u)) = v223) (h224 : nsum''' (fun u => F (2, 2, 4, u)) = v224)
    (h230 : nsum''' (fun u => F (2, 3, 0, u)) = v230) (h231 : nsum''' (fun u => F (2, 3, 1, u)) = v231) (h232 : nsum''' (fun u => F (2, 3, 2, u)) = v232) (h233 : nsum''' (fun u => F (2, 3, 3, u)) = v233) (h234 : nsum''' (fun u => F (2, 3, 4, u)) = v234)
    (h240 : nsum''' (fun u => F (2, 4, 0, u)) = v240) (h241 : nsum''' (fun u => F (2, 4, 1, u)) = v241) (h242 : nsum''' (fun u => F (2, 4, 2, u)) = v242) (h243 : nsum''' (fun u => F (2, 4, 3, u)) = v243) (h244 : nsum''' (fun u => F (2, 4, 4, u)) = v244)
    (h300 : nsum''' (fun u => F (3, 0, 0, u)) = v300) (h301 : nsum''' (fun u => F (3, 0, 1, u)) = v301) (h302 : nsum''' (fun u => F (3, 0, 2, u)) = v302) (h303 : nsum''' (fun u => F (3, 0, 3, u)) = v303) (h304 : nsum''' (fun u => F (3, 0, 4, u)) = v304)
    (h310 : nsum''' (fun u => F (3, 1, 0, u)) = v310) (h311 : nsum''' (fun u => F (3, 1, 1, u)) = v311) (h312 : nsum''' (fun u => F (3, 1, 2, u)) = v312) (h313 : nsum''' (fun u => F (3, 1, 3, u)) = v313) (h314 : nsum''' (fun u => F (3, 1, 4, u)) = v314)
    (h320 : nsum''' (fun u => F (3, 2, 0, u)) = v320) (h321 : nsum''' (fun u => F (3, 2, 1, u)) = v321) (h322 : nsum''' (fun u => F (3, 2, 2, u)) = v322) (h323 : nsum''' (fun u => F (3, 2, 3, u)) = v323) (h324 : nsum''' (fun u => F (3, 2, 4, u)) = v324)
    (h330 : nsum''' (fun u => F (3, 3, 0, u)) = v330) (h331 : nsum''' (fun u => F (3, 3, 1, u)) = v331) (h332 : nsum''' (fun u => F (3, 3, 2, u)) = v332) (h333 : nsum''' (fun u => F (3, 3, 3, u)) = v333) (h334 : nsum''' (fun u => F (3, 3, 4, u)) = v334)
    (h340 : nsum''' (fun u => F (3, 4, 0, u)) = v340) (h341 : nsum''' (fun u => F (3, 4, 1, u)) = v341) (h342 : nsum''' (fun u => F (3, 4, 2, u)) = v342) (h343 : nsum''' (fun u => F (3, 4, 3, u)) = v343) (h344 : nsum''' (fun u => F (3, 4, 4, u)) = v344)
    (h400 : nsum''' (fun u => F (4, 0, 0, u)) = v400) (h401 : nsum''' (fun u => F (4, 0, 1, u)) = v401) (h402 : nsum''' (fun u => F (4, 0, 2, u)) = v402) (h403 : nsum''' (fun u => F (4, 0, 3, u)) = v403) (h404 : nsum''' (fun u => F (4, 0, 4, u)) = v404)
    (h410 : nsum''' (fun u => F (4, 1, 0, u)) = v410) (h411 : nsum''' (fun u => F (4, 1, 1, u)) = v411) (h412 : nsum''' (fun u => F (4, 1, 2, u)) = v412) (h413 : nsum''' (fun u => F (4, 1, 3, u)) = v413) (h414 : nsum''' (fun u => F (4, 1, 4, u)) = v414)
    (h420 : nsum''' (fun u => F (4, 2, 0, u)) = v420) (h421 : nsum''' (fun u => F (4, 2, 1, u)) = v421) (h422 : nsum''' (fun u => F (4, 2, 2, u)) = v422) (h423 : nsum''' (fun u => F (4, 2, 3, u)) = v423) (h424 : nsum''' (fun u => F (4, 2, 4, u)) = v424)
    (h430 : nsum''' (fun u => F (4, 3, 0, u)) = v430) (h431 : nsum''' (fun u => F (4, 3, 1, u)) = v431) (h432 : nsum''' (fun u => F (4, 3, 2, u)) = v432) (h433 : nsum''' (fun u => F (4, 3, 3, u)) = v433) (h434 : nsum''' (fun u => F (4, 3, 4, u)) = v434)
    (h440 : nsum''' (fun u => F (4, 4, 0, u)) = v440) (h441 : nsum''' (fun u => F (4, 4, 1, u)) = v441) (h442 : nsum''' (fun u => F (4, 4, 2, u)) = v442) (h443 : nsum''' (fun u => F (4, 4, 3, u)) = v443) (h444 : nsum''' (fun u => F (4, 4, 4, u)) = v444) :
    ∑ x ∈ R, F x =
      ((v000 + v001 + v002 + v003 + v004) + (v010 + v011 + v012 + v013 + v014) + (v020 + v021 + v022 + v023 + v024) + (v030 + v031 + v032 + v033 + v034) + (v040 + v041 + v042 + v043 + v044)) +
      ((v100 + v101 + v102 + v103 + v104) + (v110 + v111 + v112 + v113 + v114) + (v120 + v121 + v122 + v123 + v124) + (v130 + v131 + v132 + v133 + v134) + (v140 + v141 + v142 + v143 + v144)) +
      ((v200 + v201 + v202 + v203 + v204) + (v210 + v211 + v212 + v213 + v214) + (v220 + v221 + v222 + v223 + v224) + (v230 + v231 + v232 + v233 + v234) + (v240 + v241 + v242 + v243 + v244)) +
      ((v300 + v301 + v302 + v303 + v304) + (v310 + v311 + v312 + v313 + v314) + (v320 + v321 + v322 + v323 + v324) + (v330 + v331 + v332 + v333 + v334) + (v340 + v341 + v342 + v343 + v344)) +
      ((v400 + v401 + v402 + v403 + v404) + (v410 + v411 + v412 + v413 + v414) + (v420 + v421 + v422 + v423 + v424) + (v430 + v431 + v432 + v433 + v434) + (v440 + v441 + v442 + v443 + v444)) := by
  rw [sumR, nsum'_cut, nsum'_cut, nsum'_cut, nsum'_cut, nsum'_cut]
  rw [nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut,
    nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut,
    nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut,
    nsum''_cut, nsum''_cut]
  rw [h000, h001, h002, h003, h004, h010, h011, h012, h013, h014, h020, h021, h022, h023, h024, h030, h031, h032, h033, h034, h040, h041, h042, h043, h044,
    h100, h101, h102, h103, h104, h110, h111, h112, h113, h114, h120, h121, h122, h123, h124, h130, h131, h132, h133, h134, h140, h141, h142, h143, h144,
    h200, h201, h202, h203, h204, h210, h211, h212, h213, h214, h220, h221, h222, h223, h224, h230, h231, h232, h233, h234, h240, h241, h242, h243, h244,
    h300, h301, h302, h303, h304, h310, h311, h312, h313, h314, h320, h321, h322, h323, h324, h330, h331, h332, h333, h334, h340, h341, h342, h343, h344,
    h400, h401, h402, h403, h404, h410, h411, h412, h413, h414, h420, h421, h422, h423, h424, h430, h431, h432, h433, h434, h440, h441, h442, h443, h444]

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice000 : PLift (
    nsum''' (fun u => if BF (0, 0, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else FT (0, 0, 0, u) 4) = 35 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else FT (0, 0, 0, u) 5) = 56 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else FT (0, 0, 0, u) 6) = 80 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else FT (0, 0, 0, u) 7) = 101 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else FT (0, 0, 0, u) 8) = 120 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else FT (0, 0, 0, u) 9) = 139 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else FT (0, 0, 0, u) 10) = 158 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else q2 (0, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else q1 (0, 0, 0, u)) = 38 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else q0 (0, 0, 0, u)) = 282 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else r1 (0, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 0, u) then 0 else r0 (0, 0, 0, u)) = 346) :=
  ⟨by decide +kernel⟩

theorem bad_count000 : nsum''' (fun u => if BF (0, 0, 0, u) then 0 else 1) = 0 :=
  slice000.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice001 : PLift (
    nsum''' (fun u => if BF (0, 0, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else FT (0, 0, 1, u) 4) = 20 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else FT (0, 0, 1, u) 5) = 35 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else FT (0, 0, 1, u) 6) = 49 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else FT (0, 0, 1, u) 7) = 57 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else FT (0, 0, 1, u) 8) = 63 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else FT (0, 0, 1, u) 9) = 69 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else FT (0, 0, 1, u) 10) = 75 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else q2 (0, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else q1 (0, 0, 1, u)) = 12 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else q0 (0, 0, 1, u)) = 146 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else r1 (0, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 1, u) then 0 else r0 (0, 0, 1, u)) = 116) :=
  ⟨by decide +kernel⟩

theorem bad_count001 : nsum''' (fun u => if BF (0, 0, 1, u) then 0 else 1) = 0 :=
  slice001.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice002 : PLift (
    nsum''' (fun u => if BF (0, 0, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else FT (0, 0, 2, u) 4) = 10 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else FT (0, 0, 2, u) 5) = 20 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else FT (0, 0, 2, u) 6) = 33 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else FT (0, 0, 2, u) 7) = 39 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else FT (0, 0, 2, u) 8) = 43 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else FT (0, 0, 2, u) 9) = 47 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else FT (0, 0, 2, u) 10) = 51 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else q2 (0, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else q1 (0, 0, 2, u)) = 8 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else q0 (0, 0, 2, u)) = 104 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else r1 (0, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 2, u) then 0 else r0 (0, 0, 2, u)) = 82) :=
  ⟨by decide +kernel⟩

theorem bad_count002 : nsum''' (fun u => if BF (0, 0, 2, u) then 0 else 1) = 0 :=
  slice002.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice003 : PLift (
    nsum''' (fun u => if BF (0, 0, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else FT (0, 0, 3, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else FT (0, 0, 3, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else FT (0, 0, 3, u) 6) = 18 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else FT (0, 0, 3, u) 7) = 23 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else FT (0, 0, 3, u) 8) = 22 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else FT (0, 0, 3, u) 9) = 22 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else FT (0, 0, 3, u) 10) = 22 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else q2 (0, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else q1 (0, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else q0 (0, 0, 3, u)) = 44 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else r1 (0, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 3, u) then 0 else r0 (0, 0, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count003 : nsum''' (fun u => if BF (0, 0, 3, u) then 0 else 1) = 0 :=
  slice003.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice004 : PLift (
    nsum''' (fun u => if BF (0, 0, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else FT (0, 0, 4, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else FT (0, 0, 4, u) 5) = 5 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else FT (0, 0, 4, u) 6) = 15 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else FT (0, 0, 4, u) 7) = 33 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else FT (0, 0, 4, u) 8) = 56 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else FT (0, 0, 4, u) 9) = 78 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else FT (0, 0, 4, u) 10) = 100 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else q2 (0, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else q1 (0, 0, 4, u)) = 44 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else q0 (0, 0, 4, u)) = 180 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else r1 (0, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 0, 4, u) then 0 else r0 (0, 0, 4, u)) = 420) :=
  ⟨by decide +kernel⟩

theorem bad_count004 : nsum''' (fun u => if BF (0, 0, 4, u) then 0 else 1) = 0 :=
  slice004.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice010 : PLift (
    nsum''' (fun u => if BF (0, 1, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else FT (0, 1, 0, u) 4) = 20 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else FT (0, 1, 0, u) 5) = 35 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else FT (0, 1, 0, u) 6) = 50 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else FT (0, 1, 0, u) 7) = 57 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else FT (0, 1, 0, u) 8) = 64 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else FT (0, 1, 0, u) 9) = 71 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else FT (0, 1, 0, u) 10) = 78 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else q2 (0, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else q1 (0, 1, 0, u)) = 14 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else q0 (0, 1, 0, u)) = 152 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else r1 (0, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 0, u) then 0 else r0 (0, 1, 0, u)) = 136) :=
  ⟨by decide +kernel⟩

theorem bad_count010 : nsum''' (fun u => if BF (0, 1, 0, u) then 0 else 1) = 0 :=
  slice010.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice011 : PLift (
    nsum''' (fun u => if BF (0, 1, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else FT (0, 1, 1, u) 4) = 10 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else FT (0, 1, 1, u) 5) = 20 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else FT (0, 1, 1, u) 6) = 31 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else FT (0, 1, 1, u) 7) = 31 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else FT (0, 1, 1, u) 8) = 32 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else FT (0, 1, 1, u) 9) = 33 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else FT (0, 1, 1, u) 10) = 34 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else q2 (0, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else q1 (0, 1, 1, u)) = 2 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else q0 (0, 1, 1, u)) = 68 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else r1 (0, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 1, u) then 0 else r0 (0, 1, 1, u)) = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count011 : nsum''' (fun u => if BF (0, 1, 1, u) then 0 else 1) = 0 :=
  slice011.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice012 : PLift (
    nsum''' (fun u => if BF (0, 1, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else FT (0, 1, 2, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else FT (0, 1, 2, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else FT (0, 1, 2, u) 6) = 15 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else FT (0, 1, 2, u) 7) = 16 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else FT (0, 1, 2, u) 8) = 14 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else FT (0, 1, 2, u) 9) = 14 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else FT (0, 1, 2, u) 10) = 14 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else q2 (0, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else q1 (0, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else q0 (0, 1, 2, u)) = 28 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else r1 (0, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 2, u) then 0 else r0 (0, 1, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count012 : nsum''' (fun u => if BF (0, 1, 2, u) then 0 else 1) = 0 :=
  slice012.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice013 : PLift (
    nsum''' (fun u => if BF (0, 1, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else FT (0, 1, 3, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else FT (0, 1, 3, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else FT (0, 1, 3, u) 6) = 10 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else FT (0, 1, 3, u) 7) = 12 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else FT (0, 1, 3, u) 8) = 10 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else FT (0, 1, 3, u) 9) = 8 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else FT (0, 1, 3, u) 10) = 8 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else q2 (0, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else q1 (0, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else q0 (0, 1, 3, u)) = 16 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else r1 (0, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 3, u) then 0 else r0 (0, 1, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count013 : nsum''' (fun u => if BF (0, 1, 3, u) then 0 else 1) = 0 :=
  slice013.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice014 : PLift (
    nsum''' (fun u => if BF (0, 1, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else FT (0, 1, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else FT (0, 1, 4, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else FT (0, 1, 4, u) 6) = 5 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else FT (0, 1, 4, u) 7) = 15 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else FT (0, 1, 4, u) 8) = 27 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else FT (0, 1, 4, u) 9) = 37 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else FT (0, 1, 4, u) 10) = 45 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else q2 (0, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else q1 (0, 1, 4, u)) = 16 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else q0 (0, 1, 4, u)) = 88 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else r1 (0, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 1, 4, u) then 0 else r0 (0, 1, 4, u)) = 158) :=
  ⟨by decide +kernel⟩

theorem bad_count014 : nsum''' (fun u => if BF (0, 1, 4, u) then 0 else 1) = 0 :=
  slice014.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice020 : PLift (
    nsum''' (fun u => if BF (0, 2, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else FT (0, 2, 0, u) 4) = 10 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else FT (0, 2, 0, u) 5) = 20 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else FT (0, 2, 0, u) 6) = 32 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else FT (0, 2, 0, u) 7) = 39 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else FT (0, 2, 0, u) 8) = 41 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else FT (0, 2, 0, u) 9) = 44 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else FT (0, 2, 0, u) 10) = 47 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else q2 (0, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else q1 (0, 2, 0, u)) = 6 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else q0 (0, 2, 0, u)) = 96 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else r1 (0, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 0, u) then 0 else r0 (0, 2, 0, u)) = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count020 : nsum''' (fun u => if BF (0, 2, 0, u) then 0 else 1) = 0 :=
  slice020.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice021 : PLift (
    nsum''' (fun u => if BF (0, 2, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else FT (0, 2, 1, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else FT (0, 2, 1, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else FT (0, 2, 1, u) 6) = 17 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else FT (0, 2, 1, u) 7) = 17 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else FT (0, 2, 1, u) 8) = 16 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else FT (0, 2, 1, u) 9) = 17 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else FT (0, 2, 1, u) 10) = 18 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else q2 (0, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else q1 (0, 2, 1, u)) = 2 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else q0 (0, 2, 1, u)) = 38 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else r1 (0, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 1, u) then 0 else r0 (0, 2, 1, u)) = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count021 : nsum''' (fun u => if BF (0, 2, 1, u) then 0 else 1) = 0 :=
  slice021.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice022 : PLift (
    nsum''' (fun u => if BF (0, 2, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else FT (0, 2, 2, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else FT (0, 2, 2, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else FT (0, 2, 2, u) 6) = 8 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else FT (0, 2, 2, u) 7) = 7 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else FT (0, 2, 2, u) 8) = 6 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else FT (0, 2, 2, u) 9) = 6 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else FT (0, 2, 2, u) 10) = 6 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else q2 (0, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else q1 (0, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else q0 (0, 2, 2, u)) = 12 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else r1 (0, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 2, u) then 0 else r0 (0, 2, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count022 : nsum''' (fun u => if BF (0, 2, 2, u) then 0 else 1) = 0 :=
  slice022.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice023 : PLift (
    nsum''' (fun u => if BF (0, 2, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else FT (0, 2, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else FT (0, 2, 3, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else FT (0, 2, 3, u) 6) = 3 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else FT (0, 2, 3, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else FT (0, 2, 3, u) 8) = 4 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else FT (0, 2, 3, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else FT (0, 2, 3, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else q2 (0, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else q1 (0, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else q0 (0, 2, 3, u)) = 6 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else r1 (0, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 3, u) then 0 else r0 (0, 2, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count023 : nsum''' (fun u => if BF (0, 2, 3, u) then 0 else 1) = 0 :=
  slice023.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice024 : PLift (
    nsum''' (fun u => if BF (0, 2, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else FT (0, 2, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else FT (0, 2, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else FT (0, 2, 4, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else FT (0, 2, 4, u) 7) = 4 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else FT (0, 2, 4, u) 8) = 9 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else FT (0, 2, 4, u) 9) = 13 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else FT (0, 2, 4, u) 10) = 16 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else q2 (0, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else q1 (0, 2, 4, u)) = 6 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else q0 (0, 2, 4, u)) = 34 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else r1 (0, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 2, 4, u) then 0 else r0 (0, 2, 4, u)) = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count024 : nsum''' (fun u => if BF (0, 2, 4, u) then 0 else 1) = 0 :=
  slice024.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice030 : PLift (
    nsum''' (fun u => if BF (0, 3, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else FT (0, 3, 0, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else FT (0, 3, 0, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else FT (0, 3, 0, u) 6) = 18 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else FT (0, 3, 0, u) 7) = 23 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else FT (0, 3, 0, u) 8) = 23 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else FT (0, 3, 0, u) 9) = 22 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else FT (0, 3, 0, u) 10) = 22 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else q2 (0, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else q1 (0, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else q0 (0, 3, 0, u)) = 44 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else r1 (0, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 0, u) then 0 else r0 (0, 3, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count030 : nsum''' (fun u => if BF (0, 3, 0, u) then 0 else 1) = 0 :=
  slice030.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice031 : PLift (
    nsum''' (fun u => if BF (0, 3, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else FT (0, 3, 1, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else FT (0, 3, 1, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else FT (0, 3, 1, u) 6) = 9 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else FT (0, 3, 1, u) 7) = 12 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else FT (0, 3, 1, u) 8) = 10 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else FT (0, 3, 1, u) 9) = 8 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else FT (0, 3, 1, u) 10) = 8 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else q2 (0, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else q1 (0, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else q0 (0, 3, 1, u)) = 16 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else r1 (0, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 1, u) then 0 else r0 (0, 3, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count031 : nsum''' (fun u => if BF (0, 3, 1, u) then 0 else 1) = 0 :=
  slice031.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice032 : PLift (
    nsum''' (fun u => if BF (0, 3, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else FT (0, 3, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else FT (0, 3, 2, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else FT (0, 3, 2, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else FT (0, 3, 2, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else FT (0, 3, 2, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else FT (0, 3, 2, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else FT (0, 3, 2, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else q2 (0, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else q1 (0, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else q0 (0, 3, 2, u)) = 6 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else r1 (0, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 2, u) then 0 else r0 (0, 3, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count032 : nsum''' (fun u => if BF (0, 3, 2, u) then 0 else 1) = 0 :=
  slice032.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice033 : PLift (
    nsum''' (fun u => if BF (0, 3, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else FT (0, 3, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else FT (0, 3, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else FT (0, 3, 3, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else FT (0, 3, 3, u) 7) = 2 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else FT (0, 3, 3, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else FT (0, 3, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else FT (0, 3, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else q2 (0, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else q1 (0, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else q0 (0, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else r1 (0, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 3, u) then 0 else r0 (0, 3, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count033 : nsum''' (fun u => if BF (0, 3, 3, u) then 0 else 1) = 0 :=
  slice033.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice034 : PLift (
    nsum''' (fun u => if BF (0, 3, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else FT (0, 3, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else FT (0, 3, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else FT (0, 3, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else FT (0, 3, 4, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else FT (0, 3, 4, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else FT (0, 3, 4, u) 9) = 4 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else FT (0, 3, 4, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else q2 (0, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else q1 (0, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else q0 (0, 3, 4, u)) = 8 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else r1 (0, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 3, 4, u) then 0 else r0 (0, 3, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count034 : nsum''' (fun u => if BF (0, 3, 4, u) then 0 else 1) = 0 :=
  slice034.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice040 : PLift (
    nsum''' (fun u => if BF (0, 4, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else FT (0, 4, 0, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else FT (0, 4, 0, u) 5) = 5 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else FT (0, 4, 0, u) 6) = 15 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else FT (0, 4, 0, u) 7) = 33 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else FT (0, 4, 0, u) 8) = 56 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else FT (0, 4, 0, u) 9) = 79 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else FT (0, 4, 0, u) 10) = 101 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else q2 (0, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else q1 (0, 4, 0, u)) = 44 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else q0 (0, 4, 0, u)) = 182 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else r1 (0, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 0, u) then 0 else r0 (0, 4, 0, u)) = 420) :=
  ⟨by decide +kernel⟩

theorem bad_count040 : nsum''' (fun u => if BF (0, 4, 0, u) then 0 else 1) = 0 :=
  slice040.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice041 : PLift (
    nsum''' (fun u => if BF (0, 4, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else FT (0, 4, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else FT (0, 4, 1, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else FT (0, 4, 1, u) 6) = 5 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else FT (0, 4, 1, u) 7) = 14 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else FT (0, 4, 1, u) 8) = 26 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else FT (0, 4, 1, u) 9) = 36 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else FT (0, 4, 1, u) 10) = 44 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else q2 (0, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else q1 (0, 4, 1, u)) = 16 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else q0 (0, 4, 1, u)) = 84 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else r1 (0, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 1, u) then 0 else r0 (0, 4, 1, u)) = 156) :=
  ⟨by decide +kernel⟩

theorem bad_count041 : nsum''' (fun u => if BF (0, 4, 1, u) then 0 else 1) = 0 :=
  slice041.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice042 : PLift (
    nsum''' (fun u => if BF (0, 4, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else FT (0, 4, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else FT (0, 4, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else FT (0, 4, 2, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else FT (0, 4, 2, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else FT (0, 4, 2, u) 8) = 10 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else FT (0, 4, 2, u) 9) = 13 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else FT (0, 4, 2, u) 10) = 16 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else q2 (0, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else q1 (0, 4, 2, u)) = 6 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else q0 (0, 4, 2, u)) = 36 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else r1 (0, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 2, u) then 0 else r0 (0, 4, 2, u)) = 64) :=
  ⟨by decide +kernel⟩

theorem bad_count042 : nsum''' (fun u => if BF (0, 4, 2, u) then 0 else 1) = 0 :=
  slice042.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice043 : PLift (
    nsum''' (fun u => if BF (0, 4, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else FT (0, 4, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else FT (0, 4, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else FT (0, 4, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else FT (0, 4, 3, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else FT (0, 4, 3, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else FT (0, 4, 3, u) 9) = 4 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else FT (0, 4, 3, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else q2 (0, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else q1 (0, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else q0 (0, 4, 3, u)) = 8 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else r1 (0, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 3, u) then 0 else r0 (0, 4, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count043 : nsum''' (fun u => if BF (0, 4, 3, u) then 0 else 1) = 0 :=
  slice043.down.1

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice044 : PLift (
    nsum''' (fun u => if BF (0, 4, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else FT (0, 4, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else FT (0, 4, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else FT (0, 4, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else FT (0, 4, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else FT (0, 4, 4, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else FT (0, 4, 4, u) 9) = 4 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else FT (0, 4, 4, u) 10) = 8 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else q2 (0, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else q1 (0, 4, 4, u)) = 8 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else q0 (0, 4, 4, u)) = 8 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else r1 (0, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (0, 4, 4, u) then 0 else r0 (0, 4, 4, u)) = 72) :=
  ⟨by decide +kernel⟩

theorem bad_count044 : nsum''' (fun u => if BF (0, 4, 4, u) then 0 else 1) = 0 :=
  slice044.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice100 : PLift (
    nsum''' (fun u => if BF (1, 0, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else FT (1, 0, 0, u) 4) = 20 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else FT (1, 0, 0, u) 5) = 35 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else FT (1, 0, 0, u) 6) = 47 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else FT (1, 0, 0, u) 7) = 55 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else FT (1, 0, 0, u) 8) = 64 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else FT (1, 0, 0, u) 9) = 73 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else FT (1, 0, 0, u) 10) = 82 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else q2 (1, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else q1 (1, 0, 0, u)) = 18 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else q0 (1, 0, 0, u)) = 152 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else r1 (1, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 0, u) then 0 else r0 (1, 0, 0, u)) = 168) :=
  ⟨by decide +kernel⟩

theorem bad_count100 : nsum''' (fun u => if BF (1, 0, 0, u) then 0 else 1) = 0 :=
  slice100.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice101 : PLift (
    nsum''' (fun u => if BF (1, 0, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else FT (1, 0, 1, u) 4) = 10 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else FT (1, 0, 1, u) 5) = 20 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else FT (1, 0, 1, u) 6) = 24 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else FT (1, 0, 1, u) 7) = 27 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else FT (1, 0, 1, u) 8) = 31 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else FT (1, 0, 1, u) 9) = 35 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else FT (1, 0, 1, u) 10) = 39 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else q2 (1, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else q1 (1, 0, 1, u)) = 8 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else q0 (1, 0, 1, u)) = 80 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else r1 (1, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 1, u) then 0 else r0 (1, 0, 1, u)) = 82) :=
  ⟨by decide +kernel⟩

theorem bad_count101 : nsum''' (fun u => if BF (1, 0, 1, u) then 0 else 1) = 0 :=
  slice101.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice102 : PLift (
    nsum''' (fun u => if BF (1, 0, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else FT (1, 0, 2, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else FT (1, 0, 2, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else FT (1, 0, 2, u) 6) = 16 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else FT (1, 0, 2, u) 7) = 12 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else FT (1, 0, 2, u) 8) = 11 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else FT (1, 0, 2, u) 9) = 11 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else FT (1, 0, 2, u) 10) = 11 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else q2 (1, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else q1 (1, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else q0 (1, 0, 2, u)) = 22 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else r1 (1, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 2, u) then 0 else r0 (1, 0, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count102 : nsum''' (fun u => if BF (1, 0, 2, u) then 0 else 1) = 0 :=
  slice102.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice103 : PLift (
    nsum''' (fun u => if BF (1, 0, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else FT (1, 0, 3, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else FT (1, 0, 3, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else FT (1, 0, 3, u) 6) = 9 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else FT (1, 0, 3, u) 7) = 11 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else FT (1, 0, 3, u) 8) = 8 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else FT (1, 0, 3, u) 9) = 7 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else FT (1, 0, 3, u) 10) = 7 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else q2 (1, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else q1 (1, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else q0 (1, 0, 3, u)) = 14 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else r1 (1, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 3, u) then 0 else r0 (1, 0, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count103 : nsum''' (fun u => if BF (1, 0, 3, u) then 0 else 1) = 0 :=
  slice103.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice104 : PLift (
    nsum''' (fun u => if BF (1, 0, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else FT (1, 0, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else FT (1, 0, 4, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else FT (1, 0, 4, u) 6) = 5 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else FT (1, 0, 4, u) 7) = 14 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else FT (1, 0, 4, u) 8) = 25 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else FT (1, 0, 4, u) 9) = 33 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else FT (1, 0, 4, u) 10) = 40 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else q2 (1, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else q1 (1, 0, 4, u)) = 14 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else q0 (1, 0, 4, u)) = 72 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else r1 (1, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 0, 4, u) then 0 else r0 (1, 0, 4, u)) = 132) :=
  ⟨by decide +kernel⟩

theorem bad_count104 : nsum''' (fun u => if BF (1, 0, 4, u) then 0 else 1) = 0 :=
  slice104.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice110 : PLift (
    nsum''' (fun u => if BF (1, 1, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else FT (1, 1, 0, u) 4) = 10 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else FT (1, 1, 0, u) 5) = 20 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else FT (1, 1, 0, u) 6) = 24 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else FT (1, 1, 0, u) 7) = 26 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else FT (1, 1, 0, u) 8) = 28 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else FT (1, 1, 0, u) 9) = 30 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else FT (1, 1, 0, u) 10) = 32 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else q2 (1, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else q1 (1, 1, 0, u)) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else q0 (1, 1, 0, u)) = 64 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else r1 (1, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 0, u) then 0 else r0 (1, 1, 0, u)) = 40) :=
  ⟨by decide +kernel⟩

theorem bad_count110 : nsum''' (fun u => if BF (1, 1, 0, u) then 0 else 1) = 0 :=
  slice110.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice111 : PLift (
    nsum''' (fun u => if BF (1, 1, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else FT (1, 1, 1, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else FT (1, 1, 1, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else FT (1, 1, 1, u) 6) = 9 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else FT (1, 1, 1, u) 7) = 6 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else FT (1, 1, 1, u) 8) = 6 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else FT (1, 1, 1, u) 9) = 6 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else FT (1, 1, 1, u) 10) = 6 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else q2 (1, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else q1 (1, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else q0 (1, 1, 1, u)) = 12 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else r1 (1, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 1, u) then 0 else r0 (1, 1, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count111 : nsum''' (fun u => if BF (1, 1, 1, u) then 0 else 1) = 0 :=
  slice111.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice112 : PLift (
    nsum''' (fun u => if BF (1, 1, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else FT (1, 1, 2, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else FT (1, 1, 2, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else FT (1, 1, 2, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else FT (1, 1, 2, u) 7) = 2 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else FT (1, 1, 2, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else FT (1, 1, 2, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else FT (1, 1, 2, u) 10) = 2 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else q2 (1, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else q1 (1, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else q0 (1, 1, 2, u)) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else r1 (1, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 2, u) then 0 else r0 (1, 1, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count112 : nsum''' (fun u => if BF (1, 1, 2, u) then 0 else 1) = 0 :=
  slice112.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice113 : PLift (
    nsum''' (fun u => if BF (1, 1, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else FT (1, 1, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else FT (1, 1, 3, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else FT (1, 1, 3, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else FT (1, 1, 3, u) 7) = 3 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else FT (1, 1, 3, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else FT (1, 1, 3, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else FT (1, 1, 3, u) 10) = 2 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else q2 (1, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else q1 (1, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else q0 (1, 1, 3, u)) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else r1 (1, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 3, u) then 0 else r0 (1, 1, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count113 : nsum''' (fun u => if BF (1, 1, 3, u) then 0 else 1) = 0 :=
  slice113.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice114 : PLift (
    nsum''' (fun u => if BF (1, 1, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else FT (1, 1, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else FT (1, 1, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else FT (1, 1, 4, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else FT (1, 1, 4, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else FT (1, 1, 4, u) 8) = 8 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else FT (1, 1, 4, u) 9) = 10 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else FT (1, 1, 4, u) 10) = 12 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else q2 (1, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else q1 (1, 1, 4, u)) = 4 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else q0 (1, 1, 4, u)) = 26 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else r1 (1, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 1, 4, u) then 0 else r0 (1, 1, 4, u)) = 42) :=
  ⟨by decide +kernel⟩

theorem bad_count114 : nsum''' (fun u => if BF (1, 1, 4, u) then 0 else 1) = 0 :=
  slice114.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice120 : PLift (
    nsum''' (fun u => if BF (1, 2, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else FT (1, 2, 0, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else FT (1, 2, 0, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else FT (1, 2, 0, u) 6) = 16 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else FT (1, 2, 0, u) 7) = 14 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else FT (1, 2, 0, u) 8) = 14 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else FT (1, 2, 0, u) 9) = 14 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else FT (1, 2, 0, u) 10) = 14 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else q2 (1, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else q1 (1, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else q0 (1, 2, 0, u)) = 28 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else r1 (1, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 0, u) then 0 else r0 (1, 2, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count120 : nsum''' (fun u => if BF (1, 2, 0, u) then 0 else 1) = 0 :=
  slice120.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice121 : PLift (
    nsum''' (fun u => if BF (1, 2, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else FT (1, 2, 1, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else FT (1, 2, 1, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else FT (1, 2, 1, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else FT (1, 2, 1, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else FT (1, 2, 1, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else FT (1, 2, 1, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else FT (1, 2, 1, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else q2 (1, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else q1 (1, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else q0 (1, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else r1 (1, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 1, u) then 0 else r0 (1, 2, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count121 : nsum''' (fun u => if BF (1, 2, 1, u) then 0 else 1) = 0 :=
  slice121.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice122 : PLift (
    nsum''' (fun u => if BF (1, 2, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else FT (1, 2, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else FT (1, 2, 2, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else FT (1, 2, 2, u) 6) = 2 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else FT (1, 2, 2, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else FT (1, 2, 2, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else FT (1, 2, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else FT (1, 2, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else q2 (1, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else q1 (1, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else q0 (1, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else r1 (1, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 2, u) then 0 else r0 (1, 2, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count122 : nsum''' (fun u => if BF (1, 2, 2, u) then 0 else 1) = 0 :=
  slice122.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice123 : PLift (
    nsum''' (fun u => if BF (1, 2, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else FT (1, 2, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else FT (1, 2, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else FT (1, 2, 3, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else FT (1, 2, 3, u) 7) = 2 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else FT (1, 2, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else FT (1, 2, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else FT (1, 2, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else q2 (1, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else q1 (1, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else q0 (1, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else r1 (1, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 3, u) then 0 else r0 (1, 2, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count123 : nsum''' (fun u => if BF (1, 2, 3, u) then 0 else 1) = 0 :=
  slice123.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice124 : PLift (
    nsum''' (fun u => if BF (1, 2, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else FT (1, 2, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else FT (1, 2, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else FT (1, 2, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else FT (1, 2, 4, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else FT (1, 2, 4, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else FT (1, 2, 4, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else FT (1, 2, 4, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else q2 (1, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else q1 (1, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else q0 (1, 2, 4, u)) = 6 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else r1 (1, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 2, 4, u) then 0 else r0 (1, 2, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count124 : nsum''' (fun u => if BF (1, 2, 4, u) then 0 else 1) = 0 :=
  slice124.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice130 : PLift (
    nsum''' (fun u => if BF (1, 3, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else FT (1, 3, 0, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else FT (1, 3, 0, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else FT (1, 3, 0, u) 6) = 9 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else FT (1, 3, 0, u) 7) = 10 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else FT (1, 3, 0, u) 8) = 9 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else FT (1, 3, 0, u) 9) = 9 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else FT (1, 3, 0, u) 10) = 9 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else q2 (1, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else q1 (1, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else q0 (1, 3, 0, u)) = 18 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else r1 (1, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 0, u) then 0 else r0 (1, 3, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count130 : nsum''' (fun u => if BF (1, 3, 0, u) then 0 else 1) = 0 :=
  slice130.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice131 : PLift (
    nsum''' (fun u => if BF (1, 3, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else FT (1, 3, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else FT (1, 3, 1, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else FT (1, 3, 1, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else FT (1, 3, 1, u) 7) = 4 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else FT (1, 3, 1, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else FT (1, 3, 1, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else FT (1, 3, 1, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else q2 (1, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else q1 (1, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else q0 (1, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else r1 (1, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 1, u) then 0 else r0 (1, 3, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count131 : nsum''' (fun u => if BF (1, 3, 1, u) then 0 else 1) = 0 :=
  slice131.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice132 : PLift (
    nsum''' (fun u => if BF (1, 3, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else FT (1, 3, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else FT (1, 3, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else FT (1, 3, 2, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else FT (1, 3, 2, u) 7) = 2 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else FT (1, 3, 2, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else FT (1, 3, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else FT (1, 3, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else q2 (1, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else q1 (1, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else q0 (1, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else r1 (1, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 2, u) then 0 else r0 (1, 3, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count132 : nsum''' (fun u => if BF (1, 3, 2, u) then 0 else 1) = 0 :=
  slice132.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice133 : PLift (
    nsum''' (fun u => if BF (1, 3, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else FT (1, 3, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else FT (1, 3, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else FT (1, 3, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else FT (1, 3, 3, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else FT (1, 3, 3, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else FT (1, 3, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else FT (1, 3, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else q2 (1, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else q1 (1, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else q0 (1, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else r1 (1, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 3, u) then 0 else r0 (1, 3, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count133 : nsum''' (fun u => if BF (1, 3, 3, u) then 0 else 1) = 0 :=
  slice133.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice134 : PLift (
    nsum''' (fun u => if BF (1, 3, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else FT (1, 3, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else FT (1, 3, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else FT (1, 3, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else FT (1, 3, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else FT (1, 3, 4, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else FT (1, 3, 4, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else FT (1, 3, 4, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else q2 (1, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else q1 (1, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else q0 (1, 3, 4, u)) = 6 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else r1 (1, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 3, 4, u) then 0 else r0 (1, 3, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count134 : nsum''' (fun u => if BF (1, 3, 4, u) then 0 else 1) = 0 :=
  slice134.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice140 : PLift (
    nsum''' (fun u => if BF (1, 4, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else FT (1, 4, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else FT (1, 4, 0, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else FT (1, 4, 0, u) 6) = 5 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else FT (1, 4, 0, u) 7) = 14 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else FT (1, 4, 0, u) 8) = 24 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else FT (1, 4, 0, u) 9) = 33 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else FT (1, 4, 0, u) 10) = 42 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else q2 (1, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else q1 (1, 4, 0, u)) = 18 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else q0 (1, 4, 0, u)) = 78 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else r1 (1, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 0, u) then 0 else r0 (1, 4, 0, u)) = 174) :=
  ⟨by decide +kernel⟩

theorem bad_count140 : nsum''' (fun u => if BF (1, 4, 0, u) then 0 else 1) = 0 :=
  slice140.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice141 : PLift (
    nsum''' (fun u => if BF (1, 4, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else FT (1, 4, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else FT (1, 4, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else FT (1, 4, 1, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else FT (1, 4, 1, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else FT (1, 4, 1, u) 8) = 9 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else FT (1, 4, 1, u) 9) = 9 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else FT (1, 4, 1, u) 10) = 9 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else q2 (1, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else q1 (1, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else q0 (1, 4, 1, u)) = 18 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else r1 (1, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 1, u) then 0 else r0 (1, 4, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count141 : nsum''' (fun u => if BF (1, 4, 1, u) then 0 else 1) = 0 :=
  slice141.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice142 : PLift (
    nsum''' (fun u => if BF (1, 4, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else FT (1, 4, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else FT (1, 4, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else FT (1, 4, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else FT (1, 4, 2, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else FT (1, 4, 2, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else FT (1, 4, 2, u) 9) = 4 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else FT (1, 4, 2, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else q2 (1, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else q1 (1, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else q0 (1, 4, 2, u)) = 8 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else r1 (1, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 2, u) then 0 else r0 (1, 4, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count142 : nsum''' (fun u => if BF (1, 4, 2, u) then 0 else 1) = 0 :=
  slice142.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice143 : PLift (
    nsum''' (fun u => if BF (1, 4, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else FT (1, 4, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else FT (1, 4, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else FT (1, 4, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else FT (1, 4, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else FT (1, 4, 3, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else FT (1, 4, 3, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else FT (1, 4, 3, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else q2 (1, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else q1 (1, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else q0 (1, 4, 3, u)) = 6 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else r1 (1, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 3, u) then 0 else r0 (1, 4, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count143 : nsum''' (fun u => if BF (1, 4, 3, u) then 0 else 1) = 0 :=
  slice143.down.1

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice144 : PLift (
    nsum''' (fun u => if BF (1, 4, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else FT (1, 4, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else FT (1, 4, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else FT (1, 4, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else FT (1, 4, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else FT (1, 4, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else FT (1, 4, 4, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else FT (1, 4, 4, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else q2 (1, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else q1 (1, 4, 4, u)) = 6 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else q0 (1, 4, 4, u)) = 6 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else r1 (1, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (1, 4, 4, u) then 0 else r0 (1, 4, 4, u)) = 58) :=
  ⟨by decide +kernel⟩

theorem bad_count144 : nsum''' (fun u => if BF (1, 4, 4, u) then 0 else 1) = 0 :=
  slice144.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice200 : PLift (
    nsum''' (fun u => if BF (2, 0, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else FT (2, 0, 0, u) 4) = 10 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else FT (2, 0, 0, u) 5) = 20 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else FT (2, 0, 0, u) 6) = 29 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else FT (2, 0, 0, u) 7) = 32 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else FT (2, 0, 0, u) 8) = 34 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else FT (2, 0, 0, u) 9) = 37 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else FT (2, 0, 0, u) 10) = 40 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else q2 (2, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else q1 (2, 0, 0, u)) = 6 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else q0 (2, 0, 0, u)) = 80 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else r1 (2, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 0, u) then 0 else r0 (2, 0, 0, u)) = 60) :=
  ⟨by decide +kernel⟩

theorem bad_count200 : nsum''' (fun u => if BF (2, 0, 0, u) then 0 else 1) = 0 :=
  slice200.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice201 : PLift (
    nsum''' (fun u => if BF (2, 0, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else FT (2, 0, 1, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else FT (2, 0, 1, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else FT (2, 0, 1, u) 6) = 18 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else FT (2, 0, 1, u) 7) = 16 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else FT (2, 0, 1, u) 8) = 16 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else FT (2, 0, 1, u) 9) = 16 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else FT (2, 0, 1, u) 10) = 16 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else q2 (2, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else q1 (2, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else q0 (2, 0, 1, u)) = 32 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else r1 (2, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 1, u) then 0 else r0 (2, 0, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count201 : nsum''' (fun u => if BF (2, 0, 1, u) then 0 else 1) = 0 :=
  slice201.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice202 : PLift (
    nsum''' (fun u => if BF (2, 0, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else FT (2, 0, 2, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else FT (2, 0, 2, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else FT (2, 0, 2, u) 6) = 7 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else FT (2, 0, 2, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else FT (2, 0, 2, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else FT (2, 0, 2, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else FT (2, 0, 2, u) 10) = 2 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else q2 (2, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else q1 (2, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else q0 (2, 0, 2, u)) = 4 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else r1 (2, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 2, u) then 0 else r0 (2, 0, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count202 : nsum''' (fun u => if BF (2, 0, 2, u) then 0 else 1) = 0 :=
  slice202.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice203 : PLift (
    nsum''' (fun u => if BF (2, 0, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else FT (2, 0, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else FT (2, 0, 3, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else FT (2, 0, 3, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else FT (2, 0, 3, u) 7) = 6 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else FT (2, 0, 3, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else FT (2, 0, 3, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else FT (2, 0, 3, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else q2 (2, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else q1 (2, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else q0 (2, 0, 3, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else r1 (2, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 3, u) then 0 else r0 (2, 0, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count203 : nsum''' (fun u => if BF (2, 0, 3, u) then 0 else 1) = 0 :=
  slice203.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice204 : PLift (
    nsum''' (fun u => if BF (2, 0, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else FT (2, 0, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else FT (2, 0, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else FT (2, 0, 4, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else FT (2, 0, 4, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else FT (2, 0, 4, u) 8) = 11 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else FT (2, 0, 4, u) 9) = 14 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else FT (2, 0, 4, u) 10) = 15 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else q2 (2, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else q1 (2, 0, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else q0 (2, 0, 4, u)) = 30 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else r1 (2, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 0, 4, u) then 0 else r0 (2, 0, 4, u)) = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count204 : nsum''' (fun u => if BF (2, 0, 4, u) then 0 else 1) = 0 :=
  slice204.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice210 : PLift (
    nsum''' (fun u => if BF (2, 1, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else FT (2, 1, 0, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else FT (2, 1, 0, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else FT (2, 1, 0, u) 6) = 18 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else FT (2, 1, 0, u) 7) = 17 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else FT (2, 1, 0, u) 8) = 17 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else FT (2, 1, 0, u) 9) = 17 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else FT (2, 1, 0, u) 10) = 17 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else q2 (2, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else q1 (2, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else q0 (2, 1, 0, u)) = 34 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else r1 (2, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 0, u) then 0 else r0 (2, 1, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count210 : nsum''' (fun u => if BF (2, 1, 0, u) then 0 else 1) = 0 :=
  slice210.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice211 : PLift (
    nsum''' (fun u => if BF (2, 1, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else FT (2, 1, 1, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else FT (2, 1, 1, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else FT (2, 1, 1, u) 6) = 7 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else FT (2, 1, 1, u) 7) = 6 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else FT (2, 1, 1, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else FT (2, 1, 1, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else FT (2, 1, 1, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else q2 (2, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else q1 (2, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else q0 (2, 1, 1, u)) = 6 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else r1 (2, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 1, u) then 0 else r0 (2, 1, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count211 : nsum''' (fun u => if BF (2, 1, 1, u) then 0 else 1) = 0 :=
  slice211.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice212 : PLift (
    nsum''' (fun u => if BF (2, 1, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else FT (2, 1, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else FT (2, 1, 2, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else FT (2, 1, 2, u) 6) = 3 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else FT (2, 1, 2, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else FT (2, 1, 2, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else FT (2, 1, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else FT (2, 1, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else q2 (2, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else q1 (2, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else q0 (2, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else r1 (2, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 2, u) then 0 else r0 (2, 1, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count212 : nsum''' (fun u => if BF (2, 1, 2, u) then 0 else 1) = 0 :=
  slice212.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice213 : PLift (
    nsum''' (fun u => if BF (2, 1, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else FT (2, 1, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else FT (2, 1, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else FT (2, 1, 3, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else FT (2, 1, 3, u) 7) = 2 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else FT (2, 1, 3, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else FT (2, 1, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else FT (2, 1, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else q2 (2, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else q1 (2, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else q0 (2, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else r1 (2, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 3, u) then 0 else r0 (2, 1, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count213 : nsum''' (fun u => if BF (2, 1, 3, u) then 0 else 1) = 0 :=
  slice213.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice214 : PLift (
    nsum''' (fun u => if BF (2, 1, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else FT (2, 1, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else FT (2, 1, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else FT (2, 1, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else FT (2, 1, 4, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else FT (2, 1, 4, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else FT (2, 1, 4, u) 9) = 4 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else FT (2, 1, 4, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else q2 (2, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else q1 (2, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else q0 (2, 1, 4, u)) = 8 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else r1 (2, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 1, 4, u) then 0 else r0 (2, 1, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count214 : nsum''' (fun u => if BF (2, 1, 4, u) then 0 else 1) = 0 :=
  slice214.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice220 : PLift (
    nsum''' (fun u => if BF (2, 2, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else FT (2, 2, 0, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else FT (2, 2, 0, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else FT (2, 2, 0, u) 6) = 7 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else FT (2, 2, 0, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else FT (2, 2, 0, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else FT (2, 2, 0, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else FT (2, 2, 0, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else q2 (2, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else q1 (2, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else q0 (2, 2, 0, u)) = 6 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else r1 (2, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 0, u) then 0 else r0 (2, 2, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count220 : nsum''' (fun u => if BF (2, 2, 0, u) then 0 else 1) = 0 :=
  slice220.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice221 : PLift (
    nsum''' (fun u => if BF (2, 2, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else FT (2, 2, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else FT (2, 2, 1, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else FT (2, 2, 1, u) 6) = 3 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else FT (2, 2, 1, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else FT (2, 2, 1, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else FT (2, 2, 1, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else FT (2, 2, 1, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else q2 (2, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else q1 (2, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else q0 (2, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else r1 (2, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 1, u) then 0 else r0 (2, 2, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count221 : nsum''' (fun u => if BF (2, 2, 1, u) then 0 else 1) = 0 :=
  slice221.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice222 : PLift (
    nsum''' (fun u => if BF (2, 2, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else FT (2, 2, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else FT (2, 2, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else FT (2, 2, 2, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else FT (2, 2, 2, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else FT (2, 2, 2, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else FT (2, 2, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else FT (2, 2, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else q2 (2, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else q1 (2, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else q0 (2, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else r1 (2, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 2, u) then 0 else r0 (2, 2, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count222 : nsum''' (fun u => if BF (2, 2, 2, u) then 0 else 1) = 0 :=
  slice222.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice223 : PLift (
    nsum''' (fun u => if BF (2, 2, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else FT (2, 2, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else FT (2, 2, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else FT (2, 2, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else FT (2, 2, 3, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else FT (2, 2, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else FT (2, 2, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else FT (2, 2, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else q2 (2, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else q1 (2, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else q0 (2, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else r1 (2, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 3, u) then 0 else r0 (2, 2, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count223 : nsum''' (fun u => if BF (2, 2, 3, u) then 0 else 1) = 0 :=
  slice223.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice224 : PLift (
    nsum''' (fun u => if BF (2, 2, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else FT (2, 2, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else FT (2, 2, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else FT (2, 2, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else FT (2, 2, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else FT (2, 2, 4, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else FT (2, 2, 4, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else FT (2, 2, 4, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else q2 (2, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else q1 (2, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else q0 (2, 2, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else r1 (2, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 2, 4, u) then 0 else r0 (2, 2, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count224 : nsum''' (fun u => if BF (2, 2, 4, u) then 0 else 1) = 0 :=
  slice224.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice230 : PLift (
    nsum''' (fun u => if BF (2, 3, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else FT (2, 3, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else FT (2, 3, 0, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else FT (2, 3, 0, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else FT (2, 3, 0, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else FT (2, 3, 0, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else FT (2, 3, 0, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else FT (2, 3, 0, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else q2 (2, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else q1 (2, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else q0 (2, 3, 0, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else r1 (2, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 0, u) then 0 else r0 (2, 3, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count230 : nsum''' (fun u => if BF (2, 3, 0, u) then 0 else 1) = 0 :=
  slice230.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice231 : PLift (
    nsum''' (fun u => if BF (2, 3, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else FT (2, 3, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else FT (2, 3, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else FT (2, 3, 1, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else FT (2, 3, 1, u) 7) = 3 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else FT (2, 3, 1, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else FT (2, 3, 1, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else FT (2, 3, 1, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else q2 (2, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else q1 (2, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else q0 (2, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else r1 (2, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 1, u) then 0 else r0 (2, 3, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count231 : nsum''' (fun u => if BF (2, 3, 1, u) then 0 else 1) = 0 :=
  slice231.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice232 : PLift (
    nsum''' (fun u => if BF (2, 3, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else FT (2, 3, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else FT (2, 3, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else FT (2, 3, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else FT (2, 3, 2, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else FT (2, 3, 2, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else FT (2, 3, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else FT (2, 3, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else q2 (2, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else q1 (2, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else q0 (2, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else r1 (2, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 2, u) then 0 else r0 (2, 3, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count232 : nsum''' (fun u => if BF (2, 3, 2, u) then 0 else 1) = 0 :=
  slice232.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice233 : PLift (
    nsum''' (fun u => if BF (2, 3, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else FT (2, 3, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else FT (2, 3, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else FT (2, 3, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else FT (2, 3, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else FT (2, 3, 3, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else FT (2, 3, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else FT (2, 3, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else q2 (2, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else q1 (2, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else q0 (2, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else r1 (2, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 3, u) then 0 else r0 (2, 3, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count233 : nsum''' (fun u => if BF (2, 3, 3, u) then 0 else 1) = 0 :=
  slice233.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice234 : PLift (
    nsum''' (fun u => if BF (2, 3, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else FT (2, 3, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else FT (2, 3, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else FT (2, 3, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else FT (2, 3, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else FT (2, 3, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else FT (2, 3, 4, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else FT (2, 3, 4, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else q2 (2, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else q1 (2, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else q0 (2, 3, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else r1 (2, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 3, 4, u) then 0 else r0 (2, 3, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count234 : nsum''' (fun u => if BF (2, 3, 4, u) then 0 else 1) = 0 :=
  slice234.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice240 : PLift (
    nsum''' (fun u => if BF (2, 4, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else FT (2, 4, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else FT (2, 4, 0, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else FT (2, 4, 0, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else FT (2, 4, 0, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else FT (2, 4, 0, u) 8) = 10 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else FT (2, 4, 0, u) 9) = 12 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else FT (2, 4, 0, u) 10) = 13 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else q2 (2, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else q1 (2, 4, 0, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else q0 (2, 4, 0, u)) = 26 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else r1 (2, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 0, u) then 0 else r0 (2, 4, 0, u)) = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count240 : nsum''' (fun u => if BF (2, 4, 0, u) then 0 else 1) = 0 :=
  slice240.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice241 : PLift (
    nsum''' (fun u => if BF (2, 4, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else FT (2, 4, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else FT (2, 4, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else FT (2, 4, 1, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else FT (2, 4, 1, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else FT (2, 4, 1, u) 8) = 4 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else FT (2, 4, 1, u) 9) = 5 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else FT (2, 4, 1, u) 10) = 5 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else q2 (2, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else q1 (2, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else q0 (2, 4, 1, u)) = 10 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else r1 (2, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 1, u) then 0 else r0 (2, 4, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count241 : nsum''' (fun u => if BF (2, 4, 1, u) then 0 else 1) = 0 :=
  slice241.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice242 : PLift (
    nsum''' (fun u => if BF (2, 4, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else FT (2, 4, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else FT (2, 4, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else FT (2, 4, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else FT (2, 4, 2, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else FT (2, 4, 2, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else FT (2, 4, 2, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else FT (2, 4, 2, u) 10) = 2 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else q2 (2, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else q1 (2, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else q0 (2, 4, 2, u)) = 4 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else r1 (2, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 2, u) then 0 else r0 (2, 4, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count242 : nsum''' (fun u => if BF (2, 4, 2, u) then 0 else 1) = 0 :=
  slice242.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice243 : PLift (
    nsum''' (fun u => if BF (2, 4, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else FT (2, 4, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else FT (2, 4, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else FT (2, 4, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else FT (2, 4, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else FT (2, 4, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else FT (2, 4, 3, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else FT (2, 4, 3, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else q2 (2, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else q1 (2, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else q0 (2, 4, 3, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else r1 (2, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 3, u) then 0 else r0 (2, 4, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count243 : nsum''' (fun u => if BF (2, 4, 3, u) then 0 else 1) = 0 :=
  slice243.down.1

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice244 : PLift (
    nsum''' (fun u => if BF (2, 4, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else FT (2, 4, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else FT (2, 4, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else FT (2, 4, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else FT (2, 4, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else FT (2, 4, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else FT (2, 4, 4, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else FT (2, 4, 4, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else q2 (2, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else q1 (2, 4, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else q0 (2, 4, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else r1 (2, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (2, 4, 4, u) then 0 else r0 (2, 4, 4, u)) = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count244 : nsum''' (fun u => if BF (2, 4, 4, u) then 0 else 1) = 0 :=
  slice244.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice300 : PLift (
    nsum''' (fun u => if BF (3, 0, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else FT (3, 0, 0, u) 4) = 4 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else FT (3, 0, 0, u) 5) = 10 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else FT (3, 0, 0, u) 6) = 20 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else FT (3, 0, 0, u) 7) = 29 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else FT (3, 0, 0, u) 8) = 32 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else FT (3, 0, 0, u) 9) = 34 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else FT (3, 0, 0, u) 10) = 37 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else q2 (3, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else q1 (3, 0, 0, u)) = 6 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else q0 (3, 0, 0, u)) = 80 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else r1 (3, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 0, u) then 0 else r0 (3, 0, 0, u)) = 66) :=
  ⟨by decide +kernel⟩

theorem bad_count300 : nsum''' (fun u => if BF (3, 0, 0, u) then 0 else 1) = 0 :=
  slice300.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice301 : PLift (
    nsum''' (fun u => if BF (3, 0, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else FT (3, 0, 1, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else FT (3, 0, 1, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else FT (3, 0, 1, u) 6) = 10 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else FT (3, 0, 1, u) 7) = 18 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else FT (3, 0, 1, u) 8) = 16 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else FT (3, 0, 1, u) 9) = 16 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else FT (3, 0, 1, u) 10) = 16 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else q2 (3, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else q1 (3, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else q0 (3, 0, 1, u)) = 32 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else r1 (3, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 1, u) then 0 else r0 (3, 0, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count301 : nsum''' (fun u => if BF (3, 0, 1, u) then 0 else 1) = 0 :=
  slice301.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice302 : PLift (
    nsum''' (fun u => if BF (3, 0, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else FT (3, 0, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else FT (3, 0, 2, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else FT (3, 0, 2, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else FT (3, 0, 2, u) 7) = 7 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else FT (3, 0, 2, u) 8) = 5 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else FT (3, 0, 2, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else FT (3, 0, 2, u) 10) = 2 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else q2 (3, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else q1 (3, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else q0 (3, 0, 2, u)) = 4 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else r1 (3, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 2, u) then 0 else r0 (3, 0, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count302 : nsum''' (fun u => if BF (3, 0, 2, u) then 0 else 1) = 0 :=
  slice302.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice303 : PLift (
    nsum''' (fun u => if BF (3, 0, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else FT (3, 0, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else FT (3, 0, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else FT (3, 0, 3, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else FT (3, 0, 3, u) 7) = 4 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else FT (3, 0, 3, u) 8) = 6 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else FT (3, 0, 3, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else FT (3, 0, 3, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else q2 (3, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else q1 (3, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else q0 (3, 0, 3, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else r1 (3, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 3, u) then 0 else r0 (3, 0, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count303 : nsum''' (fun u => if BF (3, 0, 3, u) then 0 else 1) = 0 :=
  slice303.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice304 : PLift (
    nsum''' (fun u => if BF (3, 0, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else FT (3, 0, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else FT (3, 0, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else FT (3, 0, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else FT (3, 0, 4, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else FT (3, 0, 4, u) 8) = 5 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else FT (3, 0, 4, u) 9) = 11 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else FT (3, 0, 4, u) 10) = 14 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else q2 (3, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else q1 (3, 0, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else q0 (3, 0, 4, u)) = 30 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else r1 (3, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 0, 4, u) then 0 else r0 (3, 0, 4, u)) = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count304 : nsum''' (fun u => if BF (3, 0, 4, u) then 0 else 1) = 0 :=
  slice304.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice310 : PLift (
    nsum''' (fun u => if BF (3, 1, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else FT (3, 1, 0, u) 4) = 1 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else FT (3, 1, 0, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else FT (3, 1, 0, u) 6) = 10 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else FT (3, 1, 0, u) 7) = 18 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else FT (3, 1, 0, u) 8) = 17 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else FT (3, 1, 0, u) 9) = 17 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else FT (3, 1, 0, u) 10) = 17 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else q2 (3, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else q1 (3, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else q0 (3, 1, 0, u)) = 34 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else r1 (3, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 0, u) then 0 else r0 (3, 1, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count310 : nsum''' (fun u => if BF (3, 1, 0, u) then 0 else 1) = 0 :=
  slice310.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice311 : PLift (
    nsum''' (fun u => if BF (3, 1, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else FT (3, 1, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else FT (3, 1, 1, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else FT (3, 1, 1, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else FT (3, 1, 1, u) 7) = 7 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else FT (3, 1, 1, u) 8) = 6 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else FT (3, 1, 1, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else FT (3, 1, 1, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else q2 (3, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else q1 (3, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else q0 (3, 1, 1, u)) = 6 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else r1 (3, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 1, u) then 0 else r0 (3, 1, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count311 : nsum''' (fun u => if BF (3, 1, 1, u) then 0 else 1) = 0 :=
  slice311.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice312 : PLift (
    nsum''' (fun u => if BF (3, 1, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else FT (3, 1, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else FT (3, 1, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else FT (3, 1, 2, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else FT (3, 1, 2, u) 7) = 3 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else FT (3, 1, 2, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else FT (3, 1, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else FT (3, 1, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else q2 (3, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else q1 (3, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else q0 (3, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else r1 (3, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 2, u) then 0 else r0 (3, 1, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count312 : nsum''' (fun u => if BF (3, 1, 2, u) then 0 else 1) = 0 :=
  slice312.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice313 : PLift (
    nsum''' (fun u => if BF (3, 1, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else FT (3, 1, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else FT (3, 1, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else FT (3, 1, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else FT (3, 1, 3, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else FT (3, 1, 3, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else FT (3, 1, 3, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else FT (3, 1, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else q2 (3, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else q1 (3, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else q0 (3, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else r1 (3, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 3, u) then 0 else r0 (3, 1, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count313 : nsum''' (fun u => if BF (3, 1, 3, u) then 0 else 1) = 0 :=
  slice313.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice314 : PLift (
    nsum''' (fun u => if BF (3, 1, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else FT (3, 1, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else FT (3, 1, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else FT (3, 1, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else FT (3, 1, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else FT (3, 1, 4, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else FT (3, 1, 4, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else FT (3, 1, 4, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else q2 (3, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else q1 (3, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else q0 (3, 1, 4, u)) = 8 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else r1 (3, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 1, 4, u) then 0 else r0 (3, 1, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count314 : nsum''' (fun u => if BF (3, 1, 4, u) then 0 else 1) = 0 :=
  slice314.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice320 : PLift (
    nsum''' (fun u => if BF (3, 2, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else FT (3, 2, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else FT (3, 2, 0, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else FT (3, 2, 0, u) 6) = 4 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else FT (3, 2, 0, u) 7) = 7 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else FT (3, 2, 0, u) 8) = 5 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else FT (3, 2, 0, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else FT (3, 2, 0, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else q2 (3, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else q1 (3, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else q0 (3, 2, 0, u)) = 6 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else r1 (3, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 0, u) then 0 else r0 (3, 2, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count320 : nsum''' (fun u => if BF (3, 2, 0, u) then 0 else 1) = 0 :=
  slice320.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice321 : PLift (
    nsum''' (fun u => if BF (3, 2, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else FT (3, 2, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else FT (3, 2, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else FT (3, 2, 1, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else FT (3, 2, 1, u) 7) = 3 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else FT (3, 2, 1, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else FT (3, 2, 1, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else FT (3, 2, 1, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else q2 (3, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else q1 (3, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else q0 (3, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else r1 (3, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 1, u) then 0 else r0 (3, 2, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count321 : nsum''' (fun u => if BF (3, 2, 1, u) then 0 else 1) = 0 :=
  slice321.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice322 : PLift (
    nsum''' (fun u => if BF (3, 2, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else FT (3, 2, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else FT (3, 2, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else FT (3, 2, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else FT (3, 2, 2, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else FT (3, 2, 2, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else FT (3, 2, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else FT (3, 2, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else q2 (3, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else q1 (3, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else q0 (3, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else r1 (3, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 2, u) then 0 else r0 (3, 2, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count322 : nsum''' (fun u => if BF (3, 2, 2, u) then 0 else 1) = 0 :=
  slice322.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice323 : PLift (
    nsum''' (fun u => if BF (3, 2, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else FT (3, 2, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else FT (3, 2, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else FT (3, 2, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else FT (3, 2, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else FT (3, 2, 3, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else FT (3, 2, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else FT (3, 2, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else q2 (3, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else q1 (3, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else q0 (3, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else r1 (3, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 3, u) then 0 else r0 (3, 2, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count323 : nsum''' (fun u => if BF (3, 2, 3, u) then 0 else 1) = 0 :=
  slice323.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice324 : PLift (
    nsum''' (fun u => if BF (3, 2, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else FT (3, 2, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else FT (3, 2, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else FT (3, 2, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else FT (3, 2, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else FT (3, 2, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else FT (3, 2, 4, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else FT (3, 2, 4, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else q2 (3, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else q1 (3, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else q0 (3, 2, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else r1 (3, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 2, 4, u) then 0 else r0 (3, 2, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count324 : nsum''' (fun u => if BF (3, 2, 4, u) then 0 else 1) = 0 :=
  slice324.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice330 : PLift (
    nsum''' (fun u => if BF (3, 3, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else FT (3, 3, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else FT (3, 3, 0, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else FT (3, 3, 0, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else FT (3, 3, 0, u) 7) = 4 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else FT (3, 3, 0, u) 8) = 5 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else FT (3, 3, 0, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else FT (3, 3, 0, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else q2 (3, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else q1 (3, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else q0 (3, 3, 0, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else r1 (3, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 0, u) then 0 else r0 (3, 3, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count330 : nsum''' (fun u => if BF (3, 3, 0, u) then 0 else 1) = 0 :=
  slice330.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice331 : PLift (
    nsum''' (fun u => if BF (3, 3, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else FT (3, 3, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else FT (3, 3, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else FT (3, 3, 1, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else FT (3, 3, 1, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else FT (3, 3, 1, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else FT (3, 3, 1, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else FT (3, 3, 1, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else q2 (3, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else q1 (3, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else q0 (3, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else r1 (3, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 1, u) then 0 else r0 (3, 3, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count331 : nsum''' (fun u => if BF (3, 3, 1, u) then 0 else 1) = 0 :=
  slice331.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice332 : PLift (
    nsum''' (fun u => if BF (3, 3, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else FT (3, 3, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else FT (3, 3, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else FT (3, 3, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else FT (3, 3, 2, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else FT (3, 3, 2, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else FT (3, 3, 2, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else FT (3, 3, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else q2 (3, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else q1 (3, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else q0 (3, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else r1 (3, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 2, u) then 0 else r0 (3, 3, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count332 : nsum''' (fun u => if BF (3, 3, 2, u) then 0 else 1) = 0 :=
  slice332.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice333 : PLift (
    nsum''' (fun u => if BF (3, 3, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else FT (3, 3, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else FT (3, 3, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else FT (3, 3, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else FT (3, 3, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else FT (3, 3, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else FT (3, 3, 3, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else FT (3, 3, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else q2 (3, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else q1 (3, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else q0 (3, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else r1 (3, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 3, u) then 0 else r0 (3, 3, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count333 : nsum''' (fun u => if BF (3, 3, 3, u) then 0 else 1) = 0 :=
  slice333.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice334 : PLift (
    nsum''' (fun u => if BF (3, 3, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else FT (3, 3, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else FT (3, 3, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else FT (3, 3, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else FT (3, 3, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else FT (3, 3, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else FT (3, 3, 4, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else FT (3, 3, 4, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else q2 (3, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else q1 (3, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else q0 (3, 3, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else r1 (3, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 3, 4, u) then 0 else r0 (3, 3, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count334 : nsum''' (fun u => if BF (3, 3, 4, u) then 0 else 1) = 0 :=
  slice334.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice340 : PLift (
    nsum''' (fun u => if BF (3, 4, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else FT (3, 4, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else FT (3, 4, 0, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else FT (3, 4, 0, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else FT (3, 4, 0, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else FT (3, 4, 0, u) 8) = 5 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else FT (3, 4, 0, u) 9) = 10 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else FT (3, 4, 0, u) 10) = 12 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else q2 (3, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else q1 (3, 4, 0, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else q0 (3, 4, 0, u)) = 26 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else r1 (3, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 0, u) then 0 else r0 (3, 4, 0, u)) = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count340 : nsum''' (fun u => if BF (3, 4, 0, u) then 0 else 1) = 0 :=
  slice340.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice341 : PLift (
    nsum''' (fun u => if BF (3, 4, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else FT (3, 4, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else FT (3, 4, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else FT (3, 4, 1, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else FT (3, 4, 1, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else FT (3, 4, 1, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else FT (3, 4, 1, u) 9) = 4 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else FT (3, 4, 1, u) 10) = 5 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else q2 (3, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else q1 (3, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else q0 (3, 4, 1, u)) = 10 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else r1 (3, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 1, u) then 0 else r0 (3, 4, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count341 : nsum''' (fun u => if BF (3, 4, 1, u) then 0 else 1) = 0 :=
  slice341.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice342 : PLift (
    nsum''' (fun u => if BF (3, 4, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else FT (3, 4, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else FT (3, 4, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else FT (3, 4, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else FT (3, 4, 2, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else FT (3, 4, 2, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else FT (3, 4, 2, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else FT (3, 4, 2, u) 10) = 2 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else q2 (3, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else q1 (3, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else q0 (3, 4, 2, u)) = 4 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else r1 (3, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 2, u) then 0 else r0 (3, 4, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count342 : nsum''' (fun u => if BF (3, 4, 2, u) then 0 else 1) = 0 :=
  slice342.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice343 : PLift (
    nsum''' (fun u => if BF (3, 4, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else FT (3, 4, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else FT (3, 4, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else FT (3, 4, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else FT (3, 4, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else FT (3, 4, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else FT (3, 4, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else FT (3, 4, 3, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else q2 (3, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else q1 (3, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else q0 (3, 4, 3, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else r1 (3, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 3, u) then 0 else r0 (3, 4, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count343 : nsum''' (fun u => if BF (3, 4, 3, u) then 0 else 1) = 0 :=
  slice343.down.1

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice344 : PLift (
    nsum''' (fun u => if BF (3, 4, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else FT (3, 4, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else FT (3, 4, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else FT (3, 4, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else FT (3, 4, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else FT (3, 4, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else FT (3, 4, 4, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else FT (3, 4, 4, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else q2 (3, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else q1 (3, 4, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else q0 (3, 4, 4, u)) = 2 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else r1 (3, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (3, 4, 4, u) then 0 else r0 (3, 4, 4, u)) = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count344 : nsum''' (fun u => if BF (3, 4, 4, u) then 0 else 1) = 0 :=
  slice344.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice400 : PLift (
    nsum''' (fun u => if BF (4, 0, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else FT (4, 0, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else FT (4, 0, 0, u) 5) = 4 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else FT (4, 0, 0, u) 6) = 10 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else FT (4, 0, 0, u) 7) = 23 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else FT (4, 0, 0, u) 8) = 39 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else FT (4, 0, 0, u) 9) = 55 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else FT (4, 0, 0, u) 10) = 70 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else q2 (4, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else q1 (4, 0, 0, u)) = 30 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else q0 (4, 0, 0, u)) = 130 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else r1 (4, 0, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 0, u) then 0 else r0 (4, 0, 0, u)) = 290) :=
  ⟨by decide +kernel⟩

theorem bad_count400 : nsum''' (fun u => if BF (4, 0, 0, u) then 0 else 1) = 0 :=
  slice400.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice401 : PLift (
    nsum''' (fun u => if BF (4, 0, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else FT (4, 0, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else FT (4, 0, 1, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else FT (4, 0, 1, u) 6) = 5 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else FT (4, 0, 1, u) 7) = 15 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else FT (4, 0, 1, u) 8) = 31 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else FT (4, 0, 1, u) 9) = 45 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else FT (4, 0, 1, u) 10) = 59 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else q2 (4, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else q1 (4, 0, 1, u)) = 28 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else q0 (4, 0, 1, u)) = 118 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else r1 (4, 0, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 1, u) then 0 else r0 (4, 0, 1, u)) = 280) :=
  ⟨by decide +kernel⟩

theorem bad_count401 : nsum''' (fun u => if BF (4, 0, 1, u) then 0 else 1) = 0 :=
  slice401.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice402 : PLift (
    nsum''' (fun u => if BF (4, 0, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else FT (4, 0, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else FT (4, 0, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else FT (4, 0, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else FT (4, 0, 2, u) 7) = 3 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else FT (4, 0, 2, u) 8) = 8 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else FT (4, 0, 2, u) 9) = 12 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else FT (4, 0, 2, u) 10) = 13 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else q2 (4, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else q1 (4, 0, 2, u)) = 2 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else q0 (4, 0, 2, u)) = 28 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else r1 (4, 0, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 2, u) then 0 else r0 (4, 0, 2, u)) = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count402 : nsum''' (fun u => if BF (4, 0, 2, u) then 0 else 1) = 0 :=
  slice402.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice403 : PLift (
    nsum''' (fun u => if BF (4, 0, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else FT (4, 0, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else FT (4, 0, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else FT (4, 0, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else FT (4, 0, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else FT (4, 0, 3, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else FT (4, 0, 3, u) 9) = 6 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else FT (4, 0, 3, u) 10) = 8 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else q2 (4, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else q1 (4, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else q0 (4, 0, 3, u)) = 16 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else r1 (4, 0, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 3, u) then 0 else r0 (4, 0, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count403 : nsum''' (fun u => if BF (4, 0, 3, u) then 0 else 1) = 0 :=
  slice403.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice404 : PLift (
    nsum''' (fun u => if BF (4, 0, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else FT (4, 0, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else FT (4, 0, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else FT (4, 0, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else FT (4, 0, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else FT (4, 0, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else FT (4, 0, 4, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else FT (4, 0, 4, u) 10) = 8 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else q2 (4, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else q1 (4, 0, 4, u)) = 16 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else q0 (4, 0, 4, u)) = 16 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else r1 (4, 0, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 0, 4, u) then 0 else r0 (4, 0, 4, u)) = 160) :=
  ⟨by decide +kernel⟩

theorem bad_count404 : nsum''' (fun u => if BF (4, 0, 4, u) then 0 else 1) = 0 :=
  slice404.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice410 : PLift (
    nsum''' (fun u => if BF (4, 1, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else FT (4, 1, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else FT (4, 1, 0, u) 5) = 1 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else FT (4, 1, 0, u) 6) = 5 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else FT (4, 1, 0, u) 7) = 14 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else FT (4, 1, 0, u) 8) = 28 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else FT (4, 1, 0, u) 9) = 41 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else FT (4, 1, 0, u) 10) = 54 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else q2 (4, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else q1 (4, 1, 0, u)) = 26 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else q0 (4, 1, 0, u)) = 110 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else r1 (4, 1, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 0, u) then 0 else r0 (4, 1, 0, u)) = 262) :=
  ⟨by decide +kernel⟩

theorem bad_count410 : nsum''' (fun u => if BF (4, 1, 0, u) then 0 else 1) = 0 :=
  slice410.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice411 : PLift (
    nsum''' (fun u => if BF (4, 1, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else FT (4, 1, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else FT (4, 1, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else FT (4, 1, 1, u) 6) = 1 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else FT (4, 1, 1, u) 7) = 5 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else FT (4, 1, 1, u) 8) = 12 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else FT (4, 1, 1, u) 9) = 18 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else FT (4, 1, 1, u) 10) = 21 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else q2 (4, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else q1 (4, 1, 1, u)) = 6 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else q0 (4, 1, 1, u)) = 44 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else r1 (4, 1, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 1, u) then 0 else r0 (4, 1, 1, u)) = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count411 : nsum''' (fun u => if BF (4, 1, 1, u) then 0 else 1) = 0 :=
  slice411.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice412 : PLift (
    nsum''' (fun u => if BF (4, 1, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else FT (4, 1, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else FT (4, 1, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else FT (4, 1, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else FT (4, 1, 2, u) 7) = 1 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else FT (4, 1, 2, u) 8) = 4 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else FT (4, 1, 2, u) 9) = 5 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else FT (4, 1, 2, u) 10) = 5 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else q2 (4, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else q1 (4, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else q0 (4, 1, 2, u)) = 10 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else r1 (4, 1, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 2, u) then 0 else r0 (4, 1, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count412 : nsum''' (fun u => if BF (4, 1, 2, u) then 0 else 1) = 0 :=
  slice412.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice413 : PLift (
    nsum''' (fun u => if BF (4, 1, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else FT (4, 1, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else FT (4, 1, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else FT (4, 1, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else FT (4, 1, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else FT (4, 1, 3, u) 8) = 1 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else FT (4, 1, 3, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else FT (4, 1, 3, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else q2 (4, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else q1 (4, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else q0 (4, 1, 3, u)) = 8 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else r1 (4, 1, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 3, u) then 0 else r0 (4, 1, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count413 : nsum''' (fun u => if BF (4, 1, 3, u) then 0 else 1) = 0 :=
  slice413.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice414 : PLift (
    nsum''' (fun u => if BF (4, 1, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else FT (4, 1, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else FT (4, 1, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else FT (4, 1, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else FT (4, 1, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else FT (4, 1, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else FT (4, 1, 4, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else FT (4, 1, 4, u) 10) = 4 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else q2 (4, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else q1 (4, 1, 4, u)) = 8 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else q0 (4, 1, 4, u)) = 8 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else r1 (4, 1, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 1, 4, u) then 0 else r0 (4, 1, 4, u)) = 80) :=
  ⟨by decide +kernel⟩

theorem bad_count414 : nsum''' (fun u => if BF (4, 1, 4, u) then 0 else 1) = 0 :=
  slice414.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice420 : PLift (
    nsum''' (fun u => if BF (4, 2, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else FT (4, 2, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else FT (4, 2, 0, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else FT (4, 2, 0, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else FT (4, 2, 0, u) 7) = 4 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else FT (4, 2, 0, u) 8) = 10 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else FT (4, 2, 0, u) 9) = 14 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else FT (4, 2, 0, u) 10) = 16 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else q2 (4, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else q1 (4, 2, 0, u)) = 4 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else q0 (4, 2, 0, u)) = 36 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else r1 (4, 2, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 0, u) then 0 else r0 (4, 2, 0, u)) = 44) :=
  ⟨by decide +kernel⟩

theorem bad_count420 : nsum''' (fun u => if BF (4, 2, 0, u) then 0 else 1) = 0 :=
  slice420.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice421 : PLift (
    nsum''' (fun u => if BF (4, 2, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else FT (4, 2, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else FT (4, 2, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else FT (4, 2, 1, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else FT (4, 2, 1, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else FT (4, 2, 1, u) 8) = 2 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else FT (4, 2, 1, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else FT (4, 2, 1, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else q2 (4, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else q1 (4, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else q0 (4, 2, 1, u)) = 6 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else r1 (4, 2, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 1, u) then 0 else r0 (4, 2, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count421 : nsum''' (fun u => if BF (4, 2, 1, u) then 0 else 1) = 0 :=
  slice421.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice422 : PLift (
    nsum''' (fun u => if BF (4, 2, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else FT (4, 2, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else FT (4, 2, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else FT (4, 2, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else FT (4, 2, 2, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else FT (4, 2, 2, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else FT (4, 2, 2, u) 9) = 1 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else FT (4, 2, 2, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else q2 (4, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else q1 (4, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else q0 (4, 2, 2, u)) = 2 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else r1 (4, 2, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 2, u) then 0 else r0 (4, 2, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count422 : nsum''' (fun u => if BF (4, 2, 2, u) then 0 else 1) = 0 :=
  slice422.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice423 : PLift (
    nsum''' (fun u => if BF (4, 2, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else FT (4, 2, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else FT (4, 2, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else FT (4, 2, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else FT (4, 2, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else FT (4, 2, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else FT (4, 2, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else FT (4, 2, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else q2 (4, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else q1 (4, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else q0 (4, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else r1 (4, 2, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 3, u) then 0 else r0 (4, 2, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count423 : nsum''' (fun u => if BF (4, 2, 3, u) then 0 else 1) = 0 :=
  slice423.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice424 : PLift (
    nsum''' (fun u => if BF (4, 2, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else FT (4, 2, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else FT (4, 2, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else FT (4, 2, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else FT (4, 2, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else FT (4, 2, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else FT (4, 2, 4, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else FT (4, 2, 4, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else q2 (4, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else q1 (4, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else q0 (4, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else r1 (4, 2, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 2, 4, u) then 0 else r0 (4, 2, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count424 : nsum''' (fun u => if BF (4, 2, 4, u) then 0 else 1) = 0 :=
  slice424.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice430 : PLift (
    nsum''' (fun u => if BF (4, 3, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else FT (4, 3, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else FT (4, 3, 0, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else FT (4, 3, 0, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else FT (4, 3, 0, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else FT (4, 3, 0, u) 8) = 3 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else FT (4, 3, 0, u) 9) = 7 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else FT (4, 3, 0, u) 10) = 8 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else q2 (4, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else q1 (4, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else q0 (4, 3, 0, u)) = 16 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else r1 (4, 3, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 0, u) then 0 else r0 (4, 3, 0, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count430 : nsum''' (fun u => if BF (4, 3, 0, u) then 0 else 1) = 0 :=
  slice430.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice431 : PLift (
    nsum''' (fun u => if BF (4, 3, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else FT (4, 3, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else FT (4, 3, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else FT (4, 3, 1, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else FT (4, 3, 1, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else FT (4, 3, 1, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else FT (4, 3, 1, u) 9) = 2 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else FT (4, 3, 1, u) 10) = 3 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else q2 (4, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else q1 (4, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else q0 (4, 3, 1, u)) = 6 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else r1 (4, 3, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 1, u) then 0 else r0 (4, 3, 1, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count431 : nsum''' (fun u => if BF (4, 3, 1, u) then 0 else 1) = 0 :=
  slice431.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice432 : PLift (
    nsum''' (fun u => if BF (4, 3, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else FT (4, 3, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else FT (4, 3, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else FT (4, 3, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else FT (4, 3, 2, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else FT (4, 3, 2, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else FT (4, 3, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else FT (4, 3, 2, u) 10) = 1 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else q2 (4, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else q1 (4, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else q0 (4, 3, 2, u)) = 2 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else r1 (4, 3, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 2, u) then 0 else r0 (4, 3, 2, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count432 : nsum''' (fun u => if BF (4, 3, 2, u) then 0 else 1) = 0 :=
  slice432.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice433 : PLift (
    nsum''' (fun u => if BF (4, 3, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else FT (4, 3, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else FT (4, 3, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else FT (4, 3, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else FT (4, 3, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else FT (4, 3, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else FT (4, 3, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else FT (4, 3, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else q2 (4, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else q1 (4, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else q0 (4, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else r1 (4, 3, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 3, u) then 0 else r0 (4, 3, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count433 : nsum''' (fun u => if BF (4, 3, 3, u) then 0 else 1) = 0 :=
  slice433.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice434 : PLift (
    nsum''' (fun u => if BF (4, 3, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else FT (4, 3, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else FT (4, 3, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else FT (4, 3, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else FT (4, 3, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else FT (4, 3, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else FT (4, 3, 4, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else FT (4, 3, 4, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else q2 (4, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else q1 (4, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else q0 (4, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else r1 (4, 3, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 3, 4, u) then 0 else r0 (4, 3, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count434 : nsum''' (fun u => if BF (4, 3, 4, u) then 0 else 1) = 0 :=
  slice434.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice440 : PLift (
    nsum''' (fun u => if BF (4, 4, 0, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else FT (4, 4, 0, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else FT (4, 4, 0, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else FT (4, 4, 0, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else FT (4, 4, 0, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else FT (4, 4, 0, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else FT (4, 4, 0, u) 9) = 3 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else FT (4, 4, 0, u) 10) = 10 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else q2 (4, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else q1 (4, 4, 0, u)) = 16 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else q0 (4, 4, 0, u)) = 16 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else r1 (4, 4, 0, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 0, u) then 0 else r0 (4, 4, 0, u)) = 156) :=
  ⟨by decide +kernel⟩

theorem bad_count440 : nsum''' (fun u => if BF (4, 4, 0, u) then 0 else 1) = 0 :=
  slice440.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice441 : PLift (
    nsum''' (fun u => if BF (4, 4, 1, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else FT (4, 4, 1, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else FT (4, 4, 1, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else FT (4, 4, 1, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else FT (4, 4, 1, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else FT (4, 4, 1, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else FT (4, 4, 1, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else FT (4, 4, 1, u) 10) = 2 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else q2 (4, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else q1 (4, 4, 1, u)) = 6 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else q0 (4, 4, 1, u)) = 6 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else r1 (4, 4, 1, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 1, u) then 0 else r0 (4, 4, 1, u)) = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count441 : nsum''' (fun u => if BF (4, 4, 1, u) then 0 else 1) = 0 :=
  slice441.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice442 : PLift (
    nsum''' (fun u => if BF (4, 4, 2, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else FT (4, 4, 2, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else FT (4, 4, 2, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else FT (4, 4, 2, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else FT (4, 4, 2, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else FT (4, 4, 2, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else FT (4, 4, 2, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else FT (4, 4, 2, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else q2 (4, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else q1 (4, 4, 2, u)) = 2 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else q0 (4, 4, 2, u)) = 2 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else r1 (4, 4, 2, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 2, u) then 0 else r0 (4, 4, 2, u)) = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count442 : nsum''' (fun u => if BF (4, 4, 2, u) then 0 else 1) = 0 :=
  slice442.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice443 : PLift (
    nsum''' (fun u => if BF (4, 4, 3, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else FT (4, 4, 3, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else FT (4, 4, 3, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else FT (4, 4, 3, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else FT (4, 4, 3, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else FT (4, 4, 3, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else FT (4, 4, 3, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else FT (4, 4, 3, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else q2 (4, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else q1 (4, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else q0 (4, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else r1 (4, 4, 3, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 3, u) then 0 else r0 (4, 4, 3, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count443 : nsum''' (fun u => if BF (4, 4, 3, u) then 0 else 1) = 0 :=
  slice443.down.1

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
noncomputable def slice444 : PLift (
    nsum''' (fun u => if BF (4, 4, 4, u) then 0 else 1) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else FT (4, 4, 4, u) 4) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else FT (4, 4, 4, u) 5) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else FT (4, 4, 4, u) 6) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else FT (4, 4, 4, u) 7) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else FT (4, 4, 4, u) 8) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else FT (4, 4, 4, u) 9) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else FT (4, 4, 4, u) 10) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else q2 (4, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else q1 (4, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else q0 (4, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else r1 (4, 4, 4, u)) = 0 ∧
    nsum''' (fun u => if Pt (4, 4, 4, u) then 0 else r0 (4, 4, 4, u)) = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count444 : nsum''' (fun u => if BF (4, 4, 4, u) then 0 else 1) = 0 :=
  slice444.down.1


theorem bad_facts : ∀ x ∈ R, BF x := by
  have h : (∑ x ∈ R, if BF x then 0 else 1) = ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
    sumR125 (fun x => if BF x then 0 else 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
      bad_count000 bad_count001 bad_count002 bad_count003 bad_count004 bad_count010 bad_count011 bad_count012 bad_count013 bad_count014 bad_count020 bad_count021 bad_count022 bad_count023 bad_count024 bad_count030 bad_count031 bad_count032 bad_count033 bad_count034 bad_count040 bad_count041 bad_count042 bad_count043 bad_count044
      bad_count100 bad_count101 bad_count102 bad_count103 bad_count104 bad_count110 bad_count111 bad_count112 bad_count113 bad_count114 bad_count120 bad_count121 bad_count122 bad_count123 bad_count124 bad_count130 bad_count131 bad_count132 bad_count133 bad_count134 bad_count140 bad_count141 bad_count142 bad_count143 bad_count144
      bad_count200 bad_count201 bad_count202 bad_count203 bad_count204 bad_count210 bad_count211 bad_count212 bad_count213 bad_count214 bad_count220 bad_count221 bad_count222 bad_count223 bad_count224 bad_count230 bad_count231 bad_count232 bad_count233 bad_count234 bad_count240 bad_count241 bad_count242 bad_count243 bad_count244
      bad_count300 bad_count301 bad_count302 bad_count303 bad_count304 bad_count310 bad_count311 bad_count312 bad_count313 bad_count314 bad_count320 bad_count321 bad_count322 bad_count323 bad_count324 bad_count330 bad_count331 bad_count332 bad_count333 bad_count334 bad_count340 bad_count341 bad_count342 bad_count343 bad_count344
      bad_count400 bad_count401 bad_count402 bad_count403 bad_count404 bad_count410 bad_count411 bad_count412 bad_count413 bad_count414 bad_count420 bad_count421 bad_count422 bad_count423 bad_count424 bad_count430 bad_count431 bad_count432 bad_count433 bad_count434 bad_count440 bad_count441 bad_count442 bad_count443 bad_count444
  have h2 : (∑ x ∈ R, if BF x then 0 else 1) = 0 := h
  intro x hx
  have h0 : (if BF x then 0 else 1) = 0 := (sum_eq_zero_iff.1 h2) x hx
  by_contra hB
  rw [if_neg hB] at h0
  exact absurd h0 (by decide)

theorem bad_facts' (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (hP : ¬ Pt x) :
    kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 11 ∧ (1 ≤ kT x ∨ sT x < 11) :=
  bad_facts x hx hP

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The bad count vectors of sum `N`, sorted by pattern. -/
theorem bad_card (N : ℕ) : #(Bd N) = ∑ x ∈ R, if Pt x then 0 else FT x N := by
  have hmaps : ∀ c ∈ Bd N, capT c ∈ R := by
    intro c _
    simp only [R, R', capT, mem_product, mem_range]
    omega
  rw [card_eq_sum_card_fiberwise (f := capT) (s := Bd N) (t := R)
    (fun c hc => mem_coe.2 (hmaps c (mem_coe.1 hc)))]
  refine sum_congr rfl (fun x hx => ?_)
  split_ifs with hP
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Bd, mem_filter] at hc
    apply hc.2
    subst hcap
    have hP2 : P (min (c 0) 4) (min (c 1) 4) (min (c 2) 4) (min (c 3) 4) (min (c 4) 4) (min (c 5) 4) (min (c 6) 4) := hP
    exact (P_cap _ _ _ _ _ _ _).1 hP2
  · have hb := bad_facts' x hx hP
    rw [← Fv_vec, ← fibK (vec x) N (vec_le x hx) (by rw [kf_vec]; exact hb.1)]
    congr 1
    ext c
    rw [mem_filter, Bd, mem_filter, mem_Fib, Finset.Nat.mem_antidiagonalTuple, capT_eq_iff]
    constructor
    · rintro ⟨⟨hs, -⟩, hcap⟩
      exact ⟨hs, hcap⟩
    · rintro ⟨hs, hcap⟩
      refine ⟨⟨hs, fun hP' => hP ?_⟩, hcap⟩
      have hx' := (capT_eq_iff c x).2 hcap
      rw [← hx']
      exact (P_cap (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)).2 hP'

theorem lin3 (N s : ℕ) (hs : 2 ≤ s) (hN : s ≤ N) :
    2 * tri (N - s) + (2 * s - 3) * N = N * N + (s - 1) * (s - 2) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + s := ⟨N - s, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  have h := two_tri M
  have e1 : M + (r + 2) - (r + 2) = M := by omega
  have e2 : 2 * (r + 2) - 3 = 2 * r + 1 := by omega
  have e3 : r + 2 - 1 = r + 1 := by omega
  have e4 : r + 2 - 2 = r := by omega
  rw [e1, e2, e3, e4]
  linarith

theorem lin (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (hP : ¬ Pt x) (N : ℕ) (hN : 11 ≤ N) :
    2 * FT x N + r1 x * N + r0 x = q2 x * (N * N) + q1 x * N + q0 x := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bad_facts' x hx hP
  have h3 : kT x ≠ 3 ∨
      2 * tri (N - sT x) + (2 * sT x - 3) * N = N * N + (sT x - 1) * (sT x - 2) := by
    by_cases hk : kT x = 3
    · exact Or.inr (lin3 N (sT x) (by omega) (by omega))
    · exact Or.inl hk
  unfold FT q2 q1 q0 r1 r0
  split_ifs <;> omega

theorem S4 : (∑ x ∈ R, if Pt x then 0 else FT x 4) =
    ((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 4)
    35 20 10 4 1 20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0
    20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0
    10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    slice000.down.2.1 slice001.down.2.1 slice002.down.2.1 slice003.down.2.1 slice004.down.2.1 slice010.down.2.1 slice011.down.2.1 slice012.down.2.1 slice013.down.2.1 slice014.down.2.1 slice020.down.2.1 slice021.down.2.1 slice022.down.2.1 slice023.down.2.1 slice024.down.2.1 slice030.down.2.1 slice031.down.2.1 slice032.down.2.1 slice033.down.2.1 slice034.down.2.1 slice040.down.2.1 slice041.down.2.1 slice042.down.2.1 slice043.down.2.1 slice044.down.2.1
    slice100.down.2.1 slice101.down.2.1 slice102.down.2.1 slice103.down.2.1 slice104.down.2.1 slice110.down.2.1 slice111.down.2.1 slice112.down.2.1 slice113.down.2.1 slice114.down.2.1 slice120.down.2.1 slice121.down.2.1 slice122.down.2.1 slice123.down.2.1 slice124.down.2.1 slice130.down.2.1 slice131.down.2.1 slice132.down.2.1 slice133.down.2.1 slice134.down.2.1 slice140.down.2.1 slice141.down.2.1 slice142.down.2.1 slice143.down.2.1 slice144.down.2.1
    slice200.down.2.1 slice201.down.2.1 slice202.down.2.1 slice203.down.2.1 slice204.down.2.1 slice210.down.2.1 slice211.down.2.1 slice212.down.2.1 slice213.down.2.1 slice214.down.2.1 slice220.down.2.1 slice221.down.2.1 slice222.down.2.1 slice223.down.2.1 slice224.down.2.1 slice230.down.2.1 slice231.down.2.1 slice232.down.2.1 slice233.down.2.1 slice234.down.2.1 slice240.down.2.1 slice241.down.2.1 slice242.down.2.1 slice243.down.2.1 slice244.down.2.1
    slice300.down.2.1 slice301.down.2.1 slice302.down.2.1 slice303.down.2.1 slice304.down.2.1 slice310.down.2.1 slice311.down.2.1 slice312.down.2.1 slice313.down.2.1 slice314.down.2.1 slice320.down.2.1 slice321.down.2.1 slice322.down.2.1 slice323.down.2.1 slice324.down.2.1 slice330.down.2.1 slice331.down.2.1 slice332.down.2.1 slice333.down.2.1 slice334.down.2.1 slice340.down.2.1 slice341.down.2.1 slice342.down.2.1 slice343.down.2.1 slice344.down.2.1
    slice400.down.2.1 slice401.down.2.1 slice402.down.2.1 slice403.down.2.1 slice404.down.2.1 slice410.down.2.1 slice411.down.2.1 slice412.down.2.1 slice413.down.2.1 slice414.down.2.1 slice420.down.2.1 slice421.down.2.1 slice422.down.2.1 slice423.down.2.1 slice424.down.2.1 slice430.down.2.1 slice431.down.2.1 slice432.down.2.1 slice433.down.2.1 slice434.down.2.1 slice440.down.2.1 slice441.down.2.1 slice442.down.2.1 slice443.down.2.1 slice444.down.2.1

theorem S5 : (∑ x ∈ R, if Pt x then 0 else FT x 5) =
    ((56 + 35 + 20 + 10 + 5) + (35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 5)
    56 35 20 10 5 35 20 10 4 1 20 10 4 1 0 10 4 1 0 0 5 1 0 0 0
    35 20 10 4 1 20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0
    20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0
    10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    slice000.down.2.2.1 slice001.down.2.2.1 slice002.down.2.2.1 slice003.down.2.2.1 slice004.down.2.2.1 slice010.down.2.2.1 slice011.down.2.2.1 slice012.down.2.2.1 slice013.down.2.2.1 slice014.down.2.2.1 slice020.down.2.2.1 slice021.down.2.2.1 slice022.down.2.2.1 slice023.down.2.2.1 slice024.down.2.2.1 slice030.down.2.2.1 slice031.down.2.2.1 slice032.down.2.2.1 slice033.down.2.2.1 slice034.down.2.2.1 slice040.down.2.2.1 slice041.down.2.2.1 slice042.down.2.2.1 slice043.down.2.2.1 slice044.down.2.2.1
    slice100.down.2.2.1 slice101.down.2.2.1 slice102.down.2.2.1 slice103.down.2.2.1 slice104.down.2.2.1 slice110.down.2.2.1 slice111.down.2.2.1 slice112.down.2.2.1 slice113.down.2.2.1 slice114.down.2.2.1 slice120.down.2.2.1 slice121.down.2.2.1 slice122.down.2.2.1 slice123.down.2.2.1 slice124.down.2.2.1 slice130.down.2.2.1 slice131.down.2.2.1 slice132.down.2.2.1 slice133.down.2.2.1 slice134.down.2.2.1 slice140.down.2.2.1 slice141.down.2.2.1 slice142.down.2.2.1 slice143.down.2.2.1 slice144.down.2.2.1
    slice200.down.2.2.1 slice201.down.2.2.1 slice202.down.2.2.1 slice203.down.2.2.1 slice204.down.2.2.1 slice210.down.2.2.1 slice211.down.2.2.1 slice212.down.2.2.1 slice213.down.2.2.1 slice214.down.2.2.1 slice220.down.2.2.1 slice221.down.2.2.1 slice222.down.2.2.1 slice223.down.2.2.1 slice224.down.2.2.1 slice230.down.2.2.1 slice231.down.2.2.1 slice232.down.2.2.1 slice233.down.2.2.1 slice234.down.2.2.1 slice240.down.2.2.1 slice241.down.2.2.1 slice242.down.2.2.1 slice243.down.2.2.1 slice244.down.2.2.1
    slice300.down.2.2.1 slice301.down.2.2.1 slice302.down.2.2.1 slice303.down.2.2.1 slice304.down.2.2.1 slice310.down.2.2.1 slice311.down.2.2.1 slice312.down.2.2.1 slice313.down.2.2.1 slice314.down.2.2.1 slice320.down.2.2.1 slice321.down.2.2.1 slice322.down.2.2.1 slice323.down.2.2.1 slice324.down.2.2.1 slice330.down.2.2.1 slice331.down.2.2.1 slice332.down.2.2.1 slice333.down.2.2.1 slice334.down.2.2.1 slice340.down.2.2.1 slice341.down.2.2.1 slice342.down.2.2.1 slice343.down.2.2.1 slice344.down.2.2.1
    slice400.down.2.2.1 slice401.down.2.2.1 slice402.down.2.2.1 slice403.down.2.2.1 slice404.down.2.2.1 slice410.down.2.2.1 slice411.down.2.2.1 slice412.down.2.2.1 slice413.down.2.2.1 slice414.down.2.2.1 slice420.down.2.2.1 slice421.down.2.2.1 slice422.down.2.2.1 slice423.down.2.2.1 slice424.down.2.2.1 slice430.down.2.2.1 slice431.down.2.2.1 slice432.down.2.2.1 slice433.down.2.2.1 slice434.down.2.2.1 slice440.down.2.2.1 slice441.down.2.2.1 slice442.down.2.2.1 slice443.down.2.2.1 slice444.down.2.2.1

theorem S6 : (∑ x ∈ R, if Pt x then 0 else FT x 6) =
    ((80 + 49 + 33 + 18 + 15) + (50 + 31 + 15 + 10 + 5) + (32 + 17 + 8 + 3 + 1) + (18 + 9 + 4 + 1 + 0) + (15 + 5 + 1 + 0 + 0)) +
      ((47 + 24 + 16 + 9 + 5) + (24 + 9 + 4 + 4 + 1) + (16 + 4 + 2 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 5 + 0 + 0 + 0) + (5 + 1 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 6)
    80 49 33 18 15 50 31 15 10 5 32 17 8 3 1 18 9 4 1 0 15 5 1 0 0
    47 24 16 9 5 24 9 4 4 1 16 4 2 1 0 9 4 1 0 0 5 1 0 0 0
    29 18 7 4 1 18 7 3 1 0 7 3 1 0 0 4 1 0 0 0 1 0 0 0 0
    20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0
    10 5 0 0 0 5 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    slice000.down.2.2.2.1 slice001.down.2.2.2.1 slice002.down.2.2.2.1 slice003.down.2.2.2.1 slice004.down.2.2.2.1 slice010.down.2.2.2.1 slice011.down.2.2.2.1 slice012.down.2.2.2.1 slice013.down.2.2.2.1 slice014.down.2.2.2.1 slice020.down.2.2.2.1 slice021.down.2.2.2.1 slice022.down.2.2.2.1 slice023.down.2.2.2.1 slice024.down.2.2.2.1 slice030.down.2.2.2.1 slice031.down.2.2.2.1 slice032.down.2.2.2.1 slice033.down.2.2.2.1 slice034.down.2.2.2.1 slice040.down.2.2.2.1 slice041.down.2.2.2.1 slice042.down.2.2.2.1 slice043.down.2.2.2.1 slice044.down.2.2.2.1
    slice100.down.2.2.2.1 slice101.down.2.2.2.1 slice102.down.2.2.2.1 slice103.down.2.2.2.1 slice104.down.2.2.2.1 slice110.down.2.2.2.1 slice111.down.2.2.2.1 slice112.down.2.2.2.1 slice113.down.2.2.2.1 slice114.down.2.2.2.1 slice120.down.2.2.2.1 slice121.down.2.2.2.1 slice122.down.2.2.2.1 slice123.down.2.2.2.1 slice124.down.2.2.2.1 slice130.down.2.2.2.1 slice131.down.2.2.2.1 slice132.down.2.2.2.1 slice133.down.2.2.2.1 slice134.down.2.2.2.1 slice140.down.2.2.2.1 slice141.down.2.2.2.1 slice142.down.2.2.2.1 slice143.down.2.2.2.1 slice144.down.2.2.2.1
    slice200.down.2.2.2.1 slice201.down.2.2.2.1 slice202.down.2.2.2.1 slice203.down.2.2.2.1 slice204.down.2.2.2.1 slice210.down.2.2.2.1 slice211.down.2.2.2.1 slice212.down.2.2.2.1 slice213.down.2.2.2.1 slice214.down.2.2.2.1 slice220.down.2.2.2.1 slice221.down.2.2.2.1 slice222.down.2.2.2.1 slice223.down.2.2.2.1 slice224.down.2.2.2.1 slice230.down.2.2.2.1 slice231.down.2.2.2.1 slice232.down.2.2.2.1 slice233.down.2.2.2.1 slice234.down.2.2.2.1 slice240.down.2.2.2.1 slice241.down.2.2.2.1 slice242.down.2.2.2.1 slice243.down.2.2.2.1 slice244.down.2.2.2.1
    slice300.down.2.2.2.1 slice301.down.2.2.2.1 slice302.down.2.2.2.1 slice303.down.2.2.2.1 slice304.down.2.2.2.1 slice310.down.2.2.2.1 slice311.down.2.2.2.1 slice312.down.2.2.2.1 slice313.down.2.2.2.1 slice314.down.2.2.2.1 slice320.down.2.2.2.1 slice321.down.2.2.2.1 slice322.down.2.2.2.1 slice323.down.2.2.2.1 slice324.down.2.2.2.1 slice330.down.2.2.2.1 slice331.down.2.2.2.1 slice332.down.2.2.2.1 slice333.down.2.2.2.1 slice334.down.2.2.2.1 slice340.down.2.2.2.1 slice341.down.2.2.2.1 slice342.down.2.2.2.1 slice343.down.2.2.2.1 slice344.down.2.2.2.1
    slice400.down.2.2.2.1 slice401.down.2.2.2.1 slice402.down.2.2.2.1 slice403.down.2.2.2.1 slice404.down.2.2.2.1 slice410.down.2.2.2.1 slice411.down.2.2.2.1 slice412.down.2.2.2.1 slice413.down.2.2.2.1 slice414.down.2.2.2.1 slice420.down.2.2.2.1 slice421.down.2.2.2.1 slice422.down.2.2.2.1 slice423.down.2.2.2.1 slice424.down.2.2.2.1 slice430.down.2.2.2.1 slice431.down.2.2.2.1 slice432.down.2.2.2.1 slice433.down.2.2.2.1 slice434.down.2.2.2.1 slice440.down.2.2.2.1 slice441.down.2.2.2.1 slice442.down.2.2.2.1 slice443.down.2.2.2.1 slice444.down.2.2.2.1

theorem S7 : (∑ x ∈ R, if Pt x then 0 else FT x 7) =
    ((101 + 57 + 39 + 23 + 33) + (57 + 31 + 16 + 12 + 15) + (39 + 17 + 7 + 5 + 4) + (23 + 12 + 5 + 2 + 1) + (33 + 14 + 5 + 1 + 0)) +
      ((55 + 27 + 12 + 11 + 14) + (26 + 6 + 2 + 3 + 5) + (14 + 0 + 1 + 2 + 1) + (10 + 4 + 2 + 1 + 0) + (14 + 5 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((23 + 15 + 3 + 0 + 0) + (14 + 5 + 1 + 0 + 0) + (4 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 7)
    101 57 39 23 33 57 31 16 12 15 39 17 7 5 4 23 12 5 2 1 33 14 5 1 0
    55 27 12 11 14 26 6 2 3 5 14 0 1 2 1 10 4 2 1 0 14 5 1 0 0
    32 16 5 6 5 17 6 1 2 1 5 1 1 1 0 5 3 1 0 0 5 1 0 0 0
    29 18 7 4 1 18 7 3 1 0 7 3 1 0 0 4 1 0 0 0 1 0 0 0 0
    23 15 3 0 0 14 5 1 0 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    slice000.down.2.2.2.2.1 slice001.down.2.2.2.2.1 slice002.down.2.2.2.2.1 slice003.down.2.2.2.2.1 slice004.down.2.2.2.2.1 slice010.down.2.2.2.2.1 slice011.down.2.2.2.2.1 slice012.down.2.2.2.2.1 slice013.down.2.2.2.2.1 slice014.down.2.2.2.2.1 slice020.down.2.2.2.2.1 slice021.down.2.2.2.2.1 slice022.down.2.2.2.2.1 slice023.down.2.2.2.2.1 slice024.down.2.2.2.2.1 slice030.down.2.2.2.2.1 slice031.down.2.2.2.2.1 slice032.down.2.2.2.2.1 slice033.down.2.2.2.2.1 slice034.down.2.2.2.2.1 slice040.down.2.2.2.2.1 slice041.down.2.2.2.2.1 slice042.down.2.2.2.2.1 slice043.down.2.2.2.2.1 slice044.down.2.2.2.2.1
    slice100.down.2.2.2.2.1 slice101.down.2.2.2.2.1 slice102.down.2.2.2.2.1 slice103.down.2.2.2.2.1 slice104.down.2.2.2.2.1 slice110.down.2.2.2.2.1 slice111.down.2.2.2.2.1 slice112.down.2.2.2.2.1 slice113.down.2.2.2.2.1 slice114.down.2.2.2.2.1 slice120.down.2.2.2.2.1 slice121.down.2.2.2.2.1 slice122.down.2.2.2.2.1 slice123.down.2.2.2.2.1 slice124.down.2.2.2.2.1 slice130.down.2.2.2.2.1 slice131.down.2.2.2.2.1 slice132.down.2.2.2.2.1 slice133.down.2.2.2.2.1 slice134.down.2.2.2.2.1 slice140.down.2.2.2.2.1 slice141.down.2.2.2.2.1 slice142.down.2.2.2.2.1 slice143.down.2.2.2.2.1 slice144.down.2.2.2.2.1
    slice200.down.2.2.2.2.1 slice201.down.2.2.2.2.1 slice202.down.2.2.2.2.1 slice203.down.2.2.2.2.1 slice204.down.2.2.2.2.1 slice210.down.2.2.2.2.1 slice211.down.2.2.2.2.1 slice212.down.2.2.2.2.1 slice213.down.2.2.2.2.1 slice214.down.2.2.2.2.1 slice220.down.2.2.2.2.1 slice221.down.2.2.2.2.1 slice222.down.2.2.2.2.1 slice223.down.2.2.2.2.1 slice224.down.2.2.2.2.1 slice230.down.2.2.2.2.1 slice231.down.2.2.2.2.1 slice232.down.2.2.2.2.1 slice233.down.2.2.2.2.1 slice234.down.2.2.2.2.1 slice240.down.2.2.2.2.1 slice241.down.2.2.2.2.1 slice242.down.2.2.2.2.1 slice243.down.2.2.2.2.1 slice244.down.2.2.2.2.1
    slice300.down.2.2.2.2.1 slice301.down.2.2.2.2.1 slice302.down.2.2.2.2.1 slice303.down.2.2.2.2.1 slice304.down.2.2.2.2.1 slice310.down.2.2.2.2.1 slice311.down.2.2.2.2.1 slice312.down.2.2.2.2.1 slice313.down.2.2.2.2.1 slice314.down.2.2.2.2.1 slice320.down.2.2.2.2.1 slice321.down.2.2.2.2.1 slice322.down.2.2.2.2.1 slice323.down.2.2.2.2.1 slice324.down.2.2.2.2.1 slice330.down.2.2.2.2.1 slice331.down.2.2.2.2.1 slice332.down.2.2.2.2.1 slice333.down.2.2.2.2.1 slice334.down.2.2.2.2.1 slice340.down.2.2.2.2.1 slice341.down.2.2.2.2.1 slice342.down.2.2.2.2.1 slice343.down.2.2.2.2.1 slice344.down.2.2.2.2.1
    slice400.down.2.2.2.2.1 slice401.down.2.2.2.2.1 slice402.down.2.2.2.2.1 slice403.down.2.2.2.2.1 slice404.down.2.2.2.2.1 slice410.down.2.2.2.2.1 slice411.down.2.2.2.2.1 slice412.down.2.2.2.2.1 slice413.down.2.2.2.2.1 slice414.down.2.2.2.2.1 slice420.down.2.2.2.2.1 slice421.down.2.2.2.2.1 slice422.down.2.2.2.2.1 slice423.down.2.2.2.2.1 slice424.down.2.2.2.2.1 slice430.down.2.2.2.2.1 slice431.down.2.2.2.2.1 slice432.down.2.2.2.2.1 slice433.down.2.2.2.2.1 slice434.down.2.2.2.2.1 slice440.down.2.2.2.2.1 slice441.down.2.2.2.2.1 slice442.down.2.2.2.2.1 slice443.down.2.2.2.2.1 slice444.down.2.2.2.2.1

theorem S8 : (∑ x ∈ R, if Pt x then 0 else FT x 8) =
    ((120 + 63 + 43 + 22 + 56) + (64 + 32 + 14 + 10 + 27) + (41 + 16 + 6 + 4 + 9) + (23 + 10 + 3 + 1 + 3) + (56 + 26 + 10 + 3 + 1)) +
      ((64 + 31 + 11 + 8 + 25) + (28 + 6 + 2 + 2 + 8) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 1 + 2 + 1) + (24 + 9 + 3 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((39 + 31 + 8 + 2 + 0) + (28 + 12 + 4 + 1 + 0) + (10 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 8)
    120 63 43 22 56 64 32 14 10 27 41 16 6 4 9 23 10 3 1 3 56 26 10 3 1
    64 31 11 8 25 28 6 2 2 8 14 0 0 0 3 9 0 1 2 1 24 9 3 1 0
    34 16 2 3 11 17 3 0 1 3 3 0 0 0 1 2 1 1 1 0 10 4 1 0 0
    32 16 5 6 5 17 6 1 2 1 5 1 1 1 0 5 3 1 0 0 5 1 0 0 0
    39 31 8 2 0 28 12 4 1 0 10 2 0 0 0 3 0 0 0 0 0 0 0 0 0
    slice000.down.2.2.2.2.2.1 slice001.down.2.2.2.2.2.1 slice002.down.2.2.2.2.2.1 slice003.down.2.2.2.2.2.1 slice004.down.2.2.2.2.2.1 slice010.down.2.2.2.2.2.1 slice011.down.2.2.2.2.2.1 slice012.down.2.2.2.2.2.1 slice013.down.2.2.2.2.2.1 slice014.down.2.2.2.2.2.1 slice020.down.2.2.2.2.2.1 slice021.down.2.2.2.2.2.1 slice022.down.2.2.2.2.2.1 slice023.down.2.2.2.2.2.1 slice024.down.2.2.2.2.2.1 slice030.down.2.2.2.2.2.1 slice031.down.2.2.2.2.2.1 slice032.down.2.2.2.2.2.1 slice033.down.2.2.2.2.2.1 slice034.down.2.2.2.2.2.1 slice040.down.2.2.2.2.2.1 slice041.down.2.2.2.2.2.1 slice042.down.2.2.2.2.2.1 slice043.down.2.2.2.2.2.1 slice044.down.2.2.2.2.2.1
    slice100.down.2.2.2.2.2.1 slice101.down.2.2.2.2.2.1 slice102.down.2.2.2.2.2.1 slice103.down.2.2.2.2.2.1 slice104.down.2.2.2.2.2.1 slice110.down.2.2.2.2.2.1 slice111.down.2.2.2.2.2.1 slice112.down.2.2.2.2.2.1 slice113.down.2.2.2.2.2.1 slice114.down.2.2.2.2.2.1 slice120.down.2.2.2.2.2.1 slice121.down.2.2.2.2.2.1 slice122.down.2.2.2.2.2.1 slice123.down.2.2.2.2.2.1 slice124.down.2.2.2.2.2.1 slice130.down.2.2.2.2.2.1 slice131.down.2.2.2.2.2.1 slice132.down.2.2.2.2.2.1 slice133.down.2.2.2.2.2.1 slice134.down.2.2.2.2.2.1 slice140.down.2.2.2.2.2.1 slice141.down.2.2.2.2.2.1 slice142.down.2.2.2.2.2.1 slice143.down.2.2.2.2.2.1 slice144.down.2.2.2.2.2.1
    slice200.down.2.2.2.2.2.1 slice201.down.2.2.2.2.2.1 slice202.down.2.2.2.2.2.1 slice203.down.2.2.2.2.2.1 slice204.down.2.2.2.2.2.1 slice210.down.2.2.2.2.2.1 slice211.down.2.2.2.2.2.1 slice212.down.2.2.2.2.2.1 slice213.down.2.2.2.2.2.1 slice214.down.2.2.2.2.2.1 slice220.down.2.2.2.2.2.1 slice221.down.2.2.2.2.2.1 slice222.down.2.2.2.2.2.1 slice223.down.2.2.2.2.2.1 slice224.down.2.2.2.2.2.1 slice230.down.2.2.2.2.2.1 slice231.down.2.2.2.2.2.1 slice232.down.2.2.2.2.2.1 slice233.down.2.2.2.2.2.1 slice234.down.2.2.2.2.2.1 slice240.down.2.2.2.2.2.1 slice241.down.2.2.2.2.2.1 slice242.down.2.2.2.2.2.1 slice243.down.2.2.2.2.2.1 slice244.down.2.2.2.2.2.1
    slice300.down.2.2.2.2.2.1 slice301.down.2.2.2.2.2.1 slice302.down.2.2.2.2.2.1 slice303.down.2.2.2.2.2.1 slice304.down.2.2.2.2.2.1 slice310.down.2.2.2.2.2.1 slice311.down.2.2.2.2.2.1 slice312.down.2.2.2.2.2.1 slice313.down.2.2.2.2.2.1 slice314.down.2.2.2.2.2.1 slice320.down.2.2.2.2.2.1 slice321.down.2.2.2.2.2.1 slice322.down.2.2.2.2.2.1 slice323.down.2.2.2.2.2.1 slice324.down.2.2.2.2.2.1 slice330.down.2.2.2.2.2.1 slice331.down.2.2.2.2.2.1 slice332.down.2.2.2.2.2.1 slice333.down.2.2.2.2.2.1 slice334.down.2.2.2.2.2.1 slice340.down.2.2.2.2.2.1 slice341.down.2.2.2.2.2.1 slice342.down.2.2.2.2.2.1 slice343.down.2.2.2.2.2.1 slice344.down.2.2.2.2.2.1
    slice400.down.2.2.2.2.2.1 slice401.down.2.2.2.2.2.1 slice402.down.2.2.2.2.2.1 slice403.down.2.2.2.2.2.1 slice404.down.2.2.2.2.2.1 slice410.down.2.2.2.2.2.1 slice411.down.2.2.2.2.2.1 slice412.down.2.2.2.2.2.1 slice413.down.2.2.2.2.2.1 slice414.down.2.2.2.2.2.1 slice420.down.2.2.2.2.2.1 slice421.down.2.2.2.2.2.1 slice422.down.2.2.2.2.2.1 slice423.down.2.2.2.2.2.1 slice424.down.2.2.2.2.2.1 slice430.down.2.2.2.2.2.1 slice431.down.2.2.2.2.2.1 slice432.down.2.2.2.2.2.1 slice433.down.2.2.2.2.2.1 slice434.down.2.2.2.2.2.1 slice440.down.2.2.2.2.2.1 slice441.down.2.2.2.2.2.1 slice442.down.2.2.2.2.2.1 slice443.down.2.2.2.2.2.1 slice444.down.2.2.2.2.2.1

theorem S9 : (∑ x ∈ R, if Pt x then 0 else FT x 9) =
    ((139 + 69 + 47 + 22 + 78) + (71 + 33 + 14 + 8 + 37) + (44 + 17 + 6 + 3 + 13) + (22 + 8 + 3 + 0 + 4) + (79 + 36 + 13 + 4 + 4)) +
      ((73 + 35 + 11 + 7 + 33) + (30 + 6 + 2 + 2 + 10) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (33 + 9 + 4 + 3 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((55 + 45 + 12 + 6 + 2) + (41 + 18 + 5 + 3 + 1) + (14 + 3 + 1 + 0 + 0) + (7 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 9)
    139 69 47 22 78 71 33 14 8 37 44 17 6 3 13 22 8 3 0 4 79 36 13 4 4
    73 35 11 7 33 30 6 2 2 10 14 0 0 0 3 9 0 0 0 3 33 9 4 3 1
    37 16 2 1 14 17 3 0 0 4 3 0 0 0 1 1 0 0 0 1 12 5 2 1 0
    34 16 2 3 11 17 3 0 1 3 3 0 0 0 1 2 1 1 1 0 10 4 1 0 0
    55 45 12 6 2 41 18 5 3 1 14 3 1 0 0 7 2 0 0 0 3 0 0 0 0
    slice000.down.2.2.2.2.2.2.1 slice001.down.2.2.2.2.2.2.1 slice002.down.2.2.2.2.2.2.1 slice003.down.2.2.2.2.2.2.1 slice004.down.2.2.2.2.2.2.1 slice010.down.2.2.2.2.2.2.1 slice011.down.2.2.2.2.2.2.1 slice012.down.2.2.2.2.2.2.1 slice013.down.2.2.2.2.2.2.1 slice014.down.2.2.2.2.2.2.1 slice020.down.2.2.2.2.2.2.1 slice021.down.2.2.2.2.2.2.1 slice022.down.2.2.2.2.2.2.1 slice023.down.2.2.2.2.2.2.1 slice024.down.2.2.2.2.2.2.1 slice030.down.2.2.2.2.2.2.1 slice031.down.2.2.2.2.2.2.1 slice032.down.2.2.2.2.2.2.1 slice033.down.2.2.2.2.2.2.1 slice034.down.2.2.2.2.2.2.1 slice040.down.2.2.2.2.2.2.1 slice041.down.2.2.2.2.2.2.1 slice042.down.2.2.2.2.2.2.1 slice043.down.2.2.2.2.2.2.1 slice044.down.2.2.2.2.2.2.1
    slice100.down.2.2.2.2.2.2.1 slice101.down.2.2.2.2.2.2.1 slice102.down.2.2.2.2.2.2.1 slice103.down.2.2.2.2.2.2.1 slice104.down.2.2.2.2.2.2.1 slice110.down.2.2.2.2.2.2.1 slice111.down.2.2.2.2.2.2.1 slice112.down.2.2.2.2.2.2.1 slice113.down.2.2.2.2.2.2.1 slice114.down.2.2.2.2.2.2.1 slice120.down.2.2.2.2.2.2.1 slice121.down.2.2.2.2.2.2.1 slice122.down.2.2.2.2.2.2.1 slice123.down.2.2.2.2.2.2.1 slice124.down.2.2.2.2.2.2.1 slice130.down.2.2.2.2.2.2.1 slice131.down.2.2.2.2.2.2.1 slice132.down.2.2.2.2.2.2.1 slice133.down.2.2.2.2.2.2.1 slice134.down.2.2.2.2.2.2.1 slice140.down.2.2.2.2.2.2.1 slice141.down.2.2.2.2.2.2.1 slice142.down.2.2.2.2.2.2.1 slice143.down.2.2.2.2.2.2.1 slice144.down.2.2.2.2.2.2.1
    slice200.down.2.2.2.2.2.2.1 slice201.down.2.2.2.2.2.2.1 slice202.down.2.2.2.2.2.2.1 slice203.down.2.2.2.2.2.2.1 slice204.down.2.2.2.2.2.2.1 slice210.down.2.2.2.2.2.2.1 slice211.down.2.2.2.2.2.2.1 slice212.down.2.2.2.2.2.2.1 slice213.down.2.2.2.2.2.2.1 slice214.down.2.2.2.2.2.2.1 slice220.down.2.2.2.2.2.2.1 slice221.down.2.2.2.2.2.2.1 slice222.down.2.2.2.2.2.2.1 slice223.down.2.2.2.2.2.2.1 slice224.down.2.2.2.2.2.2.1 slice230.down.2.2.2.2.2.2.1 slice231.down.2.2.2.2.2.2.1 slice232.down.2.2.2.2.2.2.1 slice233.down.2.2.2.2.2.2.1 slice234.down.2.2.2.2.2.2.1 slice240.down.2.2.2.2.2.2.1 slice241.down.2.2.2.2.2.2.1 slice242.down.2.2.2.2.2.2.1 slice243.down.2.2.2.2.2.2.1 slice244.down.2.2.2.2.2.2.1
    slice300.down.2.2.2.2.2.2.1 slice301.down.2.2.2.2.2.2.1 slice302.down.2.2.2.2.2.2.1 slice303.down.2.2.2.2.2.2.1 slice304.down.2.2.2.2.2.2.1 slice310.down.2.2.2.2.2.2.1 slice311.down.2.2.2.2.2.2.1 slice312.down.2.2.2.2.2.2.1 slice313.down.2.2.2.2.2.2.1 slice314.down.2.2.2.2.2.2.1 slice320.down.2.2.2.2.2.2.1 slice321.down.2.2.2.2.2.2.1 slice322.down.2.2.2.2.2.2.1 slice323.down.2.2.2.2.2.2.1 slice324.down.2.2.2.2.2.2.1 slice330.down.2.2.2.2.2.2.1 slice331.down.2.2.2.2.2.2.1 slice332.down.2.2.2.2.2.2.1 slice333.down.2.2.2.2.2.2.1 slice334.down.2.2.2.2.2.2.1 slice340.down.2.2.2.2.2.2.1 slice341.down.2.2.2.2.2.2.1 slice342.down.2.2.2.2.2.2.1 slice343.down.2.2.2.2.2.2.1 slice344.down.2.2.2.2.2.2.1
    slice400.down.2.2.2.2.2.2.1 slice401.down.2.2.2.2.2.2.1 slice402.down.2.2.2.2.2.2.1 slice403.down.2.2.2.2.2.2.1 slice404.down.2.2.2.2.2.2.1 slice410.down.2.2.2.2.2.2.1 slice411.down.2.2.2.2.2.2.1 slice412.down.2.2.2.2.2.2.1 slice413.down.2.2.2.2.2.2.1 slice414.down.2.2.2.2.2.2.1 slice420.down.2.2.2.2.2.2.1 slice421.down.2.2.2.2.2.2.1 slice422.down.2.2.2.2.2.2.1 slice423.down.2.2.2.2.2.2.1 slice424.down.2.2.2.2.2.2.1 slice430.down.2.2.2.2.2.2.1 slice431.down.2.2.2.2.2.2.1 slice432.down.2.2.2.2.2.2.1 slice433.down.2.2.2.2.2.2.1 slice434.down.2.2.2.2.2.2.1 slice440.down.2.2.2.2.2.2.1 slice441.down.2.2.2.2.2.2.1 slice442.down.2.2.2.2.2.2.1 slice443.down.2.2.2.2.2.2.1 slice444.down.2.2.2.2.2.2.1

theorem S10 : (∑ x ∈ R, if Pt x then 0 else FT x 10) =
    ((158 + 75 + 51 + 22 + 100) + (78 + 34 + 14 + 8 + 45) + (47 + 18 + 6 + 3 + 16) + (22 + 8 + 3 + 0 + 4) + (101 + 44 + 16 + 4 + 8)) +
      ((82 + 39 + 11 + 7 + 40) + (32 + 6 + 2 + 2 + 12) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (42 + 9 + 4 + 3 + 4)) +
      ((40 + 16 + 2 + 1 + 15) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (13 + 5 + 2 + 1 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((70 + 59 + 13 + 8 + 8) + (54 + 21 + 5 + 4 + 4) + (16 + 3 + 1 + 0 + 0) + (8 + 3 + 1 + 0 + 0) + (10 + 2 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 10)
    158 75 51 22 100 78 34 14 8 45 47 18 6 3 16 22 8 3 0 4 101 44 16 4 8
    82 39 11 7 40 32 6 2 2 12 14 0 0 0 3 9 0 0 0 3 42 9 4 3 4
    40 16 2 1 15 17 3 0 0 4 3 0 0 0 1 1 0 0 0 1 13 5 2 1 1
    37 16 2 1 14 17 3 0 0 4 3 0 0 0 1 1 0 0 0 1 12 5 2 1 0
    70 59 13 8 8 54 21 5 4 4 16 3 1 0 0 8 3 1 0 0 10 2 0 0 0
    slice000.down.2.2.2.2.2.2.2.1 slice001.down.2.2.2.2.2.2.2.1 slice002.down.2.2.2.2.2.2.2.1 slice003.down.2.2.2.2.2.2.2.1 slice004.down.2.2.2.2.2.2.2.1 slice010.down.2.2.2.2.2.2.2.1 slice011.down.2.2.2.2.2.2.2.1 slice012.down.2.2.2.2.2.2.2.1 slice013.down.2.2.2.2.2.2.2.1 slice014.down.2.2.2.2.2.2.2.1 slice020.down.2.2.2.2.2.2.2.1 slice021.down.2.2.2.2.2.2.2.1 slice022.down.2.2.2.2.2.2.2.1 slice023.down.2.2.2.2.2.2.2.1 slice024.down.2.2.2.2.2.2.2.1 slice030.down.2.2.2.2.2.2.2.1 slice031.down.2.2.2.2.2.2.2.1 slice032.down.2.2.2.2.2.2.2.1 slice033.down.2.2.2.2.2.2.2.1 slice034.down.2.2.2.2.2.2.2.1 slice040.down.2.2.2.2.2.2.2.1 slice041.down.2.2.2.2.2.2.2.1 slice042.down.2.2.2.2.2.2.2.1 slice043.down.2.2.2.2.2.2.2.1 slice044.down.2.2.2.2.2.2.2.1
    slice100.down.2.2.2.2.2.2.2.1 slice101.down.2.2.2.2.2.2.2.1 slice102.down.2.2.2.2.2.2.2.1 slice103.down.2.2.2.2.2.2.2.1 slice104.down.2.2.2.2.2.2.2.1 slice110.down.2.2.2.2.2.2.2.1 slice111.down.2.2.2.2.2.2.2.1 slice112.down.2.2.2.2.2.2.2.1 slice113.down.2.2.2.2.2.2.2.1 slice114.down.2.2.2.2.2.2.2.1 slice120.down.2.2.2.2.2.2.2.1 slice121.down.2.2.2.2.2.2.2.1 slice122.down.2.2.2.2.2.2.2.1 slice123.down.2.2.2.2.2.2.2.1 slice124.down.2.2.2.2.2.2.2.1 slice130.down.2.2.2.2.2.2.2.1 slice131.down.2.2.2.2.2.2.2.1 slice132.down.2.2.2.2.2.2.2.1 slice133.down.2.2.2.2.2.2.2.1 slice134.down.2.2.2.2.2.2.2.1 slice140.down.2.2.2.2.2.2.2.1 slice141.down.2.2.2.2.2.2.2.1 slice142.down.2.2.2.2.2.2.2.1 slice143.down.2.2.2.2.2.2.2.1 slice144.down.2.2.2.2.2.2.2.1
    slice200.down.2.2.2.2.2.2.2.1 slice201.down.2.2.2.2.2.2.2.1 slice202.down.2.2.2.2.2.2.2.1 slice203.down.2.2.2.2.2.2.2.1 slice204.down.2.2.2.2.2.2.2.1 slice210.down.2.2.2.2.2.2.2.1 slice211.down.2.2.2.2.2.2.2.1 slice212.down.2.2.2.2.2.2.2.1 slice213.down.2.2.2.2.2.2.2.1 slice214.down.2.2.2.2.2.2.2.1 slice220.down.2.2.2.2.2.2.2.1 slice221.down.2.2.2.2.2.2.2.1 slice222.down.2.2.2.2.2.2.2.1 slice223.down.2.2.2.2.2.2.2.1 slice224.down.2.2.2.2.2.2.2.1 slice230.down.2.2.2.2.2.2.2.1 slice231.down.2.2.2.2.2.2.2.1 slice232.down.2.2.2.2.2.2.2.1 slice233.down.2.2.2.2.2.2.2.1 slice234.down.2.2.2.2.2.2.2.1 slice240.down.2.2.2.2.2.2.2.1 slice241.down.2.2.2.2.2.2.2.1 slice242.down.2.2.2.2.2.2.2.1 slice243.down.2.2.2.2.2.2.2.1 slice244.down.2.2.2.2.2.2.2.1
    slice300.down.2.2.2.2.2.2.2.1 slice301.down.2.2.2.2.2.2.2.1 slice302.down.2.2.2.2.2.2.2.1 slice303.down.2.2.2.2.2.2.2.1 slice304.down.2.2.2.2.2.2.2.1 slice310.down.2.2.2.2.2.2.2.1 slice311.down.2.2.2.2.2.2.2.1 slice312.down.2.2.2.2.2.2.2.1 slice313.down.2.2.2.2.2.2.2.1 slice314.down.2.2.2.2.2.2.2.1 slice320.down.2.2.2.2.2.2.2.1 slice321.down.2.2.2.2.2.2.2.1 slice322.down.2.2.2.2.2.2.2.1 slice323.down.2.2.2.2.2.2.2.1 slice324.down.2.2.2.2.2.2.2.1 slice330.down.2.2.2.2.2.2.2.1 slice331.down.2.2.2.2.2.2.2.1 slice332.down.2.2.2.2.2.2.2.1 slice333.down.2.2.2.2.2.2.2.1 slice334.down.2.2.2.2.2.2.2.1 slice340.down.2.2.2.2.2.2.2.1 slice341.down.2.2.2.2.2.2.2.1 slice342.down.2.2.2.2.2.2.2.1 slice343.down.2.2.2.2.2.2.2.1 slice344.down.2.2.2.2.2.2.2.1
    slice400.down.2.2.2.2.2.2.2.1 slice401.down.2.2.2.2.2.2.2.1 slice402.down.2.2.2.2.2.2.2.1 slice403.down.2.2.2.2.2.2.2.1 slice404.down.2.2.2.2.2.2.2.1 slice410.down.2.2.2.2.2.2.2.1 slice411.down.2.2.2.2.2.2.2.1 slice412.down.2.2.2.2.2.2.2.1 slice413.down.2.2.2.2.2.2.2.1 slice414.down.2.2.2.2.2.2.2.1 slice420.down.2.2.2.2.2.2.2.1 slice421.down.2.2.2.2.2.2.2.1 slice422.down.2.2.2.2.2.2.2.1 slice423.down.2.2.2.2.2.2.2.1 slice424.down.2.2.2.2.2.2.2.1 slice430.down.2.2.2.2.2.2.2.1 slice431.down.2.2.2.2.2.2.2.1 slice432.down.2.2.2.2.2.2.2.1 slice433.down.2.2.2.2.2.2.2.1 slice434.down.2.2.2.2.2.2.2.1 slice440.down.2.2.2.2.2.2.2.1 slice441.down.2.2.2.2.2.2.2.1 slice442.down.2.2.2.2.2.2.2.1 slice443.down.2.2.2.2.2.2.2.1 slice444.down.2.2.2.2.2.2.2.1

theorem Sq2 : (∑ x ∈ R, if Pt x then 0 else q2 x) =
    ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else q2 x)
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    slice000.down.2.2.2.2.2.2.2.2.1 slice001.down.2.2.2.2.2.2.2.2.1 slice002.down.2.2.2.2.2.2.2.2.1 slice003.down.2.2.2.2.2.2.2.2.1 slice004.down.2.2.2.2.2.2.2.2.1 slice010.down.2.2.2.2.2.2.2.2.1 slice011.down.2.2.2.2.2.2.2.2.1 slice012.down.2.2.2.2.2.2.2.2.1 slice013.down.2.2.2.2.2.2.2.2.1 slice014.down.2.2.2.2.2.2.2.2.1 slice020.down.2.2.2.2.2.2.2.2.1 slice021.down.2.2.2.2.2.2.2.2.1 slice022.down.2.2.2.2.2.2.2.2.1 slice023.down.2.2.2.2.2.2.2.2.1 slice024.down.2.2.2.2.2.2.2.2.1 slice030.down.2.2.2.2.2.2.2.2.1 slice031.down.2.2.2.2.2.2.2.2.1 slice032.down.2.2.2.2.2.2.2.2.1 slice033.down.2.2.2.2.2.2.2.2.1 slice034.down.2.2.2.2.2.2.2.2.1 slice040.down.2.2.2.2.2.2.2.2.1 slice041.down.2.2.2.2.2.2.2.2.1 slice042.down.2.2.2.2.2.2.2.2.1 slice043.down.2.2.2.2.2.2.2.2.1 slice044.down.2.2.2.2.2.2.2.2.1
    slice100.down.2.2.2.2.2.2.2.2.1 slice101.down.2.2.2.2.2.2.2.2.1 slice102.down.2.2.2.2.2.2.2.2.1 slice103.down.2.2.2.2.2.2.2.2.1 slice104.down.2.2.2.2.2.2.2.2.1 slice110.down.2.2.2.2.2.2.2.2.1 slice111.down.2.2.2.2.2.2.2.2.1 slice112.down.2.2.2.2.2.2.2.2.1 slice113.down.2.2.2.2.2.2.2.2.1 slice114.down.2.2.2.2.2.2.2.2.1 slice120.down.2.2.2.2.2.2.2.2.1 slice121.down.2.2.2.2.2.2.2.2.1 slice122.down.2.2.2.2.2.2.2.2.1 slice123.down.2.2.2.2.2.2.2.2.1 slice124.down.2.2.2.2.2.2.2.2.1 slice130.down.2.2.2.2.2.2.2.2.1 slice131.down.2.2.2.2.2.2.2.2.1 slice132.down.2.2.2.2.2.2.2.2.1 slice133.down.2.2.2.2.2.2.2.2.1 slice134.down.2.2.2.2.2.2.2.2.1 slice140.down.2.2.2.2.2.2.2.2.1 slice141.down.2.2.2.2.2.2.2.2.1 slice142.down.2.2.2.2.2.2.2.2.1 slice143.down.2.2.2.2.2.2.2.2.1 slice144.down.2.2.2.2.2.2.2.2.1
    slice200.down.2.2.2.2.2.2.2.2.1 slice201.down.2.2.2.2.2.2.2.2.1 slice202.down.2.2.2.2.2.2.2.2.1 slice203.down.2.2.2.2.2.2.2.2.1 slice204.down.2.2.2.2.2.2.2.2.1 slice210.down.2.2.2.2.2.2.2.2.1 slice211.down.2.2.2.2.2.2.2.2.1 slice212.down.2.2.2.2.2.2.2.2.1 slice213.down.2.2.2.2.2.2.2.2.1 slice214.down.2.2.2.2.2.2.2.2.1 slice220.down.2.2.2.2.2.2.2.2.1 slice221.down.2.2.2.2.2.2.2.2.1 slice222.down.2.2.2.2.2.2.2.2.1 slice223.down.2.2.2.2.2.2.2.2.1 slice224.down.2.2.2.2.2.2.2.2.1 slice230.down.2.2.2.2.2.2.2.2.1 slice231.down.2.2.2.2.2.2.2.2.1 slice232.down.2.2.2.2.2.2.2.2.1 slice233.down.2.2.2.2.2.2.2.2.1 slice234.down.2.2.2.2.2.2.2.2.1 slice240.down.2.2.2.2.2.2.2.2.1 slice241.down.2.2.2.2.2.2.2.2.1 slice242.down.2.2.2.2.2.2.2.2.1 slice243.down.2.2.2.2.2.2.2.2.1 slice244.down.2.2.2.2.2.2.2.2.1
    slice300.down.2.2.2.2.2.2.2.2.1 slice301.down.2.2.2.2.2.2.2.2.1 slice302.down.2.2.2.2.2.2.2.2.1 slice303.down.2.2.2.2.2.2.2.2.1 slice304.down.2.2.2.2.2.2.2.2.1 slice310.down.2.2.2.2.2.2.2.2.1 slice311.down.2.2.2.2.2.2.2.2.1 slice312.down.2.2.2.2.2.2.2.2.1 slice313.down.2.2.2.2.2.2.2.2.1 slice314.down.2.2.2.2.2.2.2.2.1 slice320.down.2.2.2.2.2.2.2.2.1 slice321.down.2.2.2.2.2.2.2.2.1 slice322.down.2.2.2.2.2.2.2.2.1 slice323.down.2.2.2.2.2.2.2.2.1 slice324.down.2.2.2.2.2.2.2.2.1 slice330.down.2.2.2.2.2.2.2.2.1 slice331.down.2.2.2.2.2.2.2.2.1 slice332.down.2.2.2.2.2.2.2.2.1 slice333.down.2.2.2.2.2.2.2.2.1 slice334.down.2.2.2.2.2.2.2.2.1 slice340.down.2.2.2.2.2.2.2.2.1 slice341.down.2.2.2.2.2.2.2.2.1 slice342.down.2.2.2.2.2.2.2.2.1 slice343.down.2.2.2.2.2.2.2.2.1 slice344.down.2.2.2.2.2.2.2.2.1
    slice400.down.2.2.2.2.2.2.2.2.1 slice401.down.2.2.2.2.2.2.2.2.1 slice402.down.2.2.2.2.2.2.2.2.1 slice403.down.2.2.2.2.2.2.2.2.1 slice404.down.2.2.2.2.2.2.2.2.1 slice410.down.2.2.2.2.2.2.2.2.1 slice411.down.2.2.2.2.2.2.2.2.1 slice412.down.2.2.2.2.2.2.2.2.1 slice413.down.2.2.2.2.2.2.2.2.1 slice414.down.2.2.2.2.2.2.2.2.1 slice420.down.2.2.2.2.2.2.2.2.1 slice421.down.2.2.2.2.2.2.2.2.1 slice422.down.2.2.2.2.2.2.2.2.1 slice423.down.2.2.2.2.2.2.2.2.1 slice424.down.2.2.2.2.2.2.2.2.1 slice430.down.2.2.2.2.2.2.2.2.1 slice431.down.2.2.2.2.2.2.2.2.1 slice432.down.2.2.2.2.2.2.2.2.1 slice433.down.2.2.2.2.2.2.2.2.1 slice434.down.2.2.2.2.2.2.2.2.1 slice440.down.2.2.2.2.2.2.2.2.1 slice441.down.2.2.2.2.2.2.2.2.1 slice442.down.2.2.2.2.2.2.2.2.1 slice443.down.2.2.2.2.2.2.2.2.1 slice444.down.2.2.2.2.2.2.2.2.1

theorem Sq1 : (∑ x ∈ R, if Pt x then 0 else q1 x) =
    ((38 + 12 + 8 + 0 + 44) + (14 + 2 + 0 + 0 + 16) + (6 + 2 + 0 + 0 + 6) + (0 + 0 + 0 + 0 + 0) + (44 + 16 + 6 + 0 + 8)) +
      ((18 + 8 + 0 + 0 + 14) + (4 + 0 + 0 + 0 + 4) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (18 + 0 + 0 + 0 + 6)) +
      ((6 + 0 + 0 + 0 + 2) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (2 + 0 + 0 + 0 + 2)) +
      ((6 + 0 + 0 + 0 + 2) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (2 + 0 + 0 + 0 + 2)) +
      ((30 + 28 + 2 + 0 + 16) + (26 + 6 + 0 + 0 + 8) + (4 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (16 + 6 + 2 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else q1 x)
    38 12 8 0 44 14 2 0 0 16 6 2 0 0 6 0 0 0 0 0 44 16 6 0 8
    18 8 0 0 14 4 0 0 0 4 0 0 0 0 0 0 0 0 0 0 18 0 0 0 6
    6 0 0 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 0 0 2
    6 0 0 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 0 0 2
    30 28 2 0 16 26 6 0 0 8 4 0 0 0 0 0 0 0 0 0 16 6 2 0 0
    slice000.down.2.2.2.2.2.2.2.2.2.1 slice001.down.2.2.2.2.2.2.2.2.2.1 slice002.down.2.2.2.2.2.2.2.2.2.1 slice003.down.2.2.2.2.2.2.2.2.2.1 slice004.down.2.2.2.2.2.2.2.2.2.1 slice010.down.2.2.2.2.2.2.2.2.2.1 slice011.down.2.2.2.2.2.2.2.2.2.1 slice012.down.2.2.2.2.2.2.2.2.2.1 slice013.down.2.2.2.2.2.2.2.2.2.1 slice014.down.2.2.2.2.2.2.2.2.2.1 slice020.down.2.2.2.2.2.2.2.2.2.1 slice021.down.2.2.2.2.2.2.2.2.2.1 slice022.down.2.2.2.2.2.2.2.2.2.1 slice023.down.2.2.2.2.2.2.2.2.2.1 slice024.down.2.2.2.2.2.2.2.2.2.1 slice030.down.2.2.2.2.2.2.2.2.2.1 slice031.down.2.2.2.2.2.2.2.2.2.1 slice032.down.2.2.2.2.2.2.2.2.2.1 slice033.down.2.2.2.2.2.2.2.2.2.1 slice034.down.2.2.2.2.2.2.2.2.2.1 slice040.down.2.2.2.2.2.2.2.2.2.1 slice041.down.2.2.2.2.2.2.2.2.2.1 slice042.down.2.2.2.2.2.2.2.2.2.1 slice043.down.2.2.2.2.2.2.2.2.2.1 slice044.down.2.2.2.2.2.2.2.2.2.1
    slice100.down.2.2.2.2.2.2.2.2.2.1 slice101.down.2.2.2.2.2.2.2.2.2.1 slice102.down.2.2.2.2.2.2.2.2.2.1 slice103.down.2.2.2.2.2.2.2.2.2.1 slice104.down.2.2.2.2.2.2.2.2.2.1 slice110.down.2.2.2.2.2.2.2.2.2.1 slice111.down.2.2.2.2.2.2.2.2.2.1 slice112.down.2.2.2.2.2.2.2.2.2.1 slice113.down.2.2.2.2.2.2.2.2.2.1 slice114.down.2.2.2.2.2.2.2.2.2.1 slice120.down.2.2.2.2.2.2.2.2.2.1 slice121.down.2.2.2.2.2.2.2.2.2.1 slice122.down.2.2.2.2.2.2.2.2.2.1 slice123.down.2.2.2.2.2.2.2.2.2.1 slice124.down.2.2.2.2.2.2.2.2.2.1 slice130.down.2.2.2.2.2.2.2.2.2.1 slice131.down.2.2.2.2.2.2.2.2.2.1 slice132.down.2.2.2.2.2.2.2.2.2.1 slice133.down.2.2.2.2.2.2.2.2.2.1 slice134.down.2.2.2.2.2.2.2.2.2.1 slice140.down.2.2.2.2.2.2.2.2.2.1 slice141.down.2.2.2.2.2.2.2.2.2.1 slice142.down.2.2.2.2.2.2.2.2.2.1 slice143.down.2.2.2.2.2.2.2.2.2.1 slice144.down.2.2.2.2.2.2.2.2.2.1
    slice200.down.2.2.2.2.2.2.2.2.2.1 slice201.down.2.2.2.2.2.2.2.2.2.1 slice202.down.2.2.2.2.2.2.2.2.2.1 slice203.down.2.2.2.2.2.2.2.2.2.1 slice204.down.2.2.2.2.2.2.2.2.2.1 slice210.down.2.2.2.2.2.2.2.2.2.1 slice211.down.2.2.2.2.2.2.2.2.2.1 slice212.down.2.2.2.2.2.2.2.2.2.1 slice213.down.2.2.2.2.2.2.2.2.2.1 slice214.down.2.2.2.2.2.2.2.2.2.1 slice220.down.2.2.2.2.2.2.2.2.2.1 slice221.down.2.2.2.2.2.2.2.2.2.1 slice222.down.2.2.2.2.2.2.2.2.2.1 slice223.down.2.2.2.2.2.2.2.2.2.1 slice224.down.2.2.2.2.2.2.2.2.2.1 slice230.down.2.2.2.2.2.2.2.2.2.1 slice231.down.2.2.2.2.2.2.2.2.2.1 slice232.down.2.2.2.2.2.2.2.2.2.1 slice233.down.2.2.2.2.2.2.2.2.2.1 slice234.down.2.2.2.2.2.2.2.2.2.1 slice240.down.2.2.2.2.2.2.2.2.2.1 slice241.down.2.2.2.2.2.2.2.2.2.1 slice242.down.2.2.2.2.2.2.2.2.2.1 slice243.down.2.2.2.2.2.2.2.2.2.1 slice244.down.2.2.2.2.2.2.2.2.2.1
    slice300.down.2.2.2.2.2.2.2.2.2.1 slice301.down.2.2.2.2.2.2.2.2.2.1 slice302.down.2.2.2.2.2.2.2.2.2.1 slice303.down.2.2.2.2.2.2.2.2.2.1 slice304.down.2.2.2.2.2.2.2.2.2.1 slice310.down.2.2.2.2.2.2.2.2.2.1 slice311.down.2.2.2.2.2.2.2.2.2.1 slice312.down.2.2.2.2.2.2.2.2.2.1 slice313.down.2.2.2.2.2.2.2.2.2.1 slice314.down.2.2.2.2.2.2.2.2.2.1 slice320.down.2.2.2.2.2.2.2.2.2.1 slice321.down.2.2.2.2.2.2.2.2.2.1 slice322.down.2.2.2.2.2.2.2.2.2.1 slice323.down.2.2.2.2.2.2.2.2.2.1 slice324.down.2.2.2.2.2.2.2.2.2.1 slice330.down.2.2.2.2.2.2.2.2.2.1 slice331.down.2.2.2.2.2.2.2.2.2.1 slice332.down.2.2.2.2.2.2.2.2.2.1 slice333.down.2.2.2.2.2.2.2.2.2.1 slice334.down.2.2.2.2.2.2.2.2.2.1 slice340.down.2.2.2.2.2.2.2.2.2.1 slice341.down.2.2.2.2.2.2.2.2.2.1 slice342.down.2.2.2.2.2.2.2.2.2.1 slice343.down.2.2.2.2.2.2.2.2.2.1 slice344.down.2.2.2.2.2.2.2.2.2.1
    slice400.down.2.2.2.2.2.2.2.2.2.1 slice401.down.2.2.2.2.2.2.2.2.2.1 slice402.down.2.2.2.2.2.2.2.2.2.1 slice403.down.2.2.2.2.2.2.2.2.2.1 slice404.down.2.2.2.2.2.2.2.2.2.1 slice410.down.2.2.2.2.2.2.2.2.2.1 slice411.down.2.2.2.2.2.2.2.2.2.1 slice412.down.2.2.2.2.2.2.2.2.2.1 slice413.down.2.2.2.2.2.2.2.2.2.1 slice414.down.2.2.2.2.2.2.2.2.2.1 slice420.down.2.2.2.2.2.2.2.2.2.1 slice421.down.2.2.2.2.2.2.2.2.2.1 slice422.down.2.2.2.2.2.2.2.2.2.1 slice423.down.2.2.2.2.2.2.2.2.2.1 slice424.down.2.2.2.2.2.2.2.2.2.1 slice430.down.2.2.2.2.2.2.2.2.2.1 slice431.down.2.2.2.2.2.2.2.2.2.1 slice432.down.2.2.2.2.2.2.2.2.2.1 slice433.down.2.2.2.2.2.2.2.2.2.1 slice434.down.2.2.2.2.2.2.2.2.2.1 slice440.down.2.2.2.2.2.2.2.2.2.1 slice441.down.2.2.2.2.2.2.2.2.2.1 slice442.down.2.2.2.2.2.2.2.2.2.1 slice443.down.2.2.2.2.2.2.2.2.2.1 slice444.down.2.2.2.2.2.2.2.2.2.1

theorem Sq0 : (∑ x ∈ R, if Pt x then 0 else q0 x) =
    ((282 + 146 + 104 + 44 + 180) + (152 + 68 + 28 + 16 + 88) + (96 + 38 + 12 + 6 + 34) + (44 + 16 + 6 + 0 + 8) + (182 + 84 + 36 + 8 + 8)) +
      ((152 + 80 + 22 + 14 + 72) + (64 + 12 + 4 + 4 + 26) + (28 + 0 + 0 + 0 + 6) + (18 + 0 + 0 + 0 + 6) + (78 + 18 + 8 + 6 + 6)) +
      ((80 + 32 + 4 + 2 + 30) + (34 + 6 + 0 + 0 + 8) + (6 + 0 + 0 + 0 + 2) + (2 + 0 + 0 + 0 + 2) + (26 + 10 + 4 + 2 + 2)) +
      ((80 + 32 + 4 + 2 + 30) + (34 + 6 + 0 + 0 + 8) + (6 + 0 + 0 + 0 + 2) + (2 + 0 + 0 + 0 + 2) + (26 + 10 + 4 + 2 + 2)) +
      ((130 + 118 + 28 + 16 + 16) + (110 + 44 + 10 + 8 + 8) + (36 + 6 + 2 + 0 + 0) + (16 + 6 + 2 + 0 + 0) + (16 + 6 + 2 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else q0 x)
    282 146 104 44 180 152 68 28 16 88 96 38 12 6 34 44 16 6 0 8 182 84 36 8 8
    152 80 22 14 72 64 12 4 4 26 28 0 0 0 6 18 0 0 0 6 78 18 8 6 6
    80 32 4 2 30 34 6 0 0 8 6 0 0 0 2 2 0 0 0 2 26 10 4 2 2
    80 32 4 2 30 34 6 0 0 8 6 0 0 0 2 2 0 0 0 2 26 10 4 2 2
    130 118 28 16 16 110 44 10 8 8 36 6 2 0 0 16 6 2 0 0 16 6 2 0 0
    slice000.down.2.2.2.2.2.2.2.2.2.2.1 slice001.down.2.2.2.2.2.2.2.2.2.2.1 slice002.down.2.2.2.2.2.2.2.2.2.2.1 slice003.down.2.2.2.2.2.2.2.2.2.2.1 slice004.down.2.2.2.2.2.2.2.2.2.2.1 slice010.down.2.2.2.2.2.2.2.2.2.2.1 slice011.down.2.2.2.2.2.2.2.2.2.2.1 slice012.down.2.2.2.2.2.2.2.2.2.2.1 slice013.down.2.2.2.2.2.2.2.2.2.2.1 slice014.down.2.2.2.2.2.2.2.2.2.2.1 slice020.down.2.2.2.2.2.2.2.2.2.2.1 slice021.down.2.2.2.2.2.2.2.2.2.2.1 slice022.down.2.2.2.2.2.2.2.2.2.2.1 slice023.down.2.2.2.2.2.2.2.2.2.2.1 slice024.down.2.2.2.2.2.2.2.2.2.2.1 slice030.down.2.2.2.2.2.2.2.2.2.2.1 slice031.down.2.2.2.2.2.2.2.2.2.2.1 slice032.down.2.2.2.2.2.2.2.2.2.2.1 slice033.down.2.2.2.2.2.2.2.2.2.2.1 slice034.down.2.2.2.2.2.2.2.2.2.2.1 slice040.down.2.2.2.2.2.2.2.2.2.2.1 slice041.down.2.2.2.2.2.2.2.2.2.2.1 slice042.down.2.2.2.2.2.2.2.2.2.2.1 slice043.down.2.2.2.2.2.2.2.2.2.2.1 slice044.down.2.2.2.2.2.2.2.2.2.2.1
    slice100.down.2.2.2.2.2.2.2.2.2.2.1 slice101.down.2.2.2.2.2.2.2.2.2.2.1 slice102.down.2.2.2.2.2.2.2.2.2.2.1 slice103.down.2.2.2.2.2.2.2.2.2.2.1 slice104.down.2.2.2.2.2.2.2.2.2.2.1 slice110.down.2.2.2.2.2.2.2.2.2.2.1 slice111.down.2.2.2.2.2.2.2.2.2.2.1 slice112.down.2.2.2.2.2.2.2.2.2.2.1 slice113.down.2.2.2.2.2.2.2.2.2.2.1 slice114.down.2.2.2.2.2.2.2.2.2.2.1 slice120.down.2.2.2.2.2.2.2.2.2.2.1 slice121.down.2.2.2.2.2.2.2.2.2.2.1 slice122.down.2.2.2.2.2.2.2.2.2.2.1 slice123.down.2.2.2.2.2.2.2.2.2.2.1 slice124.down.2.2.2.2.2.2.2.2.2.2.1 slice130.down.2.2.2.2.2.2.2.2.2.2.1 slice131.down.2.2.2.2.2.2.2.2.2.2.1 slice132.down.2.2.2.2.2.2.2.2.2.2.1 slice133.down.2.2.2.2.2.2.2.2.2.2.1 slice134.down.2.2.2.2.2.2.2.2.2.2.1 slice140.down.2.2.2.2.2.2.2.2.2.2.1 slice141.down.2.2.2.2.2.2.2.2.2.2.1 slice142.down.2.2.2.2.2.2.2.2.2.2.1 slice143.down.2.2.2.2.2.2.2.2.2.2.1 slice144.down.2.2.2.2.2.2.2.2.2.2.1
    slice200.down.2.2.2.2.2.2.2.2.2.2.1 slice201.down.2.2.2.2.2.2.2.2.2.2.1 slice202.down.2.2.2.2.2.2.2.2.2.2.1 slice203.down.2.2.2.2.2.2.2.2.2.2.1 slice204.down.2.2.2.2.2.2.2.2.2.2.1 slice210.down.2.2.2.2.2.2.2.2.2.2.1 slice211.down.2.2.2.2.2.2.2.2.2.2.1 slice212.down.2.2.2.2.2.2.2.2.2.2.1 slice213.down.2.2.2.2.2.2.2.2.2.2.1 slice214.down.2.2.2.2.2.2.2.2.2.2.1 slice220.down.2.2.2.2.2.2.2.2.2.2.1 slice221.down.2.2.2.2.2.2.2.2.2.2.1 slice222.down.2.2.2.2.2.2.2.2.2.2.1 slice223.down.2.2.2.2.2.2.2.2.2.2.1 slice224.down.2.2.2.2.2.2.2.2.2.2.1 slice230.down.2.2.2.2.2.2.2.2.2.2.1 slice231.down.2.2.2.2.2.2.2.2.2.2.1 slice232.down.2.2.2.2.2.2.2.2.2.2.1 slice233.down.2.2.2.2.2.2.2.2.2.2.1 slice234.down.2.2.2.2.2.2.2.2.2.2.1 slice240.down.2.2.2.2.2.2.2.2.2.2.1 slice241.down.2.2.2.2.2.2.2.2.2.2.1 slice242.down.2.2.2.2.2.2.2.2.2.2.1 slice243.down.2.2.2.2.2.2.2.2.2.2.1 slice244.down.2.2.2.2.2.2.2.2.2.2.1
    slice300.down.2.2.2.2.2.2.2.2.2.2.1 slice301.down.2.2.2.2.2.2.2.2.2.2.1 slice302.down.2.2.2.2.2.2.2.2.2.2.1 slice303.down.2.2.2.2.2.2.2.2.2.2.1 slice304.down.2.2.2.2.2.2.2.2.2.2.1 slice310.down.2.2.2.2.2.2.2.2.2.2.1 slice311.down.2.2.2.2.2.2.2.2.2.2.1 slice312.down.2.2.2.2.2.2.2.2.2.2.1 slice313.down.2.2.2.2.2.2.2.2.2.2.1 slice314.down.2.2.2.2.2.2.2.2.2.2.1 slice320.down.2.2.2.2.2.2.2.2.2.2.1 slice321.down.2.2.2.2.2.2.2.2.2.2.1 slice322.down.2.2.2.2.2.2.2.2.2.2.1 slice323.down.2.2.2.2.2.2.2.2.2.2.1 slice324.down.2.2.2.2.2.2.2.2.2.2.1 slice330.down.2.2.2.2.2.2.2.2.2.2.1 slice331.down.2.2.2.2.2.2.2.2.2.2.1 slice332.down.2.2.2.2.2.2.2.2.2.2.1 slice333.down.2.2.2.2.2.2.2.2.2.2.1 slice334.down.2.2.2.2.2.2.2.2.2.2.1 slice340.down.2.2.2.2.2.2.2.2.2.2.1 slice341.down.2.2.2.2.2.2.2.2.2.2.1 slice342.down.2.2.2.2.2.2.2.2.2.2.1 slice343.down.2.2.2.2.2.2.2.2.2.2.1 slice344.down.2.2.2.2.2.2.2.2.2.2.1
    slice400.down.2.2.2.2.2.2.2.2.2.2.1 slice401.down.2.2.2.2.2.2.2.2.2.2.1 slice402.down.2.2.2.2.2.2.2.2.2.2.1 slice403.down.2.2.2.2.2.2.2.2.2.2.1 slice404.down.2.2.2.2.2.2.2.2.2.2.1 slice410.down.2.2.2.2.2.2.2.2.2.2.1 slice411.down.2.2.2.2.2.2.2.2.2.2.1 slice412.down.2.2.2.2.2.2.2.2.2.2.1 slice413.down.2.2.2.2.2.2.2.2.2.2.1 slice414.down.2.2.2.2.2.2.2.2.2.2.1 slice420.down.2.2.2.2.2.2.2.2.2.2.1 slice421.down.2.2.2.2.2.2.2.2.2.2.1 slice422.down.2.2.2.2.2.2.2.2.2.2.1 slice423.down.2.2.2.2.2.2.2.2.2.2.1 slice424.down.2.2.2.2.2.2.2.2.2.2.1 slice430.down.2.2.2.2.2.2.2.2.2.2.1 slice431.down.2.2.2.2.2.2.2.2.2.2.1 slice432.down.2.2.2.2.2.2.2.2.2.2.1 slice433.down.2.2.2.2.2.2.2.2.2.2.1 slice434.down.2.2.2.2.2.2.2.2.2.2.1 slice440.down.2.2.2.2.2.2.2.2.2.2.1 slice441.down.2.2.2.2.2.2.2.2.2.2.1 slice442.down.2.2.2.2.2.2.2.2.2.2.1 slice443.down.2.2.2.2.2.2.2.2.2.2.1 slice444.down.2.2.2.2.2.2.2.2.2.2.1

theorem Sr1 : (∑ x ∈ R, if Pt x then 0 else r1 x) =
    ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else r1 x)
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    slice000.down.2.2.2.2.2.2.2.2.2.2.2.1 slice001.down.2.2.2.2.2.2.2.2.2.2.2.1 slice002.down.2.2.2.2.2.2.2.2.2.2.2.1 slice003.down.2.2.2.2.2.2.2.2.2.2.2.1 slice004.down.2.2.2.2.2.2.2.2.2.2.2.1 slice010.down.2.2.2.2.2.2.2.2.2.2.2.1 slice011.down.2.2.2.2.2.2.2.2.2.2.2.1 slice012.down.2.2.2.2.2.2.2.2.2.2.2.1 slice013.down.2.2.2.2.2.2.2.2.2.2.2.1 slice014.down.2.2.2.2.2.2.2.2.2.2.2.1 slice020.down.2.2.2.2.2.2.2.2.2.2.2.1 slice021.down.2.2.2.2.2.2.2.2.2.2.2.1 slice022.down.2.2.2.2.2.2.2.2.2.2.2.1 slice023.down.2.2.2.2.2.2.2.2.2.2.2.1 slice024.down.2.2.2.2.2.2.2.2.2.2.2.1 slice030.down.2.2.2.2.2.2.2.2.2.2.2.1 slice031.down.2.2.2.2.2.2.2.2.2.2.2.1 slice032.down.2.2.2.2.2.2.2.2.2.2.2.1 slice033.down.2.2.2.2.2.2.2.2.2.2.2.1 slice034.down.2.2.2.2.2.2.2.2.2.2.2.1 slice040.down.2.2.2.2.2.2.2.2.2.2.2.1 slice041.down.2.2.2.2.2.2.2.2.2.2.2.1 slice042.down.2.2.2.2.2.2.2.2.2.2.2.1 slice043.down.2.2.2.2.2.2.2.2.2.2.2.1 slice044.down.2.2.2.2.2.2.2.2.2.2.2.1
    slice100.down.2.2.2.2.2.2.2.2.2.2.2.1 slice101.down.2.2.2.2.2.2.2.2.2.2.2.1 slice102.down.2.2.2.2.2.2.2.2.2.2.2.1 slice103.down.2.2.2.2.2.2.2.2.2.2.2.1 slice104.down.2.2.2.2.2.2.2.2.2.2.2.1 slice110.down.2.2.2.2.2.2.2.2.2.2.2.1 slice111.down.2.2.2.2.2.2.2.2.2.2.2.1 slice112.down.2.2.2.2.2.2.2.2.2.2.2.1 slice113.down.2.2.2.2.2.2.2.2.2.2.2.1 slice114.down.2.2.2.2.2.2.2.2.2.2.2.1 slice120.down.2.2.2.2.2.2.2.2.2.2.2.1 slice121.down.2.2.2.2.2.2.2.2.2.2.2.1 slice122.down.2.2.2.2.2.2.2.2.2.2.2.1 slice123.down.2.2.2.2.2.2.2.2.2.2.2.1 slice124.down.2.2.2.2.2.2.2.2.2.2.2.1 slice130.down.2.2.2.2.2.2.2.2.2.2.2.1 slice131.down.2.2.2.2.2.2.2.2.2.2.2.1 slice132.down.2.2.2.2.2.2.2.2.2.2.2.1 slice133.down.2.2.2.2.2.2.2.2.2.2.2.1 slice134.down.2.2.2.2.2.2.2.2.2.2.2.1 slice140.down.2.2.2.2.2.2.2.2.2.2.2.1 slice141.down.2.2.2.2.2.2.2.2.2.2.2.1 slice142.down.2.2.2.2.2.2.2.2.2.2.2.1 slice143.down.2.2.2.2.2.2.2.2.2.2.2.1 slice144.down.2.2.2.2.2.2.2.2.2.2.2.1
    slice200.down.2.2.2.2.2.2.2.2.2.2.2.1 slice201.down.2.2.2.2.2.2.2.2.2.2.2.1 slice202.down.2.2.2.2.2.2.2.2.2.2.2.1 slice203.down.2.2.2.2.2.2.2.2.2.2.2.1 slice204.down.2.2.2.2.2.2.2.2.2.2.2.1 slice210.down.2.2.2.2.2.2.2.2.2.2.2.1 slice211.down.2.2.2.2.2.2.2.2.2.2.2.1 slice212.down.2.2.2.2.2.2.2.2.2.2.2.1 slice213.down.2.2.2.2.2.2.2.2.2.2.2.1 slice214.down.2.2.2.2.2.2.2.2.2.2.2.1 slice220.down.2.2.2.2.2.2.2.2.2.2.2.1 slice221.down.2.2.2.2.2.2.2.2.2.2.2.1 slice222.down.2.2.2.2.2.2.2.2.2.2.2.1 slice223.down.2.2.2.2.2.2.2.2.2.2.2.1 slice224.down.2.2.2.2.2.2.2.2.2.2.2.1 slice230.down.2.2.2.2.2.2.2.2.2.2.2.1 slice231.down.2.2.2.2.2.2.2.2.2.2.2.1 slice232.down.2.2.2.2.2.2.2.2.2.2.2.1 slice233.down.2.2.2.2.2.2.2.2.2.2.2.1 slice234.down.2.2.2.2.2.2.2.2.2.2.2.1 slice240.down.2.2.2.2.2.2.2.2.2.2.2.1 slice241.down.2.2.2.2.2.2.2.2.2.2.2.1 slice242.down.2.2.2.2.2.2.2.2.2.2.2.1 slice243.down.2.2.2.2.2.2.2.2.2.2.2.1 slice244.down.2.2.2.2.2.2.2.2.2.2.2.1
    slice300.down.2.2.2.2.2.2.2.2.2.2.2.1 slice301.down.2.2.2.2.2.2.2.2.2.2.2.1 slice302.down.2.2.2.2.2.2.2.2.2.2.2.1 slice303.down.2.2.2.2.2.2.2.2.2.2.2.1 slice304.down.2.2.2.2.2.2.2.2.2.2.2.1 slice310.down.2.2.2.2.2.2.2.2.2.2.2.1 slice311.down.2.2.2.2.2.2.2.2.2.2.2.1 slice312.down.2.2.2.2.2.2.2.2.2.2.2.1 slice313.down.2.2.2.2.2.2.2.2.2.2.2.1 slice314.down.2.2.2.2.2.2.2.2.2.2.2.1 slice320.down.2.2.2.2.2.2.2.2.2.2.2.1 slice321.down.2.2.2.2.2.2.2.2.2.2.2.1 slice322.down.2.2.2.2.2.2.2.2.2.2.2.1 slice323.down.2.2.2.2.2.2.2.2.2.2.2.1 slice324.down.2.2.2.2.2.2.2.2.2.2.2.1 slice330.down.2.2.2.2.2.2.2.2.2.2.2.1 slice331.down.2.2.2.2.2.2.2.2.2.2.2.1 slice332.down.2.2.2.2.2.2.2.2.2.2.2.1 slice333.down.2.2.2.2.2.2.2.2.2.2.2.1 slice334.down.2.2.2.2.2.2.2.2.2.2.2.1 slice340.down.2.2.2.2.2.2.2.2.2.2.2.1 slice341.down.2.2.2.2.2.2.2.2.2.2.2.1 slice342.down.2.2.2.2.2.2.2.2.2.2.2.1 slice343.down.2.2.2.2.2.2.2.2.2.2.2.1 slice344.down.2.2.2.2.2.2.2.2.2.2.2.1
    slice400.down.2.2.2.2.2.2.2.2.2.2.2.1 slice401.down.2.2.2.2.2.2.2.2.2.2.2.1 slice402.down.2.2.2.2.2.2.2.2.2.2.2.1 slice403.down.2.2.2.2.2.2.2.2.2.2.2.1 slice404.down.2.2.2.2.2.2.2.2.2.2.2.1 slice410.down.2.2.2.2.2.2.2.2.2.2.2.1 slice411.down.2.2.2.2.2.2.2.2.2.2.2.1 slice412.down.2.2.2.2.2.2.2.2.2.2.2.1 slice413.down.2.2.2.2.2.2.2.2.2.2.2.1 slice414.down.2.2.2.2.2.2.2.2.2.2.2.1 slice420.down.2.2.2.2.2.2.2.2.2.2.2.1 slice421.down.2.2.2.2.2.2.2.2.2.2.2.1 slice422.down.2.2.2.2.2.2.2.2.2.2.2.1 slice423.down.2.2.2.2.2.2.2.2.2.2.2.1 slice424.down.2.2.2.2.2.2.2.2.2.2.2.1 slice430.down.2.2.2.2.2.2.2.2.2.2.2.1 slice431.down.2.2.2.2.2.2.2.2.2.2.2.1 slice432.down.2.2.2.2.2.2.2.2.2.2.2.1 slice433.down.2.2.2.2.2.2.2.2.2.2.2.1 slice434.down.2.2.2.2.2.2.2.2.2.2.2.1 slice440.down.2.2.2.2.2.2.2.2.2.2.2.1 slice441.down.2.2.2.2.2.2.2.2.2.2.2.1 slice442.down.2.2.2.2.2.2.2.2.2.2.2.1 slice443.down.2.2.2.2.2.2.2.2.2.2.2.1 slice444.down.2.2.2.2.2.2.2.2.2.2.2.1

theorem Sr0 : (∑ x ∈ R, if Pt x then 0 else r0 x) =
    ((346 + 116 + 82 + 0 + 420) + (136 + 20 + 0 + 0 + 158) + (62 + 22 + 0 + 0 + 62) + (0 + 0 + 0 + 0 + 0) + (420 + 156 + 64 + 0 + 72)) +
      ((168 + 82 + 0 + 0 + 132) + (40 + 0 + 0 + 0 + 42) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (174 + 0 + 0 + 0 + 58)) +
      ((60 + 0 + 0 + 0 + 20) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (20 + 0 + 0 + 0 + 20)) +
      ((66 + 0 + 0 + 0 + 22) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (22 + 0 + 0 + 0 + 22)) +
      ((290 + 280 + 22 + 0 + 160) + (262 + 62 + 0 + 0 + 80) + (44 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (156 + 62 + 22 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else r0 x)
    346 116 82 0 420 136 20 0 0 158 62 22 0 0 62 0 0 0 0 0 420 156 64 0 72
    168 82 0 0 132 40 0 0 0 42 0 0 0 0 0 0 0 0 0 0 174 0 0 0 58
    60 0 0 0 20 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 20 0 0 0 20
    66 0 0 0 22 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 22 0 0 0 22
    290 280 22 0 160 262 62 0 0 80 44 0 0 0 0 0 0 0 0 0 156 62 22 0 0
    slice000.down.2.2.2.2.2.2.2.2.2.2.2.2 slice001.down.2.2.2.2.2.2.2.2.2.2.2.2 slice002.down.2.2.2.2.2.2.2.2.2.2.2.2 slice003.down.2.2.2.2.2.2.2.2.2.2.2.2 slice004.down.2.2.2.2.2.2.2.2.2.2.2.2 slice010.down.2.2.2.2.2.2.2.2.2.2.2.2 slice011.down.2.2.2.2.2.2.2.2.2.2.2.2 slice012.down.2.2.2.2.2.2.2.2.2.2.2.2 slice013.down.2.2.2.2.2.2.2.2.2.2.2.2 slice014.down.2.2.2.2.2.2.2.2.2.2.2.2 slice020.down.2.2.2.2.2.2.2.2.2.2.2.2 slice021.down.2.2.2.2.2.2.2.2.2.2.2.2 slice022.down.2.2.2.2.2.2.2.2.2.2.2.2 slice023.down.2.2.2.2.2.2.2.2.2.2.2.2 slice024.down.2.2.2.2.2.2.2.2.2.2.2.2 slice030.down.2.2.2.2.2.2.2.2.2.2.2.2 slice031.down.2.2.2.2.2.2.2.2.2.2.2.2 slice032.down.2.2.2.2.2.2.2.2.2.2.2.2 slice033.down.2.2.2.2.2.2.2.2.2.2.2.2 slice034.down.2.2.2.2.2.2.2.2.2.2.2.2 slice040.down.2.2.2.2.2.2.2.2.2.2.2.2 slice041.down.2.2.2.2.2.2.2.2.2.2.2.2 slice042.down.2.2.2.2.2.2.2.2.2.2.2.2 slice043.down.2.2.2.2.2.2.2.2.2.2.2.2 slice044.down.2.2.2.2.2.2.2.2.2.2.2.2
    slice100.down.2.2.2.2.2.2.2.2.2.2.2.2 slice101.down.2.2.2.2.2.2.2.2.2.2.2.2 slice102.down.2.2.2.2.2.2.2.2.2.2.2.2 slice103.down.2.2.2.2.2.2.2.2.2.2.2.2 slice104.down.2.2.2.2.2.2.2.2.2.2.2.2 slice110.down.2.2.2.2.2.2.2.2.2.2.2.2 slice111.down.2.2.2.2.2.2.2.2.2.2.2.2 slice112.down.2.2.2.2.2.2.2.2.2.2.2.2 slice113.down.2.2.2.2.2.2.2.2.2.2.2.2 slice114.down.2.2.2.2.2.2.2.2.2.2.2.2 slice120.down.2.2.2.2.2.2.2.2.2.2.2.2 slice121.down.2.2.2.2.2.2.2.2.2.2.2.2 slice122.down.2.2.2.2.2.2.2.2.2.2.2.2 slice123.down.2.2.2.2.2.2.2.2.2.2.2.2 slice124.down.2.2.2.2.2.2.2.2.2.2.2.2 slice130.down.2.2.2.2.2.2.2.2.2.2.2.2 slice131.down.2.2.2.2.2.2.2.2.2.2.2.2 slice132.down.2.2.2.2.2.2.2.2.2.2.2.2 slice133.down.2.2.2.2.2.2.2.2.2.2.2.2 slice134.down.2.2.2.2.2.2.2.2.2.2.2.2 slice140.down.2.2.2.2.2.2.2.2.2.2.2.2 slice141.down.2.2.2.2.2.2.2.2.2.2.2.2 slice142.down.2.2.2.2.2.2.2.2.2.2.2.2 slice143.down.2.2.2.2.2.2.2.2.2.2.2.2 slice144.down.2.2.2.2.2.2.2.2.2.2.2.2
    slice200.down.2.2.2.2.2.2.2.2.2.2.2.2 slice201.down.2.2.2.2.2.2.2.2.2.2.2.2 slice202.down.2.2.2.2.2.2.2.2.2.2.2.2 slice203.down.2.2.2.2.2.2.2.2.2.2.2.2 slice204.down.2.2.2.2.2.2.2.2.2.2.2.2 slice210.down.2.2.2.2.2.2.2.2.2.2.2.2 slice211.down.2.2.2.2.2.2.2.2.2.2.2.2 slice212.down.2.2.2.2.2.2.2.2.2.2.2.2 slice213.down.2.2.2.2.2.2.2.2.2.2.2.2 slice214.down.2.2.2.2.2.2.2.2.2.2.2.2 slice220.down.2.2.2.2.2.2.2.2.2.2.2.2 slice221.down.2.2.2.2.2.2.2.2.2.2.2.2 slice222.down.2.2.2.2.2.2.2.2.2.2.2.2 slice223.down.2.2.2.2.2.2.2.2.2.2.2.2 slice224.down.2.2.2.2.2.2.2.2.2.2.2.2 slice230.down.2.2.2.2.2.2.2.2.2.2.2.2 slice231.down.2.2.2.2.2.2.2.2.2.2.2.2 slice232.down.2.2.2.2.2.2.2.2.2.2.2.2 slice233.down.2.2.2.2.2.2.2.2.2.2.2.2 slice234.down.2.2.2.2.2.2.2.2.2.2.2.2 slice240.down.2.2.2.2.2.2.2.2.2.2.2.2 slice241.down.2.2.2.2.2.2.2.2.2.2.2.2 slice242.down.2.2.2.2.2.2.2.2.2.2.2.2 slice243.down.2.2.2.2.2.2.2.2.2.2.2.2 slice244.down.2.2.2.2.2.2.2.2.2.2.2.2
    slice300.down.2.2.2.2.2.2.2.2.2.2.2.2 slice301.down.2.2.2.2.2.2.2.2.2.2.2.2 slice302.down.2.2.2.2.2.2.2.2.2.2.2.2 slice303.down.2.2.2.2.2.2.2.2.2.2.2.2 slice304.down.2.2.2.2.2.2.2.2.2.2.2.2 slice310.down.2.2.2.2.2.2.2.2.2.2.2.2 slice311.down.2.2.2.2.2.2.2.2.2.2.2.2 slice312.down.2.2.2.2.2.2.2.2.2.2.2.2 slice313.down.2.2.2.2.2.2.2.2.2.2.2.2 slice314.down.2.2.2.2.2.2.2.2.2.2.2.2 slice320.down.2.2.2.2.2.2.2.2.2.2.2.2 slice321.down.2.2.2.2.2.2.2.2.2.2.2.2 slice322.down.2.2.2.2.2.2.2.2.2.2.2.2 slice323.down.2.2.2.2.2.2.2.2.2.2.2.2 slice324.down.2.2.2.2.2.2.2.2.2.2.2.2 slice330.down.2.2.2.2.2.2.2.2.2.2.2.2 slice331.down.2.2.2.2.2.2.2.2.2.2.2.2 slice332.down.2.2.2.2.2.2.2.2.2.2.2.2 slice333.down.2.2.2.2.2.2.2.2.2.2.2.2 slice334.down.2.2.2.2.2.2.2.2.2.2.2.2 slice340.down.2.2.2.2.2.2.2.2.2.2.2.2 slice341.down.2.2.2.2.2.2.2.2.2.2.2.2 slice342.down.2.2.2.2.2.2.2.2.2.2.2.2 slice343.down.2.2.2.2.2.2.2.2.2.2.2.2 slice344.down.2.2.2.2.2.2.2.2.2.2.2.2
    slice400.down.2.2.2.2.2.2.2.2.2.2.2.2 slice401.down.2.2.2.2.2.2.2.2.2.2.2.2 slice402.down.2.2.2.2.2.2.2.2.2.2.2.2 slice403.down.2.2.2.2.2.2.2.2.2.2.2.2 slice404.down.2.2.2.2.2.2.2.2.2.2.2.2 slice410.down.2.2.2.2.2.2.2.2.2.2.2.2 slice411.down.2.2.2.2.2.2.2.2.2.2.2.2 slice412.down.2.2.2.2.2.2.2.2.2.2.2.2 slice413.down.2.2.2.2.2.2.2.2.2.2.2.2 slice414.down.2.2.2.2.2.2.2.2.2.2.2.2 slice420.down.2.2.2.2.2.2.2.2.2.2.2.2 slice421.down.2.2.2.2.2.2.2.2.2.2.2.2 slice422.down.2.2.2.2.2.2.2.2.2.2.2.2 slice423.down.2.2.2.2.2.2.2.2.2.2.2.2 slice424.down.2.2.2.2.2.2.2.2.2.2.2.2 slice430.down.2.2.2.2.2.2.2.2.2.2.2.2 slice431.down.2.2.2.2.2.2.2.2.2.2.2.2 slice432.down.2.2.2.2.2.2.2.2.2.2.2.2 slice433.down.2.2.2.2.2.2.2.2.2.2.2.2 slice434.down.2.2.2.2.2.2.2.2.2.2.2.2 slice440.down.2.2.2.2.2.2.2.2.2.2.2.2 slice441.down.2.2.2.2.2.2.2.2.2.2.2.2 slice442.down.2.2.2.2.2.2.2.2.2.2.2.2 slice443.down.2.2.2.2.2.2.2.2.2.2.2.2 slice444.down.2.2.2.2.2.2.2.2.2.2.2.2

/-- From the six pointwise identities to the identity between the sums, for any finite set. -/
theorem sum_lin {α : Type} (s : Finset α) (f r1' r0' q2' q1' q0' : α → ℕ) (N : ℕ)
    (hpt : ∀ x ∈ s, 2 * f x + r1' x * N + r0' x = q2' x * (N * N) + q1' x * N + q0' x) :
    2 * ∑ x ∈ s, f x + (∑ x ∈ s, r1' x) * N + ∑ x ∈ s, r0' x =
      (∑ x ∈ s, q2' x) * (N * N) + (∑ x ∈ s, q1' x) * N + ∑ x ∈ s, q0' x := by
  have key := sum_congr rfl hpt
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at key
  exact key

theorem bd_small (N S : ℕ) (hS : (∑ x ∈ R, if Pt x then 0 else FT x N) = S) : #(Bd N) = S :=
  (bad_card N).trans hS

/-- Twice the number of bad count vectors of sum `N`, for `N ≥ 7`. -/
theorem bd_eq (N : ℕ) (hN : 7 ≤ N) :
    2 * #(Bd N) + 0 * N + 4524 = 0 * (N * N) + 462 * N + 3394 := by
  obtain h | h | h | h | h : N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ 11 ≤ N := by omega
  · have h' : #(Bd N) =
        ((101 + 57 + 39 + 23 + 33) + (57 + 31 + 16 + 12 + 15) + (39 + 17 + 7 + 5 + 4) + (23 + 12 + 5 + 2 + 1) + (33 + 14 + 5 + 1 + 0)) +
      ((55 + 27 + 12 + 11 + 14) + (26 + 6 + 2 + 3 + 5) + (14 + 0 + 1 + 2 + 1) + (10 + 4 + 2 + 1 + 0) + (14 + 5 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((23 + 15 + 3 + 0 + 0) + (14 + 5 + 1 + 0 + 0) + (4 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 7 _ S7
    have hNN : N * N = 49 := by
      subst h
      norm_num
    omega
  · have h' : #(Bd N) =
        ((120 + 63 + 43 + 22 + 56) + (64 + 32 + 14 + 10 + 27) + (41 + 16 + 6 + 4 + 9) + (23 + 10 + 3 + 1 + 3) + (56 + 26 + 10 + 3 + 1)) +
      ((64 + 31 + 11 + 8 + 25) + (28 + 6 + 2 + 2 + 8) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 1 + 2 + 1) + (24 + 9 + 3 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((39 + 31 + 8 + 2 + 0) + (28 + 12 + 4 + 1 + 0) + (10 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 8 _ S8
    have hNN : N * N = 64 := by
      subst h
      norm_num
    omega
  · have h' : #(Bd N) =
        ((139 + 69 + 47 + 22 + 78) + (71 + 33 + 14 + 8 + 37) + (44 + 17 + 6 + 3 + 13) + (22 + 8 + 3 + 0 + 4) + (79 + 36 + 13 + 4 + 4)) +
      ((73 + 35 + 11 + 7 + 33) + (30 + 6 + 2 + 2 + 10) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (33 + 9 + 4 + 3 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((55 + 45 + 12 + 6 + 2) + (41 + 18 + 5 + 3 + 1) + (14 + 3 + 1 + 0 + 0) + (7 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 9 _ S9
    have hNN : N * N = 81 := by
      subst h
      norm_num
    omega
  · have h' : #(Bd N) =
        ((158 + 75 + 51 + 22 + 100) + (78 + 34 + 14 + 8 + 45) + (47 + 18 + 6 + 3 + 16) + (22 + 8 + 3 + 0 + 4) + (101 + 44 + 16 + 4 + 8)) +
      ((82 + 39 + 11 + 7 + 40) + (32 + 6 + 2 + 2 + 12) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (42 + 9 + 4 + 3 + 4)) +
      ((40 + 16 + 2 + 1 + 15) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (13 + 5 + 2 + 1 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((70 + 59 + 13 + 8 + 8) + (54 + 21 + 5 + 4 + 4) + (16 + 3 + 1 + 0 + 0) + (8 + 3 + 1 + 0 + 0) + (10 + 2 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 10 _ S10
    have hNN : N * N = 100 := by
      subst h
      norm_num
    omega
  · have hpt : ∀ x ∈ R, 2 * (if Pt x then 0 else FT x N) + (if Pt x then 0 else r1 x) * N +
        (if Pt x then 0 else r0 x) = (if Pt x then 0 else q2 x) * (N * N) +
        (if Pt x then 0 else q1 x) * N + (if Pt x then 0 else q0 x) := by
      intro x hx
      split_ifs with hP
      · omega
      · exact lin x hx hP N h
    have key := sum_lin R (fun x => if Pt x then 0 else FT x N) (fun x => if Pt x then 0 else r1 x)
      (fun x => if Pt x then 0 else r0 x) (fun x => if Pt x then 0 else q2 x)
      (fun x => if Pt x then 0 else q1 x) (fun x => if Pt x then 0 else q0 x) N hpt
    rw [Sq2, Sq1, Sq0, Sr1, Sr0] at key
    have hbc := bad_card N
    omega

/-- A value of the sequence from the number of bad count vectors of that sum. -/
theorem a_small (N C S : ℕ) (hC : (N + 6).choose 6 = C)
    (hS : (∑ x ∈ R, if Pt x then 0 else FT x N) = S) (n : ℕ) (hn : n + 3 = N) : a n + S = C := by
  subst hn
  have h1 := a_eq n
  have h2 := T_add_Bd (n + 3)
  have h3 := bd_small (n + 3) S hS
  omega

theorem av1 : (a 1 : ℤ) = 1 := by
  have hC : (4 + 6).choose 6 = 210 := by
    have hc := choose6 4
    omega
  have h := a_small 4 210 _ hC S4 1 rfl
  clear hC
  have h5 : a 1 = 1 :=
    Nat.add_right_cancel (h.trans (show (210 : ℕ) = 1 + (((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0))) by norm_num))
  exact_mod_cast h5

theorem av2 : (a 2 : ℤ) = 1 := by
  have hC : (5 + 6).choose 6 = 462 := by
    have hc := choose6 5
    omega
  have h := a_small 5 462 _ hC S5 2 rfl
  clear hC
  have h5 : a 2 = 1 :=
    Nat.add_right_cancel (h.trans (show (462 : ℕ) = 1 + (((56 + 35 + 20 + 10 + 5) + (35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0))) by norm_num))
  exact_mod_cast h5

theorem av3 : (a 3 : ℤ) = 136 := by
  have hC : (6 + 6).choose 6 = 924 := by
    have hc := choose6 6
    omega
  have h := a_small 6 924 _ hC S6 3 rfl
  clear hC
  have h5 : a 3 = 136 :=
    Nat.add_right_cancel (h.trans (show (924 : ℕ) = 136 + (((80 + 49 + 33 + 18 + 15) + (50 + 31 + 15 + 10 + 5) + (32 + 17 + 8 + 3 + 1) + (18 + 9 + 4 + 1 + 0) + (15 + 5 + 1 + 0 + 0)) +
      ((47 + 24 + 16 + 9 + 5) + (24 + 9 + 4 + 4 + 1) + (16 + 4 + 2 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 5 + 0 + 0 + 0) + (5 + 1 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0))) by norm_num))
  exact_mod_cast h5

/-- The closed form for `n ≥ 4`. -/
theorem a_closedZ (n : ℕ) (hn : 4 ≤ n) :
    720 * (a n : ℤ) =
      (n : ℤ) ^ 6 + 39 * (n : ℤ) ^ 5 + 625 * (n : ℤ) ^ 4 + 5265 * (n : ℤ) ^ 3 + 24574 * (n : ℤ) ^ 2 - 106104 * (n : ℤ) - 31680 := by
  have h1 := a_eq n
  have h2 := T_add_Bd (n + 3)
  have h3 := bd_eq (n + 3) (by omega)
  have h4 := choose6 (n + 3)
  have h1z : (a n : ℤ) = ((#(T (n + 3)) : ℕ) : ℤ) := by exact_mod_cast h1
  have h2z : ((#(T (n + 3)) : ℕ) : ℤ) + ((#(Bd (n + 3)) : ℕ) : ℤ) =
      (((n + 3 + 6).choose 6 : ℕ) : ℤ) := by exact_mod_cast h2
  have h3z : 2 * ((#(Bd (n + 3)) : ℕ) : ℤ) + 0 * ((n : ℤ) + 3) + 4524 =
      0 * (((n : ℤ) + 3) * ((n : ℤ) + 3)) + 462 * ((n : ℤ) + 3) + 3394 := by exact_mod_cast h3
  have h4z : 720 * (((n + 3 + 6).choose 6 : ℕ) : ℤ) =
      ((n : ℤ) + 3 + 1) * ((n : ℤ) + 3 + 2) * ((n : ℤ) + 3 + 3) * ((n : ℤ) + 3 + 4) * ((n : ℤ) + 3 + 5) * ((n : ℤ) + 3 + 6) := by exact_mod_cast h4
  linear_combination 720 * h1z + 720 * h2z + h4z - 360 * h3z

theorem av4 : (a 4 : ℤ) = 664 := by
  have := a_closedZ 4 (by norm_num)
  push_cast at this
  linarith

theorem av5 : (a 5 : ℤ) = 1720 := by
  have := a_closedZ 5 (by norm_num)
  push_cast at this
  linarith

theorem av6 : (a 6 : ℤ) = 3491 := by
  have := a_closedZ 6 (by norm_num)
  push_cast at this
  linarith

theorem av7 : (a 7 : ℤ) = 6263 := by
  have := a_closedZ 7 (by norm_num)
  push_cast at this
  linarith

theorem av8 : (a 8 : ℤ) = 10400 := by
  have := a_closedZ 8 (by norm_num)
  push_cast at this
  linarith

theorem av9 : (a 9 : ℤ) = 16357 := by
  have := a_closedZ 9 (by norm_num)
  push_cast at this
  linarith

theorem av10 : (a 10 : ℤ) = 24694 := by
  have := a_closedZ 10 (by norm_num)
  push_cast at this
  linarith

theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 21 * (a (n - 2) : ℤ) + 35 * (a (n - 3) : ℤ) - 35 * (a (n - 4) : ℤ) + 21 * (a (n - 5) : ℤ) - 7 * (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  have h0 := a_closedZ n (by omega)
  have h1 := a_closedZ (n - 1) (by omega)
  have h2 := a_closedZ (n - 2) (by omega)
  have h3 := a_closedZ (n - 3) (by omega)
  have h4 := a_closedZ (n - 4) (by omega)
  have h5 := a_closedZ (n - 5) (by omega)
  have h6 := a_closedZ (n - 6) (by omega)
  have h7 := a_closedZ (n - 7) (by omega)
  push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega] at h1 h2 h3 h4 h5 h6 h7
  linarith

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 7 : PowerSeries ℤ) =
      X * (1 - 6 * X + 150 * X ^ 2 - 302 * X ^ 3 - 72 * X ^ 4 + 649 * X ^ 5 - 548 * X ^ 6 + 60 * X ^ 7 + 102 * X ^ 8 - 33 * X ^ 9) := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
    with hA
  have hl : A * ((1 : PowerSeries ℤ) - X) ^ 7 =
      A - C (7 : ℤ) * (A * X ^ 1) + C (21 : ℤ) * (A * X ^ 2) - C (35 : ℤ) * (A * X ^ 3) + C (35 : ℤ) * (A * X ^ 4) - C (21 : ℤ) * (A * X ^ 5) + C (7 : ℤ) * (A * X ^ 6) - A * X ^ 7 := by
    simp only [map_ofNat]
    ring
  have hrhs : (X : PowerSeries ℤ) * (1 - 6 * X + 150 * X ^ 2 - 302 * X ^ 3 - 72 * X ^ 4 + 649 * X ^ 5 - 548 * X ^ 6 + 60 * X ^ 7 + 102 * X ^ 8 - 33 * X ^ 9) =
      C (1 : ℤ) * X ^ 1 - C (6 : ℤ) * X ^ 2 + C (150 : ℤ) * X ^ 3 - C (302 : ℤ) * X ^ 4 - C (72 : ℤ) * X ^ 5 + C (649 : ℤ) * X ^ 6 - C (548 : ℤ) * X ^ 7 + C (60 : ℤ) * X ^ 8 + C (102 : ℤ) * X ^ 9 - C (33 : ℤ) * X ^ 10 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hl, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp
  · norm_num [av1]
  · norm_num [av1, av2]
  · norm_num [av1, av2, av3]
  · norm_num [av1, av2, av3, av4]
  · norm_num [av1, av2, av3, av4, av5]
  · norm_num [av1, av2, av3, av4, av5, av6]
  · norm_num [av1, av2, av3, av4, av5, av6, av7]
  · norm_num [av1, av2, av3, av4, av5, av6, av7, av8]
  · norm_num [av2, av3, av4, av5, av6, av7, av8, av9]
  · norm_num [av3, av4, av5, av6, av7, av8, av9, av10]
  · simp only [show ¬ (j + 11 = 0) by omega, show 1 ≤ j + 11 by omega, show 2 ≤ j + 11 by omega,
      show 3 ≤ j + 11 by omega, show 4 ≤ j + 11 by omega, show 5 ≤ j + 11 by omega,
      show 6 ≤ j + 11 by omega, show 7 ≤ j + 11 by omega,
      show j + 11 - 1 = j + 10 by omega, show j + 11 - 2 = j + 9 by omega,
      show j + 11 - 3 = j + 8 by omega, show j + 11 - 4 = j + 7 by omega,
      show j + 11 - 5 = j + 6 by omega, show j + 11 - 6 = j + 5 by omega,
      show j + 11 - 7 = j + 4 by omega, show ¬ (j + 10 = 0) by omega,
      show ¬ (j + 9 = 0) by omega, show ¬ (j + 8 = 0) by omega,
      show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega,
      show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega,
      show ¬ (j + 11 = 1) by omega, show ¬ (j + 11 = 2) by omega,
      show ¬ (j + 11 = 3) by omega, show ¬ (j + 11 = 4) by omega,
      show ¬ (j + 11 = 5) by omega, show ¬ (j + 11 = 6) by omega,
      show ¬ (j + 11 = 7) by omega, show ¬ (j + 11 = 8) by omega,
      show ¬ (j + 11 = 9) by omega, show ¬ (j + 11 = 10) by omega, if_true, if_false]
    have h0 := a_closedZ (j + 11) (by omega)
    have h1 := a_closedZ (j + 10) (by omega)
    have h2 := a_closedZ (j + 9) (by omega)
    have h3 := a_closedZ (j + 8) (by omega)
    have h4 := a_closedZ (j + 7) (by omega)
    have h5 := a_closedZ (j + 6) (by omega)
    have h6 := a_closedZ (j + 5) (by omega)
    have h7 := a_closedZ (j + 4) (by omega)
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a183901.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
