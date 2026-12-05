import OMAStatements.S_oeis_a183899

/-!
Proof of Barker's conjectures for A183899 (nondecreasing arrangements of n+3 numbers in 0..4 with
each number being the sum mod 5 of three others).

* Whether the condition holds at a position `i` depends only on the value `f i` and on the five
  counts `cnt f w = #{k | f k = w}`: three other positions exist iff some values `x, y, z` with
  `x + y + z ≡ f i (mod 5)` fit into the counts together with `f i` (`E_iff`). In explicit form
  this is membership of a threshold vector in the table `tab` (`Qg_iff`), so
  `Good f ↔ Monotone f ∧ P' (cnt f)` (`good_iff`).
* A nondecreasing arrangement is determined by its counts, so the good arrangements of length `N`
  are in bijection with the count vectors `c : Fin 5 → ℕ` of sum `N` that satisfy `P'`
  (`card_good`). There are `C(N + 4, 4)` count vectors in all (`card_anti`).
* `P'` only sees each count capped at 4. The bad vectors are sorted by their capped pattern
  (`bad_card`); a bad pattern has at most two entries equal to 4 (`bad_facts`, a finite check), and
  then the number of vectors of sum `N` with that pattern is explicit (`fibK`). Summing up, there
  are exactly `10 N + 86` bad vectors for `N ≥ 7` (`bd_eq`), hence
  `24 a(n) = n^4 + 22 n^3 + 179 n^2 + 398 n - 1944` for `n ≥ 4`; directly, `a(1) = 1`, `a(2) = 5`,
  `a(3) = 66`.
* The recurrence and the generating function follow by comparing coefficients.

Controls proved from the definition: `a(1) = 1`, `a(2) = 5`, `a(3) = 66`, `a(4) = 174`,
`a(5) = 329`, `a(6) = 539`, `a(7) = 815`, `a(8) = 1169`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a183899 Finset

/-- Indicator of `v = w`. -/
def ind (v w : Fin 5) : ℕ := if v = w then 1 else 0

/-- The number of positions holding `w`. -/
def cnt {N : ℕ} (f : Fin N → Fin 5) (w : Fin 5) : ℕ := #{k | f k = w}

/-- The existential of the definition, at the position `i`. -/
def E {N : ℕ} (x : Fin N → Fin 5) (i : Fin N) : Prop :=
  ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
    ((x j₁ : ℕ) + (x j₂ : ℕ) + (x j₃ : ℕ)) % 5 = (x i : ℕ)

theorem good_iff_E {N : ℕ} (x : Fin N → Fin 5) : Good x ↔ Monotone x ∧ ∀ i, E x i := Iff.rfl

theorem fin5_cases : ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide

/-- Four distinct positions: the values there are counted with multiplicity. -/
theorem cnt_ge {N : ℕ} (f : Fin N → Fin 5) (i j₁ j₂ j₃ : Fin N) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i)
    (h3 : j₃ ≠ i) (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (w : Fin 5) :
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
theorem card_erase_ge {N : ℕ} (f : Fin N → Fin 5) (w : Fin 5) (s : Finset (Fin N))
    (hs : ∀ k ∈ s, f k = w) (a : Fin N) : #s ≤ #(s.erase a) + ind (f a) w := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h, ind, if_pos (hs a h)]
    have := card_pos.2 ⟨a, h⟩
    omega
  · rw [erase_eq_of_notMem h]
    omega

/-- Picking three other positions holding `x, y, z`, when the counts allow it. -/
theorem pick {N : ℕ} (f : Fin N → Fin 5) (i : Fin N) (x y z : Fin 5)
    (hs : ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 5 = (f i : ℕ))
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
def Qg (v : Fin 5) (c : Fin 5 → ℕ) : Prop :=
  ∃ x y z : Fin 5, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 5 = (v : ℕ) ∧
    ∀ w : Fin 5, ind v w + ind x w + ind y w + ind z w ≤ c w

/-- The existential at `i` holds iff the counts satisfy the condition for `f i`. -/
theorem E_iff {N : ℕ} (f : Fin N → Fin 5) (i : Fin N) : E f i ↔ Qg (f i) (cnt f) := by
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

theorem all_iff {N : ℕ} (f : Fin N → Fin 5) :
    (∀ i, Qg (f i) (cnt f)) ↔ ∀ v : Fin 5, 1 ≤ cnt f v → Qg v (cnt f) := by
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
modulo 5. -/
def tab : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0 => [(4, 0, 0, 0, 0), (2, 1, 0, 0, 1), (2, 0, 1, 1, 0), (1, 2, 0, 1, 0), (1, 1, 2, 0, 0),
      (1, 0, 1, 0, 2), (1, 0, 0, 2, 1)]
  | 1 => [(2, 2, 0, 0, 0), (1, 1, 1, 0, 1), (1, 1, 0, 2, 0), (0, 3, 0, 0, 1), (0, 2, 1, 1, 0),
      (0, 1, 3, 0, 0), (0, 1, 0, 1, 2)]
  | 2 => [(2, 0, 2, 0, 0), (1, 2, 1, 0, 0), (1, 0, 1, 1, 1), (0, 1, 2, 0, 1), (0, 1, 1, 2, 0),
      (0, 0, 3, 1, 0), (0, 0, 1, 0, 3)]
  | 3 => [(2, 0, 0, 2, 0), (1, 1, 1, 1, 0), (1, 0, 0, 1, 2), (0, 3, 0, 1, 0), (0, 1, 0, 2, 1),
      (0, 0, 2, 1, 1), (0, 0, 1, 3, 0)]
  | _ => [(2, 0, 0, 0, 2), (1, 1, 0, 1, 1), (1, 0, 2, 0, 1), (0, 2, 1, 0, 1), (0, 1, 0, 0, 3),
      (0, 0, 1, 1, 2), (0, 0, 0, 3, 1)]

/-- The condition at a position holding `v`, in terms of the five counts. -/
def Qe (v a b c d e : ℕ) : Prop :=
  ∃ t ∈ tab v, t.1 ≤ a ∧ t.2.1 ≤ b ∧ t.2.2.1 ≤ c ∧ t.2.2.2.1 ≤ d ∧ t.2.2.2.2 ≤ e

instance (v a b c d e : ℕ) : Decidable (Qe v a b c d e) :=
  inferInstanceAs (Decidable (∃ t ∈ tab v, t.1 ≤ a ∧ t.2.1 ≤ b ∧ t.2.2.1 ≤ c ∧ t.2.2.2.1 ≤ d ∧
    t.2.2.2.2 ≤ e))

/-- The whole arrangement is good when the condition holds for every value that occurs. -/
def P (a b c d e : ℕ) : Prop :=
  (1 ≤ a → Qe 0 a b c d e) ∧ (1 ≤ b → Qe 1 a b c d e) ∧ (1 ≤ c → Qe 2 a b c d e) ∧
    (1 ≤ d → Qe 3 a b c d e) ∧ (1 ≤ e → Qe 4 a b c d e)

instance (a b c d e : ℕ) : Decidable (P a b c d e) := inferInstanceAs (Decidable (_ ∧ _))

/-- The count vector of the multiset `{v, x, y, z}`. -/
def needT (v x y z : Fin 5) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (ind v 0 + ind x 0 + ind y 0 + ind z 0, ind v 1 + ind x 1 + ind y 1 + ind z 1,
    ind v 2 + ind x 2 + ind y 2 + ind z 2, ind v 3 + ind x 3 + ind y 3 + ind z 3,
    ind v 4 + ind x 4 + ind y 4 + ind z 4)

theorem key_fin : ∀ v x y z : Fin 5, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 5 = (v : ℕ) →
    needT v x y z ∈ tab (v : ℕ) := by
  decide +kernel

theorem tab_sound : ∀ v : Fin 5, ∀ t ∈ tab (v : ℕ), ∃ x y z : Fin 5,
    ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 5 = (v : ℕ) ∧ needT v x y z = t := by
  decide +kernel

theorem Qg_iff (v : Fin 5) (c : Fin 5 → ℕ) :
    Qg v c ↔ Qe (v : ℕ) (c 0) (c 1) (c 2) (c 3) (c 4) := by
  constructor
  · rintro ⟨x, y, z, hs, hw⟩
    exact ⟨needT v x y z, key_fin v x y z hs, hw 0, hw 1, hw 2, hw 3, hw 4⟩
  · rintro ⟨t, ht, h0, h1, h2, h3, h4⟩
    obtain ⟨x, y, z, hs, rfl⟩ := tab_sound v t ht
    refine ⟨x, y, z, hs, fun w => ?_⟩
    rcases fin5_cases w with rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4]

/-- `P` for a count function. -/
def P' (c : Fin 5 → ℕ) : Prop := P (c 0) (c 1) (c 2) (c 3) (c 4)

instance (c : Fin 5 → ℕ) : Decidable (P' c) := inferInstanceAs (Decidable (P _ _ _ _ _))

theorem P'_iff (c : Fin 5 → ℕ) : (∀ v : Fin 5, 1 ≤ c v → Qg v c) ↔ P' c := by
  unfold P' P
  constructor
  · intro h
    exact ⟨fun h0 => (Qg_iff 0 c).1 (h 0 h0), fun h1 => (Qg_iff 1 c).1 (h 1 h1),
      fun h2 => (Qg_iff 2 c).1 (h 2 h2), fun h3 => (Qg_iff 3 c).1 (h 3 h3),
      fun h4 => (Qg_iff 4 c).1 (h 4 h4)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ v hv
    rw [Qg_iff]
    rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl
    exacts [h0 hv, h1 hv, h2 hv, h3 hv, h4 hv]

/-- Whether an arrangement is good depends only on monotonicity and on the five counts. -/
theorem good_iff {N : ℕ} (f : Fin N → Fin 5) : Good f ↔ Monotone f ∧ P' (cnt f) := by
  rw [good_iff_E]
  exact and_congr Iff.rfl
    ((forall_congr' fun i => E_iff f i).trans ((all_iff f).trans (P'_iff (cnt f))))

theorem fin5_le0 : ∀ v : Fin 5, v ≤ 0 ↔ v = 0 := by decide
theorem fin5_le1 : ∀ v : Fin 5, v ≤ 1 ↔ v ≤ 0 ∨ v = 1 := by decide
theorem fin5_le2 : ∀ v : Fin 5, v ≤ 2 ↔ v ≤ 1 ∨ v = 2 := by decide
theorem fin5_le3 : ∀ v : Fin 5, v ≤ 3 ↔ v ≤ 2 ∨ v = 3 := by decide
theorem fin5_not_le3 : ∀ v : Fin 5, v = 4 ↔ ¬ v ≤ 3 := by decide
theorem fin5_ite : ∀ v : Fin 5,
    (if v ≤ 0 then 0 else if v ≤ 1 then 1 else if v ≤ 2 then 2 else if v ≤ 3 then 3 else 4) = v := by
  decide

theorem card_le_step {N : ℕ} (f : Fin N → Fin 5) (u v : Fin 5)
    (h : ∀ x : Fin 5, x ≤ v ↔ x ≤ u ∨ x = v) (hn : ¬ v ≤ u) :
    #{k | f k ≤ v} = #{k | f k ≤ u} + #{k | f k = v} := by
  rw [filter_congr (fun k _ => h (f k)), filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  intro k _ h1 h2
  rw [h2] at h1
  exact hn h1

/-- The cumulative counts in terms of the five counts. -/
theorem cum {N : ℕ} (f : Fin N → Fin 5) :
    #{k | f k ≤ 0} = cnt f 0 ∧ #{k | f k ≤ 1} = cnt f 0 + cnt f 1 ∧
      #{k | f k ≤ 2} = cnt f 0 + cnt f 1 + cnt f 2 ∧
      #{k | f k ≤ 3} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 ∧
      cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 = N := by
  have h0 : #{k | f k ≤ 0} = #{k | f k = 0} := by rw [filter_congr (fun k _ => fin5_le0 (f k))]
  have h1 := card_le_step f 0 1 fin5_le1 (by decide)
  have h2 := card_le_step f 1 2 fin5_le2 (by decide)
  have h3 := card_le_step f 2 3 fin5_le3 (by decide)
  have h4 : #{k | f k ≤ 3} + #{k | f k = 4} = N := by
    rw [filter_congr (fun k _ => fin5_not_le3 (f k)), card_filter_add_card_filter_not, card_univ,
      Fintype.card_fin]
  unfold cnt
  omega

/-- The arrangement with `c 0` zeros, then `c 1` ones, `c 2` twos, `c 3` threes, then fours. -/
def g (N : ℕ) (c : Fin 5 → ℕ) : Fin N → Fin 5 := fun k =>
  if (k : ℕ) < c 0 then 0 else if (k : ℕ) < c 0 + c 1 then 1
  else if (k : ℕ) < c 0 + c 1 + c 2 then 2 else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 then 3 else 4

theorem g_le (N : ℕ) (c : Fin 5 → ℕ) (k : Fin N) :
    (g N c k ≤ 0 ↔ (k : ℕ) < c 0) ∧ (g N c k ≤ 1 ↔ (k : ℕ) < c 0 + c 1) ∧
      (g N c k ≤ 2 ↔ (k : ℕ) < c 0 + c 1 + c 2) ∧
      (g N c k ≤ 3 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3) := by
  unfold g
  split_ifs with h0 h1 h2 h3
  all_goals
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
      ⟨fun h => ?_, fun h => ?_⟩⟩
    all_goals omega

theorem g_mono (N : ℕ) (c : Fin 5 → ℕ) : Monotone (g N c) := by
  intro k l hkl
  have hkl' : (k : ℕ) ≤ l := hkl
  unfold g
  split_ifs <;> first | decide | (exfalso; omega)

theorem card_g {N : ℕ} (c : Fin 5 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 = N) :
    #{k | g N c k ≤ 0} = c 0 ∧ #{k | g N c k ≤ 1} = c 0 + c 1 ∧
      #{k | g N c k ≤ 2} = c 0 + c 1 + c 2 ∧ #{k | g N c k ≤ 3} = c 0 + c 1 + c 2 + c 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [filter_congr (fun k _ => (g_le N c k).1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2), Fin.card_filter_val_lt]
    omega

theorem cnt_g {N : ℕ} (c : Fin 5 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 = N) :
    cnt (g N c) = c := by
  obtain ⟨a0, a1, a2, a3⟩ := card_g c hc
  obtain ⟨b0, b1, b2, b3, b4⟩ := cum (g N c)
  funext w
  rcases fin5_cases w with rfl | rfl | rfl | rfl | rfl <;> omega

theorem g_inv {N : ℕ} (f : Fin N → Fin 5) (hf : Monotone f) : g N (cnt f) = f := by
  obtain ⟨b0, b1, b2, b3, -⟩ := cum f
  funext k
  have h0 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (0 : Fin 5)) hf
  have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (1 : Fin 5)) hf
  have h2 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (2 : Fin 5)) hf
  have h3 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (3 : Fin 5)) hf
  unfold g
  rw [← b3, ← b2, ← b1, ← b0]
  simp only [h0, h1, h2, h3]
  exact fin5_ite (f k)

/-- The count vectors of the good arrangements of length `N`. -/
def T (N : ℕ) : Finset (Fin 5 → ℕ) := (Finset.Nat.antidiagonalTuple 5 N).filter (fun c => P' c)

/-- The count vectors of sum `N` that fail the condition. -/
def Bd (N : ℕ) : Finset (Fin 5 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 5 N).filter (fun c => ¬ P' c)

theorem mem_T (N : ℕ) (c : Fin 5 → ℕ) :
    c ∈ T N ↔ c 0 + c 1 + c 2 + c 3 + c 4 = N ∧ P' c := by
  rw [T, mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_five]

theorem card_good (N : ℕ) [DecidablePred (fun f : Fin N → Fin 5 => Good f)] :
    #(univ.filter (fun f : Fin N → Fin 5 => Good f)) = #(T N) := by
  apply card_nbij' (cnt (N := N)) (g N)
  · intro f hf
    rw [mem_coe, mem_filter] at hf
    obtain ⟨-, hP⟩ := (good_iff f).1 hf.2
    obtain ⟨-, -, -, -, b4⟩ := cum f
    rw [mem_coe, mem_T]
    exact ⟨b4, hP⟩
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
theorem card_anti (N : ℕ) : #(Finset.Nat.antidiagonalTuple 5 N) = (N + 4).choose 4 := by
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple N 5, ← Finset.map_sym_eq_piAntidiag,
    card_map, sym_univ, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have e : 5 + N - 1 = N + 4 := by omega
  rw [e]
  exact Nat.choose_symm_add

theorem T_add_Bd (N : ℕ) : #(T N) + #(Bd N) = (N + 4).choose 4 := by
  have h := card_filter_add_card_filter_not (s := Finset.Nat.antidiagonalTuple 5 N)
    (fun c : Fin 5 → ℕ => P' c)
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
    have h2 : 2 * (N + 3).choose 2 = (N + 2) * (N + 3) := choose2 (N + 1)
    show 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4)
    rw [h]
    linarith

theorem choose4 (N : ℕ) : 24 * (N + 4).choose 4 = (N + 1) * (N + 2) * (N + 3) * (N + 4) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 5).choose 4 = (N + 4).choose 3 + (N + 4).choose 4 :=
      Nat.choose_succ_succ' (N + 4) 3
    have h3 : 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4) := choose3 (N + 1)
    show 24 * (N + 5).choose 4 = (N + 2) * (N + 3) * (N + 4) * (N + 5)
    rw [h]
    linarith

/-- The count vectors of sum `N` whose counts capped at 4 are `t`. -/
def Fib (t : Fin 5 → ℕ) (N : ℕ) : Finset (Fin 5 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 5 N).filter (fun c => ∀ w, min (c w) 4 = t w)

theorem mem_Fib (t : Fin 5 → ℕ) (N : ℕ) (c : Fin 5 → ℕ) :
    c ∈ Fib t N ↔ ∑ w, c w = N ∧ ∀ w, min (c w) 4 = t w := by
  rw [Fib, mem_filter, Finset.Nat.mem_antidiagonalTuple]

theorem sum1 (c : Fin 5 → ℕ) (i : Fin 5) : ∑ w, c w = c i + ∑ w ∈ univ.erase i, c w :=
  (add_sum_erase univ c (mem_univ i)).symm

theorem sum2 (c : Fin 5 → ℕ) (i j : Fin 5) (hij : i ≠ j) :
    ∑ w, c w = c i + c j + ∑ w ∈ (univ.erase i).erase j, c w := by
  have h1 := add_sum_erase univ c (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) c (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  omega

theorem rest1_congr (c t : Fin 5 → ℕ) (i : Fin 5) (h : ∀ w, w ≠ i → c w = t w) :
    ∑ w ∈ univ.erase i, c w = ∑ w ∈ univ.erase i, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 hw).1)

theorem rest2_congr (c t : Fin 5 → ℕ) (i j : Fin 5) (h : ∀ w, w ≠ i → w ≠ j → c w = t w) :
    ∑ w ∈ (univ.erase i).erase j, c w = ∑ w ∈ (univ.erase i).erase j, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 (mem_erase.1 hw).2).1 (mem_erase.1 hw).1)

/-- No count reaches 4: the pattern is the vector itself. -/
theorem fib0 (t : Fin 5 → ℕ) (N : ℕ) (h : ∀ w, t w < 4) :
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
def cand1 (t : Fin 5 → ℕ) (i : Fin 5) (N : ℕ) : Fin 5 → ℕ :=
  fun w => if w = i then N + 4 - (∑ w, t w) else t w

/-- Exactly one count is capped: it is determined by the sum. -/
theorem fib1 (t : Fin 5 → ℕ) (N : ℕ) (i : Fin 5) (hi : t i = 4) (h : ∀ w, w ≠ i → t w < 4) :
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
def cand2 (t : Fin 5 → ℕ) (i j : Fin 5) (N u : ℕ) : Fin 5 → ℕ :=
  fun w => if w = i then 4 + u else if w = j then N + 4 - (∑ w, t w) - u else t w

/-- Exactly two counts are capped: one of them is free. -/
theorem fib2 (t : Fin 5 → ℕ) (N : ℕ) (i j : Fin 5) (hij : i ≠ j) (hi : t i = 4) (hj : t j = 4)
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

/-- The number of capped counts of a pattern. -/
def kf (t : Fin 5 → ℕ) : ℕ := #(univ.filter (fun w : Fin 5 => t w = 4))

/-- The number of vectors of sum `N` with pattern `t`, when at most two counts are capped. -/
def Fv (t : Fin 5 → ℕ) (N : ℕ) : ℕ :=
  if kf t = 0 then (if ∑ w, t w = N then 1 else 0)
  else if kf t = 1 then (if ∑ w, t w ≤ N then 1 else 0) else N + 1 - ∑ w, t w

theorem fibK (t : Fin 5 → ℕ) (N : ℕ) (h4 : ∀ w, t w ≤ 4) (hk : kf t ≤ 2) :
    #(Fib t N) = Fv t N := by
  have ne4 : ∀ w, t w ≠ 4 → t w < 4 := fun w hw => by have := h4 w; omega
  unfold Fv
  obtain h | h | h : kf t = 0 ∨ kf t = 1 ∨ kf t = 2 := by omega
  · rw [if_pos h]
    have h' : #(univ.filter (fun w : Fin 5 => t w = 4)) = 0 := h
    have h0 := filter_eq_empty_iff.1 (card_eq_zero.1 h')
    exact fib0 t N (fun w => ne4 w (h0 (mem_univ w)))
  · rw [if_neg (show ¬ kf t = 0 by omega), if_pos h]
    have h' : #(univ.filter (fun w : Fin 5 => t w = 4)) = 1 := h
    obtain ⟨i, hi⟩ := card_eq_one.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 5 => t w = 4) := by
      rw [hi]
      exact mem_singleton_self i
    refine fib1 t N i (mem_filter.1 hi').2 (fun w hw => ne4 w (fun hw4 => hw ?_))
    have hm : w ∈ univ.filter (fun w : Fin 5 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hi, mem_singleton] at hm
    exact hm
  · rw [if_neg (show ¬ kf t = 0 by omega), if_neg (show ¬ kf t = 1 by omega)]
    have h' : #(univ.filter (fun w : Fin 5 => t w = 4)) = 2 := h
    obtain ⟨i, j, hij, hB⟩ := card_eq_two.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 5 => t w = 4) := by
      rw [hB]
      exact mem_insert_self i _
    have hj' : j ∈ univ.filter (fun w : Fin 5 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_singleton_self j)
    refine fib2 t N i j hij (mem_filter.1 hi').2 (mem_filter.1 hj').2
      (fun w h1 h2 => ne4 w (fun hw4 => ?_))
    have hm : w ∈ univ.filter (fun w : Fin 5 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hB, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm
    · exact h1 hm
    · exact h2 hm

/-- The pattern of a count vector: every count capped at 4. -/
def capT (c : Fin 5 → ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (min (c 0) 4, min (c 1) 4, min (c 2) 4, min (c 3) 4, min (c 4) 4)

/-- All patterns. -/
def R5 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) := range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5

/-- A pattern as a function. -/
def vec (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℕ := fun w =>
  if w = 0 then x.1 else if w = 1 then x.2.1 else if w = 2 then x.2.2.1
  else if w = 3 then x.2.2.2.1 else x.2.2.2.2

/-- `P` for a pattern. -/
def Pt (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Pt x) := inferInstanceAs (Decidable (P _ _ _ _ _))

/-- The number of capped counts of a pattern. -/
def kT (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (if x.1 = 4 then 1 else 0) + (if x.2.1 = 4 then 1 else 0) + (if x.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.1 = 4 then 1 else 0) + (if x.2.2.2.2 = 4 then 1 else 0)

/-- The sum of a pattern. -/
def sT (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2

/-- The number of vectors of sum `N` with the pattern `x`. -/
def FT (x : ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  if kT x = 0 then (if sT x = N then 1 else 0)
  else if kT x = 1 then (if sT x ≤ N then 1 else 0) else N + 1 - sT x

theorem kf_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ) : kf (vec x) = kT x := by
  unfold kf kT
  rw [card_filter, Fin.sum_univ_five]
  rfl

theorem sum_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ∑ w, vec x w = sT x := by
  rw [Fin.sum_univ_five]
  rfl

theorem Fv_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : Fv (vec x) N = FT x N := by
  unfold Fv FT
  rw [kf_vec, sum_vec]

theorem vec_le (x : ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R5) (w : Fin 5) : vec x w ≤ 4 := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  simp only [R5, mem_product, mem_range] at hx
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  rcases fin5_cases w with rfl | rfl | rfl | rfl | rfl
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

theorem capT_eq_iff (c : Fin 5 → ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ) :
    capT c = x ↔ ∀ w, min (c w) 4 = vec x w := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  constructor
  · intro h
    simp only [capT, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    intro w
    rcases fin5_cases w with rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4]
  · intro h
    simp only [capT, Prod.mk.injEq]
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩

theorem tab_le : ∀ v < 5, ∀ t ∈ tab v,
    t.1 ≤ 4 ∧ t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 4 ∧ t.2.2.2.1 ≤ 4 ∧ t.2.2.2.2 ≤ 4 := by
  decide +kernel

theorem Qe_cap (v : ℕ) (hv : v < 5) (a b c d e : ℕ) :
    Qe v (min a 4) (min b 4) (min c 4) (min d 4) (min e 4) ↔ Qe v a b c d e := by
  constructor
  · rintro ⟨t, ht, h1, h2, h3, h4, h5⟩
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨t, ht, h1, h2, h3, h4, h5⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := tab_le v hv t ht
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega⟩

/-- The condition only sees the counts capped at 4. -/
theorem P_cap (a b c d e : ℕ) :
    P (min a 4) (min b 4) (min c 4) (min d 4) (min e 4) ↔ P a b c d e := by
  have e1 : ∀ x : ℕ, 1 ≤ min x 4 ↔ 1 ≤ x := fun x => by omega
  unfold P
  rw [Qe_cap 0 (by norm_num), Qe_cap 1 (by norm_num), Qe_cap 2 (by norm_num),
    Qe_cap 3 (by norm_num), Qe_cap 4 (by norm_num), e1 a, e1 b, e1 c, e1 d, e1 e]

/-- What a bad pattern satisfies: at most two capped counts, and a small sum. -/
def BF (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := ¬ Pt x → kT x ≤ 2 ∧ sT x ≤ 7 + kT x

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (BF x) :=
  inferInstanceAs (Decidable (¬ Pt x → kT x ≤ 2 ∧ sT x ≤ 7 + kT x))

/-- A finite check over all patterns. -/
theorem bad_facts : ∀ x ∈ R5, BF x := by
  decide +kernel

theorem bad_facts' (x : ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R5) (hP : ¬ Pt x) :
    kT x ≤ 2 ∧ sT x ≤ 7 + kT x :=
  bad_facts x hx hP

/-- The bad count vectors of sum `N`, sorted by pattern. -/
theorem bad_card (N : ℕ) : #(Bd N) = ∑ x ∈ R5, if Pt x then 0 else FT x N := by
  have hmaps : ∀ c ∈ Bd N, capT c ∈ R5 := by
    intro c _
    simp only [R5, capT, mem_product, mem_range]
    omega
  rw [card_eq_sum_card_fiberwise (f := capT) (s := Bd N) (t := R5)
    (fun c hc => mem_coe.2 (hmaps c (mem_coe.1 hc)))]
  refine sum_congr rfl (fun x hx => ?_)
  split_ifs with hP
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Bd, mem_filter] at hc
    apply hc.2
    subst hcap
    have hP2 : P (min (c 0) 4) (min (c 1) 4) (min (c 2) 4) (min (c 3) 4) (min (c 4) 4) := hP
    exact (P_cap _ _ _ _ _).1 hP2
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
      exact (P_cap (c 0) (c 1) (c 2) (c 3) (c 4)).2 hP'

/-- Coefficient of `N` in the number of vectors with a bad pattern, for `N ≥ 8`. -/
def al (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then 1 else 0

/-- Constant term of that number. -/
def be (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 0 then 0 else 1

/-- What is subtracted from it. -/
def ga (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then sT x else 0

theorem lin (x : ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R5) (hP : ¬ Pt x) (N : ℕ) (hN : 8 ≤ N) :
    FT x N + ga x = al x * N + be x := by
  have hb := bad_facts' x hx hP
  unfold FT al be ga
  split_ifs <;> omega

theorem S4 : (∑ x ∈ R5, if Pt x then 0 else FT x 4) = 69 := by decide +kernel
theorem S5 : (∑ x ∈ R5, if Pt x then 0 else FT x 5) = 121 := by decide +kernel
theorem S6 : (∑ x ∈ R5, if Pt x then 0 else FT x 6) = 144 := by decide +kernel
theorem S7 : (∑ x ∈ R5, if Pt x then 0 else FT x 7) = 156 := by decide +kernel
theorem SA : (∑ x ∈ R5, if Pt x then 0 else al x) = 10 := by decide +kernel
theorem SB : (∑ x ∈ R5, if Pt x then 0 else be x) = 172 := by decide +kernel
theorem SG : (∑ x ∈ R5, if Pt x then 0 else ga x) = 86 := by decide +kernel

/-- For `N ≥ 7` exactly `10 N + 86` count vectors of sum `N` are bad. -/
theorem bd_eq (N : ℕ) (hN : 7 ≤ N) : #(Bd N) = 10 * N + 86 := by
  rw [bad_card]
  obtain h7 | hN8 : N = 7 ∨ 8 ≤ N := by omega
  · rw [h7]
    have h := S7
    omega
  · have key : (∑ x ∈ R5, if Pt x then 0 else FT x N) + (∑ x ∈ R5, if Pt x then 0 else ga x) =
        (∑ x ∈ R5, if Pt x then 0 else al x) * N + ∑ x ∈ R5, if Pt x then 0 else be x := by
      rw [← sum_add_distrib, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl (fun x hx => ?_)
      split_ifs with hP
      · omega
      · exact lin x hx hP N hN8
    rw [SA, SB, SG] at key
    omega

theorem a_one : (a 1 : ℤ) = 1 := by
  have h1 : a 1 = #(T 4) := a_eq 1
  have h2 := T_add_Bd 4
  have h3 := bad_card 4
  have h4 : (4 + 4).choose 4 = 70 := by decide
  rw [S4] at h3
  rw [h4] at h2
  have h5 : a 1 = 1 := by omega
  exact_mod_cast h5

theorem a_two : (a 2 : ℤ) = 5 := by
  have h1 : a 2 = #(T 5) := a_eq 2
  have h2 := T_add_Bd 5
  have h3 := bad_card 5
  have h4 : (5 + 4).choose 4 = 126 := by decide
  rw [S5] at h3
  rw [h4] at h2
  have h5 : a 2 = 5 := by omega
  exact_mod_cast h5

theorem a_three : (a 3 : ℤ) = 66 := by
  have h1 : a 3 = #(T 6) := a_eq 3
  have h2 := T_add_Bd 6
  have h3 := bad_card 6
  have h4 : (6 + 4).choose 4 = 210 := by decide
  rw [S6] at h3
  rw [h4] at h2
  have h5 : a 3 = 66 := by omega
  exact_mod_cast h5

/-- The closed form `a(n) = (n^4 + 22 n^3 + 179 n^2 + 398 n - 1944)/24` for `n ≥ 4`. -/
theorem a_closedZ (n : ℕ) (hn : 4 ≤ n) :
    24 * (a n : ℤ) =
      (n : ℤ) ^ 4 + 22 * (n : ℤ) ^ 3 + 179 * (n : ℤ) ^ 2 + 398 * (n : ℤ) - 1944 := by
  have h1 := a_eq n
  have h2 := T_add_Bd (n + 3)
  have h3 := bd_eq (n + 3) (by omega)
  have h4 := choose4 (n + 3)
  have h5 : 24 * (a n + (10 * (n + 3) + 86)) =
      (n + 3 + 1) * (n + 3 + 2) * (n + 3 + 3) * (n + 3 + 4) := by
    rw [← h4, ← h2, h1, h3]
  have h6 : 24 * ((a n : ℤ) + (10 * ((n : ℤ) + 3) + 86)) =
      ((n : ℤ) + 3 + 1) * ((n : ℤ) + 3 + 2) * ((n : ℤ) + 3 + 3) * ((n : ℤ) + 3 + 4) := by
    exact_mod_cast h5
  linear_combination h6

theorem a_four : (a 4 : ℤ) = 174 := by
  have := a_closedZ 4 le_rfl
  push_cast at this
  linarith

theorem a_five : (a 5 : ℤ) = 329 := by
  have := a_closedZ 5 (by norm_num)
  push_cast at this
  linarith

theorem a_six : (a 6 : ℤ) = 539 := by
  have := a_closedZ 6 (by norm_num)
  push_cast at this
  linarith

theorem a_seven : (a 7 : ℤ) = 815 := by
  have := a_closedZ 7 (by norm_num)
  push_cast at this
  linarith

theorem a_eight : (a 8 : ℤ) = 1169 := by
  have := a_closedZ 8 (by norm_num)
  push_cast at this
  linarith

theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 10 * (a (n - 2) : ℤ) + 10 * (a (n - 3) : ℤ) -
      5 * (a (n - 4) : ℤ) + (a (n - 5) : ℤ) := by
  have h0 := a_closedZ n (by omega)
  have h1 := a_closedZ (n - 1) (by omega)
  have h2 := a_closedZ (n - 2) (by omega)
  have h3 := a_closedZ (n - 3) (by omega)
  have h4 := a_closedZ (n - 4) (by omega)
  have h5 := a_closedZ (n - 5) (by omega)
  push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 5 ≤ n by omega] at h1 h2 h3 h4 h5
  linarith

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 5 : PowerSeries ℤ) =
      X * (1 + 51 * X ^ 2 - 116 * X ^ 3 + 74 * X ^ 4 - 2 * X ^ 5 - 5 * X ^ 6 - 2 * X ^ 7) := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
    with hA
  have hl : A * ((1 : PowerSeries ℤ) - X) ^ 5 =
      A - C (5 : ℤ) * (A * X ^ 1) + C (10 : ℤ) * (A * X ^ 2) - C (10 : ℤ) * (A * X ^ 3) +
        C (5 : ℤ) * (A * X ^ 4) - A * X ^ 5 := by
    simp only [map_ofNat]
    ring
  have hrhs : (X : PowerSeries ℤ) *
      (1 + 51 * X ^ 2 - 116 * X ^ 3 + 74 * X ^ 4 - 2 * X ^ 5 - 5 * X ^ 6 - 2 * X ^ 7) =
      C (1 : ℤ) * X ^ 1 + C (51 : ℤ) * X ^ 3 - C (116 : ℤ) * X ^ 4 + C (74 : ℤ) * X ^ 5 -
        C (2 : ℤ) * X ^ 6 - C (5 : ℤ) * X ^ 7 - C (2 : ℤ) * X ^ 8 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hl, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp
  · norm_num [a_one]
  · norm_num [a_one, a_two]
  · norm_num [a_one, a_two, a_three]
  · norm_num [a_one, a_two, a_three, a_four]
  · norm_num [a_one, a_two, a_three, a_four, a_five]
  · norm_num [a_one, a_two, a_three, a_four, a_five, a_six]
  · norm_num [a_two, a_three, a_four, a_five, a_six, a_seven]
  · norm_num [a_three, a_four, a_five, a_six, a_seven, a_eight]
  · simp only [show ¬ (j + 9 = 0) by omega, show 1 ≤ j + 9 by omega, show 2 ≤ j + 9 by omega,
      show 3 ≤ j + 9 by omega, show 4 ≤ j + 9 by omega, show 5 ≤ j + 9 by omega,
      show j + 9 - 1 = j + 8 by omega, show j + 9 - 2 = j + 7 by omega,
      show j + 9 - 3 = j + 6 by omega, show j + 9 - 4 = j + 5 by omega,
      show j + 9 - 5 = j + 4 by omega, show ¬ (j + 8 = 0) by omega, show ¬ (j + 7 = 0) by omega,
      show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega,
      show ¬ (j + 9 = 1) by omega, show ¬ (j + 9 = 3) by omega, show ¬ (j + 9 = 4) by omega,
      show ¬ (j + 9 = 5) by omega, show ¬ (j + 9 = 6) by omega, show ¬ (j + 9 = 7) by omega,
      show ¬ (j + 9 = 8) by omega, if_true, if_false]
    have h0 := a_closedZ (j + 9) (by omega)
    have h1 := a_closedZ (j + 8) (by omega)
    have h2 := a_closedZ (j + 7) (by omega)
    have h3 := a_closedZ (j + 6) (by omega)
    have h4 := a_closedZ (j + 5) (by omega)
    have h5 := a_closedZ (j + 4) (by omega)
    push_cast at h0 h1 h2 h3 h4 h5
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a183899.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
