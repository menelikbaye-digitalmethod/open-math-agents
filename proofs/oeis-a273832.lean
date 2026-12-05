import OMAStatements.S_oeis_a273832

/-!
# A273832: Rules 961, 977 and 3 from one ON cell

* `s`: the entry's automaton is `stateOf 961`.
* `o`: outside the diamond `|x| + |y| ≤ t` Rules 961 and 977 show the background (ON from stage 1).
* `b`: so for the stages `t ≤ 3` only the 49 cells with `|x|, |y| ≤ 3` have to be evaluated: the two
  rules agree there, and at stage 3 they show the picture `Qc` (exactly the four neighbours of the
  origin are OFF).
* `st`: one step between two pictures that are constant outside `|x|, |y| ≤ 1`: 25 cells are
  evaluated, every other cell has the background state and four background neighbours.
* `k`: Rules 961 and 977 alternate between `Qc` (odd stages) and `Qd` (corners and centre OFF).
* `k3`: Rule 3 alternates between `Qc` (odd stages) and the single ON cell `Z` (even stages).
* `cnt`: the square of radius `m + 3` holds `(2 m + 7)^2 - 4` ON cells of `Qc`; the stages
  `2^n - 1` with `n > 1` are odd and at least 3.
-/

namespace OMA.S_oeis_a273832

def Qc (x y : ℤ) : Bool := decide (x.natAbs + y.natAbs ≠ 1)

def Qd (x y : ℤ) : Bool := decide (¬(x.natAbs = 1 ∧ y.natAbs = 1) ∧ ¬(x = 0 ∧ y = 0))

def Z (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)

end OMA.S_oeis_a273832

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273832 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273832.main := by
  have s (t : ℕ) : state t = stateOf 961 t := by
    induction t with
    | zero => rfl
    | succ t ih => funext p; simp only [state, stateOf, ih]; rfl
  have o (r : ℕ) (hr : r = 961 ∨ r = 977) (t : ℕ) : ∀ x y : ℤ,
      ¬(x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) → stateOf r t (x, y) = decide (1 ≤ t) := by
    induction t with
    | zero => intro x y h; simp [stateOf] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [stateOf]
      simp only [nbrs, List.countP_cons, List.countP_nil]
      rw [ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
        ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
      rcases hr with rfl | rfl <;> cases t <;> simp [ruleOf] <;> decide
  have b (t : ℕ) (ht : t ≤ 3) (x y : ℤ) : stateOf 977 t (x, y) = stateOf 961 t (x, y) ∧
      (t = 3 → stateOf 961 t (x, y) = Qc x y) := by
    by_cases hd : x + y ≤ 3 ∧ x - y ≤ 3 ∧ y - x ≤ 3 ∧ -x - y ≤ 3
    · obtain ⟨h1, h2, h3, h4⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
      interval_cases t <;> interval_cases x <;> interval_cases y <;> decide
    · rw [o 977 (.inr rfl) t x y (by omega), o 961 (.inl rfl) t x y (by omega)]
      exact ⟨rfl, fun h => by subst h; simp [Qc]; omega⟩
  have fc (x y : ℤ) (h : 2 ≤ x.natAbs ∨ 2 ≤ y.natAbs) : Qc x y = true := by simp [Qc]; omega
  have fd (x y : ℤ) (h : 2 ≤ x.natAbs ∨ 2 ≤ y.natAbs) : Qd x y = true := by simp [Qd]; omega
  have fz (x y : ℤ) (h : 2 ≤ x.natAbs ∨ 2 ≤ y.natAbs) : Z x y = false := by simp [Z]; omega
  have st (r : ℕ) (c c' : Bool) (P P' : ℤ → ℤ → Bool)
      (hb : ruleOf r c (if c then 4 else 0) = c')
      (hP : ∀ x y : ℤ, 2 ≤ x.natAbs ∨ 2 ≤ y.natAbs → P x y = c)
      (hP' : ∀ x y : ℤ, 2 ≤ x.natAbs ∨ 2 ≤ y.natAbs → P' x y = c')
      (hn : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -2 ≤ y → y ≤ 2 →
        ruleOf r (P x y) ((nbrs (x, y)).countP fun q => P q.1 q.2) = P' x y)
      (t : ℕ) (h : ∀ x y : ℤ, stateOf r t (x, y) = P x y) :
      ∀ x y : ℤ, stateOf r (t + 1) (x, y) = P' x y := by
    intro x y
    rw [stateOf]
    by_cases hx : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
    · have := hn x y hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
      simp only [nbrs, List.countP_cons, List.countP_nil, h] at this ⊢
      exact this
    · simp only [nbrs, List.countP_cons, List.countP_nil, h]
      rw [hP x y (by omega), hP (x + 1) y (by omega), hP (x - 1) y (by omega),
        hP x (y + 1) (by omega), hP x (y - 1) (by omega), hP' x y (by omega)]
      cases c <;> simpa using hb
  have k (r : ℕ) (hr : r = 961 ∨ r = 977) (t : ℕ) (ht : 3 ≤ t) :
      ∀ x y : ℤ, stateOf r t (x, y) = if t % 2 = 1 then Qc x y else Qd x y := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro x y
      show stateOf r 3 (x, y) = Qc x y
      rcases hr with rfl | rfl
      · exact (b 3 le_rfl x y).2 rfl
      · rw [(b 3 le_rfl x y).1]; exact (b 3 le_rfl x y).2 rfl
    | succ t _ ih =>
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · simp [h, show (t + 1) % 2 = 1 by omega] at ih ⊢
        exact st r true true Qd Qc (by rcases hr with rfl | rfl <;> decide) fd fc
          (fun x y h1 h2 h3 h4 => by
            rcases hr with rfl | rfl <;> interval_cases x <;> interval_cases y <;> decide) t ih
      · simp [h, show (t + 1) % 2 = 0 by omega] at ih ⊢
        exact st r true true Qc Qd (by rcases hr with rfl | rfl <;> decide) fc fd
          (fun x y h1 h2 h3 h4 => by
            rcases hr with rfl | rfl <;> interval_cases x <;> interval_cases y <;> decide) t ih
  have k3 (t : ℕ) : ∀ x y : ℤ, stateOf 3 t (x, y) = if t % 2 = 1 then Qc x y else Z x y := by
    induction t with
    | zero => intro x y; simp [stateOf, Z]
    | succ t ih =>
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · simp [h, show (t + 1) % 2 = 1 by omega] at ih ⊢
        exact st 3 false true Z Qc (by decide) fz fc (fun x y h1 h2 h3 h4 => by
          interval_cases x <;> interval_cases y <;> decide) t ih
      · simp [h, show (t + 1) % 2 = 0 by omega] at ih ⊢
        exact st 3 true false Qc Z (by decide) fc fz (fun x y h1 h2 h3 h4 => by
          interval_cases x <;> interval_cases y <;> decide) t ih
  have e (t : ℕ) : stateOf 977 t = stateOf 961 t := by
    funext ⟨x, y⟩
    rcases Nat.le_total t 3 with h | h
    · exact (b t h x y).1
    · rw [k 977 (.inr rfl) t h, k 961 (.inl rfl) t h]
  have cnt (m : ℕ) (g : ℤ × ℤ → Bool) (hg : ∀ u v : ℤ, g (u, v) = Qc u v) :
      (∑ x ∈ Finset.range (2 * (m + 3) + 1), ∑ y ∈ Finset.range (2 * (m + 3) + 1),
        if g ((x : ℤ) - (m + 3 : ℕ), (y : ℤ) - (m + 3 : ℕ)) then 1 else 0) + 4 =
      (2 * (m + 3) + 1) * (2 * (m + 3) + 1) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.range (2 * (m + 3) + 1) ×ˢ Finset.range (2 * (m + 3) + 1))
      (fun p : ℕ × ℕ => g ((p.1 : ℤ) - (m + 3 : ℕ), (p.2 : ℤ) - (m + 3 : ℕ)) = true)
    rw [show (Finset.range (2 * (m + 3) + 1) ×ˢ Finset.range (2 * (m + 3) + 1)).filter
        (fun p : ℕ × ℕ => ¬g ((p.1 : ℤ) - (m + 3 : ℕ), (p.2 : ℤ) - (m + 3 : ℕ)) = true) =
        [(m + 2, m + 3), (m + 4, m + 3), (m + 3, m + 2), (m + 3, m + 4)].toFinset by
      ext ⟨x, y⟩; simp [hg, Qc]; omega,
      List.toFinset_card_of_nodup (by simp), Finset.card_filter, Finset.sum_product,
      Finset.card_product, Finset.card_range] at h
    exact h
  have sm (n : ℕ) (hn : 1 < n) : ∃ j, 2 ^ n = 2 * j + 4 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := Nat.one_le_two_pow (n := i)
    exact ⟨2 * 2 ^ i - 2, by rw [pow_add]; omega⟩
  refine ⟨fun n => by simp only [a, aOf, s, e], fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨j, hj⟩ := sm n hn
    have h6 : stateOf 961 (2 ^ n - 1) = stateOf 3 (2 ^ n - 1) := by
      funext ⟨x, y⟩
      rw [k 961 (.inl rfl) _ (by omega) x y, k3 _ x y, if_pos (by omega), if_pos (by omega)]
    simp only [a, aOf, s, h6]
  · obtain ⟨j, hj⟩ := sm n hn
    have hc := cnt (2 * j) (stateOf 961 (2 * j + 3)) fun u v => by
      rw [k 961 (.inl rfl) _ (by omega) u v, if_pos (by omega)]
    have ha : a n + 4 = (2 * (2 * j + 3) + 1) * (2 * (2 * j + 3) + 1) := by
      rw [a, hj]
      simp only [s, show 2 * j + 4 - 1 = 2 * j + 3 by omega]
      exact hc
    have hq : ((a n : ℕ) : ℚ) + 4 = (2 * (2 * j + 3) + 1) * (2 * (2 * j + 3) + 1) := by
      exact_mod_cast ha
    rw [show (4 : ℚ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num,
      show (2 : ℚ) ^ n = 2 * j + 4 by exact_mod_cast hj]
    linear_combination hq
