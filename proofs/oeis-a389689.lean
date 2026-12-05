import OMAStatements.S_oeis_a389689

/-!
# Superlinear periods for the five-move subtraction game

The complements of the four smaller moves with respect to the largest move are again legal
moves. This gives a reverse update, so any eventual period is already a period from position zero.

Write a position as `q*n+r`. In bounded rows the interior is 72-periodic, while each positive
column has a last departure from a phase-shifted copy of that pattern at row `72*r+36`.
The small tables in the proof are checked by `decide`, and the column recurrence propagates
them by induction. For `n > 100*(K+2)`, these patterns rule out every positive period at most
`K*n`.
-/

namespace A389689

open OMA.S_oeis_a389689

private def width (n : ℕ) := 38 * n + 1

private def Rule (n : ℕ) (L : ℤ → Bool) : Prop :=
  (∀ x : ℤ, x < 0 → L x = false) ∧
  ∀ x : ℤ, 0 ≤ x → (L x = true ↔ ∀ s ∈ S n, L (x - (s : ℤ)) = false)

private theorem move_bounds {n s : ℕ} (hn : 0 < n) (hs : s ∈ S n) :
    0 < s ∧ s ≤ width n := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  unfold width
  rcases hs with h | h | h | h | h <;> omega

private theorem move_complement {n s : ℕ} (hs : s ∈ S n) (hm : s ≠ width n) :
    width n - s ∈ S n := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  unfold width at hm ⊢
  rcases hs with h | h | h | h | h <;> omega

-- The complement of every smaller move is a move. This gives the reverse update.
private theorem backwards {n : ℕ} {L : ℤ → Bool} (hn : 0 < n) (hL : Rule n L)
    (x : ℤ) (hx : -(width n : ℤ) ≤ x) :
    L x = true ↔ ∀ s ∈ S n, L (x + (s : ℤ)) = false := by
  constructor
  · intro hl s hs
    by_cases h : x + (s : ℤ) < 0
    · exact hL.1 _ h
    · by_contra! hh
      have htrue : L (x + (s : ℤ)) = true := Bool.eq_true_of_not_eq_false hh
      have hfalse := (hL.2 _ (by omega)).mp htrue s hs
      rw [add_sub_cancel_right] at hfalse
      simp [hl] at hfalse
  · intro hf
    have hm : width n ∈ S n := by simp [width, S]
    have hw := hf _ hm
    have hex : ∃ s ∈ S n, L (x + (width n : ℤ) - (s : ℤ)) = true := by
      by_contra! h
      have ho := (hL.2 (x + (width n : ℤ)) (by omega)).mpr
        (fun s hs => Bool.eq_false_of_not_eq_true (h s hs))
      simp [hw] at ho
    obtain ⟨s, hs, hl⟩ := hex
    by_cases he : s = width n
    · simpa [he] using hl
    · have hb := hf _ (move_complement hs he)
      rw [Nat.cast_sub (move_bounds hn hs).2] at hb
      rw [add_sub_assoc, hb] at hl
      contradiction

private theorem pure_period {n p N : ℕ} {L : ℤ → Bool} (hn : 0 < n) (hL : Rule n L)
    (hp : ∀ m : ℕ, N ≤ m → L ((m : ℤ) + p) = L m) :
    ∀ m : ℕ, L ((m : ℤ) + p) = L m := by
  have go : ∀ k : ℕ, ∀ x : ℤ, -(width n : ℤ) ≤ x → (N : ℤ) - k ≤ x →
      L (x + p) = L x := by
    intro k
    induction k with
    | zero =>
      intro x _ h
      have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      simpa [hx] using hp x.toNat (by omega)
    | succ k ih =>
      intro x hx hg
      by_cases h : (N : ℤ) - k ≤ x
      · exact ih x hx h
      apply Bool.eq_iff_iff.mpr
      rw [backwards hn hL (x + p) (by omega), backwards hn hL x hx]
      have hh (s : ℕ) (hs : s ∈ S n) : L (x + p + (s : ℤ)) = L (x + (s : ℤ)) := by
        have hb := (move_bounds hn hs).1
        rw [add_right_comm x]
        exact ih _ (by omega) (by omega)
      exact ⟨fun h s hs => hh s hs ▸ h s hs, fun h s hs => (hh s hs).symm ▸ h s hs⟩
  intro m
  exact go N m (by omega) (by omega)

private theorem some_period {n : ℕ} {L : ℤ → Bool} (hn : 0 < n) (hL : Rule n L) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → L ((m : ℤ) + p) = L m := by
  let state (m : ℕ) : Fin (width n) → Bool := fun i => L ((m : ℤ) - i.val - 1)
  have advance {a b : ℕ} (he : state a = state b) : state (a + 1) = state (b + 1) := by
    funext i
    by_cases hi : i.val = 0
    · change L (((a + 1 : ℕ) : ℤ) - i.val - 1) = L (((b + 1 : ℕ) : ℤ) - i.val - 1)
      simp only [hi, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      apply Bool.eq_iff_iff.mpr
      rw [hL.2 _ (by omega), hL.2 _ (by omega)]
      have hh (s : ℕ) (hs : s ∈ S n) : L ((a : ℤ) - s) = L ((b : ℤ) - s) := by
        have hb := move_bounds hn hs
        have hc : ((s - 1 : ℕ) : ℤ) = s - 1 := by omega
        simpa only [state, hc, sub_sub, sub_add_cancel] using
          congrFun he (⟨s - 1, by omega⟩ : Fin (width n))
      exact ⟨fun h s hs => hh s hs ▸ h s hs, fun h s hs => (hh s hs).symm ▸ h s hs⟩
    · have hi' : i.val - 1 < width n := by have := i.isLt; omega
      have he' := congrFun he (⟨i.val - 1, hi'⟩ : Fin (width n))
      change L (((a + 1 : ℕ) : ℤ) - i.val - 1) = L (((b + 1 : ℕ) : ℤ) - i.val - 1)
      convert he' using 2 <;> dsimp [state] <;> omega
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite state
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  have repeat_state (t : ℕ) : state (a + t) = state (b + t) := by
    induction t with
    | zero => simpa using he
    | succ t ih => exact advance ih
  refine ⟨b - a, by omega, a, ?_⟩
  intro m hm
  let zero : Fin (width n) := ⟨0, by simp [width]⟩
  have H := congrFun (repeat_state (m - a + 1)) zero
  change L (((a + (m - a + 1) : ℕ) : ℤ) - 0 - 1) =
    L (((b + (m - a + 1) : ℕ) : ℤ) - 0 - 1) at H
  convert H.symm using 2 <;> omega

-- The one bits are the losing rows in one 72-row block of the interior.
private def wave (q : ℤ) : Bool := (11430832725 : ℕ).testBit (q % 72).toNat

private theorem wave_congr {q q' : ℤ} (h : q % 72 = q' % 72) : wave q = wave q' := by
  simp only [wave, h]

private theorem wave_rule (q : ℤ) :
    wave q = !(wave (q - 1) || wave (q - 8) || wave (q - 30) ||
      wave (q - 37) || wave (q - 38)) := by
  have H (d : ℤ) : wave (q - d) = wave (q % 72 - d) := wave_congr (by omega)
  rw [H 1, H 8, H 30, H 37, H 38, wave_congr (show q % 72 = (q % 72) % 72 by omega)]
  have cert : ∀ i : Fin 72,
      wave i.val = !(wave ((i.val : ℤ) - 1) || wave ((i.val : ℤ) - 8) ||
        wave ((i.val : ℤ) - 30) || wave ((i.val : ℤ) - 37) || wave ((i.val : ℤ) - 38)) := by decide
  let i : Fin 72 := ⟨(q % 72).toNat, by omega⟩
  have hi : (i.val : ℤ) = q % 72 := by dsimp [i]; omega
  simpa only [hi] using cert i

private theorem wave_zero (q : ℤ) (hq : -38 ≤ q) (h : q < 0) : wave q = false := by
  have cert : ∀ i : Fin 38, wave ((i.val : ℤ) - 38) = false := by decide
  let i : Fin 38 := ⟨(q + 38).toNat, by omega⟩
  have hi : (i.val : ℤ) - 38 = q := by dsimp [i]; omega
  simpa only [hi] using cert i

private theorem wave_no_neighbors (q : ℤ) (h : wave q = true) : wave (q + 1) = false := by
  rw [wave_rule (q + 1)]
  simp [h]

private def cell (n : ℕ) (L : ℤ → Bool) (q r : ℕ) := L ((q : ℤ) * n + r)

private theorem explicit {n : ℕ} {L : ℤ → Bool} (hL : Rule n L) (x : ℤ) (hx : 0 ≤ x) :
    L x = !(L (x - n) || L (x - 8 * n) || L (x - (30 * n + 1)) ||
      L (x - (37 * n + 1)) || L (x - (38 * n + 1))) := by
  apply Bool.eq_iff_iff.mpr
  rw [hL.2 x hx]
  simp only [S, Finset.mem_insert, Finset.mem_singleton,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · intro h
    exact ⟨⟨⟨⟨h _ (by simp), h _ (by simp)⟩, h _ (by simp)⟩, h _ (by simp)⟩, h _ (by simp)⟩
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ s (hs | hs | hs | hs | hs) <;> subst s <;>
      norm_cast at h1 h2 h3 h4 h5 ⊢

private def lag (f : ℕ → Bool) (q d : ℕ) := if d ≤ q then f (q - d) else false

private def output (a b : ℕ → Bool) (q : ℕ) :=
  !(lag b q 1 || lag b q 8 || lag a q 30 || lag a q 37 || lag a q 38)

private theorem within_lag {n : ℕ} {L : ℤ → Bool} (hL : Rule n L) {q r d : ℕ} (hr : r < n) :
    L ((q : ℤ) * n + r - (d : ℤ) * n) = lag (fun u => cell n L u r) q d := by
  unfold lag cell
  by_cases h : d ≤ q
  · rw [if_pos h]
    change _ = L (((q - d : ℕ) : ℤ) * n + r)
    rw [Nat.cast_sub h]
    congr 1
    ring
  · rw [if_neg h]
    apply hL.1
    have hh : (d : ℤ) * n ≥ ((q : ℤ) + 1) * n := by
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    nlinarith

private theorem across_lag {n : ℕ} {L : ℤ → Bool} (hL : Rule n L) {q r d : ℕ}
    (hr : r+1 < n) :
    L ((q : ℤ) * n + (r+1 : ℕ) - ((d : ℤ) * n + 1)) =
      lag (fun u => cell n L u r) q d := by
  rw [← within_lag hL (by omega : r < n)]
  push_cast
  congr 1
  ring

private theorem wrap_lag {n : ℕ} {L : ℤ → Bool} (hL : Rule n L) (hn : 0 < n) (q d : ℕ) :
    L ((q : ℤ) * n - ((d : ℤ) * n + 1)) =
      lag (fun u => cell n L u (n-1)) q (d+1) := by
  rw [← within_lag hL (by omega : n - 1 < n), Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  congr 1
  ring

private theorem cell_step {n : ℕ} {L : ℤ → Bool} (hL : Rule n L) (q r : ℕ) (hr : r+1 < n) :
    cell n L q (r+1) = output (fun u => cell n L u r) (fun u => cell n L u (r+1)) q := by
  unfold cell at ⊢
  rw [explicit hL _ (by positivity)]
  rw [show (q : ℤ)*n + (r+1 : ℕ) - n = (q : ℤ)*n + (r+1 : ℕ) - 1*n by ring]
  have h1 := within_lag hL (q := q) (d := 1) hr
  have h8 := within_lag hL (q := q) (d := 8) hr
  have h30 := across_lag hL (q := q) (d := 30) hr
  have h37 := across_lag hL (q := q) (d := 37) hr
  have h38 := across_lag hL (q := q) (d := 38) hr
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h8 h30 h37 h38
  rw [h1, h8, h30, h37, h38]
  rfl

private theorem interior {n : ℕ} {L : ℤ → Bool} (hL : Rule n L) :
    ∀ q r : ℕ, q ≤ r → r < n → cell n L q r = wave q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro r hqr hr
    have known (d s : ℕ) (hd : 0 < d) (hd' : d ≤ 38) (hs : s ≤ r) (hqs : q ≤ s + 1) :
        lag (fun u => cell n L u s) q d = wave ((q : ℤ) - d) := by
      unfold lag
      split
      · rename_i h
        change cell n L (q-d) s = _
        rw [ih (q-d) (by omega) s (by omega) (by omega), Nat.cast_sub h]
      · exact (wave_zero _ (by omega) (by omega)).symm
    cases r with
    | zero =>
      have hq : q = 0 := by omega
      subst q
      have h0 : L 0 = true := (hL.2 0 (by omega)).mpr fun s hs =>
        hL.1 _ (by have := (move_bounds (by omega : 0 < n) hs).1; omega)
      simpa [cell, wave] using h0
    | succ r =>
      rw [cell_step hL q r hr, output]
      rw [known 1 (r+1) (by decide) (by decide) (by omega) (by omega),
        known 8 (r+1) (by decide) (by decide) (by omega) (by omega),
        known 30 r (by decide) (by decide) (by omega) (by omega),
        known 37 r (by decide) (by decide) (by omega) (by omega),
        known 38 r (by decide) (by decide) (by omega) (by omega)]
      exact (wave_rule q).symm

private def shifted (q : ℕ) := wave ((q : ℤ) - 1)

private theorem lag_same {a b : ℕ → Bool} {q d : ℕ}
    (h : d ≤ q → a (q - d) = b (q - d)) : lag a q d = lag b q d := by
  by_cases hd : d ≤ q <;> simp [lag, hd, h]

private theorem column_unique {a a' b b' : ℕ → Bool} {Q : ℕ}
    (hinput : ∀ q ≤ Q, a q = a' q)
    (hb : ∀ q ≤ Q, b q = output a b q) (hb' : ∀ q ≤ Q, b' q = output a' b' q) :
    ∀ q ≤ Q, b q = b' q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    have same_in (d : ℕ) : lag a q d = lag a' q d := lag_same fun _ => hinput _ (by omega)
    have same_out (d : ℕ) (hd : 0 < d) : lag b q d = lag b' q d :=
      lag_same fun _ => ih _ (by omega) (by omega)
    rw [hb q hq, hb' q hq, output, output, same_out 1 (by decide), same_out 8 (by decide),
      same_in 30, same_in 37, same_in 38]

private theorem cell_zero_step {n Q : ℕ} {L : ℤ → Bool} (hL : Rule n L) (hN : Q < n) :
    ∀ q ≤ Q, cell n L q 0 = output shifted (fun u => cell n L u 0) q := by
  intro q hq
  have wrap (d : ℕ) : lag (fun u => cell n L u (n-1)) q (d+1) = lag shifted q d := by
    by_cases h : d+1 ≤ q
    · have h1 : d ≤ q := by omega
      unfold lag shifted
      rw [if_pos h, if_pos h1]
      change cell n L (q - (d+1)) (n-1) = wave (((q-d : ℕ) : ℤ) - 1)
      rw [interior hL _ _ (by omega) (by omega)]
      congr 1
      omega
    · by_cases h1 : d ≤ q
      · have he : q-d = 0 := by omega
        simp [lag, h, h1, he, show shifted 0 = false by decide]
      · simp [lag, h, h1]
  change L ((q : ℤ) * n) = _
  rw [explicit hL _ (by positivity), output]
  have same (d : ℕ) : L ((q : ℤ)*n - (d : ℤ)*n) = lag (fun u => cell n L u 0) q d := by
    simpa only [Nat.cast_zero, add_zero] using
      within_lag hL (q := q) (d := d) (by omega : 0 < n)
  have h1 := same 1
  have h8 := same 8
  have h30 := wrap_lag hL (by omega) q 30
  have h37 := wrap_lag hL (by omega) q 37
  have h38 := wrap_lag hL (by omega) q 38
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h1 h8 h30 h37 h38
  rw [h1, h8, h30, h37, h38, wrap 30, wrap 37, wrap 38]

private theorem finish_rule (a b : ℕ → Bool) (cut : ℕ)
    (ha : ∀ q, cut ≤ q → a q = shifted q) (hb : ∀ q, cut ≤ q → b q = shifted q)
    (finite : ∀ i : Fin (cut+38), b i.val = output a b i.val) :
    ∀ q, b q = output a b q := by
  intro q
  by_cases hq : q < cut+38
  · exact finite ⟨q, hq⟩
  · have same (f : ℕ → Bool) (hf : ∀ t, cut ≤ t → f t = shifted t) (d : ℕ) (hd : d ≤ 38) :
        lag f q d = wave ((q : ℤ) - 1 - d) := by
      have h : d ≤ q := by omega
      rw [lag, if_pos h, hf _ (by omega), shifted, Nat.cast_sub h]
      congr 1
      omega
    rw [output, hb _ (by omega), shifted, same b hb 1 (by decide), same b hb 8 (by decide),
      same a ha 30 (by decide), same a ha 37 (by decide), same a ha 38 (by decide)]
    exact wave_rule _

-- The masks describe the initial rows of columns zero and one. Their suffix is the interior
-- pattern shifted by one row, since a position just left of column zero belongs to the previous row.
private def modelZero (q : ℕ) : Bool :=
  if q < 37 then (86592760405 : ℕ).testBit q else shifted q

private def modelOne (q : ℕ) : Bool :=
  if q < 109 then (431844650656120902240791889750613 : ℕ).testBit q else shifted q

-- A column r ≥ 1 follows this table from row 72*r. Relative row 36 is its last departure
-- from the shifted interior pattern, and relative row zero is a win.
private def tail (q : ℕ) : Bool :=
  if q < 37 then (91446661800 : ℕ).testBit q else shifted q

private theorem model_zero_rule : ∀ q, modelZero q = output shifted modelZero q :=
  finish_rule _ _ 37 (fun _ _ => rfl) (fun _ h => if_neg (by omega)) (by decide)

private theorem model_one_rule : ∀ q, modelOne q = output modelZero modelOne q :=
  finish_rule _ _ 109 (fun _ h => if_neg (by omega)) (fun _ h => if_neg (by omega)) (by decide)

private theorem model_one_tail (j : ℕ) : modelOne (72+j) = tail j := by
  by_cases h : j < 37
  · have cert : ∀ i : Fin 37, modelOne (72+i.val) = tail i.val := by decide
    exact cert ⟨j, h⟩
  · rw [modelOne, if_neg (by omega), tail, if_neg h, shifted, shifted]
    exact wave_congr (by omega)

private theorem first_column {n Q : ℕ} {L : ℤ → Bool} (hL : Rule n L) (hN : Q < n) (hn : 1 < n) :
    ∀ q ≤ Q, cell n L q 1 = modelOne q := by
  have Hz : ∀ q ≤ Q, cell n L q 0 = modelZero q :=
    column_unique (fun _ _ => rfl) (cell_zero_step hL hN) (fun q _ => model_zero_rule q)
  exact column_unique Hz (fun q _ => cell_step hL q 0 hn) (fun q _ => model_one_rule q)

private theorem tail_rule (j : ℕ) :
    tail j = !(lag tail j 1 || lag tail j 8 || tail (72+j-30) ||
      tail (72+j-37) || tail (72+j-38)) := by
  by_cases hj : j < 45
  · have cert : ∀ i : Fin 45,
        tail i.val = !(lag tail i.val 1 || lag tail i.val 8 || tail (72+i.val-30) ||
          tail (72+i.val-37) || tail (72+i.val-38)) := by decide
    exact cert ⟨j, hj⟩
  · have inner (d : ℕ) (hd : d ≤ 8) : lag tail j d = wave ((j : ℤ) - 1 - d) := by
      have h : d ≤ j := by omega
      rw [lag, if_pos h, tail, if_neg (by omega), shifted, Nat.cast_sub h]
      congr 1
      omega
    have outer (d : ℕ) (hd : d ≤ 38) : tail (72+j-d) = wave ((j : ℤ) - 1 - d) := by
      rw [tail, if_neg (by omega), shifted, Nat.cast_sub (by omega : d ≤ 72+j), Nat.cast_add]
      exact wave_congr (by omega)
    rw [tail, if_neg (by omega), shifted, inner 1 (by decide), inner 8 (by decide),
      outer 30 (by decide), outer 37 (by decide), outer 38 (by decide)]
    exact wave_rule _

-- A prefix of eight forced wins makes the next column independent of its earlier values.
private theorem clamp (j : ℕ) (hj : 64 ≤ j) (hj' : j < 72) :
    (tail (j-30) || tail (j-37) || tail (j-38)) = true := by
  have cert : ∀ i : Fin 8, (tail (64+i.val-30) || tail (64+i.val-37) ||
      tail (64+i.val-38)) = true := by decide
  let i : Fin 8 := ⟨j-64, by omega⟩
  have he : 64+i.val = j := by dsimp [i]; omega
  simpa only [he] using cert i

private theorem boundary {n Q : ℕ} {L : ℤ → Bool} (hL : Rule n L) (hN : Q < n) :
    ∀ r : ℕ, 0 < r → r < n → ∀ q, 72*r ≤ q → q ≤ Q → cell n L q r = tail (q-72*r) := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro hr hrn q hq hqQ
    by_cases hzero : r = 0
    · subst r
      rw [first_column hL hN hrn q hqQ]
      simpa only [show 72+(q-72)=q by omega, Nat.mul_one] using model_one_tail (q-72)
    have prev (u d : ℕ) (hd : d ≤ 38) (hu : 72*r+64 ≤ u) (huQ : u ≤ Q) :
        lag (fun v => cell n L v r) u d = tail (u-d-72*r) := by
      have h : d ≤ u := by omega
      rw [lag, if_pos h]
      exact ih (by omega) (by omega) _ (by omega) (by omega)
    have forced (u : ℕ) (hu : 72*r+64 ≤ u) (hu' : u < 72*(r+1)) : cell n L u (r+1) = false := by
      rw [cell_step hL u r hrn, output, prev u 30 (by decide) hu (by omega),
        prev u 37 (by decide) hu (by omega), prev u 38 (by decide) hu (by omega)]
      have hc := clamp (u-72*r) (by omega) (by omega)
      rw [show u-72*r-30 = u-30-72*r by omega, show u-72*r-37 = u-37-72*r by omega,
        show u-72*r-38 = u-38-72*r by omega] at hc
      have cert : ∀ a b c d e : Bool, (c || d || e) = true → (!(a || b || c || d || e)) = false := by decide
      exact cert _ _ _ _ _ hc
    have go : ∀ j, 72*(r+1)+j ≤ Q → cell n L (72*(r+1)+j) (r+1) = tail j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ind =>
        intro hj
        let start := 72*(r+1)
        have same (d : ℕ) (hd : 0 < d) (hd' : d ≤ 8) :
            lag (fun v => cell n L v (r+1)) (start+j) d = lag tail j d := by
          have h : d ≤ start+j := by dsimp [start]; omega
          unfold lag
          rw [if_pos h]
          by_cases hh : d ≤ j
          · rw [if_pos hh]
            change cell n L (start+j-d) (r+1) = tail (j-d)
            rw [show start+j-d = 72*(r+1)+(j-d) by dsimp [start]; omega]
            exact ind _ (by omega) (by omega)
          · rw [if_neg hh]
            exact forced _ (by dsimp [start]; omega) (by dsimp [start]; omega)
        change cell n L (start+j) (r+1) = tail j
        rw [cell_step hL _ r hrn, output, same 1 (by decide) (by decide), same 8 (by decide) (by decide),
          prev _ 30 (by decide) (by omega) hj,
          prev _ 37 (by decide) (by omega) hj,
          prev _ 38 (by decide) (by omega) hj]
        rw [show start+j-30-72*r=72+j-30 by dsimp [start]; omega,
          show start+j-37-72*r=72+j-37 by dsimp [start]; omega,
          show start+j-38-72*r=72+j-38 by dsimp [start]; omega]
        exact (tail_rule j).symm
    convert go (q-72*(r+1)) (by omega) using 2
    omega

private theorem wave_primitive (q : ℕ)
    (h : ∀ t : Fin 72, wave ((t.val : ℤ) + q) = wave t.val) : (q : ℤ) % 72 = 0 := by
  have cert : ∀ i : Fin 72,
      (∀ t : Fin 72, wave ((t.val : ℤ) + i.val) = wave t.val) → i.val = 0 := by decide
  let i : Fin 72 := ⟨((q : ℤ)%72).toNat, by omega⟩
  have hi : (i.val : ℤ) = (q : ℤ)%72 := by dsimp [i]; omega
  have H := cert i fun t => (wave_congr (by rw [hi]; omega)).trans (h t)
  omega

-- Dividing a short period by n gives a row shift and a small column shift. The interior
-- forces a multiple of 72 rows, and the last departures then fix the row shift exactly.
private theorem no_short_period {n p K : ℕ} {L : ℤ → Bool} (hL : Rule n L)
    (hn : 100*(K+2) < n) (hp : 0 < p) (hle : p ≤ K*n)
    (period : ∀ m : ℕ, L ((m : ℤ) + p) = L m) : False := by
  let q := p/n
  let r := p%n
  have hr : r < n := Nat.mod_lt _ (by omega)
  have decomp : p = q*n+r := by
    simpa [q, r, Nat.mul_comm] using (Nat.div_add_mod p n).symm
  have hq : q ≤ K := by
    by_contra! h
    have hh := Nat.mul_le_mul_right n (show K+1 ≤ q by omega)
    rw [Nat.add_mul, one_mul] at hh
    omega
  have translate (t s : ℕ) : cell n L (t+q) (s+r) = cell n L t s := by
    have h := period (t*n+s)
    rw [decomp] at h
    unfold cell
    push_cast at h ⊢
    convert h using 2
    ring
  have first (s : ℕ) (hs : s < n) : cell n L 0 s = true := by
    rw [interior hL 0 s (by omega) hs]
    decide
  have hrK : r ≤ K+1 := by
    by_contra! H
    have HA : wave q = true := by
      rw [← interior hL q r (by omega) hr]
      simpa only [zero_add] using (translate 0 0).trans (first 0 (by omega))
    have HB : wave ((q+1 : ℕ) : ℤ) = true := by
      let m := n + K + 1 - r
      have hm : m < n := by dsimp [m]; omega
      have he : m+p=(q+1)*n+(K+1) := by
        rw [decomp, Nat.add_mul, one_mul]
        dsimp [m]
        omega
      have h := period m
      have hl : L m = true := by simpa [cell] using first m hm
      rw [hl, ← Nat.cast_add, he] at h
      rw [← interior hL (q+1) (K+1) (by omega) (by omega)]
      simpa [cell] using h
    have hno := wave_no_neighbors _ HA
    simp only [Nat.cast_add, Nat.cast_one, hno, Bool.false_eq_true] at HB
  have hq72 : (q : ℤ) % 72 = 0 := by
    apply wave_primitive q
    intro t
    have ht := t.isLt
    let s := K+72
    have h1 : t.val ≤ s := by dsimp [s]; omega
    have h2 : t.val+q ≤ s+r := by dsimp [s]; omega
    have h3 : s+r < n := by dsimp [s]; omega
    rw [← Nat.cast_add, ← interior hL (t.val+q) (s+r) h2 h3, translate,
      interior hL t.val s h1 (by omega)]
  have marked (s : ℕ) (hs : 0 < s) (hsK : s ≤ K+2) : cell n L (72*s+36) s = true := by
    rw [boundary hL hn s hs (by omega) _ (by omega) (by omega),
      show 72*s+36-72*s=36 by omega]
    decide
  have quiet (s t : ℕ) (hs : 0 < s) (hsK : s ≤ K+2) (ht : 72*s+36 < t)
      (hT : t ≤ 100*(K+2)) : cell n L t s = wave ((t : ℤ)-1) := by
    rw [boundary hL hn s hs (by omega) t (by omega) hT, tail, if_neg (by omega), shifted,
      Nat.cast_sub (by omega : 72*s ≤ t), Nat.cast_mul, Nat.cast_ofNat]
    exact wave_congr (by omega)
  have qle : q ≤ 72*r := by
    by_contra! HH
    have hz : wave (((108+q : ℕ) : ℤ)-1) = false :=
      (wave_congr (show (((108+q : ℕ) : ℤ)-1)%72=(107 : ℤ)%72 by push_cast; omega)).trans (by decide)
    have hh := translate 108 1
    rw [marked 1 (by omega) (by omega), quiet (1+r) (108+q) (by omega) (by omega) (by omega)
      (by omega), hz] at hh
    contradiction
  have qge : 72*r ≤ q := by
    by_contra! HH
    let t := 72*(1+r)+36-q
    have ht : 108 < t := by dsimp [t]; omega
    have hshift : t+q=72*(1+r)+36 := by dsimp [t]; omega
    have htQ : t ≤ 100*(K+2) :=
      (Nat.sub_le _ _).trans (by omega : 72*(1+r)+36 ≤ 100*(K+2))
    have hz : wave ((t : ℤ)-1) = false := by
      have hcast : (t : ℤ)+(q : ℤ)=72*(1+(r : ℤ))+36 := by exact_mod_cast hshift
      exact (wave_congr (show ((t : ℤ)-1)%72 = (107 : ℤ)%72 by omega)).trans (by decide)
    have hh := translate t 1
    rw [hshift, marked (1+r) (by omega) (by omega), quiet 1 t (by omega) (by omega) (by omega)
      htQ, hz] at hh
    contradiction
  have he : q = 72*r := by omega
  have hpos : 0 < r := by
    by_contra! hz
    have h0 : r=0 := by omega
    rw [h0, mul_zero] at he
    simp [h0, he] at decomp
    omega
  have h := translate 0 0
  rw [first 0 (by omega)] at h
  simp only [zero_add] at h
  rw [he, boundary hL hn r hpos hr (72*r) le_rfl (by omega), Nat.sub_self] at h
  exact (by decide : tail 0 ≠ true) h

open Classical in
private noncomputable def losing (W : ℕ → Prop) (x : ℤ) : Bool :=
  if x < 0 then false else decide (¬ W x.toNat)

private theorem losing_nat (W : ℕ → Prop) (x : ℕ) : losing W x = true ↔ ¬ W x := by
  classical
  simp [losing]

private theorem losing_rule {W : ℕ → Prop} {n : ℕ} (hW : OMA.S_oeis_a389689.IsOutcome
    (OMA.S_oeis_a389689.S n) W) : Rule n (losing W) := by
  classical
  refine ⟨fun x h => by simp [losing, h], ?_⟩
  intro x hx
  have cast_x : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  have cast_sub (s : ℕ) (hs : s ≤ x.toNat) : ((x.toNat-s : ℕ) : ℤ) = x - s := by
    rw [Nat.cast_sub hs, cast_x]
  have outcome := hW x.toNat
  change W x.toNat ↔ ∃ s ∈ S n, s ≤ x.toNat ∧ ¬ W (x.toNat-s) at outcome
  rw [← cast_x, losing_nat, cast_x, outcome]
  push Not
  constructor
  · intro h s hs
    by_cases bound : s ≤ x.toNat
    · rw [← cast_sub s bound]
      exact Bool.eq_false_of_not_eq_true (fun hg => ((losing_nat _ _).mp hg) (h s hs bound))
    · simp [losing, show x-(s : ℤ) < 0 by omega]
  · intro h s hs bound
    by_contra bad
    have hf := h s hs
    rw [← cast_sub s bound, (losing_nat _ _).mpr bad] at hf
    contradiction

private theorem eventual_losing {W : ℕ → Prop} (p N : ℕ) :
    (∀ m : ℕ, N ≤ m → losing W ((m : ℤ)+p) = losing W m) ↔
     (∀ m : ℕ, N ≤ m → (W (m+p) ↔ W m)) := by
  constructor
  · intro h m hm
    have H := h m hm
    rw [← Nat.cast_add] at H
    have hn : ¬ W (m+p) ↔ ¬ W m := by
      rw [← losing_nat W (m+p), ← losing_nat W m, H]
    simpa only [not_not] using not_congr hn
  · intro h m hm
    rw [← Nat.cast_add]
    apply Bool.eq_iff_iff.mpr
    rw [losing_nat, losing_nat, h m hm]

end A389689

open Filter OMA.S_oeis_a389689 A389689 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389689.main := by
  intro W hW
  apply tendsto_atTop.2
  intro B
  obtain ⟨K, hK⟩ := exists_nat_ge B
  filter_upwards [eventually_ge_atTop (100*(K+2)+1 : ℕ)] with n hn
  have hn0 : 0 < n := by omega
  have hL := losing_rule (hW n hn0)
  let P : Set ℕ := {p | 0 < p ∧ ∃ N : ℕ, ∀ m ≥ N, W n (m+p) ↔ W n m}
  have hP : P.Nonempty := by
    obtain ⟨p, hp, N, hN⟩ := some_period hn0 hL
    exact ⟨p, hp, N, (eventual_losing p N).mp hN⟩
  obtain ⟨hp, N, hN⟩ : per (W n) ∈ P := Nat.sInf_mem hP
  by_contra! hB
  have hreal : (per (W n) : ℝ) < B*n := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hB
  have hbound : (per (W n) : ℝ) ≤ (K:ℝ)*n :=
    hreal.le.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  have hbound' : per (W n) ≤ K*n := by exact_mod_cast hbound
  exact no_short_period hL (by omega) hp hbound'
    (pure_period hn0 hL ((eventual_losing _ N).mpr hN))
