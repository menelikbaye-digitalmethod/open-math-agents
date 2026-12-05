import OMAStatements.S_oeis_a356377

namespace OMA.R_oeis_a356377_R1

open OMA.S_oeis_a356377

private theorem row_index (n : ℕ) :
    ∃ f : ℕ → ℕ, (∀ i, row (n + 1) i = row n (f i)) ∧
      Function.Injective f ∧ ∀ i, f i ≠ n := by
  let f (i : ℕ) := if i < 2 * n then
    if i % 2 = 0 then 2 * n - i / 2 else n - 1 - i / 2
    else i + 1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < 2 * n <;> by_cases he : i % 2 = 0 <;> simp [row, f, pick, hi, he]
  · intro i j h
    dsimp only [f] at h
    split_ifs at h <;> omega
  · intro i
    dsimp only [f]
    split_ifs <;> omega

private theorem row_injective (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero => intro i j h; simpa [row] using h
  | succ n ih =>
    obtain ⟨f, hf, hinj, _⟩ := row_index n
    intro i j h
    rw [hf, hf] at h
    exact hinj (ih h)

private theorem removed (n k i : ℕ) : row (n + 1 + k) i ≠ d n := by
  induction k generalizing i with
  | zero =>
    obtain ⟨f, hf, _, hskip⟩ := row_index n
    intro h
    exact hskip i (row_injective n ((hf i).symm.trans h))
  | succ k ih =>
    obtain ⟨f, hf, _, _⟩ := row_index (n + 1 + k)
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, hf]
    exact ih (f i)

theorem diagonal_injective : Function.Injective d := by
  have earlier {n m : ℕ} (h : n < m) : d m ≠ d n := by
    simpa only [show n + 1 + (m - (n + 1)) = m by omega, d] using
      removed n (m - (n + 1)) m
  intro n m h
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact (earlier hlt h.symm).elim
  · exact heq
  · exact (earlier hgt h).elim

private theorem row_tail (n i : ℕ) (h : 2 * n ≤ i + 2) : row n i = i + n + 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hfar : ¬ i < 2 * n := by omega
    simp only [row, if_neg hfar]
    rw [ih (i + 1) (by omega)]
    omega

/-- In row n the coordinates of column i are i + 2 and 2n + 1 minus i.
The diagonal is exactly the orientation in which the first exceeds the second by one. -/
private theorem transfer (step : ℕ × ℕ → ℕ × ℕ)
    (hrule : ∀ a b, step (a, b) = if a < b then (b - a + 2, 2 * a)
      else (2 * b, a - b + 2))
    (k n i : ℕ) (hi : i ≤ 2 * n)
    (hit : let v := step^[k] (i + 2, 2 * n + 1 - i); v.1 = v.2 + 1) :
    ∃ m, d m = row n i := by
  induction k generalizing n i with
  | zero =>
    change i + 2 = (2 * n + 1 - i) + 1 at hit
    exact ⟨n, by rw [show i = n by omega]; rfl⟩
  | succ k ih =>
    by_cases heq : i = n
    · exact ⟨n, by subst i; rfl⟩
    have move : ∃ j ≤ 2 * (n + 1), row (n + 1) j = row n i ∧
        step (i + 2, 2 * n + 1 - i) = (j + 2, 2 * (n + 1) + 1 - j) := by
      by_cases hleft : i < n
      · let j := 2 * (n - 1 - i) + 1
        refine ⟨j, by dsimp [j]; omega, ?_, ?_⟩
        · have hj : j < 2 * n := by dsimp [j]; omega
          have hodd : j % 2 ≠ 0 := by dsimp [j]; omega
          calc
            row (n + 1) j = row n (n - 1 - j / 2) := by simp [row, hj, hodd, pick]
            _ = row n i := congrArg (row n) (by dsimp [j]; omega)
        · rw [hrule, if_pos (by omega)]
          apply Prod.ext <;> dsimp [j] <;> omega
      · let j := 2 * (2 * n - i)
        refine ⟨j, by dsimp [j]; omega, ?_, ?_⟩
        · have hj : j < 2 * n := by dsimp [j]; omega
          have heven : j % 2 = 0 := by dsimp [j]; omega
          calc
            row (n + 1) j = row n (2 * n - j / 2) := by simp [row, hj, heven, pick]
            _ = row n i := congrArg (row n) (by dsimp [j]; omega)
        · rw [hrule, if_neg (by omega)]
          apply Prod.ext <;> dsimp [j] <;> omega
    obtain ⟨j, hj, hrow, hstep⟩ := move
    dsimp only at hit
    rw [Function.iterate_succ_apply, hstep] at hit
    simpa only [hrow] using ih (n + 1) j hj hit

private theorem fresh_entry (m : ℕ) (hm : 6 ≤ m) :
    ∃ n i, i ≤ 2 ∧ i ≤ n ∧ row n (2 * i) = m := by
  let r := (m + 1) / 3
  let i := 3 * r + 1 - m
  have hi : i ≤ 2 := by dsimp [i, r]; omega
  have hir : i < r := by dsimp [i, r]; omega
  refine ⟨r + 1, i, hi, by omega, ?_⟩
  have hwin : 2 * i < 2 * r := by omega
  have heq : row (r + 1) (2 * i) = row r (2 * r - i) := by
    simp [row, hwin, pick]
  rw [heq, row_tail r (2 * r - i) (by omega)]
  dsimp [i, r]
  omega

/-- From each of the three possible entry columns, the two coordinates eventually differ by one. -/
def H1 : Prop :=
  let step (v : ℕ × ℕ) := if v.1 < v.2 then (v.2 - v.1 + 2, 2 * v.1)
    else (2 * v.2, v.1 - v.2 + 2)
  ∀ i j : ℕ, i ≤ 2 → ∃ k r : ℕ,
    step^[k] (2 * i + 2, 2 * j + 1) = (r + 2, r + 1) ∨
    step^[k] (2 * i + 2, 2 * j + 1) = (r + 1, r + 2)

/-- The opposite ordering at first contact leads to this single family of starting pairs. -/
def H2 : Prop :=
  let step (v : ℕ × ℕ) := if v.1 < v.2 then (v.2 - v.1 + 2, 2 * v.1)
    else (2 * v.2, v.1 - v.2 + 2)
  ∀ r : ℕ, ∃ k : ℕ,
    let v := step^[k] (3, 2 * (r + 1))
    v.1 = v.2 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356377.main := by
  let step (v : ℕ × ℕ) := if v.1 < v.2 then (v.2 - v.1 + 2, 2 * v.1)
    else (2 * v.2, v.1 - v.2 + 2)
  have hrule (a b : ℕ) : step (a, b) = if a < b then (b - a + 2, 2 * a)
      else (2 * b, a - b + 2) := rfl
  intro hnear horient m hm
  suffices occurs : ∃ n, d n = m by
    obtain ⟨n, hn⟩ := occurs
    exact ⟨n, hn, fun j hj => diagonal_injective (hj.trans hn.symm)⟩
  by_cases hsmall : m < 6
  · interval_cases m
    · exact ⟨0, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
  obtain ⟨n, i, hi, hin, hentry⟩ := fresh_entry m (by omega)
  obtain ⟨k, r, hnear⟩ := hnear i (n - i) hi
  have coord : 2 * (n - i) + 1 = 2 * n + 1 - 2 * i := by omega
  change step^[k] (2 * i + 2, 2 * (n - i) + 1) = (r + 2, r + 1) ∨
    step^[k] (2 * i + 2, 2 * (n - i) + 1) = (r + 1, r + 2) at hnear
  rw [coord] at hnear
  rw [← hentry]
  rcases hnear with h | h
  · apply transfer step hrule k n (2 * i) (by omega)
    dsimp only
    rw [h]
  · obtain ⟨l, hl⟩ := horient r
    apply transfer step hrule (l + (k + 1)) n (2 * i) (by omega)
    dsimp only
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', h, hrule, if_pos (by omega)]
    have hd : r + 2 - (r + 1) + 2 = 3 := by omega
    rw [hd]
    exact hl

end OMA.R_oeis_a356377_R1
