import OMAStatements.S_oeis_a341261

/-!
# Proof for OEIS A341261: numbers occurring twice in the Wythoff ceiling array

Outline. Write `fa n = ⌊n φ⌋` (lower Wythoff), `A` and `B` for the lower and upper Wythoff
sets, and `sg` for the successor map along rows of the Wythoff array. The positive integers are
coded by a fixed point `u` of a 7-letter substitution refining the Fibonacci substitution (the
same coding as in the proof for A341262). Rows of the ceiling array are `W n 1 = fa n + n`
(letter `5` or `6`, all of `B`), `W n 2 = fa (fa n + n + 1)` (letter `1`), `W n 3 = fa (W n 2)`
(letter `2`, column 1 of the Wythoff array) and then `W n (i + 3) = sg^[i] (W n 3)`, with letters
`4` or `6` from column 4 on. Since `sg` is injective and never lands on letters `≤ 2`, the
entries in columns `≥ 2` are pairwise distinct, as are those of column 1. Hence `m` occurs
twice iff it lies both in column 1 and in some column `≥ 4`, which happens iff `u m = 6`.
All length-14 factors of `u` lie in an explicit set `X` of words closed under the substitution
(checked by `decide`), and the letter `6` recurs after `3, 5, 10` or `13` steps in each of
them. The first terms `10, 23, 26, 31, ..., 68, 78` show that all four gaps occur.
-/

namespace OMA.P341261

open Real

/-- Lower Wythoff sequence `⌊n φ⌋`. -/
noncomputable def fa (n : ℕ) : ℕ := ⌊(n : ℝ) * goldenRatio⌋₊

def IsA (m : ℕ) : Prop := ∃ k, 0 < k ∧ fa k = m
def IsB (m : ℕ) : Prop := ∃ k, 0 < k ∧ fa k + k = m

theorem v48 : fa 0 = 0 := by simp [fa]

theorem qb (n : ℕ) (hn : 0 < n) :
    0 < (n : ℝ) * goldenRatio - fa n ∧ (n : ℝ) * goldenRatio - fa n < 1 := by
  have hle : (fa n : ℝ) ≤ (n : ℝ) * goldenRatio :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) goldenRatio_pos.le)
  have hne := (goldenRatio_irrational.natCast_mul hn.ne').ne_nat (fa n)
  have hlt : (n : ℝ) * goldenRatio < fa n + 1 := Nat.lt_floor_add_one _
  exact ⟨sub_pos.mpr (lt_of_le_of_ne hle hne.symm), by linarith⟩

theorem z3 : fa 1 = 1 := by
  simp only [fa, Nat.cast_one, one_mul]
  apply (Nat.floor_eq_iff goldenRatio_pos.le).mpr
  exact ⟨by simpa using one_lt_goldenRatio.le, by norm_num; exact goldenRatio_lt_two⟩

theorem q6 (n : ℕ) : fa n + 1 ≤ fa (n + 1) ∧ fa (n + 1) ≤ fa n + 2 := by
  have h0 : (0 : ℝ) ≤ n * goldenRatio := by positivity
  have h1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * goldenRatio := by positivity
  have e1 := Nat.floor_le h0
  have e2 := Nat.lt_floor_add_one ((n : ℝ) * goldenRatio)
  have e3 := Nat.floor_le h1
  have e4 := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * goldenRatio)
  have g1 := one_lt_goldenRatio
  have g2 := goldenRatio_lt_two
  unfold fa
  push_cast at e3 e4 ⊢
  constructor
  · apply Nat.le_floor
    push_cast
    nlinarith
  · have : (⌊((n : ℝ) + 1) * goldenRatio⌋₊ : ℝ) < ⌊(n : ℝ) * goldenRatio⌋₊ + 3 := by nlinarith
    have : ⌊((n : ℝ) + 1) * goldenRatio⌋₊ < ⌊(n : ℝ) * goldenRatio⌋₊ + 3 := by exact_mod_cast this
    omega

theorem fa_strictMono : StrictMono fa :=
  strictMono_nat_of_lt_succ (fun n => by have := (q6 n).1; omega)

theorem qs {x y : ℕ} (h : fa x = fa y) : x = y := fa_strictMono.injective h

theorem fa_lt_iff {x y : ℕ} : fa x < fa y ↔ x < y := fa_strictMono.lt_iff_lt

theorem fa_le_iff {x y : ℕ} : fa x ≤ fa y ↔ x ≤ y := fa_strictMono.le_iff_le

theorem qv (n : ℕ) : n ≤ fa n := by
  induction n with
  | zero => simp [v48]
  | succ n ih => have := (q6 n).1; omega

theorem v53 : fa 2 = 3 := by
  have h1 : fa 1 + 1 ≤ fa 2 ∧ fa 2 ≤ fa 1 + 2 := q6 1
  rw [z3] at h1
  -- fa 2 ∈ {2, 3}; show fa 2 ≠ 2
  have : fa 2 ≠ 2 := by
    intro h
    have hb := Nat.lt_floor_add_one (((2 : ℕ) : ℝ) * goldenRatio)
    have : (3 : ℝ) < 2 * goldenRatio := by
      have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      rw [goldenRatio]; linarith
    have hfl : (fa 2 : ℝ) = 2 := by exact_mod_cast h
    unfold fa at hfl
    push_cast at hb hfl
    linarith
  omega

theorem v32 {n : ℕ} (hn : 2 ≤ n) : n < fa n := by
  induction n, hn using Nat.le_induction with
  | base => rw [v53]; norm_num
  | succ n hn ih => have := (q6 n).1; omega

theorem v0 {n : ℕ} (hn : 0 < n) : 0 < fa n := by have := qv n; omega

theorem qz {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    0 < x * y ∧ x * y < 1 := by
  refine ⟨mul_pos hx.1 hy.1, ?_⟩
  calc x * y < x * 1 := mul_lt_mul_of_pos_left hy.2 hx.1
       _ < 1 := by simpa using hx.2

theorem AA (n : ℕ) (hn : 0 < n) : fa (fa n) + 1 = fa n + n := by
  let t := (n : ℝ) * goldenRatio - fa n
  have ht : 0 < t ∧ t < 1 := qb n hn
  have hp : 0 < t * (goldenRatio - 1) ∧ t * (goldenRatio - 1) < 1 :=
    qz ht ⟨by linarith [one_lt_goldenRatio], by linarith [goldenRatio_lt_two]⟩
  have he : (fa n : ℝ) * goldenRatio = fa n + (n : ℝ) - t * (goldenRatio - 1) := by
    dsimp only [t]
    linear_combination (n : ℝ) * goldenRatio_sq
  have hf : fa (fa n) = fa n + n - 1 := by
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).2
    rw [Nat.cast_sub (by omega : 1 ≤ fa n + n), Nat.cast_add, Nat.cast_one]
    constructor <;> linarith only [he, hp.1, hp.2]
  omega

theorem AB (n : ℕ) (hn : 0 < n) : fa (fa n + n) = fa n + (fa n + n) := by
  let t := (n : ℝ) * goldenRatio - fa n
  have ht : 0 < t ∧ t < 1 := qb n hn
  have hp : 0 < t * (2 - goldenRatio) ∧ t * (2 - goldenRatio) < 1 :=
    qz ht ⟨by linarith [goldenRatio_lt_two], by linarith [one_lt_goldenRatio]⟩
  have he : ((fa n : ℝ) + n) * goldenRatio = fa n + ((fa n : ℝ) + n) + t * (2 - goldenRatio) := by
    dsimp only [t]
    linear_combination (n : ℝ) * goldenRatio_sq
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).2
  push_cast
  constructor <;> linarith only [he, hp.1, hp.2]

open scoped symmDiff in
theorem qf (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ((n : ℤ) ∈ {beattySeq x k | k > 0}) ↔
    ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * x⌋₊ = n := by
  constructor
  · rintro ⟨k, hk, he⟩
    lift k to ℕ using hk.le with k
    refine ⟨k, by exact_mod_cast hk, ?_⟩
    have hfloor : (⌊(k : ℝ) * x⌋₊ : ℤ) = n := by
      rw [Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) hx)]
      simpa [beattySeq] using he
    exact_mod_cast hfloor
  · rintro ⟨k, hk, he⟩
    refine ⟨(k : ℤ), by exact_mod_cast hk, ?_⟩
    simpa [beattySeq, ← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) hx)]
      using (show (⌊(k : ℝ) * x⌋₊ : ℤ) = n by exact_mod_cast he)

theorem v23 (k : ℕ) : fa k + k = ⌊(k : ℝ) * goldenRatio ^ 2⌋₊ := by
  unfold fa
  rw [goldenRatio_sq, mul_add, mul_one,
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg k) goldenRatio_pos.le)]

open scoped symmDiff in
theorem v7 (n : ℕ) (hn : 0 < n) :
    (IsA n ∧ ¬ IsB n) ∨ (IsB n ∧ ¬ IsA n) := by
  have hc : Real.HolderConjugate goldenRatio (goldenRatio ^ 2) := by
    refine Real.holderConjugate_iff.mpr ⟨one_lt_goldenRatio, ?_⟩
    rw [← inv_pow, inv_goldenRatio]
    nlinarith [goldenConj_sq]
  have h : (n : ℤ) ∈ {beattySeq goldenRatio k | k > 0} ∆ {beattySeq (goldenRatio ^ 2) k | k > 0} := by
    rw [Irrational.beattySeq_symmDiff_beattySeq_pos hc goldenRatio_irrational]
    change (0 : ℤ) < n
    exact_mod_cast hn
  have e1 : IsA n ↔ ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * goldenRatio⌋₊ = n := Iff.rfl
  have e2 : IsB n ↔ ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * goldenRatio ^ 2⌋₊ = n := by
    unfold IsB; simp only [v23]
  rw [e1, e2]
  simpa only [Set.mem_symmDiff, qf goldenRatio goldenRatio_pos.le,
      qf (goldenRatio ^ 2) (sq_nonneg _)] using h

theorem z7 {m : ℕ} (h : IsA m) : 0 < m := by
  obtain ⟨k, hk, rfl⟩ := h; exact v0 hk

theorem IsB_pos {m : ℕ} (h : IsB m) : 0 < m := by
  obtain ⟨k, hk, rfl⟩ := h; omega

theorem v4 {m : ℕ} (hA : IsA m) (hB : IsB m) : False := by
  rcases v7 m (z7 hA) with h | h
  · exact h.2 hB
  · exact h.2 hA

theorem v1 {m : ℕ} (hm : 0 < m) : IsA m ∨ IsB m := by
  rcases v7 m hm with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem qg {k : ℕ} (hk : 0 < k) : IsA (fa k) := ⟨k, hk, rfl⟩

theorem IsB_iff {m : ℕ} : IsB m ↔ ∃ y, IsA y ∧ m = fa y + 1 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨fa k, qg hk, (AA k hk).symm⟩
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (AA k hk).symm⟩

theorem qw (n : ℕ) : fa (n + 1) = fa n + 2 ↔ IsA n := by
  have hs := q6 n
  constructor
  · intro h
    have hnA : ¬ IsA (fa n + 1) := by
      rintro ⟨k, hk, hk2⟩
      have h1 : fa n < fa k := by omega
      have h2 : fa k < fa (n + 1) := by omega
      rw [fa_lt_iff] at h1 h2
      omega
    rcases v1 (by omega : 0 < fa n + 1) with hA | hB
    · exact absurd hA hnA
    · obtain ⟨y, hy, hy2⟩ := IsB_iff.mp hB
      have : n = y := qs (by omega)
      rw [this]; exact hy
  · intro hA
    have hB : IsB (fa n + 1) := IsB_iff.mpr ⟨n, hA, rfl⟩
    by_contra hne
    have : fa (n + 1) = fa n + 1 := by omega
    exact v4 ⟨n + 1, by omega, this⟩ hB

theorem v19 (n : ℕ) (h : ¬ IsA n) : fa (n + 1) = fa n + 1 := by
  have hs := q6 n
  have := (qw n).not.mpr h
  omega

theorem qn (n : ℕ) (h : IsA n) : fa (n + 1) = fa n + 2 := (qw n).mpr h

theorem not_IsA_zero : ¬ IsA 0 := fun h => by have := z7 h; omega

theorem q7 {m : ℕ} (h : IsB m) : ¬ IsA m := fun hA => v4 hA h

theorem v24 {m : ℕ} (h : IsA m) : ¬ IsB m := fun hB => v4 h hB

theorem q8 {m : ℕ} (hm : 0 < m) (h : ¬ IsA m) : IsB m := by
  rcases v1 hm with h1 | h1
  · exact absurd h1 h
  · exact h1

end OMA.P341261

namespace OMA.P341261

def f0 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 3
  | _ => 4

def f1 : ℕ → ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 6
  | 3 => 5
  | 4 => 6
  | 5 => 5
  | _ => 6

def img (l : ℕ) : List ℕ := if l ≤ 4 then [f0 l, f1 l] else [f0 l]

def mu (w : List ℕ) : List ℕ := w.flatMap img

def X : List (List ℕ) :=
  [[0, 5, 3, 1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2],
   [1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5, 4, 1],
   [1, 5, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 3, 1],
   [1, 5, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6, 3, 1],
   [1, 5, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1],
   [1, 5, 2, 5, 4, 1, 6, 3, 1, 5, 2, 5, 4, 1],
   [1, 5, 2, 5, 4, 1, 6, 3, 1, 6, 2, 5, 3, 1],
   [1, 6, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5, 4, 1],
   [1, 6, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 4, 1],
   [1, 6, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6, 3, 1],
   [1, 6, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1],
   [1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 3, 1],
   [1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 4, 1],
   [1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 5, 2],
   [1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 6, 2],
   [1, 6, 3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 3, 1],
   [1, 6, 3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 4, 1],
   [2, 5, 3, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2],
   [2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3],
   [2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 4, 1, 5, 2],
   [2, 5, 4, 1, 5, 2, 5, 3, 1, 6, 3, 1, 6, 2],
   [2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 5, 2],
   [2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 6, 2],
   [2, 5, 4, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2],
   [2, 5, 4, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3],
   [3, 1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5, 4],
   [3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6, 3],
   [3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3],
   [3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5, 4],
   [3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 4],
   [3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6, 3],
   [3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3],
   [3, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 3],
   [3, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 4],
   [3, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 5],
   [3, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 6],
   [3, 1, 6, 3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 3],
   [3, 1, 6, 3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 4],
   [4, 1, 5, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 3],
   [4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 5, 2, 5, 4],
   [4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 6, 2, 5, 3],
   [4, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 3],
   [4, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 4],
   [4, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 5],
   [4, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 6],
   [5, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5],
   [5, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6],
   [5, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6, 3, 1, 6],
   [5, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 5],
   [5, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 6],
   [5, 2, 5, 4, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5],
   [5, 2, 5, 4, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6],
   [5, 3, 1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5],
   [5, 3, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5],
   [5, 3, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1],
   [5, 3, 1, 6, 3, 1, 6, 2, 5, 4, 1, 5, 2, 5],
   [5, 4, 1, 5, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5],
   [5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 5, 2, 5],
   [5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 6, 2, 5],
   [5, 4, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5],
   [5, 4, 1, 6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1],
   [6, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5, 4, 1, 5],
   [6, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5, 4, 1, 5],
   [6, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6, 3, 1, 6],
   [6, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6, 3, 1, 5],
   [6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6],
   [6, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6],
   [6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 5, 2, 5],
   [6, 3, 1, 6, 2, 5, 3, 1, 6, 3, 1, 6, 2, 5],
   [6, 3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 3, 1, 6],
   [6, 3, 1, 6, 2, 5, 4, 1, 5, 2, 5, 4, 1, 6]]
end OMA.P341261

namespace OMA.P341261

theorem v46 (x : ℕ) : f0 x ≤ 4 := by
  unfold f0; split <;> omega

theorem v18 (x : ℕ) : 5 ≤ f1 x ∧ f1 x ≤ 6 := by
  unfold f1; split <;> omega

theorem z0 (x : ℕ) : f0 x ≤ 2 ↔ x ≤ 4 := by
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [f0]
  | n + 6 => simp [f0]

noncomputable def q0 (p : ℕ) : ℕ := Nat.findGreatest (fun q => fa q ≤ p) p

theorem qe {p : ℕ} (hp : 1 ≤ p) :
    1 ≤ q0 p ∧ fa (q0 p) ≤ p ∧ p < fa (q0 p + 1) := by
  have h1 : fa 1 ≤ p := by rw [z3]; exact hp
  refine ⟨Nat.le_findGreatest hp h1, Nat.findGreatest_spec (P := fun q => fa q ≤ p) hp h1, ?_⟩
  by_cases hq : q0 p + 1 ≤ p
  · have := Nat.findGreatest_is_greatest (P := fun q => fa q ≤ p) (Nat.lt_succ_self (q0 p)) hq
    simp only [not_le] at this
    exact this
  · have := qv (q0 p + 1); omega

theorem z1 {p q : ℕ} (hq : 1 ≤ q) (h1 : fa q ≤ p) (h2 : p < fa (q + 1)) :
    q0 p = q := by
  have hp : 1 ≤ p := by have := qv q; omega
  obtain ⟨_, h3, h4⟩ := qe hp
  have a1 : q0 p < q + 1 := fa_lt_iff.mp (by omega)
  have a2 : q < q0 p + 1 := fa_lt_iff.mp (by omega)
  omega

theorem v8 {p : ℕ} (hp : 2 ≤ p) : q0 p < p := by
  obtain ⟨h1, h2, _⟩ := qe (by omega : 1 ≤ p)
  by_cases hq : 2 ≤ q0 p
  · have := v32 hq; omega
  · omega

/-- The coding of positions by the substitution: letters 0..6 stand for
`Zs, Zo, Ze, Eo, Ee, Oo, Oe`. -/
noncomputable def u (p : ℕ) : ℕ :=
  if _h : p ≤ 1 then 0 else
    if fa (q0 p) = p then f0 (u (q0 p)) else f1 (u (q0 p))
termination_by p
decreasing_by all_goals exact v8 (by omega)

theorem v33 : u 1 = 0 := by rw [u]; simp

theorem qi {q : ℕ} (hq : 1 ≤ q) : u (fa q) = f0 (u q) := by
  rcases Nat.lt_or_ge q 2 with h | h
  · have : q = 1 := by omega
    subst this; rw [z3, v33]; rfl
  · have h3 := v32 h
    have hpar : q0 (fa q) = q := z1 hq le_rfl (fa_lt_iff.mpr (by omega))
    rw [u, dif_neg (by omega), hpar, if_pos rfl]

theorem qh {q : ℕ} (hq : 1 ≤ q) (hA : IsA q) : u (fa q + 1) = f1 (u q) := by
  have h2 := qn q hA
  have h3 := qv q
  have hpar : q0 (fa q + 1) = q := z1 hq (by omega) (by omega)
  rw [u, dif_neg (by omega), hpar, if_neg (by omega)]

theorem z9 (p : ℕ) : u p ≤ 6 := by
  rw [u]
  split_ifs
  · omega
  · have := v46 (u (q0 p)); omega
  · exact (v18 _).2

theorem z4 {p : ℕ} (hp : 1 ≤ p) :
    (∃ q, 1 ≤ q ∧ p = fa q) ∨ (∃ q, 1 ≤ q ∧ IsA q ∧ p = fa q + 1) := by
  obtain ⟨h1, h2, h3⟩ := qe hp
  have h4 := q6 (q0 p)
  by_cases he : fa (q0 p) = p
  · exact Or.inl ⟨q0 p, h1, he.symm⟩
  · exact Or.inr ⟨q0 p, h1, (qw _).mp (by omega), by omega⟩

theorem q1 {p : ℕ} (hp : 1 ≤ p) : 5 ≤ u p ↔ IsB p := by
  rcases z4 hp with ⟨q, hq, rfl⟩ | ⟨q, hq, hA, rfl⟩
  · rw [qi hq]
    have := v46 (u q)
    constructor
    · intro h; omega
    · intro h; exact absurd (qg hq) (q7 h)
  · rw [qh hq hA]
    exact ⟨fun _ => IsB_iff.mpr ⟨q, hA, rfl⟩, fun _ => (v18 _).1⟩

theorem q4 {p : ℕ} (hp : 1 ≤ p) : u p ≤ 4 ↔ IsA p := by
  constructor
  · intro h
    by_contra hA
    have := (q1 hp).mpr (q8 (by omega) hA)
    omega
  · intro h
    by_contra h2
    exact v24 h ((q1 hp).mp (by omega))

theorem v20 {p : ℕ} (hp : 1 ≤ p) : u p ≤ 2 ↔ ∃ y, IsA y ∧ p = fa y := by
  rcases z4 hp with ⟨q, hq, rfl⟩ | ⟨q, hq, hA, rfl⟩
  · rw [qi hq, z0, q4 hq]
    constructor
    · intro h; exact ⟨q, h, rfl⟩
    · rintro ⟨y, hy, he⟩
      rw [qs he]; exact hy
  · rw [qh hq hA]
    have := (v18 (u q)).1
    constructor
    · intro h; omega
    · rintro ⟨y, hy, he⟩
      exact absurd (he ▸ qg (z7 hy)) (q7 (IsB_iff.mpr ⟨q, hA, rfl⟩))

open Classical in
/-- The successor map along rows of the Wythoff array. -/
noncomputable def sg (x : ℕ) : ℕ := if IsA x then fa x + 1 else fa x

theorem v62 (x : ℕ) : x ≤ sg x := by
  unfold sg; have := qv x; split_ifs <;> omega

theorem q9 {x : ℕ} (h : IsA x) : sg x = fa x + 1 := by unfold sg; rw [if_pos h]

theorem q2 {x : ℕ} (h : ¬ IsA x) : sg x = fa x := by unfold sg; rw [if_neg h]

theorem v63 {x : ℕ} (hx : 0 < x) : sg (sg x) = sg x + x := by
  by_cases hA : IsA x
  · obtain ⟨m, hm, rfl⟩ := hA
    have e1 : sg (fa m) = fa m + m := by rw [q9 (qg hm)]; exact AA m hm
    rw [e1]
    have hB : IsB (fa m + m) := ⟨m, hm, rfl⟩
    rw [q2 (q7 hB), AB m hm]
    omega
  · have hB := q8 hx hA
    rw [q2 hA, q9 (qg hx)]
    exact AA x hx

/-- `γ = e` letters: `Ze, Ee, Oe`. -/
def qo (l : ℕ) : Prop := l = 2 ∨ l = 4 ∨ l = 6

theorem v49 {x : ℕ} (hx : 1 ≤ x) : qo (u (sg x)) ↔ qo (u x) := by
  have h6 := z9 x
  by_cases hA : IsA x
  · rw [q9 hA, qh hx hA]
    have h4 := (q4 hx).mpr hA
    unfold qo f1
    interval_cases (u x) <;> simp
  · rw [q2 hA, qi hx]
    have h5 := (q1 hx).mpr (q8 (by omega) hA)
    unfold qo f0
    interval_cases (u x) <;> simp

theorem qp {x : ℕ} (hx : 1 ≤ x) (i : ℕ) : 1 ≤ sg^[i] x := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact le_trans ih (v62 _)

theorem v9 {x : ℕ} (hx : 1 ≤ x) (i : ℕ) : qo (u (sg^[i] x)) ↔ qo (u x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', v49 (qp hx i), ih]

theorem v50 : ∀ m : ℕ, 1 ≤ m → ∃ c i : ℕ, 1 ≤ c ∧ u c ≤ 2 ∧ m = sg^[i] c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h2 : u m ≤ 2
    · exact ⟨m, 0, hm, h2, rfl⟩
    · rcases z4 hm with ⟨q, hq, rfl⟩ | ⟨q, hq, hA, rfl⟩
      · rw [qi hq, z0, q4 hq] at h2
        have hq2 : 2 ≤ q := by
          by_contra hlt
          have : q = 1 := by omega
          subst this
          exact h2 ⟨1, by norm_num, z3⟩
        obtain ⟨c, i, hc, hu, he⟩ := ih q (v32 hq2) hq
        refine ⟨c, i + 1, hc, hu, ?_⟩
        rw [Function.iterate_succ_apply', ← he, q2 h2]
      · obtain ⟨c, i, hc, hu, he⟩ := ih q (by have := qv q; omega) hq
        refine ⟨c, i + 1, hc, hu, ?_⟩
        rw [Function.iterate_succ_apply', ← he, q9 hA]

end OMA.P341261

namespace OMA.P341261

noncomputable def seg (p L : ℕ) : List ℕ := (List.range L).map (fun i => u (p + i))

theorem qt (p L1 L2 : ℕ) : seg p (L1 + L2) = seg p L1 ++ seg (p + L1) L2 := by
  unfold seg
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp, add_assoc]

theorem qk (p L : ℕ) : (seg p L).length = L := by simp [seg]

theorem v42 (p : ℕ) : seg p 0 = [] := by simp [seg]

theorem v5 (p : ℕ) : seg p 1 = [u p] := by simp [seg]

theorem v51 (p : ℕ) : seg p 2 = [u p, u (p + 1)] := by
  simp [seg, List.range_succ]

theorem v64 {r : ℕ} (hr : 1 ≤ r) : img (u r) = seg (fa r) (fa (r + 1) - fa r) := by
  by_cases hA : IsA r
  · have h4 := (q4 hr).mpr hA
    rw [qn r hA, show fa r + 2 - fa r = 2 by omega, v51, qi hr, qh hr hA]
    simp [img, h4]
  · have h5 := (q1 hr).mpr (q8 (by omega) hA)
    rw [v19 r hA, show fa r + 1 - fa r = 1 by omega, v5, qi hr]
    simp [img, show ¬ u r ≤ 4 by omega]

theorem v39 (l1 l2 : List ℕ) : mu (l1 ++ l2) = mu l1 ++ mu l2 := by
  simp [mu, List.flatMap_append]

theorem z8 {x y : ℕ} (h : x ≤ y) : fa x ≤ fa y := fa_le_iff.mpr h

theorem v47 {q : ℕ} (hq : 1 ≤ q) (L : ℕ) : mu (seg q L) = seg (fa q) (fa (q + L) - fa q) := by
  induction L with
  | zero => simp [v42, mu]
  | succ L ih =>
    rw [qt, v5, v39, ih]
    have : mu [u (q + L)] = img (u (q + L)) := by simp [mu]
    rw [this, v64 (by omega)]
    have m1 : fa q ≤ fa (q + L) := z8 (by omega)
    have m2 : fa (q + L) ≤ fa (q + L + 1) := z8 (by omega)
    rw [show fa (q + (L + 1)) - fa q = (fa (q + L) - fa q) + (fa (q + L + 1) - fa (q + L)) by
      rw [show q + (L + 1) = q + L + 1 by omega]; omega, qt]
    congr 2
    omega

theorem v10 (q L : ℕ) : fa q + L ≤ fa (q + L) := by
  induction L with
  | zero => simp
  | succ L ih => have := (q6 (q + L)).1; rw [show q + (L + 1) = q + L + 1 by omega]; omega

theorem z2 (p0 M d : ℕ) (h : d + 14 ≤ M) :
    ((seg p0 M).drop d).take 14 = seg (p0 + d) 14 := by
  rw [show M = d + (14 + (M - d - 14)) by omega, qt, qt]
  rw [List.drop_left' (qk _ _), List.take_left' (qk _ _)]

noncomputable def q5 (p : ℕ) : List ℕ := seg p 14

theorem v25 {p : ℕ} (hp : 2 ≤ p) : ∃ q, 1 ≤ q ∧ q < p ∧
    (q5 p = (mu (q5 q)).take 14 ∨
      (u q ≤ 4 ∧ q5 p = ((mu (q5 q)).drop 1).take 14)) := by
  have hp1 : 1 ≤ p := by omega
  have hlt := v8 hp
  obtain ⟨h1, h2, h3⟩ := qe hp1
  set q := q0 p with hqdef
  refine ⟨q, h1, hlt, ?_⟩
  unfold q5
  rw [v47 h1]
  have hs := q6 q
  by_cases he : fa q = p
  · left
    have := z2 (fa q) (fa (q + 14) - fa q) 0 (by have := v10 q 14; omega)
    rw [List.drop_zero, add_zero] at this
    rw [this, he]
  · right
    have hA : IsA q := (qw q).mp (by omega)
    refine ⟨(q4 h1).mpr hA, ?_⟩
    have hge : fa q + 15 ≤ fa (q + 14) := by
      have := v10 (q + 1) 13
      rw [qn q hA, show q + 1 + 13 = q + 14 by omega] at this
      omega
    rw [z2 (fa q) (fa (q + 14) - fa q) 1 (by omega)]
    congr 1
    omega

theorem z5 (k : ℕ) : seg 1 ((mu^[k] [0]).length) = mu^[k] [0] := by
  induction k with
  | zero => simp [v5, v33]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set w := mu^[k] [0]
    have hb : mu w = seg 1 (fa (1 + w.length) - 1) := by
      conv_lhs => rw [← ih]
      rw [v47 (le_refl 1), z3]
    rw [hb, qk]

theorem v34 : q5 1 = [0, 5, 3, 1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2] := by
  have h := z5 6
  have hl : (mu^[6] [0]).length = 21 := by decide
  have ht : (mu^[6] [0]).take 14 = [0, 5, 3, 1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2] := by decide
  rw [hl] at h
  unfold q5
  rw [← ht, ← h, show (21 : ℕ) = 14 + 7 by rfl, qt, List.take_left' (qk _ _)]

set_option maxRecDepth 100000 in
theorem v21 : ∀ w ∈ X, (mu w).take 14 ∈ X ∧ (w.headD 9 ≤ 4 → ((mu w).drop 1).take 14 ∈ X) := by
  decide

theorem v26 (p : ℕ) : (q5 p).headD 9 = u p := by
  simp [q5, seg, List.range_succ_eq_map]

theorem ql : ∀ p : ℕ, 1 ≤ p → q5 p ∈ X := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases Nat.lt_or_ge p 2 with h | h
    · have : p = 1 := by omega
      subst this
      rw [v34]; decide
    · obtain ⟨q, hq, hqp, hw⟩ := v25 h
      have hX := ih q hqp hq
      rcases hw with hw | ⟨h4, hw⟩
      · rw [hw]; exact (v21 _ hX).1
      · rw [hw]; exact (v21 _ hX).2 (by rw [v26]; exact h4)

theorem q3 (p i : ℕ) (hi : i < 14) : (q5 p).getD i 9 = u (p + i) := by
  simp [q5, seg, List.getD_eq_getElem?_getD, hi]

end OMA.P341261

namespace OMA.P341261

theorem v65 : ∀ w ∈ X, 5 ≤ w.getD 0 9 → (w.getD 1 9 = 2 ∨ w.getD 1 9 = 3 ∨ w.getD 1 9 = 4) := by
  decide

theorem v66 : ∀ w ∈ X, w.getD 0 9 ≤ 4 → (w.getD 1 9 ≠ 2 ∧ w.getD 1 9 ≠ 3 ∧ w.getD 1 9 ≠ 4) := by
  decide

theorem v67 : ∀ w ∈ X, w.getD 1 9 ≠ 0 := by
  decide

theorem Q1 {p : ℕ} (hp : 1 ≤ p) (h : 5 ≤ u p) :
    u (p + 1) = 2 ∨ u (p + 1) = 3 ∨ u (p + 1) = 4 := by
  have := v65 _ (ql p hp)
  rw [q3 p 0 (by norm_num), q3 p 1 (by norm_num), add_zero] at this
  exact this h

theorem Q2 {p : ℕ} (hp : 1 ≤ p) (h : u p ≤ 4) :
    u (p + 1) ≠ 2 ∧ u (p + 1) ≠ 3 ∧ u (p + 1) ≠ 4 := by
  have := v66 _ (ql p hp)
  rw [q3 p 0 (by norm_num), q3 p 1 (by norm_num), add_zero] at this
  exact this h

theorem v40 {p : ℕ} (hp : 2 ≤ p) : u p ≠ 0 := by
  have := v67 _ (ql (p - 1) (by omega))
  rw [q3 (p - 1) 1 (by norm_num), show p - 1 + 1 = p by omega] at this
  exact this

end OMA.P341261

namespace OMA.P341261

open OMA.S_oeis_a341261 (W)
open Real

theorem v52 {n : ℕ} (hn : 1 ≤ n) : ⌈(n : ℝ) * goldenRatio⌉₊ = fa n + 1 := by
  rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
  have := qb n (by omega)
  push_cast
  constructor <;> linarith [this.1, this.2]

theorem v22 {n k : ℕ} (hn : 1 ≤ n) :
    W n k = Nat.fib (k + 1) * (fa n + 1) + (n - 1) * Nat.fib k := by
  unfold W; rw [v52 hn]

theorem v35 (n k : ℕ) : W n (k + 2) = W n (k + 1) + W n k := by
  unfold W
  have h1 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [h1, h2]
  ring

theorem v2 {n : ℕ} (hn : 1 ≤ n) : W n 1 = fa n + n := by
  rw [v22 hn]
  have e2 : Nat.fib (1 + 1) = 1 := by decide
  rw [e2, Nat.fib_one]
  omega

theorem qx {n : ℕ} (hn : 1 ≤ n) : W n 2 = fa (fa n + n + 1) := by
  rw [v22 hn]
  have e3 : Nat.fib (2 + 1) = 2 := by decide
  rw [e3, Nat.fib_two, v19 _ (q7 ⟨n, hn, rfl⟩), AB n hn]
  omega

theorem v11 {n : ℕ} (hn : 1 ≤ n) : 0 < W n 2 := by
  rw [qx hn]; exact v0 (by omega)

theorem qm {n : ℕ} (hn : 1 ≤ n) : W n 3 = fa (W n 2) := by
  have h := v35 n 1
  rw [v2 hn] at h
  rw [show (3 : ℕ) = 1 + 2 by rfl, h]
  rw [qx hn]
  have := AA (fa n + n + 1) (by omega)
  omega

theorem v54 {n : ℕ} (hn : 1 ≤ n) : W n 4 = sg (W n 3) := by
  have h := v35 n 2
  have hA : IsA (W n 3) := by rw [qm hn]; exact qg (v11 hn)
  rw [show (4 : ℕ) = 2 + 2 by rfl, h, q9 hA]
  have := AA (W n 2) (v11 hn)
  rw [qm hn] at *
  omega

theorem qd {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 2 ≤ W n k := by
  rw [v22 hn]
  have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ fa n := v0 (by omega)
  nlinarith

theorem v55 {n : ℕ} (hn : 1 ≤ n) (i : ℕ) : W n (i + 4) = sg (W n (i + 3)) := by
  induction i with
  | zero => exact v54 hn
  | succ i ih =>
    have hpos : 0 < W n (i + 3) := by have := qd hn (by omega : 1 ≤ i + 3); omega
    rw [show i + 1 + 4 = i + 3 + 2 by omega, v35, show i + 3 + 1 = i + 4 by omega,
      show i + 1 + 3 = i + 4 by omega, ih, v63 hpos]

theorem v3 {n : ℕ} (hn : 1 ≤ n) (i : ℕ) : W n (i + 3) = sg^[i] (W n 3) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih, show i + 1 + 3 = i + 4 by omega, v55 hn]

theorem v43 {x : ℕ} (h : x = 2 ∨ x = 3 ∨ x = 4) : f0 (f0 x) = 2 := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem qc {n : ℕ} (hn : 1 ≤ n) : u (W n 3) = 2 := by
  have hr : 1 ≤ fa n + n + 1 := by omega
  have hAr : IsA (fa n + n + 1) := by
    have hB : IsB (fa n + n) := ⟨n, hn, rfl⟩
    rcases v1 (by omega : 0 < fa n + n + 1) with h | h
    · exact h
    · exfalso
      obtain ⟨y, hy, hy2⟩ := IsB_iff.mp h
      obtain ⟨z, hz, hz2⟩ := IsB_iff.mp hB
      -- fa y = fa z + 1 contradicts the gaps of fa at the A-point z
      have h1 : fa z < fa y := by omega
      rw [fa_lt_iff] at h1
      have h2 := z8 (show z + 1 ≤ y by omega)
      rw [qn z hz] at h2
      omega
  rw [qm hn, qx hn, qi (by have := v0 (show 0 < fa n + n + 1 by omega); omega),
    qi hr]
  apply v43
  have h5 : 5 ≤ u (fa n + n) := (q1 (by omega)).mpr ⟨n, hn, rfl⟩
  exact Q1 (by omega) h5

end OMA.P341261

namespace OMA.P341261

open OMA.S_oeis_a341261 (W occ a)
open Real

theorem v56 : ∀ w ∈ X, w.getD 0 9 = 6 →
    ∃ d ∈ [3, 5, 10, 13], w.getD d 9 = 6 ∧ ∀ j < d, 0 < j → w.getD j 9 ≠ 6 := by
  decide

theorem v57 {p : ℕ} (hp : 1 ≤ p) (h : u p = 6) :
    ∃ d ∈ [3, 5, 10, 13], u (p + d) = 6 ∧ ∀ j < d, 0 < j → u (p + j) ≠ 6 := by
  obtain ⟨d, hd, h1, h2⟩ := v56 _ (ql p hp)
    (by rw [q3 p 0 (by norm_num), add_zero]; exact h)
  have hd14 : d < 14 := by simp at hd; omega
  refine ⟨d, hd, ?_, ?_⟩
  · rw [← q3 p d hd14]; exact h1
  · intro j hj hj0
    rw [← q3 p j (by omega)]
    exact h2 j hj hj0

theorem qj {x : ℕ} (hx : 1 ≤ x) : 3 ≤ u (sg x) := by
  have h6 := z9 x
  by_cases hA : IsA x
  · rw [q9 hA, qh hx hA]
    exact le_trans (by norm_num) (v18 _).1
  · rw [q2 hA, qi hx]
    have h5 := (q1 hx).mpr (q8 (by omega) hA)
    unfold f0
    interval_cases (u x) <;> simp

theorem v58 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : sg x = sg y) : x = y := by
  by_cases hA : IsA x <;> by_cases hB : IsA y
  · rw [q9 hA, q9 hB] at h; exact qs (by omega)
  · rw [q9 hA, q2 hB] at h
    exact absurd (qg hy) (q7 (h ▸ IsB_iff.mpr ⟨x, hA, rfl⟩))
  · rw [q2 hA, q9 hB] at h
    exact absurd (qg hx) (q7 (h.symm ▸ IsB_iff.mpr ⟨y, hB, rfl⟩))
  · rw [q2 hA, q2 hB] at h; exact qs h

theorem v27 : ∀ (i j c c' : ℕ), 1 ≤ c → 1 ≤ c' → u c ≤ 2 → u c' ≤ 2 →
    sg^[i] c = sg^[j] c' → i = j ∧ c = c' := by
  intro i
  induction i with
  | zero =>
    intro j c c' hc hc' hu hu' h
    cases j with
    | zero => exact ⟨rfl, h⟩
    | succ j =>
      exfalso
      rw [Function.iterate_succ_apply'] at h
      simp only [Function.iterate_zero, id] at h
      have := qj (qp hc' j)
      rw [← h] at this; omega
  | succ i ih =>
    intro j c c' hc hc' hu hu' h
    cases j with
    | zero =>
      exfalso
      rw [Function.iterate_succ_apply'] at h
      simp only [Function.iterate_zero, id] at h
      have := qj (qp hc i)
      rw [h] at this; omega
    | succ j =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have := ih j c c' hc hc' hu hu' (v58 (qp hc i) (qp hc' j) h)
      exact ⟨by omega, this.2⟩

theorem v29 {n : ℕ} (hn : 1 ≤ n) : 5 ≤ u (W n 1) := by
  rw [v2 hn]
  exact (q1 (by omega)).mpr ⟨n, hn, rfl⟩

theorem IsA_B_succ {n : ℕ} (hn : 1 ≤ n) : IsA (fa n + n + 1) := by
  have hB : IsB (fa n + n) := ⟨n, hn, rfl⟩
  rcases v1 (by omega : 0 < fa n + n + 1) with h | h
  · exact h
  · exfalso
    obtain ⟨y, hy, hy2⟩ := IsB_iff.mp h
    obtain ⟨z, hz, hz2⟩ := IsB_iff.mp hB
    have h1 : fa z < fa y := by omega
    rw [fa_lt_iff] at h1
    have h2 := z8 (show z + 1 ≤ y by omega)
    rw [qn z hz] at h2
    omega

theorem v6 {n : ℕ} (hn : 1 ≤ n) : u (W n 2) = 1 := by
  rw [qx hn, qi (by omega)]
  have h5 : 5 ≤ u (fa n + n) := (q1 (by omega)).mpr ⟨n, hn, rfl⟩
  rcases Q1 (by omega) h5 with h | h | h <;> rw [h] <;> rfl

theorem qr {n k : ℕ} (hn : 1 ≤ n) (hk : 4 ≤ k) : u (W n k) = 4 ∨ u (W n k) = 6 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
  have hc : 1 ≤ W n 3 := by have := qd hn (by omega : 1 ≤ 3); omega
  have hg := (v9 hc (i + 1)).mpr (by rw [qc hn]; unfold qo; omega)
  rw [← v3 hn, show i + 1 + 3 = i + 4 by omega] at hg
  have h3 : 3 ≤ u (W n (i + 4)) := by
    rw [v55 hn]
    exact qj (by have := qd hn (by omega : 1 ≤ i + 3); omega)
  unfold qo at hg
  omega

theorem v12 {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    u (W n k) = 1 ∨ u (W n k) = 2 ∨ u (W n k) = 4 ∨ u (W n k) = 6 := by
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | h4
  · exact Or.inl (v6 hn)
  · exact Or.inr (Or.inl (qc hn))
  · rcases qr hn h4 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem fb_strictMono : StrictMono (fun n => fa n + n) :=
  strictMono_nat_of_lt_succ (fun n => by have := (q6 n).1; omega)

theorem v13 {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (h : W n 1 = W n' 1) : n = n' := by
  rw [v2 hn, v2 hn'] at h
  exact fb_strictMono.injective h

theorem v14 {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (h : W n 2 = W n' 2) : n = n' := by
  rw [qx hn, qx hn'] at h
  have := qs h
  exact fb_strictMono.injective (show fa n + n = fa n' + n' by omega)

theorem v28 {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (h : W n 3 = W n' 3) : n = n' := by
  rw [qm hn, qm hn'] at h
  exact v14 hn hn' (qs h)

theorem v41 {n k n' k' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hk : 3 ≤ k) (hk' : 3 ≤ k')
    (h : W n k = W n' k') : n = n' ∧ k = k' := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 3 := ⟨k' - 3, by omega⟩
  rw [v3 hn, v3 hn'] at h
  have hc : 1 ≤ W n 3 := by have := qd hn (by omega : 1 ≤ 3); omega
  have hc' : 1 ≤ W n' 3 := by have := qd hn' (by omega : 1 ≤ 3); omega
  have := v27 i j _ _ hc hc' (by rw [qc hn]) (by rw [qc hn']) h
  exact ⟨v28 hn hn' this.2, by omega⟩

theorem v15 {n k n' k' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hk : 2 ≤ k) (hk' : 2 ≤ k')
    (h : W n k = W n' k') : n = n' ∧ k = k' := by
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | h3 <;>
    rcases (show k' = 2 ∨ 3 ≤ k' by omega) with rfl | h3'
  · exact ⟨v14 hn hn' h, rfl⟩
  · exfalso
    have e1 := v6 hn
    rcases (show k' = 3 ∨ 4 ≤ k' by omega) with rfl | h4
    · have := qc hn'; rw [h] at e1; omega
    · have := qr hn' h4; rw [h] at e1; omega
  · exfalso
    have e1 := v6 hn'
    rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | h4
    · have := qc hn; rw [← h] at e1; omega
    · have := qr hn h4; rw [← h] at e1; omega
  · exact v41 hn hn' h3 h3' h

theorem v44 {n k n' k' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (h : W n k = W n' k') (hne : (n, k) ≠ (n', k')) : u (W n k) = 6 := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h2 <;>
    rcases (show k' = 1 ∨ 2 ≤ k' by omega) with rfl | h2'
  · exact absurd (by rw [v13 hn hn' h]) hne
  · have e1 := v29 hn
    have e2 := v12 hn' h2'
    rw [← h] at e2
    omega
  · have e1 := v29 hn'
    have e2 := v12 hn h2
    rw [h] at e2 ⊢
    omega
  · obtain ⟨rfl, rfl⟩ := v15 hn hn' h2 h2' h
    exact absurd rfl hne

theorem v59 {n k : ℕ} (hn : 1 ≤ n) : k ≤ W n k := by
  rw [v22 hn]
  have h1 := Nat.le_fib_add_one (k + 1)
  have h2 : 1 ≤ fa n + 1 := by omega
  nlinarith

theorem v60 {n k : ℕ} (hn : 1 ≤ n) : n ≤ W n k := by
  rw [v22 hn]
  have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have h2 := qv n
  nlinarith

theorem v36 {m : ℕ} (hm : 2 ≤ m) (h6 : u m = 6) :
    ∃ n1 n2 k2, 1 ≤ n1 ∧ 1 ≤ n2 ∧ 4 ≤ k2 ∧ W n1 1 = m ∧ W n2 k2 = m := by
  have hm1 : 1 ≤ m := by omega
  have hB : IsB m := (q1 hm1).mp (by omega)
  obtain ⟨n1, hn1, hn1e⟩ := hB
  obtain ⟨c, i, hc, hcu, rfl⟩ := v50 m hm1
  have hg : qo (u c) := (v9 hc i).mp (by rw [h6]; unfold qo; omega)
  have hc2 : u c = 2 := by unfold qo at hg; omega
  have hi : 1 ≤ i := by
    by_contra hi0
    have : i = 0 := by omega
    subst this
    simp only [Function.iterate_zero, id] at h6
    omega
  obtain ⟨y, ⟨r, hr, rfl⟩, rfl⟩ := (v20 hc).mp (by omega)
  rw [qi (z7 ⟨r, hr, rfl⟩), qi hr] at hc2
  have hr2 : 2 ≤ r := by
    by_contra h
    have : r = 1 := by omega
    subst this
    rw [v33] at hc2
    exact absurd hc2 (by decide)
  have hr0 := v40 hr2
  have hr6 := z9 r
  by_cases hA : IsA (r - 1)
  · exfalso
    have hq := Q2 (by omega) ((q4 (by omega)).mpr hA)
    rw [show r - 1 + 1 = r by omega] at hq
    have : u r = 1 ∨ u r = 5 ∨ u r = 6 := by omega
    rcases this with h | h | h <;> rw [h] at hc2 <;> exact absurd hc2 (by decide)
  · obtain ⟨n, hn, hn2⟩ := q8 (by omega) hA
    refine ⟨n1, n, i + 3, hn1, hn, by omega, by rw [v2 hn1]; exact hn1e, ?_⟩
    rw [v3 hn, qm hn, qx hn, show fa n + n + 1 = r by omega]

theorem qu {m n k : ℕ} :
    (n, k) ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => W p.1 p.2 = m) ↔
      1 ≤ n ∧ 1 ≤ k ∧ W n k = m := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h3, _⟩⟩, h5⟩
    exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h3, h5⟩
    exact ⟨⟨⟨h1, h5 ▸ v60 h1⟩, ⟨h3, h5 ▸ v59 h1⟩⟩, h5⟩

theorem qa (m : ℕ) : occ m = 2 ↔ 2 ≤ m ∧ u m = 6 := by
  unfold occ
  constructor
  · intro h
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
    have hx : x ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => W p.1 p.2 = m) := by
      rw [hs]; simp
    have hy : y ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => W p.1 p.2 = m) := by
      rw [hs]; simp
    obtain ⟨n, k⟩ := x
    obtain ⟨n', k'⟩ := y
    rw [qu] at hx hy
    obtain ⟨hn, hk, hx⟩ := hx
    obtain ⟨hn', hk', hy⟩ := hy
    refine ⟨hx ▸ qd hn hk, ?_⟩
    rw [← hx]
    exact v44 hn hn' hk hk' (by rw [hx, hy]) hxy
  · rintro ⟨hm, h6⟩
    obtain ⟨n1, n2, k2, hn1, hn2, hk2, e1, e2⟩ := v36 hm h6
    have hs : (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => W p.1 p.2 = m) =
        {(n1, 1), (n2, k2)} := by
      ext ⟨n, k⟩
      rw [qu]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hn, hk, he⟩
        rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h2
        · exact Or.inl ⟨v13 hn hn1 (by rw [he, e1]), rfl⟩
        · exact Or.inr (v15 hn hn2 h2 (by omega) (by rw [he, e2]))
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hn1, le_rfl, e1⟩
        · exact ⟨hn2, by omega, e2⟩
    rw [hs, Finset.card_pair]
    intro h
    simp only [Prod.mk.injEq] at h
    omega

end OMA.P341261

namespace OMA.P341261

open OMA.S_oeis_a341261 (W occ a)

theorem v45 : ∀ i < 89, u (1 + i) = (mu^[9] [0]).getD i 9 := by
  intro i hi
  have h := z5 9
  have hl : (mu^[9] [0]).length = 89 := by decide
  rw [hl] at h
  rw [← h]
  simp [seg, List.getD_eq_getElem?_getD, hi]

def v37 (m : ℕ) : Bool := 2 ≤ m && (mu^[9] [0]).getD (m - 1) 9 == 6

theorem qq {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 89) : occ m = 2 ↔ v37 m = true := by
  have hu : u m = (mu^[9] [0]).getD (m - 1) 9 := by
    rw [← v45 (m - 1) (by omega)]; congr 1; omega
  rw [qa, v37, ← hu]
  simp

theorem v30 {s : ℕ} (hs : occ s = 2) :
    ∃ d ∈ ({3, 5, 10, 13} : Set ℕ), occ (s + d) = 2 ∧ ∀ j, 0 < j → j < d → occ (s + j) ≠ 2 := by
  obtain ⟨hs2, hu⟩ := (qa s).mp hs
  obtain ⟨d, hd, h1, h2⟩ := v57 (by omega) hu
  refine ⟨d, by simp at hd ⊢; omega, ?_, ?_⟩
  · rw [qa]; exact ⟨by omega, h1⟩
  · intro j hj0 hj
    rw [ne_eq, qa]
    rintro ⟨_, h⟩
    exact h2 j hj hj0 h

theorem v31 : occ 10 = 2 := (qq (by norm_num) (by norm_num)).mpr (by decide)

theorem v17 : ∀ N : ℕ, ∃ s, occ s = 2 ∧ N < s := by
  intro N
  induction N with
  | zero => exact ⟨10, v31, by norm_num⟩
  | succ N ih =>
    obtain ⟨s, hs, hNs⟩ := ih
    by_cases h : N + 1 < s
    · exact ⟨s, hs, h⟩
    · obtain ⟨d, hd, h1, _⟩ := v30 hs
      refine ⟨s + d, h1, ?_⟩
      simp at hd; omega

theorem z6 : (Set.ofPred (fun m : ℕ => occ m = 2)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨s, hs, hlt⟩ := v17 N
  have : s ≤ N := hN hs
  omega

theorem v38 (i : ℕ) : occ (a i) = 2 := Nat.nth_mem_of_infinite z6 i

theorem v16 {i s d : ℕ} (hs : a i = s) (hd : 0 < d) (hsd : occ (s + d) = 2)
    (hno : ∀ j, 0 < j → j < d → occ (s + j) ≠ 2) : a (i + 1) = s + d := by
  have h1 : a i < a (i + 1) := Nat.nth_strictMono z6 (Nat.lt_succ_self i)
  have h2 : occ (a (i + 1)) = 2 := v38 (i + 1)
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have := Nat.le_nth_of_lt_nth_succ (p := fun m => occ m = 2) h hsd
    change s + d ≤ a i at this
    omega
  · by_contra h
    rw [not_le] at h
    apply hno (a (i + 1) - s) (by omega) (by omega)
    rw [show s + (a (i + 1) - s) = a (i + 1) by omega]
    exact h2

theorem v61 : a 0 = 10 := by
  have h2 : occ (a 0) = 2 := v38 0
  have hle : a 0 ≤ 10 := by
    unfold a; rw [Nat.nth_zero]; exact Nat.sInf_le v31
  have hlt : ∀ m < 10, occ m ≠ 2 := by
    intro m hm h
    have hm2 := ((qa m).mp h).1
    have := (qq (by omega) (by omega)).mp h
    interval_cases m <;> exact absurd this (by decide)
  by_contra hne
  exact hlt (a 0) (by omega) h2

theorem qy {i s d : ℕ} (hs : a i = s) (hd : 0 < d) (hb : 1 ≤ s) (hb2 : s + d ≤ 89)
    (hc : v37 (s + d) = true ∧ ∀ j < d, 0 < j → v37 (s + j) = false) :
    a (i + 1) = s + d := by
  apply v16 hs hd
  · rw [qq (by omega) hb2]; exact hc.1
  · intro j hj0 hj
    rw [ne_eq, qq (by omega) (by omega), hc.2 j hj hj0]
    simp

theorem main_proof : {d : ℕ | ∃ i, d = a (i + 1) - a i} = {3, 5, 10, 13} := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨d, hd, h1, h2⟩ := v30 (v38 i)
    have hd0 : 0 < d := by simp at hd; omega
    rw [v16 rfl hd0 h1 h2, Nat.add_sub_cancel_left]
    simpa using hd
  · intro hd
    have e0 := v61
    have e1 := qy e0 (d := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e2 := qy e1 (d := 3) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e3 := qy e2 (d := 5) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e4 := qy e3 (d := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e5 := qy e4 (d := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e6 := qy e5 (d := 3) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e7 := qy e6 (d := 5) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e8 := qy e7 (d := 3) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e9 := qy e8 (d := 10) (by norm_num) (by norm_num) (by norm_num) (by decide)
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [e2, e1]⟩
    · exact ⟨2, by rw [e3, e2]⟩
    · exact ⟨8, by rw [e9, e8]⟩
    · exact ⟨0, by rw [e1, e0]⟩

end OMA.P341261

theorem OMA.solution : type_of% @OMA.S_oeis_a341261.main := by
  exact OMA.P341261.main_proof
