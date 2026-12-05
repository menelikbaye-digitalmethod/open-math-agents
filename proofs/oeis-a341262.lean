import OMAStatements.S_oeis_a341262

/-!
# Proof for OEIS A341262: gaps in the complement of the Wythoff ceiling array

Outline. Write `fa n = ⌊n φ⌋` (lower Wythoff), `A` and `B` for the lower and upper Wythoff
sets. The positive integers are coded by a fixed point `u` of a 7-letter substitution refining
the Fibonacci substitution `A ↦ AB, B ↦ A`: the block of position `q` starts at `fa q`, and
`u (fa q) = f0 (u q)`, `u (fa q + 1) = f1 (u q)` when `q ∈ A`. Letters record the class of a
position in the Wythoff array (column 1, odd column ≥ 3, even column) and the parity of the
gap before its last-but-one Zeckendorf digit. Rows of the ceiling array are
`W n 1 = fa n + n`, `W n 2 = fa (fa n + n + 1)`, `W n 3 = fa (W n 2)` and then follow the
row successor map `sg`. From this, a positive `m` is missing from the array iff `m = 1` or its
letter is `3`. All length-14 factors of `u` lie in an explicit set `X` of 71 words closed under
the substitution (checked by `decide`), and inspecting `X` gives the gaps `3, 5, 10, 13` after
every letter `3`; the gap `2` occurs once, from `1` to `3`.
-/

namespace OMA.P341262

open Real

/-- Lower Wythoff sequence `⌊n φ⌋`. -/
noncomputable def fa (n : ℕ) : ℕ := ⌊(n : ℝ) * goldenRatio⌋₊

def IsA (m : ℕ) : Prop := ∃ k, 0 < k ∧ fa k = m
def IsB (m : ℕ) : Prop := ∃ k, 0 < k ∧ fa k + k = m

theorem fa_zero : fa 0 = 0 := by simp [fa]

theorem remainder_bounds (n : ℕ) (hn : 0 < n) :
    0 < (n : ℝ) * goldenRatio - fa n ∧ (n : ℝ) * goldenRatio - fa n < 1 := by
  have hle : (fa n : ℝ) ≤ (n : ℝ) * goldenRatio :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) goldenRatio_pos.le)
  have hne := (goldenRatio_irrational.natCast_mul hn.ne').ne_nat (fa n)
  have hlt : (n : ℝ) * goldenRatio < fa n + 1 := Nat.lt_floor_add_one _
  exact ⟨sub_pos.mpr (lt_of_le_of_ne hle hne.symm), by linarith⟩

theorem fa_one : fa 1 = 1 := by
  simp only [fa, Nat.cast_one, one_mul]
  apply (Nat.floor_eq_iff goldenRatio_pos.le).mpr
  exact ⟨by simpa using one_lt_goldenRatio.le, by norm_num; exact goldenRatio_lt_two⟩

theorem fa_succ (n : ℕ) : fa n + 1 ≤ fa (n + 1) ∧ fa (n + 1) ≤ fa n + 2 := by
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
  strictMono_nat_of_lt_succ (fun n => by have := (fa_succ n).1; omega)

theorem fa_inj {x y : ℕ} (h : fa x = fa y) : x = y := fa_strictMono.injective h

theorem fa_lt_iff {x y : ℕ} : fa x < fa y ↔ x < y := fa_strictMono.lt_iff_lt

theorem fa_le_iff {x y : ℕ} : fa x ≤ fa y ↔ x ≤ y := fa_strictMono.le_iff_le

theorem le_fa (n : ℕ) : n ≤ fa n := by
  induction n with
  | zero => simp [fa_zero]
  | succ n ih => have := (fa_succ n).1; omega

theorem fa_two : fa 2 = 3 := by
  have h1 : fa 1 + 1 ≤ fa 2 ∧ fa 2 ≤ fa 1 + 2 := fa_succ 1
  rw [fa_one] at h1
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

theorem lt_fa {n : ℕ} (hn : 2 ≤ n) : n < fa n := by
  induction n, hn using Nat.le_induction with
  | base => rw [fa_two]; norm_num
  | succ n hn ih => have := (fa_succ n).1; omega

theorem fa_pos {n : ℕ} (hn : 0 < n) : 0 < fa n := by have := le_fa n; omega

theorem small_product {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    0 < x * y ∧ x * y < 1 := by
  refine ⟨mul_pos hx.1 hy.1, ?_⟩
  calc x * y < x * 1 := mul_lt_mul_of_pos_left hy.2 hx.1
       _ < 1 := by simpa using hx.2

theorem AA (n : ℕ) (hn : 0 < n) : fa (fa n) + 1 = fa n + n := by
  let t := (n : ℝ) * goldenRatio - fa n
  have ht : 0 < t ∧ t < 1 := remainder_bounds n hn
  have hp : 0 < t * (goldenRatio - 1) ∧ t * (goldenRatio - 1) < 1 :=
    small_product ht ⟨by linarith [one_lt_goldenRatio], by linarith [goldenRatio_lt_two]⟩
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
  have ht : 0 < t ∧ t < 1 := remainder_bounds n hn
  have hp : 0 < t * (2 - goldenRatio) ∧ t * (2 - goldenRatio) < 1 :=
    small_product ht ⟨by linarith [goldenRatio_lt_two], by linarith [one_lt_goldenRatio]⟩
  have he : ((fa n : ℝ) + n) * goldenRatio = fa n + ((fa n : ℝ) + n) + t * (2 - goldenRatio) := by
    dsimp only [t]
    linear_combination (n : ℝ) * goldenRatio_sq
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).2
  push_cast
  constructor <;> linarith only [he, hp.1, hp.2]

open scoped symmDiff in
theorem beatty_as_naturals (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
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

theorem fa_add_self (k : ℕ) : fa k + k = ⌊(k : ℝ) * goldenRatio ^ 2⌋₊ := by
  unfold fa
  rw [goldenRatio_sq, mul_add, mul_one,
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg k) goldenRatio_pos.le)]

open scoped symmDiff in
theorem partition (n : ℕ) (hn : 0 < n) :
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
    unfold IsB; simp only [fa_add_self]
  rw [e1, e2]
  simpa only [Set.mem_symmDiff, beatty_as_naturals goldenRatio goldenRatio_pos.le,
      beatty_as_naturals (goldenRatio ^ 2) (sq_nonneg _)] using h

theorem IsA_pos {m : ℕ} (h : IsA m) : 0 < m := by
  obtain ⟨k, hk, rfl⟩ := h; exact fa_pos hk

theorem IsB_pos {m : ℕ} (h : IsB m) : 0 < m := by
  obtain ⟨k, hk, rfl⟩ := h; omega

theorem not_A_B {m : ℕ} (hA : IsA m) (hB : IsB m) : False := by
  rcases partition m (IsA_pos hA) with h | h
  · exact h.2 hB
  · exact h.2 hA

theorem A_or_B {m : ℕ} (hm : 0 < m) : IsA m ∨ IsB m := by
  rcases partition m hm with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem IsA_fa {k : ℕ} (hk : 0 < k) : IsA (fa k) := ⟨k, hk, rfl⟩

theorem IsB_iff {m : ℕ} : IsB m ↔ ∃ y, IsA y ∧ m = fa y + 1 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨fa k, IsA_fa hk, (AA k hk).symm⟩
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (AA k hk).symm⟩

theorem step_iff (n : ℕ) : fa (n + 1) = fa n + 2 ↔ IsA n := by
  have hs := fa_succ n
  constructor
  · intro h
    have hnA : ¬ IsA (fa n + 1) := by
      rintro ⟨k, hk, hk2⟩
      have h1 : fa n < fa k := by omega
      have h2 : fa k < fa (n + 1) := by omega
      rw [fa_lt_iff] at h1 h2
      omega
    rcases A_or_B (by omega : 0 < fa n + 1) with hA | hB
    · exact absurd hA hnA
    · obtain ⟨y, hy, hy2⟩ := IsB_iff.mp hB
      have : n = y := fa_inj (by omega)
      rw [this]; exact hy
  · intro hA
    have hB : IsB (fa n + 1) := IsB_iff.mpr ⟨n, hA, rfl⟩
    by_contra hne
    have : fa (n + 1) = fa n + 1 := by omega
    exact not_A_B ⟨n + 1, by omega, this⟩ hB

theorem step_one (n : ℕ) (h : ¬ IsA n) : fa (n + 1) = fa n + 1 := by
  have hs := fa_succ n
  have := (step_iff n).not.mpr h
  omega

theorem step_two (n : ℕ) (h : IsA n) : fa (n + 1) = fa n + 2 := (step_iff n).mpr h

theorem not_IsA_zero : ¬ IsA 0 := fun h => by have := IsA_pos h; omega

theorem IsB_not_IsA {m : ℕ} (h : IsB m) : ¬ IsA m := fun hA => not_A_B hA h

theorem IsA_not_IsB {m : ℕ} (h : IsA m) : ¬ IsB m := fun hB => not_A_B h hB

theorem not_IsA_IsB {m : ℕ} (hm : 0 < m) (h : ¬ IsA m) : IsB m := by
  rcases A_or_B hm with h1 | h1
  · exact absurd h1 h
  · exact h1

end OMA.P341262

namespace OMA.P341262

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
end OMA.P341262

namespace OMA.P341262

theorem f0_le (x : ℕ) : f0 x ≤ 4 := by
  unfold f0; split <;> omega

theorem f1_ge (x : ℕ) : 5 ≤ f1 x ∧ f1 x ≤ 6 := by
  unfold f1; split <;> omega

theorem f0_le_two_iff (x : ℕ) : f0 x ≤ 2 ↔ x ≤ 4 := by
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [f0]
  | n + 6 => simp [f0]

noncomputable def parent (p : ℕ) : ℕ := Nat.findGreatest (fun q => fa q ≤ p) p

theorem parent_spec {p : ℕ} (hp : 1 ≤ p) :
    1 ≤ parent p ∧ fa (parent p) ≤ p ∧ p < fa (parent p + 1) := by
  have h1 : fa 1 ≤ p := by rw [fa_one]; exact hp
  refine ⟨Nat.le_findGreatest hp h1, Nat.findGreatest_spec (P := fun q => fa q ≤ p) hp h1, ?_⟩
  by_cases hq : parent p + 1 ≤ p
  · have := Nat.findGreatest_is_greatest (P := fun q => fa q ≤ p) (Nat.lt_succ_self (parent p)) hq
    simp only [not_le] at this
    exact this
  · have := le_fa (parent p + 1); omega

theorem parent_unique {p q : ℕ} (hq : 1 ≤ q) (h1 : fa q ≤ p) (h2 : p < fa (q + 1)) :
    parent p = q := by
  have hp : 1 ≤ p := by have := le_fa q; omega
  obtain ⟨_, h3, h4⟩ := parent_spec hp
  have a1 : parent p < q + 1 := fa_lt_iff.mp (by omega)
  have a2 : q < parent p + 1 := fa_lt_iff.mp (by omega)
  omega

theorem parent_lt {p : ℕ} (hp : 2 ≤ p) : parent p < p := by
  obtain ⟨h1, h2, _⟩ := parent_spec (by omega : 1 ≤ p)
  by_cases hq : 2 ≤ parent p
  · have := lt_fa hq; omega
  · omega

/-- The coding of positions by the substitution: letters 0..6 stand for
`Zs, Zo, Ze, Eo, Ee, Oo, Oe`. -/
noncomputable def u (p : ℕ) : ℕ :=
  if _h : p ≤ 1 then 0 else
    if fa (parent p) = p then f0 (u (parent p)) else f1 (u (parent p))
termination_by p
decreasing_by all_goals exact parent_lt (by omega)

theorem u_one : u 1 = 0 := by rw [u]; simp

theorem u_fa {q : ℕ} (hq : 1 ≤ q) : u (fa q) = f0 (u q) := by
  rcases Nat.lt_or_ge q 2 with h | h
  · have : q = 1 := by omega
    subst this; rw [fa_one, u_one]; rfl
  · have h3 := lt_fa h
    have hpar : parent (fa q) = q := parent_unique hq le_rfl (fa_lt_iff.mpr (by omega))
    rw [u, dif_neg (by omega), hpar, if_pos rfl]

theorem u_fa_succ {q : ℕ} (hq : 1 ≤ q) (hA : IsA q) : u (fa q + 1) = f1 (u q) := by
  have h2 := step_two q hA
  have h3 := le_fa q
  have hpar : parent (fa q + 1) = q := parent_unique hq (by omega) (by omega)
  rw [u, dif_neg (by omega), hpar, if_neg (by omega)]

theorem u_le_six (p : ℕ) : u p ≤ 6 := by
  rw [u]
  split_ifs
  · omega
  · have := f0_le (u (parent p)); omega
  · exact (f1_ge _).2

theorem pos_cases {p : ℕ} (hp : 1 ≤ p) :
    (∃ q, 1 ≤ q ∧ p = fa q) ∨ (∃ q, 1 ≤ q ∧ IsA q ∧ p = fa q + 1) := by
  obtain ⟨h1, h2, h3⟩ := parent_spec hp
  have h4 := fa_succ (parent p)
  by_cases he : fa (parent p) = p
  · exact Or.inl ⟨parent p, h1, he.symm⟩
  · exact Or.inr ⟨parent p, h1, (step_iff _).mp (by omega), by omega⟩

theorem u_ge_five_iff {p : ℕ} (hp : 1 ≤ p) : 5 ≤ u p ↔ IsB p := by
  rcases pos_cases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, hA, rfl⟩
  · rw [u_fa hq]
    have := f0_le (u q)
    constructor
    · intro h; omega
    · intro h; exact absurd (IsA_fa hq) (IsB_not_IsA h)
  · rw [u_fa_succ hq hA]
    exact ⟨fun _ => IsB_iff.mpr ⟨q, hA, rfl⟩, fun _ => (f1_ge _).1⟩

theorem u_le_four_iff {p : ℕ} (hp : 1 ≤ p) : u p ≤ 4 ↔ IsA p := by
  constructor
  · intro h
    by_contra hA
    have := (u_ge_five_iff hp).mpr (not_IsA_IsB (by omega) hA)
    omega
  · intro h
    by_contra h2
    exact IsA_not_IsB h ((u_ge_five_iff hp).mp (by omega))

theorem u_le_two_iff {p : ℕ} (hp : 1 ≤ p) : u p ≤ 2 ↔ ∃ y, IsA y ∧ p = fa y := by
  rcases pos_cases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, hA, rfl⟩
  · rw [u_fa hq, f0_le_two_iff, u_le_four_iff hq]
    constructor
    · intro h; exact ⟨q, h, rfl⟩
    · rintro ⟨y, hy, he⟩
      rw [fa_inj he]; exact hy
  · rw [u_fa_succ hq hA]
    have := (f1_ge (u q)).1
    constructor
    · intro h; omega
    · rintro ⟨y, hy, he⟩
      exact absurd (he ▸ IsA_fa (IsA_pos hy)) (IsB_not_IsA (IsB_iff.mpr ⟨q, hA, rfl⟩))

open Classical in
/-- The successor map along rows of the Wythoff array. -/
noncomputable def sg (x : ℕ) : ℕ := if IsA x then fa x + 1 else fa x

theorem le_sg (x : ℕ) : x ≤ sg x := by
  unfold sg; have := le_fa x; split_ifs <;> omega

theorem sg_of_A {x : ℕ} (h : IsA x) : sg x = fa x + 1 := by unfold sg; rw [if_pos h]

theorem sg_of_not_A {x : ℕ} (h : ¬ IsA x) : sg x = fa x := by unfold sg; rw [if_neg h]

theorem sg_sg {x : ℕ} (hx : 0 < x) : sg (sg x) = sg x + x := by
  by_cases hA : IsA x
  · obtain ⟨m, hm, rfl⟩ := hA
    have e1 : sg (fa m) = fa m + m := by rw [sg_of_A (IsA_fa hm)]; exact AA m hm
    rw [e1]
    have hB : IsB (fa m + m) := ⟨m, hm, rfl⟩
    rw [sg_of_not_A (IsB_not_IsA hB), AB m hm]
    omega
  · have hB := not_IsA_IsB hx hA
    rw [sg_of_not_A hA, sg_of_A (IsA_fa hx)]
    exact AA x hx

/-- `γ = e` letters: `Ze, Ee, Oe`. -/
def gamE (l : ℕ) : Prop := l = 2 ∨ l = 4 ∨ l = 6

theorem gamE_sg {x : ℕ} (hx : 1 ≤ x) : gamE (u (sg x)) ↔ gamE (u x) := by
  have h6 := u_le_six x
  by_cases hA : IsA x
  · rw [sg_of_A hA, u_fa_succ hx hA]
    have h4 := (u_le_four_iff hx).mpr hA
    unfold gamE f1
    interval_cases (u x) <;> simp
  · rw [sg_of_not_A hA, u_fa hx]
    have h5 := (u_ge_five_iff hx).mpr (not_IsA_IsB (by omega) hA)
    unfold gamE f0
    interval_cases (u x) <;> simp

theorem iter_pos {x : ℕ} (hx : 1 ≤ x) (i : ℕ) : 1 ≤ sg^[i] x := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact le_trans ih (le_sg _)

theorem gamE_iter {x : ℕ} (hx : 1 ≤ x) (i : ℕ) : gamE (u (sg^[i] x)) ↔ gamE (u x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', gamE_sg (iter_pos hx i), ih]

theorem descent : ∀ m : ℕ, 1 ≤ m → ∃ c i : ℕ, 1 ≤ c ∧ u c ≤ 2 ∧ m = sg^[i] c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h2 : u m ≤ 2
    · exact ⟨m, 0, hm, h2, rfl⟩
    · rcases pos_cases hm with ⟨q, hq, rfl⟩ | ⟨q, hq, hA, rfl⟩
      · rw [u_fa hq, f0_le_two_iff, u_le_four_iff hq] at h2
        have hq2 : 2 ≤ q := by
          by_contra hlt
          have : q = 1 := by omega
          subst this
          exact h2 ⟨1, by norm_num, fa_one⟩
        obtain ⟨c, i, hc, hu, he⟩ := ih q (lt_fa hq2) hq
        refine ⟨c, i + 1, hc, hu, ?_⟩
        rw [Function.iterate_succ_apply', ← he, sg_of_not_A h2]
      · obtain ⟨c, i, hc, hu, he⟩ := ih q (by have := le_fa q; omega) hq
        refine ⟨c, i + 1, hc, hu, ?_⟩
        rw [Function.iterate_succ_apply', ← he, sg_of_A hA]

end OMA.P341262

namespace OMA.P341262

noncomputable def seg (p L : ℕ) : List ℕ := (List.range L).map (fun i => u (p + i))

theorem seg_add (p L1 L2 : ℕ) : seg p (L1 + L2) = seg p L1 ++ seg (p + L1) L2 := by
  unfold seg
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp, add_assoc]

theorem seg_length (p L : ℕ) : (seg p L).length = L := by simp [seg]

theorem seg_zero (p : ℕ) : seg p 0 = [] := by simp [seg]

theorem seg_one (p : ℕ) : seg p 1 = [u p] := by simp [seg]

theorem seg_two (p : ℕ) : seg p 2 = [u p, u (p + 1)] := by
  simp [seg, List.range_succ]

theorem img_u {r : ℕ} (hr : 1 ≤ r) : img (u r) = seg (fa r) (fa (r + 1) - fa r) := by
  by_cases hA : IsA r
  · have h4 := (u_le_four_iff hr).mpr hA
    rw [step_two r hA, show fa r + 2 - fa r = 2 by omega, seg_two, u_fa hr, u_fa_succ hr hA]
    simp [img, h4]
  · have h5 := (u_ge_five_iff hr).mpr (not_IsA_IsB (by omega) hA)
    rw [step_one r hA, show fa r + 1 - fa r = 1 by omega, seg_one, u_fa hr]
    simp [img, show ¬ u r ≤ 4 by omega]

theorem mu_append (l1 l2 : List ℕ) : mu (l1 ++ l2) = mu l1 ++ mu l2 := by
  simp [mu, List.flatMap_append]

theorem fa_mono {x y : ℕ} (h : x ≤ y) : fa x ≤ fa y := fa_le_iff.mpr h

theorem block {q : ℕ} (hq : 1 ≤ q) (L : ℕ) : mu (seg q L) = seg (fa q) (fa (q + L) - fa q) := by
  induction L with
  | zero => simp [seg_zero, mu]
  | succ L ih =>
    rw [seg_add, seg_one, mu_append, ih]
    have : mu [u (q + L)] = img (u (q + L)) := by simp [mu]
    rw [this, img_u (by omega)]
    have m1 : fa q ≤ fa (q + L) := fa_mono (by omega)
    have m2 : fa (q + L) ≤ fa (q + L + 1) := fa_mono (by omega)
    rw [show fa (q + (L + 1)) - fa q = (fa (q + L) - fa q) + (fa (q + L + 1) - fa (q + L)) by
      rw [show q + (L + 1) = q + L + 1 by omega]; omega, seg_add]
    congr 2
    omega

theorem fa_add_ge (q L : ℕ) : fa q + L ≤ fa (q + L) := by
  induction L with
  | zero => simp
  | succ L ih => have := (fa_succ (q + L)).1; rw [show q + (L + 1) = q + L + 1 by omega]; omega

theorem seg_drop_take (p0 M d : ℕ) (h : d + 14 ≤ M) :
    ((seg p0 M).drop d).take 14 = seg (p0 + d) 14 := by
  rw [show M = d + (14 + (M - d - 14)) by omega, seg_add, seg_add]
  rw [List.drop_left' (seg_length _ _), List.take_left' (seg_length _ _)]

noncomputable def window (p : ℕ) : List ℕ := seg p 14

theorem window_step {p : ℕ} (hp : 2 ≤ p) : ∃ q, 1 ≤ q ∧ q < p ∧
    (window p = (mu (window q)).take 14 ∨
      (u q ≤ 4 ∧ window p = ((mu (window q)).drop 1).take 14)) := by
  have hp1 : 1 ≤ p := by omega
  have hlt := parent_lt hp
  obtain ⟨h1, h2, h3⟩ := parent_spec hp1
  set q := parent p with hqdef
  refine ⟨q, h1, hlt, ?_⟩
  unfold window
  rw [block h1]
  have hs := fa_succ q
  by_cases he : fa q = p
  · left
    have := seg_drop_take (fa q) (fa (q + 14) - fa q) 0 (by have := fa_add_ge q 14; omega)
    rw [List.drop_zero, add_zero] at this
    rw [this, he]
  · right
    have hA : IsA q := (step_iff q).mp (by omega)
    refine ⟨(u_le_four_iff h1).mpr hA, ?_⟩
    have hge : fa q + 15 ≤ fa (q + 14) := by
      have := fa_add_ge (q + 1) 13
      rw [step_two q hA, show q + 1 + 13 = q + 14 by omega] at this
      omega
    rw [seg_drop_take (fa q) (fa (q + 14) - fa q) 1 (by omega)]
    congr 1
    omega

theorem seg_one_iter (k : ℕ) : seg 1 ((mu^[k] [0]).length) = mu^[k] [0] := by
  induction k with
  | zero => simp [seg_one, u_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set w := mu^[k] [0]
    have hb : mu w = seg 1 (fa (1 + w.length) - 1) := by
      conv_lhs => rw [← ih]
      rw [block (le_refl 1), fa_one]
    rw [hb, seg_length]

theorem window_one : window 1 = [0, 5, 3, 1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2] := by
  have h := seg_one_iter 6
  have hl : (mu^[6] [0]).length = 21 := by decide
  have ht : (mu^[6] [0]).take 14 = [0, 5, 3, 1, 5, 2, 5, 3, 1, 6, 3, 1, 5, 2] := by decide
  rw [hl] at h
  unfold window
  rw [← ht, ← h, show (21 : ℕ) = 14 + 7 by rfl, seg_add, List.take_left' (seg_length _ _)]

set_option maxRecDepth 100000 in
theorem X_closed : ∀ w ∈ X, (mu w).take 14 ∈ X ∧ (w.headD 9 ≤ 4 → ((mu w).drop 1).take 14 ∈ X) := by
  decide

theorem window_head (p : ℕ) : (window p).headD 9 = u p := by
  simp [window, seg, List.range_succ_eq_map]

theorem window_mem : ∀ p : ℕ, 1 ≤ p → window p ∈ X := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases Nat.lt_or_ge p 2 with h | h
    · have : p = 1 := by omega
      subst this
      rw [window_one]; decide
    · obtain ⟨q, hq, hqp, hw⟩ := window_step h
      have hX := ih q hqp hq
      rcases hw with hw | ⟨h4, hw⟩
      · rw [hw]; exact (X_closed _ hX).1
      · rw [hw]; exact (X_closed _ hX).2 (by rw [window_head]; exact h4)

theorem window_getD (p i : ℕ) (hi : i < 14) : (window p).getD i 9 = u (p + i) := by
  simp [window, seg, List.getD_eq_getElem?_getD, hi]

end OMA.P341262

namespace OMA.P341262

theorem X_Q1 : ∀ w ∈ X, 5 ≤ w.getD 0 9 → (w.getD 1 9 = 2 ∨ w.getD 1 9 = 3 ∨ w.getD 1 9 = 4) := by
  decide

theorem X_Q2 : ∀ w ∈ X, w.getD 0 9 ≤ 4 → (w.getD 1 9 ≠ 2 ∧ w.getD 1 9 ≠ 3 ∧ w.getD 1 9 ≠ 4) := by
  decide

theorem X_Q3 : ∀ w ∈ X, w.getD 1 9 ≠ 0 := by
  decide

theorem X_gap : ∀ w ∈ X, w.getD 0 9 = 3 →
    ∃ d ∈ [3, 5, 10, 13], w.getD d 9 = 3 ∧ ∀ j < d, 0 < j → w.getD j 9 ≠ 3 := by
  decide

theorem Q1 {p : ℕ} (hp : 1 ≤ p) (h : 5 ≤ u p) :
    u (p + 1) = 2 ∨ u (p + 1) = 3 ∨ u (p + 1) = 4 := by
  have := X_Q1 _ (window_mem p hp)
  rw [window_getD p 0 (by norm_num), window_getD p 1 (by norm_num), add_zero] at this
  exact this h

theorem Q2 {p : ℕ} (hp : 1 ≤ p) (h : u p ≤ 4) :
    u (p + 1) ≠ 2 ∧ u (p + 1) ≠ 3 ∧ u (p + 1) ≠ 4 := by
  have := X_Q2 _ (window_mem p hp)
  rw [window_getD p 0 (by norm_num), window_getD p 1 (by norm_num), add_zero] at this
  exact this h

theorem u_ne_zero {p : ℕ} (hp : 2 ≤ p) : u p ≠ 0 := by
  have := X_Q3 _ (window_mem (p - 1) (by omega))
  rw [window_getD (p - 1) 1 (by norm_num), show p - 1 + 1 = p by omega] at this
  exact this

theorem gap_u {p : ℕ} (hp : 1 ≤ p) (h : u p = 3) :
    ∃ d ∈ [3, 5, 10, 13], u (p + d) = 3 ∧ ∀ j < d, 0 < j → u (p + j) ≠ 3 := by
  obtain ⟨d, hd, h1, h2⟩ := X_gap _ (window_mem p hp)
    (by rw [window_getD p 0 (by norm_num), add_zero]; exact h)
  have hd14 : d < 14 := by simp at hd; omega
  refine ⟨d, hd, ?_, ?_⟩
  · rw [← window_getD p d hd14]; exact h1
  · intro j hj hj0
    rw [← window_getD p j (by omega)]
    exact h2 j hj hj0

end OMA.P341262

namespace OMA.P341262

open OMA.S_oeis_a341262 (W)

/-- The terms of A341262 (old statement form): positive integers not of the form `W n k`. -/
def S : Set ℕ := {m | 0 < m ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → W n k ≠ m}

/-- A341262 with offset 1 (old statement form). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ S) (n - 1)

end OMA.P341262

namespace OMA.P341262

open OMA.S_oeis_a341262 (W)
open Real

theorem ceil_eq {n : ℕ} (hn : 1 ≤ n) : ⌈(n : ℝ) * goldenRatio⌉₊ = fa n + 1 := by
  rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
  have := remainder_bounds n (by omega)
  push_cast
  constructor <;> linarith [this.1, this.2]

theorem W_eq {n k : ℕ} (hn : 1 ≤ n) :
    W n k = Nat.fib (k + 1) * (fa n + 1) + (n - 1) * Nat.fib k := by
  unfold W; rw [ceil_eq hn]

theorem W_add (n k : ℕ) : W n (k + 2) = W n (k + 1) + W n k := by
  unfold W
  have h1 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [h1, h2]
  ring

theorem W_one {n : ℕ} (hn : 1 ≤ n) : W n 1 = fa n + n := by
  rw [W_eq hn]
  have e2 : Nat.fib (1 + 1) = 1 := by decide
  rw [e2, Nat.fib_one]
  omega

theorem W_two {n : ℕ} (hn : 1 ≤ n) : W n 2 = fa (fa n + n + 1) := by
  rw [W_eq hn]
  have e3 : Nat.fib (2 + 1) = 2 := by decide
  rw [e3, Nat.fib_two, step_one _ (IsB_not_IsA ⟨n, hn, rfl⟩), AB n hn]
  omega

theorem W_two_pos {n : ℕ} (hn : 1 ≤ n) : 0 < W n 2 := by
  rw [W_two hn]; exact fa_pos (by omega)

theorem W_three {n : ℕ} (hn : 1 ≤ n) : W n 3 = fa (W n 2) := by
  have h := W_add n 1
  rw [W_one hn] at h
  rw [show (3 : ℕ) = 1 + 2 by rfl, h]
  rw [W_two hn]
  have := AA (fa n + n + 1) (by omega)
  omega

theorem W_four {n : ℕ} (hn : 1 ≤ n) : W n 4 = sg (W n 3) := by
  have h := W_add n 2
  have hA : IsA (W n 3) := by rw [W_three hn]; exact IsA_fa (W_two_pos hn)
  rw [show (4 : ℕ) = 2 + 2 by rfl, h, sg_of_A hA]
  have := AA (W n 2) (W_two_pos hn)
  rw [W_three hn] at *
  omega

theorem W_ge_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 2 ≤ W n k := by
  rw [W_eq hn]
  have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ fa n := fa_pos (by omega)
  nlinarith

theorem W_sg {n : ℕ} (hn : 1 ≤ n) (i : ℕ) : W n (i + 4) = sg (W n (i + 3)) := by
  induction i with
  | zero => exact W_four hn
  | succ i ih =>
    have hpos : 0 < W n (i + 3) := by have := W_ge_two hn (by omega : 1 ≤ i + 3); omega
    rw [show i + 1 + 4 = i + 3 + 2 by omega, W_add, show i + 3 + 1 = i + 4 by omega,
      show i + 1 + 3 = i + 4 by omega, ih, sg_sg hpos]

theorem W_iter {n : ℕ} (hn : 1 ≤ n) (i : ℕ) : W n (i + 3) = sg^[i] (W n 3) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih, show i + 1 + 3 = i + 4 by omega, W_sg hn]

theorem f0f0_two {x : ℕ} (h : x = 2 ∨ x = 3 ∨ x = 4) : f0 (f0 x) = 2 := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem u_W_three {n : ℕ} (hn : 1 ≤ n) : u (W n 3) = 2 := by
  have hr : 1 ≤ fa n + n + 1 := by omega
  have hAr : IsA (fa n + n + 1) := by
    have hB : IsB (fa n + n) := ⟨n, hn, rfl⟩
    rcases A_or_B (by omega : 0 < fa n + n + 1) with h | h
    · exact h
    · exfalso
      obtain ⟨y, hy, hy2⟩ := IsB_iff.mp h
      obtain ⟨z, hz, hz2⟩ := IsB_iff.mp hB
      -- fa y = fa z + 1 contradicts the gaps of fa at the A-point z
      have h1 : fa z < fa y := by omega
      rw [fa_lt_iff] at h1
      have h2 := fa_mono (show z + 1 ≤ y by omega)
      rw [step_two z hz] at h2
      omega
  rw [W_three hn, W_two hn, u_fa (by have := fa_pos (show 0 < fa n + n + 1 by omega); omega),
    u_fa hr]
  apply f0f0_two
  have h5 : 5 ≤ u (fa n + n) := (u_ge_five_iff (by omega)).mpr ⟨n, hn, rfl⟩
  exact Q1 (by omega) h5

theorem gamE_three : ¬ gamE 3 := by unfold gamE; omega

theorem u_W_ne_three {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : u (W n k) ≠ 3 := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | h3
  · rw [W_one hn]
    have := (u_ge_five_iff (by omega)).mpr (⟨n, hn, rfl⟩ : IsB (fa n + n))
    omega
  · have h : u (W n 2) ≤ 2 := by
      rw [u_le_two_iff (W_two_pos hn)]
      refine ⟨fa n + n + 1, ?_, W_two hn⟩
      -- fa n + n + 1 = fa (fa n + 1)
      refine ⟨fa n + 1, by omega, ?_⟩
      rw [step_two (fa n) (IsA_fa hn)]
      have := AA n hn
      omega
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
    rw [W_iter hn]
    intro h
    have hc : 1 ≤ W n 3 := by have := W_ge_two hn (by omega : 1 ≤ 3); omega
    have := (gamE_iter hc i).mpr (by rw [u_W_three hn]; unfold gamE; omega)
    rw [h] at this
    exact gamE_three this

end OMA.P341262

namespace OMA.P341262

open OMA.S_oeis_a341262 (W)
open Real

/-- Every `m ≥ 2` whose letter is not `Eo` (code 3) is an entry of the ceiling array. -/
theorem in_W_of {m : ℕ} (hm : 2 ≤ m) (hu : u m ≠ 3) : ∃ n k, 1 ≤ n ∧ 1 ≤ k ∧ W n k = m := by
  by_cases hB : IsB m
  · obtain ⟨n, hn, rfl⟩ := hB
    exact ⟨n, 1, hn, le_rfl, W_one hn⟩
  have hm1 : 1 ≤ m := by omega
  have h4 : u m ≤ 4 := by have := (u_ge_five_iff hm1).not.mpr hB; omega
  have h0 := u_ne_zero hm
  by_cases h2 : u m ≤ 2
  · obtain ⟨y, ⟨r, hr, rfl⟩, rfl⟩ := (u_le_two_iff hm1).mp h2
    have hr2 : 2 ≤ r := by
      by_contra h
      have : r = 1 := by omega
      subst this
      rw [fa_one, fa_one] at hm; omega
    by_cases hA : IsA (r - 1)
    · have hs := step_two (r - 1) hA
      rw [show r - 1 + 1 = r by omega] at hs
      obtain ⟨n, hn, hn2⟩ := IsB_iff.mpr ⟨r - 1, hA, rfl⟩
      refine ⟨n, 2, hn, by norm_num, ?_⟩
      rw [W_two hn]
      congr 1
      omega
    · obtain ⟨n, hn, hn2⟩ := not_IsA_IsB (by omega) hA
      refine ⟨n, 3, hn, by norm_num, ?_⟩
      rw [W_three hn, W_two hn, show fa n + n + 1 = r by omega]
  · have h4' : u m = 4 := by omega
    obtain ⟨c, i, hc, hcu, rfl⟩ := descent m hm1
    have hg : gamE (u c) := (gamE_iter hc i).mp (by rw [h4']; unfold gamE; omega)
    have hc2 : u c = 2 := by unfold gamE at hg; omega
    obtain ⟨y, ⟨r, hr, rfl⟩, rfl⟩ := (u_le_two_iff hc).mp (by omega)
    rw [u_fa (IsA_pos ⟨r, hr, rfl⟩), u_fa hr] at hc2
    have hr2 : 2 ≤ r := by
      by_contra h
      have : r = 1 := by omega
      subst this
      rw [u_one] at hc2
      exact absurd hc2 (by decide)
    have hr0 := u_ne_zero hr2
    have hr6 := u_le_six r
    by_cases hA : IsA (r - 1)
    · exfalso
      have hq := Q2 (by omega) ((u_le_four_iff (by omega)).mpr hA)
      rw [show r - 1 + 1 = r by omega] at hq
      have : u r = 1 ∨ u r = 5 ∨ u r = 6 := by omega
      rcases this with h | h | h <;> rw [h] at hc2 <;> exact absurd hc2 (by decide)
    · obtain ⟨n, hn, hn2⟩ := not_IsA_IsB (by omega) hA
      refine ⟨n, i + 3, hn, by omega, ?_⟩
      rw [W_iter hn, W_three hn, W_two hn, show fa n + n + 1 = r by omega]

theorem mem_S_iff (m : ℕ) : m ∈ S ↔ m = 1 ∨ (2 ≤ m ∧ u m = 3) := by
  constructor
  · rintro ⟨hm, hW⟩
    by_contra hcon
    have hm2 : 2 ≤ m := by omega
    have hu3 : u m ≠ 3 := fun h => hcon (Or.inr ⟨hm2, h⟩)
    obtain ⟨n, k, hn, hk, he⟩ := in_W_of hm2 hu3
    exact hW n k hn hk he
  · rintro (rfl | ⟨hm2, hu⟩)
    · refine ⟨by norm_num, fun n k hn hk => ?_⟩
      have := W_ge_two hn hk
      omega
    · refine ⟨by omega, fun n k hn hk he => ?_⟩
      exact u_W_ne_three hn hk (he ▸ hu)

end OMA.P341262

namespace OMA.P341262

open OMA.S_oeis_a341262 (W)

theorem u_prefix : ∀ i < 55, u (1 + i) = (mu^[8] [0]).getD i 9 := by
  intro i hi
  have h := seg_one_iter 8
  have hl : (mu^[8] [0]).length = 55 := by decide
  rw [hl] at h
  rw [← h]
  simp [seg, List.getD_eq_getElem?_getD, hi]

def inScB (m : ℕ) : Bool := m == 1 || (2 ≤ m && (mu^[8] [0]).getD (m - 1) 9 == 3)

theorem mem_S_small {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 55) : m ∈ S ↔ inScB m = true := by
  have hu : u m = (mu^[8] [0]).getD (m - 1) 9 := by
    rw [← u_prefix (m - 1) (by omega)]; congr 1; omega
  rw [mem_S_iff, inScB, ← hu]
  simp

theorem gap_S {s : ℕ} (hs : s ∈ S) :
    ∃ d ∈ ({2, 3, 5, 10, 13} : Set ℕ), s + d ∈ S ∧ ∀ j, 0 < j → j < d → s + j ∉ S := by
  rcases (mem_S_iff s).mp hs with rfl | ⟨hs2, hu⟩
  · refine ⟨2, by simp, ?_, ?_⟩
    · rw [mem_S_small (by norm_num) (by norm_num)]; decide
    · intro j hj0 hj
      have : j = 1 := by omega
      subst this
      rw [mem_S_small (by norm_num) (by norm_num)]; decide
  · obtain ⟨d, hd, h1, h2⟩ := gap_u (by omega) hu
    refine ⟨d, by simp at hd ⊢; omega, ?_, ?_⟩
    · rw [mem_S_iff]; right; exact ⟨by omega, h1⟩
    · intro j hj0 hj
      rw [mem_S_iff]
      rintro (h | ⟨_, h⟩)
      · omega
      · exact h2 j hj hj0 h

theorem S_unbounded : ∀ N : ℕ, ∃ s ∈ S, N < s := by
  intro N
  induction N with
  | zero => exact ⟨1, (mem_S_iff 1).mpr (Or.inl rfl), by norm_num⟩
  | succ N ih =>
    obtain ⟨s, hs, hNs⟩ := ih
    by_cases h : N + 1 < s
    · exact ⟨s, hs, h⟩
    · obtain ⟨d, hd, h1, _⟩ := gap_S hs
      refine ⟨s + d, h1, ?_⟩
      simp at hd; omega

theorem S_infinite : (Set.ofPred (fun m : ℕ => m ∈ S)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨s, hs, hlt⟩ := S_unbounded N
  have : s ≤ N := hN hs
  omega

theorem nth_succ_eq {n s d : ℕ} (hs : Nat.nth (· ∈ S) n = s) (hd : 0 < d) (hsd : s + d ∈ S)
    (hno : ∀ j, 0 < j → j < d → s + j ∉ S) : Nat.nth (· ∈ S) (n + 1) = s + d := by
  have hinf := S_infinite
  have h1 : Nat.nth (· ∈ S) n < Nat.nth (· ∈ S) (n + 1) :=
    Nat.nth_strictMono hinf (Nat.lt_succ_self n)
  have h2 : Nat.nth (· ∈ S) (n + 1) ∈ S := Nat.nth_mem_of_infinite hinf _
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have := Nat.le_nth_of_lt_nth_succ h hsd
    omega
  · by_contra h
    rw [not_le] at h
    apply hno (Nat.nth (· ∈ S) (n + 1) - s) (by omega) (by omega)
    rw [show s + (Nat.nth (· ∈ S) (n + 1) - s) = Nat.nth (· ∈ S) (n + 1) by omega]
    exact h2

theorem nth_zero_S : Nat.nth (· ∈ S) 0 = 1 := by
  have h2 : Nat.nth (· ∈ S) 0 ∈ S := Nat.nth_mem_of_infinite S_infinite 0
  have h0 : 0 < Nat.nth (· ∈ S) 0 := h2.1
  have h1 : (1 : ℕ) ∈ S := (mem_S_iff 1).mpr (Or.inl rfl)
  have : Nat.nth (· ∈ S) 0 ≤ 1 := by
    rw [Nat.nth_zero]; exact Nat.sInf_le h1
  omega

theorem conc {n s d : ℕ} (hs : Nat.nth (· ∈ S) n = s) (hd : 0 < d) (hb : 1 ≤ s)
    (hb2 : s + d ≤ 55)
    (hc : inScB (s + d) = true ∧ ∀ j < d, 0 < j → inScB (s + j) = false) :
    Nat.nth (· ∈ S) (n + 1) = s + d := by
  apply nth_succ_eq hs hd
  · rw [mem_S_small (by omega) hb2]; exact hc.1
  · intro j hj0 hj
    rw [mem_S_small (by omega) (by omega), hc.2 j hj hj0]
    simp

theorem main_proof :
    Set.range (fun n : ℕ => a (n + 2) - a (n + 1)) =
      {2, 3, 5, 10, 13} := by
  have ha : ∀ n, a (n + 1) = Nat.nth (· ∈ S) n := fun n => by
    simp [a]
  have ha2 : ∀ n, a (n + 2) = Nat.nth (· ∈ S) (n + 1) := fun n => ha (n + 1)
  ext d
  simp only [Set.mem_range, ha]
  constructor
  · rintro ⟨n, rfl⟩
    have hs : Nat.nth (· ∈ S) n ∈ S := Nat.nth_mem_of_infinite S_infinite n
    obtain ⟨d, hd, h1, h2⟩ := gap_S hs
    have hd0 : 0 < d := by simp at hd; omega
    rw [nth_succ_eq rfl hd0 h1 h2, Nat.add_sub_cancel_left]
    exact hd
  · intro hd
    have e0 := nth_zero_S
    have e1 := conc e0 (d := 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e2 := conc e1 (d := 5) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e3 := conc e2 (d := 3) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e4 := conc e3 (d := 10) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e5 := conc e4 (d := 3) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e6 := conc e5 (d := 5) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e7 := conc e6 (d := 3) (by norm_num) (by norm_num) (by norm_num) (by decide)
    have e8 := conc e7 (d := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [e1, e0]⟩
    · exact ⟨2, by rw [e3, e2]⟩
    · exact ⟨1, by rw [e2, e1]⟩
    · exact ⟨3, by rw [e4, e3]⟩
    · exact ⟨7, by rw [e8, e7]⟩

end OMA.P341262

namespace OMA.P341262

open OMA.S_oeis_a341262 (W NotInArray)

theorem notInArray_eq : NotInArray = (· ∈ S) := by
  funext m
  apply propext
  simp only [NotInArray, S, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem nth_lt_succ (n : ℕ) : Nat.nth (· ∈ S) n < Nat.nth (· ∈ S) (n + 1) :=
  Nat.nth_strictMono S_infinite (Nat.lt_succ_self n)

theorem target_form :
    Set.range (fun i : ℕ => (Nat.nth NotInArray (i + 1) : ℤ) - Nat.nth NotInArray i) =
      {2, 3, 5, 10, 13} := by
  rw [notInArray_eq]
  have hcast : ∀ i : ℕ, ((Nat.nth (· ∈ S) (i + 1) : ℤ) - Nat.nth (· ∈ S) i) =
      ((a (i + 2) - a (i + 1) : ℕ) : ℤ) := by
    intro i
    have ha1 : a (i + 1) = Nat.nth (· ∈ S) i := by simp [a]
    have ha2 : a (i + 2) = Nat.nth (· ∈ S) (i + 1) := by simp [a]
    rw [ha1, ha2, Nat.cast_sub (nth_lt_succ i).le]
  have key : ∀ d : ℕ, d ∈ ({2, 3, 5, 10, 13} : Set ℕ) → ∃ i, a (i + 2) - a (i + 1) = d := by
    intro d hd
    rw [← main_proof] at hd
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, hi⟩
  ext z
  simp only [Set.mem_range, hcast]
  constructor
  · rintro ⟨i, rfl⟩
    have hm : a (i + 2) - a (i + 1) ∈ ({2, 3, 5, 10, 13} : Set ℕ) := by
      rw [← main_proof]
      exact ⟨i, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    rcases hm with h | h | h | h | h <;> rw [h] <;> norm_num
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨i, hi⟩ := key 2 (by simp)
      exact ⟨i, by rw [hi]; norm_num⟩
    · obtain ⟨i, hi⟩ := key 3 (by simp)
      exact ⟨i, by rw [hi]; norm_num⟩
    · obtain ⟨i, hi⟩ := key 5 (by simp)
      exact ⟨i, by rw [hi]; norm_num⟩
    · obtain ⟨i, hi⟩ := key 10 (by simp)
      exact ⟨i, by rw [hi]; norm_num⟩
    · obtain ⟨i, hi⟩ := key 13 (by simp)
      exact ⟨i, by rw [hi]; norm_num⟩

end OMA.P341262

open OMA.S_oeis_a341262 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341262.main := by
  exact OMA.P341262.target_form

-- The statement statements/oeis-a341262.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
