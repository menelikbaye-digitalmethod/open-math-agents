import OMAReductions.R_OeisA120424_conjecture2_R2

/-!
# Powers of two and unit gaps in A120424

Put `b n = f (a n)`. Consecutive values of `b` are never both even.
A sum step sets their absolute difference to the older value. An averaging
step halves the absolute difference. This gives the exact index relation
between noninitial unit gaps in `a` and power-of-two values of `b`.
-/

namespace OMA.R_OeisA120424_conjecture2_R2_H2_R1

open OeisA120424

private abbrev b (i : ℕ) : ℕ := f (a i)

private abbrev diffAt (i d : ℕ) : Prop :=
  b (i + 1) = b i + d ∨ b i = b (i + 1) + d

private theorem nextA (i : ℕ) : a (i + 2) = b (i + 1) + b i := rfl

private theorem nextB (i : ℕ) : b (i + 2) = f (b (i + 1) + b i) := rfl

private theorem someOdd (i : ℕ) : b i % 2 = 1 ∨ b (i + 1) % 2 = 1 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    change b (i + 1) % 2 = 1 ∨ b (i + 2) % 2 = 1
    by_cases hn : b (i + 1) % 2 = 1
    · exact Or.inl hn
    · have ho : b i % 2 = 1 := ih.resolve_right hn
      have hsum : (b (i + 1) + b i) % 2 ≠ 0 := by omega
      have hnext : b (i + 2) = b (i + 1) + b i := (nextB i).trans (if_neg hsum)
      right
      rw [hnext]
      omega

private theorem sumEven {i d : ℕ} (h : diffAt i (2 * d)) :
    (b (i + 1) + b i) % 2 = 0 := by
  change b (i + 1) = b i + 2 * d ∨ b i = b (i + 1) + 2 * d at h
  omega

private theorem diffAverage {i d : ℕ} (he : (b (i + 1) + b i) % 2 = 0) :
    diffAt (i + 1) d ↔ diffAt i (2 * d) := by
  change (b (i + 2) = b (i + 1) + d ∨ b (i + 1) = b (i + 2) + d) ↔
    (b (i + 1) = b i + 2 * d ∨ b i = b (i + 1) + 2 * d)
  have hnext : b (i + 2) = (b (i + 1) + b i) / 2 := (nextB i).trans (if_pos he)
  rw [hnext]
  omega

private theorem diffSum {i d : ℕ} (ho : (b (i + 1) + b i) % 2 ≠ 0) :
    diffAt (i + 1) d ↔ b i = d := by
  change (b (i + 2) = b (i + 1) + d ∨ b (i + 1) = b (i + 2) + d) ↔ b i = d
  have hnext : b (i + 2) = b (i + 1) + b i := (nextB i).trans (if_neg ho)
  rw [hnext]
  omega

private theorem halveToTwo (k i : ℕ) (h : diffAt i (2 ^ (k + 1))) :
    diffAt (i + k) 2 := by
  induction k generalizing i with
  | zero => simpa using h
  | succ k ih =>
    have hpow : (2 : ℕ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [pow_succ, Nat.mul_comm]
    have hd : diffAt i (2 * 2 ^ (k + 1)) := by simpa only [hpow] using h
    have hn := (diffAverage (sumEven hd)).mpr hd
    have idx : (i + 1) + k = i + (k + 1) := by omega
    rw [← idx]
    exact ih (i + 1) hn

private theorem twoAfterPower {i k : ℕ} (h : b i = 2 ^ (k + 1)) :
    diffAt (i + k + 1) 2 := by
  have he : b i % 2 = 0 := by
    rw [h, pow_succ]
    omega
  have ho := (someOdd i).resolve_left (by omega)
  have hs : (b (i + 1) + b i) % 2 ≠ 0 := by omega
  have hd := (diffSum (i := i) hs).mpr h
  rw [show i + k + 1 = (i + 1) + k by omega]
  exact halveToTwo k (i + 1) hd

private theorem tracePower (j k : ℕ) (h : diffAt j (2 ^ (k + 1))) :
    (j = 0 ∧ k = 0) ∨ ∃ i l : ℕ, b i = 2 ^ (l + 1) ∧ j + k = i + l + 1 := by
  induction j generalizing k with
  | zero =>
    change (3 : ℕ) = 1 + 2 ^ (k + 1) ∨ 1 = 3 + 2 ^ (k + 1) at h
    have hpow : (2 : ℕ) ^ (k + 1) = 2 := by
      generalize (2 : ℕ) ^ (k + 1) = value at h ⊢
      rcases h with h | h <;> omega
    left
    refine ⟨rfl, ?_⟩
    cases k with
    | zero => rfl
    | succ k =>
      rw [pow_succ, pow_succ] at hpow
      have hp : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
      omega
  | succ j ih =>
    by_cases he : (b (j + 1) + b j) % 2 = 0
    · have hd := (diffAverage (i := j) he).mp h
      have hpow : (2 : ℕ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
        rw [pow_succ, Nat.mul_comm]
      have hp : diffAt j (2 ^ (k + 1 + 1)) := by simpa only [hpow] using hd
      rcases ih (k + 1) hp with ⟨_, hk⟩ | ⟨i, l, hit, idx⟩
      · omega
      · exact Or.inr ⟨i, l, hit, by omega⟩
    · exact Or.inr ⟨j, k, (diffSum (i := j) he).mp h, by omega⟩

private theorem gapByDifference (j : ℕ) :
    (a (j + 3) = a (j + 2) + 1 ∨ a (j + 2) = a (j + 3) + 1) ↔ diffAt j 2 := by
  have criterion := HalfFibonacciGap.affine_criterion (n := j + 1) (by omega)
  have ha := nextA j
  constructor
  · intro hg
    obtain ⟨_, hd⟩ := criterion.mp hg
    change a (j + 2) = 2 * b (j + 1) + 2 ∨ a (j + 2) + 2 = 2 * b (j + 1) at hd
    change b (j + 1) = b j + 2 ∨ b j = b (j + 1) + 2
    omega
  · intro hd
    have he := sumEven (d := 1) (by simpa only [Nat.mul_one] using hd)
    apply criterion.mpr
    refine ⟨by simpa only [ha] using he, ?_⟩
    change a (j + 2) = 2 * b (j + 1) + 2 ∨ a (j + 2) + 2 = 2 * b (j + 1)
    change b (j + 1) = b j + 2 ∨ b j = b (j + 1) + 2 at hd
    omega

/-- For a gap at index `j + 2 > 2`, a hit at `i` with exponent `k+1` accounts for it
exactly when `j = i + k + 1`. -/
theorem gap_iff_power (j : ℕ) (hj : 0 < j) :
    (a (j + 3) = a (j + 2) + 1 ∨ a (j + 2) = a (j + 3) + 1) ↔
      ∃ i k : ℕ, b i = 2 ^ (k + 1) ∧ j = i + k + 1 := by
  rw [gapByDifference j]
  constructor
  · intro h
    have hpow : diffAt j (2 ^ (0 + 1)) := by simpa using h
    rcases tracePower j 0 hpow with ⟨hz, _⟩ | ⟨i, k, hb, idx⟩
    · omega
    · exact ⟨i, k, hb, by omega⟩
  · rintro ⟨i, k, h, rfl⟩
    exact twoAfterPower h

/-- A first return to a power of two beyond the three known hits. -/
def H1 : Prop := ∃ i k : ℕ, 9 ≤ i ∧ f (a i) = 2 ^ (k + 1)

/-- Any such return has a later successor. -/
def H2 : Prop :=
  ∀ i k : ℕ, 9 ≤ i → f (a i) = 2 ^ (k + 1) →
    ∃ j l : ℕ, i < j ∧ f (a j) = 2 ^ (l + 1)

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture2_R2.H2 := by
  intro first next
  have unbounded (M : ℕ) : ∃ i k : ℕ, 9 ≤ i ∧ M ≤ i ∧ b i = 2 ^ (k + 1) := by
    induction M with
    | zero =>
      obtain ⟨i, k, hi, h⟩ := first
      exact ⟨i, k, hi, Nat.zero_le i, h⟩
    | succ M ih =>
      obtain ⟨i, k, hi, hm, h⟩ := ih
      by_cases hl : M + 1 ≤ i
      · exact ⟨i, k, hi, hl, h⟩
      · obtain ⟨j, l, hj, hn⟩ := next i k hi h
        exact ⟨j, l, by omega, by omega, hn⟩
  intro M _
  obtain ⟨i, k, _, hi, h⟩ := unbounded M
  let j := i + k + 1
  have hj : 0 < j := by dsimp [j]; omega
  have hg := (gap_iff_power j hj).mpr ⟨i, k, h, rfl⟩
  exact ⟨j + 1, by dsimp [j]; omega,
    (HalfFibonacciGap.affine_criterion (n := j + 1) (by omega)).mp hg⟩

end OMA.R_OeisA120424_conjecture2_R2_H2_R1
