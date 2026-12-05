import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1

-- The descent and block-checking lemmas come from the original proof by @Twalways.
-- Checking every seed in one interval removes the separate residue class arguments.

open CollatzConjecture

private def cstep (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

private lemma cstep_eq (x : ℕ) : cstep x = CollatzConjecture.collatzStep x := by
  unfold cstep CollatzConjecture.collatzStep
  cases h : Nat.beq (x % 2) 0
  · have hne : x % 2 ≠ 0 := by intro he; rw [he] at h; simp at h
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    simp [ho]
  · have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    simp [he]

private def dropsBelow (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x => if Nat.blt x target then true else dropsBelow target fuel (cstep x)

private lemma dropsBelow_sound (target : ℕ) : ∀ fuel x : ℕ,
    dropsBelow target fuel x = true → ∃ i : ℕ, collatzStep^[i] x < target
  | 0, x, h => by
    simp only [dropsBelow, Nat.blt_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [dropsBelow] at h
    cases hx : Nat.blt x target
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi⟩ := dropsBelow_sound target fuel (cstep x) h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cstep_eq]
      exact hi
    · exact ⟨0, Nat.blt_eq.mp hx⟩

private def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkBlock f lo d && checkBlock f (lo + 2 ^ d) d

private lemma checkBlock_sound {f : ℕ → Bool} : ∀ d lo q : ℕ,
    checkBlock f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [checkBlock, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkBlock_sound d lo q h.1 h1 hlt
    · exact checkBlock_sound d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

private lemma checkAll_ok : checkBlock (fun n => dropsBelow n 220 n) 2 16 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Bool.and_eq_true_iff.mpr <;> constructor <;> decide +kernel

private lemma collatz_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ collatzStep x := by
  unfold collatzStep
  by_cases he : Even x
  · rw [if_pos he]
    have hm : x % 2 = 0 := Nat.even_iff.mp he
    omega
  · rw [if_neg he]
    omega

private lemma collatz_iter_pos {x : ℕ} (hx : 1 ≤ x) : ∀ i : ℕ, 1 ≤ collatzStep^[i] x
  | 0 => hx
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact collatz_pos (collatz_iter_pos hx i)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h1 hhi
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · obtain ⟨i, hi⟩ := dropsBelow_sound n 220 n
        (checkBlock_sound (f := fun m => dropsBelow m 220 m) 16 2 n checkAll_ok (by omega) (by omega))
      have hpos : 1 ≤ collatzStep^[i] n := collatz_iter_pos h1 i
      obtain ⟨t, ht⟩ := ih (collatzStep^[i] n) hi hpos (lt_trans hi hhi)
      exact ⟨t + i, by rw [Function.iterate_add_apply, ht]⟩
