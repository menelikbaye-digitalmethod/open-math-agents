import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1

-- The binary block certificate and its soundness argument are adapted from @Twalways.

open CollatzConjecture

private def cstep (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

private lemma cstep_eq (x : ℕ) : cstep x = CollatzConjecture.collatzStep x := by
  simp [cstep, CollatzConjecture.collatzStep, Nat.even_iff, Nat.beq_eq]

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

set_option maxHeartbeats 1500000 in
private lemma certified : checkBlock (fun n => dropsBelow n 220 n) 1000 17 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Bool.and_eq_true_iff.mpr <;> constructor <;>
    apply Bool.and_eq_true_iff.mpr <;> constructor <;>
    apply Bool.and_eq_true_iff.mpr <;> constructor <;> decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi _
  exact dropsBelow_sound n 220 n
    (checkBlock_sound (f := fun m => dropsBelow m 220 m) 17 1000 n certified hlo (by omega))
