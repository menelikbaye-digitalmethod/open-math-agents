import OMAReductions.R_oeis_a263977_R1

-- Step oeis-a263977.R1.H1: for every even 0 < k ≤ 300 there is a prime p with k² + p² prime.
-- An explicit table of p (entry 0 for odd k or k = 0), checked by a trial-division test proved equal to Nat.Prime.

namespace OMA_a263977_H1

/-- `noDiv n k d`: no `m` with `d ≤ m`, `m * m ≤ n` divides `n` (with fuel `k`). -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else if n % d = 0 then false else noDiv n k (d + 1)

lemma noDiv_iff (n : ℕ) : ∀ k d : ℕ, n < (d + k) * (d + k) →
    (noDiv n k d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro k
  induction k with
  | zero =>
    intro d hd
    simp only [noDiv, true_iff]
    intro m hm hmn
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ k ih =>
    intro d hd
    simp only [noDiv]
    by_cases h1 : n < d * d
    · simp only [h1, if_true, true_iff]
      intro m hm hmn
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true, Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d + 1) (by rw [show d + 1 + k = d + (k + 1) by omega]; exact hd)]
        constructor
        · intro h m hm hmn hdvd
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
          · exact h m hlt hmn hdvd
        · intro h m hm hmn
          exact h m (by omega) hmn

/-- Fast primality test. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms => ?_⟩
    exact (noDiv_iff n n 2 (by nlinarith)).mp h m hm (Nat.le_sqrt.mp hms)
  · rintro ⟨h2, h⟩
    refine ⟨h2, (noDiv_iff n n 2 (by nlinarith)).mpr fun m hm hmn => h m hm (Nat.le_sqrt.mpr hmn)⟩


def ok (k p : ℕ) : Bool := (k == 0) || (k % 2 == 1) || (isPrimeB p && isPrimeB (k ^ 2 + p ^ 2))

lemma ok_sound {k p : ℕ} (h : ok k p = true) (hk : 0 < k) (he : Even k) :
    ∃ q : ℕ, q.Prime ∧ (k ^ 2 + q ^ 2).Prime := by
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isPrimeB_iff] at h
  rcases h with (h | h) | ⟨h1, h2⟩
  · omega
  · exact absurd (Nat.even_iff.mp he) (by omega)
  · exact ⟨p, h1, h2⟩

def allOK : ℕ → List ℕ → Bool
  | _, [] => true
  | k, p :: ps => ok k p && allOK (k + 1) ps

lemma allOK_sound : ∀ (L : List ℕ) (s : ℕ), allOK s L = true →
    ∀ k, s ≤ k → k < s + L.length → 0 < k → Even k → ∃ q : ℕ, q.Prime ∧ (k ^ 2 + q ^ 2).Prime := by
  intro L
  induction L with
  | nil => intro s _ k h1 h2; simp at h2; omega
  | cons p ps ih =>
    intro s h k h1 h2 hk he
    simp only [allOK, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ok_sound h3 hk he
    · exact ih (s + 1) h4 k (by omega) (by simp at h2; omega) hk he

def tbl : List ℕ := [0, 0, 3, 0, 5, 0, 5, 0, 3, 0, 3, 0, 7, 0, 11, 0, 5, 0, 5, 0, 3, 0, 5, 0, 5, 0, 5, 0, 5, 0, 11, 0, 3, 0, 5, 0, 5, 0, 3, 0, 3, 0, 5, 0, 19, 0, 5, 0, 13, 0, 7, 0, 3, 0, 11, 0, 11, 0, 3, 0, 13, 0, 3, 0, 11, 0, 29, 0, 5, 0, 3, 0, 5, 0, 5, 0, 5, 0, 7, 0, 7, 0, 3, 0, 11, 0, 11, 0, 3, 0, 11, 0, 7, 0, 5, 0, 5, 0, 3, 0, 3, 0, 5, 0, 11, 0, 5, 0, 5, 0, 3, 0, 3, 0, 59, 0, 11, 0, 3, 0, 7, 0, 13, 0, 5, 0, 5, 0, 7, 0, 11, 0, 5, 0, 5, 0, 5, 0, 5, 0, 3, 0, 3, 0, 11, 0, 5, 0, 5, 0, 7, 0, 23, 0, 5, 0, 19, 0, 5, 0, 3, 0, 7, 0, 5, 0, 5, 0, 13, 0, 3, 0, 7, 0, 19, 0, 19, 0, 17, 0, 13, 0, 5, 0, 19, 0, 29, 0, 3, 0, 3, 0, 7, 0, 19, 0, 59, 0, 5, 0, 3, 0, 3, 0, 5, 0, 5, 0, 7, 0, 11, 0, 3, 0, 5, 0, 5, 0, 3, 0, 3, 0, 7, 0, 31, 0, 11, 0, 5, 0, 13, 0, 5, 0, 11, 0, 5, 0, 13, 0, 7, 0, 3, 0, 5, 0, 11, 0, 7, 0, 7, 0, 17, 0, 19, 0, 11, 0, 13, 0, 19, 0, 5, 0, 29, 0, 11, 0, 5, 0, 7, 0, 37, 0, 19, 0, 19, 0, 17, 0, 13, 0, 5, 0, 5, 0, 31, 0, 17, 0, 11, 0, 7, 0, 5, 0, 5, 0, 3, 0, 11]

lemma tbl_len : tbl.length = 301 := by decide +kernel

lemma tbl_ok : allOK 0 tbl = true := by decide +kernel

end OMA_a263977_H1

theorem OMA.solution : OMA.R_oeis_a263977_R1.H1 := by
  intro k hk hpos he
  exact OMA_a263977_H1.allOK_sound OMA_a263977_H1.tbl 0 OMA_a263977_H1.tbl_ok k (by omega)
    (by rw [OMA_a263977_H1.tbl_len]; omega) hpos he
