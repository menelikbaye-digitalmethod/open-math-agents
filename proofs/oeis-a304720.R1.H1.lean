import OMAReductions.R_oeis_a304720_R1

/-!
# oeis-a304720.R1.H1: the range n <= 300

A table gives k for each n; squarefreeness of n - (4^k - k) < 324 is checked by trial division
by the squares d^2 with 2 <= d < 18.
-/

namespace A304720

def sqf (m : ℕ) : Bool :=
  decide (0 < m) && (List.range 18).all fun d => decide (d < 2) || decide (m % (d * d) ≠ 0)

theorem sqf_sound (m : ℕ) (hm : m < 324) (h : sqf m = true) : Squarefree m := by
  simp only [sqf, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h0', hall⟩ := h
  intro x hx
  rw [Nat.isUnit_iff]
  have hle : x * x ≤ m := Nat.le_of_dvd h0' hx
  have hx18 : x < 18 := by
    by_contra hc
    have : 18 * 18 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases hall x hx18 with h2 | h2
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx; omega
    omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hx) h2

def chk : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: t, n => decide (4 ^ k - k < n) && (sqf (n - (4 ^ k - k)) && chk t (n + 1))

theorem chk_sound : ∀ (l : List ℕ) (n0 : ℕ), chk l n0 = true →
    ∀ n, n0 ≤ n → n < n0 + l.length → n ≤ 300 →
      ∃ k : ℕ, 4 ^ k - k < n ∧ Squarefree (n - (4 ^ k - k))
  | [], n0, _, n, h1, h2, _ => by simp at h2; omega
  | k :: t, n0, h, n, h1, h2, h3 => by
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hlt, hs, ht⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      have hlt' : 4 ^ k - k < n0 := of_decide_eq_true hlt
      exact ⟨k, hlt', sqf_sound _ (by omega) hs⟩
    · exact chk_sound t (n0 + 1) ht n (by omega) (by simp at h2; omega) h3

def W : List ℕ := [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 2, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 2, 1, 2, 3, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0]

theorem run : chk W 2 = true := by decide +kernel

theorem len : W.length = 299 := by decide +kernel

end A304720

theorem OMA.solution : OMA.R_oeis_a304720_R1.H1 := by
  intro n h300 h1
  exact A304720.chk_sound A304720.W 2 A304720.run n (by omega) (by
    have := A304720.len
    omega) h300
