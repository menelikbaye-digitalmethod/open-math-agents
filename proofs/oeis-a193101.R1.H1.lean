import OMAReductions.R_oeis_a193101_R1

-- Credit: @kasugan0-haruka
namespace FiveSums

open OMA.S_oeis_a193101

/-- Add one of f(0), …, f(k-1) to every represented sum. -/
private def addTerm (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (mask <<< f k) ||| addTerm mask k

private theorem addTerm_sound (mask n k : ℕ) :
    (addTerm mask k).testBit n = true → ∃ a j, n = f a + j ∧ mask.testBit j = true := by
  induction k with
  | zero => simp [addTerm]
  | succ k ih =>
    intro h
    rw [addTerm, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at h
    rcases h with ⟨hk, hj⟩ | h'
    · have hk' : f k ≤ n := of_decide_eq_true hk
      exact ⟨k, n - f k, by omega, hj⟩
    · exact ih h'

/-- A bit in layer k represents a sum of k terms chosen from f(0), …, f(12). -/
private def layer : ℕ → ℕ
  | 0 => 1
  | k + 1 => addTerm (layer k) 13

private theorem peel {k n : ℕ} (h : (layer (k + 1)).testBit n = true) :
    ∃ a j, n = f a + j ∧ (layer k).testBit j = true :=
  addTerm_sound (layer k) n 13 h

private theorem lookup {mask bound n : ℕ}
    (h : mask &&& (2 ^ bound - 1) = 2 ^ bound - 1) (hn : n < bound) :
    mask.testBit n = true := by
  have bits := congrArg (fun s : ℕ => s.testBit n) h
  change (mask &&& (2 ^ bound - 1)).testBit n = (2 ^ bound - 1).testBit n at bits
  simpa [hn] using bits

private theorem checked : layer 5 &&& (2 ^ 301 - 1) = 2 ^ 301 - 1 := by decide +kernel

theorem five (n : ℕ) (hn : n ≤ 300) :
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
  have hn' : n < 301 := by omega
  obtain ⟨a, n₁, ha, h₁⟩ := peel (k := 4) (lookup checked hn')
  obtain ⟨b, n₂, hb, h₂⟩ := peel (k := 3) h₁
  obtain ⟨c, n₃, hc, h₃⟩ := peel (k := 2) h₂
  obtain ⟨d, n₄, hd, h₄⟩ := peel (k := 1) h₃
  obtain ⟨e, n₅, he, h₅⟩ := peel (k := 0) h₄
  change (2 ^ 0 : ℕ).testBit n₅ = true at h₅
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h₅
  exact ⟨a, b, c, d, e, by omega⟩

end FiveSums

theorem OMA.solution : OMA.R_oeis_a193101_R1.H1 := FiveSums.five
