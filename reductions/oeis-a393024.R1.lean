import OMAStatements.S_oeis_a393024

-- Credit: @drdedge
/-!
Write n = q² + r with 0 ≤ r ≤ 2q. The 33 squares (q - h)² for h = 0,...,32
leave residuals r+h(2q - h). For q ≥ 64 each candidate base is at least q/2,
and the residual is smaller than its cube. Consequently the size condition
alone puts every cubic-or-higher prefix base before the new square base.
The remaining search concerns higher powers at residual size at most 66q.
-/
namespace OMA.R_oeis_a393024_R1
open OMA.S_oeis_a393024

def H1 : Prop := ∀ n : ℕ, 1190 < n → n < 4096 → IsTerm n

/-- A higher-power representation extends by a final square. -/
def H2 : Prop := ∀ r b : ℕ, 1 < b → r < b ^ 3 → (∃ (u : Fin 2) (l : List (ℕ × ℕ)), (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
    l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
    u.val + (l.map (fun p => p.1 ^ p.2)).sum = r) → IsTerm (r + b ^ 2)

/-- At least one of the square shifts leaves a higher-power representation. -/
def H3 : Prop := ∀ q r : ℕ, 64 ≤ q → r ≤ 2 * q →
  ∃ h : ℕ, h ≤ 32 ∧ (∃ (u : Fin 2) (l : List (ℕ × ℕ)), (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
    l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
    u.val + (l.map (fun p => p.1 ^ p.2)).sum = r + h * (2 * q - h))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393024.main := by
  intro small lift hit n hn
  by_cases h : n < 4096
  · exact small n hn h
  let q := n.sqrt
  have hq : q * q ≤ n := Nat.sqrt_le n
  have hq' : n < (q + 1)*(q + 1) := Nat.lt_succ_sqrt n
  have h64 : 64 ≤ q := by nlinarith
  let r := n - q * q
  have hnr : n = r + q * q := by dsimp [r]; omega
  have hr : r ≤ 2 * q := by nlinarith
  obtain ⟨i,hi,hmem⟩ := hit q r h64 hr
  let b := q - i
  have hb : q = b + i := by dsimp [b]; omega
  have h32 : 32 ≤ b := by omega
  have hsub : 2 * q - i = 2 * b + i := by omega
  have heq : n = (r + i * (2 * q - i)) + b ^ 2 := by rw [hnr,hsub,hb]; ring
  have hsize : r+i * (2 * q - i) ≤ 132 * b := by
    have hmul := Nat.mul_le_mul hi (Nat.sub_le (2 * q) i)
    omega
  have hb3 : 132 * b < b ^ 3 := by
    have hm := Nat.mul_le_mul h32 h32
    have hh := Nat.mul_le_mul_right b hm
    nlinarith
  rw [heq]
  exact lift _ _ (by omega) (lt_of_le_of_lt hsize hb3) hmem

end OMA.R_oeis_a393024_R1
