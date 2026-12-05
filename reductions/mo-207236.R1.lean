import OMAStatements.S_mo_207236

namespace OMA.R_mo_207236_R1

/-- The arithmetic-geometric mean direction: `b ^ 2 < a * c` forces `2 * b < c + a`. -/
def H1 : Prop := ∀ a b c : ℕ, b ^ 2 < a * c → 2 * b < c + a

/-- The product of two consecutive prime gaps stays below twice the middle prime
(a Legendre-type gap bound, open). -/
def H2 : Prop := ∀ n : ℕ,
    (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) *
      (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime (n + 1)) < 2 * Nat.nth Nat.Prime (n + 1)

lemma H1_true : H1 := by
  intro a b c h
  by_contra hc
  push_neg at hc
  have h2 : (c + a) ^ 2 ≥ 4 * (a * c) := by nlinarith [sq_nonneg ((c : ℤ) - a)]
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_207236.main := by
  intro h1 h2 n
  have hinf := Nat.infinite_setOf_prime
  have hmono := Nat.nth_strictMono hinf
  have hp : ∀ k, (Nat.nth Nat.Prime k).Prime := fun k => Nat.prime_nth_prime k
  have hab := hmono (Nat.lt_succ_self n)
  have hbc := hmono (Nat.lt_succ_self (n + 1))
  have hg := h2 n
  have hodd : ∀ k, 1 ≤ k → Nat.nth Nat.Prime k % 2 = 1 := by
    intro k hk
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime k := hmono (by omega)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    rcases (hp k).eq_two_or_odd with h | h
    · omega
    · exact h
  have hpar : (n = 0 ∧ Nat.nth Nat.Prime n = 2 ∧ Nat.nth Nat.Prime (n + 1) = 3 ∧
      Nat.nth Nat.Prime (n + 2) = 5) ∨
      (Nat.nth Nat.Prime n % 2 = 1 ∧ Nat.nth Nat.Prime (n + 1) % 2 = 1 ∧
        Nat.nth Nat.Prime (n + 2) % 2 = 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      left
      exact ⟨rfl, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five⟩
    · right
      exact ⟨hodd n h, hodd (n + 1) (by omega), hodd (n + 2) (by omega)⟩
  generalize Nat.nth Nat.Prime n = a at *
  generalize Nat.nth Nat.Prime (n + 1) = b at *
  generalize Nat.nth Nat.Prime (n + 2) = c at *
  constructor
  · intro h
    rcases hpar with ⟨_, rfl, rfl, rfl⟩ | ⟨ha, hb, hc⟩
    · norm_num
    · obtain ⟨d1, rfl⟩ : ∃ d1, b = a + d1 := ⟨b - a, by omega⟩
      obtain ⟨d2, rfl⟩ : ∃ d2, c = a + d1 + d2 := ⟨c - (a + d1), by omega⟩
      have e1 : a + d1 - a = d1 := by omega
      have e2 : a + d1 + d2 - (a + d1) = d2 := by omega
      rw [e1, e2] at hg
      have hd : d1 + 2 ≤ d2 := by omega
      nlinarith
  · exact h1 a b c

end OMA.R_mo_207236_R1
