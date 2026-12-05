import OMAReductions.R_Erdos287_erdos_287_R2

/-! Reduction of Erdos287.erdos_287.R2.H1 via Cunningham-chain primes `q` and `2q - 1`.
We bridge `(q, 2q - 1)` to `p = 2q - 1` (with `q % 6 = 1` forced for `q ≥ 4`) and split
large `N` into even (`N % 2 = 0`) and odd (`N % 2 = 1`) cases. -/

namespace OMA.R_Erdos287_erdos_287_R2_H1_R1

private theorem cunningham_mod_six {q : ℕ} (hq4 : 4 ≤ q) (hq : q.Prime)
    (hp : (2 * q - 1).Prime) : q % 6 = 1 := by
  have h2 : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hq with rfl | hodd
    · omega
    · exact hodd
  have h3not : q % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hd with h31 | h3q <;> omega
  have h3not2 : q % 3 ≠ 2 := by
    intro h2mod
    have hd : 3 ∣ 2 * q - 1 := by omega
    rcases (Nat.dvd_prime hp).mp hd with h31 | h3p <;> omega
  omega

private theorem cunningham_bridge {N q : ℕ} (hq4 : 4 ≤ q) (hq : q.Prime)
    (hp : (2 * q - 1).Prime) (hlo : N ≤ 2 * q - 1) (hhi : 2 * q - 1 ≤ 2 * N) :
    ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2 * N ∧ Nat.Prime ((p + 1) / 2) := by
  refine ⟨2 * q - 1, hp, hlo, hhi, ?_⟩
  have hdiv : (2 * q - 1 + 1) / 2 = q := by omega
  rwa [hdiv]

/-- Even-`N` branch: for all sufficiently large even `N`, there exists a prime `q ≡ 1 (mod 6)`
with `2q - 1` prime and `2q - 1 ∈ [N, 2N]`. -/
def H1 : Prop :=
  ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → N % 2 = 0 →
    ∃ q : ℕ, q.Prime ∧ (2 * q - 1).Prime ∧ q % 6 = 1 ∧ N ≤ 2 * q - 1 ∧ 2 * q - 1 ≤ 2 * N

/-- Odd-`N` branch: for all sufficiently large odd `N`, there exists a prime `q ≡ 1 (mod 6)`
with `2q - 1` prime and `2q - 1 ∈ [N, 2N]`. -/
def H2 : Prop :=
  ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → N % 2 = 1 →
    ∃ q : ℕ, q.Prime ∧ (2 * q - 1).Prime ∧ q % 6 = 1 ∧ N ≤ 2 * q - 1 ∧ 2 * q - 1 ≤ 2 * N

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R2.H1 := by
  rintro ⟨N₁, h1⟩ ⟨N₂, h2⟩
  refine ⟨max (max N₁ N₂) 10, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN10 : 10 ≤ N := le_trans (le_max_right _ _) hN
  rcases Nat.mod_two_eq_zero_or_one N with heven | hodd
  · obtain ⟨q, hq, hp, _, hlo, hhi⟩ := h1 N hN1 heven
    exact cunningham_bridge (by omega) hq hp hlo hhi
  · obtain ⟨q, hq, hp, _, hlo, hhi⟩ := h2 N hN2 hodd
    exact cunningham_bridge (by omega) hq hp hlo hhi

end OMA.R_Erdos287_erdos_287_R2_H1_R1
