import OMAStatements.S_mse_2410720

/-!
# Reduction of mse-2410720 (even `n > 2` as `a + b` with `(a ^ 2 + b ^ 2) / 2` prime)

Writing `n = 2 * m`, `a = m + e` and `b = m - e` gives `(a ^ 2 + b ^ 2) / 2 = m ^ 2 + e ^ 2`, and
`0 < b` is `e < m`. So the statement is the integer core: every `m ≥ 2` has some `0 < e < m`
with `m ^ 2 + e ^ 2` prime. `main` proves this bridge; the core is split by range:

* `H1`: the core for `2 ≤ m ≤ 2000`. This is a finite computation (a prime `m ^ 2 + e ^ 2` below
  `8 * 10 ^ 6` for each `m`); the step proof checks it in the Lean kernel.
* `H2`: the core for every `m > 2000`. This is the open part: a prime of the form `m ^ 2 + e ^ 2`
  with `0 < e < m` for every large `m` is a question about primes in a thin set of Gaussian norms,
  and no proof is known.
-/

namespace OMA.R_mse_2410720_R1

/-- The integer core in the verified range `2 ≤ m ≤ 2000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 2000 → ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime

/-- The integer core for every `m > 2000`: the open tail. -/
def H2 : Prop :=
  ∀ m : ℕ, 2000 < m → ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_2410720.main := by
  intro h1 h2 n hn hev
  obtain ⟨m, rfl⟩ := hev
  obtain ⟨e, he0, hem, hp⟩ : ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime := by
    rcases Nat.lt_or_ge 2000 m with h | h
    · exact h2 m h
    · exact h1 m (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = e + k := ⟨m - e, by omega⟩
  have hsq : (e + k + e) ^ 2 + k ^ 2 = 2 * ((e + k) ^ 2 + e ^ 2) := by ring
  refine ⟨e + k + e, k, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hsq]; exact Dvd.intro _ rfl
  · rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
    exact hp

end OMA.R_mse_2410720_R1
