import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1

-- Reduction opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H2

/-!
# Syracuse odd-to-odd stopping-time reduction for classes `111, 239 (mod 1024)`

Reduces `opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H2` (Collatz descent for surviving mod-`2^18`
subprogressions in the odd classes `111` and `239 (mod 1024)`) to finite stopping time under the
compressed Syracuse odd-to-odd map `S(m) = (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2`:

* `H1`: For every odd integer `n > 1`, finite Syracuse stopping time (`∃ r, S^[r] n < n`) implies
  finite Collatz stopping time (`∃ k, f^[k] n < n`).
* `H2`: Finite Syracuse stopping time for the two surviving mod-`2^18` odd bitmasks.
-/

namespace OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Function OMA.S_opg_strange_series

/-- Syracuse-to-Collatz stopping-time bridge: for every odd `n > 1`, if some iterate of the
Syracuse map `S m = (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2` drops strictly below `n`, then
some iterate of the Collatz map `f` drops strictly below `n`. -/
def H1 : Prop :=
  ∀ (S : ℕ → ℕ), (∀ m, S m = (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2) →
    ∀ n : ℕ, 1 < n → n % 2 = 1 → (∃ r : ℕ, S^[r] n < n) → ∃ k : ℕ, f^[k] n < n

/-- Finite Syracuse stopping time for the surviving mod-`2^18` subprogressions in classes `111`
and `239 (mod 1024)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    ((n % 1024 = 111 ∧ (0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591 : ℕ).testBit ((n % 262144) / 1024) = true) ∨
      (n % 1024 = 239 ∧ (0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef : ℕ).testBit ((n % 262144) / 1024) = true)) →
    let S : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
    ∃ r : ℕ, S^[r] n < n

theorem main : H1 → H2 →
    OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hsyr hrem n hn hclass
  have hodd : n % 2 = 1 := by
    rcases hclass with ⟨h111, _⟩ | ⟨h239, _⟩ <;> omega
  let S : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
  exact hsyr S (fun _ => rfl) n hn hodd (hrem n hn hclass)

end OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1
