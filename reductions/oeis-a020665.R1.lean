import OMAStatements.S_oeis_a020665

-- Reduction oeis-a020665.R1 of A020665: a(n) is the (conjectured) maximal exponent k such that n^k does not contain a digit zero in its decimal expansion.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
For a base `n > 1` we must show that only finitely many powers `n ^ k` are zeroless.
`main` proves this outright for four infinite residue families of bases, where a fixed
decimal position of `n ^ k` is forced to be `0` for every large `k`:

* `n ≡ 0 (mod 10)`: the last digit of `n ^ k` is `0` for every `k ≥ 1`.
* `n ≡ 1 (mod 100)`: `n ^ k ≡ 01 (mod 100)`, so the tens digit is `0` for every `k ≥ 1`.
* `n ≡ 225 (mod 400)`: `n ^ k ≡ 0625 (mod 10^4)` for every `k ≥ 2`
  (the thousands digit is `0`; family noted by Chai Wah Wu in the OEIS entry).
* `n ≡ 9376 (mod 25000)`: `n ^ k ≡ 09376 (mod 10^5)` for every `k ≥ 2`
  (the ten-thousands digit is `0`; family noted by Chai Wah Wu in the OEIS entry).

The rest is split by the residue of `n` modulo `10` into three hypotheses:
`n` prime to `10` (H1), `n` even and prime to `5` (H2), `n` an odd multiple of `5` (H3).
-/

namespace OMA.R_oeis_a020665_R1

/-- Bases prime to `10`, outside `1 (mod 100)`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 5 ≠ 0 → n % 100 ≠ 1 →
    {k : ℕ | ∀ d ∈ Nat.digits 10 (n ^ k), d ≠ 0}.Finite

/-- Even bases prime to `5`, outside `9376 (mod 25000)`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 0 → n % 5 ≠ 0 → n % 25000 ≠ 9376 →
    {k : ℕ | ∀ d ∈ Nat.digits 10 (n ^ k), d ≠ 0}.Finite

/-- Odd multiples of `5`, outside `225 (mod 400)`. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 5 = 0 → n % 400 ≠ 225 →
    {k : ℕ | ∀ d ∈ Nat.digits 10 (n ^ k), d ≠ 0}.Finite

lemma digit_succ (N x : ℕ) (h : 0 < N) (hx : x ∈ Nat.digits 10 (N / 10)) :
    x ∈ Nat.digits 10 N := by
  rw [Nat.digits_def' (by norm_num) h]
  exact List.mem_cons_of_mem _ hx

lemma digit_zero (N : ℕ) (h : 0 < N) (h0 : N % 10 = 0) : 0 ∈ Nat.digits 10 N := by
  rw [Nat.digits_def' (by norm_num) h, h0]
  simp

lemma fin_of (n K : ℕ) (h : ∀ k, K ≤ k → 0 ∈ Nat.digits 10 (n ^ k)) :
    {k : ℕ | ∀ d ∈ Nat.digits 10 (n ^ k), d ≠ 0}.Finite := by
  apply (Set.finite_lt_nat K).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk ⊢
  by_contra hlt
  exact hk 0 (h k (by omega)) rfl

/-- If `n ^ 2 ≡ r` and `r n ≡ r (mod M)` then `n ^ (j + 2) ≡ r (mod M)` for all `j`. -/
lemma pow_stable (n M r : ℕ) (h2 : n ^ 2 % M = r) (hr : r * n % M = r) :
    ∀ j, n ^ (j + 2) % M = r := by
  intro j
  induction j with
  | zero => simpa using h2
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ, ← Nat.mod_mul_mod, ih, hr]

lemma sq225 (n : ℕ) (h : n % 400 = 225) : n ^ 2 % 10000 = 625 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 400 * q + 225 := ⟨n / 400, by omega⟩
  have e : (400 * q + 225) ^ 2 = 10000 * (16 * q ^ 2 + 18 * q + 5) + 625 := by ring
  rw [e]
  generalize 16 * q ^ 2 + 18 * q + 5 = X
  omega

lemma sq9376 (n : ℕ) (h : n % 25000 = 9376) : n ^ 2 % 100000 = 9376 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 25000 * q + 9376 := ⟨n / 25000, by omega⟩
  have e : (25000 * q + 9376) ^ 2 = 100000 * (6250 * q ^ 2 + 4688 * q + 879) + 9376 := by ring
  rw [e]
  generalize 6250 * q ^ 2 + 4688 * q + 879 = X
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a020665.main := by
  intro h1 h2 h3 n hn
  show {k : ℕ | ∀ d ∈ Nat.digits 10 (n ^ k), d ≠ 0}.Finite
  by_cases ha : n % 10 = 0
  · apply fin_of n 1
    intro k hk
    have hpos : 0 < n ^ k := pow_pos (by omega) k
    have hdvd : 10 ∣ n ^ k := dvd_pow (Nat.dvd_of_mod_eq_zero ha) (by omega)
    generalize n ^ k = N at hpos hdvd
    exact digit_zero N hpos (by omega)
  by_cases hb : n % 100 = 1
  · apply fin_of n 1
    intro k hk
    have hm : n ^ k % 100 = 1 := by
      rw [Nat.pow_mod, hb, one_pow]; norm_num
    have hge : n ≤ n ^ k := Nat.le_self_pow (by omega) n
    have h101 : 101 ≤ n := by omega
    generalize n ^ k = N at hm hge
    apply digit_succ N 0 (by omega)
    exact digit_zero _ (by omega) (by omega)
  by_cases hc : n % 400 = 225
  · apply fin_of n 2
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hm := pow_stable n 10000 625 (sq225 n hc) (by omega) j
    have e0 : 225 ≤ n := by omega
    have e1 : 50625 ≤ n ^ 2 := by nlinarith
    have e2 : n ^ 2 ≤ n ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    generalize n ^ 2 = A at e1 e2
    generalize n ^ (j + 2) = N at hm e2
    apply digit_succ N 0 (by omega)
    apply digit_succ (N / 10) 0 (by omega)
    apply digit_succ (N / 10 / 10) 0 (by omega)
    exact digit_zero _ (by omega) (by omega)
  by_cases hd : n % 25000 = 9376
  · apply fin_of n 2
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hm := pow_stable n 100000 9376 (sq9376 n hd) (by omega) j
    have e0 : 9376 ≤ n := by omega
    have e1 : 100000 ≤ n ^ 2 := by nlinarith
    have e2 : n ^ 2 ≤ n ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    generalize n ^ 2 = A at e1 e2
    generalize n ^ (j + 2) = N at hm e2
    apply digit_succ N 0 (by omega)
    apply digit_succ (N / 10) 0 (by omega)
    apply digit_succ (N / 10 / 10) 0 (by omega)
    apply digit_succ (N / 10 / 10 / 10) 0 (by omega)
    exact digit_zero _ (by omega) (by omega)
  by_cases h2' : n % 2 = 0
  · have h5 : n % 5 ≠ 0 := by omega
    exact h2 n hn h2' h5 hd
  · by_cases h5 : n % 5 = 0
    · exact h3 n hn (by omega) h5 hc
    · exact h1 n hn (by omega) h5 hb

end OMA.R_oeis_a020665_R1
