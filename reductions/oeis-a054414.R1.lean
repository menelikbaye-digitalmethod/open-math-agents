import OMAStatements.S_oeis_a054414

namespace OMA.R_oeis_a054414_R1
open OMA.S_oeis_a054414

/- The digit-position and periodicity arguments adapt the suffix lemmas in the
   merged reduction of OEIS A238936. The residue table here is for powers of two. -/
lemma digit_mem (i : ℕ) : ∀ x : ℕ, 3 ^ (i + 1) ≤ x → x / 3 ^ i % 3 = 0 → 0 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 3)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 3 ^ (i + 1) * 3 = 3 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

lemma digit_mod (x i : ℕ) (hi : i < 6) : x / 3 ^ i % 3 = x % 3 ^ 6 / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ 6 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3 ^ 6),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 2 ^ (6 + 486) % 3 ^ 6 = 2 ^ 6 % 3 ^ 6 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 6 ≤ a) : 2 ^ (a + 486) % 3 ^ 6 = 2 ^ a % 3 ^ 6 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 6 + c := ⟨a - 6, by omega⟩
  rw [show 6 + c + 486 = (6 + 486) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 6 ≤ a) : 2 ^ (a + 486 * q) % 3 ^ 6 = 2 ^ a % 3 ^ 6 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 486 * (q + 1) = (a + 486 * q) + 486 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 6 ≤ k) :
    2 ^ k % 3 ^ 6 = 2 ^ (486 + k % 486) % 3 ^ 6 := by
  rw [← pow_step k hk, show k + 486 = (486 + k % 486) + 486 * (k / 486) by omega,
    pow_iter _ _ (by omega)]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem initial : ∀ r : Fin 1024, 16 ≤ r.val → ∃ i : Fin 26,
    3^(i.val+1) ≤ 2^r.val ∧ 2^r.val / 3^i.val % 3 = 0 := by decide +kernel

/- Of the 486 possible suffixes indexed by the exponent, 64 avoid the target digit. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem classify : ∀ r : Fin 486,
    r.val ∈ ([22, 32, 40, 50, 64, 76, 82, 86, 98, 104, 148, 152, 184, 190, 194, 212, 242, 244, 248, 266, 280, 296, 352, 364, 388, 400, 404, 422, 442, 458, 472, 476] : List ℕ) ∨ r.val ∈ ([15, 45, 89, 101, 135, 143, 153, 155, 159, 177, 231, 243, 245, 251, 263, 267, 269, 299, 305, 315, 317, 323, 369, 393, 405, 407, 429, 431, 459, 461, 483, 485] : List ℕ) ∨
    ∃ i : Fin 6, 2^(486+r.val) % 729 / 3^i.val % 3 = 0 := by decide +kernel

/-- The surviving even exponent classes. -/
def H1 : Prop := ∀ k : ℕ, 1024 ≤ k → k % 486 ∈ ([22, 32, 40, 50, 64, 76, 82, 86, 98, 104, 148, 152, 184, 190, 194, 212, 242, 244, 248, 266, 280, 296, 352, 364, 388, 400, 404, 422, 442, 458, 472, 476] : List ℕ) → 0 ∈ Nat.digits 3 (2^k)

/-- The surviving odd exponent classes. -/
def H2 : Prop := ∀ k : ℕ, 1024 ≤ k → k % 486 ∈ ([15, 45, 89, 101, 135, 143, 153, 155, 159, 177, 231, 243, 245, 251, 263, 267, 269, 299, 305, 315, 317, 323, 369, 393, 405, 407, 429, 431, 459, 461, 483, 485] : List ℕ) → 0 ∈ Nat.digits 3 (2^k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054414.main := by
  intro h1 h2 k hk
  by_cases small : k < 1024
  · obtain ⟨i,hi,hd⟩ := initial ⟨k,small⟩ hk
    exact digit_mem i _ hi hd
  have bound : 729 ≤ 2^k := by
    calc
      729 ≤ 2^(16:ℕ) := by decide
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  rcases classify ⟨k%486,Nat.mod_lt _ (by decide)⟩ with even | odd | ⟨i,hit⟩
  · exact h1 k (by omega) even
  · exact h2 k (by omega) odd
  · have powBound : 3^(i.val+1) ≤ 3^6 :=
      Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
    have digit : 0 ∈ Nat.digits 3 (2^k) := by
      apply digit_mem i _ (powBound.trans bound)
      rw [digit_mod _ _ i.isLt, pow_mod_red _ (by omega)]
      exact hit
    exact digit

end OMA.R_oeis_a054414_R1
