import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H3.R2 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H3
-- Credit: @wesleyfei1

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R2

open Function

section

variable (T : ℕ → ℕ)
variable (hstep : ∀ n : ℕ, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)

include hstep

private theorem odd_prefix (k n m : ℕ) (h : n + 1 = 2 ^ k * m) :
    T^[k] n + 1 = 3 ^ k * m := by
  induction k generalizing n m with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ] at h
    have heq : n + 1 = 2 * (2 ^ k * m) := by
      calc
        n + 1 = 2 ^ k * 2 * m := h
        _ = 2 * (2 ^ k * m) := by ac_rfl
    have hodd : n % 2 ≠ 0 := by omega
    have hT : T n + 1 = 2 ^ k * (3 * m) := by
      rw [hstep, if_neg hodd]
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
      omega
    rw [iterate_succ_apply, ih _ _ hT, pow_succ, Nat.mul_assoc]

private theorem even_prefix (t a : ℕ) :
    T^[t] (2 ^ t * a) = a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply, pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    simpa [hstep] using ih

private theorem two_run_value (k t n m a : ℕ) (hn : n + 1 = 2 ^ k * m)
    (ha : 3 ^ k * m - 1 = 2 ^ t * a) :
    T^[t + k] n = a := by
  have hv := odd_prefix T hstep k n m hn
  rw [iterate_add_apply, show T^[k] n = 2 ^ t * a by omega, even_prefix T hstep]

private theorem no_descent_during_odd_prefix (k n m : ℕ)
    (hn : n + 1 = 2 ^ k * m) {i : ℕ} (hi : i ≤ k) :
    n ≤ T^[i] n := by
  have hsplit : n + 1 = 2 ^ i * (2 ^ (k - i) * m) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hi, hn]
  have hval := odd_prefix T hstep i n (2 ^ (k - i) * m) hsplit
  have hp : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by decide) _
  have hm := Nat.mul_le_mul_right (2 ^ (k - i) * m) hp
  omega

end

private theorem bound_with_slack (k t n m : ℕ) (hn : n + 1 = 2 ^ k * m)
    (hm : 0 < m) (hnpos : 0 < n) (hcoeff : 2 * 3 ^ k ≤ 2 ^ (k + t)) :
    3 ^ k * m - 1 < 2 ^ t * n := by
  have hp : 0 < 3 ^ k * m := Nat.mul_pos (by positivity) hm
  have hmul := Nat.mul_le_mul_right m hcoeff
  rw [Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ t),
    Nat.mul_assoc, ← hn, Nat.mul_add, Nat.mul_one] at hmul
  have hpow : 2 ^ t ≤ 2 ^ t * n := Nat.le_mul_of_pos_right (2 ^ t) hnpos
  omega


/-- After fewer than ten initial odd steps, it suffices to study the odd
endpoint of the next even run, and only when it has stayed above the start. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n k t m a : ℕ,
    2048 < n → n % 8 = 7 →
    n % 1024 ∈ ([31, 63, 127, 159, 191, 223, 255, 319, 383, 415, 447, 479, 511, 543,
      639, 671, 703, 767, 799, 831, 895, 927, 959, 991, 1023] : List ℕ) →
    k < 10 → n + 1 = 2 ^ k * m → Odd m →
    3 ^ k * m - 1 = 2 ^ t * a → Odd a → t ≤ k → n ≤ a →
    ∃ j : ℕ, T^[j] a < n

/-- Ten or more initial odd steps force residue 1023. The same reduction
then applies with no further residue conditions. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n k t m a : ℕ,
    2048 < n → 10 ≤ k → n + 1 = 2 ^ k * m → Odd m →
    3 ^ k * m - 1 = 2 ^ t * a → Odd a → t ≤ k → n ≤ a →
    ∃ j : ℕ, T^[j] a < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro hshort hlong n hn h8 hmem
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  have hstep : ∀ x : ℕ, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun _ => rfl
  obtain ⟨k, m, hmOdd, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
  have hprefix := odd_prefix T hstep k n m hfactor
  have habove := no_descent_during_odd_prefix T hstep k n m hfactor (i := k) le_rfl
  have hy : 3 ^ k * m - 1 ≠ 0 := by omega
  obtain ⟨t, a, haOdd, ha⟩ := Nat.exists_eq_two_pow_mul_odd hy
  have hend := two_run_value T hstep k t n m a hfactor ha
  by_cases hlt : a < n
  · exact ⟨t + k, by rw [hend]; exact hlt⟩
  have hat : n ≤ a := by omega
  have htk : t ≤ k := by
    by_contra! hkt
    have hpow := Nat.pow_le_pow_left (by decide : 3 ≤ 2 * 2) k
    rw [mul_pow] at hpow
    have hcoeff : 2 * (3 : ℕ) ^ k ≤ 2 ^ (k + t) := by
      calc
        2 * 3 ^ k ≤ 2 * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_left 2 hpow
        _ = 2 ^ (k + (k + 1)) := by rw [pow_add, pow_succ]; ac_rfl
        _ ≤ 2 ^ (k + t) := pow_le_pow_right' (by decide) (by omega)
    have hmPos : 0 < m := by
      by_contra! hm
      have : m = 0 := by omega
      simp [this] at hfactor
    have hbound := bound_with_slack k t n m hfactor hmPos (by omega) hcoeff
    rw [ha] at hbound
    exact (not_le_of_gt hbound) (Nat.mul_le_mul_left (2 ^ t) hat)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, T^[j] a < n := by
    by_cases hk : k < 10
    · exact hshort n k t m a hn h8 hmem hk hfactor hmOdd ha haOdd htk hat
    · exact hlong n k t m a hn (by omega) hfactor hmOdd ha haOdd htk hat
  exact ⟨j + (t + k), by rw [iterate_add_apply, hend]; exact hj⟩

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R2
