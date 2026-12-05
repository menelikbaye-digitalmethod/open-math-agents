import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H3.R1 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H3
-- Credit: @tugayabdulla
--
-- Refine the depth-ten resistant classes 155, 411, 667 (mod 1024) to modulo 2^14 = 16384.
-- 18 of the 48 subclasses r descend within 12 or 13 accelerated steps: by `residue_affine`,
-- T^[k] (2^k * x + r) = 3^t * x + T^[k] r, and 3^t * 2^(14-k) < 2^14 with T^[k] r < r (kernel-checked).
-- H1..H3 collect those subclasses by their class mod 1024; H4 keeps the 30 other subclasses.

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1

open Function

/-- Subclasses of 155 (mod 1024) that descend within 13 steps. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([2203, 4251, 5275, 6299, 10395, 12443, 13467, 14491] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 411 (mod 1024) that descend within 13 steps. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([1435, 3483, 4507, 5531, 9627, 11675, 12699, 13723] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 667 (mod 1024) that descend within 13 steps. -/
def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([5787, 13979] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- The remaining subclasses modulo 16384. -/
def H4 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 8 = 3 → n % 16384 ∈ ([155, 411, 667, 1179, 1691, 2459, 2715, 3227, 3739, 4763, 6555, 6811, 7323, 7579, 7835, 8347, 8603, 8859, 9371, 9883, 10651, 10907, 11419, 11931, 12955, 14747, 15003, 15515, 15771, 16027] : List ℕ) → ∃ k : ℕ, T^[k] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  simp only [H1, H2, H3, H4, OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H3] at h1 h2 h3 h4 ⊢
  intro n hn h8 hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem h1 h2 h3 h4
  have key : (n % 16384 = 2203 ∨ n % 16384 = 4251 ∨ n % 16384 = 5275 ∨ n % 16384 = 6299 ∨ n % 16384 = 10395 ∨ n % 16384 = 12443 ∨ n % 16384 = 13467 ∨ n % 16384 = 14491) ∨ (n % 16384 = 1435 ∨ n % 16384 = 3483 ∨ n % 16384 = 4507 ∨ n % 16384 = 5531 ∨ n % 16384 = 9627 ∨ n % 16384 = 11675 ∨ n % 16384 = 12699 ∨ n % 16384 = 13723) ∨ (n % 16384 = 5787 ∨ n % 16384 = 13979) ∨ (n % 16384 = 155 ∨ n % 16384 = 411 ∨ n % 16384 = 667 ∨ n % 16384 = 1179 ∨ n % 16384 = 1691 ∨ n % 16384 = 2459 ∨ n % 16384 = 2715 ∨ n % 16384 = 3227 ∨ n % 16384 = 3739 ∨ n % 16384 = 4763 ∨ n % 16384 = 6555 ∨ n % 16384 = 6811 ∨ n % 16384 = 7323 ∨ n % 16384 = 7579 ∨ n % 16384 = 7835 ∨ n % 16384 = 8347 ∨ n % 16384 = 8603 ∨ n % 16384 = 8859 ∨ n % 16384 = 9371 ∨ n % 16384 = 9883 ∨ n % 16384 = 10651 ∨ n % 16384 = 10907 ∨ n % 16384 = 11419 ∨ n % 16384 = 11931 ∨ n % 16384 = 12955 ∨ n % 16384 = 14747 ∨ n % 16384 = 15003 ∨ n % 16384 = 15515 ∨ n % 16384 = 15771 ∨ n % 16384 = 16027) := by
    have hj : n % 16384 = n % 1024 + 1024 * (n % 16384 / 1024) := by omega
    have hq : n % 16384 / 1024 < 16 := by omega
    generalize n % 16384 / 1024 = q at hj hq
    rcases hmem with h | h | h <;> rw [h] at hj <;> interval_cases q <;> rw [hj] <;> decide
  rcases key with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h8 h

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1
