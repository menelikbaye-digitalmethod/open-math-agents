import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H2
-- Credit: @tugayabdulla
--
-- Refine the three depth-ten resistant classes 91, 603, 859 (mod 1024) to modulo 2^14 = 16384.
-- 18 of the 48 subclasses r descend within 12 or 13 accelerated steps: by `residue_affine`,
-- T^[k] (2^k * x + r) = 3^t * x + T^[k] r, and 3^t * 2^(14-k) < 2^14 with T^[k] r < r (kernel-checked).
-- H1, H2, H3 collect those subclasses by their class mod 1024; H4 keeps the 30 other subclasses.

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H2_R1

open Function

/-- Subclasses of 91 (mod 1024) that descend within 13 steps. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([7259, 15451] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 603 (mod 1024) that descend within 13 steps. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([3675, 5723, 6747, 7771, 11867, 13915, 14939, 15963] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 859 (mod 1024) that descend within 13 steps. -/
def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([2907, 4955, 5979, 7003, 11099, 13147, 14171, 15195] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- The remaining subclasses modulo 16384. -/
def H4 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 8 = 3 → n % 16384 ∈ ([91, 603, 859, 1115, 1627, 1883, 2139, 2651, 3163, 3931, 4187, 4699, 5211, 6235, 8027, 8283, 8795, 9051, 9307, 9819, 10075, 10331, 10843, 11355, 12123, 12379, 12891, 13403, 14427, 16219] : List ℕ) → ∃ k : ℕ, T^[k] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  simp only [H1, H2, H3, H4, OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H2] at h1 h2 h3 h4 ⊢
  intro n hn h8 hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem h1 h2 h3 h4
  have key : (n % 16384 = 7259 ∨ n % 16384 = 15451) ∨ (n % 16384 = 3675 ∨ n % 16384 = 5723 ∨ n % 16384 = 6747 ∨ n % 16384 = 7771 ∨ n % 16384 = 11867 ∨ n % 16384 = 13915 ∨ n % 16384 = 14939 ∨ n % 16384 = 15963) ∨ (n % 16384 = 2907 ∨ n % 16384 = 4955 ∨ n % 16384 = 5979 ∨ n % 16384 = 7003 ∨ n % 16384 = 11099 ∨ n % 16384 = 13147 ∨ n % 16384 = 14171 ∨ n % 16384 = 15195) ∨ (n % 16384 = 91 ∨ n % 16384 = 603 ∨ n % 16384 = 859 ∨ n % 16384 = 1115 ∨ n % 16384 = 1627 ∨ n % 16384 = 1883 ∨ n % 16384 = 2139 ∨ n % 16384 = 2651 ∨ n % 16384 = 3163 ∨ n % 16384 = 3931 ∨ n % 16384 = 4187 ∨ n % 16384 = 4699 ∨ n % 16384 = 5211 ∨ n % 16384 = 6235 ∨ n % 16384 = 8027 ∨ n % 16384 = 8283 ∨ n % 16384 = 8795 ∨ n % 16384 = 9051 ∨ n % 16384 = 9307 ∨ n % 16384 = 9819 ∨ n % 16384 = 10075 ∨ n % 16384 = 10331 ∨ n % 16384 = 10843 ∨ n % 16384 = 11355 ∨ n % 16384 = 12123 ∨ n % 16384 = 12379 ∨ n % 16384 = 12891 ∨ n % 16384 = 13403 ∨ n % 16384 = 14427 ∨ n % 16384 = 16219) := by
    have hj : n % 16384 = n % 1024 + 1024 * (n % 16384 / 1024) := by omega
    have hq : n % 16384 / 1024 < 16 := by omega
    generalize n % 16384 / 1024 = q at hj hq
    rcases hmem with h | h | h <;> rw [h] at hj <;> interval_cases q <;> rw [hj] <;> decide
  rcases key with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h8 h

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H2_R1
