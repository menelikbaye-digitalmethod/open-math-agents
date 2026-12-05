import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H1.R1 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H1
-- Credit: @tugayabdulla
--
-- Refine the depth-ten resistant classes 27, 283, 539, 795 (mod 1024) to modulo 2^14 = 16384.
-- 12 of the 64 subclasses r descend within 12 or 13 accelerated steps: by `residue_affine`,
-- T^[k] (2^k * x + r) = 3^t * x + T^[k] r, and 3^t * 2^(14-k) < 2^14 with T^[k] r < r (kernel-checked).
-- H1..H3 collect those subclasses by their class mod 1024; H4 keeps the 52 other subclasses.

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Function

/-- Subclasses of 27 (mod 1024) that descend within 13 steps. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([2075, 10267] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 283 (mod 1024) that descend within 13 steps. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([2331, 10523] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 539 (mod 1024) that descend within 13 steps. -/
def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([539, 1563, 2587, 6683, 8731, 9755, 10779, 14875] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- The remaining subclasses modulo 16384. -/
def H4 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 8 = 3 → n % 16384 ∈ ([27, 283, 795, 1051, 1307, 1819, 2843, 3099, 3355, 3611, 3867, 4123, 4379, 4635, 4891, 5147, 5403, 5659, 5915, 6171, 6427, 6939, 7195, 7451, 7707, 7963, 8219, 8475, 8987, 9243, 9499, 10011, 11035, 11291, 11547, 11803, 12059, 12315, 12571, 12827, 13083, 13339, 13595, 13851, 14107, 14363, 14619, 15131, 15387, 15643, 15899, 16155] : List ℕ) → ∃ k : ℕ, T^[k] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  simp only [H1, H2, H3, H4, OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H1] at h1 h2 h3 h4 ⊢
  intro n hn h8 hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem h1 h2 h3 h4
  have key : (n % 16384 = 2075 ∨ n % 16384 = 10267) ∨ (n % 16384 = 2331 ∨ n % 16384 = 10523) ∨ (n % 16384 = 539 ∨ n % 16384 = 1563 ∨ n % 16384 = 2587 ∨ n % 16384 = 6683 ∨ n % 16384 = 8731 ∨ n % 16384 = 9755 ∨ n % 16384 = 10779 ∨ n % 16384 = 14875) ∨ (n % 16384 = 27 ∨ n % 16384 = 283 ∨ n % 16384 = 795 ∨ n % 16384 = 1051 ∨ n % 16384 = 1307 ∨ n % 16384 = 1819 ∨ n % 16384 = 2843 ∨ n % 16384 = 3099 ∨ n % 16384 = 3355 ∨ n % 16384 = 3611 ∨ n % 16384 = 3867 ∨ n % 16384 = 4123 ∨ n % 16384 = 4379 ∨ n % 16384 = 4635 ∨ n % 16384 = 4891 ∨ n % 16384 = 5147 ∨ n % 16384 = 5403 ∨ n % 16384 = 5659 ∨ n % 16384 = 5915 ∨ n % 16384 = 6171 ∨ n % 16384 = 6427 ∨ n % 16384 = 6939 ∨ n % 16384 = 7195 ∨ n % 16384 = 7451 ∨ n % 16384 = 7707 ∨ n % 16384 = 7963 ∨ n % 16384 = 8219 ∨ n % 16384 = 8475 ∨ n % 16384 = 8987 ∨ n % 16384 = 9243 ∨ n % 16384 = 9499 ∨ n % 16384 = 10011 ∨ n % 16384 = 11035 ∨ n % 16384 = 11291 ∨ n % 16384 = 11547 ∨ n % 16384 = 11803 ∨ n % 16384 = 12059 ∨ n % 16384 = 12315 ∨ n % 16384 = 12571 ∨ n % 16384 = 12827 ∨ n % 16384 = 13083 ∨ n % 16384 = 13339 ∨ n % 16384 = 13595 ∨ n % 16384 = 13851 ∨ n % 16384 = 14107 ∨ n % 16384 = 14363 ∨ n % 16384 = 14619 ∨ n % 16384 = 15131 ∨ n % 16384 = 15387 ∨ n % 16384 = 15643 ∨ n % 16384 = 15899 ∨ n % 16384 = 16155) := by
    have hj : n % 16384 = n % 1024 + 1024 * (n % 16384 / 1024) := by omega
    have hq : n % 16384 / 1024 < 16 := by omega
    generalize n % 16384 / 1024 = q at hj hq
    rcases hmem with h | h | h | h <;> rw [h] at hj <;> interval_cases q <;> rw [hj] <;> decide
  rcases key with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h8 h

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1
