import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H4.R1 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H4
-- Credit: @tugayabdulla
--
-- Refine the depth-ten resistant classes 251, 763, 1019 (mod 1024) to modulo 2^14 = 16384.
-- 18 of the 48 subclasses r descend within 12 or 13 accelerated steps: by `residue_affine`,
-- T^[k] (2^k * x + r) = 3^t * x + T^[k] r, and 3^t * 2^(14-k) < 2^14 with T^[k] r < r (kernel-checked).
-- H1..H3 collect those subclasses by their class mod 1024; H4 keeps the 30 other subclasses.

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1

open Function

/-- Subclasses of 251 (mod 1024) that descend within 13 steps. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([5371, 13563] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 763 (mod 1024) that descend within 13 steps. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([1787, 3835, 4859, 5883, 9979, 12027, 13051, 14075] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- Subclasses of 1019 (mod 1024) that descend within 13 steps. -/
def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([1019, 3067, 4091, 5115, 9211, 11259, 12283, 13307] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- The remaining subclasses modulo 16384. -/
def H4 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 8 = 3 → n % 16384 ∈ ([251, 763, 1275, 2043, 2299, 2811, 3323, 4347, 6139, 6395, 6907, 7163, 7419, 7931, 8187, 8443, 8955, 9467, 10235, 10491, 11003, 11515, 12539, 14331, 14587, 15099, 15355, 15611, 16123, 16379] : List ℕ) → ∃ k : ℕ, T^[k] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  simp only [H1, H2, H3, H4, OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H4] at h1 h2 h3 h4 ⊢
  intro n hn h8 hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem h1 h2 h3 h4
  have key : (n % 16384 = 5371 ∨ n % 16384 = 13563) ∨ (n % 16384 = 1787 ∨ n % 16384 = 3835 ∨ n % 16384 = 4859 ∨ n % 16384 = 5883 ∨ n % 16384 = 9979 ∨ n % 16384 = 12027 ∨ n % 16384 = 13051 ∨ n % 16384 = 14075) ∨ (n % 16384 = 1019 ∨ n % 16384 = 3067 ∨ n % 16384 = 4091 ∨ n % 16384 = 5115 ∨ n % 16384 = 9211 ∨ n % 16384 = 11259 ∨ n % 16384 = 12283 ∨ n % 16384 = 13307) ∨ (n % 16384 = 251 ∨ n % 16384 = 763 ∨ n % 16384 = 1275 ∨ n % 16384 = 2043 ∨ n % 16384 = 2299 ∨ n % 16384 = 2811 ∨ n % 16384 = 3323 ∨ n % 16384 = 4347 ∨ n % 16384 = 6139 ∨ n % 16384 = 6395 ∨ n % 16384 = 6907 ∨ n % 16384 = 7163 ∨ n % 16384 = 7419 ∨ n % 16384 = 7931 ∨ n % 16384 = 8187 ∨ n % 16384 = 8443 ∨ n % 16384 = 8955 ∨ n % 16384 = 9467 ∨ n % 16384 = 10235 ∨ n % 16384 = 10491 ∨ n % 16384 = 11003 ∨ n % 16384 = 11515 ∨ n % 16384 = 12539 ∨ n % 16384 = 14331 ∨ n % 16384 = 14587 ∨ n % 16384 = 15099 ∨ n % 16384 = 15355 ∨ n % 16384 = 15611 ∨ n % 16384 = 16123 ∨ n % 16384 = 16379) := by
    have hj : n % 16384 = n % 1024 + 1024 * (n % 16384 / 1024) := by omega
    have hq : n % 16384 / 1024 < 16 := by omega
    generalize n % 16384 / 1024 = q at hj hq
    rcases hmem with h | h | h <;> rw [h] at hj <;> interval_cases q <;> rw [hj] <;> decide
  rcases key with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h8 h

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1
