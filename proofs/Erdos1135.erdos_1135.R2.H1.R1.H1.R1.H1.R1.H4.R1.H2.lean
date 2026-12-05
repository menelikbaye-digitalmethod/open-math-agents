import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H4.R1.H2: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.
-- Credit: @tugayabdulla

open Function

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1.H2]
  intro n hn hmem
  have hT : ∀ x, (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun x => rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 1787
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 1787 = 955 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 1787) = 3142 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 1787 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 3835
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 3835 = 3073 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 3835) = 9634 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 3835 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 4859
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 4859 = 3893 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 4859) = 10454 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 4859 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 5883
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 5883 = 3142 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 5883) = 5329 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 5883 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 9979
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 9979 = 5329 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 9979) = 7516 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 9979 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 12027
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 12027 = 9634 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 12027) = 16195 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 12027 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 13051
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 13051 = 10454 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 13051) = 17015 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 13051 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 14075
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 14075 = 7516 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 14075) = 9703 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 14075 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
