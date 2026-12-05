import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H3.R1.H1: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.
-- Credit: @tugayabdulla

open Function

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1.H1]
  intro n hn hmem
  have hT : ∀ x, (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun x => rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 2203
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 2203 = 1177 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 2203) = 3364 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 2203 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 4251
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 4251 = 3406 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 4251) = 9967 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 4251 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 5275
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 5275 = 4226 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 5275) = 10787 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 5275 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 6299
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 6299 = 3364 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 6299) = 5551 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 6299 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 10395
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 10395 = 5551 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 10395) = 7738 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 10395 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 12443
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 12443 = 9967 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 12443) = 16528 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 12443 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 13467
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 13467 = 10787 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 13467) = 17348 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 13467 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 14491
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 14491 = 7738 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 14491) = 9925 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 14491 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
