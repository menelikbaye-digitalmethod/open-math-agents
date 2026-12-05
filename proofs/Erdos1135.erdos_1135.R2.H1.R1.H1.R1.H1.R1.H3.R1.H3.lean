import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H3.R1.H3: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.
-- Credit: @tugayabdulla

open Function

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H3_R1.H3]
  intro n hn hmem
  have hT : ∀ x, (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun x => rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 5787
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 5787 = 4636 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 5787) = 11197 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 5787 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 13979
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 13979 = 11197 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 13979) = 17758 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 13979 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
