import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.
-- Credit: @tugayabdulla

open Function

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1.H3]
  intro n hn hmem
  have hT : ∀ x, (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun x => rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 207
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 207 = 167 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 207) = 6728 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 207 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 1231
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 1231 = 658 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 1231) = 2845 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 1231 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 5327
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 5327 = 2845 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 5327) = 5032 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 5327 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 7375
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 7375 = 5908 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 7375) = 12469 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 7375 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 8399
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 8399 = 6728 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 8399) = 13289 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 8399 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 9423
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 9423 = 5032 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 9423) = 7219 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 9423 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 13519
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 13519 = 7219 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 13519) = 9406 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 13519 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 15567
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 15567 = 12469 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 15567) = 19030 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 15567 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 303
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 303 = 244 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 303) = 6805 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 303 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 1327
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 1327 = 1064 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 1327) = 7625 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 1327 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 2351
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 2351 = 1256 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 2351) = 3443 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 2351 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 6447
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 6447 = 3443 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 6447) = 5630 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 6447 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 8495
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 8495 = 6805 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 8495) = 13366 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 8495 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 9519
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 9519 = 7625 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 9519) = 14186 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 9519 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 10543
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 10543 = 5630 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 10543) = 7817 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 10543 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 14639
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 14639 = 7817 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 14639) = 10004 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 14639 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 463
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 463 = 248 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 463) = 2435 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 463 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 4559
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 4559 = 2435 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 4559) = 4622 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 4559 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 6607
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 6607 = 5293 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 6607) = 11854 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 6607 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 7631
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 7631 = 6113 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 7631) = 12674 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 7631 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 8655
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 8655 = 4622 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 8655) = 6809 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 8655 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 12751
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 12751 = 6809 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 12751) = 8996 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 12751 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 14799
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 14799 = 11854 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 14799) = 18415 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 14799 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 15823
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 15823 = 12674 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 15823) = 19235 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 15823 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 5615
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 5615 = 4498 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 5615) = 11059 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 5615 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 13807
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 13807 = 11059 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 13807) = 17620 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 13807 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 2607
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 2607 = 2089 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 2607) = 8650 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 2607 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 10799
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 10799 = 8650 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 10799) = 15211 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 10799 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 623
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 623 = 500 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 623) = 7061 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 623 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 1647
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 1647 = 880 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 1647) = 3067 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 1647 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 5743
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 5743 = 3067 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 5743) = 5254 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 5743 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 7791
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 7791 = 6241 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 7791) = 12802 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 7791 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 8815
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 8815 = 7061 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 8815) = 13622 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 8815 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 9839
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 9839 = 5254 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 9839) = 7441 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 9839 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 13935
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 13935 = 7441 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 13935) = 9628 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 13935 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 15983
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 15983 = 12802 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 15983) = 19363 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 15983 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 719
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 719 = 577 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 719) = 7138 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 719 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 8911
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 8911 = 7138 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 8911) = 13699 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 8911 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 5871
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 5871 = 4703 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 5871) = 11264 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 5871 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 14063
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 14063 = 11264 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 14063) = 17825 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 14063 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 879
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 879 = 470 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 879) = 2657 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 879 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 4975
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 4975 = 2657 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 4975) = 4844 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 4975 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 7023
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 7023 = 5626 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 7023) = 12187 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 7023 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 8047
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 8047 = 6446 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 8047) = 13007 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 8047 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 9071
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 9071 = 4844 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 9071) = 7031 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 9071 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 13167
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 13167 = 7031 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 13167) = 9218 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 13167 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 15215
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 15215 = 12187 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 15215) = 18748 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 15215 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 16239
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 16239 = 13007 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 16239) = 19568 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 16239 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 2031
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 2031 = 1085 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 2031) = 3272 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 2031 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 4079
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 4079 = 3268 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 4079) = 9829 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 4079 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 5103
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 5103 = 4088 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 5103) = 10649 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 5103 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 6127
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 6127 = 3272 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 6127) = 5459 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 6127 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 10223
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 10223 = 5459 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 10223) = 7646 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 10223 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 12271
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 12271 = 9829 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 12271) = 16390 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 12271 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 13295
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 13295 = 10649 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 13295) = 17210 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 13295 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 14319
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 14319 = 7646 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 14319) = 9833 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 14319 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
