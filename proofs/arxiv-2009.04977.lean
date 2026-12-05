import OMAStatements.S_arxiv_2009_04977

open OMA.S_arxiv_2009_04977 Matrix Finset

namespace OMA.P_arxiv_2009_04977

/-- The kernel on natural number indices. -/
noncomputable def Kn (n a b : ℕ) : ℝ :=
  if a = b then tail n (b + 1) + (a : ℝ) / (n : ℝ)
  else if b < a then tail n (a + 1)
  else tail n (b + 1)

/-- The eigenvector on natural number indices, with m = n - i. -/
noncomputable def ψ (m c : ℕ) : ℝ :=
  if c < m then -1 / (m : ℝ) else if c = m then 1 else 0

lemma K_eq (n : ℕ) (a b : Fin n) : K n a b = Kn n a b := by
  unfold K Kn
  simp only [Fin.ext_iff, Fin.lt_def]

lemma Psi_eq (n i : ℕ) (hi : i ≤ n) (c : Fin n) : Ψ n i c = ψ (n - i) c := by
  unfold Ψ ψ
  rw [Nat.cast_sub hi]

lemma tail_nonneg (n j : ℕ) : 0 ≤ tail n j := by
  unfold tail
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro k _
  positivity

lemma tail_succ (n j : ℕ) (hj : j ≤ n) :
    tail n j = tail n (j + 1) + 1 / (n : ℝ) * (1 / (j : ℝ)) := by
  unfold tail
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hj, ← Finset.Icc_add_one_left_eq_Ioc]
  ring

lemma tail_top (n : ℕ) : tail n (n + 1) = 0 := by
  unfold tail
  rw [Finset.Icc_eq_empty (by omega)]
  simp

lemma row_low (n a m : ℕ) (h : m ≤ a) :
    ∑ b ∈ range m, Kn n a b = (m : ℝ) * tail n (a + 1) := by
  rw [Finset.sum_congr rfl (g := fun _ => tail n (a + 1))]
  · simp
  · intro b hb
    have hb' := Finset.mem_range.mp hb
    unfold Kn
    rw [if_neg (by omega), if_pos (by omega)]

lemma row_high (n a : ℕ) (hn : 1 ≤ n) (m : ℕ) (ham : a + 1 ≤ m) (hm : m ≤ n) :
    ∑ b ∈ range m, Kn n a b = (m : ℝ) * tail n (m + 1) + (m : ℝ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  induction m, ham using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, row_low n a a le_rfl]
    have h1 : Kn n a a = tail n (a + 1) + (a : ℝ) / (n : ℝ) := by
      unfold Kn; rw [if_pos rfl]
    rw [h1, tail_succ n (a + 1) hm]
    have : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
    ring
  | succ m ham ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : Kn n a m = tail n (m + 1) := by
      unfold Kn; rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, tail_succ n (m + 1) hm]
    have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
    ring

lemma psi_sum (n m : ℕ) (hmn : m < n) (f : ℕ → ℝ) :
    ∑ b ∈ range n, f b * ψ m b = (-1 / (m : ℝ)) * ∑ b ∈ range m, f b + f m := by
  have hsub : range (m + 1) ⊆ range n := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_range_succ, Finset.mul_sum]
  · congr 1
    · apply Finset.sum_congr rfl
      intro b hb
      have hb' := Finset.mem_range.mp hb
      unfold ψ
      rw [if_pos hb']
      ring
    · unfold ψ
      rw [if_neg (by omega), if_pos rfl]
      ring
  · intro b _ hb
    simp only [Finset.mem_range] at hb
    unfold ψ
    rw [if_neg (by omega), if_neg (by omega)]
    ring

lemma eig (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n - 1) :
    K n *ᵥ Ψ n i = (1 - (i : ℝ) / (n : ℝ)) • Ψ n i := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = n - i := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hcast : (1 - (i : ℝ) / (n : ℝ)) = (m : ℝ) / (n : ℝ) := by
    rw [hm, Nat.cast_sub (by omega)]
    field_simp
  funext a
  have hL : (K n *ᵥ Ψ n i) a = ∑ b ∈ range n, Kn n a b * ψ m b := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => Kn n a b * ψ m b) n]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro b _
    show K n a b * Ψ n i b = _
    rw [K_eq, Psi_eq n i (by omega), hm]
  rw [hL, psi_sum n m hmn, Pi.smul_apply, smul_eq_mul, Psi_eq n i (by omega), ← hm, hcast]
  have ha := a.isLt
  rcases lt_trichotomy (a : ℕ) m with h | h | h
  · rw [row_high n a hn m h (by omega)]
    have h1 : Kn n a m = tail n (m + 1) := by
      unfold Kn; rw [if_neg (by omega), if_neg (by omega)]
    rw [h1]
    unfold ψ
    rw [if_pos h]
    field_simp
    ring
  · rw [row_low n a m (by omega), h]
    have h1 : Kn n m m = tail n (m + 1) + (m : ℝ) / (n : ℝ) := by
      unfold Kn; rw [if_pos rfl]
    rw [h1]
    unfold ψ
    rw [if_neg (by omega), if_pos rfl]
    field_simp
    ring
  · rw [row_low n a m (by omega)]
    have h1 : Kn n a m = tail n (a + 1) := by
      unfold Kn; rw [if_neg (by omega), if_pos (by omega)]
    rw [h1]
    unfold ψ
    rw [if_neg (by omega), if_neg (by omega)]
    field_simp
    ring

lemma one_eig (n : ℕ) (hn : 1 ≤ n) :
    K n *ᵥ (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  funext a
  have hL : (K n *ᵥ (fun _ => (1 : ℝ))) a = ∑ b ∈ range n, Kn n a b := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => Kn n a b) n]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro b _
    show K n a b * 1 = _
    rw [K_eq, mul_one]
  rw [hL, row_high n a hn n a.isLt le_rfl, tail_top]
  field_simp
  ring

lemma K_symm (n : ℕ) : (K n)ᵀ = K n := by
  ext a b
  rw [Matrix.transpose_apply, K_eq, K_eq]
  unfold Kn
  rcases lt_trichotomy (a : ℕ) b with h | h | h
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]
  · rw [h]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

lemma orth (n : ℕ) (μ β : ℝ) (u v : Fin n → ℝ) (hv : K n *ᵥ v = μ • v)
    (hu : K n *ᵥ u = β • u) (hne : μ ≠ β) : u ⬝ᵥ v = 0 := by
  have h1 : u ⬝ᵥ (K n *ᵥ v) = μ * (u ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have h2 : u ⬝ᵥ (K n *ᵥ v) = β * (u ⬝ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, K_symm, hu, smul_dotProduct,
      smul_eq_mul]
  have h3 : (μ - β) * (u ⬝ᵥ v) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

end OMA.P_arxiv_2009_04977

open OMA.P_arxiv_2009_04977

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04977.main := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨?_, one_eig n hn, eig n hn, ?_⟩
  · intro a b
    unfold K
    split_ifs
    · exact add_nonneg (tail_nonneg _ _) (by positivity)
    · exact tail_nonneg _ _
    · exact tail_nonneg _ _
  · intro μ v hv0 hv
    by_contra hcon
    push Not at hcon
    apply hv0
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun c => if h : c < n then v ⟨c, h⟩ else 0 := ⟨_, rfl⟩
    have hwv : ∀ c : Fin n, v c = w c := by
      intro c
      rw [hw]
      simp
    -- the sum of the entries vanishes
    have hsum : ∑ c ∈ range n, w c = 0 := by
      have h := orth n μ 1 (fun _ => (1 : ℝ)) v hv (by rw [one_eig n hn, one_smul])
        (by have := hcon 0 (by omega); simpa using this)
      rw [← Fin.sum_univ_eq_sum_range w n]
      rw [← h]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro c _
      rw [hwv, one_mul]
    -- each later entry is the mean of the earlier ones
    have hmean : ∀ m, 1 ≤ m → m < n → w m = (1 / (m : ℝ)) * ∑ c ∈ range m, w c := by
      intro m hm1 hmn
      have hne : μ ≠ 1 - ((n - m : ℕ) : ℝ) / (n : ℝ) := hcon (n - m) (by omega)
      have h := orth n μ _ (Ψ n (n - m)) v hv (eig n hn (n - m) (by omega) (by omega)) hne
      have h2 : Ψ n (n - m) ⬝ᵥ v = ∑ c ∈ range n, w c * ψ m c := by
        rw [← Fin.sum_univ_eq_sum_range (fun c => w c * ψ m c) n]
        unfold dotProduct
        apply Finset.sum_congr rfl
        intro c _
        rw [hwv, Psi_eq n (n - m) (by omega), mul_comm]
        congr 2
        omega
      rw [h2, psi_sum n m hmn] at h
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      linear_combination h
    have hconst : ∀ c, c < n → w c = w 0 := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
        intro hc
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h]
        · rw [hmean c h hc, Finset.sum_congr rfl (g := fun _ => w 0)]
          · have hc0 : (c : ℝ) ≠ 0 := by positivity
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp
          · intro b hb
            have hb' := Finset.mem_range.mp hb
            exact ih b hb' (by omega)
    have hw0 : w 0 = 0 := by
      rw [Finset.sum_congr rfl (g := fun _ => w 0)
        (fun b hb => hconst b (Finset.mem_range.mp hb))] at hsum
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      rcases mul_eq_zero.mp hsum with h | h
      · exact absurd h hn0
      · exact h
    funext c
    rw [hwv, hconst c c.isLt, hw0]
    rfl
