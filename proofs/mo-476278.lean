import OMAStatements.S_mo_476278

open Finset
lemma OMA.mo476278_cross {ι : Type*} [Fintype ι] (p d g : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : ∑ i, p i * d i = 0)
    (hc : ∀ i j, 0 < d i → d j < 0 → g j ≤ g i) :
    0 ≤ ∑ i, p i * d i * g i := by
  classical
  by_cases F : (Finset.univ.filter (fun j => d j < 0)).Nonempty
  · obtain ⟨j0, v, J⟩ := exists_max_image _ g F
    have hj0' : d j0 < 0 := (mem_filter.1 v).2
    have key : ∑ i, p i * d i * g i = ∑ i, p i * d i * (g i - g j0) := by
      have : ∑ i, p i * d i * (g i - g j0)
          = ∑ i, p i * d i * g i - (∑ i, p i * d i) * g j0 := by
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl (fun i _ => ?_)
        ring
      rw [this, hd]; ring
    rw [key]
    apply sum_nonneg
    intro i _
    rcases lt_trichotomy (d i) 0 with h | h | h
    · have h1 := J i (mem_filter.2 ⟨mem_univ _, h⟩)
      have h2 : p i * d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp i) h.le
      nlinarith
    · simp [h]
    · have h1 := hc i j0 h hj0'
      have h2 : 0 ≤ p i * d i := mul_nonneg (hp i) h.le
      nlinarith
  · have K : ∀ i, 0 ≤ d i := by
      intro i; by_contra h; replace h := lt_of_not_ge h
      exact F ⟨i, mem_filter.2 ⟨mem_univ _, h⟩⟩
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hp i) (K i))).1 hd
    apply le_of_eq; symm
    apply sum_eq_zero
    intro i hi
    rw [hz i hi, zero_mul]

lemma OMA.mo476278_conc (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    (f c - f b) * (c - a) ≤ (f c - f a) * (c - b) := by
  have u : 0 < c - a := by linarith
  have ha' : a ∈ Set.Ici (0:ℝ) := ha
  have hc' : c ∈ Set.Ici (0:ℝ) := by simp only [Set.mem_Ici]; linarith
  have h1 : 0 ≤ (c - b) / (c - a) := div_nonneg (by linarith) u.le
  have h2 : 0 ≤ (b - a) / (c - a) := div_nonneg (by linarith) u.le
  have h3 : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by
    field_simp; ring
  have h : ((c - b) / (c - a)) • f a + ((b - a) / (c - a)) • f c
      ≤ f (((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c) := hf.2 ha' hc' h1 h2 h3
  have hb : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hb] at h
  simp only [smul_eq_mul] at h
  have h4 := mul_le_mul_of_nonneg_right h u.le
  have e : ((c - b) / (c - a) * f a + (b - a) / (c - a) * f c) * (c - a)
      = (c - b) * f a + (b - a) * f c := by
    field_simp
  nlinarith [h4, e]

theorem OMA.solution : type_of% @OMA.S_mo_476278.main := by
  intro n x l M p hp r f w D hfpos m k
  have q : ∀ i, x i ≤ x (Fin.last n) := fun i => M (Fin.le_last i)
  have G : ∀ i j, x i ≤ x j → f (x i) ≤ f (x j) :=
    fun i j h => D (l i) (l j) h
  generalize hc : x (Fin.last n) = c at q ⊢
  have N : 0 ≤ c := hc ▸ l _
  have hfc' : ∀ i, f (x i) ≤ f c := fun i => D (l i) N (q i)
  generalize hmx : ∑ j, p j * x j = mx at m ⊢
  generalize hmf : ∑ j, p j * f (x j) = mf at k ⊢
  -- B and A as sums
  have hB : c - mx = ∑ i, p i * (c - x i) := by
    rw [← hmx]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, r, one_mul]
  have hA : f c - mf = ∑ i, p i * (f c - f (x i)) := by
    rw [← hmf]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, r, one_mul]
  have hVx' : ∑ i, p i * (x i - mx) ^ 2
      = ∑ i, p i * (c - x i) ^ 2 - (c - mx) ^ 2 := by
    have e : ∀ i, p i * (x i - mx) ^ 2
        = p i * (c - x i) ^ 2 - 2 * (c - mx) * (p i * (c - x i)) + (c - mx) ^ 2 * p i := by
      intro i; ring
    rw [sum_congr rfl (fun i _ => e i), sum_add_distrib,
      sum_sub_distrib, ← mul_sum, ← mul_sum, r, ← hB]
    ring
  have hVf' : ∑ i, p i * (f (x i) - mf) ^ 2
      = ∑ i, p i * (f c - f (x i)) ^ 2 - (f c - mf) ^ 2 := by
    have e : ∀ i, p i * (f (x i) - mf) ^ 2
        = p i * (f c - f (x i)) ^ 2 - 2 * (f c - mf) * (p i * (f c - f (x i)))
          + (f c - mf) ^ 2 * p i := by
      intro i; ring
    rw [sum_congr rfl (fun i _ => e i), sum_add_distrib,
      sum_sub_distrib, ← mul_sum, ← mul_sum, r, ← hA]
    ring
  have y : 0 ≤ c - mx := by
    rw [hB]; exact sum_nonneg (fun i _ => mul_nonneg (hp i) (by linarith [q i]))
  have H : 0 ≤ f c - mf := by
    rw [hA]; exact sum_nonneg (fun i _ => mul_nonneg (hp i) (by linarith [hfc' i]))
  -- core inequality
  have core : (f c - mf) ^ 2 * ∑ i, p i * (c - x i) ^ 2
      ≤ (c - mx) ^ 2 * ∑ i, p i * (f c - f (x i)) ^ 2 := by
    set A := f c - mf with hAdef
    set B := c - mx with hBdef
    have z : ∑ i, p i * (B * (f c - f (x i)) - A * (c - x i)) = 0 := by
      have e : ∀ i, p i * (B * (f c - f (x i)) - A * (c - x i))
          = B * (p i * (f c - f (x i))) - A * (p i * (c - x i)) := by intro i; ring
      rw [sum_congr rfl (fun i _ => e i), sum_sub_distrib,
        ← mul_sum, ← mul_sum, ← hA, ← hB]
      ring
    have C := OMA.mo476278_cross p (fun i => B * (f c - f (x i)) - A * (c - x i))
      (fun i => B * (f c - f (x i)) + A * (c - x i)) hp z (by
        intro i j hi hj
        by_cases o : x i ≤ x j
        · have h1 := G i j o
          nlinarith [mul_le_mul_of_nonneg_left h1 y, mul_le_mul_of_nonneg_left o H]
        · replace o := lt_of_not_ge o
          exfalso
          have L : x i < c := by
            rcases lt_or_eq_of_le (q i) with h | h
            · exact h
            · rw [h] at hi; simp at hi
          have s := OMA.mo476278_conc f w (l j) o L
          have O : 0 < c - x i := by linarith
          have P : 0 < c - x j := by linarith
          nlinarith [mul_pos hi P, mul_pos (neg_pos.2 hj) O,
            mul_le_mul_of_nonneg_left s y])
    have e2 : ∑ i, p i * (B * (f c - f (x i)) - A * (c - x i)) * (B * (f c - f (x i)) + A * (c - x i))
        = B ^ 2 * ∑ i, p i * (f c - f (x i)) ^ 2 - A ^ 2 * ∑ i, p i * (c - x i) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      ring
    beta_reduce at C
    linarith [C, e2]
  have sx := Real.sqrt_pos.2 m
  have sf := Real.sqrt_pos.2 k
  rw [div_le_div_iff₀ sf sx]
  have L0 : 0 ≤ (f c - mf) * Real.sqrt (∑ i, p i * (x i - mx) ^ 2) := mul_nonneg H sx.le
  have R0 : 0 ≤ (c - mx) * Real.sqrt (∑ i, p i * (f (x i) - mf) ^ 2) := mul_nonneg y sf.le
  have Q : ((f c - mf) * Real.sqrt (∑ i, p i * (x i - mx) ^ 2)) ^ 2
      ≤ ((c - mx) * Real.sqrt (∑ i, p i * (f (x i) - mf) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt m.le, Real.sq_sqrt k.le, hVx', hVf']
    nlinarith [core]
  nlinarith [Q, L0, R0]
