import OMAReductions.R_oeis_a373615_R1

-- Step oeis-a373615.R1.H1: hypothesis H1 of reduction oeis-a373615.R1
-- Credit: @Tarard
-- H1 := ∀ c q : ℕ, IsPractical c → q.Prime →     q ≤ (∑ d ∈ c.divisors, d) + 1 → IsPractical (c * q)  -- The remaining arithmetic covering problem: find a polygonal summand and -- a prime-factor chain satisfying explicit divisor-sum inequalities.

/-- Subset sums of a finite set of naturals in which every element is at most one more than
the sum of the smaller elements cover the whole interval `[0, ∑ D]`. -/
theorem OMA_a373615_interval (D : Finset ℕ) :
    (∀ x ∈ D, x ≤ 1 + ∑ y ∈ D.filter (fun y => y < x), y) →
    ∀ m : ℕ, m ≤ ∑ y ∈ D, y → ∃ s ⊆ D, ∑ y ∈ s, y = m := by
  refine Finset.induction_on_max D ?_ ?_
  · intro _ m hm
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [Finset.sum_empty] at hm ⊢
    omega
  · intro a s ha ih hcond m hm
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hcond_s : ∀ x ∈ s, x ≤ 1 + ∑ y ∈ s.filter (fun y => y < x), y := by
      intro x hx
      have h1 := hcond x (Finset.mem_insert_of_mem hx)
      have heq : (insert a s).filter (fun y => y < x) = s.filter (fun y => y < x) := by
        rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt (ha x hx)))]
      rw [heq] at h1
      exact h1
    have hcond_a : a ≤ 1 + ∑ y ∈ s, y := by
      have h1 := hcond a (Finset.mem_insert_self a s)
      have heq : (insert a s).filter (fun y => y < a) = s := by
        rw [Finset.filter_insert, if_neg (lt_irrefl a)]
        exact Finset.filter_true_of_mem ha
      rw [heq] at h1
      exact h1
    rw [Finset.sum_insert has] at hm
    by_cases hms : m ≤ ∑ y ∈ s, y
    · obtain ⟨t, hts, htm⟩ := ih hcond_s m hms
      exact ⟨t, Finset.Subset.trans hts (Finset.subset_insert a s), htm⟩
    · obtain ⟨t, hts, htm⟩ := ih hcond_s (m - a) (by omega)
      refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_⟩
      rw [Finset.sum_insert (fun h => has (hts h)), htm]
      omega

/-- A practical number represents every integer up to the sum of its divisors. -/
theorem OMA_a373615_extend {c : ℕ} (hc : OMA.S_oeis_a373615.IsPractical c) :
    ∀ m : ℕ, m ≤ ∑ d ∈ c.divisors, d → ∃ s ⊆ c.divisors, ∑ i ∈ s, i = m := by
  obtain ⟨_, hcm⟩ := hc
  apply OMA_a373615_interval c.divisors
  intro x hx
  have hxc : x ≤ c := Nat.divisor_le hx
  have hx1 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨s, hs, hsum⟩ := hcm (x - 1) (by omega)
  have hsub : s ⊆ c.divisors.filter (fun y => y < x) := by
    intro y hy
    rw [Finset.mem_filter]
    refine ⟨hs hy, ?_⟩
    have hle : y ≤ ∑ i ∈ s, i :=
      Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hy
    omega
  have h2 : ∑ i ∈ s, i ≤ ∑ i ∈ c.divisors.filter (fun y => y < x), i :=
    Finset.sum_le_sum_of_subset hsub
  omega

theorem OMA.solution : OMA.R_oeis_a373615_R1.H1 := by
  intro c q hc hq hqle
  have hext := OMA_a373615_extend hc
  obtain ⟨hc0, hcm⟩ := hc
  have hq0 : 0 < q := hq.pos
  have hcq : 0 < c * q := Nat.mul_pos hc0 hq0
  have hcq0 : c * q ≠ 0 := Nat.pos_iff_ne_zero.mp hcq
  show 0 < c * q ∧ ∀ m : ℕ, m ≤ c * q → ∃ s ⊆ (c * q).divisors, ∑ i ∈ s, i = m
  refine ⟨hcq, ?_⟩
  intro m hm
  have hb : m % q < q := Nat.mod_lt m hq0
  have ha : m / q ≤ c := by
    have h' : m ≤ q * c := by rw [Nat.mul_comm]; exact hm
    exact Nat.div_le_of_le_mul h'
  obtain ⟨sa, hsa, hsa_sum⟩ := hcm (m / q) ha
  obtain ⟨sb, hsb, hsb_sum⟩ := hext (m % q) (by omega)
  have hinj : Set.InjOn (fun e => e * q) (sa : Set ℕ) :=
    fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hq0 hxy
  have hdisj : Disjoint sb (sa.image (fun e => e * q)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_image] at hy2
    obtain ⟨e, he, hey⟩ := hy2
    have hle : y ≤ ∑ i ∈ sb, i :=
      Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hy1
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (hsa he)
    have hqe : 1 * q ≤ e * q := Nat.mul_le_mul he1 (le_refl q)
    omega
  have himg : ∑ i ∈ sa.image (fun e => e * q), i = m / q * q := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul, hsa_sum]
  refine ⟨sb ∪ sa.image (fun e => e * q), ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_union, Finset.mem_image] at hy
    rcases hy with hy | ⟨e, he, hey⟩
    · exact Nat.divisors_subset_of_dvd hcq0 (Nat.dvd_mul_right c q) (hsb hy)
    · have he' := hsa he
      rw [Nat.mem_divisors] at he'
      rw [← hey, Nat.mem_divisors]
      exact ⟨Nat.mul_dvd_mul he'.1 (dvd_refl q), hcq0⟩
  · rw [Finset.sum_union hdisj, himg, hsb_sum]
    have hdm := Nat.mod_add_div m q
    rw [Nat.mul_comm] at hdm
    exact hdm
