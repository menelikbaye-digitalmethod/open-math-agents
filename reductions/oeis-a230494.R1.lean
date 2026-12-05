import OMAStatements.S_oeis_a230494

-- Reduction oeis-a230494.R1 of A230494: Number of ways to write n = x^2 + y (x, y >= 0) with 2*y^2 - 1 prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a230494_R1

open OMA.S_oeis_a230494

open scoped ArithmeticFunction
open Classical

private theorem prime_of_mass_exceeds_exceptional (F : Finset ℕ)
    (hclass : ∀ y b k : ℕ, 1 < y → b.Prime → 3 ≤ k → 2*y^2-1 = b^k → y = 78)
    (hmass : (∑ y ∈ F with IsSquare (2*y^2-1) ∨ y = 78, Λ (2*y^2-1)) <
      ∑ y ∈ F, Λ (2*y^2-1)) :
    ∃ y ∈ F, (2*y^2-1).Prime := by
  by_contra! hnone
  apply hmass.not_ge
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro y hy
  split_ifs with hbad
  · exact le_rfl
  · apply le_of_eq
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro hpw
    obtain ⟨b, k, hb, hk, heq⟩ := (isPrimePow_nat_iff _).mp hpw
    have hy' : 1 < y := by
      by_contra! h
      interval_cases y <;> simp_all
    by_cases hk1 : k = 1
    · subst k
      simp only [pow_one] at heq
      exact hnone y hy (heq ▸ hb)
    by_cases hk2 : k = 2
    · subst k
      exact hbad (Or.inl ⟨b, by simpa [pow_two] using heq.symm⟩)
    exact hbad (Or.inr (hclass y b k hy' hb (by omega) heq.symm))

private theorem count_pos_of_solution {n x y : ℕ} (he : x ^ 2 + y = n)
    (hp : (2 * y ^ 2 - 1).Prime) : 0 < a n := by
  apply Finset.card_pos.mpr
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩⟩
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) x
    omega
  · omega
  · rwa [show n - x^2 = y by omega]

private theorem finish_from_positive
    (hsq : ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 69 → n ≠ 76 →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * y ^ 2 - 1).Prime)
    (htri : ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 15 →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧ (2 * y ^ 2 - 1).Prime) :
    (∀ n : ℕ, 1 < n → 0 < a n) ∧
      (∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 69 → n ≠ 76 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * y ^ 2 - 1).Prime) ∧
      (∀ n : ℕ, 1 < n → ∃ x y : ℕ, x * (x + 1) / 2 + y = n ∧ (2 * y ^ 2 - 1).Prime) ∧
      ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 15 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧ (2 * y ^ 2 - 1).Prime := by
  refine ⟨?_, hsq, ?_, htri⟩
  · intro n hn
    by_cases h2 : n = 2
    · subst n
      exact count_pos_of_solution (x := 0) (y := 2) rfl (by norm_num)
    by_cases h69 : n = 69
    · subst n
      exact count_pos_of_solution (x := 0) (y := 69) rfl (by norm_num)
    by_cases h76 : n = 76
    · subst n
      exact count_pos_of_solution (x := 0) (y := 76) rfl (by norm_num)
    obtain ⟨x, y, _, _, he, hp⟩ := hsq n hn h2 h69 h76
    exact count_pos_of_solution he hp
  · intro n hn
    by_cases h2 : n = 2
    · subst n
      exact ⟨0, 2, rfl, by norm_num⟩
    by_cases h15 : n = 15
    · subst n
      exact ⟨0, 15, rfl, by norm_num⟩
    obtain ⟨x, y, _, _, he, hp⟩ := htri n hn h2 h15
    exact ⟨x, y, he, hp⟩



private theorem pell_square_gap {y z : ℕ} (hy : 1 ≤ y) (hyz : y < z)
    (hY : IsSquare (2*y^2-1)) (hZ : IsSquare (2*z^2-1)) : 2*y < z := by
  obtain ⟨a,ha⟩ := hY
  obtain ⟨b,hb⟩ := hZ
  have hy2 : 0 < y^2 := by positivity
  have hz2 : 0 < z^2 := pow_pos (by omega) _
  have ha' : a*a + 1 = 2*y^2 := by omega
  have hb' : b*b + 1 = 2*z^2 := by omega
  have hya : y ≤ a := by
    by_contra! h
    have hh := Nat.mul_self_lt_mul_self h
    nlinarith only [hh, ha', hy2]
  have hzb : z ≤ b := by
    by_contra! h
    have hh := Nat.mul_self_lt_mul_self h
    nlinarith only [hh, hb', hz2]
  have hident : (b*y)^2 + y^2 = (a*z)^2 + z^2 := by
    linear_combination (y^2)*hb' - (z^2)*ha'
  have hlt : a*z < b*y := by
    by_contra! hh
    nlinarith only [Nat.mul_self_le_mul_self hh, Nat.mul_self_lt_mul_self hyz, hident]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hlt.le
  have hd0 : 1 ≤ d := by omega
  have hmult : 2*y*z ≤ b*y+a*z := by
    nlinarith only [Nat.mul_le_mul_right y hzb, Nat.mul_le_mul_right z hya]
  have hlow : b*y+a*z ≤ d*(b*y+a*z) := by
    simpa using Nat.mul_le_mul_right (b*y+a*z) hd0
  have hdiff : d*(b*y+a*z) + y^2 = z^2 := by
    rw [hd] at hident ⊢
    nlinarith only [hident]
  by_contra! hh
  nlinarith only [hmult, hlow, hdiff, Nat.mul_le_mul_right z hh, hy2]

private theorem pell_square_count (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun y => IsSquare (2*y^2-1))).card ≤ n.log2+1 := by
  classical
  let s := (Finset.Icc 1 n).filter (fun y => IsSquare (2*y^2-1))
  have hskip : ∀ y ∈ s, ∀ z ∈ s, y < z → y.log2 < z.log2 := by
    intro y hy z hz hyz
    obtain ⟨hy1,hy2⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz1,hz2⟩ := Finset.mem_filter.mp hz
    have hypos := (Finset.mem_Icc.mp hy1).1
    have hgap := pell_square_gap hypos hyz hy2 hz2
    have hcomp : (2*y).log2 ≤ z.log2 := (Nat.le_log2 (by omega)).mpr
      ((Nat.log2_self_le (show 2*y ≠ 0 by omega)).trans hgap.le)
    rw [Nat.log2_two_mul (by omega)] at hcomp
    omega
  have hsubset : s.image Nat.log2 ⊆ Finset.range (n.log2+1) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hy1,hyn⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans hyn))
  calc
    _ = (s.image Nat.log2).card := by
      symm
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      rcases lt_trichotomy x y with h|h|h
      · exact False.elim ((hskip x hx y hy h).ne he)
      · exact h
      · exact False.elim ((hskip y hy x hx h).ne he.symm)
    _ ≤ (Finset.range (n.log2+1)).card := Finset.card_le_card hsubset
    _ = _ := Finset.card_range _



private theorem exceptional_mass_le (F : Finset ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hall : ∀ y ∈ F, y ≤ n)
    (hcard : (F.filter (fun y => IsSquare (2*y^2-1) ∨ y = 78)).card ≤ n.log2+2) :
    (∑ y ∈ F with IsSquare (2*y^2-1) ∨ y = 78, Λ (2*y^2-1)) ≤
      ((n.log2+2 : ℕ) : ℝ) * Real.log (2*(n:ℝ)^2) := by
  let E := F.filter (fun y => IsSquare (2*y^2-1) ∨ y = 78)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (2*(n:ℝ)^2) := Real.log_nonneg (by nlinarith)
  change (∑ y ∈ E, Λ (2*y^2-1)) ≤ _
  calc
    _ ≤ ∑ _y ∈ E, Real.log (2*(n:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases hz : 2*y^2-1 = 0
      · simpa [hz] using hlog
      have hpos : 0 < ((2*y^2-1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hz
      have hyn := hall y (Finset.mem_filter.mp hy).1
      have hle : 2*y^2-1 ≤ 2*n^2 :=
        le_trans (Nat.sub_le _ _) (by gcongr)
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log hpos (by exact_mod_cast hle))
    _ = (E.card : ℝ) * Real.log (2*(n:ℝ)^2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog


private theorem witness_of_mass (shift : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hclass : ∀ y b k : ℕ, 1 < y → b.Prime → 3 ≤ k → 2*y^2-1 = b^k → y = 78)
    (hmass : ((n.log2+2 : ℕ) : ℝ) * Real.log (2*(n:ℝ)^2) <
      ∑ y ∈ Finset.Icc 1 n with (∃ x : ℕ, 0 < x ∧ shift x + y = n), Λ (2*y^2-1)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ shift x + y = n ∧ (2*y^2-1).Prime := by
  classical
  let F := (Finset.Icc 1 n).filter fun y => ∃ x : ℕ, 0 < x ∧ shift x + y = n
  let squares := (Finset.Icc 1 n).filter (fun y => IsSquare (2*y^2-1))
  have hsubset : (F.filter fun y => IsSquare (2*y^2-1) ∨ y = 78) ⊆ insert 78 squares := by
    intro y hy
    obtain ⟨hyF, hsq | rfl⟩ := Finset.mem_filter.mp hy
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyF).1, hsq⟩)
    · exact Finset.mem_insert_self _ _
  have hcard : (F.filter fun y => IsSquare (2*y^2-1) ∨ y = 78).card ≤ n.log2 + 2 := calc
    _ ≤ (insert 78 squares).card := Finset.card_le_card hsubset
    _ ≤ squares.card + 1 := Finset.card_insert_le _ _
    _ ≤ _ := by have := pell_square_count n; dsimp [squares]; omega
  have herror := exceptional_mass_le F n hn
    (fun y hy => (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2) hcard
  obtain ⟨y, hy, hp⟩ := prime_of_mass_exceeds_exceptional F hclass (herror.trans_lt hmass)
  obtain ⟨hyn, x, hx, heq⟩ := Finset.mem_filter.mp hy
  exact ⟨x, y, hx, (Finset.mem_Icc.mp hyn).1, heq, hp⟩

/-- The needed case of Bennett–Skinner, Proposition 8.1 (doi:10.4153/CJM-2004-002-2). -/
def H1 : Prop := ∀ y b k : ℕ, 1 < y → b.Prime → 3 ≤ k → 2*y^2-1 = b^k → y = 78

/-- Analytic lower bound for the square shifts, including all prime powers. -/
def H2 : Prop := ∀ n : ℕ, 10^9 < n → 
  ((n.log2+2 : ℕ) : ℝ) * Real.log (2*(n:ℝ)^2) <
  ∑ y ∈ Finset.Icc 1 n with (∃ x : ℕ, 0 < x ∧ x^2 + y = n), Λ (2*y^2-1)

/-- Analytic lower bound for the triangular shifts, including all prime powers. -/
def H3 : Prop := ∀ n : ℕ, 10^9 < n → 
  ((n.log2+2 : ℕ) : ℝ) * Real.log (2*(n:ℝ)^2) <
  ∑ y ∈ Finset.Icc 1 n with (∃ x : ℕ, 0 < x ∧ x*(x+1)/2 + y = n), Λ (2*y^2-1)

/-- Finite range of the two positive-witness assertions, matching the OEIS verification range. -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n ≤ 10^9 →
  (n ≠ 2 → n ≠ 69 → n ≠ 76 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2+y=n ∧ (2*y^2-1).Prime) ∧
  (n ≠ 2 → n ≠ 15 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x*(x+1)/2+y=n ∧ (2*y^2-1).Prime)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a230494.main := by
  intro hclass hs ht hfinite
  apply finish_from_positive
  · intro n hn h2 h69 h76
    by_cases h : n ≤ 10^9
    · exact (hfinite n hn h).1 h2 h69 h76
    · exact witness_of_mass (fun x => x^2) n (by omega) hclass (hs n (by omega))
  · intro n hn h2 h15
    by_cases h : n ≤ 10^9
    · exact (hfinite n hn h).2 h2 h15
    · exact witness_of_mass (fun x => x*(x+1)/2) n (by omega) hclass (ht n (by omega))

end OMA.R_oeis_a230494_R1
