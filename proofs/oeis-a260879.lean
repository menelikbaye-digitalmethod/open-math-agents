import OMAStatements.S_oeis_a260879
import Mathlib
/-!
# Growth of the coefficients of an asymptotic expansion

Sequences with a_n asymptotic to the sum of e_j (n - j)! form an algebra on which a -> e is a
derivation; this gives the factorial expansion of A229741 and of its coefficients e_j.  The
passage to powers of 1/n uses Stirling numbers of the second kind, and the growth
follows from the ordered Bell numbers, whose asymptotics come from a renewal argument.
-/
open Finset Filter Topology

namespace FacDiv

/-! ### factorial estimates -/

lemma fac_prod (n m i : ℕ) (hm : m ≤ i) (hi : i + m ≤ n) : i.factorial * (n - i).factorial ≤ m.factorial * (n - m).factorial := by
  have key : ∀ i, m ≤ i → 2 * i ≤ n → i.factorial * (n - i).factorial ≤ m.factorial * (n - m).factorial := by
    intro i hm
    induction i, hm using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ i hi ih =>
      intro h
      refine le_trans ?_ (ih (by omega))
      obtain ⟨d, hd⟩ : ∃ d, n - i = d + 1 := ⟨n - i - 1, by omega⟩
      rw [show n - (i + 1) = d by omega, hd, Nat.factorial_succ, Nat.factorial_succ]
      have : i + 1 ≤ d + 1 := by omega
      calc (i + 1) * i.factorial * d.factorial = i.factorial * ((i + 1) * d.factorial) := by ring
        _ ≤ i.factorial * ((d + 1) * d.factorial) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
  by_cases h : 2 * i ≤ n
  · exact key i hm h
  · have := key (n - i) (by omega) (by omega)
    rw [show n - (n - i) = i by omega] at this
    rw [mul_comm]; exact this

noncomputable def DD (J : ℕ) : ℝ := 2 * J.factorial + (J + 1).factorial

lemma mid (J n : ℕ) (h : 2 * J ≤ n) : ∑ i ∈ Ico J (n - J + 1), (i.factorial : ℝ) * (n - i).factorial ≤ DD J * (n - J).factorial := by
  have hb : ∀ i ∈ Ico J (n - J + 1), (i.factorial : ℝ) * (n - i).factorial ≤ (if i = J then (J.factorial : ℝ) * (n - J).factorial else 0) + (if i = n - J then (J.factorial : ℝ) * (n - J).factorial else 0) + (if J + 1 ≤ i ∧ i + (J + 1) ≤ n then ((J + 1).factorial : ℝ) * (n - J - 1).factorial else 0) := by
    intro i hi
    rw [mem_Ico] at hi
    have p1 : (0:ℝ) ≤ (J.factorial : ℝ) * (n - J).factorial := by positivity
    by_cases h1 : i = J
    · subst h1
      rw [if_pos rfl]
      have a1 : (0:ℝ) ≤ (if i = n - i then (i.factorial : ℝ) * (n - i).factorial else 0) := by split_ifs <;> positivity
      have a2 : (0:ℝ) ≤ (if i + 1 ≤ i ∧ i + (i + 1) ≤ n then ((i + 1).factorial : ℝ) * (n - i - 1).factorial else 0) := by split_ifs <;> positivity
      linarith
    by_cases h2 : i = n - J
    · rw [if_neg h1, if_pos h2, zero_add, h2, show n - (n - J) = J by omega]
      have a2 : (0:ℝ) ≤ (if J + 1 ≤ n - J ∧ n - J + (J + 1) ≤ n then ((J + 1).factorial : ℝ) * (n - J - 1).factorial else 0) := by split_ifs <;> positivity
      rw [mul_comm]; linarith
    · rw [if_neg h1, if_neg h2, if_pos ⟨by omega, by omega⟩, zero_add, zero_add]
      have := fac_prod n (J + 1) i (by omega) (by omega)
      rw [show n - (J + 1) = n - J - 1 by omega] at this
      exact_mod_cast this
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have s1 : ∑ i ∈ Ico J (n - J + 1), (if i = J then (J.factorial : ℝ) * (n - J).factorial else 0) ≤ (J.factorial : ℝ) * (n - J).factorial := by
    rw [sum_ite_eq']; split_ifs
    · exact le_rfl
    · positivity
  have s2 : ∑ i ∈ Ico J (n - J + 1), (if i = n - J then (J.factorial : ℝ) * (n - J).factorial else 0) ≤ (J.factorial : ℝ) * (n - J).factorial := by
    rw [sum_ite_eq']; split_ifs
    · exact le_rfl
    · positivity
  have s3 : ∑ i ∈ Ico J (n - J + 1), (if J + 1 ≤ i ∧ i + (J + 1) ≤ n then ((J + 1).factorial : ℝ) * (n - J - 1).factorial else 0) ≤ ((J + 1).factorial : ℝ) * (n - J).factorial := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases h0 : n - J = 0
    · have : (Ico J (n - J + 1)).filter (fun i => J + 1 ≤ i ∧ i + (J + 1) ≤ n) = ∅ := by
        rw [filter_eq_empty_iff]; intro i hi; rw [mem_Ico] at hi; omega
      rw [this]; simp; positivity
    have hc : (((Ico J (n - J + 1)).filter (fun i => J + 1 ≤ i ∧ i + (J + 1) ≤ n)).card : ℝ) ≤ (n - J : ℕ) := by
      have : (Ico J (n - J + 1)).filter (fun i => J + 1 ≤ i ∧ i + (J + 1) ≤ n) ⊆ Ico (J + 1) (n - J) := by
        intro i hi; rw [mem_filter, mem_Ico] at hi; rw [mem_Ico]; omega
      have := card_le_card this
      rw [Nat.card_Ico] at this
      exact_mod_cast (by omega : ((Ico J (n - J + 1)).filter (fun i => J + 1 ≤ i ∧ i + (J + 1) ≤ n)).card ≤ n - J)
    have hf : ((n - J).factorial : ℝ) = (n - J : ℕ) * (n - J - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred h0).symm
    rw [hf]
    have : (0:ℝ) ≤ ((J + 1).factorial : ℝ) * (n - J - 1).factorial := by positivity
    nlinarith
  unfold DD
  linarith

lemma fac_mono {a b : ℕ} (h : a ≤ b) : (a.factorial : ℝ) ≤ b.factorial := by exact_mod_cast Nat.factorial_le h

/-! ### factorially divergent sequences -/

/-- a n is asymptotic to the sum of α j (n - j)!. -/
def FD (a α : ℕ → ℝ) : Prop := ∀ J : ℕ, ∃ C : ℝ, ∀ n, J ≤ n → |a n - ∑ j ∈ range J, α j * (n - j).factorial| ≤ C * (n - J).factorial

def OF (a : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |a n| ≤ C * n.factorial

lemma ev (J N0 : ℕ) (x : ℕ → ℝ) (h : ∃ C : ℝ, ∀ n, N0 ≤ n → J ≤ n → |x n| ≤ C * (n - J).factorial) : ∃ C : ℝ, ∀ n, J ≤ n → |x n| ≤ C * (n - J).factorial := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C| + ∑ i ∈ range N0, |x i|, fun n hn => ?_⟩
  have hf : (1:ℝ) ≤ (n - J).factorial := by exact_mod_cast Nat.factorial_pos _
  have hs : 0 ≤ ∑ i ∈ range N0, |x i| := sum_nonneg fun _ _ => abs_nonneg _
  by_cases h : N0 ≤ n
  · have h1 := hC n h hn
    have h2 := le_abs_self C
    nlinarith
  · have : |x n| ≤ ∑ i ∈ range N0, |x i| := single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_range.2 (not_le.1 h))
    have h2 := abs_nonneg C
    nlinarith

lemma FD.of {a α : ℕ → ℝ} (h : FD a α) : OF a := by
  obtain ⟨C, hC⟩ := h 0
  refine ⟨|C|, abs_nonneg _, fun n => ?_⟩
  have := hC n (Nat.zero_le _)
  simp only [range_zero, sum_empty, sub_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

noncomputable def cv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), a i * b (n - i)

lemma split (a b : ℕ → ℝ) (ha : OF a) (hb : OF b) (J : ℕ) : ∃ C : ℝ, ∀ n, 2 * J ≤ n → |cv a b n - ∑ i ∈ range J, a i * b (n - i) - ∑ i ∈ range J, b i * a (n - i)| ≤ C * (n - J).factorial := by
  obtain ⟨Ca, hCa0, hCa⟩ := ha
  obtain ⟨Cb, hCb0, hCb⟩ := hb
  refine ⟨Ca * Cb * DD J, fun n hn => ?_⟩
  have e : cv a b n = ∑ i ∈ range J, a i * b (n - i) + ∑ i ∈ Ico J (n - J + 1), a i * b (n - i) + ∑ i ∈ range J, b i * a (n - i) := by
    unfold cv
    have r1 : range (n + 1) = range J ∪ (Ico J (n - J + 1) ∪ Ico (n - J + 1) (n + 1)) := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [r1, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_range, mem_union, mem_Ico] at h1 h2; omega),
      sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega), ← add_assoc]
    congr 1
    refine sum_nbij' (fun i => n - i) (fun i => n - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
    · intro i hi; rw [mem_range] at hi; rw [mem_Ico]; omega
    · intro i hi; rw [mem_Ico] at hi; omega
    · intro i hi; rw [mem_range] at hi; omega
    · intro i hi; rw [mem_Ico] at hi
      rw [show n - (n - i) = i by omega, mul_comm]
  have e2 : cv a b n - ∑ i ∈ range J, a i * b (n - i) - ∑ i ∈ range J, b i * a (n - i) = ∑ i ∈ Ico J (n - J + 1), a i * b (n - i) := by rw [e]; ring
  rw [e2]
  calc _ ≤ ∑ i ∈ Ico J (n - J + 1), |a i * b (n - i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ico J (n - J + 1), Ca * Cb * ((i.factorial : ℝ) * (n - i).factorial) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        calc _ ≤ (Ca * i.factorial) * (Cb * (n - i).factorial) := mul_le_mul (hCa i) (hCb _) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = Ca * Cb * ∑ i ∈ Ico J (n - J + 1), ((i.factorial : ℝ) * (n - i).factorial) := by rw [mul_sum]
    _ ≤ Ca * Cb * (DD J * (n - J).factorial) := mul_le_mul_of_nonneg_left (mid J n hn) (by positivity)
    _ = _ := by ring

/-- Triangular rearrangement. -/
lemma tri (x y z : ℕ → ℝ) (J : ℕ) : ∑ k ∈ range J, x k * ∑ i ∈ range J, y i * z (k + i)
    = ∑ s ∈ range J, cv x y s * z s + ∑ p ∈ (range J ×ˢ range J).filter (fun p => J ≤ p.1 + p.2), x p.1 * y p.2 * z (p.1 + p.2) := by
  have e1 : ∑ k ∈ range J, x k * ∑ i ∈ range J, y i * z (k + i) = ∑ p ∈ range J ×ˢ range J, x p.1 * y p.2 * z (p.1 + p.2) := by
    rw [sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1, ← sum_filter_not_add_sum_filter (range J ×ˢ range J) (fun p : ℕ × ℕ => J ≤ p.1 + p.2)]
  congr 1
  unfold cv
  simp_rw [sum_mul]
  rw [sum_sigma']
  symm
  refine sum_nbij' (fun q => (q.2, q.1 - q.2)) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, k⟩ h
    simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢; omega
  · rintro ⟨k, i⟩ h
    simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢; omega
  · rintro ⟨s, k⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · rintro ⟨k, i⟩ h; simp
  · rintro ⟨s, k⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only
    rw [show k + (s - k) = s by omega]

lemma tail_bd (x y z : ℕ → ℝ) (J : ℕ) (B : ℝ) (hB : ∀ s, J ≤ s → s < 2 * J → |z s| ≤ B) :
    |∑ p ∈ (range J ×ˢ range J).filter (fun p => J ≤ p.1 + p.2), x p.1 * y p.2 * z (p.1 + p.2)| ≤ (∑ p ∈ (range J ×ˢ range J), |x p.1 * y p.2|) * B := by
  by_cases hJ : J = 0
  · subst hJ; simp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB J le_rfl (by omega))
  calc _ ≤ ∑ p ∈ (range J ×ˢ range J).filter (fun p => J ≤ p.1 + p.2), |x p.1 * y p.2 * z (p.1 + p.2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (range J ×ˢ range J).filter (fun p => J ≤ p.1 + p.2), |x p.1 * y p.2| * B := by
        refine sum_le_sum fun p hp => ?_
        simp only [mem_filter, mem_product, mem_range] at hp
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB _ hp.2 (by omega)) (abs_nonneg _)
    _ ≤ ∑ p ∈ (range J ×ˢ range J), |x p.1 * y p.2| * B := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by rw [sum_mul]

/-- Product of one factor by the tail of another, expanded. -/
lemma half_prod (a b β : ℕ → ℝ) (hb : FD b β) (J : ℕ) : ∃ C : ℝ, ∀ n, 2 * J ≤ n → |∑ i ∈ range J, a i * b (n - i) - ∑ s ∈ range J, cv a β s * (n - s).factorial| ≤ C * (n - J).factorial := by
  obtain ⟨C, hC⟩ := hb J
  refine ⟨(∑ i ∈ range J, |a i|) * |C| + (∑ p ∈ (range J ×ˢ range J), |a p.1 * β p.2|), fun n hn => ?_⟩
  have ht := tri a β (fun s => ((n - s).factorial : ℝ)) J
  have hb1 := tail_bd a β (fun s => ((n - s).factorial : ℝ)) J ((n - J).factorial : ℝ) (fun s h1 h2 => by
    rw [abs_of_nonneg (by positivity)]; exact fac_mono (by omega))
  set R := ∑ p ∈ (range J ×ˢ range J).filter (fun p => J ≤ p.1 + p.2), a p.1 * β p.2 * ((n - (p.1 + p.2)).factorial : ℝ) with hR
  have h1 : |∑ i ∈ range J, a i * b (n - i) - ∑ i ∈ range J, a i * ∑ j ∈ range J, β j * ((n - (i + j)).factorial : ℝ)| ≤ (∑ i ∈ range J, |a i|) * |C| * (n - J).factorial := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ i ∈ range J, |a i * b (n - i) - a i * ∑ j ∈ range J, β j * ((n - (i + j)).factorial : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range J, |a i| * (|C| * (n - J).factorial) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := hC (n - i) (by omega)
          simp_rw [Nat.sub_sub] at this
          refine this.trans ?_
          calc C * ((n - (i + J)).factorial : ℝ) ≤ |C| * ((n - (i + J)).factorial : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left (fac_mono (by omega)) (abs_nonneg _)
      _ = _ := by rw [← sum_mul]; ring
  rw [ht] at h1
  have e : ∑ i ∈ range J, a i * b (n - i) - ∑ s ∈ range J, cv a β s * (n - s).factorial = (∑ i ∈ range J, a i * b (n - i) - (∑ s ∈ range J, cv a β s * ((n - s).factorial : ℝ) + R)) + R := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ (∑ i ∈ range J, |a i|) * |C| * (n - J).factorial + (∑ p ∈ (range J ×ˢ range J), |a p.1 * β p.2|) * ((n - J).factorial : ℝ) := add_le_add h1 hb1
    _ = _ := by ring

theorem FD.mul {a b α β : ℕ → ℝ} (ha : FD a α) (hb : FD b β) : FD (cv a b) (fun n => cv a β n + cv b α n) := by
  intro J
  refine ev J (2 * J) _ ?_
  obtain ⟨C1, h1⟩ := split a b ha.of hb.of J
  obtain ⟨C2, h2⟩ := half_prod a b β hb J
  obtain ⟨C3, h3⟩ := half_prod b a α ha J
  refine ⟨C1 + C2 + C3, fun n hn _ => ?_⟩
  have e : cv a b n - ∑ j ∈ range J, (cv a β j + cv b α j) * (n - j).factorial
      = (cv a b n - ∑ i ∈ range J, a i * b (n - i) - ∑ i ∈ range J, b i * a (n - i)) + (∑ i ∈ range J, a i * b (n - i) - ∑ s ∈ range J, cv a β s * (n - s).factorial) + (∑ i ∈ range J, b i * a (n - i) - ∑ s ∈ range J, cv b α s * (n - s).factorial) := by
    simp_rw [add_mul]; rw [sum_add_distrib]; ring
  rw [e]
  have a1 := abs_add_le ((cv a b n - ∑ i ∈ range J, a i * b (n - i) - ∑ i ∈ range J, b i * a (n - i)) + (∑ i ∈ range J, a i * b (n - i) - ∑ s ∈ range J, cv a β s * (n - s).factorial)) (∑ i ∈ range J, b i * a (n - i) - ∑ s ∈ range J, cv b α s * (n - s).factorial)
  have a2 := abs_add_le (cv a b n - ∑ i ∈ range J, a i * b (n - i) - ∑ i ∈ range J, b i * a (n - i)) (∑ i ∈ range J, a i * b (n - i) - ∑ s ∈ range J, cv a β s * (n - s).factorial)
  have := h1 n hn
  have := h2 n hn
  have := h3 n hn
  linarith

/-- Solving a linear equation in the calculus. -/
theorem solve (G H ρ u : ℕ → ℝ) (hGH : ∀ s, cv H G s = if s = 0 then 1 else 0) (hu : OF u)
    (hr : ∀ J : ℕ, ∃ C : ℝ, ∀ n, 2 * J ≤ n → |∑ i ∈ range J, G i * u (n - i) - ∑ l ∈ range J, ρ l * (n - l).factorial| ≤ C * (n - J).factorial) :
    FD u (cv H ρ) := by
  intro J
  rcases Nat.eq_zero_or_pos J with h0 | hJ
  · subst h0
    obtain ⟨C, _, hC⟩ := hu
    exact ⟨C, fun n _ => by simpa using hC n⟩
  refine ev J (3 * J) _ ?_
  obtain ⟨C, hC⟩ := hr J
  obtain ⟨Cu, hCu0, hCu⟩ := hu
  refine ⟨(∑ k ∈ range J, |H k|) * |C| + (∑ p ∈ (range J ×ˢ range J), |H p.1 * G p.2|) * Cu + (∑ p ∈ (range J ×ˢ range J), |H p.1 * ρ p.2|), fun n hn _ => ?_⟩
  have t1 := tri H G (fun s => u (n - s)) J
  have t2 := tri H ρ (fun s => ((n - s).factorial : ℝ)) J
  have b1 := tail_bd H G (fun s => u (n - s)) J (Cu * (n - J).factorial) (fun s h1 h2 => (hCu _).trans (mul_le_mul_of_nonneg_left (fac_mono (by omega)) hCu0))
  have b2 := tail_bd H ρ (fun s => ((n - s).factorial : ℝ)) J ((n - J).factorial : ℝ) (fun s h1 h2 => by
    rw [abs_of_nonneg (by positivity)]; exact fac_mono (by omega))
  have hmain : ∑ s ∈ range J, cv H G s * u (n - s) = u n := by
    rw [sum_eq_single 0]
    · rw [hGH, if_pos rfl, one_mul, Nat.sub_zero]
    · intro s _ hs; rw [hGH, if_neg hs, zero_mul]
    · intro h; exact absurd (mem_range.2 hJ) h
  have h1 : |∑ k ∈ range J, H k * ∑ i ∈ range J, G i * u (n - (k + i)) - ∑ k ∈ range J, H k * ∑ l ∈ range J, ρ l * ((n - (k + l)).factorial : ℝ)| ≤ (∑ k ∈ range J, |H k|) * |C| * (n - J).factorial := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range J, |H k * ∑ i ∈ range J, G i * u (n - (k + i)) - H k * ∑ l ∈ range J, ρ l * ((n - (k + l)).factorial : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range J, |H k| * (|C| * (n - J).factorial) := by
          refine sum_le_sum fun k hk => ?_
          rw [mem_range] at hk
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := hC (n - k) (by omega)
          simp_rw [Nat.sub_sub] at this
          refine this.trans ?_
          calc C * ((n - (k + J)).factorial : ℝ) ≤ |C| * ((n - (k + J)).factorial : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left (fac_mono (by omega)) (abs_nonneg _)
      _ = _ := by rw [← sum_mul]; ring
  rw [t1, t2, hmain] at h1
  set R1 := ∑ p ∈ (range J ×ˢ range J).filter (fun p => J ≤ p.1 + p.2), H p.1 * G p.2 * u (n - (p.1 + p.2))
  set R2 := ∑ p ∈ (range J ×ˢ range J).filter (fun p => J ≤ p.1 + p.2), H p.1 * ρ p.2 * ((n - (p.1 + p.2)).factorial : ℝ)
  set W := ∑ s ∈ range J, cv H ρ s * ((n - s).factorial : ℝ)
  have e : u n - W = (u n + R1 - (W + R2)) - R1 + R2 := by ring
  rw [e]
  have a1 := abs_add_le ((u n + R1 - (W + R2)) - R1) R2
  have a2 := abs_sub (u n + R1 - (W + R2)) R1
  calc _ ≤ (∑ k ∈ range J, |H k|) * |C| * (n - J).factorial + (∑ p ∈ (range J ×ˢ range J), |H p.1 * G p.2|) * (Cu * (n - J).factorial) + (∑ p ∈ (range J ×ˢ range J), |H p.1 * ρ p.2|) * ((n - J).factorial : ℝ) := by linarith
    _ = _ := by ring

/-- Reciprocals are O(n!). -/
lemma inv_OF (G H : ℕ → ℝ) (hG0 : G 0 = 1) (hG : OF G) (hGH : ∀ s, cv H G s = if s = 0 then 1 else 0) : OF H := by
  obtain ⟨C, hC0, hC⟩ := hG
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 8 * C + 2 ≤ N := exists_nat_ge _
  set M : ℝ := ∑ i ∈ range N, |H i| + 2 * C + |H 0| + 1 with hM
  have hs0 : 0 ≤ ∑ i ∈ range N, |H i| := sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : 0 ≤ M := by rw [hM]; have := abs_nonneg (H 0); linarith
  refine ⟨M, hM0, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos _
    by_cases hn : n < N
    · have : |H n| ≤ ∑ i ∈ range N, |H i| := single_le_sum (f := fun i => |H i|) (fun _ _ => abs_nonneg _) (mem_range.2 hn)
      have := abs_nonneg (H 0)
      nlinarith
    · push Not at hn
      have hNr : (8 * C + 2 : ℝ) ≤ n := hN.trans (by exact_mod_cast hn)
      have hn2 : 2 ≤ n := by
        have : (2:ℝ) ≤ n := by linarith
        exact_mod_cast this
      have h := hGH n
      rw [if_neg (by omega)] at h
      unfold cv at h
      rw [sum_range_succ, Nat.sub_self, hG0, mul_one, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
      have e : H n = -(H 0 * G (n - 0) + ∑ i ∈ Ico (0 + 1) n, H i * G (n - i)) := by linarith
      rw [e, abs_neg]
      refine (abs_add_le _ _).trans ?_
      have b1 : |H 0 * G (n - 0)| ≤ |H 0| * (C * n.factorial) := by
        rw [abs_mul, Nat.sub_zero]; exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)
      have hH0 : H 0 = 1 := by
        have := hGH 0
        unfold cv at this
        simpa [hG0] using this
      have b2 : |∑ i ∈ Ico (0 + 1) n, H i * G (n - i)| ≤ M * C * (4 * (n - 1).factorial) := by
        have hm := mid 1 n (by omega)
        rw [show n - 1 + 1 = n by omega] at hm
        calc _ ≤ ∑ i ∈ Ico (0 + 1) n, |H i * G (n - i)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Ico (0 + 1) n, M * C * ((i.factorial : ℝ) * (n - i).factorial) := by
              refine sum_le_sum fun i hi => ?_
              rw [mem_Ico] at hi
              rw [abs_mul]
              calc _ ≤ (M * i.factorial) * (C * (n - i).factorial) := mul_le_mul (ih i hi.2) (hC _) (abs_nonneg _) (by positivity)
                _ = _ := by ring
          _ = M * C * ∑ i ∈ Ico 1 n, ((i.factorial : ℝ) * (n - i).factorial) := by rw [← mul_sum]
          _ ≤ M * C * (DD 1 * (n - 1).factorial) := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = _ := by unfold DD; norm_num [Nat.factorial]
      have hfac : (n.factorial : ℝ) = n * (n - 1).factorial := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
      have hp : (0:ℝ) < (n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
      rw [hH0, abs_one, one_mul] at b1
      have hM2 : 2 * C ≤ M := by rw [hM]; have := abs_nonneg (H 0); linarith
      have b3 : M * C * (4 * (n - 1).factorial) ≤ M / 2 * n.factorial := by
        rw [hfac]
        have : 0 ≤ M * ((n - 1).factorial : ℝ) := by positivity
        nlinarith
      have b4 : C * n.factorial ≤ M / 2 * n.factorial := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [hH0, one_mul]
      linarith

theorem inv_FD (G H γ : ℕ → ℝ) (hG0 : G 0 = 1) (hG : FD G γ) (hGH : ∀ s, cv H G s = if s = 0 then 1 else 0) : FD H (cv H (fun l => -(cv H γ l))) := by
  have hH : OF H := inv_OF G H hG0 hG.of hGH
  refine solve G H _ H hGH hH fun J => ?_
  rcases Nat.eq_zero_or_pos J with h0 | hJ
  · subst h0; exact ⟨0, fun n _ => by simp⟩
  obtain ⟨C1, h1⟩ := split H G hH hG.of J
  obtain ⟨C2, h2⟩ := half_prod H G γ hG J
  refine ⟨C1 + C2, fun n hn => ?_⟩
  have h3 := h1 n hn
  have h4 := h2 n hn
  rw [hGH, if_neg (by omega)] at h3
  have e : ∑ i ∈ range J, G i * H (n - i) - ∑ l ∈ range J, -(cv H γ l) * (n - l).factorial = -((0 - ∑ i ∈ range J, H i * G (n - i) - ∑ i ∈ range J, G i * H (n - i)) + (∑ i ∈ range J, H i * G (n - i) - ∑ s ∈ range J, cv H γ s * (n - s).factorial)) := by
    simp_rw [neg_mul]; rw [sum_neg_distrib]; ring
  rw [e, abs_neg]
  have := abs_add_le (0 - ∑ i ∈ range J, H i * G (n - i) - ∑ i ∈ range J, G i * H (n - i)) (∑ i ∈ range J, H i * G (n - i) - ∑ s ∈ range J, cv H γ s * (n - s).factorial)
  linarith

/-! ### ordered Bell numbers -/

def TT (k m : ℕ) : ℕ := m.factorial * Nat.stirlingSecond k m
def Fu (k : ℕ) : ℕ := ∑ m ∈ range (k + 1), TT k m

lemma TT_succ (k m : ℕ) : TT (k + 1) (m + 1) = (m + 1) * (TT k (m + 1) + TT k m) := by
  unfold TT; rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]; ring
lemma TT_zero (k : ℕ) : TT (k + 1) 0 = 0 := by unfold TT; simp
lemma TT_lt {k m : ℕ} (h : k < m) : TT k m = 0 := by unfold TT; rw [Nat.stirlingSecond_eq_zero_of_lt h, mul_zero]

lemma pas (k : ℕ) (t : ℕ → ℕ) : ∑ i ∈ range (k + 2), Nat.choose (k + 1) i * t i = ∑ i ∈ range (k + 1), Nat.choose k i * t i + ∑ i ∈ range (k + 1), Nat.choose k i * t (i + 1) := by
  rw [sum_range_succ' _ (k + 1)]
  simp_rw [Nat.choose_succ_succ, add_mul]
  rw [sum_add_distrib, sum_range_succ (fun i => Nat.choose k (i + 1) * t (i + 1)) k, Nat.choose_succ_self, sum_range_succ' (fun i => Nat.choose k i * t i) k]
  simp; ring

lemma VV (k : ℕ) : ∀ m, ∑ i ∈ range (k + 1), Nat.choose k i * TT i m = TT k (m + 1) + TT k m := by
  induction k with
  | zero =>
    intro m
    rw [zero_add, sum_range_one, TT_lt (Nat.succ_pos m)]; simp
  | succ k ih =>
    intro m
    rw [pas, ih]
    cases m with
    | zero =>
      have : ∑ i ∈ range (k + 1), Nat.choose k i * TT (i + 1) 0 = 0 := sum_eq_zero fun i _ => by rw [TT_zero, mul_zero]
      rw [this, TT_succ, TT_zero]; ring
    | succ m =>
      have : ∑ i ∈ range (k + 1), Nat.choose k i * TT (i + 1) (m + 1) = (m + 1) * (∑ i ∈ range (k + 1), Nat.choose k i * TT i (m + 1) + ∑ i ∈ range (k + 1), Nat.choose k i * TT i m) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [TT_succ]; ring
      rw [this, ih, ih, TT_succ, TT_succ]; ring

lemma sum_TT (i N : ℕ) (h : i ≤ N) : ∑ m ∈ range (N + 1), TT i m = Fu i := by
  unfold Fu
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm => TT_lt (by rw [mem_range] at hm; omega)

lemma shift_TT (k : ℕ) : ∑ m ∈ range (k + 1), TT k (m + 1) + TT k 0 = Fu k := by
  rw [← sum_TT k (k + 1) (by omega), sum_range_succ' _ (k + 1)]

lemma Fu_rec (k : ℕ) (hk : 1 ≤ k) : Fu k = ∑ i ∈ range k, Nat.choose k i * Fu i := by
  have h : ∑ m ∈ range (k + 1), ∑ i ∈ range (k + 1), Nat.choose k i * TT i m = ∑ m ∈ range (k + 1), (TT k (m + 1) + TT k m) := sum_congr rfl fun m _ => VV k m
  rw [sum_comm, sum_add_distrib] at h
  simp_rw [← mul_sum] at h
  rw [sum_congr rfl fun i hi => by rw [sum_TT i k (by rw [mem_range] at hi; omega)], sum_range_succ, Nat.choose_self, one_mul] at h
  have h1 := shift_TT k
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [TT_zero, add_zero] at h1
  rw [h1] at h
  have : ∑ m ∈ range (j + 1 + 1), TT (j + 1) m = Fu (j + 1) := rfl
  rw [this] at h
  omega

lemma Fu_two (k : ℕ) : 2 * ∑ m ∈ range (k + 1), (m + 1) * TT k m = Fu (k + 1) + Fu k := by
  have h : Fu (k + 1) = ∑ m ∈ range (k + 1), TT (k + 1) (m + 1) := by
    unfold Fu; rw [sum_range_succ', TT_zero, add_zero]
  simp_rw [TT_succ, mul_add] at h
  rw [sum_add_distrib] at h
  have h2 : ∑ m ∈ range (k + 1), (m + 1) * TT k (m + 1) = ∑ m ∈ range (k + 1), m * TT k m := by
    have h3 := sum_range_succ' (fun m => m * TT k m) (k + 1)
    rw [sum_range_succ, TT_lt (Nat.lt_succ_self k)] at h3
    simp at h3
    omega
  have h4 : ∑ m ∈ range (k + 1), (m + 1) * TT k m = ∑ m ∈ range (k + 1), m * TT k m + Fu k := by
    unfold Fu; rw [← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
  omega

lemma Fu_low (k : ℕ) : ∑ m ∈ range (k + 1), m.factorial * Nat.stirlingSecond (k + 1) (m + 1) ≤ 2 * Fu k := by
  have : ∀ m, m.factorial * Nat.stirlingSecond (k + 1) (m + 1) = TT k (m + 1) + TT k m := by
    intro m; unfold TT; rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]; ring
  simp_rw [this]
  rw [sum_add_distrib]
  have h1 := shift_TT k
  have h2 : ∑ m ∈ range (k + 1), TT k m = Fu k := rfl
  omega

/-! ### a renewal argument -/

noncomputable abbrev L : ℝ := Real.log 2

lemma L_pos : 0 < L := Real.log_pos (by norm_num)
lemma L_lt : L < 0.7 := by have := Real.log_two_lt_d9; unfold L; linarith
lemma exp_L : Real.exp L = 2 := Real.exp_log (by norm_num)

noncomputable def pp (j : ℕ) : ℝ := L ^ j / j.factorial
noncomputable def q (n : ℕ) : ℝ := 2 - ∑ j ∈ range (n + 1), pp j
noncomputable def uu (k : ℕ) : ℝ := Fu k * L ^ k / k.factorial

lemma pp_nonneg (j : ℕ) : 0 ≤ pp j := by unfold pp; have := L_pos; positivity
lemma pp_sum : HasSum pp 2 := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) L
  rw [← Real.exp_eq_exp_ℝ, exp_L] at h
  exact h

lemma q_nonneg (n : ℕ) : 0 ≤ q n := by
  unfold q
  have := sum_le_hasSum (range (n + 1)) (fun j _ => pp_nonneg j) pp_sum
  linarith

lemma q_tsum (n : ℕ) : HasSum (fun j => pp (j + (n + 1))) (q n) := (hasSum_nat_add_iff' (n + 1)).2 pp_sum

lemma pp_step (j : ℕ) : (j + 1 : ℝ) * pp (j + 1) = L * pp j := by
  unfold pp; rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

lemma q_small (n : ℕ) : (n + 2 : ℝ) * q (n + 1) ≤ L * q n := by
  have h1 := (q_tsum (n + 1)).mul_left ((n:ℝ) + 2)
  have h2 := (q_tsum n).mul_left L
  refine hasSum_le (fun j => ?_) h1 h2
  have := pp_step (j + (n + 1))
  rw [← this, show j + (n + 1 + 1) = j + (n + 1) + 1 by ring]
  refine mul_le_mul_of_nonneg_right ?_ (pp_nonneg _)
  push_cast
  have : (0:ℝ) ≤ j := by positivity
  linarith

lemma q_tend : Tendsto q atTop (𝓝 0) := by
  have h := pp_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have := h.const_sub 2
  rw [sub_self] at this
  exact this

lemma q_partial (N : ℕ) : ∑ n ∈ range N, q n = N * q N + ∑ j ∈ range N, (j + 1 : ℝ) * pp (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have : q N = q (N + 1) + pp (N + 1) := by unfold q; rw [sum_range_succ _ (N + 1)]; ring
    rw [this]; push_cast; ring

lemma q_hasSum : HasSum q (2 * L) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg q_nonneg]
  have h1 : Tendsto (fun N : ℕ => (N:ℝ) * q N) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h2 : Tendsto (fun N : ℕ => L * q N) atTop (𝓝 (L * 0)) := q_tend.const_mul _
    rw [mul_zero] at h2
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (q_nonneg _)) (fun N => ?_) h2
    have := q_small N
    have := q_nonneg (N + 1)
    push_cast
    linarith
  have h3 : Tendsto (fun N : ℕ => ∑ j ∈ range N, (j + 1 : ℝ) * pp (j + 1)) atTop (𝓝 (2 * L)) := by
    simp_rw [pp_step]
    simp_rw [← mul_sum]
    have := pp_sum.tendsto_sum_nat.const_mul L
    rw [mul_comm L 2] at this
    exact this
  have := h1.add h3
  rw [zero_add] at this
  exact this.congr fun N => (q_partial N).symm

lemma uu_rec (k : ℕ) (hk : 1 ≤ k) : uu k = ∑ i ∈ range k, uu i * pp (k - i) := by
  unfold uu pp
  rw [Fu_rec k hk]
  push_cast
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.cast_choose ℝ hi.le]
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
  have e : L ^ k = L ^ i * L ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [e]; field_simp

noncomputable def dd (n : ℕ) : ℝ := if n = 0 then 1 else uu n - uu (n - 1)

lemma uu_zero : uu 0 = 1 := by unfold uu Fu TT; simp

lemma uu_sum (k : ℕ) : uu k = ∑ n ∈ range (k + 1), dd n := by
  induction k with
  | zero => rw [uu_zero]; simp [dd]
  | succ k ih =>
    rw [sum_range_succ, ← ih]; unfold dd; rw [if_neg (by omega), Nat.add_sub_cancel]; ring

lemma q_zero : q 0 = 1 := by unfold q pp; norm_num

/-- d convolved with q is the unit. -/
lemma dq (n : ℕ) : cv dd q n = if n = 0 then 1 else 0 := by
  -- partial sums of the convolution of u with q
  have key : ∀ n, cv uu q n = 1 := by
    intro n
    induction n with
    | zero => unfold cv; simp [uu_zero, q_zero]
    | succ n ih =>
      have e1 : cv uu q (n + 1) = ∑ i ∈ range (n + 1), uu i * q (n + 1 - i) + uu (n + 1) := by
        unfold cv; rw [sum_range_succ, Nat.sub_self, q_zero, mul_one]
      have e2 : ∑ i ∈ range (n + 1), uu i * q (n + 1 - i) = cv uu q n - ∑ i ∈ range (n + 1), uu i * pp (n + 1 - i) := by
        unfold cv
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have : q (n + 1 - i) = q (n - i) - pp (n + 1 - i) := by
          rw [show n + 1 - i = (n - i) + 1 by omega]
          unfold q; rw [sum_range_succ _ (n - i + 1)]; ring
        rw [this]; ring
      rw [e1, e2, uu_rec (n + 1) (by omega), ih]; ring
  have h2 : ∀ n, cv uu q n = ∑ m ∈ range (n + 1), cv dd q m := by
    intro n
    unfold cv
    rw [sum_sigma']
    have : ∀ i ∈ range (n + 1), uu i * q (n - i) = ∑ l ∈ range (i + 1), dd l * q (n - i) := fun i _ => by rw [uu_sum, sum_mul]
    rw [sum_congr rfl this, sum_sigma']
    refine sum_nbij' (fun x => ⟨x.2 + (n - x.1), x.2⟩) (fun y => ⟨n - (y.1 - y.2), y.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, l⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨m, l⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨i, l⟩ h; simp only [mem_sigma, mem_range] at h; simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨m, l⟩ h; simp only [mem_sigma, mem_range] at h; simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨i, l⟩ h; simp only [mem_sigma, mem_range] at h; simp only; congr 2; omega
  cases n with
  | zero => rw [if_pos rfl]; unfold cv; simp [dd, q_zero]
  | succ n =>
    rw [if_neg (by omega)]
    have a := h2 (n + 1)
    rw [sum_range_succ, ← h2 n, key, key] at a
    linarith

lemma dd_summable : Summable (fun n => ‖dd n‖) := by
  have hL := L_lt
  have hq1 : ∀ N, ∑ i ∈ range N, q (i + 1) ≤ 0.4 := by
    intro N
    have h := sum_le_hasSum (range (N + 1)) (fun n _ => q_nonneg n) q_hasSum
    rw [sum_range_succ', q_zero] at h
    linarith
  have hb : ∀ N, ∑ n ∈ range N, ‖dd n‖ ≤ 2 := by
    intro N
    have h1 : ∀ n, ‖dd n‖ ≤ (if n = 0 then 1 else 0) + ∑ i ∈ range n, ‖dd i‖ * q (n - i) := by
      intro n
      have h := dq n
      unfold cv at h
      rw [sum_range_succ, Nat.sub_self, q_zero, mul_one] at h
      have e : dd n = (if n = 0 then 1 else 0) - ∑ i ∈ range n, dd i * q (n - i) := by linarith
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs <;> simp
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_mul, Real.norm_of_nonneg (q_nonneg _)]
    have h2 : ∑ n ∈ range N, ‖dd n‖ ≤ 1 + 0.4 * ∑ n ∈ range N, ‖dd n‖ := by
      calc _ ≤ ∑ n ∈ range N, ((if n = 0 then 1 else 0) + ∑ i ∈ range n, ‖dd i‖ * q (n - i)) := sum_le_sum fun n _ => h1 n
        _ = ∑ n ∈ range N, (if n = 0 then (1:ℝ) else 0) + ∑ n ∈ range N, ∑ i ∈ range n, ‖dd i‖ * q (n - i) := by rw [sum_add_distrib]
        _ ≤ 1 + ∑ i ∈ range N, ‖dd i‖ * 0.4 := by
            refine add_le_add ?_ ?_
            · rw [sum_ite_eq']; split_ifs <;> norm_num
            · rw [sum_comm' (t' := range N) (s' := fun i => Ico (i + 1) N) (by intro x y; simp only [mem_range, mem_Ico]; omega)]
              refine sum_le_sum fun i _ => ?_
              rw [← mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [sum_Ico_eq_sum_range]
              refine le_trans (le_of_eq ?_) (hq1 (N - (i + 1)))
              refine sum_congr rfl fun j _ => ?_
              congr 1; omega
        _ = _ := by rw [← sum_mul]; ring
    linarith
  exact summable_of_sum_range_le (fun _ => norm_nonneg _) hb

theorem uu_lim : Tendsto uu atTop (𝓝 (1 / (2 * L))) := by
  have hq : Summable (fun n => ‖q n‖) := by
    refine q_hasSum.summable.congr fun n => ?_
    rw [Real.norm_of_nonneg (q_nonneg n)]
  have h := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm dd_summable hq
  have e : ∀ n, ∑ k ∈ range (n + 1), dd k * q (n - k) = if n = 0 then 1 else 0 := dq
  simp_rw [e] at h
  rw [tsum_ite_eq, q_hasSum.tsum_eq] at h
  have hL := L_pos
  have hd : ∑' n, dd n = 1 / (2 * L) := by rw [eq_div_iff (by positivity)]; exact h
  have ht := (dd_summable.of_norm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  rw [hd] at ht
  exact ht.congr fun k => (uu_sum k).symm

/-! ### expansion of falling factorials -/

noncomputable def P (m n : ℕ) : ℝ := ∏ i ∈ range m, 1 / ((n:ℝ) - (i + 1))

lemma P_fac (m n : ℕ) (h : m + 1 ≤ n) : ((n - (m + 1)).factorial : ℝ) = (n - 1).factorial * P m n := by
  induction m with
  | zero => unfold P; simp
  | succ m ih =>
    have h1 := ih (by omega)
    unfold P at h1 ⊢
    rw [prod_range_succ, ← mul_assoc, ← h1]
    have e : n - (m + 1) = (n - (m + 1 + 1)) + 1 := by omega
    rw [e, Nat.factorial_succ]
    have : ((n - (m + 1 + 1) + 1 : ℕ) : ℝ) = (n:ℝ) - (m + 1) := by rw [← e]; push_cast [Nat.cast_sub (by omega : m + 1 ≤ n)]; ring
    have hne : (n:ℝ) - (m + 1) ≠ 0 := by rw [← this]; positivity
    push_cast at this ⊢
    rw [this]; field_simp

lemma P_exp (K : ℕ) : ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |P m n - ∑ k ∈ range K, (Nat.stirlingSecond k m : ℝ) / (n:ℝ) ^ k| ≤ C / (n:ℝ) ^ K := by
  induction K with
  | zero =>
    intro m
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    simp only [range_zero, sum_empty, sub_zero, pow_zero, div_one]
    unfold P
    rw [abs_prod]
    refine prod_le_one (fun _ _ => abs_nonneg _) fun i hi => ?_
    rw [mem_range] at hi
    have : (1:ℝ) ≤ (n:ℝ) - (i + 1) := by
      have : ((i + 2 : ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : i + 2 ≤ n)
      push_cast at this; linarith
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; exact this
  | succ K ih =>
    intro m
    cases m with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold P
      rw [sum_range_succ']
      simp
    | succ m =>
      obtain ⟨C1, h10, h1⟩ := ih (m + 1)
      obtain ⟨C0, h00, h0⟩ := ih m
      refine ⟨(m + 1) * C1 + C0, by positivity, ?_⟩
      filter_upwards [h1, h0, eventually_ge_atTop (m + 2)] with n a1 a0 hn
      have hnr : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hne : (n:ℝ) - (m + 1) ≠ 0 := by
        have : ((m + 2 : ℕ):ℝ) ≤ n := by exact_mod_cast hn
        push_cast at this; intro h; linarith
      have hP : (n:ℝ) * P (m + 1) n = (m + 1) * P (m + 1) n + P m n := by
        have : P (m + 1) n = P m n * (1 / ((n:ℝ) - (m + 1))) := by unfold P; rw [prod_range_succ]
        rw [this]; field_simp; ring
      have e : P (m + 1) n - ∑ k ∈ range (K + 1), (Nat.stirlingSecond k (m + 1) : ℝ) / (n:ℝ) ^ k
          = ((m + 1) * (P (m + 1) n - ∑ k ∈ range K, (Nat.stirlingSecond k (m + 1) : ℝ) / (n:ℝ) ^ k) + (P m n - ∑ k ∈ range K, (Nat.stirlingSecond k m : ℝ) / (n:ℝ) ^ k)) / n := by
        rw [sum_range_succ']
        have hs : ∑ k ∈ range K, (Nat.stirlingSecond (k + 1) (m + 1) : ℝ) / (n:ℝ) ^ (k + 1) = ((m + 1) * ∑ k ∈ range K, (Nat.stirlingSecond k (m + 1) : ℝ) / (n:ℝ) ^ k + ∑ k ∈ range K, (Nat.stirlingSecond k m : ℝ) / (n:ℝ) ^ k) / n := by
          rw [mul_sum, ← sum_add_distrib, sum_div]
          refine sum_congr rfl fun k _ => ?_
          rw [Nat.stirlingSecond_succ_succ, pow_succ]; push_cast; field_simp
        rw [hs, Nat.stirlingSecond_zero_succ]
        rw [eq_div_iff hnr.ne', sub_mul, add_mul, div_mul_cancel₀ _ hnr.ne', mul_comm (P (m + 1) n), hP]
        push_cast; ring
      rw [e, abs_div, abs_of_pos hnr, pow_succ, div_mul_eq_div_div]
      refine div_le_div_of_nonneg_right ?_ hnr.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ) + 1), add_div, mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) a0

noncomputable def cc (e : ℕ → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range (k + 1), e (m + 1) * Nat.stirlingSecond k m

theorem expansion (u e : ℕ → ℝ) (hu : FD u e) (he : e 0 = 0) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |u n / (n - 1).factorial - ∑ k ∈ range K, cc e k / (n:ℝ) ^ k| ≤ C / (n:ℝ) ^ K := by
  obtain ⟨C, hC⟩ := hu (K + 1)
  choose D hD0 hD using P_exp K
  obtain ⟨C2, hC20, hC2⟩ := P_exp K K
  -- P K n = O(n^-K)
  have hPK : ∀ᶠ n : ℕ in atTop, |P K n| ≤ C2 / (n:ℝ) ^ K := by
    filter_upwards [hC2] with n hn
    have : ∑ k ∈ range K, (Nat.stirlingSecond k K : ℝ) / (n:ℝ) ^ k = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [Nat.stirlingSecond_eq_zero_of_lt (mem_range.1 hk)]; simp
    rwa [this, sub_zero] at hn
  have hall : ∀ᶠ n : ℕ in atTop, ∀ m ∈ range K, |P m n - ∑ k ∈ range K, (Nat.stirlingSecond k m : ℝ) / (n:ℝ) ^ k| ≤ D m / (n:ℝ) ^ K := by
    rw [Filter.eventually_all_finset]; exact fun m _ => hD m
  refine ⟨∑ m ∈ range K, |e (m + 1)| * D m + |C| * C2, add_nonneg (sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hD0 m)) (by positivity), ?_⟩
  filter_upwards [hPK, hall, eventually_ge_atTop (K + 1)] with n h1 h2 hn
  have hf : (0:ℝ) < (n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 := hC n hn
  rw [sum_range_succ', he, zero_mul, add_zero] at h3
  have e1 : ∑ m ∈ range K, e (m + 1) * ((n - (m + 1)).factorial : ℝ) = (n - 1).factorial * ∑ m ∈ range K, e (m + 1) * P m n := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [P_fac m n (by omega)]; ring
  rw [e1, P_fac K n hn] at h3
  have h4 : |u n / (n - 1).factorial - ∑ m ∈ range K, e (m + 1) * P m n| ≤ |C| * |P K n| := by
    have : u n / (n - 1).factorial - ∑ m ∈ range K, e (m + 1) * P m n = (u n - (n - 1).factorial * ∑ m ∈ range K, e (m + 1) * P m n) / (n - 1).factorial := by field_simp
    rw [this, abs_div, abs_of_pos hf, div_le_iff₀ hf]
    refine h3.trans ?_
    have : C * ((n - 1).factorial * P K n) ≤ |C * ((n - 1).factorial * P K n)| := le_abs_self _
    rw [abs_mul, abs_mul, abs_of_pos hf] at this
    linarith
  have h5 : ∑ k ∈ range K, cc e k / (n:ℝ) ^ k = ∑ m ∈ range K, e (m + 1) * ∑ k ∈ range K, (Nat.stirlingSecond k m : ℝ) / (n:ℝ) ^ k := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    unfold cc
    rw [sum_div]
    rw [sum_subset (range_subset_range.2 (by omega : k + 1 ≤ K)) (fun m _ hm => by
      rw [mem_range] at hm
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp)]
    exact sum_congr rfl fun m _ => by ring
  have h6 : |∑ m ∈ range K, e (m + 1) * P m n - ∑ k ∈ range K, cc e k / (n:ℝ) ^ k| ≤ (∑ m ∈ range K, |e (m + 1)| * D m) / (n:ℝ) ^ K := by
    rw [h5, ← sum_sub_distrib, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
    rw [← mul_sub, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h2 m hm) (abs_nonneg _)
  have h7 := abs_sub_le (u n / (n - 1).factorial) (∑ m ∈ range K, e (m + 1) * P m n) (∑ k ∈ range K, cc e k / (n:ℝ) ^ k)
  have h8 : |C| * |P K n| ≤ |C| * (C2 / (n:ℝ) ^ K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  rw [add_div, mul_div_assoc]
  linarith

/-! ### linear combinations -/

lemma FD.add {a b α β : ℕ → ℝ} (ha : FD a α) (hb : FD b β) : FD (fun n => a n + b n) (fun n => α n + β n) := by
  intro J
  obtain ⟨C1, h1⟩ := ha J
  obtain ⟨C2, h2⟩ := hb J
  refine ⟨C1 + C2, fun n hn => ?_⟩
  have e : a n + b n - ∑ j ∈ range J, (α j + β j) * (n - j).factorial = (a n - ∑ j ∈ range J, α j * (n - j).factorial) + (b n - ∑ j ∈ range J, β j * (n - j).factorial) := by
    simp_rw [add_mul]; rw [sum_add_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := h1 n hn
  have := h2 n hn
  linarith

lemma FD.smul {a α : ℕ → ℝ} (ha : FD a α) (c : ℝ) : FD (fun n => c * a n) (fun n => c * α n) := by
  intro J
  obtain ⟨C1, h1⟩ := ha J
  refine ⟨|c| * C1, fun n hn => ?_⟩
  have e : c * a n - ∑ j ∈ range J, c * α j * (n - j).factorial = c * (a n - ∑ j ∈ range J, α j * (n - j).factorial) := by
    simp_rw [mul_assoc]; rw [← mul_sum]; ring
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 n hn) (abs_nonneg _)

def δ (n : ℕ) : ℝ := if n = 0 then 1 else 0

lemma FD_fac : FD (fun n => (n.factorial : ℝ)) δ := by
  intro J
  refine ⟨1, fun n hn => ?_⟩
  cases J with
  | zero => simp
  | succ J =>
    rw [sum_range_succ']
    have : ∑ k ∈ range J, δ (k + 1) * ((n - (k + 1)).factorial : ℝ) = 0 := sum_eq_zero fun k _ => by unfold δ; rw [if_neg (by omega), zero_mul]
    rw [this]; unfold δ; simp

lemma FD.congr {a α a' α' : ℕ → ℝ} (h : FD a α) (h1 : ∀ n, a n = a' n) (h2 : ∀ n, α n = α' n) : FD a' α' := by
  have e1 : a = a' := funext h1
  have e2 : α = α' := funext h2
  rw [← e1, ← e2]; exact h

lemma cv_zero (a b : ℕ → ℝ) : cv a b 0 = a 0 * b 0 := by unfold cv; simp
lemma cv_one (a b : ℕ → ℝ) : cv a b 1 = a 0 * b 1 + a 1 * b 0 := by unfold cv; rw [sum_range_succ, sum_range_one]
lemma cv_unit (a : ℕ → ℝ) (n : ℕ) : cv a δ n = a n := by
  unfold cv
  rw [sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self]
  · unfold δ; simp
  · intro i hi; rw [mem_range] at hi; unfold δ; rw [if_neg (by omega), mul_zero]

/-! ### growth of the coefficients -/

lemma uu_succ_lim : Tendsto (fun k => uu (k + 1)) atTop (𝓝 (1 / (2 * L))) := uu_lim.comp (tendsto_add_atTop_nat 1)


/-- e (m+2) = 2 (m+1)! + O(m!). -/
theorem growB (e : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ m, |e (m + 2) - 2 * (m + 1).factorial| ≤ C * m.factorial) :
    Tendsto (fun k : ℕ => cc e (k + 1) * L ^ (k + 2) / (k + 1).factorial) atTop (𝓝 1) := by
  have hL := L_pos
  have hmain : Tendsto (fun k : ℕ => 2 * L * uu (k + 1)) atTop (𝓝 (2 * L * (1 / (2 * L)))) := uu_succ_lim.const_mul _
  have e1 : 2 * L * (1 / (2 * L)) = 1 := by field_simp
  rw [e1] at hmain
  have herr : Tendsto (fun k : ℕ => 2 * C * L ^ 2 * uu k * (1 / ((k + 1 : ℕ):ℝ))) atTop (𝓝 (2 * C * L ^ 2 * (1 / (2 * L)) * 0)) := (uu_lim.const_mul _).mul (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  rw [mul_zero] at herr
  have hd : Tendsto (fun k : ℕ => cc e (k + 1) * L ^ (k + 2) / (k + 1).factorial - 2 * L * uu (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) herr
    have hf : (0:ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hcc : cc e (k + 1) = ∑ m ∈ range (k + 1), e (m + 2) * Nat.stirlingSecond (k + 1) (m + 1) := by
      unfold cc; rw [sum_range_succ']; simp
    have hFu : (Fu (k + 1) : ℝ) = ∑ m ∈ range (k + 1), ((m + 1).factorial : ℝ) * Nat.stirlingSecond (k + 1) (m + 1) := by
      unfold Fu; rw [sum_range_succ', TT_zero, add_zero]; unfold TT; push_cast; rfl
    have h3 : |cc e (k + 1) - 2 * Fu (k + 1)| ≤ C * (2 * Fu k) := by
      rw [hcc, hFu, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ m ∈ range (k + 1), C * ((m.factorial * Nat.stirlingSecond (k + 1) (m + 1) : ℕ) : ℝ) := by
            refine sum_le_sum fun m _ => ?_
            rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ Nat.stirlingSecond (k + 1) (m + 1))]
            push_cast; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (h m) (by positivity)
        _ = C * ((∑ m ∈ range (k + 1), m.factorial * Nat.stirlingSecond (k + 1) (m + 1) : ℕ) : ℝ) := by rw [← mul_sum, Nat.cast_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Fu_low k) hC
    have e2 : cc e (k + 1) * L ^ (k + 2) / (k + 1).factorial - 2 * L * uu (k + 1) = (cc e (k + 1) - 2 * Fu (k + 1)) * (L ^ (k + 2) / (k + 1).factorial) := by
      unfold uu; rw [pow_succ L (k + 1)]; field_simp
    have e3 : 2 * C * L ^ 2 * uu k * (1 / ((k + 1 : ℕ):ℝ)) = C * (2 * Fu k) * (L ^ (k + 2) / (k + 1).factorial) := by
      unfold uu; rw [Nat.factorial_succ, pow_add]; push_cast; field_simp
    rw [e2, e3, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have := hd.add hmain
  rw [zero_add] at this
  refine this.congr fun k => ?_
  ring

/-! ### A229741 -/

abbrev aN := OMA.S_oeis_a260879.a229741
noncomputable def aa (n : ℕ) : ℝ := (aN n : ℝ)

lemma aN_zero : aN 0 = 1 := by unfold aN; rw [OMA.S_oeis_a260879.a229741]
lemma aN_succ (n : ℕ) : aN (n + 1) = (n + 1).factorial + ∑ i ∈ range (n + 1), aN i * aN (n - i) := by
  conv_lhs => unfold aN; rw [OMA.S_oeis_a260879.a229741]
  rw [Fin.sum_univ_eq_sum_range (fun i => OMA.S_oeis_a260879.a229741 i * OMA.S_oeis_a260879.a229741 (n - i)) (n + 1)]

lemma base_gen (f : ℕ → ℕ) (h0 : f 0 = 1) (hs : ∀ n, f (n + 1) = (n + 1).factorial + ∑ i ∈ range (n + 1), f i * f (n - i)) : ∀ n, n < 16 → f n ≤ 4 * n.factorial := by
  have h1 := hs 0
  have h2 := hs 1
  have h3 := hs 2
  have h4 := hs 3
  have h5 := hs 4
  have h6 := hs 5
  have h7 := hs 6
  have h8 := hs 7
  have h9 := hs 8
  have h10 := hs 9
  have h11 := hs 10
  have h12 := hs 11
  have h13 := hs 12
  have h14 := hs 13
  have h15 := hs 14
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0] at h1
  norm_num at h1
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1] at h2
  norm_num at h2
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2] at h3
  norm_num at h3
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3] at h4
  norm_num at h4
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4] at h5
  norm_num at h5
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5] at h6
  norm_num at h6
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6] at h7
  norm_num at h7
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7] at h8
  norm_num at h8
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8] at h9
  norm_num at h9
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h10
  norm_num at h10
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at h11
  norm_num at h11
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h12
  norm_num at h12
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at h13
  norm_num at h13
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at h14
  norm_num at h14
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at h15
  norm_num at h15
  intro n hn
  interval_cases n
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide
  · rw [h5]; decide
  · rw [h6]; decide
  · rw [h7]; norm_num [Nat.factorial]
  · rw [h8]; norm_num [Nat.factorial]
  · rw [h9]; norm_num [Nat.factorial]
  · rw [h10]; norm_num [Nat.factorial]
  · rw [h11]; norm_num [Nat.factorial]
  · rw [h12]; norm_num [Nat.factorial]
  · rw [h13]; norm_num [Nat.factorial]
  · rw [h14]; norm_num [Nat.factorial]
  · rw [h15]; norm_num [Nat.factorial]

lemma base : ∀ n, n < 16 → aN n ≤ 4 * n.factorial := base_gen aN aN_zero aN_succ

lemma aa_succ (n : ℕ) : aa (n + 1) = (n + 1).factorial + cv aa aa n := by
  unfold aa cv; rw [aN_succ]; push_cast; rfl

lemma aa_bd (n : ℕ) : |aa n| ≤ 4 * n.factorial := by
  have h0 : ∀ n, 0 ≤ aa n := fun n => by unfold aa; positivity
  rw [abs_of_nonneg (h0 n)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 16
    · have := base n hn
      unfold aa; exact_mod_cast this
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [aa_succ]
      have hm := mid 0 m (by omega)
      rw [Nat.sub_zero, ← range_eq_Ico] at hm
      have h1 : cv aa aa m ≤ 16 * (DD 0 * m.factorial) := by
        unfold cv
        calc _ ≤ ∑ i ∈ range (m + 1), 16 * ((i.factorial : ℝ) * (m - i).factorial) := by
              refine sum_le_sum fun i hi => ?_
              rw [mem_range] at hi
              calc _ ≤ (4 * (i.factorial : ℝ)) * (4 * (m - i).factorial) := mul_le_mul (ih i (by omega)) (ih _ (by omega)) (h0 _) (by positivity)
                _ = _ := by ring
          _ = 16 * ∑ i ∈ range (m + 1), ((i.factorial : ℝ) * (m - i).factorial) := by rw [mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)
      have hD : DD 0 = 3 := by unfold DD; norm_num [Nat.factorial]
      rw [hD] at h1
      have hf : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by rw [Nat.factorial_succ]; push_cast; ring
      have hp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
      have hmr : (15:ℝ) ≤ m := by exact_mod_cast (by omega : 15 ≤ m)
      rw [hf]
      nlinarith

lemma aa_OF : OF aa := ⟨4, by norm_num, aa_bd⟩

noncomputable def Gg (n : ℕ) : ℝ := if n = 0 then 1 else -2 * aa (n - 1)
noncomputable def Gs : PowerSeries ℝ := PowerSeries.mk Gg
noncomputable def Hh (n : ℕ) : ℝ := PowerSeries.coeff n Gs⁻¹

lemma Hh_inv (s : ℕ) : cv Hh Gg s = if s = 0 then 1 else 0 := by
  have h : Gs⁻¹ * Gs = 1 := PowerSeries.inv_mul_cancel _ (by unfold Gs Gg; simp)
  have h2 := congrArg (PowerSeries.coeff s) h
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i Gs⁻¹ * PowerSeries.coeff j Gs)] at h2
  rw [← h2]
  unfold cv Hh Gs
  simp

lemma aa_FD : FD aa Hh := by
  have h := solve Gg Hh δ aa Hh_inv aa_OF (fun J => by
    rcases Nat.eq_zero_or_pos J with h0 | hJ
    · subst h0; exact ⟨0, fun n _ => by simp⟩
    obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
    obtain ⟨C, hC⟩ := split aa aa aa_OF aa_OF K
    refine ⟨C, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hC m (by omega)
    have e1 : ∑ i ∈ range (K + 1), Gg i * aa (m + 1 - i) = aa (m + 1) - 2 * ∑ i ∈ range K, aa i * aa (m - i) := by
      rw [sum_range_succ', mul_sum]
      have : ∀ i, Gg (i + 1) * aa (m + 1 - (i + 1)) = -(2 * (aa i * aa (m - i))) := fun i => by
        unfold Gg; rw [if_neg (by omega), Nat.add_sub_cancel, Nat.add_sub_add_right]; ring
      simp_rw [this]
      rw [sum_neg_distrib]
      unfold Gg; simp; ring
    have e2 : ∑ l ∈ range (K + 1), δ l * ((m + 1 - l).factorial : ℝ) = (m + 1).factorial := by
      rw [sum_range_succ']
      have : ∑ k ∈ range K, δ (k + 1) * ((m + 1 - (k + 1)).factorial : ℝ) = 0 := sum_eq_zero fun k _ => by unfold δ; rw [if_neg (by omega), zero_mul]
      rw [this]; unfold δ; simp
    rw [e1, e2, aa_succ, Nat.add_sub_add_right]
    have e3 : ((m + 1).factorial : ℝ) + cv aa aa m - 2 * ∑ i ∈ range K, aa i * aa (m - i) - (m + 1).factorial = cv aa aa m - ∑ i ∈ range K, aa i * aa (m - i) - ∑ i ∈ range K, aa i * aa (m - i) := by ring
    rw [e3]; exact h1)
  exact h.congr (fun _ => rfl) fun n => cv_unit Hh n

noncomputable def γ (n : ℕ) : ℝ := if n = 0 then 0 else -2 * Hh (n - 1)

lemma Gg_FD : FD Gg γ := by
  intro J
  rcases Nat.eq_zero_or_pos J with h0 | hJ
  · subst h0
    refine ⟨8, fun n _ => ?_⟩
    simp only [range_zero, sum_empty, sub_zero, Nat.sub_zero]
    unfold Gg
    have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos _
    split_ifs
    · rw [abs_one]; linarith
    · rw [abs_mul]
      have := aa_bd (n - 1)
      have h2 := fac_mono (Nat.sub_le n 1)
      have e : |(-2:ℝ)| = 2 := by norm_num
      rw [e]; linarith
  · obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
    obtain ⟨C, hC⟩ := aa_FD K
    refine ⟨2 * C, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hC m (by omega)
    rw [sum_range_succ']
    have : ∀ i, γ (i + 1) * ((m + 1 - (i + 1)).factorial : ℝ) = -(2 * (Hh i * (m - i).factorial)) := fun i => by
      unfold γ; rw [if_neg (by omega), Nat.add_sub_cancel, Nat.add_sub_add_right]; ring
    simp_rw [this]
    rw [sum_neg_distrib, ← mul_sum]
    have g0 : γ 0 = 0 := by unfold γ; simp
    have g1 : Gg (m + 1) = -2 * aa m := by unfold Gg; rw [if_neg (by omega), Nat.add_sub_cancel]
    rw [g0, g1, zero_mul, add_zero, Nat.add_sub_add_right]
    have e : -2 * aa m - -(2 * ∑ i ∈ range K, Hh i * ((m - i).factorial : ℝ)) = -2 * (aa m - ∑ i ∈ range K, Hh i * ((m - i).factorial : ℝ)) := by ring
    rw [e, abs_mul]
    have e2 : |(-2:ℝ)| = 2 := by norm_num
    rw [e2, mul_assoc]; linarith

lemma Hh0 : Hh 0 = 1 := by
  have := Hh_inv 0
  rw [cv_zero] at this
  have g0 : Gg 0 = 1 := by unfold Gg; simp
  rw [g0] at this
  simpa using this

lemma Hh_asym : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, |Hh (m + 2) - 2 * (m + 1).factorial| ≤ C * m.factorial := by
  have hFD := inv_FD Gg Hh γ (by unfold Gg; simp) Gg_FD Hh_inv
  obtain ⟨C, hC⟩ := hFD 2
  refine ⟨|C|, abs_nonneg _, fun m => ?_⟩
  have h := hC (m + 2) (by omega)
  have g0 : γ 0 = 0 := by unfold γ; simp
  have g1 : γ 1 = -2 := by unfold γ; simp [Hh0]
  rw [sum_range_succ, sum_range_one, cv_zero, cv_one, cv_zero, cv_one, g0, g1, Hh0] at h
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at h
  have e : Hh (m + 2) - (1 * -(1 * 0) * ((m + 2 - 0).factorial : ℝ) + (1 * -(1 * -2 + Hh 1 * 0) + Hh 1 * -(1 * 0)) * ((m + 1).factorial : ℝ)) = Hh (m + 2) - 2 * (m + 1).factorial := by ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

noncomputable def vv (n : ℕ) : ℝ := aa n + (-1) * n.factorial
noncomputable def hv (n : ℕ) : ℝ := Hh n + (-1) * δ n

lemma vv_FD : FD vv hv := aa_FD.add (FD_fac.smul (-1))
lemma hv_zero : hv 0 = 0 := by unfold hv δ; rw [Hh0]; norm_num
lemma hv_succ (m : ℕ) : hv (m + 1) = Hh (m + 1) := by unfold hv δ; rw [if_neg (by omega)]; ring

noncomputable def co (k : ℕ) : ℝ := if k = 0 then 1 else cc hv (k - 1)

lemma co_exp (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |aa n / n.factorial - ∑ j ∈ range (K + 1), co j / (n:ℝ) ^ j| ≤ C / (n:ℝ) ^ (K + 1) := by
  obtain ⟨C, hC0, hC⟩ := expansion vv hv vv_FD hv_zero K
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with n h hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (n.factorial : ℝ) = n * (n - 1).factorial := by exact_mod_cast (Nat.mul_factorial_pred hn.ne').symm
  have hp : (0:ℝ) < (n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have e : aa n / n.factorial - ∑ j ∈ range (K + 1), co j / (n:ℝ) ^ j = (vv n / (n - 1).factorial - ∑ k ∈ range K, cc hv k / (n:ℝ) ^ k) / n := by
    rw [sum_range_succ']
    have c0 : co 0 = 1 := by unfold co; simp
    have c1 : ∀ k, co (k + 1) / (n:ℝ) ^ (k + 1) = cc hv k / (n:ℝ) ^ k / n := fun k => by
      unfold co; rw [if_neg (by omega), Nat.add_sub_cancel, pow_succ, div_mul_eq_div_div]
    simp_rw [c1]
    rw [← sum_div, c0]
    unfold vv
    rw [hf]; field_simp; ring
  rw [e, abs_div, abs_of_pos hnr, pow_succ, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right h hnr.le

end FacDiv

open FacDiv Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a260879.main := by
  refine ⟨co, fun k => ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := co_exp k
    have hz : Tendsto (fun n : ℕ => C * (1 / (n:ℝ))) atTop (𝓝 (C * 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_mul C
    rw [mul_zero] at hz
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hC, eventually_gt_atTop 0] with n h hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    rw [Finset.sum_range_succ] at h
    have e : (n:ℝ) ^ k * ((OMA.S_oeis_a260879.a229741 n : ℝ) / (n.factorial : ℝ) - ∑ j ∈ Finset.range k, co j / (n:ℝ) ^ j) - co k = (n:ℝ) ^ k * (aa n / n.factorial - (∑ j ∈ Finset.range k, co j / (n:ℝ) ^ j + co k / (n:ℝ) ^ k)) := by
      change (n:ℝ) ^ k * (aa n / (n.factorial : ℝ) - ∑ j ∈ Finset.range k, co j / (n:ℝ) ^ j) - co k = _
      field_simp
      ring
    rw [e, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc _ ≤ (n:ℝ) ^ k * (C / (n:ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  · obtain ⟨C, hC0, hC⟩ := Hh_asym
    have hg := growB hv C hC0 (fun m => by rw [hv_succ]; exact hC m)
    rw [← tendsto_add_atTop_iff_nat 2]
    refine hg.congr fun k => ?_
    unfold co
    rw [if_neg (by omega), show k + 2 - 1 = k + 1 by omega]
