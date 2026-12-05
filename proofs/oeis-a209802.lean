import OMAStatements.S_oeis_a209802

namespace OMA.P_oeis_a209802

open Finset ArithmeticFunction OMA.S_oeis_a209802

private theorem lower (k : ℕ) : (-1 : ℤ) ≤ expMoebius k := by
  apply (neg_le_of_abs_le ?_)
  rw [expMoebius, Finsupp.prod, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_moebius_le_one)

private theorem eq_one {k : ℕ} (hk : Squarefree k) : expMoebius k = 1 := by
  rw [expMoebius, Finsupp.prod]
  apply Finset.prod_eq_one
  intro p hp
  have hpos : 0 < k.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle := (Nat.squarefree_iff_factorization_le_one hk.ne_zero).mp hk p
  rw [show k.factorization p = 1 by omega, moebius_apply_one]

private def hit (d k : ℕ) : ℚ := if d ∣ k then 1 else 0

private theorem hit_nonneg (d k : ℕ) : 0 ≤ hit d k := by
  unfold hit
  split <;> norm_num

private theorem hits_le (n d : ℕ) (hd : 0 < d) :
    (∑ k ∈ Ioc 0 n, hit d k) ≤ (n : ℚ) / d := by
  have hcount : (∑ k ∈ Ioc 0 n, hit d k) = ((n / d : ℕ) : ℚ) := by
    simp [hit, Nat.Ioc_filter_dvd_card_eq_div]
  rw [hcount, le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Nat.div_mul_le_self n d

private def tailSquare (i : ℕ) : ℕ := (2 * i + 5)^2

-- For odd bases at least 5, replace each square by one less to telescope.
private theorem tail_bound (n m : ℕ) :
    (∑ i ∈ range m, (n : ℚ) / tailSquare i) ≤
      (n : ℚ) / 8 - (n : ℚ) / (4 * ((m : ℚ) + 2)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have h₁ : 0 < (4 : ℚ) * ((m : ℚ) + 2) := by positivity
    have h₂ : 0 < (4 : ℚ) * ((m : ℚ) + 1 + 2) := by positivity
    have h₃ : 0 < (4 * ((m : ℚ) + 2)) * ((m : ℚ) + 1 + 2) := by positivity
    have hn : (0 : ℚ) ≤ n := by positivity
    have hd : (4 * ((m : ℚ) + 2)) * ((m : ℚ) + 1 + 2) ≤
        (2 * (m : ℚ) + 5)^2 := by nlinarith
    have hterm : (n : ℚ) / tailSquare m ≤
        (n : ℚ) / (4 * ((m : ℚ) + 2)) -
          (n : ℚ) / (4 * ((m : ℚ) + 1 + 2)) := by
      calc
        _ ≤ (n : ℚ) / ((4 * ((m : ℚ) + 2)) * ((m : ℚ) + 1 + 2)) := by
          unfold tailSquare
          push_cast
          exact div_le_div_of_nonneg_left hn h₃ hd
        _ = _ := by field_simp; ring
    linarith

-- Each nonsquarefree integer is hit by at least one of these square divisors.
private def weight (n k : ℕ) : ℚ :=
  hit 4 k + hit 9 k + ∑ i ∈ range n, hit (tailSquare i) k

private theorem pointwise {n k : ℕ} (hk : k ∈ Ioc 0 n) :
    1 - 2 * weight n k ≤ (expMoebius k : ℚ) := by
  have htail : 0 ≤ ∑ i ∈ range n, hit (tailSquare i) k :=
    sum_nonneg fun _ _ => hit_nonneg _ _
  have h4 := hit_nonneg 4 k
  have h9 := hit_nonneg 9 k
  by_cases h : Squarefree k
  · rw [eq_one h]
    unfold weight
    push_cast
    linarith
  · have hlo : (-1 : ℚ) ≤ (expMoebius k : ℚ) := by exact_mod_cast lower k
    have hw : 1 ≤ weight n k := by
      rw [Nat.squarefree_iff_prime_squarefree] at h
      push Not at h
      obtain ⟨p, hp, hd⟩ := h
      unfold weight
      by_cases hp2 : p = 2
      · subst p
        change 4 ∣ k at hd
        rw [hit, if_pos hd]
        linarith
      by_cases hp3 : p = 3
      · subst p
        change 9 ∣ k at hd
        rw [show hit 9 k = 1 by simp [hit, hd]]
        linarith
      have hpodd := hp.eq_two_or_odd.resolve_left hp2
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      let i := (p - 5) / 2
      have he : 2 * i + 5 = p := by dsimp [i]; omega
      obtain ⟨hk0, hkn⟩ := mem_Ioc.mp hk
      have hpk : p * p ≤ k := Nat.le_of_dvd hk0 hd
      have hp_le : p ≤ p * p := by nlinarith
      have hi : i ∈ range n := mem_range.mpr (by omega)
      have hhit : hit (tailSquare i) k = 1 := by
        simp [hit, tailSquare, he, pow_two, hd]
      have hs : 1 ≤ ∑ j ∈ range n, hit (tailSquare j) k := by
        rw [← hhit]
        exact single_le_sum (fun j _ => hit_nonneg _ _) hi
      linarith
    linarith

private theorem weight_bound (n : ℕ) :
    (∑ k ∈ Ioc 0 n, weight n k) ≤ (35 : ℚ) / 72 * n := by
  simp only [weight, sum_add_distrib]
  rw [sum_comm (s := Ioc 0 n) (t := range n)]
  have htail : (∑ i ∈ range n, ∑ k ∈ Ioc 0 n, hit (tailSquare i) k) ≤ (n : ℚ) / 8 := by
    calc
      _ ≤ ∑ i ∈ range n, (n : ℚ) / tailSquare i :=
        sum_le_sum fun i _ => hits_le n _ (by unfold tailSquare; positivity)
      _ ≤ _ := (tail_bound n n).trans (sub_le_self _ (by positivity))
  linarith [hits_le n 4 (by decide), hits_le n 9 (by decide)]

end OMA.P_oeis_a209802

open Finset OMA.S_oeis_a209802 OMA.P_oeis_a209802 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209802.main := by
  intro n hn
  have hsum := sum_le_sum (s := Ioc 0 n) fun k hk => pointwise hk
  rw [sum_sub_distrib, ← mul_sum] at hsum
  simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_one] at hsum
  have ha : (a n : ℚ) = ∑ k ∈ Ioc 0 n, (expMoebius k : ℚ) := by
    unfold a
    push_cast
    rfl
  rw [← ha] at hsum
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hpos : (0 : ℚ) < a n := by linarith [weight_bound n]
  exact_mod_cast hpos
