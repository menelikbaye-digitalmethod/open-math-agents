import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H1.R1.H3
-- Credit: @AndreaCicca, with the 4-simple-prime Euler-product elimination and saturated v_q(n)=2 analysis from @travelingkitty (notes #355602 and #354965).

/-!
We eliminate the case S.card = 4 unconditionally inside `main` via the
telescoping odd-reciprocal-square bound prod_{p odd prime | n} (1 + 1/p^2) <= 89/72,
reducing the target to 5 <= S.card. We then split on whether q occurs to
the minimal square exponent v_q(n) = 2 (where the supply budget forces
unit valuations, q ∤ e_r, non-Wieferich r^(q-1) ≢ 1 (mod q^2), and no
other prime factor supplying q) or 3 <= v_q(n).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1

private def gRat (x : ℚ) : ℚ := x * (x + 1) / (x ^ 2 + 1)

private theorem gRat_pos {x : ℚ} (hx : 0 < x) : 0 < gRat x := by
  dsimp [gRat]
  positivity

private theorem gRat_antitone {x y : ℚ} (hx : 3 ≤ x) (hxy : x ≤ y) : gRat y ≤ gRat x := by
  dsimp [gRat]
  have hx0 : (0 : ℚ) < x ^ 2 + 1 := by positivity
  have hy0 : (0 : ℚ) < y ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hy0 hx0]
  have ha : 0 ≤ y - x := by linarith
  have hb : 0 ≤ (x - 1) * (y - 1) - 2 := by nlinarith
  have hmul : 0 ≤ (y - x) * ((x - 1) * (y - 1) - 2) := mul_nonneg ha hb
  linarith

private theorem primeFactors_prod_of_primes {T : Finset ℕ} (hT : ∀ x ∈ T, x.Prime) :
    (∏ x ∈ T, x).primeFactors = T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ x ∈ s, x.Prime := fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have hprod_ne : ∏ x ∈ s, x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => (hsP x hx).ne_zero
    rw [Nat.primeFactors_mul haP.ne_zero hprod_ne, haP.primeFactors, ih hsP]
    rfl

private theorem sum_inv_odd_sq_le_pos :
    ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.range (N + 1), (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 2 ≤
        89 / 72 - 1 / (4 * ((N : ℚ) + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have ht0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hstep : (1 : ℚ) / (2 * ((m : ℚ) + 1) + 1) ^ 2 ≤
        1 / (4 * ((m : ℚ) + 1)) - 1 / (4 * (((m : ℚ) + 1) + 1)) := by
      have hden1 : (0 : ℚ) < (2 * ((m : ℚ) + 1) + 1) ^ 2 := by positivity
      have hden2 : (0 : ℚ) < 4 * ((m : ℚ) + 1) := by positivity
      have hden3 : (0 : ℚ) < 4 * (((m : ℚ) + 1) + 1) := by positivity
      have hsub : 1 / (4 * ((m : ℚ) + 1)) - 1 / (4 * (((m : ℚ) + 1) + 1)) =
          1 / (4 * ((m : ℚ) + 1) * (((m : ℚ) + 1) + 1)) := by
        field_simp
        ring
      rw [hsub, div_le_div_iff₀ hden1 (by positivity)]
      nlinarith
    push_cast at ih ⊢
    linarith

private theorem sum_inv_odd_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 2 ≤ 89 / 72 := by
  cases N with
  | zero =>
    simp
    norm_num
  | succ m =>
    have h := sum_inv_odd_sq_le_pos (m + 1) (by omega)
    have hpos : (0 : ℚ) ≤ 1 / (4 * (((m + 1 : ℕ) : ℚ) + 1)) := by positivity
    linarith

private theorem odd_sq_euler_prod_le {O : Finset ℕ} (hO : ∀ x ∈ O, x.Prime ∧ x ≠ 2) :
    ∏ x ∈ O, (1 + (1 : ℚ) / (x : ℚ) ^ 2) ≤ 89 / 72 := by
  classical
  have hpow : ∏ x ∈ O, (1 + (1 : ℚ) / (x : ℚ) ^ 2) =
      ∑ T ∈ O.powerset, ∏ x ∈ T, ((1 : ℚ) / (x : ℚ) ^ 2) := by
    rw [Finset.prod_one_add]
  rw [hpow]
  let f : Finset ℕ → ℕ := fun T => (∏ x ∈ T, x - 1) / 2
  have hf_odd : ∀ T ∈ O.powerset, Odd (∏ x ∈ T, x) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haO := hO a (Finset.mem_powerset.mp hT (Finset.mem_insert_self a s))
      have hsT : s ∈ O.powerset := Finset.mem_powerset.mpr
        (Finset.Subset.trans (Finset.subset_insert a s) (Finset.mem_powerset.mp hT))
      exact (haO.1.odd_of_ne_two haO.2).mul (ih hsT)
  have hf_eq : ∀ T ∈ O.powerset, ∏ x ∈ T, x = 2 * f T + 1 := by
    intro T hT
    obtain ⟨k, hk⟩ := hf_odd T hT
    have hk_eq : f T = k := by
      dsimp [f]
      omega
    omega
  have hf_inj : Set.InjOn f (O.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hp1 : ∏ x ∈ T₁, x = ∏ x ∈ T₂, x := by
      rw [hf_eq T₁ hT₁, hf_eq T₂ hT₂, heq]
    have h1 := primeFactors_prod_of_primes fun x hx => (hO x (Finset.mem_powerset.mp hT₁ hx)).1
    have h2 := primeFactors_prod_of_primes fun x hx => (hO x (Finset.mem_powerset.mp hT₂ hx)).1
    rw [← h1, ← h2, hp1]
  have hterm : ∀ T ∈ O.powerset,
      ∏ x ∈ T, ((1 : ℚ) / (x : ℚ) ^ 2) = (1 : ℚ) / (2 * (f T : ℚ) + 1) ^ 2 := by
    intro T hT
    have hcast : ((∏ x ∈ T, x : ℕ) : ℚ) = 2 * (f T : ℚ) + 1 := by
      exact_mod_cast hf_eq T hT
    calc
      ∏ x ∈ T, ((1 : ℚ) / (x : ℚ) ^ 2) = (∏ x ∈ T, (1 : ℚ)) / ∏ x ∈ T, (x : ℚ) ^ 2 := by
        rw [Finset.prod_div_distrib]
      _ = (1 : ℚ) / ((∏ x ∈ T, (x : ℚ)) ^ 2) := by
        rw [Finset.prod_const_one, Finset.prod_pow]
      _ = (1 : ℚ) / (((∏ x ∈ T, x : ℕ) : ℚ) ^ 2) := by
        rw [Nat.cast_prod]
      _ = (1 : ℚ) / (2 * (f T : ℚ) + 1) ^ 2 := by
        rw [hcast]
  have hsum_eq : ∑ T ∈ O.powerset, ∏ x ∈ T, ((1 : ℚ) / (x : ℚ) ^ 2) =
      ∑ k ∈ O.powerset.image f, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 2 := by
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => hf_inj hT₁ hT₂ heq)]
    exact Finset.sum_congr rfl hterm
  rw [hsum_eq]
  set N : ℕ := (O.powerset.image f).sup id
  have hsub : O.powerset.image f ⊆ Finset.range (N + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hle_sum : ∑ k ∈ O.powerset.image f, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1), (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  exact hle_sum.trans (sum_inv_odd_sq_le N)

private theorem sorted_three_of_card_three {T : Finset ℕ} (hT : T.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ T = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
  rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
  rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext w; simp; tauto⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by ext w; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext w; simp; tauto⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by ext w; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext w; simp; tauto⟩

private theorem not_card_S_eq_four {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS4 : (n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)).card = 4)
    (h2_7 : 7 ≤ n.factorization 2)
    (hqR : q ∈ n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))
    (hq5 : 5 ≤ q)
    (hpS : p ∈ n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1))
    (hpq : 2 * q ∣ p + 1) : False := by
  classical
  set S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
  set R := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1)
  obtain ⟨hn_pos, hsum_udiv⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprodN : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne']
    exact hsum_udiv
  have hnprod : ∏ x ∈ n.primeFactors, x ^ n.factorization x = n :=
    Nat.prod_factorization_pow_eq_self hn_pos.ne'
  have hden_pos : (0 : ℚ) < ∏ x ∈ n.primeFactors, (x : ℚ) ^ n.factorization x := by
    refine Finset.prod_pos fun x hx => ?_
    have hx_pos : 0 < x := (Nat.prime_of_mem_primeFactors hx).pos
    positivity
  have hprodQ : (∏ x ∈ n.primeFactors, ((1 : ℚ) + (x : ℚ) ^ n.factorization x)) =
      2 * ∏ x ∈ n.primeFactors, (x : ℚ) ^ n.factorization x := by
    have hq1 : ((∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) : ℕ) : ℚ) =
        ((2 * n : ℕ) : ℚ) := by exact_mod_cast hprodN
    have hq2 : (n : ℚ) = ∏ x ∈ n.primeFactors, (x : ℚ) ^ n.factorization x := by
      exact_mod_cast hnprod.symm
    push_cast at hq1
    rw [hq2] at hq1
    exact hq1
  have htwo_eq : (2 : ℚ) = ∏ x ∈ n.primeFactors, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x) := by
    have hdiv : (∏ x ∈ n.primeFactors, ((1 : ℚ) + (x : ℚ) ^ n.factorization x)) /
        (∏ x ∈ n.primeFactors, (x : ℚ) ^ n.factorization x) = 2 := by
      rw [hprodQ]
      field_simp [hden_pos.ne']
    rw [← hdiv, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx_pos : (0 : ℚ) < (x : ℚ) ^ n.factorization x := by
      have hx0 : 0 < x := (Nat.prime_of_mem_primeFactors hx).pos
      positivity
    field_simp [hx_pos.ne']
    ring
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn_pos.ne'⟩
  have hpart : n.primeFactors = insert 2 (S ∪ R) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, S, R]
    constructor
    · intro hx
      by_cases hx2 : x = 2
      · exact Or.inl hx2
      · right
        by_cases hxe1 : n.factorization x = 1
        · exact Or.inl ⟨hx, hx2, hxe1⟩
        · exact Or.inr ⟨hx, hx2, hxe1⟩
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
  have h2not : 2 ∉ S ∪ R := by
    intro h
    rcases Finset.mem_union.mp h with hS | hR
    · exact (Finset.mem_filter.mp hS).2.1 rfl
    · exact (Finset.mem_filter.mp hR).2.1 rfl
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    exact (Finset.mem_filter.mp hxR).2.2 (Finset.mem_filter.mp hxS).2.2
  rw [hpart, Finset.prod_insert h2not, Finset.prod_union hdisj] at htwo_eq
  have h2_le : 1 + (1 : ℚ) / (2 : ℚ) ^ n.factorization 2 ≤ 129 / 128 := by
    have hpow : (128 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by
      have hpowN : 2 ^ 7 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) h2_7
      exact_mod_cast hpowN
    have hinv : (1 : ℚ) / (2 : ℚ) ^ n.factorization 2 ≤ 1 / 128 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hS_eq : ∏ x ∈ S, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x) =
      (∏ x ∈ S, gRat (x : ℚ)) * ∏ x ∈ S, (1 + (1 : ℚ) / (x : ℚ) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx_pf : x ∈ n.primeFactors := (Finset.mem_filter.mp hx).1
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx_pf
    have hxe1 : n.factorization x = 1 := (Finset.mem_filter.mp hx).2.2
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hxp.ne_zero
    rw [hxe1, pow_one]
    dsimp [gRat]
    field_simp [hx0]
  have hR_le : ∏ x ∈ R, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x) ≤
      ∏ x ∈ R, (1 + (1 : ℚ) / (x : ℚ) ^ 2) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun x hx => ?_
    have hx_pf : x ∈ n.primeFactors := (Finset.mem_filter.mp hx).1
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx_pf
    have hxe_ne0 : n.factorization x ≠ 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hx_pf
    have hxe_ne1 : n.factorization x ≠ 1 := (Finset.mem_filter.mp hx).2.2
    have hxe2 : 2 ≤ n.factorization x := by omega
    have hpowN : x ^ 2 ≤ x ^ n.factorization x := Nat.pow_le_pow_right hxp.pos hxe2
    have hpowQ : ((x : ℚ) ^ 2) ≤ (x : ℚ) ^ n.factorization x := by exact_mod_cast hpowN
    have hinv : (1 : ℚ) / (x : ℚ) ^ n.factorization x ≤ 1 / (x : ℚ) ^ 2 :=
      one_div_le_one_div_of_le (by have := hxp.pos; positivity) hpowQ
    linarith
  have hO_odd : ∀ x ∈ S ∪ R, x.Prime ∧ x ≠ 2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxR
    · exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hxS).1, (Finset.mem_filter.mp hxS).2.1⟩
    · exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hxR).1, (Finset.mem_filter.mp hxR).2.1⟩
  have hO_le : (∏ x ∈ S, (1 + (1 : ℚ) / (x : ℚ) ^ 2)) *
      (∏ x ∈ R, (1 + (1 : ℚ) / (x : ℚ) ^ 2)) ≤ 89 / 72 := by
    rw [← Finset.prod_union hdisj]
    exact odd_sq_euler_prod_le hO_odd
  have hSg_nonneg : 0 ≤ ∏ x ∈ S, gRat (x : ℚ) := by
    refine Finset.prod_nonneg fun x hx => ?_
    exact (gRat_pos (by have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1).pos; positivity)).le
  have hS_prod_nonneg : 0 ≤ ∏ x ∈ S, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hR_prod_nonneg : 0 ≤ ∏ x ∈ R, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hprod_le : (2 : ℚ) ≤ (129 / 128 : ℚ) * (89 / 72) * ∏ x ∈ S, gRat (x : ℚ) := by
    have h1 : (2 : ℚ) ≤ (129 / 128 : ℚ) *
        ((∏ x ∈ S, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x)) *
          ∏ x ∈ R, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x)) := by
      rw [htwo_eq]
      exact mul_le_mul_of_nonneg_right h2_le (mul_nonneg hS_prod_nonneg hR_prod_nonneg)
    have h2 : (∏ x ∈ S, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x)) *
        (∏ x ∈ R, (1 + (1 : ℚ) / (x : ℚ) ^ n.factorization x)) ≤
        (∏ x ∈ S, gRat (x : ℚ)) * (89 / 72) := by
      rw [hS_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hR_le (Finset.prod_nonneg fun _ _ => by positivity)).trans hO_le)
        hSg_nonneg
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    linarith
  have hSe_card : (S.erase p).card = 3 := by rw [Finset.card_erase_of_mem hpS, hS4]
  obtain ⟨a, b, c, hab, hbc, hSe_eq⟩ := sorted_three_of_card_three hSe_card
  have hS_prod : ∏ x ∈ S, gRat (x : ℚ) = gRat (p : ℚ) * (gRat (a : ℚ) * gRat (b : ℚ) * gRat (c : ℚ)) := by
    have hSp : insert p (S.erase p) = S := Finset.insert_erase hpS
    rw [← hSp, Finset.prod_insert (Finset.notMem_erase p S), hSe_eq]
    have ha_ne_b : a ≠ b := hab.ne
    have ha_ne_c : a ≠ c := (hab.trans hbc).ne
    have hb_ne_c : b ≠ c := hbc.ne
    rw [Finset.prod_insert (by simp [ha_ne_b, ha_ne_c]),
      Finset.prod_insert (by simp [hb_ne_c]), Finset.prod_singleton]
    ring
  have haS : a ∈ S := by
    have : a ∈ S.erase p := by rw [hSe_eq]; simp
    exact Finset.erase_subset p S this
  have hbS : b ∈ S := by
    have : b ∈ S.erase p := by rw [hSe_eq]; simp
    exact Finset.erase_subset p S this
  have hcS : c ∈ S := by
    have : c ∈ S.erase p := by rw [hSe_eq]; simp
    exact Finset.erase_subset p S this
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
  have haP : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp haS).1
  have hbP : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hbS).1
  have hcP : c.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hcS).1
  have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpS).2.1
  have ha2 : a ≠ 2 := (Finset.mem_filter.mp haS).2.1
  have hb2 : b ≠ 2 := (Finset.mem_filter.mp hbS).2.1
  have hc2 : c ≠ 2 := (Finset.mem_filter.mp hcS).2.1
  have ha3 : 3 ≤ a := by have := haP.two_le; omega
  have hq_not_S : q ∉ S := fun hqS => Finset.disjoint_left.mp hdisj hqS hqR
  have haq : a ≠ q := fun h => hq_not_S (h ▸ haS)
  have hbq : b ≠ q := fun h => hq_not_S (h ▸ hbS)
  have hcq : c ≠ q := fun h => hq_not_S (h ▸ hcS)
  have h2qp : 2 * q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hpq
  have hg_upper : ∀ {p0 a0 b0 c0 : ℕ},
      3 ≤ a0 → a0 ≤ a → 3 ≤ b0 → b0 ≤ b → 3 ≤ c0 → c0 ≤ c → 3 ≤ p0 → p0 ≤ p →
      (129 / 128 : ℚ) * (89 / 72) * (gRat (p0 : ℚ) * (gRat (a0 : ℚ) * gRat (b0 : ℚ) * gRat (c0 : ℚ))) < 2 →
      False := by
    intro p0 a0 b0 c0 ha0 ha_le hb0 hb_le hc0 hc_le hp0 hp_le hnum
    have hga : gRat (a : ℚ) ≤ gRat (a0 : ℚ) :=
      gRat_antitone (by exact_mod_cast ha0) (by exact_mod_cast ha_le)
    have hgb : gRat (b : ℚ) ≤ gRat (b0 : ℚ) :=
      gRat_antitone (by exact_mod_cast hb0) (by exact_mod_cast hb_le)
    have hgc : gRat (c : ℚ) ≤ gRat (c0 : ℚ) :=
      gRat_antitone (by exact_mod_cast hc0) (by exact_mod_cast hc_le)
    have hgp : gRat (p : ℚ) ≤ gRat (p0 : ℚ) :=
      gRat_antitone (by exact_mod_cast hp0) (by exact_mod_cast hp_le)
    have hga0 : 0 ≤ gRat (a : ℚ) := (gRat_pos (by have := haP.pos; positivity)).le
    have hgb0 : 0 ≤ gRat (b : ℚ) := (gRat_pos (by have := hbP.pos; positivity)).le
    have hgc0 : 0 ≤ gRat (c : ℚ) := (gRat_pos (by have := hcP.pos; positivity)).le
    have hgp0 : 0 ≤ gRat (p : ℚ) := (gRat_pos (by have := hpP.pos; positivity)).le
    have hgb0' : 0 ≤ gRat (b0 : ℚ) := (gRat_pos (by positivity)).le
    have hgc0' : 0 ≤ gRat (c0 : ℚ) := (gRat_pos (by positivity)).le
    have hbc_le : gRat (b : ℚ) * gRat (c : ℚ) ≤ gRat (b0 : ℚ) * gRat (c0 : ℚ) :=
      mul_le_mul hgb hgc hgc0 hgb0'
    have habc_le : gRat (a : ℚ) * gRat (b : ℚ) * gRat (c : ℚ) ≤
        gRat (a0 : ℚ) * gRat (b0 : ℚ) * gRat (c0 : ℚ) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul hga hbc_le (mul_nonneg hgb0 hgc0) (gRat_pos (by positivity)).le
    have hpabc_le : gRat (p : ℚ) * (gRat (a : ℚ) * gRat (b : ℚ) * gRat (c : ℚ)) ≤
        gRat (p0 : ℚ) * (gRat (a0 : ℚ) * gRat (b0 : ℚ) * gRat (c0 : ℚ)) :=
      mul_le_mul hgp habc_le (mul_nonneg (mul_nonneg hga0 hgb0) hgc0) (gRat_pos (by positivity)).le
    rw [hS_prod] at hprod_le
    linarith
  by_cases hq_eq5 : q = 5
  · subst hq_eq5
    have hb4 : b ≠ 4 := fun h => by rw [h] at hbP; exact absurd hbP (by decide)
    have hb6 : b ≠ 6 := fun h => by rw [h] at hbP; exact absurd hbP (by decide)
    have hb7 : 7 ≤ b := by omega
    have hc8 : c ≠ 8 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
    have hc9 : c ≠ 9 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
    have hc10 : c ≠ 10 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
    have hc11 : 11 ≤ c := by omega
    have hp9 : 9 ≤ p := by omega
    have hp19 : 19 ≤ p := by
      rcases hpq with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have hkne1 : k ≠ 1 := fun h => by
        have hp_eq9 : p = 9 := by omega
        rw [hp_eq9] at hpP
        exact absurd hpP (by decide)
      omega
    exact hg_upper (by omega) ha3 (by omega) hb7 (by omega) hc11 (by omega) hp19
      (by dsimp [gRat]; norm_num)
  · by_cases hq_eq7 : q = 7
    · subst hq_eq7
      have hb4 : b ≠ 4 := fun h => by rw [h] at hbP; exact absurd hbP (by decide)
      have hb5 : 5 ≤ b := by omega
      have hc6 : c ≠ 6 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
      have hc8 : c ≠ 8 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
      have hc9 : c ≠ 9 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
      have hc10 : c ≠ 10 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
      have hc11 : 11 ≤ c := by omega
      have hp13 : 13 ≤ p := by omega
      exact hg_upper (by omega) ha3 (by omega) hb5 (by omega) hc11 (by omega) hp13
        (by dsimp [gRat]; norm_num)
    · have hq6 : q ≠ 6 := fun h => by rw [h] at hqP; exact absurd hqP (by decide)
      have hq8 : q ≠ 8 := fun h => by rw [h] at hqP; exact absurd hqP (by decide)
      have hq9 : q ≠ 9 := fun h => by rw [h] at hqP; exact absurd hqP (by decide)
      have hq10 : q ≠ 10 := fun h => by rw [h] at hqP; exact absurd hqP (by decide)
      have hq11 : 11 ≤ q := by omega
      have hb4 : b ≠ 4 := fun h => by rw [h] at hbP; exact absurd hbP (by decide)
      have hb5 : 5 ≤ b := by omega
      have hc6 : c ≠ 6 := fun h => by rw [h] at hcP; exact absurd hcP (by decide)
      have hc7 : 7 ≤ c := by omega
      have hp21 : 21 ≤ p := by omega
      have hp23 : p ≠ 23 := by
        intro h23
        rw [h23] at hpq
        have hle := Nat.le_of_dvd (by decide) hpq
        have hq12 : q ≠ 12 := fun h => by rw [h] at hqP; exact absurd hqP (by decide)
        have hq11_eq : q = 11 := by omega
        rw [hq11_eq] at hpq
        exact absurd hpq (by decide)
      have hp21' : p ≠ 21 := fun h => by rw [h] at hpP; exact absurd hpP (by decide)
      have hp22 : p ≠ 22 := fun h => by rw [h] at hpP; exact absurd hpP (by decide)
      have hp24 : p ≠ 24 := fun h => by rw [h] at hpP; exact absurd hpP (by decide)
      have hp25 : p ≠ 25 := fun h => by rw [h] at hpP; exact absurd hpP (by decide)
      have hp26 : p ≠ 26 := fun h => by rw [h] at hpP; exact absurd hpP (by decide)
      have hp27 : p ≠ 27 := fun h => by rw [h] at hpP; exact absurd hpP (by decide)
      have hp28 : p ≠ 28 := fun h => by rw [h] at hpP; exact absurd hpP (by decide)
      have hp29 : 29 ≤ p := by omega
      exact hg_upper (by omega) ha3 (by omega) hb5 (by omega) hc7 (by omega) hp29
        (by dsimp [gRat]; norm_num)

private theorem one_sub_pow_of_sq_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 0)
    (m : ℕ) : (1 - a) ^ m = 1 - (m : R) * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1 - (m : R) * a) * (1 - a) = 1 - ((m : R) + 1) * a + (m : R) * a ^ 2 := by ring
      _ = 1 - ((m : R) + 1) * a := by rw [ha, mul_zero, add_zero]

private theorem not_dvd_exp_of_val_eq_one {q r e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (_he : e ≠ 0) (hval : (1 + r ^ e).factorization q = 1) : ¬ q ∣ e := by
  have : Fact q.Prime := ⟨hq⟩
  intro hqe
  obtain ⟨m, rfl⟩ := hqe
  have hqdvd : q ∣ 1 + r ^ (q * m) := Nat.dvd_of_factorization_pos (by omega)
  have hrm : q ∣ r ^ m + 1 := by
    apply (ZMod.natCast_eq_zero_iff (r ^ m + 1) q).mp
    have h0 : ((1 + r ^ (q * m) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
    push_cast at h0 ⊢
    rw [mul_comm, pow_mul, ZMod.pow_card] at h0
    linear_combination h0
  have hnqrm : ¬ q ∣ r ^ m := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hrm)
  have hv := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hrm hnqrm (hq.odd_of_ne_two hq2)
  rw [one_pow, ← pow_mul, mul_comm m q] at hv
  have hv_pos : 1 ≤ padicValNat q (r ^ m + 1) := by
    rw [← Nat.factorization_def _ hq]
    exact hq.factorization_pos_of_dvd (by positivity) hrm
  rw [padicValNat.self hq.one_lt] at hv
  have hval' : padicValNat q (r ^ (q * m) + 1) = 1 := by
    rw [← Nat.factorization_def _ hq, add_comm]
    exact hval
  omega

private theorem not_wieferich_of_val_eq_one {q r e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hval : (1 + r ^ e).factorization q = 1) : ¬ r ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  intro hwief
  have hqdvd : q ∣ 1 + r ^ e := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨k, hk⟩ := hqdvd
  let a : ZMod (q ^ 2) := (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))
  have ha2 : a ^ 2 = 0 := by
    dsimp [a]
    have hq2' : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff (q ^ 2) (q ^ 2)).mpr dvd_rfl
    calc
      ((q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))) ^ 2 = (q : ZMod (q ^ 2)) ^ 2 * (k : ZMod (q ^ 2)) ^ 2 := by ring
      _ = 0 := by rw [hq2', zero_mul]
  have hr_eq : (r : ZMod (q ^ 2)) ^ e = -(1 - a) := by
    have hc : ((1 + r ^ e : ℕ) : ZMod (q ^ 2)) = ((q * k : ℕ) : ZMod (q ^ 2)) :=
      congrArg (Nat.cast (R := ZMod (q ^ 2))) hk
    push_cast at hc
    change 1 + (r : ZMod (q ^ 2)) ^ e = a at hc
    linear_combination hc
  have hev : Even (q - 1) := by
    have hodd : Odd q := hq.odd_of_ne_two hq2
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  have hlhs : ((r : ZMod (q ^ 2)) ^ e) ^ (q - 1) = 1 + a := by
    rw [hr_eq, hev.neg_pow, one_sub_pow_of_sq_zero ha2 (q - 1)]
    have hqa : (q : ZMod (q ^ 2)) * a = 0 := by
      dsimp [a]
      have hq2' : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
        rw [← Nat.cast_pow]
        exact (ZMod.natCast_eq_zero_iff (q ^ 2) (q ^ 2)).mpr dvd_rfl
      calc
        (q : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))) =
            (q : ZMod (q ^ 2)) ^ 2 * (k : ZMod (q ^ 2)) := by ring
        _ = 0 := by rw [hq2', zero_mul]
    have hq1 : ((q - 1 : ℕ) : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) - 1 := by
      have h1q : 1 ≤ q := hq.one_lt.le
      exact_mod_cast Nat.cast_sub h1q
    rw [hq1]
    calc
      1 - ((q : ZMod (q ^ 2)) - 1) * a = 1 - (q : ZMod (q ^ 2)) * a + a := by ring
      _ = 1 + a := by rw [hqa, sub_zero]
  have hrhs : ((r : ZMod (q ^ 2)) ^ e) ^ (q - 1) = 1 := by
    have hmod : (r : ZMod (q ^ 2)) ^ (q - 1) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hwief
    rw [← pow_mul, mul_comm e (q - 1), pow_mul, hmod, one_pow]
  have ha0 : a = 0 := by linear_combination hlhs.symm.trans hrhs
  have hq2dvd : q ^ 2 ∣ 1 + r ^ e := by
    rw [hk]
    apply (ZMod.natCast_eq_zero_iff (q * k) (q ^ 2)).mp
    push_cast
    exact ha0
  have hge2 : 2 ≤ (1 + r ^ e).factorization q :=
    (hq.pow_dvd_iff_le_factorization (by positivity)).mp hq2dvd
  omega

def H1 : Prop := ∃ Qrep : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    5 ≤ S.card → 2 ≤ R.card → 7 ≤ n.factorization 2 →
    S.card + R.card ≤ n.factorization 2 + 1 →
    ∀ q ∈ R, 5 ≤ q → n.factorization q = 2 →
      (∃ p ∈ S, 2 * q ∣ p + 1 ∧ (p + 1).factorization q = 1 ∧
        ∃ r ∈ R, r ≠ q ∧ 2 ≤ n.factorization r ∧ 2 * q ∣ 1 + r ^ (n.factorization r) ∧
          (1 + r ^ (n.factorization r)).factorization q = 1 ∧
          ¬ q ∣ n.factorization r ∧
          ¬ r ^ (q - 1) ≡ 1 [MOD q ^ 2] ∧
          (∀ x ∈ n.primeFactors, x ≠ p → x ≠ r → ¬ q ∣ 1 + x ^ (n.factorization x))) →
      q ≤ Qrep

def H2 : Prop := ∃ Qrep : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    5 ≤ S.card → 2 ≤ R.card → 7 ≤ n.factorization 2 →
    S.card + R.card ≤ n.factorization 2 + 1 →
    ∀ q ∈ R, 5 ≤ q → 3 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ∣ p + 1) →
      (∃ r ∈ R, r ≠ q ∧ 2 ≤ n.factorization r ∧ 2 * q ∣ 1 + r ^ (n.factorization r) ∧
        (1 + r ^ (n.factorization r)).factorization q +
          ∑ p ∈ S, (p + 1).factorization q ≤ n.factorization q) →
      q ≤ Qrep

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩
  refine ⟨max Q₁ Q₂, fun n hn => ?_⟩
  dsimp only
  intro hS4 hR2 h7 hbud q hqR hq5 hqfac ⟨p, hpS, hpq⟩ ⟨r, hrR, hrq, hr2, hrq_dvd, hsum_le⟩
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hS5 : 5 ≤ S.card := by
    by_contra hlt
    have h4eq : S.card = 4 := by omega
    exact not_card_S_eq_four hn h4eq h7 hqR hq5 hpS hpq
  by_cases hq_eq2 : n.factorization q = 2
  · obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hqR
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hqdvd_p : q ∣ p + 1 := dvd_trans (dvd_mul_left q 2) hpq
    have hqdvd_r : q ∣ 1 + r ^ n.factorization r := dvd_trans (dvd_mul_left q 2) hrq_dvd
    have hp_val_pos : 1 ≤ (p + 1).factorization q :=
      hqp.factorization_pos_of_dvd (by positivity) hqdvd_p
    have hr_val_pos : 1 ≤ (1 + r ^ n.factorization r).factorization q :=
      hqp.factorization_pos_of_dvd (by positivity) hqdvd_r
    have hp_sum : (p + 1).factorization q ≤ ∑ y ∈ S, (y + 1).factorization q :=
      Finset.single_le_sum (f := fun y => (y + 1).factorization q) (fun _ _ => Nat.zero_le _) hpS
    have hr_val1 : (1 + r ^ n.factorization r).factorization q = 1 := by omega
    have hp_val1 : (p + 1).factorization q = 1 := by omega
    have hndvd_e : ¬ q ∣ n.factorization r :=
      not_dvd_exp_of_val_eq_one hqp hq2 (by omega) hr_val1
    have hnwief : ¬ r ^ (q - 1) ≡ 1 [MOD q ^ 2] :=
      not_wieferich_of_val_eq_one hqp hq2 hr_val1
    have hno_other : ∀ x ∈ n.primeFactors, x ≠ p → x ≠ r → ¬ q ∣ 1 + x ^ n.factorization x := by
      intro x hx hxp hxr hqdvd_x
      obtain ⟨hn_pos, hsum_udiv⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
      have hprod : ∏ y ∈ n.primeFactors, (1 + y ^ n.factorization y) = 2 * n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne']
        exact hsum_udiv
      have hfac_2n : (2 * n).factorization q = n.factorization q := by
        rw [Nat.factorization_mul (by decide) hn_pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h =>
            hq2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hqp.ne_one)), zero_add]
      have hfac_prod : (∏ y ∈ n.primeFactors, (1 + y ^ n.factorization y)).factorization q =
          ∑ y ∈ n.primeFactors, (1 + y ^ n.factorization y).factorization q := by
        rw [Nat.factorization_prod (fun y _ => by positivity), Finsupp.finsetSum_apply]
      have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hpS).1
      have hp_e1 : n.factorization p = 1 := (Finset.mem_filter.mp hpS).2.2
      have hr_pf : r ∈ n.primeFactors := (Finset.mem_filter.mp hrR).1
      have hpr_ne : p ≠ r := fun h => (Finset.mem_filter.mp hrR).2.2 (h ▸ hp_e1)
      have hx_val_pos : 1 ≤ (1 + x ^ n.factorization x).factorization q :=
        hqp.factorization_pos_of_dvd (by positivity) hqdvd_x
      have hp_val_one : (1 + p ^ n.factorization p).factorization q = 1 := by
        rw [hp_e1, pow_one, add_comm 1 p]
        exact hp_val1
      let T : Finset ℕ := {p, r, x}
      have hTsub : T ⊆ n.primeFactors := by
        intro y hy
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have hTsum : ∑ y ∈ T, (1 + y ^ n.factorization y).factorization q =
          (1 + p ^ n.factorization p).factorization q +
            ((1 + r ^ n.factorization r).factorization q +
              (1 + x ^ n.factorization x).factorization q) := by
        dsimp [T]
        rw [Finset.sum_insert (by simp [hpr_ne, hxp.symm]),
          Finset.sum_insert (by simp [hxr.symm]), Finset.sum_singleton]
      have hle_tot : ∑ y ∈ T, (1 + y ^ n.factorization y).factorization q ≤ n.factorization q := by
        calc
          ∑ y ∈ T, (1 + y ^ n.factorization y).factorization q ≤
              ∑ y ∈ n.primeFactors, (1 + y ^ n.factorization y).factorization q :=
            Finset.sum_le_sum_of_subset hTsub
          _ = n.factorization q := by rw [← hfac_prod, hprod, hfac_2n]
      omega
    exact (hQ₁ n hn hS5 hR2 h7 hbud q hqR hq5 hq_eq2
      ⟨p, hpS, hpq, hp_val1, r, hrR, hrq, hr2, hrq_dvd, hr_val1, hndvd_e, hnwief, hno_other⟩).trans
      (le_max_left _ _)
  · have hq3 : 3 ≤ n.factorization q := by omega
    exact (hQ₂ n hn hS5 hR2 h7 hbud q hqR hq5 hq3 ⟨p, hpS, hpq⟩
      ⟨r, hrR, hrq, hr2, hrq_dvd, hsum_le⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1
