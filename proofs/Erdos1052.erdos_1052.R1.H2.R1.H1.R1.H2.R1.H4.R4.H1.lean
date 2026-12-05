import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.H1: n unitary perfect, z the only odd prime with
-- z^2 | n, 7 <= z < 89, a = padicValNat 2 n odd and a >= 10.  This case is impossible, so any bound works.
--
-- Argument.  As a is odd, 3 divides 2^a + 1, so 3 is a simple prime of n and no simple prime p has 3 | p + 1.
-- Graham's path weights (master_gen of the parent files) bound the abundancy by the product of the weights
-- of the leaves.  The weight estimate three_top_core of the reduction file (private there, so its proof is
-- adapted here as odd_core) uses the weight 8/6 at the Mersenne leaf 7; here 7 gets the weight 64/51 and 13
-- the weight 56/51: a simple prime p with 7 | p + 1 is 13 or at least 41, and one with 13 | p + 1 is at least
-- 103.  This leaves the z-leaves (primes q with q + 1 = 2^k z^j) the budget 11/10 instead of 311/300, and the
-- leaf tables below (fiber_bound and zleaf_bound of the parent files) stay within it for every prime z with
-- 11 <= z < 89.  For z = 7 the prime 7 is not simple, its weight is 1, and the budget is 138/100.

namespace S1E1052OddZ

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Adapted from three_top_core in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.lean
-- (there with the weight 8/6 at 7 and the budget 311/300).
theorem odd_core {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (h3 : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (b7 M : ℚ) (hb7 : 1 ≤ b7) (h7P : 7 ∈ P → 64 / 51 ≤ b7 ∧ b7 ≤ 4 / 3)
    (hM : 1025 / 1024 * ((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) < 2)
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M) : False := by
  classical
  let β : ℕ → ℚ := fun q => if q = 3 then 4 / 3 else if q = 7 then b7 else
    if q = 13 then 56 / 51 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ3 : β 3 = 4 / 3 := by simp [β]
  have hβ7 : β 7 = b7 := by simp [β]
  have hβ13 : β 13 = 56 / 51 := by simp [β]
  have hβB : ∀ q : ℕ, q ≠ 3 → q ≠ 7 → q ≠ 13 → β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q h3 h7 h13 => by simp [β, h3, h7, h13]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp3 : p = 3
    · subst hp3
      rw [hβ3]
      norm_num
    by_cases hp7 : p = 7
    · subst hp7
      rw [hβ7]
      obtain ⟨h1, h2⟩ := h7P hp
      constructor
      · have e : 1 + 1 / ((7 : ℕ) : ℚ) = 8 / 7 := by norm_num
        rw [e]
        linarith
      · have e : (((7 : ℕ) : ℚ) + 1) / (((7 : ℕ) : ℚ) - 1) = 4 / 3 := by norm_num
        rw [e]
        exact h2
    by_cases hp13 : p = 13
    · subst hp13
      rw [hβ13]
      norm_num
    · rw [hβB p hp3 hp7 hp13]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E β hB
    (fun p hp c hc hcd _ hne => by
      have hpp := (hP p hp).1
      have hup := (hB p hp).2
      by_cases hc3 : c = 3
      · subst hc3
        exact absurd hcd (h3 p hp)
      by_cases hc7 : c = 7
      · subst hc7
        have hb := (h7P hc).1
        rw [hβ7]
        by_cases hp13 : p = 13
        · subst hp13
          rw [hβ13]
          have e : (1 + 1 / ((7 : ℕ) : ℚ)) * (56 / 51) = 64 / 51 := by norm_num
          rw [e]
          exact hb
        · have far : 41 ≤ p := by
            by_contra! small
            obtain ⟨j, hj⟩ := hcd
            have near : j < 6 := by omega
            have key := (by decide +kernel :
              ∀ i : Fin 6, (7 * i.val - 1).Prime → 7 * i.val - 1 = 13) ⟨j, near⟩
            have hpr : (7 * (⟨j, near⟩ : Fin 6).val - 1).Prime := by
              simpa only [← hj, Nat.add_sub_cancel] using hpp
            have e13 : 7 * j - 1 = 13 := key hpr
            exact hp13 (by omega)
          refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 41) (by norm_num) far hup ?_
          have e : (1 + 1 / ((7 : ℕ) : ℚ)) * ((((41 : ℕ) : ℚ) + 1) / (((41 : ℕ) : ℚ) - 1)) = 6 / 5 := by
            norm_num
          rw [e]
          linarith
      by_cases hc13 : c = 13
      · subst hc13
        rw [hβ13]
        have far : 103 ≤ p := by
          by_contra! small
          obtain ⟨j, hj⟩ := hcd
          have near : j < 8 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 8, ¬ (13 * i.val - 1).Prime) ⟨j, near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using hpp)
        refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 103) (by norm_num) far hup ?_
        norm_num
      · exact absurd (hβB c hc3 hc7 hc13) hne)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hrest := hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k))
    ((Finset.filter_subset _ _).trans hLP)
    (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
  have hrest' : (K' : ℚ) / K * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hKr0) hrest
    exact Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq => (hB q (hLP (Finset.mem_filter.mp hq).1)).2)
  have hmers : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1,
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩) ?_
    rw [hβ3, hβ7, hβB 31 (by norm_num) (by norm_num) (by norm_num),
      hβB 127 (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨by norm_num, hb7, by norm_num, by norm_num⟩
  have hvals : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) =
      (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    rw [hβ3, hβ7, hβB 31 (by norm_num) (by norm_num) (by norm_num),
      hβB 127 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hvals] at hmers
  have hb70 : (0 : ℚ) ≤ (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    have hb : (0 : ℚ) ≤ b7 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) (by norm_num))
      (by norm_num)) (by norm_num)
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hL1 : (K' : ℚ) / K * ∏ q ∈ L, β q ≤
      (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M := by
    rw [← hsplit]
    calc (K' : ℚ) / K * ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ (K' : ℚ) / K * (((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
      _ = (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * ((K' : ℚ) / K *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M :=
          mul_le_mul_of_nonneg_left hrest' hb70
  have hfin : (2 : ℚ) ≤ 1025 / 1024 *
      ((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hT hL1 (mul_nonneg hKr0
      (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
  exact absurd hfin (not_le.mpr hM)

-- Adapted from le_nine_three_top in the same reduction file: from the unitary perfect number to odd_core.
theorem odd_top {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (b7 M : ℚ) (hb7 : 1 ≤ b7) (h7z : z ≠ 7 → 64 / 51 ≤ b7 ∧ b7 ≤ 4 / 3)
    (hM : 1025 / 1024 * ((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) < 2)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M)
    (hodd : padicValNat 2 n % 2 = 1) (hm10 : 10 ≤ padicValNat 2 n) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hodd hm10
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (7 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / (z : ℚ) ^ 2 * (z : ℚ) ^ n.factorization z ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    nlinarith
  have h3N : 3 ∉ ({z} : Finset ℕ) := fun h' => by
    have := Finset.mem_singleton.mp h'
    omega
  obtain ⟨-, -, -, S4, -, -, -, -⟩ := facts hP hK E
  have h3d : 3 ∣ 2 ^ n.factorization 2 + 1 := three_dvd_two_pow_add_one hodd
  refine odd_core (N := {z}) hP hK (pow_pos hz.pos _) E hm10
    (fun p hp => S4 3 Nat.prime_three (by norm_num) h3N h3d p hp) b7 M hb7 ?_ hM
    (fun L hLP hL => ?_)
  · intro h7
    refine h7z ?_
    rintro rfl
    exact (Finset.mem_filter.mp h7).2 (Finset.mem_singleton_self 7)
  · have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))

-- The z-leaves: a finite set X of listed leaves, the leaves 2^k u - 1, and the leaves with z^2 | q + 1.
theorem zmass_split {z u : ℕ} (hz4 : 4 ≤ z) (hu : 3 ≤ u) (X L : Finset ℕ)
    (hX : ∀ x ∈ X, 2 ≤ x)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hone : ∀ q ∈ L, ∀ k, 1 ≤ k → q + 1 = 2 ^ k * z →
      q ∈ X ∨ ∃ k', 1 ≤ k' ∧ q + 1 = 2 ^ k' * u) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * ((u : ℚ) / ((u : ℚ) - 2)) *
        ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  classical
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hL q hq).1
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq => (hL q hq).2
  choose! K J hKJ using hform
  have hB1 : ∀ x : ℕ, 2 ≤ x → (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hnn : ∀ S : Finset ℕ, S ⊆ L → (0 : ℚ) ≤ ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    fun S hS => Finset.prod_nonneg fun q hq => B_nonneg (hLp q (hS hq)).one_lt.le
  have sA := Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ X)
    (fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
  have s1 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q ∈ X))
    (fun q => J q = 1) (fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
  have hRL : L.filter (fun q => ¬ q ∈ X) ⊆ L := Finset.filter_subset _ _
  have hA : ∏ q ∈ L.filter (fun q => q ∈ X), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod_of_subset_of_one_le
      (f := fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => B_nonneg (hLp q (Finset.mem_filter.mp hq).1).one_lt.le)
      (fun x hx _ => hB1 x (hX x hx))
  have hb2 := zleaf_bound (z := z) hz4 2 (by norm_num)
    ((L.filter (fun q => ¬ q ∈ X)).filter (fun q => ¬ J q = 1))
    (fun q hq => by
      obtain ⟨hqR, hJ⟩ := Finset.mem_filter.mp hq
      obtain ⟨hk, hj, he⟩ := hKJ q (hRL hqR)
      exact ⟨K q, J q, hk, by omega, he⟩)
  have hb1 : ∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => J q = 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
    refine fiber_bound hu _ (fun q hq => ?_)
    obtain ⟨hqR, hJ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hqX⟩ := Finset.mem_filter.mp hqR
    obtain ⟨hk, hj, he⟩ := hKJ q hqL
    rw [hJ, pow_one] at he
    rcases hone q hqL (K q) hk he with h | h
    · exact absurd h hqX
    · exact h
  have hPX0 : (0 : ℚ) ≤ ∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (hX x hx))
  have hu0 : (0 : ℚ) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
    have hu' : (3 : ℚ) ≤ u := by exact_mod_cast hu
    exact div_nonneg (by linarith) (by linarith)
  rw [← sA, ← s1]
  calc (∏ q ∈ L.filter (fun q => q ∈ X), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ((∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => J q = 1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => ¬ J q = 1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)))
      ≤ (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) *
        (((u : ℚ) / ((u : ℚ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))) :=
        mul_le_mul hA (mul_le_mul hb1 hb2
          (hnn _ ((Finset.filter_subset _ _).trans hRL)) hu0)
          (mul_nonneg (hnn _ ((Finset.filter_subset _ _).trans hRL))
            (hnn _ ((Finset.filter_subset _ _).trans hRL))) hPX0
    _ = _ := by ring

theorem fiber_shift {q k z K0 u : ℕ} (hu : u = 2 ^ K0 * z) (hge : K0 < k)
    (he : q + 1 = 2 ^ k * z) : ∃ k', 1 ≤ k' ∧ q + 1 = 2 ^ k' * u := by
  refine ⟨k - K0, by omega, ?_⟩
  have hk : k = (k - K0) + K0 := by omega
  rw [hu, he, ← mul_assoc, ← pow_add, ← hk]

-- The leaves 2^k z - 1 with k <= K0 are checked one by one (hdec); the others are leaves 2^k' u - 1.
theorem zmass_table {z K0 u : ℕ} (hz4 : 4 ≤ z) (hu3 : 3 ≤ u) (hu : u = 2 ^ K0 * z)
    (X L : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x)
    (hdec : ∀ i : Fin (K0 + 1), 1 ≤ i.val → (2 ^ i.val * z - 1).Prime → 2 ^ i.val * z - 1 ∈ X)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * ((u : ℚ) / ((u : ℚ) - 2)) *
        ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  refine zmass_split hz4 hu3 X L hX hL (fun q hq k hk he => ?_)
  rcases Nat.lt_or_ge K0 k with hgt | hle
  · exact Or.inr (fiber_shift hu hgt he)
  · left
    have e : 2 ^ k * z - 1 = q := by omega
    have hpr : (2 ^ k * z - 1).Prime := by
      rw [e]
      exact (hL q hq).1
    have hmem : 2 ^ k * z - 1 ∈ X := hdec ⟨k, by omega⟩ hk hpr
    rw [e] at hmem
    exact hmem

theorem zmass_fin {z K0 u : ℕ} {M : ℚ} (hz4 : 4 ≤ z) (hu3 : 3 ≤ u) (hu : u = 2 ^ K0 * z)
    (X : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x)
    (hdec : ∀ i : Fin (K0 + 1), 1 ≤ i.val → (2 ^ i.val * z - 1).Prime → 2 ^ i.val * z - 1 ∈ X)
    (hnum : (1 + 1 / (z : ℚ) ^ 2) * ((∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) *
      ((u : ℚ) / ((u : ℚ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))) ≤ M)
    (L : Finset ℕ) (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M :=
  (mul_le_mul_of_nonneg_left (zmass_table hz4 hu3 hu X L hX hdec hL) (by positivity)).trans hnum

-- For z >= 29 no table is needed.
theorem zmass_big {z : ℕ} (hz : 29 ≤ z) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 11 / 10 := by
  have h := zmass_split (z := z) (u := z) (by omega) (by omega) ∅ L (by simp) hL
    (fun q hq k hk he => Or.inr ⟨k, hk, he⟩)
  rw [Finset.prod_empty, one_mul] at h
  have hzq : (29 : ℚ) ≤ z := by exact_mod_cast hz
  have hsq : (841 : ℚ) ≤ (z : ℚ) ^ 2 := by nlinarith [hzq]
  have h1 : (z : ℚ) / ((z : ℚ) - 2) ≤ 29 / 27 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) ≤ 841 / 838 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 : 1 + 1 / (z : ℚ) ^ 2 ≤ 842 / 841 := by
    have : 1 / (z : ℚ) ^ 2 ≤ 1 / 841 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hL q hq).1.one_lt.le
  have h20 : (0 : ℚ) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) := div_nonneg (by positivity) (by linarith)
  calc (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))
      ≤ 842 / 841 * (29 / 27 * (841 / 838)) :=
        mul_le_mul h3 (h.trans (mul_le_mul h1 h2 h20 (by norm_num))) hprod0 (by norm_num)
    _ ≤ 11 / 10 := by norm_num

theorem small_cases {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 29) :
    z = 7 ∨ z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
  interval_cases z <;> first | omega | exact absurd hz (by norm_num)

theorem odd_all {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (h7 : 7 ≤ z)
    (hz89 : z < 89) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hodd : padicValNat 2 n % 2 = 1) (hm : 10 ≤ padicValNat 2 n) : False := by
  rcases Nat.lt_or_ge z 29 with hlt | hge
  · obtain rfl | rfl | rfl | rfl | rfl | rfl := small_cases hz h7 hlt
    · exact odd_top h hz (by norm_num) hS 1 (138 / 100) (by norm_num)
        (fun hne => absurd rfl hne) (by norm_num)
        (zmass_fin (z := 7) (K0 := 3) (u := 56) (by norm_num) (by norm_num) (by norm_num) {13}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 11) (K0 := 5) (u := 352) (by norm_num) (by norm_num) (by norm_num) {43}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 13) (K0 := 2) (u := 52) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 17) (K0 := 1) (u := 34) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 19) (K0 := 2) (u := 76) (by norm_num) (by norm_num) (by norm_num) {37}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 23) (K0 := 1) (u := 46) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) hodd hm
  · exact odd_top h hz h7 hS (64 / 51) (11 / 10) (by norm_num)
      (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num) (zmass_big hge) hodd hm

end S1E1052OddZ

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4.H1 := by
  refine ⟨0, fun n hn z hz h7 _ hS _ _ _ _ _ _ _ _ _ _ _ _ hm hodd hz89 _ => ?_⟩
  exact (S1E1052OddZ.odd_all hn hz h7 hz89 hS (Nat.odd_iff.mp hodd) hm).elim
