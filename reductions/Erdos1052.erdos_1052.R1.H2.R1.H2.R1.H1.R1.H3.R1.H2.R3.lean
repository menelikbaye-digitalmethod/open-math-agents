import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-! For a fixed repeated prime in a universal finite range, bound separately the simple prime
divisors supplied by the power of two and by the repeated odd prime powers. Every largest simple
prime must come from one of those two sources. Bounded rank then gives finitely many candidates.
The thin-kernel estimates below are from the merged 223-family reduction (Erdos1052C16 and its
cited prerequisites). The bounded-rank argument is from the merged R2.H1.R1, UnitaryCoreAudit. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)


theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩


theorem T223y {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1) (hsq : ¬ 223 * 223 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 223 ∨ 479 ≤ r)
    (h1783 : p ≠ 1783) : 213633 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 9 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 9 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 223 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h1783 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 223 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega


theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith


theorem fiber3 {u : ℕ} (hu : 3 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1
        omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring


theorem nleaf3 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber3 (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]


theorem xw_le {u c : ℕ} (hc : 2 ≤ c) (hu : c ≤ u) :
    (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have huq : (c : ℚ) ≤ u := by exact_mod_cast hu
  have h1 : 4 / (3 * (u : ℚ) - 4) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
    have e : 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) =
        4 * (c : ℚ) / ((3 * (c : ℚ) - 4) * u) := by
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  split_ifs
  · exact h1
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith


theorem mersenne_bound11 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      β 8191 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemT i (Finset.mem_filter.mp hi).1).1).1.le)
      (fun i hi _ => by rw [Finset.mem_singleton.mp hi]; exact h8)
    rwa [Finset.prod_singleton] at h
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by linarith))
    (mul_nonneg hnnA hnnB) hM


theorem masterU {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith


theorem T8191z {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    p = 16381 ∨ p = 262111 ∨ 524223 ≤ p := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hn1, hn2, hlt⟩ := hcon
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 5 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 5 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 8191 * 2 ^ e - 1 := by omega
    clear hj hd hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp hn1 hn2 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 8191 * 2 ^ e * k, by rw [hj]; ring⟩
    have hr21 := hmin r hr hr2 hrp
    have h1 : 2100 ≤ 2 ^ e * (r * k) :=
      le_trans hr21 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega


theorem T16381z {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 1048383 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 5 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 5 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 16381 * 2 ^ e - 1 := by omega
    clear hj hd hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 16381 * 2 ^ e * k, by rw [hj]; ring⟩
    have hr21 := hmin r hr hr2 hrp
    have h1 : 2100 ≤ 2 ^ e * (r * k) :=
      le_trans hr21 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega


theorem two_pow_le {m K K' : ℕ} {N P A : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hN2 : 2 ∉ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : A ⊆ P) {k : ℕ} (hk : 2 ^ k ∣ ∏ p ∈ A, (p + 1)) : k ≤ m + 1 := by
  have hdvdA : ∏ p ∈ A, (p + 1) ∣ ∏ p ∈ P, (p + 1) := Finset.prod_dvd_prod_of_subset _ _ _ hA
  have hk' : 2 ^ k ∣ 2 ^ (m + 1) * (K * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E]
    exact (hk.trans hdvdA).mul_left _
  have hK2 : ¬ 2 ∣ K := fun h2 => hN2 (hK 2 Nat.prime_two h2)
  have hP2 : ¬ 2 ∣ ∏ p ∈ P, p := fun h2 => by
    obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm
  have hcop : Nat.Coprime 2 (K * ∏ p ∈ P, p) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
      · exact hK2 h
      · exact hP2 h)
  have h := (Nat.Coprime.pow_left k hcop).dvd_of_dvd_mul_right hk'
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h



theorem m_ge_48_223 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hN2 : 2 ∉ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : ({3, 5, 7, 19, 31, 223} : Finset ℕ) ⊆ P) (h16 : 16 ∣ m) (h64 : m % 64 ≠ 32) :
    48 ≤ m := by
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ), (p + 1) = 2 ^ 18 * 105 := by decide
  have h18 := two_pow_le hP hK hN2 E hA (Dvd.intro _ e1.symm)
  omega


theorem T607c {p : ℕ} (hp : p.Prime) (hd : 607 ∣ p + 1) (hsq : ¬ 607 * 607 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 607 ≤ r) (h1213 : p ≠ 1213) : 19423 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 4 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 607 * 2 ^ e - 1 := by omega
    clear hj hd hsq hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h1213 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 607 * 2 ^ e * k, by rw [hj]; ring⟩
    have h607 := hmin r hr hr2 hrp
    have hr608 : 608 ≤ r := by
      by_contra hc
      have heq : r = 607 := by omega
      subst heq
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    have h1 : 608 ≤ 2 ^ e * (r * k) :=
      le_trans hr608 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega


theorem T31c {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r)
    (h61 : p ≠ 61) (h991 : p ≠ 991) (h3967 : p ≠ 3967) : 37633 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 31 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h61 h991 h3967 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 31 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 31 * 223 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 3 := by omega
      obtain rfl : p = 2 * 31 * 223 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h61 h991 h3967
      interval_cases t <;> revert hp <;> norm_num
    · subst h
      have hj' : p + 1 = 2 * 31 * 607 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      omega
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega


theorem sumD_thin {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2622 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 5000)) := by
  have hUge : ∀ u ∈ U, 2622 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hstep : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      ∑ u ∈ U, 4 / 3 * (7866 / 7862) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu' => ?_
    have h := xw_le (c := 2622) (by norm_num) (hUge u hu')
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hstep
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 5 * (2622 / 2621) * (1 / 5000) := by
    have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
            have := hr.two_le
            omega)⟩
        · obtain ⟨h0, _, hr⟩ := hU u hu'
          exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1U] at hs
    have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
        ∏ z ∈ N, (1 + 1 / 5 * (2622 / 2621) * (5 / (z : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · have h : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        have e : (1 : ℚ) / 5 * (2622 / 2621) * (5 / (z : ℚ)) = 2622 / (2621 * (z : ℚ)) := by
          field_simp
        rw [e, div_le_iff₀ (by linarith)]
        have : (1 + 2622 / (2621 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 2622 / 2621 -
            2622 / (2621 * (z : ℚ)) := by
          field_simp
          ring
        rw [this]
        have : 2622 / (2621 * (z : ℚ)) ≤ 1 / 2621 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
    have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (2622 / 2621))
      (by norm_num) (by norm_num)
      (fun z hz => by
        have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        positivity)
    simp only [Nat.cast_one, div_one] at hs
    have hfin := hs.trans (hprod.trans hL2)
    have h0 : (0 : ℚ) ≤ 1 / 5 * (2622 / 2621) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 5001 / 5000 - 1 by
      linarith) h0]
  refine hstep.trans ?_
  have h0 : (0 : ℚ) ≤ 4 / 3 * (7866 / 7862) := by norm_num
  have := mul_le_mul_of_nonneg_left hσ h0
  linarith


theorem ge_12500 {N : Finset ℕ} (hN0 : ∀ z ∈ N, z ≠ 0)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 2501 / 2500) : ∀ z ∈ N, 12500 ≤ z := by
  intro z hz
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (1 + 5 / (w : ℚ)) ≤ ∏ w ∈ N, (1 + 5 / (w : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
      (fun w _ => by positivity)
      (fun w _ _ => by
        have : (0 : ℚ) ≤ 5 / (w : ℚ) := by positivity
        linarith)
  rw [Finset.prod_singleton] at h1
  by_contra hlt
  have hz' : (z : ℚ) ≤ 12499 := by exact_mod_cast (by omega : z ≤ 12499)
  have hz0 : z ≠ 0 := hN0 z hz
  have hzpos : (0 : ℚ) < z := by exact_mod_cast Nat.pos_of_ne_zero hz0
  have : (5 : ℚ) / 12499 ≤ 5 / (z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzpos hz'
  linarith


theorem node607_thin {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 5000)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19422)) else
      if p = 607 then 608 / 607 * (19424 / 19422) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (37634 / 37632) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19422)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19422) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (37634 / 37632) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 5000))) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b607]
      exact step_ge (t := 19423) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 37633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


private theorem product_ratios {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, (1 + (1 : ℚ) / f i)) =
    (∏ i ∈ s, (f i + 1 : ℕ) : ℕ) / ((∏ i ∈ s, f i : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi0 : (f i : ℚ) ≠ 0 := by exact_mod_cast (hf i hi).ne'
  field_simp

private theorem one_add_pow_upper {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 ≤ (2 : ℚ) ^ k - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]

private theorem exists_small_component {s : Finset ℕ} {f : ℕ → ℕ} {D m k : ℕ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hk : s.card ≤ k)
    (hm : 0 < m) (hmD : m ≤ D)
    (hdiv : (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1)) :
    ∃ i ∈ s, f i ≤ D * 2 ^ k := by
  classical
  by_contra! hlarge
  let T := D * 2 ^ k
  let x : ℚ := 1 / ((T : ℚ) + 1)
  have hT : (T : ℚ) + 1 > 0 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_iff₀ hT]
    have : (0 : ℚ) ≤ T := by positivity
    linarith
  have hup : ∀ i ∈ s, (1 + (1 : ℚ) / f i) ≤ 1 + x := by
    intro i hi
    have h : T + 1 ≤ f i := by have := hlarge i hi; omega
    have hq : (T : ℚ) + 1 ≤ f i := by exact_mod_cast h
    exact add_le_add_right (one_div_le_one_div_of_le hT hq) 1
  have hprod := Finset.prod_le_prod
    (fun i _ => show 0 ≤ (1 + (1 : ℚ) / f i) by positivity) hup
  rw [Finset.prod_const] at hprod
  have hcard : (1 + x) ^ s.card ≤ (1 + x) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  have hlo : (1 : ℚ) < ∏ i ∈ s, (1 + (1 : ℚ) / f i) := by
    obtain ⟨i, hi⟩ := hs
    have hfi : (0 : ℚ) < f i := by exact_mod_cast hf i hi
    have hfactor : (1 : ℚ) < 1 + (1 : ℚ) / f i := by
      have : 0 < (1 : ℚ) / f i := by positivity
      linarith
    rw [← Finset.mul_prod_erase s (fun j => 1 + (1 : ℚ) / f j) hi]
    have hrest : (1 : ℚ) ≤ ∏ j ∈ s.erase i, (1 + (1 : ℚ) / f j) :=
      Finset.one_le_prod fun j _ => by
        have : 0 ≤ (1 : ℚ) / f j := by positivity
        linarith
    exact hfactor.trans_le (le_mul_of_one_le_right (by positivity) hrest)
  obtain ⟨w, hw⟩ := hdiv
  have hP : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  have hwQ : (m : ℚ) * (∏ i ∈ s, (1 + (1 : ℚ) / f i)) = w := by
    rw [product_ratios hf, ← mul_div_assoc]
    have hPq : (0 : ℚ) < ((∏ i ∈ s, f i : ℕ) : ℚ) := by exact_mod_cast hP
    apply (div_eq_iff hPq.ne').mpr
    exact_mod_cast hw.trans (mul_comm _ _)
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hlower : m < w := by
    exact_mod_cast (show (m : ℚ) < w by
      rw [← hwQ]
      exact lt_mul_of_one_lt_right hmQ hlo)
  have hupper : (w : ℚ) < (m : ℚ) + 1 := by
    rw [← hwQ]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hprod.trans (hcard.trans (one_add_pow_upper hx0 hx1 k))) hmQ.le)
    have hdQ : (m : ℚ) ≤ D := by exact_mod_cast hmD
    have hTd : (T : ℚ) = (D : ℚ) * (2 : ℚ) ^ k := by dsimp [T]; push_cast; rfl
    have hpow : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
    have hh : (m : ℚ) * ((2 : ℚ) ^ k - 1) < (T : ℚ) + 1 := by
      rw [hTd]
      nlinarith [mul_nonneg (sub_nonneg.mpr hdQ) hpow]
    dsimp [x]
    rw [mul_one_div, mul_add, mul_one, ← mul_div_assoc, add_lt_add_iff_left, div_lt_iff₀ hT]
    simpa using hh
  have : w < m + 1 := by exact_mod_cast hupper
  omega

/-- Bounded external factors and a bounded number of components bound their product. -/
private theorem bounded_of_card (k : ℕ) :
    ∀ D : ℕ, ∃ B : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ),
      s.card ≤ k → (∀ i ∈ s, 0 < f i) → 0 < m → m ≤ D →
      (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1) → ∏ i ∈ s, f i ≤ B := by
  induction k with
  | zero =>
    intro D
    refine ⟨1, fun s f m hk _ _ _ _ => ?_⟩
    simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)]
  | succ k ih =>
    intro D
    let T := D * 2 ^ (k + 1)
    obtain ⟨B, hB⟩ := ih (D * (T + 1))
    refine ⟨max 1 (T * B), fun s f m hk hf hm hmD hdiv => ?_⟩
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hsmall⟩ := exists_small_component hs hf hk hm hmD hdiv
      have hc : (s.erase i).card ≤ k := by
        have := Finset.card_erase_add_one hi
        omega
      have hdiv' : (∏ j ∈ s.erase i, f j) ∣
          (m * (f i + 1)) * ∏ j ∈ s.erase i, (f j + 1) := by
        rw [mul_assoc m, Finset.mul_prod_erase s (fun j => f j + 1) hi]
        exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset i s)).trans hdiv
      have ht : f i ≤ T := hsmall
      have hrest := hB (s.erase i) f (m * (f i + 1)) hc
        (fun j hj => hf j (Finset.mem_of_mem_erase hj)) (by positivity)
        (Nat.mul_le_mul hmD (Nat.add_le_add_right ht 1)) hdiv'
      rw [← Finset.mul_prod_erase s f hi]
      exact (Nat.mul_le_mul ht hrest).trans (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty]
      exact le_max_left _ _



private theorem bound_of_rank (k : ℕ) : ∃ A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → padicValNat 2 n ≤ A := by
  obtain ⟨A,hA⟩ := bounded_of_card k 1
  refine ⟨A, fun n hn hk => ?_⟩
  have hn' := prod_primeFactors_pow_self hn.2.ne'
  have hprod : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2*n := by
    simpa only [add_comm] using prod_eq_two_mul hn
  have hdiv : (∏ p ∈ n.primeFactors, p ^ n.factorization p) ∣
      1 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
    rw [hn',hprod,one_mul]
    exact dvd_mul_left _ _
  have hbound := hA n.primeFactors (fun p => p ^ n.factorization p) 1 hk
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) (by decide) le_rfl hdiv
  rw [hn'] at hbound
  exact (padicValNat_le_nat_log n).trans ((Nat.log_le_self _ _).trans hbound)


def H1 : Prop :=
∀ t : Fin 1100221, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    ¬ 3967 ∣ n →
    (t : ℕ) ∈ S → S.card ≤ 44 → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B

def H2 : Prop :=
∀ t : Fin 1100221, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    ¬ 3967 ∣ n →
    (t : ℕ) ∈ S → S.card ≤ 44 → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → (∃ q ∈ S, p ∣ 1 + q ^ n.factorization q) → p ≤ B

namespace KernelExtract

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

/-- The size of the kernel strengthens the admissibility bound on its reciprocal product. -/
private theorem kernel_product_le {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) (hc : 2 ≤ S.card) :
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 1 + 20 / (2097 * ((S.card : ℚ) + 3)) := by
  let c : ℚ := 5 / ((S.card : ℚ) + 3)
  let x (z : ℕ) : ℚ := ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hcq : (2 : ℚ) ≤ S.card := by exact_mod_cast hc
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hden (z : ℕ) (hz : z ∈ S) : (0 : ℚ) < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    linarith
  have hx (z : ℕ) (hz : z ∈ S) : 0 ≤ x z :=
    div_nonneg (by positivity) (hden z hz).le
  have hprod : ∏ z ∈ S, (1 + x z) = (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    dsimp [x]
    field_simp [(hden z hz).ne']
    ring
  calc
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ ∏ z ∈ S, (1 + c * x z) := by
      refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
      have hden' := hden z hz
      have hz0 : (0 : ℚ) < z := by linarith [show (0 : ℚ) ≤ S.card by positivity]
      have hscale : c * x z = 5 / ((z : ℚ) - 2 - (S.card : ℚ)) := by
        dsimp [c, x]
        field_simp
      rw [hscale]
      have hden_le : (z : ℚ) - 2 - S.card ≤ z := by
        linarith [show (0 : ℚ) ≤ S.card by positivity]
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ 5 by norm_num) hden' hden_le
      linarith
    _ ≤ 1 + c * ((∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) - 1) := by
      rw [← hprod]
      exact prod_one_add_mul_le S x c hc0 hc1 hx
    _ ≤ 1 + 20 / (2097 * ((S.card : ℚ) + 3)) := by
      have hΛ : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ (2101 : ℚ) / 2097 := hadm2
      have hscale := mul_le_mul_of_nonneg_left (sub_le_sub_right hΛ 1) hc0
      calc
        _ ≤ 1 + c * (2101 / 2097 - 1) := by linarith
        _ = _ := by
          have hcard : (S.card : ℚ) + 3 ≠ 0 := by positivity
          dsimp [c]
          field_simp [hcard] <;> ring

theorem thick_kernel_card_le {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 44 := by
  by_contra h
  have hc : 45 ≤ S.card := by omega
  have hcq : (45 : ℚ) ≤ S.card := by exact_mod_cast hc
  have hden : (2097 : ℚ) * 48 ≤ 2097 * ((S.card : ℚ) + 3) := by linarith
  have hconv := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ 20 by norm_num)
    (show (0 : ℚ) < 2097 * 48 by norm_num) hden
  linarith [hthick.trans_le (kernel_product_le hadm1 hadm2 (by omega))]

theorem thick_kernel_has_small_member {S : Finset ℕ}
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z ≤ 25005 * S.card := by
  by_contra! h
  have hne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty] at hthick
    norm_num at hthick
  have hc : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hsum : ∑ z ∈ S, 5 / (z : ℚ) ≤ 1 / 5001 := by
    calc
      _ ≤ ∑ z ∈ S, 5 / (25005 * (S.card : ℚ)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hb : (25005 : ℚ) * S.card ≤ z := by exact_mod_cast (h z hz).le
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hb
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; field_simp; ring
  have hprod := one_sub_sum_mul_prod_le S (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)
  have hprod0 : (0 : ℚ) ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) :=
    Finset.prod_nonneg fun z _ => by positivity
  have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hsum 1) hprod0
  linarith

end KernelExtract

namespace Erdos1052MaxSource

open scoped BigOperators

/-- The greatest odd prime occurring to exponent one is supplied by the power of
two or by an odd prime occurring to exponent at least two. -/
theorem max_simple_has_source {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    {q : ℕ} (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (_hqS : q ∉ S)
    (hmax : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → r ≤ q) :
    q ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ r ∈ S, q ∣ 1 + r ^ n.factorization r := by
  obtain ⟨hn, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect h
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hn.ne'] at hprod
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqn := Nat.dvd_of_mem_primeFactors hq
  have hd : q ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact hqn.mul_left 2
  obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
  by_cases hr2 : r = 2
  · subst r
    rw [Nat.factorization_def _ Nat.prime_two, add_comm] at hdr
    exact Or.inl hdr
  by_cases hrS : r ∈ S
  · exact Or.inr ⟨r, hrS, hdr⟩
  exfalso
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrn := Nat.dvd_of_mem_primeFactors hr
  have hrsq : ¬ r ^ 2 ∣ n := fun hd => hrS ((hS r).mpr ⟨hrp, hr2, hd⟩)
  have hrf : n.factorization r = 1 := by
    have hpos := hrp.factorization_pos_of_dvd hn.ne' hrn
    have hlt := mt (hrp.pow_dvd_iff_le_factorization hn.ne').mpr hrsq
    omega
  rw [hrf, pow_one, add_comm] at hdr
  have hqr := Nat.le_of_dvd (Nat.succ_pos r) hdr
  have hrq := hmax r hr hr2 hrS
  have hro := hrp.eq_two_or_odd.resolve_left hr2
  have hqo := hqp.eq_two_or_odd.resolve_left hq2
  have heq : r = q := by omega
  subst r
  exact hqp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl q)).mp hdr))

/-- Bounds on the two possible classes of sources bound the number of prime
divisors, including the repeated odd primes and 2. -/
theorem primeFactors_card_le {n B C : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hB : ∀ q, q.Prime → q ≠ 2 → q ∣ n → ¬ q ^ 2 ∣ n →
      q ∣ 2 ^ padicValNat 2 n + 1 → q ≤ B)
    (hC : ∀ q, q.Prime → q ≠ 2 → q ∣ n → ¬ q ^ 2 ∣ n →
      ∀ r ∈ S, q ∣ 1 + r ^ n.factorization r → q ≤ C) :
    n.primeFactors.card ≤ S.card + max B C + 2 := by
  classical
  let P := n.primeFactors.filter fun q => q ≠ 2 ∧ q ∉ S
  have hP : P ⊆ Finset.range (max B C + 1) := by
    intro p hp
    let q := P.max' ⟨p, hp⟩
    have hqmem : q ∈ P := Finset.max'_mem P _
    obtain ⟨hq, hq2, hqS⟩ := Finset.mem_filter.mp hqmem
    have hmax : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → r ≤ q :=
      fun r hr hr2 hrS => Finset.le_max' P r (Finset.mem_filter.mpr ⟨hr, hr2, hrS⟩)
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have hqsq : ¬ q ^ 2 ∣ n := fun hd => hqS ((hS q).mpr ⟨hqp, hq2, hd⟩)
    have hqbound : q ≤ max B C := by
      rcases max_simple_has_source h hS hq hq2 hqS hmax with hd | ⟨r, hr, hd⟩
      · exact (hB q hqp hq2 hqn hqsq hd).trans (le_max_left B C)
      · exact (hC q hqp hq2 hqn hqsq r hr hd).trans (le_max_right B C)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_max' P p hp).trans hqbound))
  have hcover : n.primeFactors ⊆ (S ∪ P) ∪ {2} := by
    intro p hp
    by_cases hp2 : p = 2
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hp2)
    · apply Finset.mem_union_left
      by_cases hpS : p ∈ S
      · exact Finset.mem_union_left _ hpS
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hp2, hpS⟩)
  have hPc : P.card ≤ max B C + 1 := by simpa using Finset.card_le_card hP
  have hcoverc := Finset.card_le_card hcover
  have hunion := Finset.card_union_le S P
  have hunion2 := Finset.card_union_le (S ∪ P) ({2} : Finset ℕ)
  rw [Finset.card_singleton] at hunion2
  omega

end Erdos1052MaxSource

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro hone htwo
  unfold H1 at hone
  unfold H2 at htwo
  choose B hb using hone
  choose C hc using htwo
  let M : ℕ := Finset.univ.sup (fun t => max (B t) (C t))
  obtain ⟨A,hA⟩ := bound_of_rank (44 + M + 2)
  refine ⟨A, ?_⟩
  intro n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small h607 h223 n433 n991 n1213 n1783 n3967
  rcases setup607 h hS adm weight h5 h19 h16 small with ha | ⟨K, K', P, hP, hNS, hK, hKK, hKr,
    hNb, _, E, _, mem, T3, T5, hs, hdvd⟩
  · rw [ha]
    exact Nat.zero_le _
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have h48 := m_ge_48_223 hP hK (big_notMem hNb (by norm_num)) E
    (show ({3,5,7,19,31,223} : Finset ℕ) ⊆ P by
      simp [Finset.insert_subset_iff, m3,m5,m7,m19,m31,m223]) h16 h64
  have thick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
    by_contra! hthin
    have hge := ge_12500 (fun w hw => (hNS w hw).1.ne_zero) (hthin.trans (by norm_num))
    exact node607_thin hP hNS hK hKr hKK hNb
      (fun U hU => sumD_thin (fun w hw => ⟨(hNS w hw).1, (by decide : 2622 ≤ 12500).trans (hge w hw)⟩)
        hthin U hU) E ((by decide : 20 ≤ 48).trans h48) T3 T5 hs m3 m5 m7 m19 m31 m223 m607
        (fun hm => n3967 (hdvd _ hm))
  have hcard := KernelExtract.thick_kernel_card_le adm weight thick
  obtain ⟨z,hz,hzle⟩ := KernelExtract.thick_kernel_has_small_member thick
  let t : Fin 1100221 := ⟨z, (hzle.trans (Nat.mul_le_mul_left 25005 hcard)).trans_lt (by decide)⟩
  have hB := hb t n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small h607 h223 n433 n991 n1213 n1783 n3967 hz hcard
  have hC := hc t n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small h607 h223 n433 n991 n1213 n1783 n3967 hz hcard
  have rank := Erdos1052MaxSource.primeFactors_card_le (B:=B t) (C:=C t) h hS
    (fun q qp q2 qn qs hd => hB q (Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩)
      q2 (fun hq => qs ((hS q).mp hq).2.2) hd)
    (fun q qp q2 qn qs r hr hd => hC q (Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩)
      q2 (fun hq => qs ((hS q).mp hq).2.2) ⟨r,hr,hd⟩)
  have hM : max (B t) (C t) ≤ M := Finset.le_sup (f := fun j => max (B j) (C j)) (Finset.mem_univ t)
  exact hA n h (rank.trans (Nat.add_le_add_right (Nat.add_le_add hcard hM) 2))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3
