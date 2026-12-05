import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

/-! # Fractional-Power Dyadic Prime-Band Sieve (`R4.H2.R2.H4.R1`) for Erdős #396
Discharges all primes up to `(2 * p) ^ U ≤ T` uniformly over `T` and `B`-smooth `M` by grouping
dyadic prime bands `[2 ^ m, 2 ^ (m + 1))` by `r = (Nat.log 2 T) / (m + 1) ≥ U`, leaving only `T < (2 * p) ^ U`. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1
open Finset
open scoped Classical

lemma pow_four_mul_le_pow_nine (m : ℕ) : (m + 1) * 4 ^ m ≤ 9 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 4 ^ m ≤ 9 ^ m := Nat.pow_le_pow_left (by decide) m
    calc (m + 2) * 4 ^ (m + 1) = 4 * ((m + 1) * 4 ^ m) + 4 * 4 ^ m := by ring
      _ ≤ 4 * 9 ^ m + 4 * 9 ^ m := by omega
      _ ≤ 9 * 9 ^ m := by omega
      _ = 9 ^ (m + 1) := by rw [pow_succ']

lemma exists_exp_dominate (K : ℕ) : ∃ U : ℕ, 2 ≤ U ∧ K * 2 ^ U ≤ 3 ^ U := by
  refine ⟨2 * (K + 1), by omega, ?_⟩
  have h4 : 2 ^ (2 * (K + 1)) = 4 ^ (K + 1) := by rw [pow_mul]; norm_num
  have h9 : 3 ^ (2 * (K + 1)) = 9 ^ (K + 1) := by rw [pow_mul]; norm_num
  rw [h4, h9]; exact (Nat.mul_le_mul_right (4 ^ (K + 1)) (by omega : K ≤ K + 2)).trans (pow_four_mul_le_pow_nine (K + 1))

lemma geom_two_three (n : ℕ) : (∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ j) + 2 ^ n = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have hcongr : ∑ k ∈ range n, 3 ^ (n + 1 - 1 - (k + 1)) * 2 ^ (k + 1) = 2 * (∑ k ∈ range n, 3 ^ (n - 1 - k) * 2 ^ k) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      have hexp : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      rw [hexp, pow_succ]; ring
    have hf0 : 3 ^ (n + 1 - 1 - 0) * 2 ^ 0 = 3 ^ n := by simp
    rw [hcongr, hf0]
    calc (2 * (∑ k ∈ range n, 3 ^ (n - 1 - k) * 2 ^ k) + 3 ^ n) + 2 ^ (n + 1)
        = 2 * ((∑ k ∈ range n, 3 ^ (n - 1 - k) * 2 ^ k) + 2 ^ n) + 3 ^ n := by rw [pow_succ]; ring
      _ = 2 * 3 ^ n + 3 ^ n := by rw [ih]
      _ = 3 ^ (n + 1) := by rw [pow_succ]; ring

lemma congruence_count (M T q a : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ a [MOD q])).card ≤ T / q + 1 := by
  rw [← card_range (T / q + 1)]; apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht; have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q; have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq; rw [heq, hmod] at ht'; omega

lemma digit_mod (p q d r : ℕ) (hr : r < d) : ((q % p ^ d) / p ^ r) % p = (q / p ^ r) % p := by
  have hsplit : p ^ d = p ^ r * p ^ (d - r) := by rw [← pow_add]; congr 1; omega
  rw [hsplit, Nat.mod_mul_right_div_self]; exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

lemma sieve_prime_offset {M T p d i : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hiM : i < M)
    (hlow : ((range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)).card ≤ ((p + 1) / 2) ^ d) :
    ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)).card ≤
      (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := by
  have hcop : (p ^ (d + 1)).Coprime M := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpM)
  let low := (range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)
  have hsub : ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)) ⊆
      low.biUnion (fun c => (range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)])) := by
    intro t ht; obtain ⟨htT, hdvd, hdigits⟩ := mem_filter.mp ht
    let q := (M * (t + 1) - 1 - i) / p; let c := q % p ^ d
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hpq : p * q = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hdvd
    have hq_decomp : q = c + p ^ d * (q / p ^ d) := (Nat.mod_add_div q (p ^ d)).symm
    have hMt_eq : M * (t + 1) = (p * c + i + 1) + p ^ (d + 1) * (q / p ^ d) := by
      have hmul : p * q = p * c + p ^ (d + 1) * (q / p ^ d) := by
        conv_lhs => rw [hq_decomp]
        rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ']
      omega
    refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos d)), ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · intro r hr; rw [digit_mod p q d r (mem_range.mp hr)]; exact hdigits r hr
    · change M * (t + 1) % p ^ (d + 1) = (p * c + i + 1) % p ^ (d + 1); rw [hMt_eq, Nat.add_mul_mod_self_left]
  calc ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i ∧
        ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)).card
      ≤ (low.biUnion (fun c => (range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)]))).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ low, ((range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)])).card := card_biUnion_le
    _ ≤ ∑ _c ∈ low, (T / p ^ (d + 1) + 1) := sum_le_sum fun c _ => congruence_count M T _ (p * c + i + 1) hcop
    _ = low.card * (T / p ^ (d + 1) + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ((p + 1) / 2) ^ d * (T / p ^ (d + 1) + 1) := Nat.mul_le_mul_right _ hlow
    _ = (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := Nat.mul_comm _ _

lemma single_prime_scaled_bound {T p m d : ℕ} (hp3 : 3 ≤ p) (hmp : 2 ^ m ≤ p) (hpdT : p ^ (d + 1) ≤ T) :
    3 ^ d * ((T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d) ≤ 2 ^ (d + 1) * (T / 2 ^ m) := by
  have hhalf : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have hpow : 3 ^ d * ((p + 1) / 2) ^ d ≤ 2 ^ d * p ^ d := by
    calc 3 ^ d * ((p + 1) / 2) ^ d = (3 * ((p + 1) / 2)) ^ d := (Nat.mul_pow 3 ((p + 1) / 2) d).symm
      _ ≤ (2 * p) ^ d := Nat.pow_le_pow_left hhalf d
      _ = 2 ^ d * p ^ d := Nat.mul_pow 2 p d
  have hdiv1 : (T / p ^ (d + 1)) * p ^ d ≤ T / p := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self (T / p) (p ^ d)
  have hdiv2 : p ^ d ≤ T / p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rwa [← pow_succ])
  have hdiv_m : T / p ≤ T / 2 ^ m := Nat.div_le_div_left hmp (pow_pos (by decide) m)
  have hsum : (T / p ^ (d + 1) + 1) * p ^ d ≤ 2 * (T / 2 ^ m) := by
    calc (T / p ^ (d + 1) + 1) * p ^ d = (T / p ^ (d + 1)) * p ^ d + p ^ d := by ring
      _ ≤ T / p + T / p := Nat.add_le_add hdiv1 hdiv2
      _ = 2 * (T / p) := by ring
      _ ≤ 2 * (T / 2 ^ m) := Nat.mul_le_mul_left 2 hdiv_m
  calc 3 ^ d * ((T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d)
      = (T / p ^ (d + 1) + 1) * (3 ^ d * ((p + 1) / 2) ^ d) := by ring
    _ ≤ (T / p ^ (d + 1) + 1) * (2 ^ d * p ^ d) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ d * ((T / p ^ (d + 1) + 1) * p ^ d) := by ring
    _ ≤ 2 ^ d * (2 * (T / 2 ^ m)) := Nat.mul_le_mul_left _ hsum
    _ = 2 ^ (d + 1) * (T / 2 ^ m) := by rw [pow_succ]; ring

lemma quotient_fiber_sum_le (L r B_val : ℕ) (hr : 1 ≤ r) (g : ℕ → ℕ)
    (hg : ∀ m ∈ (Icc 1 L).filter (fun m => L / (m + 1) = r), m * g m ≤ B_val) :
    ∑ m ∈ (Icc 1 L).filter (fun m => L / (m + 1) = r), g m ≤ 2 * B_val := by
  let S := (Icc 1 L).filter (fun m => L / (m + 1) = r); change ∑ m ∈ S, g m ≤ 2 * B_val
  rcases S.eq_empty_or_nonempty with hS | ⟨m₀, hm₀⟩
  · rw [hS]; simp
  · obtain ⟨hm₀_Icc, hm₀_div⟩ := mem_filter.mp hm₀; obtain ⟨hm₀_1, _⟩ := mem_Icc.mp hm₀_Icc
    have h_rL : r + 1 ≤ L := by
      have h0 : r * (m₀ + 1) ≤ L := by rw [← hm₀_div]; exact Nat.div_mul_le_self L (m₀ + 1)
      have h2 : r * 2 ≤ r * (m₀ + 1) := Nat.mul_le_mul_left r (by omega)
      omega
    let a := L / (r + 1)
    have ha_pos : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mpr (by omega)
    have hL_le_3ar : L ≤ 3 * (a * r) := by
      have hmod_a := Nat.mod_add_div L (r + 1); have hlt_a := Nat.mod_lt L (by omega : 0 < r + 1)
      have ha_ar : a ≤ a * r := (le_of_eq (mul_one a).symm).trans (Nat.mul_le_mul_left a hr)
      have hr_ar : r ≤ a * r := (le_of_eq (one_mul r).symm).trans (Nat.mul_le_mul_right r ha_pos)
      have h_lt : L < 3 * (a * r) + 1 := by
        calc L = L % (r + 1) + (r + 1) * a := hmod_a.symm
          _ < (r + 1) + (r + 1) * a := Nat.add_lt_add_right hlt_a _
          _ = a * r + a + r + 1 := by ring
          _ ≤ a * r + a * r + a * r + 1 := by omega
          _ = 3 * (a * r) + 1 := by ring
      omega
    have hsub_Ico : S ⊆ Ico a (3 * a) := by
      intro m hm; obtain ⟨_, hm_div⟩ := mem_filter.mp hm
      have ha_le_m : a ≤ m := by
        by_contra! hma
        have hmod_m := Nat.mod_add_div L (m + 1); have hlt_m := Nat.mod_lt L (by omega : 0 < m + 1)
        rw [hm_div] at hmod_m
        have h1 : L < (m + 1) * (r + 1) := by
          calc L = L % (m + 1) + (m + 1) * r := hmod_m.symm
            _ < (m + 1) + (m + 1) * r := Nat.add_lt_add_right hlt_m _
            _ = (m + 1) * (r + 1) := by ring
        have h2 : (m + 1) * (r + 1) ≤ L :=
          (Nat.mul_le_mul_right (r + 1) (by omega : m + 1 ≤ a)).trans (Nat.div_mul_le_self L (r + 1))
        exact absurd h1 (not_lt_of_ge h2)
      have hm_lt_3a : m < 3 * a := by
        have hm_r_le : r * (m + 1) ≤ L := by rw [← hm_div]; exact Nat.div_mul_le_self L (m + 1)
        have h_mul : r * (m + 1) ≤ r * (3 * a) := hm_r_le.trans (hL_le_3ar.trans (le_of_eq (by ring)))
        have hm1_le := Nat.le_of_mul_le_mul_left h_mul (by omega : 0 < r)
        omega
      exact mem_Ico.mpr ⟨ha_le_m, hm_lt_3a⟩
    have hS_card : S.card ≤ 2 * a := (card_le_card hsub_Ico).trans (by simp; omega)
    apply Nat.le_of_mul_le_mul_left (c := a) _ (by omega : 0 < a)
    calc a * ∑ m ∈ S, g m = ∑ m ∈ S, a * g m := by rw [mul_sum]
      _ ≤ ∑ _m ∈ S, B_val := sum_le_sum fun m hm =>
          (Nat.mul_le_mul_right (g m) (mem_Ico.mp (hsub_Ico hm)).1).trans (hg m hm)
      _ = S.card * B_val := by rw [sum_const, smul_eq_mul]
      _ ≤ (2 * a) * B_val := Nat.mul_le_mul_right B_val hS_card
      _ = a * (2 * B_val) := by ring

def H1 : Prop :=
  ∀ p d : ℕ, 2 ≤ p →
    ((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤ ((p + 1) / 2) ^ d

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m * ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ m

def H3 : Prop :=
  ∀ k : ℕ, ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ 0 < D ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ U : ℕ, 2 ≤ U →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      D * (E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T < D * T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → T < (2 * p) ^ U → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → ∃ d : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ d) % p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2.H4 := by
  intro h1 h2 h3 k
  obtain ⟨B, D, hB2, hkB, hD, hcore⟩ := h3 k; refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  let K := 36 * D * (k + 1); obtain ⟨U, hU2, hKU⟩ := exists_exp_dominate K
  obtain ⟨T, E_hi, hE_hi_sub, hmargin, hgood_hi⟩ := hcore M hM hsmooth U hU2
  have hT_pos : 0 < T := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hmargin; omega
  let L := Nat.log 2 T
  let cell (i d p : ℕ) : Finset ℕ := (range T).filter (fun t =>
    p ∣ M * (t + 1) - 1 - i ∧ ∀ w ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ w) % p) < p)
  let P_band (m : ℕ) : Finset ℕ := (Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p => B < p ∧ p.Prime)
  let band (i d m : ℕ) : Finset ℕ := (P_band m).biUnion (cell i d)
  let S_fib (r : ℕ) : Finset ℕ := (Icc 1 L).filter (fun m => L / (m + 1) = r)
  let level (i r : ℕ) : Finset ℕ := (S_fib r).biUnion (band i (r - 1))
  let E_low_i (i : ℕ) : Finset ℕ := (range (L + 1 - U)).biUnion (fun j => level i (U + j))
  let E_low : Finset ℕ := (range (k + 1)).biUnion E_low_i
  have hE_low_sub : E_low ⊆ range T := by
    intro t ht; rcases mem_biUnion.mp ht with ⟨i, _, ht1⟩; rcases mem_biUnion.mp ht1 with ⟨j, _, ht2⟩
    rcases mem_biUnion.mp ht2 with ⟨m, _, ht3⟩; rcases mem_biUnion.mp ht3 with ⟨p, _, ht4⟩; exact (mem_filter.mp ht4).1
  have hband_bound (i : ℕ) (hi : i ∈ range (k + 1)) (r : ℕ) (hr2 : 2 ≤ r) (m : ℕ) (hm : m ∈ S_fib r) :
      m * (3 ^ (r - 1) * (band i (r - 1) m).card) ≤ 2 ^ (r + 1) * T := by
    have hi_lt : i < M := by have := mem_range.mp hi; omega
    obtain ⟨hmIcc, hm_div⟩ := mem_filter.mp hm; obtain ⟨hm1, _⟩ := mem_Icc.mp hmIcc
    have hm1r_le_L : (m + 1) * r ≤ L := by rw [← hm_div, mul_comm]; exact Nat.div_mul_le_self L (m + 1)
    have h2L_le_T : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega : T ≠ 0)
    have hcell_le (p : ℕ) (hp : p ∈ P_band m) : 3 ^ (r - 1) * (cell i (r - 1) p).card ≤ 2 ^ r * (T / 2 ^ m) := by
      obtain ⟨hpIco, hpB, hpPrime⟩ := mem_filter.mp hp; obtain ⟨h2m_le, hp_lt_2m1⟩ := mem_Ico.mp hpIco
      have hpM : ¬ p ∣ M := fun hdvd => not_lt_of_ge (hsmooth p hpPrime hdvd) hpB
      have hr_eq : (r - 1) + 1 = r := by omega
      have hpr_le_T : p ^ ((r - 1) + 1) ≤ T := by
        rw [hr_eq]; calc p ^ r ≤ (2 ^ (m + 1)) ^ r := Nat.pow_le_pow_left (by omega) r
          _ = 2 ^ ((m + 1) * r) := (pow_mul 2 (m + 1) r).symm
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hm1r_le_L
          _ ≤ T := h2L_le_T
      have hsieve := sieve_prime_offset (T := T) hpPrime hpM hi_lt (h1 p (r - 1) hpPrime.two_le)
      have hscaled := (Nat.mul_le_mul_left (3 ^ (r - 1)) hsieve).trans (single_prime_scaled_bound (by omega) h2m_le hpr_le_T)
      rwa [hr_eq] at hscaled
    have hband_sum : 3 ^ (r - 1) * (band i (r - 1) m).card ≤ (P_band m).card * (2 ^ r * (T / 2 ^ m)) := by
      calc 3 ^ (r - 1) * (band i (r - 1) m).card ≤ 3 ^ (r - 1) * ∑ p ∈ P_band m, (cell i (r - 1) p).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p ∈ P_band m, 3 ^ (r - 1) * (cell i (r - 1) p).card := by rw [mul_sum]
        _ ≤ ∑ _p ∈ P_band m, (2 ^ r * (T / 2 ^ m)) := sum_le_sum hcell_le
        _ = (P_band m).card * (2 ^ r * (T / 2 ^ m)) := by rw [sum_const, smul_eq_mul]
    have hP_sub : P_band m ⊆ (Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
    have hmP : m * (P_band m).card ≤ 2 * 2 ^ m := (Nat.mul_le_mul_left m (card_le_card hP_sub)).trans (h2 m hm1)
    calc m * (3 ^ (r - 1) * (band i (r - 1) m).card) ≤ m * ((P_band m).card * (2 ^ r * (T / 2 ^ m))) := Nat.mul_le_mul_left m hband_sum
      _ = (m * (P_band m).card) * (2 ^ r * (T / 2 ^ m)) := by ring
      _ ≤ (2 * 2 ^ m) * (2 ^ r * (T / 2 ^ m)) := Nat.mul_le_mul_right _ hmP
      _ = (2 * 2 ^ r) * ((T / 2 ^ m) * 2 ^ m) := by ring
      _ ≤ (2 * 2 ^ r) * T := Nat.mul_le_mul_left _ (Nat.div_mul_le_self T (2 ^ m))
      _ = 2 ^ (r + 1) * T := by ring
  have hlevel_bound (i : ℕ) (hi : i ∈ range (k + 1)) (r : ℕ) (hr2 : 2 ≤ r) : 3 ^ (r - 1) * (level i r).card ≤ 2 ^ (r + 2) * T := by
    calc 3 ^ (r - 1) * (level i r).card ≤ 3 ^ (r - 1) * ∑ m ∈ S_fib r, (band i (r - 1) m).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ m ∈ S_fib r, 3 ^ (r - 1) * (band i (r - 1) m).card := by rw [mul_sum]
      _ ≤ 2 * (2 ^ (r + 1) * T) := quotient_fiber_sum_le L r (2 ^ (r + 1) * T) (by omega)
            (fun m => 3 ^ (r - 1) * (band i (r - 1) m).card) (fun m hm => hband_bound i hi r hr2 m hm)
      _ = 2 ^ (r + 2) * T := by ring
  have hE_low_i_bound (i : ℕ) (hi : i ∈ range (k + 1)) : 3 ^ U * (E_low_i i).card ≤ 36 * 2 ^ U * T := by
    by_cases hUL : U ≤ L
    · let M_len := L + 1 - U
      have hcell_j (j : ℕ) (hj : j ∈ range M_len) : 3 ^ (L - 1) * (level i (U + j)).card ≤ (4 * 2 ^ U * T) * (3 ^ (M_len - 1 - j) * 2 ^ j) := by
        have hj_lt : j < M_len := mem_range.mp hj
        have hexp3 : L - 1 = (M_len - 1 - j) + (U + j - 1) := by dsimp [M_len]; omega
        have hexp2 : U + j + 2 = 2 + U + j := by omega
        have h22 : (2 : ℕ) ^ 2 = 4 := by decide
        have h2pow : 2 ^ (U + j + 2) = 4 * 2 ^ U * 2 ^ j := by rw [hexp2, pow_add, pow_add, h22]
        calc 3 ^ (L - 1) * (level i (U + j)).card = 3 ^ (M_len - 1 - j) * (3 ^ (U + j - 1) * (level i (U + j)).card) := by rw [hexp3, pow_add]; ring
          _ ≤ 3 ^ (M_len - 1 - j) * (2 ^ (U + j + 2) * T) := Nat.mul_le_mul_left _ (hlevel_bound i hi (U + j) (by omega))
          _ = (4 * 2 ^ U * T) * (3 ^ (M_len - 1 - j) * 2 ^ j) := by rw [h2pow]; ring
      have hsum_L1 : 3 ^ (L - 1) * (E_low_i i).card ≤ (4 * 2 ^ U * T) * 3 ^ M_len := by
        have hgeom : ∑ j ∈ range M_len, 3 ^ (M_len - 1 - j) * 2 ^ j ≤ 3 ^ M_len := Nat.le.intro (geom_two_three M_len)
        calc 3 ^ (L - 1) * (E_low_i i).card ≤ 3 ^ (L - 1) * ∑ j ∈ range M_len, (level i (U + j)).card := Nat.mul_le_mul_left _ card_biUnion_le
          _ = ∑ j ∈ range M_len, 3 ^ (L - 1) * (level i (U + j)).card := by rw [mul_sum]
          _ ≤ ∑ j ∈ range M_len, (4 * 2 ^ U * T) * (3 ^ (M_len - 1 - j) * 2 ^ j) := sum_le_sum hcell_j
          _ = (4 * 2 ^ U * T) * ∑ j ∈ range M_len, 3 ^ (M_len - 1 - j) * 2 ^ j := by rw [← mul_sum]
          _ ≤ (4 * 2 ^ U * T) * 3 ^ M_len := Nat.mul_le_mul_left _ hgeom
      apply Nat.le_of_mul_le_mul_left (c := 3 ^ (L - 1)) _ (pow_pos (by decide) (L - 1))
      have h32 : (3 : ℕ) ^ 2 = 9 := by decide
      have h3pow : 3 ^ U * 3 ^ M_len = 9 * 3 ^ (L - 1) := by
        have hexp : U + M_len = 2 + (L - 1) := by dsimp [M_len]; omega
        rw [← pow_add, hexp, pow_add, h32]
      calc 3 ^ (L - 1) * (3 ^ U * (E_low_i i).card) = 3 ^ U * (3 ^ (L - 1) * (E_low_i i).card) := by ring
        _ ≤ 3 ^ U * ((4 * 2 ^ U * T) * 3 ^ M_len) := Nat.mul_le_mul_left _ hsum_L1
        _ = (3 ^ U * 3 ^ M_len) * (4 * 2 ^ U * T) := by ring
        _ = (9 * 3 ^ (L - 1)) * (4 * 2 ^ U * T) := by rw [h3pow]
        _ = 3 ^ (L - 1) * (36 * 2 ^ U * T) := by ring
    · have hzero : L + 1 - U = 0 := by omega
      have hemp : E_low_i i = ∅ := by change (range (L + 1 - U)).biUnion (fun j => level i (U + j)) = ∅; rw [hzero]; simp
      rw [hemp, card_empty, mul_zero]; exact Nat.zero_le _
  have hE_low_scaled : 3 ^ U * E_low.card ≤ 36 * (k + 1) * 2 ^ U * T := by
    calc 3 ^ U * E_low.card ≤ 3 ^ U * ∑ i ∈ range (k + 1), (E_low_i i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range (k + 1), 3 ^ U * (E_low_i i).card := by rw [mul_sum]
      _ ≤ ∑ _i ∈ range (k + 1), 36 * 2 ^ U * T := sum_le_sum hE_low_i_bound
      _ = (k + 1) * (36 * 2 ^ U * T) := by rw [sum_const, card_range, smul_eq_mul]
      _ = 36 * (k + 1) * 2 ^ U * T := by ring
  have hDE_low : D * E_low.card ≤ T := by
    apply Nat.le_of_mul_le_mul_left (c := 3 ^ U) _ (pow_pos (by decide) U)
    calc 3 ^ U * (D * E_low.card) = D * (3 ^ U * E_low.card) := by ring
      _ ≤ D * (36 * (k + 1) * 2 ^ U * T) := Nat.mul_le_mul_left D hE_low_scaled
      _ = (K * 2 ^ U) * T := by dsimp [K]; ring
      _ ≤ 3 ^ U * T := Nat.mul_le_mul_right T hKU
  let E := E_hi ∪ E_low
  have hE_budget : E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T := by
    let bud := (k + 1) * (T / B + Nat.sqrt (M * T) + 1)
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    calc D * (E.card + bud) = D * E.card + D * bud := Nat.mul_add D E.card bud
      _ ≤ (D * E_hi.card + D * E_low.card) + D * bud :=
          Nat.add_le_add_right ((Nat.mul_le_mul_left D (card_union_le E_hi E_low)).trans (le_of_eq (Nat.mul_add D E_hi.card E_low.card))) _
      _ = D * (E_hi.card + bud) + D * E_low.card := by ring
      _ ≤ D * (E_hi.card + bud) + T := Nat.add_le_add_left hDE_low _
      _ < D * T := hmargin
  refine ⟨T, E, union_subset hE_hi_sub hE_low_sub, hE_budget, fun t ht htE p hp hpB i hi hdvd => ?_⟩
  have ht_hi : t ∉ E_hi := fun h => htE (mem_union_left _ h)
  have ht_low : t ∉ E_low := fun h => htE (mem_union_right _ h)
  by_cases hpT : (2 * p) ^ U ≤ T
  · let m := Nat.log 2 p; have hm1 : 1 ≤ m := Nat.log_pos (by decide) (by omega)
    have h2m_le : 2 ^ m ≤ p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    have hp_lt_2m1 : p < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) p
    have h2m1_le : 2 ^ (m + 1) ≤ 2 * p := by rw [pow_succ']; omega
    have hpow_m1U : 2 ^ ((m + 1) * U) ≤ T := (le_of_eq (pow_mul 2 (m + 1) U)).trans ((Nat.pow_le_pow_left h2m1_le U).trans hpT)
    have hm1U_le_L : (m + 1) * U ≤ L := Nat.le_log_of_pow_le (by decide) hpow_m1U
    let r := L / (m + 1); let j := r - U
    have hU_le_r : U ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hm1U_le_L)
    have hr_le_L : r ≤ L := Nat.div_le_self L (m + 1)
    have hm_le_L : m ≤ L := by have := Nat.mul_le_mul_left (m + 1) hU2; omega
    have hUj : U + j = r := by dsimp [j]; omega
    have hj_mem : j ∈ range (L + 1 - U) := mem_range.mpr (by dsimp [j]; omega)
    have hm_mem : m ∈ S_fib r := mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_le_L⟩, rfl⟩
    have hp_mem : p ∈ P_band m := mem_filter.mpr ⟨mem_Ico.mpr ⟨h2m_le, hp_lt_2m1⟩, hpB, hp⟩
    have hnot_cell : t ∉ cell i (r - 1) p := by
      intro hc; apply ht_low
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨j, hj_mem, ?_⟩⟩
      rw [hUj]; exact mem_biUnion.mpr ⟨m, hm_mem, mem_biUnion.mpr ⟨p, hp_mem, hc⟩⟩
    have hex_w : ∃ w ∈ range (r - 1), p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ w) % p) := by
      by_contra! hall; exact hnot_cell (mem_filter.mpr ⟨mem_range.mpr ht, hdvd, hall⟩)
    obtain ⟨w, _, hw⟩ := hex_w; exact ⟨w, hw⟩
  · exact hgood_hi t ht ht_hi p hp hpB (by omega) i hi hdvd

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1
