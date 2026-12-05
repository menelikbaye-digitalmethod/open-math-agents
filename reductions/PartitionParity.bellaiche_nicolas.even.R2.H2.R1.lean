import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R2
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.bellaiche_nicolas.even.R2.H2 (Bellaïche-Nicolas Theorem 5 / §6
sparsity of Δ^((4^t - 1)/3) mod 2 at dyadic scale 2^t ≈ log log x):
1. Proves exact dyadic scale selection t = Nat.log 2 ⌊log log x⌋₊: for large x, 2 ≤ t,
   log log x ≤ 2 * 2^t, 2^(t - 1) ≤ (1/2) * log log x, 16 * 2^t ≤ √x, and k = (4^t - 1)/3 ≤ x.
2. Proves that every nonzero coefficient n of delta^k satisfies k ≤ n ∧ n % 8 = k % 8 (since every
   odd square is ≥ 1 and ≡ 1 mod 8), establishing an exact bijection m ↦ 8m + k from m ≤ x onto
   the support of delta^k up to 8x + k.
3. Proves by induction on Nodup prime lists that Nicolas-Serre's 2^(t - 1)-fold mod-2 Hecke
   nilpotency on delta^k (H1: code n₃(k) = 0, n₅(k) = 2^(t - 1) - 1, order 2^(t - 1)) annihilates
   every index 8m + k having ≥ 2^(t - 1) exact-first-power odd prime factors, reducing the count
   to the Turán-Kubilius / Hardy-Ramanujan sub-half-normal-order sieve (H2).
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1

open Filter Asymptotics
open scoped Classical BigOperators

/-- **Nicolas-Serre Hecke nilpotency of `Δ^((4^t - 1)/3) mod 2`** (CRAS 350 (2012), Theorem 1):
for `t ≥ 2` and `k = (4^t - 1)/3` (code `(0, 2^(t-1) - 1)`), any composition of `2^(t - 1)` odd-prime
mod-2 Hecke operators `T_p : a ↦ (n ↦ a (n * p) + [p ∣ n] a (n / p))` annihilates `delta^k`. -/
def H1 : Prop :=
  let delta : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0
  ∀ (t : ℕ), 2 ≤ t → ∀ (l : List ℕ), l.length = 2 ^ (t - 1) →
    (∀ p ∈ l, Nat.Prime p ∧ p ≠ 2) →
    ∀ u : ℕ,
      l.foldr (fun p (a : ℕ → ZMod 2) r => a (r * p) + if p ∣ r then a (r / p) else 0)
        (fun n => PowerSeries.coeff n (delta ^ ((4 ^ t - 1) / 3))) u = 0

/-- **Hardy-Ramanujan / Turán-Kubilius sub-half-normal-order bound along `8m + k`**:
eventually as `x → ∞`, for any odd shift `k ≤ x` and any threshold `B ≤ (1/2) * log log x`, at most
`x / 8` integers `m ≤ x` have `< B` odd primes dividing `8m + k` to the exact first power. -/
def H2 : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ (k B : ℕ), Odd k → (k : ℝ) ≤ x →
    (B : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Real.log x) →
    (({m : ℕ | (m : ℝ) ≤ x ∧
        ({p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.ncard < B)}.ncard : ℝ)
      ≤ x / 8)

section Helpers

private lemma odd_sq_mod8 {n : ℕ} (hodd : n % 2 = 1) (hsq : n.sqrt ^ 2 = n) :
    1 ≤ n ∧ n % 8 = 1 := by
  have hs_odd : n.sqrt % 2 = 1 := by
    by_contra hev
    have h0 : n.sqrt % 2 = 0 := by omega
    have : n % 2 = 0 := by rw [← hsq, Nat.pow_mod, h0]
    omega
  set q := n.sqrt / 2
  have hs_eq : n.sqrt = 2 * q + 1 := by omega
  have hmul_even : Even (q * (q + 1)) := Nat.even_mul_succ_self q
  obtain ⟨r, hr⟩ := hmul_even
  have hn_eq : n = 8 * r + 1 := by
    rw [← hsq, hs_eq]
    linarith [hr]
  omega

private lemma coeff_delta_pow_support (k : ℕ) :
    let delta : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
      if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0
    ∀ n : ℕ, PowerSeries.coeff n (delta ^ k) ≠ 0 → k ≤ n ∧ n % 8 = k % 8 := by
  intro delta
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero, PowerSeries.coeff_one] at hn
    split_ifs at hn with h0
    · subst h0; exact ⟨le_rfl, rfl⟩
    · exact absurd rfl hn
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul] at hn
    obtain ⟨ab, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hab_sum : ab.1 + ab.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab_mem
    have h1 : PowerSeries.coeff ab.1 (delta ^ k) ≠ 0 := left_ne_zero_of_mul hab_ne
    have h2 : PowerSeries.coeff ab.2 delta ≠ 0 := right_ne_zero_of_mul hab_ne
    obtain ⟨hle1, hmod1⟩ := ih ab.1 h1
    simp only [delta, PowerSeries.coeff_mk] at h2
    split_ifs at h2 with hodd_sq
    · obtain ⟨hle2, hmod2⟩ := odd_sq_mod8 hodd_sq.1 hodd_sq.2
      omega
    · exact absurd rfl h2

private lemma hecke_fold_nodup (a : ℕ → ZMod 2) :
    ∀ (l : List ℕ) (u : ℕ), l.Nodup → (∀ p ∈ l, Nat.Prime p ∧ ¬ p ∣ u) →
      l.foldr (fun p (f : ℕ → ZMod 2) r => f (r * p) + if p ∣ r then f (r / p) else 0) a u =
        a (u * l.prod) := by
  intro l
  induction l with
  | nil =>
    intro u _ _
    simp
  | cons p l ih =>
    intro u hnodup hcop
    obtain ⟨hp_not_mem, hnodup_l⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hp_prime, hp_ndvd_u⟩ := hcop p List.mem_cons_self
    simp only [List.foldr_cons, if_neg hp_ndvd_u, add_zero, List.prod_cons]
    have hcop' : ∀ q ∈ l, Nat.Prime q ∧ ¬ q ∣ u * p := by
      intro q hq
      obtain ⟨hq_prime, hq_ndvd_u⟩ := hcop q (List.mem_cons_of_mem p hq)
      refine ⟨hq_prime, fun hqp => ?_⟩
      rcases hq_prime.dvd_mul.mp hqp with hqu | hqp'
      · exact hq_ndvd_u hqu
      · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp'
        exact hp_not_mem (hqp_eq ▸ hq)
    rw [ih (u * p) hnodup_l hcop', mul_assoc]

private lemma prod_primes_dvd_exact {N : ℕ} :
    ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N) →
      (∏ p ∈ s, p) ∣ N ∧ ∀ p ∈ s, ¬ p ∣ (N / ∏ q ∈ s, q) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro p s hp_not_mem ih hs
    have hs_sub : ∀ q ∈ s, Nat.Prime q ∧ q ∣ N ∧ ¬ q ^ 2 ∣ N :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨hprod_dvd, hcop_quot⟩ := ih hs_sub
    obtain ⟨hp_prime, hp_dvd, hp_nsq⟩ := hs p (Finset.mem_insert_self p s)
    let P := ∏ q ∈ s, q
    have hN_eq : N = P * (N / P) := (Nat.mul_div_cancel' hprod_dvd).symm
    have hp_not_dvd_P : ¬ p ∣ P := by
      intro hpP
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hpP
      obtain ⟨q, hq_mem, hpq⟩ := hpP
      have hq_prime := (hs_sub q hq_mem).1
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hp_not_mem (this ▸ hq_mem)
    have hp_dvd_quot : p ∣ N / P := by
      rw [hN_eq] at hp_dvd
      rcases hp_prime.dvd_mul.mp hp_dvd with hpP | hpQ
      · exact absurd hpP hp_not_dvd_P
      · exact hpQ
    rw [Finset.prod_insert hp_not_mem]
    have hins_dvd : p * P ∣ N := by
      obtain ⟨u, hu⟩ := hp_dvd_quot
      refine ⟨u, ?_⟩
      rw [hN_eq, hu]
      ring
    refine ⟨hins_dvd, ?_⟩
    intro q hq
    have hquot_eq : N / (p * P) = (N / P) / p := by
      rw [mul_comm p P, Nat.div_div_eq_div_mul]
    rw [hquot_eq]
    rcases Finset.mem_insert.mp hq with hqp | hq_s
    · subst q
      intro hp_u
      obtain ⟨u, hu⟩ := hp_dvd_quot
      have hp_pos : 0 < p := hp_prime.pos
      have hu_eq : (N / P) / p = u := by rw [hu, Nat.mul_div_cancel_left u hp_pos]
      rw [hu_eq] at hp_u
      obtain ⟨v, hv⟩ := hp_u
      apply hp_nsq
      refine ⟨P * v, ?_⟩
      rw [hN_eq, hu, hv]
      ring
    · intro hq_u
      apply hcop_quot q hq_s
      obtain ⟨u, hu⟩ := hp_dvd_quot
      have hp_pos : 0 < p := hp_prime.pos
      have hu_eq : (N / P) / p = u := by rw [hu, Nat.mul_div_cancel_left u hp_pos]
      rw [hu_eq] at hq_u
      rw [hu]
      exact dvd_mul_of_dvd_right hq_u p

private lemma odd_geom4 (t : ℕ) (ht : 1 ≤ t) :
    3 * (∑ j ∈ Finset.range t, 4 ^ j) + 1 = 4 ^ t ∧ Odd ((4 ^ t - 1) / 3) := by
  have hsum : ∀ m : ℕ, 3 * (∑ j ∈ Finset.range m, 4 ^ j) + 1 = 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; linarith [pow_succ 4 m]
  have h1 := hsum t
  refine ⟨h1, ?_⟩
  have hdiv : (4 ^ t - 1) / 3 = ∑ j ∈ Finset.range t, 4 ^ j := by omega
  rw [hdiv]
  rcases t with _ | m
  · omega
  · rw [Finset.sum_range_succ' _ m]
    simp only [pow_zero]
    refine ⟨2 * ∑ k ∈ Finset.range m, 4 ^ k, ?_⟩
    have h4 : ∑ x ∈ Finset.range m, 4 ^ (x + 1) = 4 * ∑ x ∈ Finset.range m, 4 ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith

private lemma exists_dyadic_scale :
    ∀ᶠ x : ℝ in atTop, ∃ t : ℕ,
      2 ≤ t ∧
      Real.log (Real.log x) ≤ 2 * (2 : ℝ) ^ t ∧
      ((2 ^ (t - 1) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Real.log x) ∧
      16 * (2 : ℝ) ^ t ≤ Real.sqrt x ∧
      (((4 ^ t - 1) / 3 : ℕ) : ℝ) ≤ x := by
  have hlit1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 16)
  have hlit2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hlit1, hlit2, eventually_ge_atTop (Real.exp (Real.exp 4))] with x h1 h2 hx
  have hexp4_pos : 0 < Real.exp 4 := Real.exp_pos 4
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : Real.exp 4 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 4)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hexp4_pos hlogx_ge
  have hllx_ge4 : 4 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log hexp4_pos hlogx_ge
  let m : ℕ := ⌊Real.log (Real.log x)⌋₊
  have hm_ge4 : 4 ≤ m := Nat.le_floor hllx_ge4
  let t : ℕ := Nat.log 2 m
  have ht_ge2 : 2 ≤ t := by
    have : Nat.log 2 4 ≤ Nat.log 2 m := Nat.log_mono_right hm_ge4
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  have hpow_le_m : 2 ^ t ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt_pow : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have h2t_le_llx : (2 : ℝ) ^ t ≤ Real.log (Real.log x) := by
    calc (2 : ℝ) ^ t = ((2 ^ t : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (m : ℝ) := by exact_mod_cast hpow_le_m
      _ ≤ Real.log (Real.log x) := Nat.floor_le (by linarith)
  have hllx_le_2 : Real.log (Real.log x) ≤ 2 * (2 : ℝ) ^ t := by
    have hlt : Real.log (Real.log x) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le : m + 1 ≤ 2 * 2 ^ t := by
      have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      omega
    have hm_r : (m : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ t := by exact_mod_cast hm_le
    linarith
  have hhalf : ((2 ^ (t - 1) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Real.log x) := by
    have hmul2 : 2 * 2 ^ (t - 1) = 2 ^ t := by
      rcases t with _ | t'
      · omega
      · simp [pow_succ, mul_comm]
    have hr : 2 * ((2 ^ (t - 1) : ℕ) : ℝ) = (2 : ℝ) ^ t := by exact_mod_cast hmul2
    linarith
  have hllx_le_lx : Real.log (Real.log x) ≤ Real.log x :=
    le_trans (Real.log_le_sub_one_of_pos hlogx_pos) (by linarith)
  have h16 : 16 * (2 : ℝ) ^ t ≤ Real.sqrt x := by
    rw [Real.norm_of_nonneg (le_of_lt hlogx_pos),
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx_pos) _),
        ← Real.sqrt_eq_rpow] at h1
    linarith
  have hk_le_x : (((4 ^ t - 1) / 3 : ℕ) : ℝ) ≤ x := by
    rw [Real.norm_of_nonneg (le_of_lt hlogx_pos),
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx_pos) _), one_mul] at h2
    have h4t : ((4 ^ t : ℕ) : ℝ) = ((2 : ℝ) ^ t) ^ 2 := by
      have : (4 : ℝ) ^ t = ((2 : ℝ) ^ 2) ^ t := by norm_num
      push_cast; rw [this, ← pow_mul, mul_comm 2 t, pow_mul]
    have hpow_le : ((2 : ℝ) ^ t) ^ 2 ≤ (x ^ (1 / 4 : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hx12 : (x ^ (1 / 4 : ℝ)) ^ 2 ≤ x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]
      have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (Real.exp 4)]) hx
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) * (2 : ℕ) ≤ 1)
    have hdiv_nat : (4 ^ t - 1) / 3 ≤ 4 ^ t :=
      le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    have hdiv_r : (((4 ^ t - 1) / 3 : ℕ) : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
    linarith
  exact ⟨t, ht_ge2, hllx_le_2, hhalf, h16, hk_le_x⟩

end Helpers

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_even_R2.H2 := by
  intro hnilp hsieve
  let delta : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0
  filter_upwards [exists_dyadic_scale, hsieve, eventually_ge_atTop 1] with x hscale hsx hx1
  obtain ⟨t, ht2, hllx_le, hhalf, h16, hk_le_x⟩ := hscale
  let k : ℕ := (4 ^ t - 1) / 3
  have hk_odd : Odd k := (odd_geom4 t (by omega)).2
  refine ⟨t, by omega, hllx_le, h16, ?_⟩
  let A : Set ℕ := {n : ℕ | (n : ℝ) ≤ 8 * x + (k : ℝ) ∧ PowerSeries.coeff n (delta ^ k) ≠ 0}
  let Mset : Set ℕ := {m : ℕ | (m : ℝ) ≤ x ∧
    {p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.ncard < 2 ^ (t - 1)}
  have hM_fin : Mset.Finite :=
    (Set.finite_le_nat ⌊x⌋₊).subset fun m hm => Nat.le_floor hm.1
  have hmap_sub : A ⊆ (fun m => 8 * m + k) '' Mset := by
    intro n hn
    obtain ⟨hn_hi, hn_ne⟩ := hn
    obtain ⟨hk_le_n, hn_mod⟩ := coeff_delta_pow_support k n hn_ne
    let m := (n - k) / 8
    have hn_eq : n = 8 * m + k := by omega
    refine ⟨m, ⟨?_, ?_⟩, hn_eq.symm⟩
    · have : (8 : ℝ) * (m : ℝ) + (k : ℝ) ≤ 8 * x + (k : ℝ) := by
        have hcast : ((8 * m + k : ℕ) : ℝ) = 8 * (m : ℝ) + (k : ℝ) := by push_cast; ring
        rw [← hcast, ← hn_eq]
        exact hn_hi
      linarith
    · by_contra hge
      have hge' : 2 ^ (t - 1) ≤
          {p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.ncard := by omega
      have hP_fin : {p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.Finite := by
        refine (Set.finite_le_nat (8 * m + k)).subset fun p hp => ?_
        have hN_pos : 0 < 8 * m + k := by
          obtain ⟨_, hk_eq⟩ := hk_odd
          omega
        exact Nat.le_of_dvd hN_pos hp.2.2.1
      let Pfin : Finset ℕ := hP_fin.toFinset
      have hPfin_card : 2 ^ (t - 1) ≤ Pfin.card := by
        rwa [← Set.ncard_eq_toFinset_card _ hP_fin]
      obtain ⟨s, hs_sub_fin, hs_card⟩ := Finset.exists_subset_card_eq hPfin_card
      have hs_sub : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k := by
        intro p hp
        exact (hP_fin.mem_toFinset).mp (hs_sub_fin hp)
      have hs_fin : ∀ p ∈ s, Nat.Prime p ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k := by
        intro p hp
        have hps := hs_sub p hp
        exact ⟨hps.1, hps.2.2.1, hps.2.2.2⟩
      obtain ⟨hprod_dvd, hcop_quot⟩ := prod_primes_dvd_exact s hs_fin
      let u := (8 * m + k) / ∏ q ∈ s, q
      let l := s.toList
      have hl_len : l.length = 2 ^ (t - 1) := by rw [Finset.length_toList, hs_card]
      have hl_odd : ∀ p ∈ l, Nat.Prime p ∧ p ≠ 2 := by
        intro p hp
        have hps := hs_sub p (Finset.mem_toList.mp hp)
        exact ⟨hps.1, hps.2.1⟩
      have hl_cop : ∀ p ∈ l, Nat.Prime p ∧ ¬ p ∣ u := by
        intro p hp
        have hpm := Finset.mem_toList.mp hp
        exact ⟨(hs_sub p hpm).1, hcop_quot p hpm⟩
      have hzero := hnilp t ht2 l hl_len hl_odd u
      rw [hecke_fold_nodup _ l u (Finset.nodup_toList s) hl_cop] at hzero
      have hprod_eq : l.prod = ∏ q ∈ s, q := Finset.prod_toList s
      rw [hprod_eq, Nat.div_mul_cancel hprod_dvd, ← hn_eq] at hzero
      exact hn_ne hzero
  have hA_le_M : A.ncard ≤ Mset.ncard := by
    refine le_trans (Set.ncard_le_ncard hmap_sub (hM_fin.image _)) ?_
    exact Set.ncard_image_le hM_fin
  have hA_r : (A.ncard : ℝ) ≤ (Mset.ncard : ℝ) := by exact_mod_cast hA_le_M
  exact le_trans hA_r (hsx k (2 ^ (t - 1)) hk_odd hk_le_x hhalf)

end OMA.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1
