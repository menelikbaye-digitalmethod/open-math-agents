import OMAStatements.S_oeis_a347255
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace OMA.P_oeis_a347255

open OMA.S_oeis_a347255 Filter Topology

private lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0) := by
  intro hs
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0
  have hq_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let ε : ℝ := (2 * (q.totient : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := (hs.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds (by linarith : ∑' n, f n - ε < ∑' n, f n))).exists
  have htail : ∑' n, f (n + N) < ε := by have := hs.sum_add_tsum_nat_add N; linarith
  have hnp_sum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  let B_N : ℝ := ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt.residueClass a n
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  have hbound : ∀ x ∈ Set.Ioc (1 : ℝ) 2, (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ C_np + B_N + ε / (x - 1) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hsum_all : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx1)
    let g_np : ℕ → ℝ := fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x
    let g_p : ℕ → ℝ := fun n => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x
    have hgnp_le : ∀ n, g_np n ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) := by
      intro n; dsimp only [g_np]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity) ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hx1.le
    have hgnp_sum : Summable g_np := hnp_sum.of_nonneg_of_le (fun n => by
      dsimp only [g_np]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity) hgnp_le
    have hgp_sum : Summable g_p := hsum_all.of_nonneg_of_le
      (fun n => by dsimp only [g_p]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity)
      (fun n => div_le_div_of_nonneg_right (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity))
    have hsplit : ∑' n, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x = (∑' n, g_np n) + (∑' n, g_p n) := by
      rw [← hgnp_sum.tsum_add hgp_sum]
      refine tsum_congr fun n => ?_
      dsimp only [g_np, g_p]; rw [← add_div]; split_ifs <;> simp
    have h1 : ∑' n, g_np n ≤ C_np := hgnp_sum.tsum_le_tsum hgnp_le hnp_sum
    have h2 : ∑' n, g_p n = (∑ n ∈ Finset.range N, g_p n) + ∑' n, g_p (n + N) := (hgp_sum.sum_add_tsum_nat_add N).symm
    have h2a : ∑ n ∈ Finset.range N, g_p n ≤ B_N := Finset.sum_le_sum fun n _ => by
      dsimp only [g_p]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ArithmeticFunction.vonMangoldt.residueClass_apply_zero]
      · have hnn := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        split_ifs
        · exact div_le_self hnn (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
        · rw [zero_div]; exact hnn
    have h2b_le : ∀ n, g_p (n + N) ≤ (x - 1)⁻¹ * f (n + N) := fun n => by
      dsimp only [g_p, f]
      by_cases hpr : (n + N).Prime
      · by_cases hmod : ((n + N : ℕ) : ZMod q) = a
        · rw [if_pos hpr, if_pos ⟨hpr, hmod⟩]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = Real.log (n + N : ℕ) := by
            simp [ArithmeticFunction.vonMangoldt.residueClass, hmod, ArithmeticFunction.vonMangoldt_apply_prime hpr]
          rw [hrc]
          have hm : (0 : ℝ) < (n + N : ℕ) := by exact_mod_cast hpr.pos
          have hlog : (x - 1) * Real.log (n + N : ℕ) ≤ ((n + N : ℕ) : ℝ) ^ (x - 1) := by
            rw [← Real.log_rpow hm]; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm (x - 1))]
          have hrpow : ((n + N : ℕ) : ℝ) ^ x = ((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ) := by
            conv_lhs => rw [show x = (x - 1) + 1 by ring]
            rw [Real.rpow_add hm, Real.rpow_one]
          rw [hrpow, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (((n + N : ℕ) : ℝ)⁻¹ * (((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ))) = ((n + N : ℕ) : ℝ) ^ (x - 1) := by field_simp
          linarith
        · rw [if_pos hpr, if_neg (fun h => hmod h.2), mul_zero]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = 0 := by
            rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem]; simpa using hmod
          rw [hrc, zero_div]
      · rw [if_neg hpr, if_neg (fun h => hpr h.1), zero_div, mul_zero]
    have h2b : ∑' n, g_p (n + N) ≤ ε / (x - 1) := by
      have hs_tail : Summable (fun n => f (n + N)) := (summable_nat_add_iff N).mpr hs
      have hgp_tail : Summable (fun n => g_p (n + N)) := (summable_nat_add_iff N).mpr hgp_sum
      calc ∑' n, g_p (n + N) ≤ ∑' n, (x - 1)⁻¹ * f (n + N) := hgp_tail.tsum_le_tsum h2b_le (hs_tail.mul_left _)
        _ = (x - 1)⁻¹ * ∑' n, f (n + N) := tsum_mul_left
        _ ≤ (x - 1)⁻¹ * ε := mul_le_mul_of_nonneg_left htail.le (by positivity)
        _ = ε / (x - 1) := by rw [div_eq_inv_mul]
    have hlow := hC hx
    linarith
  let K : ℝ := max 1 (C + C_np + B_N)
  have hK : 1 ≤ K := le_max_left _ _
  let x0 : ℝ := 1 + min 1 (ε / (2 * K))
  have hx0 : x0 ∈ Set.Ioc (1 : ℝ) 2 := ⟨by dsimp only [x0]; linarith [lt_min one_pos (show 0 < ε / (2 * K) by positivity)],
    by dsimp only [x0]; linarith [min_le_left (1 : ℝ) (ε / (2 * K))]⟩
  have hb := hbound x0 hx0
  have hsub : (q.totient : ℝ)⁻¹ - ε = ε := by dsimp only [ε]; field_simp; ring
  have hpos : 0 < x0 - 1 := sub_pos.mpr hx0.1
  have hle : x0 - 1 ≤ ε / (2 * K) := by rw [show x0 - 1 = min 1 (ε / (2 * K)) by dsimp only [x0]; ring]; exact min_le_right _ _
  have h1 : ε / (x0 - 1) ≤ K := by
    have : (q.totient : ℝ)⁻¹ / (x0 - 1) - ε / (x0 - 1) ≤ C + C_np + B_N := by linarith
    rw [← sub_div, hsub] at this
    exact this.trans (le_max_right _ _)
  have h2 : 2 * K ≤ ε / (x0 - 1) := (le_div_iff₀ hpos).mpr (by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * K by positivity)).mp hle; linarith)
  linarith

private lemma exists_finset_prod_lt (d : ℕ) (hd : d.Coprime 10) (hdlt : d < 10) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 10 = d) ∧
      ∏ p ∈ P, (1 - (1 : ℝ) / p) < δ := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod 10) = (d : ZMod 10) then (1 : ℝ) / (n : ℝ) else 0
  have hunit : IsUnit (d : ZMod 10) := (ZMod.isUnit_iff_coprime d 10).mpr hd
  have hns : ¬ Summable f := not_summable_prime_recip_mod hunit
  have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by dsimp only [f]; split_ifs <;> positivity)).mp hns
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (Real.log (1 / δ))).exists
  let P := (Finset.range N).filter (fun n => n.Prime ∧ n % 10 = d)
  refine ⟨P, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have hsum_eq : ∑ p ∈ P, (1 : ℝ) / p = ∑ n ∈ Finset.range N, f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f]
    have hiff : (n : ZMod 10) = (d : ZMod 10) ↔ n % 10 = d := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hdlt]
    simp [hiff]
  have hprod_le : ∏ p ∈ P, (1 - (1 : ℝ) / p) ≤ Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le
      have : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
  have hexp_lt : Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) < δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_lt_exp.mpr
    rw [hsum_eq]
    have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    linarith
  exact hprod_le.trans_lt hexp_lt

private lemma card_sieved_res (r0 : ℕ) (hr0 : r0 < 20) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ ¬ p ∣ 20) →
      ((Finset.range (20 * ∏ p ∈ P, p)).filter (fun r => r % 20 = r0 ∧ ∀ p ∈ P, ¬ p ∣ r)).card =
        ∏ p ∈ P, (p - 1) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    have hset : (Finset.range (20 * 1)).filter (fun r => r % 20 = r0 ∧ True) = {r0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, and_true, mul_one]
      constructor
      · rintro ⟨hr, hmod⟩; rwa [Nat.mod_eq_of_lt hr] at hmod
      · rintro rfl; exact ⟨hr0, Nat.mod_eq_of_lt hr0⟩
    simpa using congrArg Finset.card hset
  | insert p P hpP ih =>
    intro hP
    have hp : p.Prime := (hP p (Finset.mem_insert_self p P)).1
    have hp20 : ¬ p ∣ 20 := (hP p (Finset.mem_insert_self p P)).2
    have hP' : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ 20 := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    let M := 20 * ∏ q ∈ P, q
    have hMpos : 0 < M := Nat.mul_pos (by decide) (Finset.prod_pos fun q hq => (hP' q hq).1.pos)
    have hMprod : 20 * ∏ q ∈ insert p P, q = p * M := by
      rw [Finset.prod_insert hpP]; dsimp only [M]; ring
    have hpM : ¬ p ∣ M := by
      intro hd
      rcases hp.dvd_mul.mp hd with h20 | hprod
      · exact hp20 h20
      · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hprod
        exact hpP (((Nat.prime_dvd_prime_iff_eq hp (hP' q hq).1).mp hpq) ▸ hq)
    let A := (Finset.range M).filter (fun a => a % 20 = r0 ∧ ∀ q ∈ P, ¬ q ∣ a)
    let B := (Finset.range (p * M)).filter (fun r => r % 20 = r0 ∧ ∀ q ∈ insert p P, ¬ q ∣ r)
    rw [hMprod, Finset.prod_insert hpP]
    change B.card = (p - 1) * ∏ q ∈ P, (q - 1)
    rw [← ih hP']
    have hmaps : ∀ r ∈ B, r % M ∈ A := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨_, hr20, hrP⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hMpos), ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 20 _)]; exact hr20
      · intro q hq
        have hqM : q ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) 20
        rw [Nat.dvd_mod_iff hqM]
        exact hrP q (Finset.mem_insert_of_mem hq)
    have hfib : ∀ a ∈ A, (B.filter (fun r => r % M = a)).card = p - 1 := by
      intro a ha
      have ha_lt : a < M := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have ha20 : a % 20 = r0 := (Finset.mem_filter.mp ha).2.1
      have haP : ∀ q ∈ P, ¬ q ∣ a := (Finset.mem_filter.mp ha).2.2
      have : Fact p.Prime := ⟨hp⟩
      have hMne : (M : ZMod p) ≠ 0 := fun h0 => hpM ((ZMod.natCast_eq_zero_iff M p).mp h0)
      let k0 : ℕ := (-(a : ZMod p) * (M : ZMod p)⁻¹).val
      have hk0_lt : k0 < p := ZMod.val_lt _
      have hbij : (B.filter (fun r => r % M = a)).card = ((Finset.range p).erase k0).card := by
        refine Finset.card_bij (fun r _ => r / M) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrB, hrmod⟩
          rcases Finset.mem_filter.mp hrB with ⟨hrlt, _, hrP⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
            have := Finset.mem_range.mp hrlt; rwa [mul_comm]))⟩
          intro hk0
          apply hrP p (Finset.mem_insert_self p P)
          rw [← ZMod.natCast_eq_zero_iff, ← Nat.mod_add_div r M, hrmod, hk0]
          push_cast
          rw [ZMod.natCast_zmod_val]
          simp [mul_assoc, mul_comm (M : ZMod p), inv_mul_cancel₀ hMne]
        · intro r1 hr1 r2 hr2 hdiv
          have hm1 := (Finset.mem_filter.mp hr1).2
          have hm2 := (Finset.mem_filter.mp hr2).2
          rw [← Nat.mod_add_div r1 M, ← Nat.mod_add_div r2 M, hm1, hm2, hdiv]
        · intro k hk
          rcases Finset.mem_erase.mp hk with ⟨hkne, hklt⟩
          rw [Finset.mem_range] at hklt
          refine ⟨a + M * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
          · rw [Finset.mem_range]
            have h1 : M * k + M ≤ M * p := by
              have : k + 1 ≤ p := hklt
              calc M * k + M = M * (k + 1) := by ring
                _ ≤ M * p := Nat.mul_le_mul_left M this
            rw [mul_comm p M]; omega
          · rw [show M * k = 20 * ((∏ q ∈ P, q) * k) by dsimp only [M]; ring,
              Nat.add_mul_mod_self_left, ha20]
          · intro q hq
            rcases Finset.mem_insert.mp hq with hqp | hqP
            · rw [hqp]
              intro hd
              have hZ : (a : ZMod p) + (M : ZMod p) * (k : ZMod p) = 0 := by
                have := (ZMod.natCast_eq_zero_iff (a + M * k) p).mpr hd
                simpa using this
              have hkZ : (k : ZMod p) = -(a : ZMod p) * (M : ZMod p)⁻¹ := by
                apply mul_left_cancel₀ hMne
                have h1 : (M : ZMod p) * (k : ZMod p) = -(a : ZMod p) := eq_neg_of_add_eq_zero_right hZ
                rw [h1, mul_comm (-(a : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hMne, one_mul]
              apply hkne
              rw [← ZMod.val_natCast_of_lt hklt, hkZ]
            · have hqM : q ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqP) 20
              intro hd
              exact haP q hqP ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqM k)).mp hd)
          · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
          · rw [Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt ha_lt, zero_add]
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_range.mpr hk0_lt), Finset.card_range]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_mod_Ico_20 (n r0 : ℕ) (hn : 3 ≤ n) (hr0 : r0 < 20) :
    ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 20 = r0)).card = 45 * 10 ^ (n - 3) := by
  have h100 : 10 ^ (n - 1) = 100 * 10 ^ (n - 3) := by
    rw [show 100 = 10 ^ 2 by decide, ← pow_add, show 2 + (n - 3) = n - 1 by omega]
  have h10' : 10 ^ n = 10 * 10 ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [← Finset.card_range (45 * 10 ^ (n - 3))]
  refine Finset.card_bij (fun m _ => (m - 10 ^ (n - 1)) / 20) ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, _⟩
    rw [Finset.mem_Ico] at hmI
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by decide)]
    omega
  · intro m1 hm1 m2 hm2 hdiv
    rcases Finset.mem_filter.mp hm1 with ⟨h1I, h1mod⟩
    rcases Finset.mem_filter.mp hm2 with ⟨h2I, h2mod⟩
    rw [Finset.mem_Ico] at h1I h2I
    have hs1 : (m1 - 10 ^ (n - 1)) % 20 = r0 := by
      have : m1 = (m1 - 10 ^ (n - 1)) + 20 * (5 * 10 ^ (n - 3)) := by omega
      rw [this, Nat.add_mul_mod_self_left] at h1mod; exact h1mod
    have hs2 : (m2 - 10 ^ (n - 1)) % 20 = r0 := by
      have : m2 = (m2 - 10 ^ (n - 1)) + 20 * (5 * 10 ^ (n - 3)) := by omega
      rw [this, Nat.add_mul_mod_self_left] at h2mod; exact h2mod
    have heq : m1 - 10 ^ (n - 1) = m2 - 10 ^ (n - 1) := by
      rw [← Nat.mod_add_div (m1 - 10 ^ (n - 1)) 20, ← Nat.mod_add_div (m2 - 10 ^ (n - 1)) 20, hs1, hs2, hdiv]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨10 ^ (n - 1) + 20 * k + r0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [show 10 ^ (n - 1) + 20 * k + r0 = r0 + 20 * (5 * 10 ^ (n - 3) + k) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
    · rw [show 10 ^ (n - 1) + 20 * k + r0 - 10 ^ (n - 1) = r0 + 20 * k by omega,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hr0, zero_add]

theorem main_proof :
    Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) atTop (nhds (10 : ℝ)) := by
  have hdens : Tendsto (fun n : ℕ => (a n : ℝ) / (45 * (10 : ℝ) ^ (n - 3))) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨P, hP, hprod⟩ := exists_finset_prod_lt 7 (by decide) (by decide) (ε / 2) (by linarith)
    have hPndvd : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ 20 := fun p hp =>
      ⟨(hP p hp).1, fun hd => by
        have := Nat.le_of_dvd (by decide) hd
        have := (hP p hp).2
        have h717 : p = 7 ∨ p = 17 := by omega
        rcases h717 with rfl | rfl <;> exact absurd hd (by decide)⟩
    let M := ∏ p ∈ P, p
    have hMpos : 0 < M := Finset.prod_pos fun p hp => (hP p hp).1.pos
    let T := 20 * M
    let G := (Finset.range T).filter (fun r => r % 20 = 16 ∧ ∀ p ∈ P, ¬ p ∣ r)
    have hGcard : G.card = ∏ p ∈ P, (p - 1) := card_sieved_res 16 (by decide) P hPndvd
    have hGdiv : (G.card : ℝ) / (M : ℝ) < ε / 2 := by
      have hrat : (G.card : ℝ) / (M : ℝ) = ∏ p ∈ P, (1 - (1 : ℝ) / p) := by
        rw [hGcard]; dsimp only [M]; push_cast
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp1 : 1 ≤ p := (hP p hp).1.one_le
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
        rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp
      rw [hrat]; exact hprod
    have hmax : ∃ N0 : ℕ, 3 ≤ N0 ∧ (G.card : ℝ) / (45 * (10 : ℝ) ^ (N0 - 3)) < ε / 2 := by
      have htend : Tendsto (fun n : ℕ => (G.card : ℝ) / (45 * (10 : ℝ) ^ (n - 3))) atTop (nhds 0) := by
        have hpow : Tendsto (fun n : ℕ => (10 : ℝ) ^ (n - 3)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).comp
            (tendsto_sub_atTop_nat 3)
        have h45 : Tendsto (fun n : ℕ => 45 * (10 : ℝ) ^ (n - 3)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num) hpow
        simpa using tendsto_const_nhds.div_atTop h45
      obtain ⟨N1, hN1⟩ := (htend.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists
      refine ⟨max N1 3, by omega, lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))) hN1⟩
    obtain ⟨N0, hN03, hN0ε⟩ := hmax
    refine ⟨N0, fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans hN03 hn
    let _ := Classical.decPred IsProdEnd4
    let All := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 20 = 16)
    let Good := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter IsProdEnd4
    let Bad := All.filter (fun m => ∀ p ∈ P, ¬ p ∣ m)
    have hGood_sub : Good ⊆ All := fun m hm => by
      rcases Finset.mem_filter.mp hm with ⟨hmI, x, y, hx, hy, rfl⟩
      refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
      have hx2 : x % 20 = 4 ∨ x % 20 = 14 := by omega
      have hy2 : y % 20 = 4 ∨ y % 20 = 14 := by omega
      rw [Nat.mul_mod]
      rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> rw [h1, h2]
    have hGood_ge : All.card ≤ Good.card + Bad.card := by
      have hsub : All ⊆ Good ∪ Bad := fun m hm => by
        by_cases hbad : ∀ p ∈ P, ¬ p ∣ m
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hbad⟩)
        · push Not at hbad
          rcases hbad with ⟨p, hp, hpm⟩
          rcases Finset.mem_filter.mp hm with ⟨hmI, hm16⟩
          obtain ⟨q, hq⟩ := hpm
          have hp10 : p % 10 = 7 := (hP p hp).2
          have hqeven : 2 ∣ q := by
            have hm2 : 2 ∣ m := by omega
            rw [hq] at hm2
            rcases Nat.prime_two.dvd_mul.mp hm2 with h2p | h2q
            · exfalso; omega
            · exact h2q
          obtain ⟨y, hy⟩ := hqeven
          have hm_eq : m = (2 * p) * y := by rw [hq, hy]; ring
          have hpy : p * y = m / 2 := by
            rw [hm_eq, show 2 * p * y = 2 * (p * y) by ring, Nat.mul_div_cancel_left _ (by decide)]
          have hpy10 : (p * y) % 10 = 8 := by omega
          have hy10 : y % 10 = 4 := by rw [Nat.mul_mod, hp10] at hpy10; omega
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, 2 * p, y, by omega, hy10, hm_eq⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBad_le : Bad.card ≤ (9 * 10 ^ (n - 1) / T + 1) * G.card := by
      rw [← Finset.card_range (9 * 10 ^ (n - 1) / T + 1), ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun m => ((m - 10 ^ (n - 1)) / T, m % T)) ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmA, hmP⟩
        rcases Finset.mem_filter.mp hmA with ⟨hmI, hm16⟩
        rw [Finset.mem_Ico] at hmI
        have hTpos : 0 < T := by positivity
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hTpos), ?_, ?_⟩⟩)
        · have hdiff : m - 10 ^ (n - 1) < 9 * 10 ^ (n - 1) := by
            have : 10 ^ n = 10 * 10 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
            omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hdiff.le)
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 20 M)]; exact hm16
        · intro p hp
          have hpT : p ∣ T := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) 20
          rw [Nat.dvd_mod_iff hpT]
          exact hmP p hp
      · intro m1 hm1 m2 hm2 heq
        have h1I := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm1).1).1
        have h2I := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).1
        have hdiv : (m1 - 10 ^ (n - 1)) / T = (m2 - 10 ^ (n - 1)) / T := congrArg Prod.fst heq
        have hmod : m1 % T = m2 % T := congrArg Prod.snd heq
        have hmod' : (m1 - 10 ^ (n - 1)) % T = (m2 - 10 ^ (n - 1)) % T := by
          have hme : m1 ≡ m2 [MOD T] := hmod
          have hsub : (m1 - 10 ^ (n - 1)) + 10 ^ (n - 1) ≡ (m2 - 10 ^ (n - 1)) + 10 ^ (n - 1) [MOD T] := by
            rwa [Nat.sub_add_cancel h1I.1, Nat.sub_add_cancel h2I.1]
          exact Nat.ModEq.add_right_cancel' (10 ^ (n - 1)) hsub
        have heq_sub : m1 - 10 ^ (n - 1) = m2 - 10 ^ (n - 1) := by
          rw [← Nat.mod_add_div (m1 - 10 ^ (n - 1)) T, ← Nat.mod_add_div (m2 - 10 ^ (n - 1)) T, hmod', hdiv]
        omega
    have hAll_card : All.card = 45 * 10 ^ (n - 3) := card_mod_Ico_20 n 16 hn3 (by decide)
    have ha_eq : a n = Good.card := rfl
    have hle1 : (a n : ℝ) / (45 * (10 : ℝ) ^ (n - 3)) ≤ 1 := by
      have hcard : a n ≤ 45 * 10 ^ (n - 3) := by rw [ha_eq, ← hAll_card]; exact Finset.card_le_card hGood_sub
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)
    have hBad_div : (Bad.card : ℝ) / (45 * (10 : ℝ) ^ (n - 3)) < ε := by
      have hdiv_le : (9 * 10 ^ (n - 1) / T : ℕ) ≤ 45 * 10 ^ (n - 3) / M := by
        dsimp only [T]
        have : 9 * 10 ^ (n - 1) = 20 * (45 * 10 ^ (n - 3)) := by
          have h100 : 10 ^ (n - 1) = 100 * 10 ^ (n - 3) := by
            rw [show 100 = 10 ^ 2 by decide, ← pow_add, show 2 + (n - 3) = n - 1 by omega]
          rw [h100]; ring
        rw [this, Nat.mul_div_mul_left _ _ (by decide)]
      have hBadR : (Bad.card : ℝ) ≤ ((45 * (10 : ℝ) ^ (n - 3)) / (M : ℝ) + 1) * (G.card : ℝ) := by
        have h1 : (Bad.card : ℝ) ≤ (((45 * 10 ^ (n - 3) / M : ℕ) : ℝ) + 1) * (G.card : ℝ) := by
          exact_mod_cast hBad_le.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hdiv_le 1))
        have h2 : ((45 * 10 ^ (n - 3) / M : ℕ) : ℝ) ≤ (45 * (10 : ℝ) ^ (n - 3)) / (M : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (45 * 10 ^ (n - 3)) M
        nlinarith [Nat.cast_nonneg (α := ℝ) G.card]
      have hstep : (Bad.card : ℝ) / (45 * (10 : ℝ) ^ (n - 3)) ≤
          (G.card : ℝ) / (M : ℝ) + (G.card : ℝ) / (45 * (10 : ℝ) ^ (n - 3)) := by
        rw [div_le_iff₀ (by positivity)]
        have h45pos : (45 * (10 : ℝ) ^ (n - 3)) ≠ 0 := by positivity
        calc (Bad.card : ℝ) ≤ ((45 * (10 : ℝ) ^ (n - 3)) / (M : ℝ) + 1) * (G.card : ℝ) := hBadR
          _ = ((G.card : ℝ) / (M : ℝ) + (G.card : ℝ) / (45 * (10 : ℝ) ^ (n - 3))) * (45 * (10 : ℝ) ^ (n - 3)) := by
                field_simp
      have hG2 : (G.card : ℝ) / (45 * (10 : ℝ) ^ (n - 3)) < ε / 2 :=
        lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))) hN0ε
      linarith
    have hge : 1 - (Bad.card : ℝ) / (45 * (10 : ℝ) ^ (n - 3)) ≤ (a n : ℝ) / (45 * (10 : ℝ) ^ (n - 3)) := by
      have h1 : (45 * (10 : ℝ) ^ (n - 3)) - (Bad.card : ℝ) ≤ (a n : ℝ) := by
        have hnat : 45 * 10 ^ (n - 3) ≤ a n + Bad.card := by rw [← hAll_card, ha_eq]; exact hGood_ge
        have : (45 * (10 : ℝ) ^ (n - 3)) ≤ (a n : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hnat
        linarith
      rw [sub_le_iff_le_add, ← add_div, one_le_div (by positivity)]
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hdens_prev : Tendsto (fun n : ℕ => (a (n - 1) : ℝ) / (45 * (10 : ℝ) ^ (n - 4))) atTop (nhds 1) := by
    have h := hdens.comp (tendsto_sub_atTop_nat 1)
    refine h.congr' (eventually_atTop.mpr ⟨4, fun n hn => ?_⟩)
    simp only [Function.comp_apply, show n - 1 - 3 = n - 4 by omega]
  have hratio : Tendsto (fun n : ℕ => 10 * (((a n : ℝ) / (45 * (10 : ℝ) ^ (n - 3))) /
      ((a (n - 1) : ℝ) / (45 * (10 : ℝ) ^ (n - 4))))) atTop (nhds 10) := by
    simpa using (hdens.div hdens_prev one_ne_zero).const_mul (10 : ℝ)
  refine hratio.congr' (eventually_atTop.mpr ⟨4, fun n hn => ?_⟩)
  have hpow : (10 : ℝ) ^ (n - 3) = 10 * (10 : ℝ) ^ (n - 4) := by
    rw [← pow_succ', show n - 4 + 1 = n - 3 by omega]
  rw [hpow]
  have h10ne : (10 : ℝ) ^ (n - 4) ≠ 0 := by positivity
  field_simp

end OMA.P_oeis_a347255

theorem OMA.solution : type_of% @OMA.S_oeis_a347255.main := OMA.P_oeis_a347255.main_proof
