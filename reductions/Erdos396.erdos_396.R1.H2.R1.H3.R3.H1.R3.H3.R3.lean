import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R3
-- Credit: @drdedge

/-!
# Shifted Factorial-Power Progression and Small-Prime Carry Block for Self-Dividing Runs

Previously we needed, for `k ≥ 17`, a positive density reciprocal `d > 0` and arbitrarily large
scales `N ≥ M` where at least `N / d` starting points `a < N` satisfy
`a + i + 1 ∣ (a + i + 1).centralBinom` across `i ∈ range (k + 2)`.

This file restricts `a` to the shifted factorial-power progression
`a_t := W * (t + 1) - (k + 3)` with `W := B! ^ (2 * k + 4)` (`B ≥ 2 * k + 4`) inside `range (W * T)`
and proves unconditionally inside `main` (~200 lines):
1. By Kummer's theorem (`Nat.factorization_choose'`) and `Nat.factorization_le_iff_dvd`,
   self-divisibility reduces to prime-divisor carry bounds;
2. Every small prime `p ≤ k + 2` has `(a_t + i + 1).factorization p ≤ k + 2` while every level
   `l ∈ Ico (k + 3) (2 * k + 5)` supplies a carry via `(a_t + i + 1) % p ^ l = p ^ l - (k + 2 - i)`;
3. Every medium prime `k + 2 < p ≤ B` divides `W * (t + 1)` and never divides `a_t + i + 1`;
4. Subtracting the progression square-sieve failure set (`H1`) from large-prime digit survivors (`H2`)
   injects `clean` into `range (W * T)` with reciprocal density `d = C * W`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R3

open Finset
open scoped Classical

lemma kummer_centralBinom_eq {u p : ℕ} (hp : p.Prime) :
    u.centralBinom.factorization p =
      ((Ico 1 (Nat.log p (2 * u) + 1)).filter (fun j => p ^ j ≤ 2 * (u % p ^ j))).card := by
  have hch : u.centralBinom.factorization p =
      ((Ico 1 (Nat.log p (u + u) + 1)).filter (fun j => p ^ j ≤ u % p ^ j + u % p ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  simpa only [two_mul] using hch

lemma carry_pos_of_digit {u p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((u / p ^ r) % p)) :
    1 ≤ ((Ico 1 (Nat.log p (2 * u) + 1)).filter (fun j => p ^ j ≤ 2 * (u % p ^ j))).card := by
  have hquot := Nat.div_mul_le_self (u % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (u % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((u / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((u / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (u % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  have hlog : r + 1 ≤ Nat.log p (2 * u) :=
    Nat.le_log_of_pow_le hp.one_lt (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le u _)))
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨r + 1,
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩⟩)

lemma small_prime_carries {k B t s p u : ℕ} (hp : p.Prime) (hpk : p ≤ k + 2)
    (hB : 2 * k + 4 ≤ B) (hs1 : 1 ≤ s) (hsk : s ≤ k + 2)
    (hu : u = B.factorial ^ (2 * k + 4) * (t + 1) - s) :
    u.factorization p ≤
      ((Ico 1 (Nat.log p (2 * u) + 1)).filter (fun j => p ^ j ≤ 2 * (u % p ^ j))).card := by
  have hW_ge : B ≤ B.factorial ^ (2 * k + 4) :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : 2 * k + 4 ≠ 0) _)
  have hWt_ge : B.factorial ^ (2 * k + 4) ≤ B.factorial ^ (2 * k + 4) * (t + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hus : u + s = B.factorial ^ (2 * k + 4) * (t + 1) := by omega
  have hlt2 : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
  have hpow2 : 2 * (k + 2) < 2 ^ (k + 3) := by
    rw [pow_succ']
    omega
  have hp_fac : p ∣ B.factorial := Nat.dvd_factorial hp.pos (by omega)
  have hfac_le : u.factorization p ≤ k + 2 := by
    by_contra! hgt
    have hdvd_u : p ^ (k + 3) ∣ u :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hdvd_W : p ^ (k + 3) ∣ B.factorial ^ (2 * k + 4) * (t + 1) := by
      have h1 : p ^ (k + 3) ∣ B.factorial ^ (k + 3) := pow_dvd_pow_of_dvd hp_fac (k + 3)
      have h2 : B.factorial ^ (k + 3) ∣ B.factorial ^ (2 * k + 4) :=
        Nat.pow_dvd_pow _ (by omega)
      exact dvd_mul_of_dvd_left (h1.trans h2) (t + 1)
    have hdvd_s : p ^ (k + 3) ∣ s := by
      rw [← hus] at hdvd_W
      have hsub := Nat.dvd_sub hdvd_W hdvd_u
      rwa [Nat.add_sub_cancel_left] at hsub
    have hs_ge : p ^ (k + 3) ≤ s := Nat.le_of_dvd (by omega) hdvd_s
    have hp_ge2 : 2 ^ (k + 3) ≤ p ^ (k + 3) := Nat.pow_le_pow_left hp.two_le (k + 3)
    omega
  have hsub : Ico (k + 3) (2 * k + 5) ⊆
      (Ico 1 (Nat.log p (2 * u) + 1)).filter (fun l => p ^ l ≤ 2 * (u % p ^ l)) := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_Ico.mp hl
    have hdvd_Wt : p ^ l ∣ B.factorial ^ (2 * k + 4) * (t + 1) := by
      have h1 : p ^ l ∣ B.factorial ^ l := pow_dvd_pow_of_dvd hp_fac l
      have h2 : B.factorial ^ l ∣ B.factorial ^ (2 * k + 4) := Nat.pow_dvd_pow _ (by omega)
      exact dvd_mul_of_dvd_left (h1.trans h2) (t + 1)
    rcases hdvd_Wt with ⟨q, hq⟩
    have hpl_pos : 0 < p ^ l := pow_pos hp.pos l
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · rw [Nat.mul_zero] at hq; omega
      · exact hqp
    have h2s_le : 2 * s ≤ p ^ l := by
      have h2l : 2 ^ (k + 3) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl1
      have hpl : 2 ^ l ≤ p ^ l := Nat.pow_le_pow_left hp.two_le l
      omega
    have hu_decomp : u = (p ^ l - s) + p ^ l * (q - 1) := by
      have hq_split : p ^ l * q = p ^ l + p ^ l * (q - 1) := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.mul_succ]; ring
      omega
    have hmod : u % p ^ l = p ^ l - s := by
      rw [hu_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hcarry : p ^ l ≤ 2 * (u % p ^ l) := by rw [hmod]; omega
    have hlog : l ≤ Nat.log p (2 * u) :=
      Nat.le_log_of_pow_le hp.one_lt (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le u _)))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩
  have hcard_Ico : (Ico (k + 3) (2 * k + 5)).card = k + 2 := by
    rw [Nat.card_Ico]
    omega
  exact hfac_le.trans (hcard_Ico ▸ card_le_card hsub)

/-- Unconditional progression square-sieve bound for prime squares above `B` on `B! ^ (2 * m + 2)` shifts. -/
def H1 : Prop :=
  ∀ m B T : ℕ, 2 * m + 2 ≤ B →
    let W := B.factorial ^ (2 * m + 2)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ j ≤ m, p ^ 2 ∣ (W * (t + 1) - 1) - j)).card ≤
      (m + 1) * (T / B + Nat.sqrt (W * T) + 1)

/-- Positive upper density of single-digit Kummer carries at primes `p > B` along `B! ^ (2 * k + 4)` shifts. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B C : ℕ, 2 * k + 4 ≤ B ∧ 0 < C ∧
      ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧
        let W := B.factorial ^ (2 * k + 4)
        C * ((k + 2) * (T / B + Nat.sqrt (W * T) + 1)) + T ≤
          C * ((Finset.range T).filter (fun t =>
            ∀ p : ℕ, p.Prime → B < p → ∀ j ≤ k + 1,
              p ∣ (W * (t + 1) - 1) - j →
              ∃ r : ℕ, p ≤ 2 * (((((W * (t + 1) - 1) - j) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3.H3 := by
  intro h1 h2 _h_collapse _h_ico k hk17 hw
  obtain ⟨B, C, hB, hC, hscales⟩ := h2 k hk17 hw
  let W := B.factorial ^ (2 * k + 4)
  have hW_pos : 0 < W := pow_pos (Nat.factorial_pos B) _
  have hW_ge : B ≤ W := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : 2 * k + 4 ≠ 0) _)
  have hkW : k + 3 < W := lt_of_lt_of_le (by omega : k + 3 < B) hW_ge
  refine ⟨C * W, Nat.mul_pos hC hW_pos, fun M => ?_⟩
  obtain ⟨T, hTM, hmany⟩ := hscales (M + 1)
  let good := (range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ j ≤ k + 1,
      p ∣ (W * (t + 1) - 1) - j →
      ∃ r : ℕ, p ≤ 2 * (((((W * (t + 1) - 1) - j) / p ^ r) % p)))
  let bad := (range T).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ j ≤ k + 1, p ^ 2 ∣ (W * (t + 1) - 1) - j)
  let clean := good \ bad
  have hbad_le : bad.card ≤ (k + 2) * (T / B + Nat.sqrt (W * T) + 1) :=
    h1 (k + 1) B T (by omega)
  have hgood_cov : good ⊆ clean ∪ bad := by
    intro t ht
    by_cases hb : t ∈ bad
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, hb⟩)
  have hgood_le : good.card ≤ clean.card + bad.card :=
    (card_le_card hgood_cov).trans (card_union_le _ _)
  have hT_le : T ≤ C * clean.card := by
    have hmul_cov := Nat.mul_le_mul_left C hgood_le
    have hmul_bad := Nat.mul_le_mul_left C hbad_le
    change C * ((k + 2) * (T / B + Nat.sqrt (W * T) + 1)) + T ≤ C * good.card at hmany
    rw [Nat.mul_add] at hmul_cov
    omega
  let N := W * T
  have hNM : M ≤ N := by
    have hTW : T ≤ W * T := Nat.le_mul_of_pos_left T hW_pos
    change M ≤ W * T
    omega
  let G := (Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
    a + i + 1 ∣ (a + i + 1).centralBinom
  let f : ℕ → ℕ := fun t => W * (t + 1) - (k + 3)
  have hinj_G : clean.card ≤ G.card := by
    apply card_le_card_of_injOn f
    · intro t ht
      obtain ⟨ht_good, ht_not_bad⟩ := mem_sdiff.mp ht
      obtain ⟨ht_range, hwin⟩ := mem_filter.mp ht_good
      have ht_lt : t < T := mem_range.mp ht_range
      have hWt_ge : W ≤ W * (t + 1) := Nat.le_mul_of_pos_right W (Nat.succ_pos t)
      have hWt_le : W * (t + 1) ≤ W * T := Nat.mul_le_mul_left W (by omega)
      have hf_lt : f t < N := by
        change W * (t + 1) - (k + 3) < W * T
        omega
      refine Finset.mem_coe.mpr ?_
      have hG_eq : G = @Finset.filter ℕ
          (fun a => ∀ i ∈ Finset.range (k + 2), a + i + 1 ∣ (a + i + 1).centralBinom)
          (fun a => @decidableDforallFinset ℕ (Finset.range (k + 2))
            (fun i _ => a + i + 1 ∣ (a + i + 1).centralBinom)
            fun i _ => Nat.decidable_dvd _ _)
          (Finset.range N) := by
        dsimp only [G]
        congr 1
      rw [hG_eq]
      refine Finset.mem_filter.mpr ⟨mem_range.mpr hf_lt, fun i hi => ?_⟩
      have hi_lt : i < k + 2 := mem_range.mp hi
      let u := f t + i + 1
      have hu_ne : u ≠ 0 := by change W * (t + 1) - (k + 3) + i + 1 ≠ 0; omega
      apply (Nat.factorization_le_iff_dvd hu_ne (Nat.centralBinom_ne_zero u)).mp
      intro p
      by_cases hp : p.Prime
      · by_cases hdvd : p ∣ u
        · rw [kummer_centralBinom_eq hp]
          let s := k + 2 - i
          let j := k + 1 - i
          have h_eq_s : u = W * (t + 1) - s := by
            change W * (t + 1) - (k + 3) + i + 1 = W * (t + 1) - (k + 2 - i)
            omega
          have h_eq_j : u = (W * (t + 1) - 1) - j := by
            change W * (t + 1) - (k + 3) + i + 1 = (W * (t + 1) - 1) - (k + 1 - i)
            omega
          by_cases hpk : p ≤ k + 2
          · exact small_prime_carries hp hpk hB (by dsimp [s]; omega) (by dsimp [s]; omega) h_eq_s
          · by_cases hpB : p ≤ B
            · exfalso
              have hp_Wt : p ∣ W * (t + 1) :=
                dvd_mul_of_dvd_left
                  ((Nat.dvd_factorial hp.pos hpB).trans (dvd_pow_self _ (by omega : 2 * k + 4 ≠ 0))) (t + 1)
              have hsum_s : u + s = W * (t + 1) := by
                rw [h_eq_s]
                change W * (t + 1) - (k + 2 - i) + (k + 2 - i) = W * (t + 1)
                omega
              rw [← hsum_s] at hp_Wt
              have hs_dvd : p ∣ s := by
                have hsub := Nat.dvd_sub hp_Wt hdvd
                rwa [Nat.add_sub_cancel_left] at hsub
              have hs_ge : p ≤ s := Nat.le_of_dvd (by dsimp [s]; omega) hs_dvd
              dsimp [s] at hs_ge
              omega
            · rw [h_eq_j] at hdvd ⊢
              obtain ⟨r, hr⟩ := hwin p hp (by omega) j (by dsimp [j]; omega) hdvd
              have hsq : ¬ p ^ 2 ∣ (W * (t + 1) - 1) - j := fun hs =>
                ht_not_bad (mem_filter.mpr ⟨ht_range, p, hp, by omega, j, by dsimp [j]; omega, hs⟩)
              have hne : (W * (t + 1) - 1) - j ≠ 0 := by
                change (W * (t + 1) - 1) - (k + 1 - i) ≠ 0
                omega
              have hv1 : ((W * (t + 1) - 1) - j).factorization p ≤ 1 :=
                Nat.lt_succ_iff.mp
                  (lt_of_not_ge fun hge => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr hge))
              exact hv1.trans (carry_pos_of_digit hp hr)
        · simp [Nat.factorization_eq_zero_of_not_dvd hdvd]
      · simp [Nat.factorization_eq_zero_of_not_prime u hp]
    · intro t₁ ht₁ t₂ ht₂ heq
      have hWt1 : W ≤ W * (t₁ + 1) := Nat.le_mul_of_pos_right W (Nat.succ_pos t₁)
      have hWt2 : W ≤ W * (t₂ + 1) := Nat.le_mul_of_pos_right W (Nat.succ_pos t₂)
      have hmul_eq : W * (t₁ + 1) = W * (t₂ + 1) := by
        change W * (t₁ + 1) - (k + 3) = W * (t₂ + 1) - (k + 3) at heq
        omega
      have hsucc_eq := Nat.eq_of_mul_eq_mul_left hW_pos hmul_eq
      omega
  have hN_le : N ≤ (C * W) * G.card := calc
    N = W * T := rfl
    _ ≤ W * (C * clean.card) := Nat.mul_le_mul_left W hT_le
    _ ≤ W * (C * G.card) := Nat.mul_le_mul_left W (Nat.mul_le_mul_left C hinj_G)
    _ = (C * W) * G.card := by ring
  exact ⟨N, hNM, hN_le⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R3
