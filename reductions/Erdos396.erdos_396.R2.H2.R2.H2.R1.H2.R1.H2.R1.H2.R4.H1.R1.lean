import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4

/-!
# Large-prime cutoff, squarefree sieve, and bounded base-p digit reduction

This reduction splits the simultaneous large-prime density problem into two parts:

1. H1 is the unconditional sublinear prime-counting bound: for every multiplier K,
   K times the prime count up to X is at most X for all sufficiently large X
   (provable via Chebyshev's elementary central-binomial estimate).
2. H2 is the reduced large-prime density core for exponents D >= 2. It lets the
   construction choose an arbitrary upper cofactor cutoff L (eliminating all huge
   primes with MT < Lp via H1), restricts to primes p > M that divide y = M(t+1)-1-i
   only to the first power (eliminating repeated divisors p^2 | y via a reciprocal-squares
   congruence sieve), discharges the entire automatic carry band y < p^2 <= 2y, and
   replaces the unbounded remainder carry with pure smoothness p^2 <= 2y together with
   a bounded single base-p digit test at positions 1 <= j < D when p^2 <= y.

The degenerate exponents D < 2 are discharged directly without using H1 or H2.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R1

open Finset
open scoped Classical

private lemma bad_large_prime_card_le {k M T L : ℕ} (hM : k + 1 < M) :
    ((range T).filter (fun t =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < L * p ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
    (k + 1) * L * ((range (M * T + 1)).filter Nat.Prime).card := by
  let Bad := (range T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < L * p ∧ p ∣ M * (t + 1) - 1 - i)
  let Pr := (range (M * T + 1)).filter Nat.Prime
  have hsub : Bad ⊆ Pr.biUnion (fun p => (range L).biUnion
      (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))) := by
    intro t ht
    simp only [Bad, mem_filter, mem_range] at ht
    rcases ht with ⟨htT, i, hik, p, hp, hLp, hpdvd⟩
    obtain ⟨q, hq⟩ := hpdvd
    have hMpos : 0 < M := by omega
    have hMT_ge : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hMt1 : k + 2 ≤ M * (t + 1) := by nlinarith
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hqL : q < L := by
      have hlt : p * q < p * L := by
        have : p * q < L * p := by omega
        rwa [Nat.mul_comm L p] at this
      exact (Nat.mul_lt_mul_left hp.pos).mp hlt
    have hpMT : p < M * T + 1 := by
      have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
      omega
    have heq_t : (p * q + 1 + i) / M - 1 = t := by
      have heq : p * q + 1 + i = M * (t + 1) := by omega
      rw [heq, Nat.mul_div_cancel_left (t + 1) hMpos]
      omega
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr hpMT, hp⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨q, mem_range.mpr hqL, ?_⟩
    rw [mem_image]
    exact ⟨i, mem_range.mpr (by omega), heq_t⟩
  calc Bad.card
      ≤ (Pr.biUnion (fun p => (range L).biUnion
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)))).card :=
        card_le_card hsub
    _ ≤ ∑ p ∈ Pr, ((range L).biUnion
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))).card :=
        card_biUnion_le
    _ ≤ ∑ _p ∈ Pr, L * (k + 1) := by
        apply sum_le_sum
        intro p _
        calc ((range L).biUnion
              (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))).card
            ≤ ∑ q ∈ range L, ((range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)).card :=
              card_biUnion_le
          _ ≤ ∑ _q ∈ range L, (k + 1) := by
              apply sum_le_sum
              intro q _
              exact le_trans card_image_le (by simp)
          _ = L * (k + 1) := by simp
    _ = (k + 1) * L * Pr.card := by simp [Nat.mul_comm, Nat.mul_left_comm]

private lemma sq_congruence_card_le {M T i p : ℕ} (hi : i + 1 < M)
    (hcop : (p ^ 2).Coprime M) :
    ((range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
  rw [← card_range (T / p ^ 2 + 1)]
  apply card_le_card_of_injOn (fun t => t / p ^ 2)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have hdt := (mem_filter.mp ht).2
    have hdu := (mem_filter.mp hu).2
    obtain ⟨ct, hct⟩ := hdt
    obtain ⟨cu, hcu⟩ := hdu
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
    have hMt_eq : M * (t + 1) = (i + 1) + p ^ 2 * ct := by omega
    have hMu_eq : M * (u + 1) = (i + 1) + p ^ 2 * cu := by omega
    have hmt : M * (t + 1) ≡ i + 1 [MOD p ^ 2] := by
      rw [Nat.ModEq, hMt_eq, Nat.add_mul_mod_self_left]
    have hmu : M * (u + 1) ≡ i + 1 [MOD p ^ 2] := by
      rw [Nat.ModEq, hMu_eq, Nat.add_mul_mod_self_left]
    have hmod1 : t + 1 ≡ u + 1 [MOD p ^ 2] :=
      (hmt.trans hmu.symm).cancel_left_of_coprime hcop
    have hmod : t % p ^ 2 = u % p ^ 2 := Nat.ModEq.add_right_cancel' 1 hmod1
    have htd := Nat.mod_add_div t (p ^ 2)
    have hud := Nat.mod_add_div u (p ^ 2)
    change t / p ^ 2 = u / p ^ 2 at heq
    rw [heq, hmod] at htd
    omega

private lemma sum_div_sq_rat_le {B T : ℕ} (hB : 1 ≤ B) :
    ∀ m : ℕ, ((∑ n ∈ Ioc B (B + m), T / n ^ 2 : ℕ) : ℚ) ≤
      (T : ℚ) / (B : ℚ) - (T : ℚ) / ((B + m : ℕ) : ℚ) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hle : B ≤ B + m := Nat.le_add_right B m
    have hins : Ioc B (B + (m + 1)) = insert (B + m + 1) (Ioc B (B + m)) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    have hnotmem : B + m + 1 ∉ Ioc B (B + m) := by
      simp only [mem_Ioc]
      omega
    rw [hins, sum_insert hnotmem, Nat.cast_add]
    have hdiv : ((T / (B + m + 1) ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / ((B + m + 1 : ℕ) : ℚ) ^ 2 := by
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    have ha_pos : (0 : ℚ) < ((B + m : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + m)
    have ha1_pos : (0 : ℚ) < ((B + m + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + m + 1)
    have hT_nonneg : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
    have hstep : (T : ℚ) / ((B + m + 1 : ℕ) : ℚ) ^ 2 ≤
        (T : ℚ) / ((B + m : ℕ) : ℚ) - (T : ℚ) / ((B + m + 1 : ℕ) : ℚ) := by
      have hcast : ((B + m + 1 : ℕ) : ℚ) = ((B + m : ℕ) : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      have ha1' : (0 : ℚ) < ((B + m : ℕ) : ℚ) + 1 := by linarith
      rw [div_sub_div _ _ (ne_of_gt ha_pos) (ne_of_gt ha1')]
      have hnum : (T : ℚ) * (((B + m : ℕ) : ℚ) + 1) - ((B + m : ℕ) : ℚ) * (T : ℚ) = (T : ℚ) := by
        ring
      rw [hnum]
      apply div_le_div_of_nonneg_left hT_nonneg (mul_pos ha_pos ha1')
      nlinarith
    have hcast_rhs : ((B + (m + 1) : ℕ) : ℚ) = ((B + m + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast_rhs]
    linarith

private lemma sum_div_sq_le {B S T : ℕ} (hB : 1 ≤ B) :
    B * (∑ n ∈ Ioc B S, T / n ^ 2) ≤ T := by
  by_cases hSB : S ≤ B
  · have hemp : Ioc B S = ∅ := by
      ext x
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty, mul_zero]
    exact Nat.zero_le T
  · have hBm : B + (S - B) = S := by omega
    have hq := sum_div_sq_rat_le (B := B) (T := T) hB (S - B)
    rw [hBm] at hq
    have hS_nonneg : (0 : ℚ) ≤ (T : ℚ) / (S : ℚ) := by positivity
    have hle_q : ((∑ n ∈ Ioc B S, T / n ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by linarith
    have hB_pos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
    have hmul_q : (B : ℚ) * ((∑ n ∈ Ioc B S, T / n ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) := by
      calc (B : ℚ) * ((∑ n ∈ Ioc B S, T / n ^ 2 : ℕ) : ℚ)
          ≤ (B : ℚ) * ((T : ℚ) / (B : ℚ)) := mul_le_mul_of_nonneg_left hle_q (le_of_lt hB_pos)
        _ = (T : ℚ) := mul_div_cancel₀ _ (ne_of_gt hB_pos)
    exact_mod_cast hmul_q

private lemma digit_carry {p y j : ℕ} (hj : 1 ≤ j)
    (hdig : p ≤ 2 * ((y / p ^ j) % p)) :
    p ^ j ≤ 2 * ((y / p) % p ^ j) := by
  set r := j - 1 with hr_def
  have hjr : j = r + 1 := by omega
  rw [hjr] at hdig ⊢
  have hdiv : y / p ^ (r + 1) = (y / p) / p ^ r := by
    rw [pow_succ', Nat.div_div_eq_div_mul]
  rw [hdiv] at hdig
  have hmod : (y / p) % p ^ (r + 1) =
      (y / p) % p ^ r + p ^ r * (((y / p) / p ^ r) % p) := by
    rw [pow_succ, Nat.mod_mul]
  calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
    _ ≤ p ^ r * (2 * (((y / p) / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
    _ = 2 * (p ^ r * (((y / p) / p ^ r) % p)) := by ring
    _ ≤ 2 * ((y / p) % p ^ r + p ^ r * (((y / p) / p ^ r) % p)) :=
      Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
    _ = 2 * ((y / p) % p ^ (r + 1)) := by rw [← hmod]

private lemma band_carry {p y : ℕ} (hp : p.Prime) (hdiv : p ∣ y)
    (hlt : y < p ^ 2) (hle : p ^ 2 ≤ 2 * y) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((y / p) % p ^ j) := by
  have hy_eq : p * (y / p) = y := Nat.mul_div_cancel' hdiv
  have hq_lt : y / p < p := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    rw [hy_eq]
    simpa [sq] using hlt
  have hp_le : p ≤ 2 * (y / p) := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    have h1 : p * p ≤ 2 * (p * (y / p)) := by
      rw [hy_eq]
      simpa [sq] using hle
    linarith
  refine ⟨1, le_rfl, ?_⟩
  rw [pow_one, Nat.mod_eq_of_lt hq_lt]
  exact hp_le

/-- Sublinear prime-counting bound: for every multiplier K, K times the prime count up to X
is at most X for all sufficiently large X. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, K * ((range (X + 1)).filter Nat.Prime).card ≤ X

/-- Reduced large-prime density core for D >= 2 with an arbitrary cofactor cutoff L,
simple prime divisors p > M only, automatic band y < p^2 <= 2y discharged, and bounded
base-p digit test 1 <= j < D for medium primes p^2 <= y. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, k + 1 < M → ∀ D : ℕ, 2 ≤ D →
    ∃ L : ℕ, ∀ A : ℕ, ∃ T ≥ A,
      ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C * G.card ∧
        ∀ t ∈ G, ∀ i ≤ k, ∀ p : ℕ, p.Prime → M < p → M * T < p ^ D → L * p ≤ M * T →
          let y := M * (t + 1) - 1 - i
          p ∣ y → ¬ p ^ 2 ∣ y →
            p ^ 2 ≤ 2 * y ∧
            (p ^ 2 ≤ y → ∃ j : ℕ, 1 ≤ j ∧ j < D ∧ p ≤ 2 * ((y / p ^ j) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4.H1 := by
  intro h1 h2 k
  obtain ⟨C, hCpos, h2k⟩ := h2 k
  refine ⟨2 * C, by omega, ?_⟩
  intro M hM D A
  have hMpos : 0 < M := by omega
  by_cases hD : D < 2
  · refine ⟨max A 1, le_max_left A 1, range (max A 1), Subset.rfl, ?_, ?_⟩
    · rw [card_range]
      exact Nat.le_mul_of_pos_left (max A 1) (by omega)
    · intro t ht i hi p hp hMTp hdiv
      have htT : t < max A 1 := mem_range.mp ht
      have hT1 : 1 ≤ max A 1 := le_max_right A 1
      have hy_pos : 0 < M * (t + 1) - 1 - i := by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      have hy_lt : M * (t + 1) - 1 - i < M * max A 1 := by
        have : M * (t + 1) ≤ M * max A 1 := Nat.mul_le_mul_left M (by omega)
        omega
      have hp_le : p ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hy_pos hdiv
      have hD01 : D = 0 ∨ D = 1 := by omega
      rcases hD01 with rfl | rfl
      · simp only [pow_zero] at hMTp
        have : 2 ≤ M * max A 1 := by nlinarith
        omega
      · simp only [pow_one] at hMTp
        omega
  · have hD2 : 2 ≤ D := by omega
    obtain ⟨L, h2L⟩ := h2k M hM D hD2
    let B := max M (8 * C * (k + 1))
    have hB_ge_M : M ≤ B := le_max_left _ _
    have hB_ge_8 : 8 * C * (k + 1) ≤ B := le_max_right _ _
    have hB1 : 1 ≤ B := by omega
    obtain ⟨X₀, hX₀⟩ := h1 (4 * C * (k + 1) * L * M)
    let A' := max (max A (X₀ + 1)) (max (B ^ D + 1) (64 * C ^ 2 * (k + 1) ^ 2 * M + 1))
    obtain ⟨T, hTA', G, hGsub, hGcard, hGprop⟩ := h2L A'
    have hTA : A ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTA'
    have hTX0 : X₀ + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTA'
    have hTBD : B ^ D + 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTA'
    have hTsq : 64 * C ^ 2 * (k + 1) ^ 2 * M + 1 ≤ T :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTA'
    have hMT_X0 : X₀ ≤ M * T := by nlinarith
    have hBD_lt_MT : B ^ D < M * T := by nlinarith
    let BadLarge := (range T).filter (fun t =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < L * p ∧ p ∣ M * (t + 1) - 1 - i)
    let BadSq := (range T).filter (fun t =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (t + 1) - 1 - i)
    have hBadLarge : 4 * C * BadLarge.card ≤ T := by
      have hb := bad_large_prime_card_le (T := T) (L := L) hM
      have hx := hX₀ (M * T) hMT_X0
      have hmul : M * (4 * C * BadLarge.card) ≤ M * T := by
        calc M * (4 * C * BadLarge.card)
            ≤ M * (4 * C * ((k + 1) * L * ((range (M * T + 1)).filter Nat.Prime).card)) :=
              Nat.mul_le_mul_left M (Nat.mul_le_mul_left (4 * C) hb)
          _ = 4 * C * (k + 1) * L * M * ((range (M * T + 1)).filter Nat.Prime).card := by ring
          _ ≤ M * T := hx
      exact Nat.le_of_mul_le_mul_left hmul hMpos
    let S := Nat.sqrt (M * T)
    have hBadSq_card : BadSq.card ≤ (k + 1) * ((∑ n ∈ Ioc B S, T / n ^ 2) + S) := by
      let Psq := (Ioc B S).filter Nat.Prime
      have hsub : BadSq ⊆ (range (k + 1)).biUnion (fun i =>
          Psq.biUnion (fun p => (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i))) := by
        intro t ht
        simp only [BadSq, mem_filter, mem_range] at ht
        rcases ht with ⟨htT, i, hik, p, hp, hBp, hp2dvd⟩
        have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        have hMT_ge : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
        have hy_pos : 0 < M * (t + 1) - 1 - i := by omega
        have hp2_le : p ^ 2 ≤ M * T := by
          have := Nat.le_of_dvd hy_pos hp2dvd
          omega
        have hp_le_S : p ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
        rw [mem_biUnion]
        refine ⟨i, mem_range.mpr (by omega), ?_⟩
        rw [mem_biUnion]
        refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hp_le_S⟩, hp⟩, ?_⟩
        exact mem_filter.mpr ⟨mem_range.mpr htT, hp2dvd⟩
      have hPsq_card : Psq.card ≤ S := by
        calc Psq.card ≤ (Ioc B S).card := card_le_card (filter_subset _ _)
          _ ≤ (Ioc 0 S).card := card_le_card (Ioc_subset_Ioc_left (Nat.zero_le B))
          _ = S := by simp
      calc BadSq.card
          ≤ ((range (k + 1)).biUnion (fun i =>
              Psq.biUnion (fun p => (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)))).card :=
            card_le_card hsub
        _ ≤ ∑ i ∈ range (k + 1),
              (Psq.biUnion (fun p => (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i))).card :=
            card_biUnion_le
        _ ≤ ∑ _i ∈ range (k + 1), ((∑ n ∈ Ioc B S, T / n ^ 2) + S) := by
            apply sum_le_sum
            intro i hi
            have hik : i + 1 < M := by have := mem_range.mp hi; omega
            calc (Psq.biUnion (fun p => (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i))).card
                ≤ ∑ p ∈ Psq, ((range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card :=
                  card_biUnion_le
              _ ≤ ∑ p ∈ Psq, (T / p ^ 2 + 1) := by
                  apply sum_le_sum
                  intro p hpP
                  have hp_prime : p.Prime := (mem_filter.mp hpP).2
                  have hBp : B < p := (mem_Ioc.mp (mem_filter.mp hpP).1).1
                  have hMp : M < p := lt_of_le_of_lt hB_ge_M hBp
                  have hnotdvd : ¬ p ∣ M := Nat.not_dvd_of_pos_of_lt hMpos hMp
                  have hcop : p.Coprime M := (hp_prime.coprime_iff_not_dvd).mpr hnotdvd
                  exact sq_congruence_card_le hik (hcop.pow_left 2)
              _ = (∑ p ∈ Psq, T / p ^ 2) + Psq.card := by simp [sum_add_distrib]
              _ ≤ (∑ n ∈ Ioc B S, T / n ^ 2) + S := by
                  apply Nat.add_le_add
                  · exact sum_le_sum_of_subset (filter_subset _ _)
                  · exact hPsq_card
        _ = (k + 1) * ((∑ n ∈ Ioc B S, T / n ^ 2) + S) := by simp
    have hsum_bound : 8 * C * (k + 1) * (∑ n ∈ Ioc B S, T / n ^ 2) ≤ T := by
      calc 8 * C * (k + 1) * (∑ n ∈ Ioc B S, T / n ^ 2)
          ≤ B * (∑ n ∈ Ioc B S, T / n ^ 2) := Nat.mul_le_mul_right _ hB_ge_8
        _ ≤ T := sum_div_sq_le hB1
    have hS_bound : 8 * C * (k + 1) * S ≤ T := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc (8 * C * (k + 1) * S) ^ 2
          = 64 * C ^ 2 * (k + 1) ^ 2 * S ^ 2 := by ring
        _ ≤ 64 * C ^ 2 * (k + 1) ^ 2 * (M * T) :=
            Nat.mul_le_mul_left _ (by simpa [S, sq] using Nat.sqrt_le (M * T))
        _ = (64 * C ^ 2 * (k + 1) ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T (by omega)
        _ = T ^ 2 := by ring
    have hBadSq : 4 * C * BadSq.card ≤ T := by
      have hmul := Nat.mul_le_mul_left (8 * C) hBadSq_card
      have h8 : 8 * C * BadSq.card ≤ 2 * T := by
        calc 8 * C * BadSq.card
            ≤ 8 * C * ((k + 1) * ((∑ n ∈ Ioc B S, T / n ^ 2) + S)) := hmul
          _ = 8 * C * (k + 1) * (∑ n ∈ Ioc B S, T / n ^ 2) + 8 * C * (k + 1) * S := by ring
          _ ≤ T + T := Nat.add_le_add hsum_bound hS_bound
          _ = 2 * T := by ring
      have h2 : 2 * (4 * C * BadSq.card) = 8 * C * BadSq.card := by ring
      omega
    let G' := G \ (BadLarge ∪ BadSq)
    have hG'_sub : G' ⊆ range T := sdiff_subset.trans hGsub
    have hG_split : G.card ≤ G'.card + BadLarge.card + BadSq.card := by
      have h1' : G.card ≤ G'.card + (BadLarge ∪ BadSq).card := by
        have hu : G ⊆ G' ∪ (BadLarge ∪ BadSq) := by
          intro x hx
          by_cases hxb : x ∈ BadLarge ∪ BadSq
          · exact mem_union_right _ hxb
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
        exact le_trans (card_le_card hu) (card_union_le _ _)
      have h2' := card_union_le BadLarge BadSq
      omega
    have hG'_card : T ≤ 2 * C * G'.card := by
      have hmul := Nat.mul_le_mul_left (4 * C) hG_split
      nlinarith only [hGcard, hBadLarge, hBadSq, hmul]
    refine ⟨T, hTA, G', hG'_sub, hG'_card, ?_⟩
    intro t htG' i hi p hp hMTp hdiv
    obtain ⟨htG, htNotBad⟩ := mem_sdiff.mp htG'
    have htT : t < T := mem_range.mp (hGsub htG)
    have htNotLarge : t ∉ BadLarge := fun h => htNotBad (mem_union_left _ h)
    have htNotSq : t ∉ BadSq := fun h => htNotBad (mem_union_right _ h)
    have hBp : B < p := by
      by_contra hle
      have hpow : p ^ D ≤ B ^ D := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) D
      omega
    have hMp : M < p := lt_of_le_of_lt hB_ge_M hBp
    have hLp : L * p ≤ M * T := by
      by_contra hgt
      apply htNotLarge
      exact mem_filter.mpr ⟨mem_range.mpr htT, i, hi, p, hp, by omega, hdiv⟩
    have hnsq : ¬ p ^ 2 ∣ M * (t + 1) - 1 - i := by
      intro hsq
      apply htNotSq
      exact mem_filter.mpr ⟨mem_range.mpr htT, i, hi, p, hp, hBp, hsq⟩
    obtain ⟨hp2_le_2y, hmed⟩ := hGprop t htG i hi p hp hMp hMTp hLp hdiv hnsq
    by_cases hsq : p ^ 2 ≤ M * (t + 1) - 1 - i
    · obtain ⟨j, hj1, _, hdig⟩ := hmed hsq
      exact ⟨j, hj1, digit_carry hj1 hdig⟩
    · exact band_carry hp hdiv (by omega) hp2_le_2y

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R1
