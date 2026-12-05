import FormalConjectures.ErdosProblems.«1064»

/-! Shorter proof of `Erdos1064.erdos_1064.variants.general_function`:
uses `Nat.totient (∏ q ∈ Q, q)` directly for rough-number counting (eliminating the general
subset-status density induction) and a lightweight `Dens0` (density-zero) predicate. -/

namespace Erdos1064Short

open Filter Topology Finset
open scoped Classical

private noncomputable def cnt (S : Set ℕ) (b : ℕ) : ℕ := ((range b).filter (· ∈ S)).card

private lemma cnt_succ (S : Set ℕ) (n : ℕ) :
    cnt S (n + 1) = cnt S n + if n ∈ S then 1 else 0 := by
  unfold cnt; rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

private lemma cnt_mono {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) : cnt S n ≤ cnt T n :=
  card_le_card fun _ hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩

private lemma cnt_union_le (S T : Set ℕ) (n : ℕ) : cnt (S ∪ T) n ≤ cnt S n + cnt T n :=
  (card_le_card fun _ hx => by
    simp only [mem_filter, mem_union, Set.mem_union] at hx ⊢; tauto).trans (card_union_le _ _)

private def Dens0 (S : Set ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, (cnt S N : ℝ) ≤ ε * N

private lemma Dens0.union {S T : Set ℕ} (hS : Dens0 S) (hT : Dens0 T) : Dens0 (S ∪ T) :=
  fun ε hε => by
    obtain ⟨N₁, h₁⟩ := hS (ε / 2) (half_pos hε)
    obtain ⟨N₂, h₂⟩ := hT (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have hle : (cnt (S ∪ T) N : ℝ) ≤ cnt S N + cnt T N := by exact_mod_cast cnt_union_le S T N
    linarith [h₁ N (le_of_max_le_left hN), h₂ N (le_of_max_le_right hN)]

private lemma Dens0.compl_hasDensity_one {S : Set ℕ} (h : Dens0 Sᶜ) : S.HasDensity 1 := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpd : S.partialDensity Set.univ N = (cnt S N : ℝ) / N := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have h1 : S ∩ Set.Iio N = ↑((range N).filter (· ∈ S)) := by ext x; simp [and_comm]
    rw [h1, Set.ncard_coe_finset, Nat.ncard_Iio]; simp [cnt]
  have hadd : ∀ n, cnt S n + cnt Sᶜ n = n := fun n => by
    induction n with
    | zero => simp [cnt]
    | succ n ih => rw [cnt_succ, cnt_succ]; split_ifs with h1 h2 <;> simp_all <;> omega
  have haddR : (cnt S N : ℝ) + cnt Sᶜ N = N := by exact_mod_cast hadd N
  have hle := hN₀ N (le_of_max_le_left hN)
  rw [hpd, Real.dist_eq]
  have hdiff : (cnt S N : ℝ) / N - 1 = -(cnt Sᶜ N : ℝ) / N := by field_simp; linarith
  rw [hdiff, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hNpos, div_lt_iff₀ hNpos]
  nlinarith

private noncomputable def g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))

private lemma one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : (1 : ℝ) / p ≤ 1 := (div_le_one (Nat.cast_pos.2 hp)).2 (by exact_mod_cast hp)
    linarith

private lemma g_nonneg (D : Finset ℕ) : 0 ≤ g D := prod_nonneg fun p _ => one_sub_nonneg' p

private lemma g_anti {D E : Finset ℕ} (h : D ⊆ E) : g E ≤ g D := by
  have h2 := g_nonneg D
  unfold g at h2 ⊢; rw [← prod_sdiff h]
  have h1 : ∏ p ∈ E \ D, (1 - 1 / (p : ℝ)) ≤ 1 :=
    prod_le_one (fun p _ => one_sub_nonneg' p) (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / p by positivity])
  nlinarith

private lemma phi_eq (n : ℕ) : (Nat.totient n : ℝ) = n * g n.primeFactors := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h; simpa [g, one_div] using h

private lemma cnt_coprime_le {M : ℕ} (hM : 0 < M) (N : ℕ) :
    cnt {n | M.Coprime n} N ≤ (N / M + 1) * M.totient := by
  have hadd : ∀ n, cnt {n | M.Coprime n} (n + M) = cnt {n | M.Coprime n} n + cnt {n | M.Coprime n} M := by
    intro n; induction n with
    | zero => simp [cnt]
    | succ n ih =>
      rw [show n + 1 + M = n + M + 1 by omega, cnt_succ, ih, cnt_succ]
      split_ifs <;> simp_all [Nat.coprime_add_self_right]; omega
  have hmul : ∀ k, cnt {n | M.Coprime n} (k * M) = k * cnt {n | M.Coprime n} M := fun k => by
    induction k with
    | zero => simp [cnt]
    | succ k ih => rw [Nat.succ_mul, hadd, ih]; ring
  have htot : cnt {n | M.Coprime n} M = M.totient := by
    rw [Nat.totient_eq_card_coprime]; unfold cnt; congr 1; ext; simp
  calc cnt {n | M.Coprime n} N
      ≤ cnt {n | M.Coprime n} ((N / M + 1) * M) := by
        unfold cnt; exact card_le_card fun x hx => by
          simp only [mem_filter, mem_range] at hx ⊢
          exact ⟨by have := Nat.lt_div_mul_add (a := N) hM; rw [Nat.add_mul, one_mul]; omega, hx.2⟩
    _ = (N / M + 1) * M.totient := by rw [hmul, htot]

private lemma primeFactors_prod_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) :
    (∏ q ∈ Q, q).primeFactors = Q := by
  have hM0 : ∏ q ∈ Q, q ≠ 0 := prod_ne_zero_iff.2 fun q hq => (hQ q hq).ne_zero
  ext p; simp only [Nat.mem_primeFactors, hM0, and_true, ne_eq, not_false_eq_true]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
    exact (Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).1 hpq ▸ hq
  · intro hp; exact ⟨hQ p hp, dvd_prod_of_mem _ hp⟩

private noncomputable def hK (K n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
private noncomputable def QK (K : ℕ) : Finset ℕ := (range (K + 1)).filter Nat.Prime

private lemma prod_ge (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ g s := by
  induction s using Finset.induction_on with
  | empty => simp [g]
  | insert a s ha ih =>
    dsimp [g] at ih ⊢; rw [sum_insert ha, prod_insert ha]
    have h0 := one_sub_nonneg' a
    have hy : 0 ≤ ∑ p ∈ s, 1 / (p : ℝ) := sum_nonneg fun _ _ => by positivity
    have hx : 0 ≤ 1 / (a : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih h0]

private lemma tail_sq (K : ℕ) (hK1 : 1 ≤ K) (N : ℕ) :
    ∑ m ∈ (range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have key : ∀ j, ∑ m ∈ (range (j + K + 1)).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 ≤
      1 / (K : ℝ) - 1 / ((j + K : ℕ) : ℝ) := fun j => by
    induction j with
    | zero =>
      have : (range (0 + K + 1)).filter (fun m => ¬ m ≤ K) = ∅ :=
        filter_eq_empty_iff.2 fun m hm => by simp only [mem_range] at hm; omega
      rw [this]; simp
    | succ j ih =>
      rw [show j + 1 + K + 1 = (j + K + 1) + 1 by omega, range_add_one, filter_insert,
        if_pos (by omega), sum_insert (by simp)]
      have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      have : 1 / ((j + K + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + 1 + K : ℕ) : ℝ) := by
        push_cast; rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  calc _ ≤ ∑ m ∈ (range (N + K + 1)).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_subset_range.2 (by omega))) (fun _ _ _ => by positivity)
    _ ≤ 1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := key N
    _ ≤ 1 / (K : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) by positivity]

private lemma cnt_bad (K N : ℕ) (hK1 : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    (cnt {n | δ < hK K n} N : ℝ) ≤ N / (K * δ) := by
  have hsum : ∑ n ∈ range N, hK K n ≤ N / K := by
    have e1 : ∀ n ∈ range N, hK K n = ∑ p ∈ range N,
        if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0 := fun n hn => by
      rw [← sum_filter]; unfold hK; congr 1; ext p
      simp only [mem_filter, Nat.mem_primeFactors, mem_range] at hn ⊢
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2).trans_lt hn, ⟨h1, h4⟩, h2, h3⟩,
        fun ⟨_, ⟨h1, h4⟩, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
    rw [sum_congr rfl e1, sum_comm]
    have e2 : ∀ p ∈ range N, (∑ n ∈ range N, if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0) ≤
        if ¬ p ≤ K then N * (1 / (p : ℝ) ^ 2) else 0 := fun p _ => by
      by_cases hp : p.Prime ∧ ¬ p ≤ K
      · rw [if_pos hp.2, sum_congr rfl fun n _ => if_congr (show ((p.Prime ∧ ¬ p ≤ K) ∧ p ∣ n ∧ n ≠ 0) ↔ (p ∣ n ∧ n ≠ 0) from ⟨And.right, fun x => ⟨hp, x⟩⟩) rfl rfl,
          ← sum_filter, sum_const, nsmul_eq_mul]
        have hmult : (((range N).filter fun n => p ∣ n ∧ n ≠ 0).card : ℝ) ≤ N / p := by
          have hsub : (range N).filter (fun n => p ∣ n ∧ n ≠ 0) ⊆ (Icc 1 (N / p)).image (p * ·) := by
            intro n hn; simp only [mem_filter, mem_range] at hn
            obtain ⟨hnN, ⟨k, rfl⟩, hn0⟩ := hn
            exact mem_image.2 ⟨k, mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h => hn0 (by simp [h]),
              (Nat.le_div_iff_mul_le hp.1.pos).2 (by linarith)⟩, rfl⟩
          have hc : ((range N).filter fun n => p ∣ n ∧ n ≠ 0).card ≤ N / p :=
            (card_le_card hsub).trans (card_image_le.trans (by simp))
          exact (Nat.cast_le.2 hc).trans Nat.cast_div_le
        have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.1.pos
        calc _ ≤ (N / p : ℝ) * (1 / p) := mul_le_mul_of_nonneg_right hmult (by positivity)
          _ = N * (1 / (p : ℝ) ^ 2) := by field_simp
      · simp only [show ∀ n, ¬((p.Prime ∧ ¬ p ≤ K) ∧ p ∣ n ∧ n ≠ 0) from fun _ h => hp h.1, if_false, sum_const_zero]
        split_ifs <;> positivity
    calc _ ≤ ∑ p ∈ range N, if ¬ p ≤ K then (N : ℝ) * (1 / (p : ℝ) ^ 2) else 0 := sum_le_sum e2
      _ = N * ∑ m ∈ (range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 := by rw [mul_sum, sum_filter]
      _ ≤ N * (1 / K) := mul_le_mul_of_nonneg_left (tail_sq K hK1 N) (by positivity)
      _ = N / K := by ring
  have h1 : (cnt {n | δ < hK K n} N : ℝ) * δ ≤ ∑ n ∈ range N, hK K n := by
    unfold cnt
    calc _ = ∑ _n ∈ (range N).filter (· ∈ {n | δ < hK K n}), δ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (range N).filter (· ∈ {n | δ < hK K n}), hK K n := sum_le_sum fun _ hn => (mem_filter.1 hn).2.le
      _ ≤ ∑ n ∈ range N, hK K n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => by positivity
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK1
  have h3 := (le_div_iff₀ hK').1 (h1.trans hsum)
  rw [le_div_iff₀ (by positivity)]; nlinarith

private lemma ap_diverge (p : ℕ) (hp : p.Prime) (R : ℝ) :
    ∃ L, R ≤ ∑ q ∈ (range L).filter (fun q => q.Prime ∧ q % p = 1), 1 / (q : ℝ) := by
  by_contra hc; push Not at hc
  have : NeZero p := ⟨hp.ne_zero⟩
  let h (n : ℕ) : ℝ := if n.Prime ∧ n % p = 1 then 1 / (n : ℝ) else 0
  have hnn : ∀ n, 0 ≤ h n := fun n => by dsimp [h]; split_ifs <;> positivity
  have hs : Summable h := summable_of_sum_range_le (c := R) hnn fun n => by
    dsimp [h]; rw [← sum_filter]; exact (hc n).le
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound
    (q := p) (a := (1 : ZMod p)) isUnit_one
  set A : ℝ := (p.totient : ℝ)⁻¹
  have hApos : 0 < A := inv_pos.2 (Nat.cast_pos.2 (Nat.totient_pos.2 hp.pos))
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.1 (tendsto_sum_nat_add h) (A / 2) (half_pos hApos)
  let h' (n : ℕ) : ℝ := if X ≤ n then h n else 0
  have hs' : Summable h' := Summable.of_nonneg_of_le
    (fun n => by dsimp [h']; split_ifs; exacts [hnn n, le_rfl])
    (fun n => by dsimp [h']; split_ifs; exacts [le_rfl, hnn n]) hs
  have htail : ∑' n, h' n ≤ A / 2 := by
    rw [← hs'.sum_add_tsum_nat_add X,
      sum_eq_zero fun i hi => if_neg (by simp only [mem_range] at hi; omega),
      zero_add, tsum_congr fun i => if_pos (by omega)]
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using (hX X le_rfl).le)
  set r := ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p)
  have hr_zero : r 0 = 0 := ArithmeticFunction.vonMangoldt.residueClass_apply_zero _
  have hr0 : ∀ n, 0 ≤ r n := ArithmeticFunction.vonMangoldt.residueClass_nonneg _
  let g₁ (n : ℕ) : ℝ := (if n.Prime then 0 else r n) / n + if n < X then r n else 0
  have hg₁s : Summable g₁ := (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div _).add
    (summable_of_ne_finset_zero (s := range X) fun n hn => if_neg (by simpa using hn))
  have hbound : ∀ {x : ℝ}, 1 < x → ∀ n, r n / (n : ℝ) ^ x ≤ g₁ n + h' n / (x - 1) := fun {x} hx n => by
    have hx1 : 0 < x - 1 := by linarith
    have hh'0 : 0 ≤ h' n / (x - 1) := div_nonneg (by dsimp [h']; split_ifs; exacts [hnn n, le_rfl]) hx1.le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · dsimp [g₁]; rw [hr_zero]; simp; exact hh'0
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hge : (n : ℝ) ≤ (n : ℝ) ^ x := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hx.le
    by_cases hpr : n.Prime
    · by_cases hnX : n < X
      · dsimp [g₁]; rw [if_pos hpr, if_pos hnX, zero_div, zero_add]
        linarith [div_le_self (hr0 n) (hn1.trans hge)]
      · dsimp [g₁]; rw [if_pos hpr, if_neg hnX, zero_div, add_zero, zero_add]
        by_cases hm : (n : ZMod p) = 1
        · have hm' : n % p = 1 := by
            have h1 : ((n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hm
            rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.one_lt] at h1
          have hrn : r n = Real.log n := by
            simp only [r, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq, if_pos hm]
            exact ArithmeticFunction.vonMangoldt_apply_prime hpr
          have hhn : h' n = 1 / (n : ℝ) := by dsimp [h', h]; rw [if_pos (by omega), if_pos ⟨hpr, hm'⟩]
          rw [hrn, hhn]
          have hq : 0 < (n : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hn0 _
          have hlog : (x - 1) * Real.log n ≤ (n : ℝ) ^ (x - 1) := by
            have := Real.log_le_sub_one_of_pos hq; rw [Real.log_rpow hn0] at this; linarith
          have hpow : (n : ℝ) ^ x = n * (n : ℝ) ^ (x - 1) := by
            conv_lhs => rw [show x = 1 + (x - 1) by ring]
            rw [Real.rpow_add hn0, Real.rpow_one]
          rw [hpow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        · have hrn : r n = 0 := by
            simp only [r, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq, if_neg hm]
          rw [hrn, zero_div]; exact hh'0
    · dsimp [g₁]; rw [if_neg hpr]
      have : 0 ≤ if n < X then r n else 0 := by split_ifs <;> [exact hr0 n; exact le_rfl]
      linarith [div_le_div_of_nonneg_left (hr0 n) hn0 hge]
  set G := ∑' n, g₁ n
  set t := min 1 (A / (2 * (|C + G| + 1)))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ A / (2 * (|C + G| + 1)) := min_le_right _ _
  have hsum : Summable fun n => g₁ n + h' n / t := hg₁s.add (hs'.div_const _)
  have hl : Summable fun n => r n / (n : ℝ) ^ (1 + t) := Summable.of_nonneg_of_le
    (fun n => by rcases Nat.eq_zero_or_pos n with rfl | hn
                 · rw [hr_zero, zero_div]
                 · exact div_nonneg (hr0 n) (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _).le)
    (fun n => by simpa [add_sub_cancel_left] using hbound (show 1 < 1 + t by linarith) n) hsum
  have h1 := hC ⟨show 1 < 1 + t by linarith, show 1 + t ≤ 2 by linarith⟩
  have h2 := Summable.tsum_le_tsum (fun n => by simpa [add_sub_cancel_left] using hbound (show 1 < 1 + t by linarith) n) hl hsum
  rw [hg₁s.tsum_add (hs'.div_const _), tsum_div_const] at h2
  rw [add_sub_cancel_left] at h1
  have h3 : (∑' n, h' n) / t ≤ (A / 2) / t := div_le_div_of_nonneg_right htail ht0.le
  have h4 : A / (2 * t) ≤ C + G := by
    have : A / t - (A / 2) / t = A / (2 * t) := by field_simp; ring
    linarith
  have h5 : |C + G| + 1 ≤ A / (2 * t) := by
    rw [le_div_iff₀ (by positivity)] at ht2 ⊢; linarith
  linarith [le_abs_self (C + G)]

private lemma Bp_dens0 (p : ℕ) (hp : p.Prime) : Dens0 {n | p ∣ n ∧ ¬ p ∣ Nat.totient n} := fun ε hε => by
  obtain ⟨L, hL⟩ := ap_diverge p hp (2 / ε)
  let Q := (range L).filter fun q => q.Prime ∧ q % p = 1
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (mem_filter.1 hq).2.1
  let M := ∏ q ∈ Q, q
  have hM : 0 < M := prod_pos fun q hq => (hQp q hq).pos
  have hsub : {n | p ∣ n ∧ ¬ p ∣ Nat.totient n} ⊆ {n | M.Coprime n} := fun n ⟨_, hpphi⟩ => by
    show M.Coprime n
    rw [Nat.coprime_comm, Nat.coprime_prod_right_iff]
    intro q hq
    obtain ⟨_, hqpr, hqp⟩ := mem_filter.1 hq
    rw [Nat.coprime_comm, hqpr.coprime_iff_not_dvd]
    intro hqn; apply hpphi
    have h1 : q - 1 ∣ Nat.totient n := by rw [← Nat.totient_prime hqpr]; exact Nat.totient_dvd_of_dvd hqn
    exact dvd_trans ⟨q / p, by have := Nat.div_add_mod q p; omega⟩ h1
  have hgQ : g Q ≤ ε / 2 := by
    have hexp : g Q ≤ Real.exp (-∑ q ∈ Q, 1 / (q : ℝ)) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod (fun q _ => one_sub_nonneg' q) fun q _ => by linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
    refine hexp.trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (half_pos hε)]
    have := Real.add_one_le_exp (∑ q ∈ Q, 1 / (q : ℝ))
    have : (ε / 2)⁻¹ = 2 / ε := by field_simp
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (M : ℝ) / ε)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hc : (cnt {n | p ∣ n ∧ ¬ p ∣ Nat.totient n} N : ℝ) ≤ ((N / M : ℕ) + 1 : ℝ) * M.totient := by
    exact_mod_cast (cnt_mono hsub N).trans (cnt_coprime_le hM N)
  have hdiv : ((N / M : ℕ) : ℝ) ≤ N / M := Nat.cast_div_le
  have htot : (M.totient : ℝ) = M * g Q := by rw [phi_eq, primeFactors_prod_primes hQp]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hN1 : 2 * (M : ℝ) / ε < N := lt_of_lt_of_le hN₀ (by exact_mod_cast (show N₀ ≤ N by omega))
  have hgQ1 : g Q ≤ 1 := (g_anti (empty_subset Q)).trans (by simp [g])
  have hM1 : (M : ℝ) * g Q ≤ (ε / 2) * N := by
    have : 2 * (M : ℝ) < N * ε := (div_lt_iff₀ hε).1 hN1
    nlinarith
  have hmul : ((N / M : ℝ) + 1) * (M * g Q) = N * g Q + M * g Q := by field_simp
  have h1 : (N : ℝ) * g Q ≤ (ε / 2) * N := by nlinarith
  have h2 : ((N / M : ℕ) + 1 : ℝ) * (M * g Q) ≤ ((N / M : ℝ) + 1) * (M * g Q) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity [g_nonneg Q])
  nlinarith [htot]

private lemma wallis (M : ℕ) (hM : 1 ≤ M) :
    1 / 4 ≤ g (QK (2 * M + 1)) ^ 2 * ((2 * M + 1 : ℕ) : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have : QK (2 * 1 + 1) = {2, 3} := by decide
    rw [this]; simp [g]; norm_num
  | succ M hM ih =>
    have he : QK (2 * (M + 1) + 1) = if (2 * M + 3).Prime then insert (2 * M + 3) (QK (2 * M + 1)) else QK (2 * M + 1) := by
      unfold QK
      rw [show 2 * (M + 1) + 1 + 1 = (2 * M + 2 + 1) + 1 by omega, range_add_one, filter_insert,
        range_add_one, filter_insert, if_neg (show ¬(2 * M + 2).Prime from by
          rw [show 2 * M + 2 = 2 * (M + 1) by omega]; exact Nat.not_prime_mul (by omega) (by omega))]
    have hstep : g (QK (2 * M + 1)) * (1 - 1 / ((2 * M + 3 : ℕ) : ℝ)) ≤ g (QK (2 * (M + 1) + 1)) := by
      rw [he]; split_ifs with hpr
      · dsimp only [g]; rw [prod_insert (by simp [QK]), mul_comm]
      · nlinarith [g_nonneg (QK (2 * M + 1)), show (0 : ℝ) ≤ 1 / ((2 * M + 3 : ℕ) : ℝ) by positivity]
    set a := g (QK (2 * M + 1))
    have hm : (0 : ℝ) < ((2 * M + 3 : ℕ) : ℝ) := by positivity
    have e1 : 1 - 1 / ((2 * M + 3 : ℕ) : ℝ) = ((2 * M + 2 : ℕ) : ℝ) / ((2 * M + 3 : ℕ) : ℝ) := by
      field_simp; push_cast; ring
    rw [e1] at hstep
    have hsq := pow_le_pow_left₀ (mul_nonneg (g_nonneg _) (by positivity)) hstep 2
    rw [show 2 * (M + 1) + 1 = 2 * M + 3 by omega] at hsq ⊢
    have key : a ^ 2 * ((2 * M + 1 : ℕ) : ℝ) ≤
        (a * (((2 * M + 2 : ℕ) : ℝ) / ((2 * M + 3 : ℕ) : ℝ))) ^ 2 * ((2 * M + 3 : ℕ) : ℝ) := by
      have : ((2 * M + 1 : ℕ) : ℝ) ≤ ((2 * M + 2 : ℕ) : ℝ) ^ 2 / ((2 * M + 3 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm]; push_cast; nlinarith
      have e2 : (a * (((2 * M + 2 : ℕ) : ℝ) / ((2 * M + 3 : ℕ) : ℝ))) ^ 2 * ((2 * M + 3 : ℕ) : ℝ) =
          a ^ 2 * (((2 * M + 2 : ℕ) : ℝ) ^ 2 / ((2 * M + 3 : ℕ) : ℝ)) := by field_simp
      rw [e2]; exact mul_le_mul_of_nonneg_left this (sq_nonneg a)
    nlinarith

private lemma pointwise (K n F : ℕ) (hn : 2 ≤ n) (h1 : ∀ p ∈ QK K, p ∣ n → p ∣ Nat.totient n)
    (h2 : hK K n ≤ g (QK K) / 4) (h3 : (F : ℝ) < n * g (QK K) ^ 2 / 2) :
    Nat.totient (n - Nat.totient n) + F < Nat.totient n := by
  have hn0 : n ≠ 0 := by omega
  let S := (QK K).filter (· ∣ n)
  set c := g (QK K); set P := g S
  have hcP : c ≤ P := g_anti (filter_subset _ _)
  have hc0 : 0 ≤ c := g_nonneg _; have hP0 : 0 ≤ P := hc0.trans hcP
  have hP1 : P ≤ 1 := (g_anti (empty_subset S)).trans (by simp [g])
  set Λ := g (n.primeFactors.filter fun p => ¬ p ≤ K)
  have hΛ1 : 1 - hK K n ≤ Λ := prod_ge _
  have hphi : (Nat.totient n : ℝ) = n * (P * Λ) := by
    rw [phi_eq, g, ← prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ K)]
    congr 2; unfold P S g QK; congr 1; ext p
    simp only [mem_filter, Nat.mem_primeFactors, mem_range]
    exact ⟨fun ⟨⟨h1, h2, _⟩, h4⟩ => ⟨⟨by omega, h1⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3, hn0⟩, by omega⟩⟩
  have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
  set m := n - Nat.totient n
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) = n - Nat.totient n := Nat.cast_sub hlt.le
  have hphim : (Nat.totient m : ℝ) ≤ m * P := by
    rw [phi_eq]
    refine mul_le_mul_of_nonneg_left (g_anti fun p hp => ?_) (by positivity)
    obtain ⟨hpQ, hpn⟩ := mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨(mem_filter.1 hpQ).2, Nat.dvd_sub hpn (h1 p hpQ hpn), hm0⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hF : (F : ℝ) < n * P ^ 2 / 2 := by nlinarith [pow_le_pow_left₀ hc0 hcP 2]
  have hkey : (n - n * (P * Λ)) * P + n * P ^ 2 / 2 ≤ n * (P * Λ) := by
    have : 1 + P / 2 ≤ Λ * (1 + P) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ n * P by positivity)]
  have hltR : (Nat.totient m : ℝ) + F < Nat.totient n := by
    rw [hmR] at hphim; rw [hphi] at hphim ⊢; linarith
  exact_mod_cast hltR

end Erdos1064Short

theorem OMA.solution : type_of% @Erdos1064.erdos_1064.variants.general_function := by
  open Erdos1064Short Filter Finset in
  intro f hf
  refine Dens0.compl_hasDensity_one fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * (12 / ε) ^ 2)
  set K := 2 * (M + 1) + 1
  have hK1 : 1 ≤ K := by omega
  set c := g (QK K)
  have hw : 1 / 4 ≤ c ^ 2 * (K : ℝ) := wallis (M + 1) (by omega)
  have hc0 : 0 ≤ c := g_nonneg _
  have hc : 0 < c := hc0.lt_of_ne' fun h => by rw [h] at hw; norm_num at hw
  have hKc : 12 / ε ≤ K * c := by
    have hKge : 4 * (12 / ε) ^ 2 ≤ (K : ℝ) := by
      have : (M : ℝ) ≤ K := by exact_mod_cast (show M ≤ K by omega)
      linarith
    have hsq : (12 / ε) ^ 2 ≤ ((K : ℝ) * c) ^ 2 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) * c by positivity, show (0 : ℝ) ≤ 12 / ε by positivity]
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hf.def (show 0 < c ^ 2 / 4 by positivity))
  set n₀ := max n₁ 2
  have hB1s : Dens0 {n | ∃ p ∈ QK K, p ∣ n ∧ ¬ p ∣ Nat.totient n} := by
    have hgen : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) → Dens0 {n | ∃ p ∈ Q, p ∣ n ∧ ¬ p ∣ Nat.totient n} := by
      intro Q; induction Q using Finset.induction_on with
      | empty => intro _; exact fun ε _ => ⟨0, fun N _ => by simp [cnt]; positivity⟩
      | insert a Q ha ih =>
        intro hQ
        have heq : {n | ∃ p ∈ insert a Q, p ∣ n ∧ ¬ p ∣ Nat.totient n} =
            {n | a ∣ n ∧ ¬ a ∣ Nat.totient n} ∪ {n | ∃ p ∈ Q, p ∣ n ∧ ¬ p ∣ Nat.totient n} := by ext; simp
        rw [heq]; exact (Bp_dens0 a (hQ a (mem_insert_self _ _))).union (ih fun p hp => hQ p (mem_insert_of_mem hp))
    exact hgen (QK K) fun p hp => (mem_filter.1 hp).2
  obtain ⟨N₁, hN₁⟩ := hB1s (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 * (n₀ : ℝ) / ε)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  set B₁ := {n | ∃ p ∈ QK K, p ∣ n ∧ ¬ p ∣ Nat.totient n}
  set B₂ := {n | c / 4 < hK K n}
  have hsub : {n : ℕ | Nat.totient (n - Nat.totient n) + f n < Nat.totient n}ᶜ ⊆ (Set.Iio n₀ ∪ B₁) ∪ B₂ := by
    intro n hn; by_contra hc'
    simp only [Set.mem_union, Set.mem_Iio, not_or, B₁, B₂, Set.mem_ofPred_eq, not_lt, not_exists, not_and, not_not] at hc'
    obtain ⟨⟨h0, hb1⟩, hb2⟩ := hc'
    have h5 := hn₁ n (le_of_max_le_left h0)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h5
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    exact hn (pointwise K n (f n) (le_of_max_le_right h0) hb1 hb2 (by nlinarith [show 0 < c ^ 2 * n by positivity]))
  have hI : (cnt (Set.Iio n₀) N : ℝ) ≤ n₀ := by
    exact_mod_cast (card_le_card (t := range n₀) fun x hx => by
      simp only [mem_filter, Set.mem_Iio, mem_range] at hx ⊢; exact hx.2).trans (card_range n₀).le
  have hN2' : 3 * (n₀ : ℝ) / ε < N := lt_of_lt_of_le hN₂ (by exact_mod_cast le_of_max_le_right hN)
  have hI' : (n₀ : ℝ) ≤ ε / 3 * N := by linarith [(div_lt_iff₀ hε).1 hN2']
  have hB2 := cnt_bad K N hK1 (show 0 < c / 4 by positivity)
  have hB2' : (N : ℝ) / (K * (c / 4)) ≤ ε / 3 * N := by
    rw [div_le_iff₀ (by positivity)]
    have : 12 ≤ ε * (K * c) := by rwa [div_le_iff₀ hε, mul_comm] at hKc
    nlinarith [show (0 : ℝ) ≤ N by positivity]
  have he : (cnt {n : ℕ | Nat.totient (n - Nat.totient n) + f n < Nat.totient n}ᶜ N : ℝ) ≤
      cnt (Set.Iio n₀) N + cnt B₁ N + cnt B₂ N := by
    exact_mod_cast (cnt_mono hsub N).trans ((cnt_union_le _ _ N).trans (Nat.add_le_add_right (cnt_union_le _ _ N) _))
  linarith [hN₁ N (le_of_max_le_left hN)]
