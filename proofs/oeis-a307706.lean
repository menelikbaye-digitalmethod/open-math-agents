import OMAStatements.S_oeis_a307706

namespace OMA.P_oeis_a307706

-- This shorter proof preserves @xor2k's disproof from PR #74549.

open OMA.S_oeis_a307706
open scoped Classical

/-!
## Disproof of the OEIS A307706 Conjecture (Sperner Gap at `k = 9`)

We prove that for EVERY positive integer `n ≥ 1`, `a307706 n ≠ 9`.
Hence `k = 9` never occurs in OEIS A307706 at all (contradicting `IsEarliestOcc 9 (a132404 9 / 2)`).

Proof via Sperner's theorem (`IsAntichain.sperner`):
- Let `S = n.primeFactors`. If `S = ∅`, then `n = 1` and `a307706 1 = 0 ≠ 9`.
- Otherwise let `p₀ = S.min'` and `S' = S.erase p₀`, so every `p ∈ S'` satisfies `p > p₀ ≥ 2`,
  hence `q(p) = p^{v_p(n)} ≥ 3`.
- Unitary divisors of `n` biject with subsets `T ⊆ S` via `d(T) = ∏_{p ∈ T} p^{v_p(n)}`,
  partitioned into `2^{|S'|}` complementary pairs `{d(U), n / d(U)}` indexed by `U ⊆ S'`.
- Since `(d : ℝ) < sqrt((sqrt 2 - 1) * n) ↔ (sqrt 2 + 1) * d^2 < n` and `(sqrt 2 + 1)^2 > 1`,
  at most one divisor in each complementary pair satisfies the bound.
  Hence `a307706 n ≤ 2^{|S'|}`. If `|S'| ≤ 3`, then `a307706 n ≤ 8 < 9`.
- If `|S'| ≥ 4`, the failing subsets `U ⊆ S'` (where neither `d(U)` nor `n / d(U)` satisfies
  the bound) form an antichain under `⊆`: if `U₁ ⊂ U₂ ⊆ S'`, then `d(U₂) ≥ 3 * d(U₁)`
  (from an odd prime power factor `≥ 3`), giving `9 * d(U₁)^2 ≤ d(U₂)^2 ≤ (sqrt 2 + 1)^2 * d(U₁)^2`,
  contradicting `(sqrt 2 + 1)^2 = 3 + 2 sqrt 2 < 9`.
- By Sperner's theorem (`IsAntichain.sperner`), the number of failing subsets is at most
  `choose(|S'|, |S'| / 2)`, so `a307706 n ≥ 2^{|S'|} - choose(|S'|, |S'| / 2) ≥ 10 > 9` for all
  `|S'| ≥ 4`.
-/

private lemma sqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt2_add_one_mul_sub_one : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sqrt2_add_one_sq_lt_nine : (Real.sqrt 2 + 1) ^ 2 < 9 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

private lemma lt_sqrt_iff_mul_sq_lt (n d : ℕ) (hn : 1 ≤ n) :
    (d : ℝ) < Real.sqrt ((Real.sqrt 2 - 1) * (n : ℝ)) ↔
      (Real.sqrt 2 + 1) * (d : ℝ) ^ 2 < (n : ℝ) := by
  have hpos1 : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith [sqrt2_gt_one]
  have hpos2 : (0 : ℝ) < Real.sqrt 2 + 1 := by linarith [sqrt2_gt_one]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmul : (0 : ℝ) ≤ (Real.sqrt 2 - 1) * (n : ℝ) := mul_nonneg hpos1.le hn0
  rw [Real.lt_sqrt hd0]
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hpos2
    calc (Real.sqrt 2 + 1) * (d : ℝ) ^ 2
        < (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) * (n : ℝ)) := h1
      _ = ((Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)) * (n : ℝ) := by ring
      _ = (n : ℝ) := by rw [sqrt2_add_one_mul_sub_one, one_mul]
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hpos1
    calc (d : ℝ) ^ 2 = ((Real.sqrt 2 - 1) * (Real.sqrt 2 + 1)) * (d : ℝ) ^ 2 := by
            have := sqrt2_add_one_mul_sub_one; nlinarith
      _ = (Real.sqrt 2 - 1) * ((Real.sqrt 2 + 1) * (d : ℝ) ^ 2) := by ring
      _ < (Real.sqrt 2 - 1) * (n : ℝ) := h1

private def unitDiv (n : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ p ∈ T, p ^ (n.factorization p)

private lemma unitDiv_primeFactors (n : ℕ) (hn : n ≠ 0) :
    unitDiv n n.primeFactors = n := by
  unfold unitDiv
  rw [← Nat.support_factorization n]
  exact Nat.factorization_prod_pow_eq_self hn

private lemma unitDiv_mul_compl (n : ℕ) (hn : n ≠ 0) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    unitDiv n T * unitDiv n (n.primeFactors \ T) = n := by
  unfold unitDiv
  rw [mul_comm, Finset.prod_sdiff hT]
  exact unitDiv_primeFactors n hn

private lemma unitDiv_pos (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    0 < unitDiv n T := by
  unfold unitDiv
  refine Finset.prod_pos fun p hp => pow_pos ?_ _
  exact (Nat.prime_of_mem_primeFactors (hT hp)).pos

private lemma unitDiv_coprime_compl (n : ℕ) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    Nat.Coprime (unitDiv n T) (unitDiv n (n.primeFactors \ T)) := by
  unfold unitDiv
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun r hr => ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hT hp)
  have hr_mem := Finset.mem_sdiff.mp hr
  have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr_mem.1
  have hne : p ≠ r := fun h => hr_mem.2 (h ▸ hp)
  exact ((Nat.coprime_primes hp_prime hr_prime).mpr hne).pow _ _

private lemma unitDiv_injOn (n : ℕ) :
    Set.InjOn (unitDiv n) (n.primeFactors.powerset : Set (Finset ℕ)) := by
  intro T1 hT1 T2 hT2 hEq
  simp only [Finset.mem_coe, Finset.mem_powerset] at hT1 hT2
  ext p
  constructor
  · intro hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hT1 hp)
    have hp_pos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime
      (by intro hn0; subst hn0; simp at hT1; subst hT1; simp at hp)
      (Nat.dvd_of_mem_primeFactors (hT1 hp))
    have hdvd1 : p ∣ unitDiv n T1 :=
      dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
    rw [hEq] at hdvd1
    obtain ⟨r, hr, hpr⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hdvd1
    have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors (hT2 hr)
    have hpr' : p ∣ r := hp_prime.dvd_of_dvd_pow hpr
    have hpeq : p = r := (hr_prime.eq_one_or_self_of_dvd p hpr').resolve_left hp_prime.ne_one
    exact hpeq ▸ hr
  · intro hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hT2 hp)
    have hp_pos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime
      (by intro hn0; subst hn0; simp at hT2; subst hT2; simp at hp)
      (Nat.dvd_of_mem_primeFactors (hT2 hp))
    have hdvd2 : p ∣ unitDiv n T2 :=
      dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
    rw [← hEq] at hdvd2
    obtain ⟨r, hr, hpr⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hdvd2
    have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors (hT1 hr)
    have hpr' : p ∣ r := hp_prime.dvd_of_dvd_pow hpr
    have hpeq : p = r := (hr_prime.eq_one_or_self_of_dvd p hpr').resolve_left hp_prime.ne_one
    exact hpeq ▸ hr

private lemma unitDiv_surj (n d : ℕ) (hn : n ≠ 0) (hd1 : 1 ≤ d)
    (hdvd : d ∣ n) (hcop : Nat.Coprime d (n / d)) :
    d.primeFactors ⊆ n.primeFactors ∧ unitDiv n d.primeFactors = d := by
  have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn
  refine ⟨hsub, ?_⟩
  have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpnd : ¬ (p ∣ n / d) := fun h =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
    have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by omega, Nat.le_of_dvd (by omega) hdvd⟩
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    rw [← hmul, Nat.factorization_mul (by omega) hnd0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
  unfold unitDiv
  rw [Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]]
  rw [← Nat.support_factorization d]
  exact Nat.factorization_prod_pow_eq_self (by omega)

private lemma a307706_eq_powerset_card (n : ℕ) (hn : 1 ≤ n) :
    a307706 n =
      (n.primeFactors.powerset.filter fun T =>
        (Real.sqrt 2 + 1) * (unitDiv n T : ℝ) ^ 2 < (n : ℝ)).card := by
  unfold a307706
  symm
  refine Finset.card_bij (fun T _ => unitDiv n T) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    have hmul := unitDiv_mul_compl n (by omega) hT.1
    have hpos := unitDiv_pos n T hT.1
    have hle : unitDiv n T ≤ n := by
      have hpos2 := unitDiv_pos n (n.primeFactors \ T) Finset.sdiff_subset
      nlinarith
    have hdiv : n / unitDiv n T = unitDiv n (n.primeFactors \ T) :=
      Nat.div_eq_of_eq_mul_right hpos hmul.symm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hle⟩, ⟨unitDiv n (n.primeFactors \ T), hmul.symm⟩,
      hdiv ▸ unitDiv_coprime_compl n hT.1, (lt_sqrt_iff_mul_sq_lt n _ hn).mpr hT.2⟩
  · intro T1 hT1 T2 hT2 hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT1 hT2
    exact unitDiv_injOn n (Finset.mem_powerset.mpr hT1.1) (Finset.mem_powerset.mpr hT2.1) hEq
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨hsub, heq⟩ := unitDiv_surj n d (by omega) hd.1.1 hd.2.1 hd.2.2.1
    refine ⟨d.primeFactors, ?_, heq⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    rw [heq]
    exact (lt_sqrt_iff_mul_sq_lt n d hn).mp hd.2.2.2

private lemma two_pow_sub_choose_ge_ten :
    ∀ m : ℕ, 4 ≤ m → m.choose (m / 2) + 10 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3; decide
    · have ihk := ih (by omega)
      have hle : (k + 1).choose ((k + 1) / 2) ≤ 2 * k.choose (k / 2) := by
        cases hq : (k + 1) / 2 with
        | zero =>
          simp only [Nat.choose_zero_right]
          have hpos : 1 ≤ k.choose (k / 2) := Nat.choose_pos (Nat.div_le_self k 2)
          omega
        | succ r =>
          rw [Nat.choose_succ_succ]
          have h1 := Nat.choose_le_middle r k
          have h2 := Nat.choose_le_middle r.succ k
          omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

private lemma a307706_ne_nine (n : ℕ) (hn : 1 ≤ n) : a307706 n ≠ 9 := by
  rw [a307706_eq_powerset_card n hn]
  set S := n.primeFactors with hS_def
  by_cases hSempty : S = ∅
  · have hn1 : n = 1 := by
      have h := unitDiv_primeFactors n (by omega)
      rw [← hS_def, hSempty, unitDiv, Finset.prod_empty] at h
      exact h.symm
    subst hn1
    simp only [Nat.cast_one]
    have hcard : (S.powerset.filter fun T =>
        (Real.sqrt 2 + 1) * (unitDiv 1 T : ℝ) ^ 2 < (1 : ℝ)).card ≤ 1 := by
      calc _ ≤ S.powerset.card := Finset.card_filter_le _ _
        _ = 1 := by rw [hSempty]; decide
    omega
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
    let p₀ := S.min' hSne
    have hp₀_mem : p₀ ∈ S := Finset.min'_mem S hSne
    have hp₀_ge2 : 2 ≤ p₀ := (Nat.prime_of_mem_primeFactors hp₀_mem).two_le
    let S' := S.erase p₀
    have hS'_sub : S' ⊆ S := Finset.erase_subset p₀ S
    have hp₀_not : p₀ ∉ S' := Finset.notMem_erase p₀ S
    -- Good condition for a subset `T ⊆ S`
    let good : Finset ℕ → Prop := fun T => (Real.sqrt 2 + 1) * (unitDiv n T : ℝ) ^ 2 < (n : ℝ)
    -- At most one of `U` and `S \ U` is good
    have hnot_both : ∀ U ∈ S'.powerset, ¬(good U ∧ good (S \ U)) := by
      intro U hU ⟨hg1, hg2⟩
      have hU_sub : U ⊆ S := (Finset.mem_powerset.mp hU).trans hS'_sub
      have hmul : (unitDiv n U : ℝ) * (unitDiv n (S \ U) : ℝ) = (n : ℝ) := by
        exact_mod_cast unitDiv_mul_compl n (by omega) hU_sub
      have bound (T : Finset ℕ) (h : good T) :
          (unitDiv n T : ℝ) ^ 2 < (n : ℝ) :=
        (le_mul_of_one_le_left (sq_nonneg _) (by linarith [sqrt2_gt_one])).trans_lt h
      have hp := mul_lt_mul'' (bound U hg1) (bound (S \ U) hg2)
        (sq_nonneg _) (sq_nonneg _)
      rw [← mul_pow, hmul, pow_two] at hp
      exact (lt_irrefl _) hp
    -- Partition `S.powerset.filter good` into `U` with `p₀ ∉ U` and `T` with `p₀ ∈ T`
    let G0 := S'.powerset.filter good
    let G1 := S'.powerset.filter (fun U => good (S \ U))
    have hpart_card : (S.powerset.filter good).card = G0.card + G1.card := by
      have hA : (S.powerset.filter good).filter (fun T => p₀ ∉ T) = G0 := by
        ext T
        simp only [G0, S', Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hsub, hgd⟩, hnot⟩
          exact ⟨Finset.subset_erase.mpr ⟨hsub, hnot⟩, hgd⟩
        · rintro ⟨hsub, hgd⟩
          exact ⟨⟨hsub.trans hS'_sub, hgd⟩, fun h => hp₀_not (hsub h)⟩
      have hB : ((S.powerset.filter good).filter (fun T => p₀ ∈ T)).card = G1.card := by
        refine Finset.card_bij (fun T _ => S \ T) ?_ ?_ ?_
        · intro T hT
          simp only [G1, S', Finset.mem_filter, Finset.mem_powerset] at hT ⊢
          have hsub : S \ T ⊆ S.erase p₀ := by
            refine Finset.subset_erase.mpr ⟨Finset.sdiff_subset, ?_⟩
            simp [hT.2]
          have hss : S \ (S \ T) = T := Finset.sdiff_sdiff_eq_self hT.1.1
          exact ⟨hsub, hss.symm ▸ hT.1.2⟩
        · intro T1 hT1 T2 hT2 hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT1 hT2
          rw [← Finset.sdiff_sdiff_eq_self hT1.1.1, ← Finset.sdiff_sdiff_eq_self hT2.1.1, hEq]
        · intro U hU
          simp only [G1, S', Finset.mem_filter, Finset.mem_powerset] at hU
          have hU_sub : U ⊆ S := hU.1.trans hS'_sub
          refine ⟨S \ U, ?_, Finset.sdiff_sdiff_eq_self hU_sub⟩
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff]
          exact ⟨⟨Finset.sdiff_subset, hU.2⟩, hp₀_mem, fun h => hp₀_not (hU.1 h)⟩
      have hsplit : ((S.powerset.filter good).filter (fun T => p₀ ∈ T)).card +
          ((S.powerset.filter good).filter (fun T => p₀ ∉ T)).card =
          (S.powerset.filter good).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        · exact Finset.disjoint_left.mpr fun T h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hA, hB] at hsplit
      omega
    -- Disjoint union `G0 ∪ G1 ⊆ S'.powerset`, complement is `F`
    let F := S'.powerset.filter (fun U => ¬good U ∧ ¬good (S \ U))
    have hdisj : Disjoint G0 G1 := Finset.disjoint_left.mpr fun U h0 h1 => by
      simp only [G0, G1, Finset.mem_filter] at h0 h1
      exact hnot_both U h0.1 ⟨h0.2, h1.2⟩
    have hsum_pow : G0.card + G1.card + F.card = 2 ^ S'.card := by
      have hunion : (G0 ∪ G1) ∪ F = S'.powerset := by
        ext U
        simp only [G0, G1, F, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisjF : Disjoint (G0 ∪ G1) F := Finset.disjoint_left.mpr fun U h01 hF => by
        simp only [G0, G1, F, Finset.mem_union, Finset.mem_filter] at h01 hF
        rcases h01 with h0 | h1
        · exact hF.2.1 h0.2
        · exact hF.2.2 h1.2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_union_of_disjoint hdisjF,
        hunion, Finset.card_powerset]
    rw [hpart_card]
    by_cases hsmall : S'.card ≤ 3
    · have hpow : 2 ^ S'.card ≤ 8 := by
        calc 2 ^ S'.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hsmall
          _ = 8 := by norm_num
      omega
    · -- `S'.card ≥ 4`: show `F` is an antichain and apply Sperner's theorem!
      have hanti : IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) := by
        intro U1 hU1 U2 hU2 hne hsub
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hU1 hU2
        have hssub : U1 ⊂ U2 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        obtain ⟨p, hp2, hp1⟩ := Finset.exists_of_ssubset hssub
        have hpS' : p ∈ S' := hU2.1 hp2
        have hpS : p ∈ S := hS'_sub hpS'
        have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hpS').1
        have hp_ge : p₀ ≤ p := Finset.min'_le S p hpS
        have hp_ge3 : 3 ≤ p := by omega
        have hp_fac_pos : 1 ≤ n.factorization p := by
          have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpS
          have hpos := Nat.Prime.factorization_pos_of_dvd hp_prime (by omega)
            (Nat.dvd_of_mem_primeFactors hpS)
          omega
        have hqp_ge3 : 3 ≤ p ^ (n.factorization p) := by
          calc 3 ≤ p := hp_ge3
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_right (by omega) hp_fac_pos
        have hU2_ge : 3 * unitDiv n U1 ≤ unitDiv n U2 := by
          have hprod : unitDiv n U2 = unitDiv n (U2 \ U1) * unitDiv n U1 := by
            unfold unitDiv; exact (Finset.prod_sdiff hsub).symm
          have hdiff_ge3 : 3 ≤ unitDiv n (U2 \ U1) := by
            have hp_diff : p ∈ U2 \ U1 := Finset.mem_sdiff.mpr ⟨hp2, hp1⟩
            have hfac_eq := Finset.mul_prod_erase (U2 \ U1) (fun r => r ^ n.factorization r) hp_diff
            have hrest_pos : 1 ≤ ∏ r ∈ (U2 \ U1).erase p, r ^ n.factorization r :=
              Finset.prod_pos fun r hr => pow_pos
                (Nat.prime_of_mem_primeFactors (hS'_sub (hU2.1 (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)).1))).pos _
            unfold unitDiv
            rw [← hfac_eq]
            nlinarith
          rw [hprod]
          exact Nat.mul_le_mul_right _ hdiff_ge3
        have h1 : (n : ℝ) ≤ (Real.sqrt 2 + 1) * (unitDiv n U1 : ℝ) ^ 2 :=
          le_of_not_gt hU1.2.1
        have h2 : (n : ℝ) ≤ (Real.sqrt 2 + 1) * (unitDiv n (S \ U2) : ℝ) ^ 2 :=
          le_of_not_gt hU2.2.2
        have hU2_subS : U2 ⊆ S := hU2.1.trans hS'_sub
        have hmul2 : (unitDiv n U2 : ℝ) * (unitDiv n (S \ U2) : ℝ) = (n : ℝ) := by
          exact_mod_cast unitDiv_mul_compl n (by omega) hU2_subS
        -- Multiplying the two failure bounds forces n² ≤ c² (u w)².
        -- The growth v ≥ 3u and the complementary identity v w = n give 9 (u w)² ≤ n².
        have hw : (0 : ℝ) < (unitDiv n (S \ U2) : ℝ) :=
          Nat.cast_pos.mpr (unitDiv_pos n _ Finset.sdiff_subset)
        have hu : (0 : ℝ) < (unitDiv n U1 : ℝ) :=
          Nat.cast_pos.mpr (unitDiv_pos n U1 (hU1.1.trans hS'_sub))
        have hv : 3 * (unitDiv n U1 : ℝ) ≤ (unitDiv n U2 : ℝ) := by
          exact_mod_cast hU2_ge
        have h₃ := mul_le_mul_of_nonneg_right hv hw.le
        rw [hmul2] at h₃
        have hlower := mul_le_mul h₃ h₃ (by positivity) (by positivity)
        have hupper := mul_le_mul h1 h2 (by positivity) (by positivity)
        have hstrict := mul_lt_mul_of_pos_right sqrt2_add_one_sq_lt_nine
          (show 0 < ((unitDiv n U1 : ℝ) * (unitDiv n (S \ U2) : ℝ)) ^ 2 by positivity)
        nlinarith only [hlower, hupper, hstrict]
      -- Lift `F` into `Finset (Finset ↥S')` and invoke Mathlib's `IsAntichain.sperner`
      let lift : Finset ℕ → Finset ↥S' := fun U =>
        Finset.univ.filter fun x : ↥S' => x.val ∈ U
      let 𝒜 : Finset (Finset ↥S') := F.image lift
      have hlift_inj : Set.InjOn lift (F : Set (Finset ℕ)) := by
        intro U1 hU1 U2 hU2 hEq
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hU1 hU2
        ext a
        by_cases ha : a ∈ S'
        · have h := Finset.ext_iff.mp hEq ⟨a, ha⟩
          simpa [lift] using h
        · exact iff_of_false (fun h => ha (hU1.1 h)) (fun h => ha (hU2.1 h))
      have hcardF : F.card = 𝒜.card := (Finset.card_image_of_injOn hlift_inj).symm
      have hanti_A : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset ↥S')) := by
        intro A1 hA1 A2 hA2 hne hsub
        simp only [𝒜, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA1 hA2
        obtain ⟨U1, hU1, rfl⟩ := hA1
        obtain ⟨U2, hU2, rfl⟩ := hA2
        have hU_sub : U1 ⊆ U2 := by
          intro a ha
          have haS' : a ∈ S' := (Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1) ha
          have h1 : (⟨a, haS'⟩ : ↥S') ∈ lift U1 := by simp [lift, ha]
          have h2 := hsub h1
          simpa [lift] using h2
        exact hanti hU1 hU2 (fun h => hne (congrArg lift h)) hU_sub
      have hsperner := hanti_A.sperner
      rw [Fintype.card_coe] at hsperner
      have hge10 := two_pow_sub_choose_ge_ten S'.card (by omega)
      omega

theorem main_disproof :
    ¬ (∀ k : ℕ, 2 ≤ k →
        a132404 k ≠ 0 ∧ 4 ∣ a132404 k ∧ IsEarliestOcc k (a132404 k / 2)) := by
  intro h
  have h9 := (h 9 (by omega)).2.2
  exact a307706_ne_nine (a132404 9 / 2) h9.1 h9.2.1

end OMA.P_oeis_a307706

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307706.main) :=
  OMA.P_oeis_a307706.main_disproof

