import OMAReductions.R_oeis_a217864_R1
import Mathlib

-- Port: the covering-sieve lemmas (one_by_one, greedy, count_S1, exists_z, log_sqrt_small, analytic,
-- cover, crt) are copied from proofs/CramerConjecture.cramer_conjecture.variants.westzynthius.lean
-- (Westzynthius's theorem). The final step is new: the sieve gives a prime-free run (A, A + 112 m]
-- with A < 2 * primorial (16 m), and log A is at most about 22 m, so the run covers the
-- interval [x, x + 4 * ceil (log (x + 4)) + 10] for x = A + 1.

open Finset Real Nat

namespace OMAa217H2

/-- One prime per survivor: if there are at least as many moduli as survivors, every survivor
gets its own modulus. -/
lemma one_by_one (S : Finset ℕ) : ∀ T : Finset ℕ, S.card ≤ T.card →
    ∃ a : ℕ → ℕ, ∀ j ∈ S, ∃ p ∈ T, j % p = a p := by
  classical
  induction S using Finset.induction_on with
  | empty => intro T _; exact ⟨fun _ => 0, by simp⟩
  | insert j S' hj ih =>
    intro T hT
    rw [card_insert_of_notMem hj] at hT
    obtain ⟨p, hp⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := ih (T.erase p) (by rw [card_erase_of_mem hp]; omega)
    refine ⟨Function.update a p (j % p), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with h | hi'
    · subst h
      exact ⟨p, hp, by simp⟩
    · obtain ⟨p', hp', h'⟩ := ha i hi'
      refine ⟨p', mem_of_mem_erase hp', ?_⟩
      rw [Function.update_of_ne (ne_of_mem_erase hp')]
      exact h'

/-- Greedy stage: each modulus removes at least its fair share of the survivors. -/
lemma greedy (S : Finset ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ∃ a : ℕ → ℕ, ((S.filter (fun j => ∀ p ∈ T, j % p ≠ a p)).card : ℝ) ≤
      exp (-(∑ p ∈ T, (1:ℝ) / p)) * S.card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert q T' hq ih =>
    obtain ⟨a, ha⟩ := ih (fun p hp => hT p (mem_insert_of_mem hp))
    have hqpos : 0 < q := hT q (mem_insert_self q T')
    have hq0 : (0:ℝ) < q := by exact_mod_cast hqpos
    obtain ⟨r, hr, hfib⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)) (t := range q)
      (f := fun j => j % q)
      (b := ((S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)).card : ℝ) / q)
      (fun j _ => mem_range.mpr (mod_lt j hqpos))
      ⟨0, mem_range.mpr hqpos⟩
      (by rw [card_range, nsmul_eq_mul]; exact le_of_eq (by field_simp))
    refine ⟨Function.update a q r, ?_⟩
    obtain ⟨S1, hS1⟩ : ∃ S1, S1 = S.filter (fun j => ∀ p ∈ T', j % p ≠ a p) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = S1.filter (fun j => j % q = r) := ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ S2, S2 = S.filter
      (fun j => ∀ p ∈ insert q T', j % p ≠ Function.update a q r p) := ⟨_, rfl⟩
    rw [← hS1] at ha hfib
    have hfib' : (S1.card : ℝ) / q ≤ F.card := by rw [hF]; exact hfib
    rw [← hS2]
    have hsub : S2 ∪ F ⊆ S1 := by
      intro j hj
      rcases mem_union.mp hj with h | h
      · rw [hS2] at h
        obtain ⟨hjS, hjP⟩ := mem_filter.mp h
        rw [hS1]
        refine mem_filter.mpr ⟨hjS, fun p hp => ?_⟩
        have h3 := hjP p (mem_insert_of_mem hp)
        have hne : p ≠ q := by rintro rfl; exact hq hp
        rwa [Function.update_of_ne hne] at h3
      · rw [hF] at h
        exact (mem_filter.mp h).1
    have hdisj : Disjoint S2 F := by
      rw [disjoint_left]
      intro j h1 h2
      rw [hS2] at h1
      rw [hF] at h2
      have h3 := (mem_filter.mp h1).2 q (mem_insert_self q T')
      rw [Function.update_self] at h3
      exact h3 (mem_filter.mp h2).2
    have hcard : S2.card + F.card ≤ S1.card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card hsub
    have hcardR : (S2.card : ℝ) + F.card ≤ S1.card := by exact_mod_cast hcard
    have h1 : (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := by
      have e : (1 - 1 / (q:ℝ)) * S1.card = S1.card - S1.card / q := by ring
      rw [e]; linarith
    have h2 : (1 - 1 / (q:ℝ)) ≤ exp (-(1 / (q:ℝ))) := one_sub_le_exp_neg _
    rw [sum_insert hq, neg_add, exp_add]
    calc (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := h1
      _ ≤ exp (-(1 / (q:ℝ))) * S1.card :=
          mul_le_mul_of_nonneg_right h2 (cast_nonneg _)
      _ ≤ exp (-(1 / (q:ℝ))) * (exp (-(∑ p ∈ T', (1:ℝ) / p)) * S.card) :=
          mul_le_mul_of_nonneg_left ha (exp_pos _).le
      _ = _ := by ring

/-- Counting the survivors of the zero stage. -/
lemma count_S1 (D z m : ℕ) (hD : 1 ≤ D) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ j ≤ D * m ∧ ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j) :
    (S.card : ℝ) ≤ 2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) +
      D * (primeCounting (D * m) : ℝ) := by
  classical
  have hsub : S ⊆ smoothNumbersUpTo (D * m) z ∪
      image (fun pr : ℕ × ℕ => pr.1 * pr.2)
        (range D ×ˢ primesLE (D * m)) := by
    intro j hj
    obtain ⟨hj1, hjy, hjP⟩ := hS j hj
    by_cases hs : j ∈ smoothNumbers z
    · exact mem_union_left _ (mem_smoothNumbersUpTo.mpr ⟨hjy, hs⟩)
    · have hex : ∃ q, q.Prime ∧ q ∣ j ∧ z ≤ q := by
        by_contra hcon
        apply hs
        rw [mem_smoothNumbers']
        intro p hp hpj
        by_contra hlt
        exact hcon ⟨p, hp, hpj, by omega⟩
      obtain ⟨q, hq, hqj, hzq⟩ := hex
      have hqm : m < q := by
        by_contra hle
        exact hjP q hq hzq (by omega) hqj
      obtain ⟨t, rfl⟩ := hqj
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp at hj1
        · exact h
      have ht : t < D := by
        by_contra hle
        have h1 : (m + 1) * D ≤ q * t := Nat.mul_le_mul (succ_le_of_lt hqm) (not_lt.mp hle)
        have h2 : (m + 1) * D = D * m + D := by ring
        omega
      have hqy : q ≤ D * m := le_trans (Nat.le_mul_of_pos_right q ht0) hjy
      refine mem_union_right _ (mem_image.mpr ⟨(t, q), ?_, Nat.mul_comm t q⟩)
      exact mem_product.mpr ⟨mem_range.mpr ht, mem_primesLE.mpr ⟨hqy, hq⟩⟩
  have hA : (smoothNumbersUpTo (D * m) z).card ≤ 2 ^ z * (D * m).sqrt := by
    have hc : (primesBelow z).card ≤ z :=
      (card_filter_le _ _).trans_eq (card_range z)
    exact le_trans (smoothNumbersUpTo_card_le _ _)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hc))
  have hB : (image (fun pr : ℕ × ℕ => pr.1 * pr.2)
        (range D ×ˢ primesLE (D * m))).card ≤ D * primeCounting (D * m) := by
    refine le_trans Finset.card_image_le ?_
    rw [card_product, card_range, primesLE_card_eq_primeCounting]
  have h1 : S.card ≤ 2 ^ z * (D * m).sqrt + D * primeCounting (D * m) :=
    le_trans (card_le_card hsub)
      (le_trans (card_union_le _ _) (Nat.add_le_add hA hB))
  have h1R : (S.card : ℝ) ≤ 2 ^ z * ((D * m).sqrt : ℝ) +
      D * (primeCounting (D * m) : ℝ) := by exact_mod_cast h1
  have h3 := nat_sqrt_le_real_sqrt (a := D * m)
  have h2z : (0:ℝ) ≤ 2 ^ z := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 h2z]

/-- The reciprocals of the primes diverge, so the greedy factor can be made tiny. -/
lemma exists_z (B : ℝ) :
    ∃ z : ℕ, B ≤ exp (∑ p ∈ primesBelow z, (1:ℝ) / p) := by
  have hns : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n)) :=
    not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)] at hns
  obtain ⟨z, hz⟩ := (hns.eventually (Filter.eventually_ge_atTop B)).exists
  refine ⟨z, ?_⟩
  have e : ∑ i ∈ range z, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n) i
      = ∑ p ∈ primesBelow z, (1:ℝ) / p := by
    rw [primesBelow_eq_filter_range, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [e] at hz
  linarith [add_one_le_exp (∑ p ∈ primesBelow z, (1:ℝ) / p)]

/-- The logarithm is negligible against the square root. -/
lemma log_sqrt_small (B : ℝ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in Filter.atTop, B * (Real.log m * Real.sqrt m) ≤ m := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).bound
    (by positivity : 0 < 1 / B)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h'] with m hm
  rw [← sqrt_eq_rpow] at hm
  have h1 : Real.log m ≤ 1 / B * Real.sqrt m := by
    calc Real.log m ≤ ‖Real.log m‖ := le_norm_self _
      _ ≤ 1 / B * ‖Real.sqrt m‖ := hm
      _ = 1 / B * Real.sqrt m := by rw [norm_of_nonneg (sqrt_nonneg _)]
  have hs : Real.sqrt m * Real.sqrt m = m := mul_self_sqrt (cast_nonneg m)
  have h2 : B * (Real.log m * Real.sqrt m) ≤ B * (1 / B * Real.sqrt m * Real.sqrt m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)) hB.le
  have h3 : B * (1 / B * Real.sqrt m * Real.sqrt m) = m := by
    rw [mul_assoc (1 / B), hs]; field_simp
  linarith

/-- Chebyshev input: the survivors, after the greedy saving, fit into the primes of `(m, 16 m]`. -/
lemma analytic (D z : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 ≤ ε)
    (h8 : 8 * ε * (D:ℝ) ^ 2 ≤ 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ε * (2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) ≤
        (primeCounting (16 * m) : ℝ) - primeCounting m := by
  have hB : 0 < 2 * ε * ((2:ℝ) ^ z + D) * Real.sqrt D + 4 := by positivity
  filter_upwards [log_sqrt_small _ hB, Filter.eventually_ge_atTop 17] with m h5 hm17
  have hmR : (17:ℝ) ≤ m := by exact_mod_cast hm17
  have hmpos : (0:ℝ) < m := by linarith
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hℓpos : 0 < Real.log m := Real.log_pos (by linarith)
  have hsqrt1 : 1 ≤ Real.sqrt m := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hℓs : Real.log m ≤ Real.log m * Real.sqrt m := by nlinarith
  have hlam : (1:ℝ) / 2 ≤ Real.log 2 := by linarith [log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4nn : 0 ≤ Real.log 4 := by rw [hlog4]; linarith
  -- upper Chebyshev bound at `m`
  have h1 : Real.log m * (primeCounting m : ℝ) ≤
      4 * Real.log 2 * m + Real.log m * Real.sqrt m := by
    have h := Chebyshev.pi_le_log4_mul_div (x := (m:ℝ)) (by linarith)
    rw [floor_natCast, log_sqrt (cast_nonneg m)] at h
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (primeCounting m : ℝ) - Real.sqrt m ≤ Real.log 4 * m / (Real.log m / 2))
    rw [hlog4] at h'
    nlinarith [h']
  -- lower Chebyshev bound at `16 m`
  have h2 : 16 * (m:ℝ) * Real.log 2 - 2 * Real.log m ≤
      2 * (Real.log m * (primeCounting (16 * m) : ℝ)) := by
    have h := Chebyshev.pi_ge (16 * m)
    have hcast : ((16 * m : ℕ) : ℝ) = 16 * (m:ℝ) := by push_cast; ring
    rw [hcast] at h
    have hlog16pos : 0 < Real.log (16 * (m:ℝ)) := Real.log_pos (by linarith)
    have h' := (div_le_iff₀ hlog16pos).mp h
    have hl16 : Real.log (16 * (m:ℝ)) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m:ℝ)) ≤ Real.log ((m:ℝ) * m) :=
        log_le_log (by positivity) (by nlinarith)
      rw [log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have hl17 : Real.log (16 * (m:ℝ) + 1) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m:ℝ) + 1) ≤ Real.log ((m:ℝ) * m) :=
        log_le_log (by positivity) (by nlinarith)
      rw [log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have h7 := mul_le_mul_of_nonneg_left hl16
      (cast_nonneg (α := ℝ) (primeCounting (16 * m)))
    nlinarith [h', h7, hl17]
  -- upper Chebyshev bound at `D m`
  have hcastD : ((D * m : ℕ) : ℝ) = (D:ℝ) * m := cast_mul D m
  have hsqD : Real.sqrt ((D * m : ℕ) : ℝ) = Real.sqrt D * Real.sqrt m := by
    rw [cast_mul, sqrt_mul (cast_nonneg D)]
  have h3 : Real.log m * (primeCounting (D * m) : ℝ) ≤
      4 * Real.log 2 * ((D:ℝ) * m) + Real.sqrt D * (Real.log m * Real.sqrt m) := by
    have hy_ge : (m:ℝ) ≤ ((D * m : ℕ) : ℝ) := by rw [hcastD]; nlinarith
    have h := Chebyshev.pi_le_log4_mul_div (x := ((D * m : ℕ) : ℝ)) (by linarith)
    rw [floor_natCast] at h
    have hl : Real.log m / 2 ≤ Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) := by
      rw [log_sqrt (cast_nonneg _)]
      have h6 := log_le_log hmpos hy_ge
      linarith
    have hd : Real.log 4 * ((D * m : ℕ) : ℝ) / Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hlog4nn (cast_nonneg _)) (half_pos hℓpos) hl
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (primeCounting (D * m) : ℝ) - Real.sqrt ((D * m : ℕ) : ℝ) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2))
    rw [hlog4, hsqD, hcastD] at h'
    nlinarith [h']
  rw [hsqD]
  have hm0 : (0:ℝ) ≤ m := hmpos.le
  have hlam0 : 0 ≤ Real.log 2 := by linarith
  have e1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε (cast_nonneg (α := ℝ) D))
  have e2 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hlam0 hm0)
  have e3 := mul_nonneg hm0 (sub_nonneg.mpr hlam)
  have key : Real.log m * (ε * (2 ^ z * (Real.sqrt D * Real.sqrt m) +
      D * (primeCounting (D * m) : ℝ))) ≤
      Real.log m * ((primeCounting (16 * m) : ℝ) - primeCounting m) := by
    nlinarith [e1, e2, e3, h5, h1, h2, hℓs, hm0]
  exact le_of_mul_le_mul_left key hℓpos

/-- The covering system: every `j` in `[1, D m]` lies in a chosen residue class modulo some
prime `p ≤ 16 m`. -/
lemma cover (D z m : ℕ) (hD : 1 ≤ D) (hz : z ≤ m)
    (hcount : exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) *
      (2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) ≤
        (primeCounting (16 * m) : ℝ) - primeCounting m) :
    ∃ a : ℕ → ℕ, ∀ j ∈ Icc 1 (D * m), ∃ p, p.Prime ∧ p ≤ 16 * m ∧ j % p = a p := by
  classical
  obtain ⟨S1, hS1⟩ : ∃ S1, S1 = (Icc 1 (D * m)).filter
    (fun j => ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j) := ⟨_, rfl⟩
  obtain ⟨aG, hG⟩ := greedy S1 (primesBelow z)
    (fun p hp => (prime_of_mem_primesBelow hp).pos)
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = S1.filter
    (fun j => ∀ p ∈ primesBelow z, j % p ≠ aG p) := ⟨_, rfl⟩
  rw [← hS2] at hG
  have hS1card := count_S1 D z m hD S1 (by
    intro j hj
    rw [hS1] at hj
    obtain ⟨hjI, hjP⟩ := mem_filter.mp hj
    exact ⟨(mem_Icc.mp hjI).1, (mem_Icc.mp hjI).2, hjP⟩)
  have hT : (primeCounting (16 * m) : ℝ) - primeCounting m ≤
      ((primesLE (16 * m) \ primesLE m).card : ℝ) := by
    have h := le_card_sdiff (primesLE m) (primesLE (16 * m))
    rw [primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting] at h
    have h' : primeCounting (16 * m) ≤
        (primesLE (16 * m) \ primesLE m).card + primeCounting m := by omega
    have h'' : (primeCounting (16 * m) : ℝ) ≤
        ((primesLE (16 * m) \ primesLE m).card : ℝ) + primeCounting m := by
      exact_mod_cast h'
    linarith
  have hS2T : S2.card ≤ (primesLE (16 * m) \ primesLE m).card := by
    have hR : (S2.card : ℝ) ≤ ((primesLE (16 * m) \ primesLE m).card : ℝ) :=
      calc (S2.card : ℝ) ≤ exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) * S1.card := hG
        _ ≤ exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) *
            (2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) :=
            mul_le_mul_of_nonneg_left hS1card (exp_pos _).le
        _ ≤ _ := hcount
        _ ≤ _ := hT
    exact_mod_cast hR
  obtain ⟨aO, hO⟩ := one_by_one S2 _ hS2T
  refine ⟨fun p => if p < z then aG p else if p ≤ m then 0 else aO p, ?_⟩
  intro j hj
  by_cases h1 : ∃ p, p.Prime ∧ z ≤ p ∧ p ≤ m ∧ p ∣ j
  · obtain ⟨p, hp, hzp, hpm, hpj⟩ := h1
    refine ⟨p, hp, by omega, ?_⟩
    show j % p = (if p < z then aG p else if p ≤ m then 0 else aO p)
    rw [if_neg (not_lt.mpr hzp), if_pos hpm]
    obtain ⟨t, rfl⟩ := hpj
    simp
  · have hjS1 : j ∈ S1 := by
      rw [hS1]
      exact mem_filter.mpr ⟨hj, fun p hp hzp hpm hpj => h1 ⟨p, hp, hzp, hpm, hpj⟩⟩
    by_cases h2 : ∃ p ∈ primesBelow z, j % p = aG p
    · obtain ⟨p, hp, hpe⟩ := h2
      have hp' := mem_primesBelow.mp hp
      refine ⟨p, hp'.2, by omega, ?_⟩
      show j % p = (if p < z then aG p else if p ≤ m then 0 else aO p)
      rw [if_pos hp'.1]
      exact hpe
    · have hjS2 : j ∈ S2 := by
        rw [hS2]
        exact mem_filter.mpr ⟨hjS1, fun p hp hpe => h2 ⟨p, hp, hpe⟩⟩
      obtain ⟨p, hpT, hpe⟩ := hO j hjS2
      have hpT' := mem_sdiff.mp hpT
      have h16 := mem_primesLE.mp hpT'.1
      have hgt : m < p := by
        by_contra hle
        exact hpT'.2 (mem_primesLE.mpr ⟨by omega, h16.2⟩)
      refine ⟨p, h16.2, h16.1, ?_⟩
      show j % p = (if p < z then aG p else if p ≤ m then 0 else aO p)
      rw [if_neg (by omega : ¬ p < z), if_neg (by omega : ¬ p ≤ m)]
      exact hpe

/-- Chinese remainder theorem, placing the solution just above the primorial. -/
lemma crt (n : ℕ) (b : ℕ → ℕ) : ∃ A : ℕ, primorial n ≤ A ∧ A < 2 * primorial n ∧
    ∀ p, p.Prime → p ≤ n → A ≡ b p [MOD p] := by
  classical
  have hs : ∀ p ∈ primesLE n, (id p : ℕ) ≠ 0 :=
    fun p hp => (prime_of_mem_primesLE hp).ne_zero
  have pp : Set.Pairwise (primesLE n : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (coprime_primes (prime_of_mem_primesLE (mem_coe.mp hp))
      (prime_of_mem_primesLE (mem_coe.mp hq))).mpr hne
  obtain ⟨A0, hA0⟩ := chineseRemainderOfFinset b id (primesLE n) hs pp
  refine ⟨A0 % primorial n + primorial n, Nat.le_add_left _ _, ?_, ?_⟩
  · have := mod_lt A0 (primorial_pos n)
    omega
  · intro p hp hpn
    have hmem : p ∈ primesLE n := mem_primesLE.mpr ⟨hpn, hp⟩
    have hdvd : p ∣ primorial n := (Nat.Prime.dvd_primorial_iff hp).mpr hpn
    have h1 : A0 % primorial n ≡ A0 [MOD p] := (mod_modEq A0 (primorial n)).of_dvd hdvd
    have h2 : A0 % primorial n + primorial n ≡ A0 % primorial n [MOD p] := by
      have h3 : primorial n ≡ 0 [MOD p] := (modEq_zero_iff_dvd).mpr hdvd
      simpa using ModEq.add_left (A0 % primorial n) h3
    exact h2.trans (h1.trans (hA0 p hmem))

end OMAa217H2

open OMAa217H2 in
theorem OMA.solution : OMA.R_oeis_a217864_R1.H2 := by
  intro T
  classical
  have hD1 : 1 ≤ 112 := by norm_num
  obtain ⟨z, hz⟩ := exists_z (8 * ((112 : ℕ) : ℝ) ^ 2)
  have hε0 : 0 ≤ exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) := (exp_pos _).le
  have h8 : 8 * exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) * ((112 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    have h1 : exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) *
        exp (∑ p ∈ primesBelow z, (1:ℝ) / p) = 1 := by
      rw [← exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left hz hε0
    linarith
  obtain ⟨m, hcount, hmge⟩ := ((analytic 112 z hD1 _ hε0 h8).and
    (Filter.eventually_ge_atTop (z + T + 17))).exists
  obtain ⟨a, ha⟩ := cover 112 z m hD1 (by omega) hcount
  obtain ⟨A, hA1, hA2, hA3⟩ := crt (16 * m) (fun p => p - a p)
  have hAm : 16 * m ≤ A := le_trans le_primorial_self hA1
  have hnp : ∀ j, 1 ≤ j → j ≤ 112 * m → ¬ (A + j).Prime := by
    intro j hj1 hj2 hprime
    obtain ⟨p, hp, hpn, hpa⟩ := ha j (mem_Icc.mpr ⟨hj1, hj2⟩)
    have hle : a p ≤ p := by rw [← hpa]; exact (mod_lt j hp.pos).le
    have hj' : j ≡ a p [MOD p] := by rw [← hpa]; exact (mod_modEq j p).symm
    have hmod : A + j ≡ (p - a p) + a p [MOD p] := ModEq.add (hA3 p hp hpn) hj'
    rw [Nat.sub_add_cancel hle] at hmod
    have hdvd : p ∣ A + j :=
      (modEq_zero_iff_dvd).mp (hmod.trans ((modEq_zero_iff_dvd).mpr (dvd_refl p)))
    have h := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
    omega
  -- the logarithm of the window start
  have hA5 : A + 5 ≤ 4 ^ (16 * m + 2) := by
    have h2 := primorial_le_four_pow (16 * m)
    have h3 : 4 ^ (16 * m + 2) = 16 * 4 ^ (16 * m) := by rw [pow_add]; ring
    have h4 : 1 ≤ 4 ^ (16 * m) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith
  have hL : Real.log (((A + 1 : ℕ) : ℝ) + 4) ≤ (16 * (m:ℝ) + 2) * 1.3863 := by
    have hpos : (0:ℝ) < ((A + 1 : ℕ) : ℝ) + 4 := by positivity
    have hle : ((A + 1 : ℕ) : ℝ) + 4 ≤ (4:ℝ) ^ (16 * m + 2) := by
      have : ((A + 5 : ℕ) : ℝ) ≤ ((4 ^ (16 * m + 2) : ℕ) : ℝ) := by exact_mod_cast hA5
      push_cast at this ⊢; linarith
    have h1 := Real.log_le_log hpos hle
    rw [Real.log_pow] at h1
    have h2 : ((16 * m + 2 : ℕ) : ℝ) = 16 * (m:ℝ) + 2 := by push_cast; ring
    rw [h2] at h1
    have hm0 : (0:ℝ) ≤ 16 * (m:ℝ) + 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog4.le hm0]
  have hL0 : 0 ≤ Real.log (((A + 1 : ℕ) : ℝ) + 4) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg A : (0:ℝ) ≤ A)])
  have hceil : ⌈Real.log (((A + 1 : ℕ) : ℝ) + 4)⌉₊ < 23 * m + 4 := by
    have h1 := Nat.ceil_lt_add_one hL0
    have h2 : (⌈Real.log (((A + 1 : ℕ) : ℝ) + 4)⌉₊ : ℝ) < ((23 * m + 4 : ℕ) : ℝ) := by
      rw [show ((23 * m + 4 : ℕ) : ℝ) = 23 * (m:ℝ) + 4 by push_cast; ring]
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact_mod_cast h2
  refine ⟨A + 1, by omega, ?_⟩
  intro p hp hprime
  rw [mem_Icc] at hp
  obtain ⟨j, rfl⟩ : ∃ j, p = A + j := ⟨p - A, by omega⟩
  exact hnp j (by omega) (by omega) hprime
