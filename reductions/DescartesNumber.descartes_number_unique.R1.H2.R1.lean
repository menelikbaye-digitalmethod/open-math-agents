import OMAReductions.R_DescartesNumber_descartes_number_unique_R1

-- Reduction DescartesNumber.descartes_number_unique.R1.H2.R1 of step DescartesNumber.descartes_number_unique.R1.H2
-- Credit: @galkatz373 (building on the abundancy-bound analysis in team note #536820 by @ordinarybob)

/-!
# Deficiency identity and prime-support lower bounds for DescartesNumber.R1.H2

For any Descartes factorization `(m, w)` (`w` composite, `m * w` odd, `m.Coprime w`,
`σ(m) * (w + 1) = 2 * m * w`) with `IsSquare m` and `w % 4 = 1`:
1. **Deficiency identity:** `σ(m) < 2 * m`, `(2 * m - σ(m)) * w = σ(m)`, and
   `σ(m) / m = 2 * w / (w + 1)`.
2. **Euler-product abundancy bound:** for every `m > 1`,
   `(σ(m) : ℚ) / m < ∏ p ∈ m.primeFactors, (p : ℚ) / (p - 1)`.
3. **Branch `3 ∣ m` (`25 ≤ w`, since `3 ∤ w`, `w` odd composite `≡ 1 mod 4`):**
   - `σ(m) / m ≥ 25 / 13`, which rules out `m.primeFactors.card ≤ 2` since `(3/2)(5/4) = 15/8 < 25/13`.
   - If `5 ∣ m` (`H1`): `3 ≤ m.primeFactors.card`, and `m * w ≠ descartesExample` since `5 ∤ descartesExample`.
   - If `¬ 5 ∣ m` (`H2`): `card = 3` is also eliminated — for `w = 25`, `σ(m)/m = 25/13` forces
     `13 ∣ m`, giving `(3/2)(7/6)(13/12) = 91/48 < 25/13`; for `w ≥ 49` (the next odd composite
     `≡ 1 mod 4` coprime to `3`), `(3/2)(7/6)(11/10) = 77/40 < 49/25 ≤ 2w/(w+1)`. Thus
     `4 ≤ m.primeFactors.card` (this is the unique branch containing `descartesExample`).
4. **Branch `¬ 3 ∣ m` (`H3`, `9 ≤ w`):**
   - `σ(m) / m ≥ 9 / 5`, whereas at most four primes `≥ 5` give
     `(5/4)(7/6)(11/10)(13/12) = 5005/2880 < 9/5`, forcing `5 ≤ m.primeFactors.card`.
   - Since `descartesExample = 3^2 * 7^2 * 11^2 * 13^2 * 19^2 * 61` has only four prime factors
     outside `{3, 61}` (and `61 ∤ m` because `m` is a square), `m * w ≠ descartesExample`.
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1

open ArithmeticFunction Finset DescartesNumber

private theorem sigma_prime_pow_ratio_lt {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / ((p ^ e : ℕ) : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hgeom : (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 :=
    geom_sum_mul (p : ℚ) (e + 1)
  have hcast : ((∑ i ∈ range (e + 1), p ^ i : ℕ) : ℚ) = ∑ i ∈ range (e + 1), (p : ℚ) ^ i := by
    push_cast; rfl
  rw [hcast, Nat.cast_pow, div_lt_div_iff₀ hpe hpm1, hgeom, pow_succ]
  linarith

private theorem sigma_ratio_lt_euler_prod {m : ℕ} (hm : 1 < m) :
    (sigma 1 m : ℚ) / (m : ℚ) < ∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hm0 : m ≠ 0 := by omega
  have hfact : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    Nat.prod_primeFactors_pow_factorization hm0
  have hprod_m : (m : ℚ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℚ) := by
    conv_lhs => rw [hfact]
    rw [Nat.cast_prod]
  have hprod_sig : (sigma 1 m : ℚ) =
      ∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) : ℚ) := by
    have hnat : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
      conv_lhs => rw [hfact]
      exact isMultiplicative_sigma.map_prod (fun p => p ^ m.factorization p) m.primeFactors
        (fun p hp q hq hpq =>
          Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hpq))
    rw [hnat, Nat.cast_prod]
  rw [hprod_sig, hprod_m, ← Finset.prod_div_distrib]
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩⟩
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos : (0 : ℚ) < ((p ^ m.factorization p : ℕ) : ℚ) := by
      exact_mod_cast pow_pos hpp.pos _
    have hsp : (0 : ℚ) < (sigma 1 (p ^ m.factorization p) : ℚ) := by
      have : 0 < sigma 1 (p ^ m.factorization p) := by
        rw [sigma_one_apply_prime_pow hpp]
        exact Finset.sum_pos (fun i _ => pow_pos hpp.pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
      exact_mod_cast this
    exact div_pos hsp hpos
  · intro p hp
    exact sigma_prime_pow_ratio_lt (Nat.prime_of_mem_primeFactors hp)

private theorem ratio_antitone {p q : ℕ} (hp : 2 ≤ p) (hle : p ≤ q) :
    (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hle
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  rw [div_le_div_iff₀ hq1 hp1]
  linarith

private theorem ratio_ge_one {p : ℕ} (hp : 2 ≤ p) : (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem w_ge_nine {w : ℕ} (hcomp : 1 < w ∧ ¬ w.Prime) (hmod : w % 4 = 1) : 9 ≤ w := by
  rcases hcomp with ⟨hw1, hw_np⟩
  by_contra hlt
  have hw8 : w ≤ 8 := by omega
  interval_cases w <;> try omega
  exact hw_np (by decide)

private theorem w_ge_25_of_not_dvd_three {w : ℕ} (hcomp : 1 < w ∧ ¬ w.Prime)
    (hmod : w % 4 = 1) (h3 : ¬ 3 ∣ w) : 25 ≤ w := by
  rcases hcomp with ⟨hw1, hw_np⟩
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  by_contra hlt
  have hw24 : w ≤ 24 := by omega
  interval_cases w <;> (try omega) <;> exact hw_np (by decide)

private theorem w_eq_25_or_ge_49 {w : ℕ} (hcomp : 1 < w ∧ ¬ w.Prime)
    (hmod : w % 4 = 1) (h3 : ¬ 3 ∣ w) : w = 25 ∨ 49 ≤ w := by
  have h25 := w_ge_25_of_not_dvd_three hcomp hmod h3
  rcases hcomp with ⟨hw1, hw_np⟩
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  by_cases h49 : 49 ≤ w
  · exact Or.inr h49
  · left
    by_contra hne
    have hw48 : w ≤ 48 := by omega
    interval_cases w <;> (try omega) <;> exact hw_np (by decide)

private theorem two_mul_div_succ_mono {a b : ℕ} (hab : a ≤ b) :
    (2 * (a : ℚ)) / ((a : ℚ) + 1) ≤ (2 * (b : ℚ)) / ((b : ℚ) + 1) := by
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem prod_card_le_two_odd {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) (hcard : s.card ≤ 2) :
    (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤ 15 / 8 := by
  have hcard_c : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hcard_c with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]; norm_num
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.prod_singleton]
    have hp := (hs p (mem_singleton_self p)).2
    have hle := ratio_antitone (by decide : 2 ≤ 3) hp
    norm_num at hle
    linarith
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
    have hpp := hs p (by simp)
    have hqq := hs q (by simp)
    rw [Finset.prod_pair hpq]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hq5 : 5 ≤ q := by
        have : q ≠ 4 := fun h4 => by rw [h4] at hqq; exact absurd hqq.1 (by decide)
        omega
      have hp_le := ratio_antitone (by decide : 2 ≤ 3) hpp.2
      have hq_le := ratio_antitone (by decide : 2 ≤ 5) hq5
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have := ratio_ge_one (by omega : 2 ≤ q); linarith
      have hmul := mul_le_mul hp_le hq_le hq_nn (by norm_num)
      norm_num at hmul
      exact hmul
    · have hp5 : 5 ≤ p := by
        have : p ≠ 4 := fun h4 => by rw [h4] at hpp; exact absurd hpp.1 (by decide)
        omega
      have hp_le := ratio_antitone (by decide : 2 ≤ 5) hp5
      have hq_le := ratio_antitone (by decide : 2 ≤ 3) hqq.2
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have := ratio_ge_one (by omega : 2 ≤ q); linarith
      have hmul := mul_le_mul hp_le hq_le hq_nn (by norm_num)
      norm_num at hmul
      exact hmul

private theorem prod_card_three_with_3_no_5 {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≠ 5) (h3 : 3 ∈ s) (hcard : s.card = 3) :
    (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤ 77 / 40 := by
  have herase_card : (s.erase 3).card = 2 := by rw [card_erase_of_mem h3, hcard]
  obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp herase_card
  have hsplit : s = insert 3 (s.erase 3) := (insert_erase h3).symm
  rw [hsplit, Finset.prod_insert (notMem_erase 3 s), heq, Finset.prod_pair hpq]
  have hp_mem : p ∈ s.erase 3 := by rw [heq]; simp
  have hq_mem : q ∈ s.erase 3 := by rw [heq]; simp
  have hp3 : p ≠ 3 := ne_of_mem_erase hp_mem
  have hq3 : q ≠ 3 := ne_of_mem_erase hq_mem
  have hpp := hs p (mem_of_mem_erase hp_mem)
  have hqq := hs q (mem_of_mem_erase hq_mem)
  have hp7 : 7 ≤ p := by
    have : p ≠ 4 ∧ p ≠ 6 := ⟨fun h => absurd (h ▸ hpp.1) (by decide), fun h => absurd (h ▸ hpp.1) (by decide)⟩
    omega
  have hq7 : 7 ≤ q := by
    have : q ≠ 4 ∧ q ≠ 6 := ⟨fun h => absurd (h ▸ hqq.1) (by decide), fun h => absurd (h ▸ hqq.1) (by decide)⟩
    omega
  have h11 : (7 ≤ p ∧ 11 ≤ q) ∨ (11 ≤ p ∧ 7 ≤ q) := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · left; refine ⟨hp7, ?_⟩
      have : q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 :=
        ⟨fun h => absurd (h ▸ hqq.1) (by decide), fun h => absurd (h ▸ hqq.1) (by decide),
         fun h => absurd (h ▸ hqq.1) (by decide)⟩
      omega
    · right; refine ⟨?_, hq7⟩
      have : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 :=
        ⟨fun h => absurd (h ▸ hpp.1) (by decide), fun h => absurd (h ▸ hpp.1) (by decide),
         fun h => absurd (h ▸ hpp.1) (by decide)⟩
      omega
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by have := ratio_ge_one (by omega : 2 ≤ q); linarith
  rcases h11 with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · have hmul := mul_le_mul (ratio_antitone (by decide : 2 ≤ 7) hp')
      (ratio_antitone (by decide : 2 ≤ 11) hq') hq_nn (by norm_num)
    norm_num at hmul ⊢
    linarith
  · have hmul := mul_le_mul (ratio_antitone (by decide : 2 ≤ 11) hp')
      (ratio_antitone (by decide : 2 ≤ 7) hq') hq_nn (by norm_num)
    norm_num at hmul ⊢
    linarith

private theorem prod_card_three_with_3_13_no_5 {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≠ 5) (h3 : 3 ∈ s) (h13 : 13 ∈ s) (hcard : s.card = 3) :
    (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤ 91 / 48 := by
  have h13_in : 13 ∈ s.erase 3 := mem_erase.mpr ⟨by decide, h13⟩
  have hrem_card : ((s.erase 3).erase 13).card = 1 := by
    rw [card_erase_of_mem h13_in, card_erase_of_mem h3, hcard]
  obtain ⟨p, heq⟩ := Finset.card_eq_one.mp hrem_card
  have hsplit : s = insert 3 (insert 13 ((s.erase 3).erase 13)) := by
    rw [insert_erase h13_in, insert_erase h3]
  rw [hsplit, Finset.prod_insert (by simp [mem_insert, mem_erase]),
    Finset.prod_insert (notMem_erase 13 _), heq, Finset.prod_singleton]
  have hp_mem : p ∈ (s.erase 3).erase 13 := by rw [heq]; simp
  have hp3 : p ≠ 3 := ne_of_mem_erase (mem_of_mem_erase hp_mem)
  have hpp := hs p (mem_of_mem_erase (mem_of_mem_erase hp_mem))
  have hp7 : 7 ≤ p := by
    have : p ≠ 4 ∧ p ≠ 6 := ⟨fun h => absurd (h ▸ hpp.1) (by decide), fun h => absurd (h ▸ hpp.1) (by decide)⟩
    omega
  have hp_le := ratio_antitone (by decide : 2 ≤ 7) hp7
  norm_num at hp_le ⊢
  linarith

private theorem prod_le_of_card_le_one {s : Finset ℕ} {b : ℕ} (hb : 2 ≤ b)
    (hs : ∀ p ∈ s, b ≤ p) (hcard : s.card ≤ 1) :
    (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤ (b : ℚ) / ((b : ℚ) - 1) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [ratio_ge_one hb]
  · have h1 : s.card = 1 := by have := hne.card_pos; omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.prod_singleton]
    exact ratio_antitone hb (hs p (mem_singleton_self p))

private theorem prod_peel_min {s : Finset ℕ} {b b' : ℕ} {B : ℚ}
    (hb : 2 ≤ b) (hB : 1 ≤ B) (hbb : b < b')
    (hs : ∀ p ∈ s, p.Prime ∧ b ≤ p)
    (hnext : ∀ p, p.Prime → b < p → b' ≤ p)
    (hrec : ∀ t : Finset ℕ, t.card ≤ s.card - 1 → (∀ p ∈ t, p.Prime ∧ b' ≤ p) →
      (∏ p ∈ t, (p : ℚ) / ((p : ℚ) - 1)) ≤ B) :
    (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤ ((b : ℚ) / ((b : ℚ) - 1)) * B := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.prod_empty]
    have h1 := ratio_ge_one hb
    nlinarith only [h1, hB]
  · set m := s.min' hne
    have hm_mem : m ∈ s := min'_mem s hne
    have hm_le : b ≤ m := (hs m hm_mem).2
    have hsplit : s = insert m (s.erase m) := (insert_erase hm_mem).symm
    rw [hsplit, Finset.prod_insert (notMem_erase m s)]
    have hcard' : (s.erase m).card ≤ s.card - 1 := by rw [card_erase_of_mem hm_mem]
    have hs' : ∀ p ∈ s.erase m, p.Prime ∧ b' ≤ p := by
      intro p hp
      have hps := hs p (mem_of_mem_erase hp)
      have hne_m : p ≠ m := ne_of_mem_erase hp
      have hge_m : m ≤ p := min'_le s p (mem_of_mem_erase hp)
      exact ⟨hps.1, hnext p hps.1 (by omega)⟩
    have h1 : (m : ℚ) / ((m : ℚ) - 1) ≤ (b : ℚ) / ((b : ℚ) - 1) := ratio_antitone hb hm_le
    have h2 : (∏ p ∈ s.erase m, (p : ℚ) / ((p : ℚ) - 1)) ≤ B := hrec (s.erase m) hcard' hs'
    have h2_nn : (0 : ℚ) ≤ ∏ p ∈ s.erase m, (p : ℚ) / ((p : ℚ) - 1) := by
      apply Finset.prod_nonneg
      intro p hp
      have := ratio_ge_one (by have := (hs' p hp).2; omega : 2 ≤ p)
      linarith
    have hb_nn : (0 : ℚ) ≤ (b : ℚ) / ((b : ℚ) - 1) := by have := ratio_ge_one hb; linarith
    exact mul_le_mul h1 h2 h2_nn hb_nn

private theorem prod_card_le_four_ge_five {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) (hcard : s.card ≤ 4) :
    (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤ 5005 / 2880 := by
  have h13 : ∀ t : Finset ℕ, t.card ≤ 1 → (∀ p ∈ t, p.Prime ∧ 13 ≤ p) →
      (∏ p ∈ t, (p : ℚ) / ((p : ℚ) - 1)) ≤ 13 / 12 := by
    intro t ht hst
    calc (∏ p ∈ t, (p : ℚ) / ((p : ℚ) - 1))
        ≤ ((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) :=
          prod_le_of_card_le_one (b := 13) (by decide) (fun p hp => (hst p hp).2) ht
      _ = 13 / 12 := by norm_num
  have h11 : ∀ t : Finset ℕ, t.card ≤ 2 → (∀ p ∈ t, p.Prime ∧ 11 ≤ p) →
      (∏ p ∈ t, (p : ℚ) / ((p : ℚ) - 1)) ≤ (11 / 10 : ℚ) * (13 / 12) := by
    intro t ht hst
    have hstep := prod_peel_min (b := 11) (b' := 13) (B := 13 / 12)
      (by decide) (by norm_num) (by decide) hst
      (fun p hp h11' => by
        have : p ≠ 12 := fun h => absurd (h ▸ hp) (by decide)
        omega)
      (fun u hu hsu => h13 u (by omega) hsu)
    norm_num at hstep ⊢
    exact hstep
  have h7 : ∀ t : Finset ℕ, t.card ≤ 3 → (∀ p ∈ t, p.Prime ∧ 7 ≤ p) →
      (∏ p ∈ t, (p : ℚ) / ((p : ℚ) - 1)) ≤ (7 / 6 : ℚ) * ((11 / 10 : ℚ) * (13 / 12)) := by
    intro t ht hst
    have hstep := prod_peel_min (b := 7) (b' := 11) (B := (11 / 10 : ℚ) * (13 / 12))
      (by decide) (by norm_num) (by decide) hst
      (fun p hp h7' => by
        have : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 :=
          ⟨fun h => absurd (h ▸ hp) (by decide), fun h => absurd (h ▸ hp) (by decide),
           fun h => absurd (h ▸ hp) (by decide)⟩
        omega)
      (fun u hu hsu => h11 u (by omega) hsu)
    norm_num at hstep ⊢
    exact hstep
  have h5 := prod_peel_min (b := 5) (b' := 7) (B := (7 / 6 : ℚ) * ((11 / 10 : ℚ) * (13 / 12)))
    (by decide) (by norm_num) (by decide) hs
    (fun p hp h5' => by
      have : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide)
      omega)
    (fun u hu hsu => h7 u (by omega) hsu)
  norm_num at h5 ⊢
  exact h5

private theorem not_eq_descartesExample_of_five_dvd {m w : ℕ} (h5 : 5 ∣ m) :
    m * w ≠ descartesExample := by
  intro heq
  have h5d : 5 ∣ descartesExample := heq ▸ dvd_mul_of_dvd_left h5 w
  have : ¬ 5 ∣ descartesExample := by decide
  exact this h5d

private theorem not_eq_descartesExample_of_not_dvd_three {m w : ℕ}
    (hsq : IsSquare m) (h3 : ¬ 3 ∣ m) (hcard5 : 5 ≤ m.primeFactors.card) :
    m * w ≠ descartesExample := by
  intro heq
  have hm_dvd : m ∣ descartesExample := ⟨w, heq.symm⟩
  have hm0 : m ≠ 0 := by intro h0; rw [h0, zero_mul] at heq; exact absurd heq (by decide)
  have h61 : ¬ 61 ∣ m := by
    intro h61m
    obtain ⟨r, rfl⟩ := hsq
    have h61r : 61 ∣ r := ((by norm_num : Nat.Prime 61).dvd_mul.mp h61m).elim id id
    have h61sq : 61 ^ 2 ∣ r * r := by rw [pow_two]; exact mul_dvd_mul h61r h61r
    have h61sq_d : 61 ^ 2 ∣ descartesExample := h61sq.trans hm_dvd
    have : ¬ 61 ^ 2 ∣ descartesExample := by decide
    exact this h61sq_d
  have hsub : m.primeFactors ⊆ ({7, 11, 13, 19} : Finset ℕ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hpd : p ∣ 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by
      have hd_eq : descartesExample = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by decide
      rw [← hd_eq]; exact hpm.trans hm_dvd
    have hcases : p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 19 ∨ p = 61 := by
      simp only [hpp.dvd_mul] at hpd
      rcases hpd with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp h)))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hpm h3
    · simp
    · simp
    · simp
    · simp
    · exact absurd hpm h61
  have hcard_le : m.primeFactors.card ≤ 4 := le_trans (Finset.card_le_card hsub) (by decide)
  omega

/-- Branch `3 ∣ m ∧ 5 ∣ m`: forces `25 ≤ w`, `3 ≤ m.primeFactors.card`, deficiency identity
`(2 * m - σ(m)) * w = σ(m)`, and excludes `descartesExample` (since `5 ∤ descartesExample`). -/
def H1 : Prop :=
  ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    3 ∣ m → 5 ∣ m → 25 ≤ w → 3 ≤ m.primeFactors.card →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    False

/-- Branch `3 ∣ m ∧ ¬ 5 ∣ m` (containing `descartesExample`): forces `25 ≤ w`,
`4 ≤ m.primeFactors.card`, and `(2 * m - σ(m)) * w = σ(m)`. -/
def H2 : Prop :=
  ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    3 ∣ m → ¬ 5 ∣ m → 25 ≤ w → 4 ≤ m.primeFactors.card →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    m * w = descartesExample

/-- Branch `¬ 3 ∣ m`: forces `9 ≤ w`, `5 ≤ m.primeFactors.card`, `(2 * m - σ(m)) * w = σ(m)`,
and excludes `descartesExample` (which has at most 4 prime factors outside `{3, 61}`). -/
def H3 : Prop :=
  ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    ¬ 3 ∣ m → 9 ≤ w → 5 ≤ m.primeFactors.card →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    False

theorem main : H1 → H2 → H3 → OMA.R_DescartesNumber_descartes_number_unique_R1.H2 := by
  intro h35 h3no5 hno3 m w hf hsq hw4
  have ⟨hcomp, hodd_mw, hcop, hsig_eq⟩ := hf
  have hodd_m : Odd m := hodd_mw.of_dvd_nat (dvd_mul_right m w)
  have hm_pos : 0 < m := by obtain ⟨k, hk⟩ := hodd_m; omega
  have hw9 : 9 ≤ w := w_ge_nine hcomp hw4
  have hsig_pos : 0 < sigma 1 m := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩
  have hsig_lt : sigma 1 m < 2 * m := by nlinarith only [hsig_eq, hsig_pos, hw9]
  have hdef_eq : (2 * m - sigma 1 m) * w = sigma 1 m := by
    zify [le_of_lt hsig_lt]
    have hz : (sigma 1 m : ℤ) * ((w : ℤ) + 1) = 2 * (m : ℤ) * (w : ℤ) := by exact_mod_cast hsig_eq
    linarith only [hz]
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    subst hm1
    have hs1 : sigma 1 1 = 1 := by decide
    rw [hs1] at hsig_eq
    omega
  have hratio_eq : (sigma 1 m : ℚ) / (m : ℚ) = (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hq : (sigma 1 m : ℚ) * ((w : ℚ) + 1) = 2 * (m : ℚ) * (w : ℚ) := by exact_mod_cast hsig_eq
    linarith only [hq]
  have hratio_lt := sigma_ratio_lt_euler_prod hm_gt1
  rw [hratio_eq] at hratio_lt
  have hall_odd : ∀ p ∈ m.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have h2m := Nat.mod_eq_zero_of_dvd hpm
      have := Nat.odd_iff.mp hodd_m
      omega
    exact ⟨hpp, by have := hpp.two_le; omega⟩
  by_cases h3m : 3 ∣ m
  · have h3notw : ¬ 3 ∣ w := fun h3w =>
      (by decide : ¬ 3 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3m h3w)
    have hw25 : 25 ≤ w := w_ge_25_of_not_dvd_three hcomp hw4 h3notw
    have hge25 : (25 / 13 : ℚ) ≤ (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
      have hmono := two_mul_div_succ_mono hw25
      norm_num at hmono
      exact hmono
    have hcard3 : 3 ≤ m.primeFactors.card := by
      by_contra hlt
      have hle := prod_card_le_two_odd hall_odd (by omega)
      linarith only [hge25, hratio_lt, hle]
    by_cases h5m : 5 ∣ m
    · exact absurd (h35 m w hf hsq hw4 h3m h5m hw25 hcard3 hsig_lt hdef_eq) id
    · have hcard4 : 4 ≤ m.primeFactors.card := by
        by_contra hlt
        have hc3 : m.primeFactors.card = 3 := by omega
        have hall_no5 : ∀ p ∈ m.primeFactors, p.Prime ∧ 3 ≤ p ∧ p ≠ 5 := by
          intro p hp
          have ho := hall_odd p hp
          refine ⟨ho.1, ho.2, fun h5p => h5m (h5p ▸ Nat.dvd_of_mem_primeFactors hp)⟩
        have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3m, hm_pos.ne'⟩
        rcases w_eq_25_or_ge_49 hcomp hw4 h3notw with rfl | hw49
        · have h13_dvd_m : 13 ∣ m := by
            have h13 : 13 ∣ m * 25 := by
              refine ⟨sigma 1 m, ?_⟩
              linarith only [hsig_eq]
            have hcop13 : (13 : ℕ).Coprime 25 := by decide
            exact hcop13.dvd_of_dvd_mul_right h13
          have h13mem : 13 ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨by decide, h13_dvd_m, hm_pos.ne'⟩
          have hle := prod_card_three_with_3_13_no_5 hall_no5 h3mem h13mem hc3
          linarith only [hge25, hratio_lt, hle]
        · have hge49 : (49 / 25 : ℚ) ≤ (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
            have hmono := two_mul_div_succ_mono hw49
            norm_num at hmono
            exact hmono
          have hle := prod_card_three_with_3_no_5 hall_no5 h3mem hc3
          linarith only [hge49, hratio_lt, hle]
      exact h3no5 m w hf hsq hw4 h3m h5m hw25 hcard4 hsig_lt hdef_eq
  · have hge9 : (9 / 5 : ℚ) ≤ (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
      have hmono := two_mul_div_succ_mono hw9
      norm_num at hmono
      exact hmono
    have hall_ge5 : ∀ p ∈ m.primeFactors, p.Prime ∧ 5 ≤ p := by
      intro p hp
      have ho := hall_odd p hp
      have hp3 : p ≠ 3 := fun h3p => h3m (h3p ▸ Nat.dvd_of_mem_primeFactors hp)
      have hp4 : p ≠ 4 := fun h4p => absurd (h4p ▸ ho.1) (by decide)
      exact ⟨ho.1, by omega⟩
    have hcard5 : 5 ≤ m.primeFactors.card := by
      by_contra hlt
      have hle := prod_card_le_four_ge_five hall_ge5 (by omega)
      linarith only [hge9, hratio_lt, hle]
    exact absurd (hno3 m w hf hsq hw4 h3m hw9 hcard5 hsig_lt hdef_eq) id

end OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1
