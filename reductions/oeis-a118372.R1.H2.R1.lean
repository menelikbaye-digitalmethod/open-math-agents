import OMAReductions.R_oeis_a118372_R1

-- Reduction oeis-a118372.R1.H2.R1 of step oeis-a118372.R1.H2.
-- Discharges prime-power k (including k = 0, 1, 2^a, p^r), 2^a * p^(2m), and k = 126,
-- splitting remaining cases into odd k (H1), even two-prime-factor k = 2^a * p^r with odd r ≥ 3 (H2),
-- and even k ≠ 126 with at least three distinct prime factors (H3).

namespace OMA.R_oeis_a118372_R1_H2_R1

open Nat Finset ArithmeticFunction OMA.S_oeis_a118372

private lemma inS_of_le {n : ℕ} (hn : 0 < n) (hl : sigma 1 n ≤ 2 * n) : inS n = true := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp [inS]
    | succ n =>
      rw [inS]
      apply decide_eq_true
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hl
      have le := Finset.sum_le_sum (s := (n + 2).properDivisors.attach)
        (fun (d : {x // x ∈ (n + 2).properDivisors}) _ =>
          show (if inS d.val then d.val else 0) ≤ d.val by split <;> omega)
      rw [Finset.sum_attach (f := fun x : ℕ => x)] at le
      change (∑ i ∈ (n + 2).properDivisors, i) + (n + 2) ≤ 2 * (n + 2) at hl
      omega

private lemma isSPerfect_one_lt {k : ℕ} (hk : IsSPerfect k) : 1 < k := by
  rcases hk with ⟨hpos, hs⟩
  by_contra hle
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · omega
  · simp [sSum] at hs

private lemma two_mul_le_sigma_of_isSPerfect {k : ℕ} (hk : IsSPerfect k) :
    2 * k ≤ sigma 1 k := by
  rcases hk with ⟨_, hs⟩
  have hle : sSum k ≤ ∑ d ∈ k.properDivisors, d := by
    unfold sSum
    refine Finset.sum_le_sum (fun d _ => ?_)
    split <;> omega
  rw [hs] at hle
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_prime_pow_lt_two_mul {p : ℕ} (hp : p.Prime) (r : ℕ) :
    sigma 1 (p ^ r) < 2 * p ^ r := by
  rw [sigma_one_apply_prime_pow hp]
  have hgeom : (∑ i ∈ Finset.range (r + 1), p ^ i) * (p - 1) + 1 = p ^ (r + 1) := by
    have h := geom_sum_mul_add (p - 1) (r + 1)
    rwa [Nat.sub_add_cancel hp.one_le] at h
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : p ^ (r + 1) ≤ 2 * (p - 1) * p ^ r := by
    rw [_root_.pow_succ']
    exact Nat.mul_le_mul_right (p ^ r) (by omega)
  nlinarith

private lemma not_isSPerfect_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ¬ IsSPerfect (p ^ r) := by
  intro hsp
  have h1 := two_mul_le_sigma_of_isSPerfect hsp
  have h2 := sigma_prime_pow_lt_two_mul hp r
  omega

private lemma two_le_primeFactors_card_of_isSPerfect {k : ℕ} (hk : IsSPerfect k) :
    2 ≤ k.primeFactors.card := by
  have hk1 : 1 < k := isSPerfect_one_lt hk
  by_contra hlt
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hk1
  have hcard1 : k.primeFactors.card = 1 := by
    have := hne.card_pos
    omega
  obtain ⟨p, hp_mem⟩ := Finset.card_eq_one.mp hcard1
  have hp : p.Prime :=
    Nat.prime_of_mem_primeFactors (by rw [hp_mem]; exact Finset.mem_singleton_self p)
  have hpow : k = p ^ k.factorization p := by
    have hsupp : k.factorization.support = {p} := by
      simpa [Nat.support_factorization] using hp_mem
    calc
      k = k.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hk.1.ne').symm
      _ = ∏ q ∈ k.factorization.support, q ^ k.factorization q := rfl
      _ = p ^ k.factorization p := by rw [hsupp, Finset.prod_singleton]
  exact not_isSPerfect_prime_pow hp (k.factorization p) (hpow ▸ hk)

private lemma even_odd_part_sSum_of_even_isSPerfect {a m : ℕ} (ha : 1 ≤ a) (hm : Odd m)
    (hsp : IsSPerfect (2 ^ a * m)) :
    Even (∑ u ∈ m.divisors, if inS u then u else 0) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hm)
  have h2a_gt1 : 1 < 2 ^ a := Nat.one_lt_pow (by omega) (by decide : 1 < 2)
  have hm_lt : m < 2 ^ a * m := by nlinarith
  have hfilt : (2 ^ a * m).properDivisors.filter (· ∣ m) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdm⟩
      exact ⟨hdm, hm_pos.ne'⟩
    · rintro ⟨hdm, _⟩
      have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hdm
      exact ⟨⟨dvd_mul_of_dvd_right hdm (2 ^ a), lt_of_le_of_lt hd_le hm_lt⟩, hdm⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (2 ^ a * m).properDivisors) (p := fun d => d ∣ m)
    (f := fun d => if inS d then d else 0)
  rw [hfilt] at hsplit
  change (∑ x ∈ m.divisors, if inS x then x else 0) +
      (∑ x ∈ (2 ^ a * m).properDivisors.filter (fun d => ¬ d ∣ m),
        if inS x then x else 0) = sSum (2 ^ a * m) at hsplit
  have hrest_even : Even (∑ x ∈ (2 ^ a * m).properDivisors.filter (fun d => ¬ d ∣ m),
      if inS x then x else 0) := by
    refine Finset.even_sum _ (fun d hd => ?_)
    simp only [Finset.mem_filter, Nat.mem_properDivisors] at hd
    have h2d : 2 ∣ d := by
      by_contra hndvd
      have hcop : d.Coprime (2 ^ a) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm.pow_right a
      exact hd.2 (hcop.dvd_of_dvd_mul_left hd.1.1)
    split
    · exact even_iff_two_dvd.mpr h2d
    · exact ⟨0, rfl⟩
  have hsum_even : Even (sSum (2 ^ a * m)) := by
    rw [hsp.2]
    exact (even_two.pow_of_ne_zero (by omega)).mul_right m
  rw [← hsplit] at hsum_even
  exact (Nat.even_add.mp hsum_even).mpr hrest_even

private lemma not_isSPerfect_two_pow_mul_prime_pow_even {a p r : ℕ}
    (ha : 1 ≤ a) (hp : p.Prime) (po : Odd p) (hr : Even r) :
    ¬ IsSPerfect (2 ^ a * p ^ r) := by
  intro hsp
  have hev := even_odd_part_sSum_of_even_isSPerfect ha (po.pow) hsp
  have hall : ∀ u ∈ (p ^ r).divisors, inS u = true := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hu)
    exact inS_of_le (pow_pos hp.pos j) (sigma_prime_pow_lt_two_mul hp j).le
  have hrewrite : (∑ u ∈ (p ^ r).divisors, if inS u then u else 0) =
      ∑ u ∈ (p ^ r).divisors, u := by
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [hall u hu]
    simp
  rw [hrewrite, ← sigma_one_apply, sigma_one_apply_prime_pow hp] at hev
  have hmod : (∑ i ∈ Finset.range (r + 1), p ^ i) % 2 = 1 := by
    have hp_mod : p % 2 = 1 := Nat.odd_iff.mp po
    have hpow_mod : ∀ i : ℕ, (p ^ i) % 2 = 1 := fun i => by
      simp [Nat.pow_mod, hp_mod]
    rw [Finset.sum_nat_mod]
    have hcongr : (∑ i ∈ Finset.range (r + 1), p ^ i % 2) =
        ∑ _i ∈ Finset.range (r + 1), 1 :=
      Finset.sum_congr rfl (fun i _ => hpow_mod i)
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    obtain ⟨m, rfl⟩ := hr
    omega
  obtain ⟨t, ht⟩ := hev
  omega

private lemma isZumkeller_156 : IsZumkeller 156 := by
  refine ⟨by decide, {1, 39, 156}, by decide, by decide⟩

private lemma sigma_126 : sigma 1 126 = 312 := by
  rw [sigma_one_apply]
  decide

private lemma even_two_primeFactors_form {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    (hcard : k.primeFactors.card = 2) :
    ∃ a p r : ℕ, 1 ≤ a ∧ p.Prime ∧ Odd p ∧ 1 ≤ r ∧ k = 2 ^ a * p ^ r := by
  have h2_mem : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hk_even, hk_pos.ne'⟩
  have herase_card : (k.primeFactors.erase 2).card = 1 := by
    rw [Finset.card_erase_of_mem h2_mem, hcard]
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp herase_card
  have hp_mem : p ∈ k.primeFactors := by
    have : p ∈ k.primeFactors.erase 2 := by rw [hp_eq]; exact Finset.mem_singleton_self p
    exact Finset.mem_of_mem_erase this
  have hp_ne2 : p ≠ 2 := by
    have : p ∈ k.primeFactors.erase 2 := by rw [hp_eq]; exact Finset.mem_singleton_self p
    exact (Finset.mem_erase.mp this).1
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have po : Odd p := hp.eq_two_or_odd.resolve_left hp_ne2 |> Nat.odd_iff.mpr
  have hpf_eq : k.primeFactors = {2, p} := by
    rw [← Finset.insert_erase h2_mem, hp_eq]
  have ha : 1 ≤ k.factorization 2 := by
    have : 2 ∈ k.factorization.support := by simpa [Nat.support_factorization] using h2_mem
    exact Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp this |> Nat.pos_of_ne_zero)
  have hr : 1 ≤ k.factorization p := by
    have : p ∈ k.factorization.support := by simpa [Nat.support_factorization] using hp_mem
    exact Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp this |> Nat.pos_of_ne_zero)
  refine ⟨k.factorization 2, p, k.factorization p, ha, hp, po, hr, ?_⟩
  have hsupp : k.factorization.support = {2, p} := by
    simpa [Nat.support_factorization] using hpf_eq
  calc
    k = k.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hk_pos.ne').symm
    _ = ∏ q ∈ k.factorization.support, q ^ k.factorization q := rfl
    _ = 2 ^ k.factorization 2 * p ^ k.factorization p := by rw [hsupp, Finset.prod_pair hp_ne2.symm]

/-- Odd S-perfect numbers with at least two distinct prime factors satisfy the conclusion. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 2 ≤ k.primeFactors.card → IsSPerfect k →
    (¬∃ b u : ℕ, b.Perfect ∧ 0 < u ∧ b.Coprime u ∧ (sigma 1 k) / 2 = b * u) →
    IsZumkeller ((sigma 1 k) / 2)

/-- Even S-perfect numbers of the form `2^a * p^r` with odd `r ≥ 3` satisfy the conclusion. -/
def H2 : Prop :=
  ∀ a p r : ℕ, 1 ≤ a → p.Prime → Odd p → 3 ≤ r → Odd r → IsSPerfect (2 ^ a * p ^ r) →
    (¬∃ b u : ℕ, b.Perfect ∧ 0 < u ∧ b.Coprime u ∧ (sigma 1 (2 ^ a * p ^ r)) / 2 = b * u) →
    IsZumkeller ((sigma 1 (2 ^ a * p ^ r)) / 2)

/-- Even S-perfect numbers `k ≠ 126` with at least three distinct prime factors satisfy the conclusion. -/
def H3 : Prop :=
  ∀ k : ℕ, Even k → 3 ≤ k.primeFactors.card → k ≠ 126 → IsSPerfect k →
    (¬∃ b u : ℕ, b.Perfect ∧ 0 < u ∧ b.Coprime u ∧ (sigma 1 k) / 2 = b * u) →
    IsZumkeller ((sigma 1 k) / 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a118372_R1.H2 := by
  intro hodd htwo hthree k hsp hnot1 hnotunit
  have hpf := two_le_primeFactors_card_of_isSPerfect hsp
  rcases Nat.even_or_odd k with hev | hod
  · by_cases hcard2 : k.primeFactors.card = 2
    · obtain ⟨a, p, r, ha, hp, po, hr, rfl⟩ := even_two_primeFactors_form hsp.1 hev hcard2
      rcases Nat.even_or_odd r with hrev | hrod
      · exact absurd hsp (not_isSPerfect_two_pow_mul_prime_pow_even ha hp po hrev)
      · have hr1 : r ≠ 1 := by
          intro h
          subst h
          exact hnot1 ⟨a, p, hp, po, by simp⟩
        have hr3 : 3 ≤ r := by
          obtain ⟨m, rfl⟩ := hrod
          omega
        exact htwo a p r ha hp po hr3 hrod hsp hnotunit
    · have hcard3 : 3 ≤ k.primeFactors.card := by omega
      by_cases hk126 : k = 126
      · subst hk126
        rw [sigma_126]
        exact isZumkeller_156
      · exact hthree k hev hcard3 hk126 hsp hnotunit
  · exact hodd k hod hpf hsp hnotunit

end OMA.R_oeis_a118372_R1_H2_R1
