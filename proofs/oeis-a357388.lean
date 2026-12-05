import OMAStatements.S_oeis_a357388

namespace Loop5.A357388

private theorem div_lt_div_of_sq_le {n p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hsq : p ^ 2 ≤ n) : n / q < n / p := by
  let m := n / q
  change m < n / p
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le hp).mpr
  by_cases hmp : m < p
  · calc
      (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
      _ ≤ n := by simpa [pow_two] using hsq
  · calc
      (m + 1) * p = m * p + p := by ring
      _ ≤ m * p + m := Nat.add_le_add_left (by omega) _
      _ = m * (p + 1) := by ring
      _ ≤ m * q := Nat.mul_le_mul_left m hpq
      _ ≤ n := Nat.div_mul_le_self n q

/-- A prime at most the square root of `n` has strictly larger factorial valuation
than any larger prime. -/
theorem valuation_lt_of_sq_le {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hsq : p ^ 2 ≤ n) : n.factorial.factorization q < n.factorial.factorization p := by
  let b := n + 2
  have hbp : Nat.log p n < b := (Nat.log_le_self p n).trans_lt (by dsimp [b]; omega)
  have hbq : Nat.log q n < b := (Nat.log_le_self q n).trans_lt (by dsimp [b]; omega)
  rw [Nat.factorization_factorial hp hbp, Nat.factorization_factorial hq hbq]
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.div_le_div_left (Nat.pow_le_pow_left hpq.le i) (pow_pos hp.pos i)
  · refine ⟨1, Finset.mem_Ico.mpr ⟨by decide, by dsimp [b]; omega⟩, ?_⟩
    simpa using div_lt_div_of_sq_le hp.pos hpq hsq

/-- Prime exponents above the square-root threshold are the first term of Legendre's sum. -/
theorem valuation_eq_div_of_lt_sq {n p : ℕ} (hp : p.Prime) (hsq : n < p ^ 2) :
    n.factorial.factorization p = n / p := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.factorization_factorial hp (n := n) (b := 2) (Nat.log_lt_of_lt_pow hn hsq)]
  rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide]
  simp

def exponentCount (n : ℕ) : ℕ :=
  (n.factorial.primeFactors.image (fun p => n.factorial.factorization p)).card

private theorem mem_factorial_primes {n p : ℕ} :
    p ∈ n.factorial.primeFactors ↔ p.Prime ∧ p ≤ n := by
  rw [Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, (Nat.Prime.dvd_factorial hp).mp hd⟩,
    fun ⟨hp, hpn⟩ => ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hpn, Nat.factorial_ne_zero n⟩⟩

private theorem isolated_valuation {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsq : p ^ 2 ≤ n) (he : n.factorial.factorization p = n.factorial.factorization q) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hlt
  · exact False.elim ((ne_of_gt (valuation_lt_of_sq_le hp hq hlt hsq)) he)
  · exact heq
  · have hsq' := (Nat.pow_le_pow_left hlt.le 2).trans hsq
    exact False.elim ((ne_of_lt (valuation_lt_of_sq_le hq hp hlt hsq')) he)

private theorem count_remove_small {n : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ 2 ≤ n) :
    exponentCount n = s.card + ((n.factorial.primeFactors \ s).image
      (fun p => n.factorial.factorization p)).card := by
  let f := fun p => n.factorial.factorization p
  have hsP : s ⊆ n.factorial.primeFactors := by
    intro p hp
    obtain ⟨hp', hpn⟩ := hs p hp
    exact mem_factorial_primes.mpr ⟨hp', (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) p).trans hpn⟩
  have hinj : Set.InjOn f s := by
    intro p hp q hq he
    exact isolated_valuation (hs p hp).1 (hs q hq).1 (hs p hp).2 he
  have hdisj : Disjoint (s.image f) ((n.factorial.primeFactors \ s).image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hj'
    obtain ⟨hqP, hqs⟩ := Finset.mem_sdiff.mp hq
    exact hqs ((isolated_valuation (hs p hp).1 (mem_factorial_primes.mp hqP).1 (hs p hp).2 he.symm) ▸ hp)
  unfold exponentCount
  change (n.factorial.primeFactors.image f).card = s.card + _
  have he : s ∪ (n.factorial.primeFactors \ s) = n.factorial.primeFactors := Finset.union_sdiff_of_subset hsP
  nth_rewrite 1 [← he]
  rw [Finset.image_union, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]

private theorem valuation_unchanged {n p : ℕ} (h : ¬ p ∣ n + 1) :
    (n + 1).factorial.factorization p = n.factorial.factorization p := by
  rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero n),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h, zero_add]

/-- An increase can only occur when the new exponent of a large prime has no unchanged copy. -/
theorem nonincrease_of_copies {n : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ 2 ≤ n)
    (hc : ∀ p ∈ (n + 1).primeFactors, p ∉ s →
      ∃ q ∈ n.factorial.primeFactors \ s,
        n.factorial.factorization q = (n + 1).factorial.factorization p) :
    exponentCount (n + 1) ≤ exponentCount n := by
  rw [count_remove_small s (fun p hp => ⟨(hs p hp).1, (hs p hp).2.trans (by omega)⟩),
    count_remove_small s hs]
  refine Nat.add_le_add_left (Finset.card_le_card ?_) _
  intro i hi
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hpF, hps⟩ := Finset.mem_sdiff.mp hp
  have hp' := (mem_factorial_primes.mp hpF).1
  by_cases hpd : p ∣ n + 1
  · obtain ⟨q, hq, hv⟩ := hc p (Nat.mem_primeFactors.mpr ⟨hp', hpd, by omega⟩) hps
    exact Finset.mem_image.mpr ⟨q, hq, hv⟩
  · have hpn := (mem_factorial_primes.mp hpF).2
    have hpN : p ≤ n := by
      by_contra! hn
      obtain rfl : p = n + 1 := by omega
      exact hpd dvd_rfl
    exact Finset.mem_image.mpr ⟨p,
      Finset.mem_sdiff.mpr ⟨mem_factorial_primes.mpr ⟨hp', hpN⟩, hps⟩,
      (valuation_unchanged hpd).symm⟩

theorem exists_large_factor_of_increase {n : ℕ} (h : exponentCount n < exponentCount (n + 1)) :
    ∃ p ∈ (n + 1).primeFactors, n < p ^ 2 := by
  by_contra! hnone
  have hs : ∀ p ∈ (n + 1).primeFactors, p.Prime ∧ p ^ 2 ≤ n :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hnone p hp⟩
  exact (not_le_of_gt h) (nonincrease_of_copies hs (fun _ hp hn => (hn hp).elim))

theorem nonincrease_of_neighbor {n p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : n + 1 = p * t) (ht : 0 < t) (hqp : q < p)
    (hpsq : n + 1 < p ^ 2) (hqsq : n < q ^ 2) (hclose : n < (t + 1) * q) :
    exponentCount (n + 1) ≤ exponentCount n := by
  let s := (n + 1).primeFactors.erase p
  have htp : t < p := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    rw [pow_two] at hpsq
    omega
  have hs : ∀ r ∈ s, r.Prime ∧ r ^ 2 ≤ n := by
    intro r hr
    obtain ⟨hne, hrF⟩ := Finset.mem_erase.mp hr
    obtain ⟨hrP, hrd, _⟩ := Nat.mem_primeFactors.mp hrF
    rw [he] at hrd
    have hrt : r ∣ t := (hrP.dvd_mul.mp hrd).resolve_left fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hrP hp).mp h)
    refine ⟨hrP, (Nat.pow_le_pow_left (Nat.le_of_dvd ht hrt) 2).trans ?_⟩
    have hlt := Nat.mul_lt_mul_of_pos_right htp ht
    rw [← he, ← pow_two] at hlt
    omega
  apply nonincrease_of_copies hs
  intro r hr hn
  have hrp : r = p := by
    by_contra hne
    exact hn (Finset.mem_erase.mpr ⟨hne, hr⟩)
  subst r
  have hqle : q ≤ n := by
    have hle : p ≤ p * t := by simpa using Nat.mul_le_mul_left p ht
    omega
  refine ⟨q, Finset.mem_sdiff.mpr ⟨mem_factorial_primes.mpr ⟨hq, hqle⟩, ?_⟩, ?_⟩
  · exact fun h => (not_le_of_gt hqsq) (hs q h).2
  · rw [valuation_eq_div_of_lt_sq hq hqsq, valuation_eq_div_of_lt_sq hp hpsq, he,
      Nat.mul_comm p, Nat.mul_div_cancel _ hp.pos]
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq.pos).mpr hclose)
    · apply (Nat.le_div_iff_mul_le hq.pos).mpr
      have hlt := Nat.mul_lt_mul_of_pos_right hqp ht
      rw [← he, mul_comm q] at hlt
      omega

def gapWidth (H p : ℕ) : ℕ := p ^ 2 / (4 * H)

def gapInterval (H p : ℕ) : Finset ℕ := Finset.Ico (p - gapWidth H p) p

private theorem four_gapWidth_le {H p : ℕ} (hH : 0 < H) (hpH : p ≤ H) :
    4 * gapWidth H p ≤ p := by
  have hd : gapWidth H p * (4 * H) ≤ p ^ 2 := Nat.div_mul_le_self _ _
  have hpp : p ^ 2 ≤ p * H := by simpa [pow_two] using Nat.mul_le_mul_left p hpH
  apply Nat.le_of_mul_le_mul_right (c := H) _ hH
  nlinarith only [hd, hpp]

theorem prime_free_of_increase {H n p : ℕ} (h : exponentCount n < exponentCount (n + 1))
    (hn : n + 1 ≤ H) (hp : p.Prime) (hpd : p ∣ n + 1) (hbig : 16 * H ≤ p ^ 2) :
    ∀ q ∈ gapInterval H p, ¬ q.Prime := by
  intro q hq hqP
  obtain ⟨t, ht_eq⟩ := hpd
  have ht : 0 < t := by
    by_contra! hzero
    have : t = 0 := by omega
    simp [this] at ht_eq
  have hH : 0 < H := by omega
  have hpH : p ≤ H := (Nat.le_of_dvd (by omega) ⟨t, ht_eq⟩).trans hn
  let d := gapWidth H p
  have hd₁ : 4 * d ≤ p := four_gapWidth_le hH hpH
  have hd₂ : d * (4 * H) ≤ p ^ 2 := Nat.div_mul_le_self _ _
  have hpt : p * (t + 1) ≤ 2 * H := by nlinarith only [hn, hpH, ht_eq]
  have hdt : 2 * (d * (t + 1)) ≤ p := by
    have h₁ := Nat.mul_le_mul_right (t + 1) hd₂
    have h₂ := Nat.mul_le_mul_left p hpt
    apply Nat.le_of_mul_le_mul_right (c := 2 * H) _ (by omega)
    nlinarith only [h₁, h₂]
  have hq' : p - d ≤ q ∧ q < p := Finset.mem_Ico.mp hq
  have hpq : p ≤ q + d := by omega
  have hpq₂ : p ≤ 2 * q := by omega
  have hsq := Nat.pow_le_pow_left hpq₂ 2
  have hqbig : n < q ^ 2 := by nlinarith only [hbig, hsq, hn]
  have hdist := Nat.mul_le_mul_left (t + 1) hpq
  have hclose : n < (t + 1) * q := by nlinarith only [hdist, hdt, ht_eq, hp.pos]
  exact (not_le_of_gt h) (nonincrease_of_neighbor hp hqP ht_eq ht hq'.2
    (by omega) hqbig hclose)


end Loop5.A357388

namespace Loop5.A357388

open scoped BigOperators

def multiplesAt (H p : ℕ) : Finset ℕ := (Finset.range H).filter (fun n => p ∣ n + 1)

private theorem multiplesAt_card_le (H p : ℕ) (hp : 0 < p) :
    (multiplesAt H p).card ≤ H / p := by
  have hcard : (Finset.Icc 1 (H / p)).card = H / p := by simp [Nat.card_Icc]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun n => (n + 1) / p)
  · intro n hn
    have ⟨hnH, hpd⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp hnH
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using Nat.le_of_dvd (by omega) hpd),
      Nat.div_le_div_right (by omega)⟩
  · intro n hn m hm he
    change (n + 1) / p = (m + 1) / p at he
    have hn' := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    have hm' := Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
    rw [he] at hn'
    omega

def badPrimes (H B : ℕ) : Finset ℕ :=
  (Finset.Icc B H).filter (fun p => p.Prime ∧ ∀ q ∈ gapInterval H p, ¬ q.Prime)

private theorem badPrimes_bounds {H B p : ℕ} (hp : p ∈ badPrimes H B) :
    B ≤ p ∧ p ≤ H ∧ p.Prime ∧ ∀ q ∈ gapInterval H p, ¬ q.Prime := by
  have h := Finset.mem_filter.mp hp
  exact ⟨(Finset.mem_Icc.mp h.1).1, (Finset.mem_Icc.mp h.1).2, h.2.1, h.2.2⟩

private theorem gap_disjoint {H B : ℕ} :
    (↑(badPrimes H B) : Set ℕ).PairwiseDisjoint (gapInterval H) := by
  intro p hp q hq hne
  have h₁ := badPrimes_bounds hp
  have h₂ := badPrimes_bounds hq
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  obtain hlt | hlt := lt_or_gt_of_ne hne
  · have hj₁ := Finset.mem_Ico.mp hj
    have hj₂ := Finset.mem_Ico.mp hj'
    exact h₂.2.2.2 p (Finset.mem_Ico.mpr ⟨hj₂.1.trans hj₁.2.le, hlt⟩) h₁.2.2.1
  · have hj₁ := Finset.mem_Ico.mp hj
    have hj₂ := Finset.mem_Ico.mp hj'
    exact h₁.2.2.2 q (Finset.mem_Ico.mpr ⟨hj₁.1.trans hj₂.2.le, hlt⟩) h₂.2.2.1

private noncomputable def gapWeight (j : ℕ) : ℝ := 1 / (j : ℝ) - 1 / ((j : ℝ) + 1)

private theorem gapWeight_eq {j : ℕ} (hj : 0 < j) :
    gapWeight j = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
  have h' : (0 : ℝ) < j := by exact_mod_cast hj
  unfold gapWeight
  field_simp
  ring

private theorem gapWeight_nonneg {j : ℕ} (hj : 0 < j) : 0 ≤ gapWeight j := by
  rw [gapWeight_eq hj]
  positivity

private theorem gapWeight_lower {j p : ℕ} (hj : 0 < j) (hjp : j < p) :
    1 / (p : ℝ) ^ 2 ≤ gapWeight j := by
  have h' : (j : ℝ) + 1 ≤ p := by exact_mod_cast hjp
  rw [gapWeight_eq hj]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  exact mul_le_mul (by linarith) h' (by positivity) (by positivity)

private theorem gapWidth_lower {H p : ℕ} (hH : 0 < H) (hbig : 16 * H ≤ p ^ 2) :
    p ^ 2 ≤ 8 * H * gapWidth H p := by
  have h₁ := Nat.mod_add_div (p ^ 2) (4 * H)
  have h₂ := Nat.mod_lt (p ^ 2) (show 0 < 4 * H by omega)
  change p ^ 2 % (4 * H) + 4 * H * gapWidth H p = p ^ 2 at h₁
  rw [show 8 * H * gapWidth H p = 2 * (4 * H * gapWidth H p) by ring]
  omega

private theorem gap_member_bounds {H B p j : ℕ} (hH : 0 < H) (hp : p ∈ badPrimes H B)
    (hj : j ∈ gapInterval H p) : B / 2 ≤ j ∧ j < H := by
  obtain ⟨hBp, hpH, _, _⟩ := badPrimes_bounds hp
  have h₁ := four_gapWidth_le hH hpH
  have h₂ : p - gapWidth H p ≤ j ∧ j < p := Finset.mem_Ico.mp hj
  omega

private theorem sum_gapWeight {L H : ℕ} (hLH : L ≤ H) :
    (∑ j ∈ Finset.Ico L H, gapWeight j) = 1 / (L : ℝ) - 1 / (H : ℝ) := by
  induction H, hLH using Nat.le_induction with
  | base => simp
  | succ H hLH ih =>
    rw [Finset.sum_Ico_succ_top hLH, ih, gapWeight, Nat.cast_succ]
    ring

private theorem badPrimes_sum_weight {H B : ℕ} (hB : 2 ≤ B) (hBH : B ≤ H) :
    (∑ p ∈ badPrimes H B, ∑ j ∈ gapInterval H p, gapWeight j) ≤ 1 / ((B / 2 : ℕ) : ℝ) := by
  have hH : 0 < H := by omega
  have hLB : 0 < B / 2 := by omega
  rw [← Finset.sum_biUnion gap_disjoint]
  calc
    _ ≤ ∑ j ∈ Finset.Ico (B / 2) H, gapWeight j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_Ico.mpr (gap_member_bounds hH hp hjp)
      · intro j hj _
        exact gapWeight_nonneg (hLB.trans_le (Finset.mem_Ico.mp hj).1)
    _ = 1 / ((B / 2 : ℕ) : ℝ) - 1 / (H : ℝ) := sum_gapWeight (by omega)
    _ ≤ _ := sub_le_self _ (by positivity)

private theorem multiplesAt_le_gap_weight {H B p : ℕ} (hB : 2 ≤ B)
    (hp : p ∈ badPrimes H B) (hbig : 16 * H ≤ p ^ 2) :
    ((multiplesAt H p).card : ℝ) ≤
      (8 * (H : ℝ) ^ 2 / B) * ∑ j ∈ gapInterval H p, gapWeight j := by
  obtain ⟨hBp, hpH, hpP, _⟩ := badPrimes_bounds hp
  have hH : 0 < H := hpP.pos.trans_le hpH
  have hB' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  have hgap : (p : ℝ) ^ 2 ≤ 8 * H * gapWidth H p := by
    exact_mod_cast (gapWidth_lower hH hbig)
  have hcard : (gapInterval H p).card = gapWidth H p := by
    have h := four_gapWidth_le hH hpH
    change (Finset.Ico (p - gapWidth H p) p).card = _
    rw [Nat.card_Ico]
    omega
  have hW : (gapWidth H p : ℝ) * (1 / (p : ℝ) ^ 2) ≤
      ∑ j ∈ gapInterval H p, gapWeight j := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨h₁, _⟩ := gap_member_bounds hH hp hj
    exact gapWeight_lower (by omega) (Finset.mem_Ico.mp hj).2
  have hmp : ((multiplesAt H p).card : ℝ) ≤ (H : ℝ) / p := by
    apply (le_div_iff₀ hp').mpr
    exact_mod_cast (Nat.mul_le_mul_right p (multiplesAt_card_le H p hpP.pos)).trans
      (Nat.div_mul_le_self H p)
  have h01 : 1 ≤ (8 * (H : ℝ) * gapWidth H p) / (p : ℝ) ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr (by simpa using hgap)
  calc
    _ ≤ (H : ℝ) / p := hmp
    _ ≤ ((H : ℝ) / B) * 1 := by
      rw [mul_one]
      exact div_le_div_of_nonneg_left (by positivity) hB' (by exact_mod_cast hBp)
    _ ≤ ((H : ℝ) / B) * ((8 * (H : ℝ) * gapWidth H p) / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h01 (by positivity)
    _ = (8 * (H : ℝ) ^ 2 / B) * ((gapWidth H p : ℝ) * (1 / (p : ℝ) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)

theorem large_case {H B : ℕ} (hB : 2 ≤ B) (hBH : B ≤ H) (hsize : 16 * H ≤ B ^ 2) :
    (((badPrimes H B).biUnion (multiplesAt H)).card : ℝ) ≤
      (8 * (H : ℝ) ^ 2 / B) * (1 / ((B / 2 : ℕ) : ℝ)) := by
  calc
    _ ≤ ∑ p ∈ badPrimes H B, ((multiplesAt H p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ badPrimes H B,
        (8 * (H : ℝ) ^ 2 / B) * ∑ j ∈ gapInterval H p, gapWeight j := by
      apply Finset.sum_le_sum
      intro p hp
      exact multiplesAt_le_gap_weight hB hp (hsize.trans (Nat.pow_le_pow_left (badPrimes_bounds hp).1 2))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (badPrimes_sum_weight hB hBH) (by positivity)

end Loop5.A357388

namespace Loop5.A357388

open Filter
open scoped BigOperators Topology

def increases (H : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun n => 1 ≤ n ∧ exponentCount n < exponentCount (n + 1))

def mediumPrimes (r B : ℕ) : Finset ℕ := B.primesLE.filter (fun p => r ≤ p)

private theorem medium_case {H r B : ℕ} (hr : 0 < r) (hHr : H ≤ B * r) :
    ((mediumPrimes r B).biUnion (multiplesAt H)).card ≤ B * B.primeCounting := by
  calc
    _ ≤ ∑ p ∈ mediumPrimes r B, (multiplesAt H p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ mediumPrimes r B, B := by
      apply Finset.sum_le_sum
      intro p hp
      have hrp : r ≤ p := (Finset.mem_filter.mp hp).2
      have hp' := hr.trans_le hrp
      refine (multiplesAt_card_le H p hp').trans ?_
      apply (Nat.div_le_iff_le_mul hp').mpr
      have h₁ := Nat.mul_le_mul_left B hrp
      omega
    _ = (mediumPrimes r B).card * B := by simp
    _ ≤ B * B.primeCounting := by
      rw [Nat.mul_comm B]
      apply Nat.mul_le_mul_right
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_filter_le _ _

private theorem increases_cover {H r B : ℕ} (hsize : 16 * H ≤ B ^ 2) :
    increases H ⊆ (Finset.range (r ^ 2) ∪ (mediumPrimes r B).biUnion (multiplesAt H)) ∪
      (badPrimes H B).biUnion (multiplesAt H) := by
  intro n hn
  have ⟨hnH, _, hinc⟩ := Finset.mem_filter.mp hn
  have hnH' : n + 1 ≤ H := Finset.mem_range.mp hnH
  by_cases hsmall : n < r ^ 2
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hsmall))
  obtain ⟨p, hp, hpsq⟩ := exists_large_factor_of_increase hinc
  obtain ⟨hpP, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpH := (Nat.le_of_dvd (by omega) hpd).trans hnH'
  have hmul : n ∈ multiplesAt H p := Finset.mem_filter.mpr ⟨hnH, hpd⟩
  by_cases hBp : B ≤ p
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hBp, hpH⟩,
      hpP, prime_free_of_increase hinc hnH' hpP hpd (hsize.trans (Nat.pow_le_pow_left hBp 2))⟩, hmul⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, ?_⟩, hmul⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega, hpP⟩
    · by_contra! hpr
      exact (not_le_of_gt hpsq) ((Nat.pow_le_pow_left hpr.le 2).trans (by omega))

theorem increases_count_le {H r B : ℕ} (hr : 0 < r) (hB : 2 ≤ B) (hBH : B ≤ H)
    (hHr : H ≤ B * r) (hsize : 16 * H ≤ B ^ 2) :
    ((increases H).card : ℝ) ≤ (r : ℝ) ^ 2 + B * (B.primeCounting : ℝ) +
      (8 * (H : ℝ) ^ 2 / B) * (1 / ((B / 2 : ℕ) : ℝ)) := by
  let E := Finset.range (r ^ 2)
  let M := (mediumPrimes r B).biUnion (multiplesAt H)
  let L := (badPrimes H B).biUnion (multiplesAt H)
  have hc : (increases H).card ≤ E.card + M.card + L.card := by
    exact (Finset.card_le_card (increases_cover hsize)).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc' : ((increases H).card : ℝ) ≤ (r : ℝ) ^ 2 + M.card + L.card := by
    exact_mod_cast (by simpa [E] using hc)
  have hm' : (M.card : ℝ) ≤ (B : ℝ) * (B.primeCounting : ℝ) := by
    exact_mod_cast (medium_case hr hHr)
  have hl' : (L.card : ℝ) ≤ (8 * (H : ℝ) ^ 2 / B) * (1 / ((B / 2 : ℕ) : ℝ)) :=
    large_case hB hBH hsize
  linarith only [hc', hm', hl']

private theorem primeCounting_small : ∀ᶠ x : ℝ in atTop,
    (⌊x⌋₊.primeCounting : ℝ) ≤ x / 1000000 := by
  let C := Real.log 4 + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (Real.exp (1000000 * C))] with x hx₁ hx₂
  have hx : 0 < x := (Real.exp_pos _).trans_le hx₂
  have hlog := (Real.le_log_iff_exp_le hx).mpr hx₂
  have hlog' : 0 < Real.log x := (by positivity : 0 < 1000000 * C).trans_le hlog
  refine hx₁.trans ?_
  change C * x / Real.log x ≤ x / 1000000
  apply (div_le_div_iff₀ hlog' (by norm_num)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hlog hx.le]

private theorem square_bound {r : ℕ} (hr : 1 ≤ r)
    (hπ : ((10000 * r : ℕ).primeCounting : ℝ) ≤ (10000 * r : ℕ) / (1000000 : ℝ)) :
    ((increases (10000 * r ^ 2)).card : ℝ) ≤ 0.0117 * (10000 * r ^ 2 : ℕ) := by
  let H := 10000 * r ^ 2
  let B := 10000 * r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr₂ : r ≤ r ^ 2 := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) r
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hBH : B ≤ H := Nat.mul_le_mul_left 10000 hr₂
  have hH : H = B * r := by dsimp [H, B]; ring
  have hsize : 16 * H ≤ B ^ 2 := by dsimp [H, B]; nlinarith only [Nat.zero_le (r ^ 2)]
  have hcount := increases_count_le (H := H) (r := r) (B := B) hr hB hBH hH.le hsize
  have hhalf : B / 2 = 5000 * r := by dsimp [B]; omega
  have hBc : (B : ℝ) = 10000 * (r : ℝ) := by simp [B]
  have hHc : (H : ℝ) = 10000 * (r : ℝ) ^ 2 := by push_cast [H]; rfl
  have hm : (B : ℝ) * B.primeCounting ≤ 100 * (r : ℝ) ^ 2 := by
    calc
      _ ≤ (B : ℝ) * ((B : ℝ) / 1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _ = _ := by rw [hBc]; ring
  have hl : (8 * (H : ℝ) ^ 2 / B) * (1 / ((B / 2 : ℕ) : ℝ)) = 16 * (r : ℝ) ^ 2 := by
    rw [hHc, hBc, hhalf]
    push_cast
    field_simp
    ring
  change ((increases H).card : ℝ) ≤ 0.0117 * (H : ℝ)
  rw [hl] at hcount
  rw [hHc]
  nlinarith only [hcount, hm]

end Loop5.A357388

namespace OMA.ProofA357388

open Filter Loop5.A357388 S_oeis_a357388
open scoped Topology

private theorem ratio_eq (H : ℕ) (hH : 0 < H) :
    ratio S (H - 1) = ((increases H).card : ℝ) / (H - 1 : ℕ) := by
  have he : {k | k ∈ S ∧ k ≤ H - 1} = (↑(increases H) : Set ℕ) := by
    ext k
    change ((1 ≤ k ∧ exponentCount k < exponentCount (k + 1)) ∧ k ≤ H - 1) ↔
      k ∈ increases H
    constructor
    · rintro ⟨hk, hkH⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
    · intro hk
      obtain ⟨hkRange, hkS⟩ := Finset.mem_filter.mp hk
      have hkH := Finset.mem_range.mp hkRange
      exact ⟨hkS, by omega⟩
  rw [ratio, he, Set.ncard_coe_finset]

theorem noDensity :
    ¬ (∃ d : ℝ, 0.028 ≤ d ∧ d < 0.029 ∧
      Tendsto (ratio S) atTop (nhds d) ∧ Tendsto (ratio T) atTop (nhds d)) := by
  rintro ⟨d, hd, _, hlim, _⟩
  let N : ℕ → ℕ := fun r => 10000 * r ^ 2 - 1
  let B : ℕ → ℕ := fun r => 10000 * r
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [eventually_ge_atTop (K + 1)] with r hr
    have hr₂ := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) r
    dsimp [N]
    omega
  have hB : Tendsto B atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [eventually_ge_atTop K] with r hr
    dsimp [B]
    omega
  have hBR : Tendsto (fun r => (B r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hB
  have hbound : ∀ᶠ r in atTop, ratio S (N r) ≤ (0.024 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hBR.eventually primeCounting_small] with r hr hπ
    have hπ' : ((B r).primeCounting : ℝ) ≤ (B r : ℝ) / 1000000 := by
      simpa only [Nat.floor_natCast] using hπ
    have hcount := square_bound hr hπ'
    have hH₂ : 2 ≤ 10000 * r ^ 2 := by
      have hr₂ := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) r
      omega
    have hH : 0 < 10000 * r ^ 2 := by omega
    have hNpos : 0 < N r := by dsimp [N]; omega
    have hNpos' : 0 < (N r : ℝ) := by exact_mod_cast hNpos
    have hcomp : ((10000 * r ^ 2 : ℕ) : ℝ) ≤ 2 * (N r : ℝ) := by
      exact_mod_cast (show 10000 * r ^ 2 ≤ 2 * N r by dsimp [N]; omega)
    change ratio S (10000 * r ^ 2 - 1) ≤ _
    rw [ratio_eq _ hH]
    apply (div_le_iff₀ hNpos').mpr
    change ((increases (10000 * r ^ 2)).card : ℝ) ≤ 0.024 * (N r : ℝ)
    linarith only [hcount, hcomp, hNpos']
  have hd' : d ≤ (0.024 : ℝ) := le_of_tendsto (hlim.comp hN) hbound
  linarith only [hd, hd']


end OMA.ProofA357388

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357388.main) :=
  OMA.ProofA357388.noDensity
