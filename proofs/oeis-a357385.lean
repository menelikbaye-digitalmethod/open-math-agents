import OMAStatements.S_oeis_a357385

namespace Loop5.A357385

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

end Loop5.A357385

namespace Loop5.A357385

private theorem large_factors_card_le_one (n : ℕ) :
    ((n + 1).primeFactors.filter (fun p => n < p ^ 2)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpn, hpbig⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqn, hqbig⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpP, hpd, _⟩ := Nat.mem_primeFactors.mp hpn
  obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hqn
  by_contra hne
  have hmul := Nat.le_of_dvd (show 0 < n + 1 by omega)
    (((Nat.coprime_primes hpP hqP).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd)
  obtain hlt | hlt := lt_or_gt_of_ne hne
  · have hv := Nat.mul_lt_mul_of_pos_left hlt hpP.pos
    rw [← pow_two] at hv
    omega
  · have hv := Nat.mul_lt_mul_of_pos_right hlt hqP.pos
    rw [← pow_two] at hv
    omega

private theorem unchanged_primes (n : ℕ) :
    (n + 1).factorial.primeFactors \ (n + 1).primeFactors =
      n.factorial.primeFactors \ (n + 1).primeFactors := by
  ext p
  simp only [Finset.mem_sdiff, mem_factorial_primes]
  constructor
  · rintro ⟨⟨hp, hpn⟩, hpc⟩
    refine ⟨⟨hp, ?_⟩, hpc⟩
    by_contra! h
    have he : p = n + 1 := by omega
    exact hpc (Nat.mem_primeFactors.mpr ⟨hp, he ▸ dvd_rfl, by omega⟩)
  · rintro ⟨⟨hp, hpn⟩, hpc⟩
    exact ⟨⟨hp, by omega⟩, hpc⟩

private theorem image_card_between (F changed small : Finset ℕ) (value : ℕ → ℕ)
    (hsmall : small ⊆ changed) (hlarge : (changed \ small).card ≤ 1) :
    ((F \ changed).image value).card ≤ ((F \ small).image value).card ∧
      ((F \ small).image value).card ≤ ((F \ changed).image value).card + 1 := by
  have he : F \ small = (F \ changed) ∪ (F ∩ (changed \ small)) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    have hs : p ∈ small → p ∈ changed := fun hp => hsmall hp
    tauto
  rw [he, Finset.image_union]
  refine ⟨Finset.card_le_card Finset.subset_union_left, (Finset.card_union_le _ _).trans ?_⟩
  apply Nat.add_le_add_left
  calc
    _ ≤ (F ∩ (changed \ small)).card := Finset.card_image_le
    _ ≤ (changed \ small).card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ 1 := hlarge

theorem successive_le (n : ℕ) :
    exponentCount n ≤ exponentCount (n + 1) + 1 ∧
      exponentCount (n + 1) ≤ exponentCount n + 1 := by
  let changed := (n + 1).primeFactors
  let small := changed.filter (fun p => p ^ 2 ≤ n)
  have hsmall : small ⊆ changed := Finset.filter_subset _ _
  have hlarge : (changed \ small).card ≤ 1 := by
    have he : changed \ small = changed.filter (fun p => n < p ^ 2) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpc, hps⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_filter.mpr ⟨hpc, Nat.lt_of_not_ge fun h =>
          hps (Finset.mem_filter.mpr ⟨hpc, h⟩)⟩
      · intro hp
        obtain ⟨hpc, hbig⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sdiff.mpr ⟨hpc, fun h => (not_le_of_gt hbig) (Finset.mem_filter.mp h).2⟩
    rw [he]
    exact large_factors_card_le_one n
  have hs : ∀ p ∈ small, p.Prime ∧ p ^ 2 ≤ n := by
    intro p hp
    obtain ⟨hp', hsq⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp', hsq⟩
  have hb₀ := image_card_between n.factorial.primeFactors changed small
    (fun p => n.factorial.factorization p) hsmall hlarge
  have hb₁ := image_card_between (n + 1).factorial.primeFactors changed small
    (fun p => (n + 1).factorial.factorization p) hsmall hlarge
  have hsame : (((n + 1).factorial.primeFactors \ changed).image
      (fun p => (n + 1).factorial.factorization p)) =
      ((n.factorial.primeFactors \ changed).image (fun p => n.factorial.factorization p)) := by
    rw [show (n + 1).factorial.primeFactors \ changed = n.factorial.primeFactors \ changed from
      unchanged_primes n]
    apply Finset.image_congr
    intro p hp
    apply valuation_unchanged
    intro hd
    obtain ⟨hpF, hpC⟩ := Finset.mem_sdiff.mp hp
    exact hpC (Nat.mem_primeFactors.mpr ⟨(mem_factorial_primes.mp hpF).1, hd, by omega⟩)
  rw [hsame] at hb₁
  rw [count_remove_small (n := n + 1) small
      (fun p hp => ⟨(hs p hp).1, (hs p hp).2.trans (by omega)⟩),
    count_remove_small (n := n) small hs]
  omega


end Loop5.A357385

theorem OMA.solution : type_of% @OMA.S_oeis_a357385.main := by
  intro n
  have bounds := Loop5.A357385.successive_le n
  change (Loop5.A357385.exponentCount (n + 1) : ℤ) - Loop5.A357385.exponentCount n ∈
    ({-1, 0, 1} : Finset ℤ)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
