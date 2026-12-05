import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18

/-! For each odd prime r, at most v_r(c)+1 support primes p can satisfy
r ∣ 1+p. A fixed finite sieve therefore covers a bounded number of shifts.
It suffices to bound the Mersenne primes and the non-Mersenne primes missed
by the sieve, which may depend on the odd core. -/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2

/-- Bound the number of Mersenne primes in a single support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun p => (1+p).primeFactors.erase 2 = ∅)).card ≤ M

/-- A finite set of odd sieving primes can miss only boundedly many non-Mersenne shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ (D : Finset ℕ) (N : ℕ), (∀ r ∈ D, r.Prime ∧ r ≠ 2) ∧
      ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun p => (1+p).primeFactors.erase 2 ≠ ∅ ∧ ∀ r ∈ D, ¬ r ∣ 1+p)).card ≤ N

-- The fixed-length argument and normalization below follow the repository's
-- reduction R2.H2.R1.H3.R2. Dickson's lemma compares the denominator tuples.
/-- Along a strictly increasing sequence, only finitely many terms can be
products of k reciprocal shifts. Dickson's lemma applies to the k denominators. -/
lemma finite_fixed_length_ratios (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ j, 0 < v j) ∧
      f a = ∏ j, (1 + 1 / (v j : ℚ))}.Finite := by
  classical
  by_contra hi
  obtain ⟨g, hg, h⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨a, ha, hNa⟩ := (Set.Infinite.exists_gt hi N)
    exact ⟨a, hNa, ha⟩)
  choose v hv heq using h
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    refine Finset.prod_le_prod (fun t _ => by positivity) fun t _ => ?_
    have hpos : 0 < (v i t : ℚ) := by exact_mod_cast hv i t
    have hden : (v i t : ℚ) ≤ (v j t : ℚ) := by exact_mod_cast hle t
    exact add_le_add_right (one_div_le_one_div_of_le hpos hden) _
  exact (hf (hg hij)).not_ge (by simpa only [heq] using hprod)

/-- A fixed upper bound on the number of positive terms suffices.
The values of individual denominators may grow without bound. -/
lemma finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (1 + 1 / (p : ℚ))}.Finite := by
  classical
  apply (Set.finite_iUnion (fun k : Fin (B+1) => finite_fixed_length_ratios k.val hf)).subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let k : Fin (B+1) := ⟨S.card, by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k, S.orderEmbOfFin rfl, fun j => hpos _ (S.orderEmbOfFin_mem rfl j), ?_⟩
  rw [heq]
  conv_lhs => rw [← S.map_orderEmbOfFin_univ (k := S.card) rfl, Finset.prod_map]
  rfl

/-- The balance in a fixed core makes the required ratio strictly increasing with a. -/
lemma strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
    StrictMono (fun a : ℕ => (2*(c:ℚ)/(K:ℚ)) * (2:ℚ)^a / (2^a+1)) := by
  intro i j hij
  have hpow : (2:ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2*(c:ℚ)/(K:ℚ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hpow hcoef]

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- Translate the balanced product into the increasing rational ratio. -/
lemma ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
    (hK : 0 < K) (pos : ∀ p ∈ S, 0 < p)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (2*(c:ℚ)/(K:ℚ))*(2:ℚ)^a/(2^a+1) = ∏ p ∈ S, (1+1/(p:ℚ)) := by
  have hcast : ((2:ℚ)^a+1)*K*(∏ p ∈ S, (1+(p:ℚ))) =
      2*(2^a*(c:ℚ))*(∏ p ∈ S, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) bal
  have hden : (∏ p ∈ S, (p:ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (pos p hp).ne')
  have hpterm (p : ℕ) (hp : p ∈ S) : 1+1/(p:ℚ) = (1+p)/(p:ℚ) := by
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
    ring
  rw [Finset.prod_congr rfl hpterm, Finset.prod_div_distrib]
  have hnK : (K:ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hseed : (2:ℚ)^a+1 ≠ 0 := by positivity
  field_simp [hnK, hden, hseed]
  linarith only [hcast]

/-- Each occurrence of r in a shift consumes one copy on the right.
The squarefree support contributes at most one copy beyond the fixed core. -/
private lemma shift_capacity {c a u r : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hp : ∀ p ∈ S, p.Prime)
    (bal : u*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S, p) :
    (S.filter (fun p => r ∣ 1+p)).card ≤ c.factorization r + 1 := by
  classical
  have nz := Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have nzs : ∀ p ∈ S, 1+p ≠ 0 := by omega
  have supply := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr nzs)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (by positivity) hc)) nz)).mpr
    (bal ▸ dvd_mul_left (∏ p ∈ S, (1+p)) u) r
  have hz := Nat.factorization_eq_zero_of_not_dvd
    (show ¬r ∣ 2 from fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))
  have hpow : ((2:ℕ)^a).factorization r = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, hz, smul_zero]
  rw [Nat.factorization_prod_apply nzs, Nat.factorization_mul (by positivity) nz,
    Finsupp.add_apply, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc, Finsupp.add_apply, hz, hpow,
    Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)] at supply
  have simple : (∑ p ∈ S, p.factorization r) ≤ 1 := by
    calc
      _ = ∑ p ∈ S, (if p = r then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p h
        simp [(hp p h).factorization, Finsupp.single_apply]
      _ ≤ 1 := by by_cases h : r ∈ S <;> simp [h]
  have count : (S.filter (fun p => r ∣ 1+p)).card ≤ ∑ p ∈ S, (1+p).factorization r := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p h
    split_ifs with hd
    · exact hr.factorization_pos_of_dvd (by omega) hd
    · omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18.H1 := by
  classical
  intro mersenne sieve c odd powerful excluded
  obtain ⟨M, hm⟩ := mersenne c odd powerful excluded
  obtain ⟨D, N, primes, hn⟩ := sieve c odd powerful excluded
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hK : 0 < K := Finset.prod_pos (fun p _ => by omega)
  apply (finite_bounded_support_ratios (M + N + ∑ r ∈ D, (c.factorization r + 1))
    (strictMono_core_ratio odd.pos hK)).subset
  rintro a ⟨ha,S,card,sub,hp,bal⟩
  have hM := hm a S ha card sub hp bal
  have hN := hn a S ha card sub hp bal
  let F := fun r : ℕ => S.filter (fun p => r ∣ 1+p)
  have cover : S ⊆ (S.filter (fun p => (1+p).primeFactors.erase 2 = ∅) ∪
      S.filter (fun p => (1+p).primeFactors.erase 2 ≠ ∅ ∧ ∀ r ∈ D, ¬ r ∣ 1+p)) ∪ D.biUnion F := by
    intro p h
    by_cases hit : ∃ r ∈ D, r ∣ 1+p
    · obtain ⟨r, hr, hd⟩ := hit
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨h,hd⟩⟩)
    · apply Finset.mem_union_left
      by_cases small : (1+p).primeFactors.erase 2 = ∅
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,small⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨h, small, fun r hr hd => hit ⟨r,hr,hd⟩⟩)
  have hD : (D.biUnion F).card ≤ ∑ r ∈ D, (c.factorization r + 1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun r hr =>
      shift_capacity odd.pos.ne' (primes r hr).1 (primes r hr).2 (fun p h => (hp p h).1) bal))
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have first := Finset.card_union_le (S.filter (fun p => (1+p).primeFactors.erase 2 = ∅))
      (S.filter (fun p => (1+p).primeFactors.erase 2 ≠ ∅ ∧ ∀ r ∈ D, ¬ r ∣ 1+p))
  have pos := fun p h => (hp p h).1.pos
  rw [sigma_power_two_times (by omega) odd odd.pos.ne'] at bal
  exact ⟨S, by omega, pos, ratio_of_balance hK pos bal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2
