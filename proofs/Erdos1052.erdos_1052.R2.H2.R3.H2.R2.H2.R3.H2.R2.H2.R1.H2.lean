import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R2_H2_R1
-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R2.H2.R1
-- Credit: @muhuuh

/-!
For fixed `c` and `k = |S|`, the number `N = 2^a * c * ∏ S` is a unitary perfect number with
exactly `1 + ω(c) + k` distinct prime factors (the balance identity is `σ*(N) = 2N`).
By Subbarao–Warren (Theorem 4: finitely many unitary perfect numbers with a given number of
prime factors) there are finitely many such `N`, and `a = v₂(N)`, so `a` is bounded.

The finiteness theorem and its lemma `finite_finsets_prod_one_add_inv` are copied verbatim from
the accepted reduction `Erdos1052.erdos_1052.R1` (by @adammcarter), which this chain does not import.
-/

namespace OMA.SW1052H2

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod
  prod_primeFactors_pow_self sum_udiv_eq_sum_proper_add)

-- For every k and every real r there are only finitely many k-element sets T of positive
-- naturals with prod over q in T of (1 + 1/q) equal to r.
theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
theorem finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

/-- The factorization of a product of distinct primes. -/
theorem factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply fun p hp => (hS p hp).ne_zero]
  calc
    _ = ∑ p ∈ S, if r = p then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).factorization, Finsupp.single_apply]
      simp only [eq_comm]
    _ = _ := Finset.sum_ite_eq S r (fun _ => 1)

theorem primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext r
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_prod_primes hS]
  split_ifs with h <;> simp [h]

/-- The balance identity makes `b * ∏ S` unitary perfect, with prime factors `b.primeFactors ∪ S`. -/
theorem unitary_of_balance {b : ℕ} {S : Finset ℕ} (hb : b ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (hbal : (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * b) * ∏ p ∈ S, p) :
    Erdos1052.IsUnitaryPerfect (b * ∏ p ∈ S, p) ∧
      (b * ∏ p ∈ S, p).primeFactors = b.primeFactors ∪ S ∧
      Disjoint b.primeFactors S := by
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p hp).ne_zero
  have hN : b * ∏ p ∈ S, p ≠ 0 := mul_ne_zero hb hP
  have hpf : (b * ∏ p ∈ S, p).primeFactors = b.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hb hP, primeFactors_prod_primes hSp]
  have hdisj : Disjoint b.primeFactors S := by
    rw [Finset.disjoint_left]
    intro p hpb hpS
    exact (hS p hpS).2 (Nat.dvd_of_mem_primeFactors hpb)
  have hfacN : ∀ r, (b * ∏ p ∈ S, p).factorization r =
      b.factorization r + if r ∈ S then 1 else 0 := by
    intro r
    rw [Nat.factorization_mul hb hP, Finsupp.add_apply, factorization_prod_primes hSp]
  have hprod : ∏ p ∈ (b * ∏ p ∈ S, p).primeFactors,
      (1 + p ^ (b * ∏ p ∈ S, p).factorization p) = 2 * (b * ∏ p ∈ S, p) := by
    rw [hpf, Finset.prod_union hdisj]
    have e1 : ∏ p ∈ b.primeFactors, (1 + p ^ (b * ∏ p ∈ S, p).factorization p) =
        ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpS : p ∉ S := Finset.disjoint_left.mp hdisj hp
      rw [hfacN, if_neg hpS, add_zero]
    have e2 : ∏ p ∈ S, (1 + p ^ (b * ∏ p ∈ S, p).factorization p) = ∏ p ∈ S, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfacN, if_pos hp, Nat.factorization_eq_zero_of_not_dvd (hS p hp).2, zero_add, pow_one]
    rw [e1, e2, hbal]
    ring
  refine ⟨⟨?_, Nat.pos_of_ne_zero hN⟩, hpf, hdisj⟩
  have h1 := sum_udiv_eq_sum_proper_add hN
  rw [sum_udiv_eq_prod hN, hprod] at h1
  omega

end OMA.SW1052H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R2_H2_R1.H2 := by
  intro c hc _hpow k
  have hfin := OMA.SW1052H2.finite_card_primeFactors (1 + c.primeFactors.card + k)
  obtain ⟨A, hA⟩ := (hfin.image (fun n => n.factorization 2)).bddAbove
  refine ⟨A, ?_⟩
  intro a S
  dsimp only
  intro ha _hS4 hk _hsub hS hbal
  have hc0 : c ≠ 0 := by obtain ⟨m, hm⟩ := hc; omega
  have ha0 : a ≠ 0 := by omega
  have hb : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have h2c : ¬ 2 ∣ c := fun h => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  obtain ⟨hU, hpf, hdisj⟩ := OMA.SW1052H2.unitary_of_balance hb hS hbal
  -- prime factors of `b = 2^a * c`
  have hbpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ two_ne_zero) hc0,
      Nat.primeFactors_prime_pow ha0 Nat.prime_two]
    rfl
  have h2nc : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hcard : (2 ^ a * c * ∏ p ∈ S, p).primeFactors.card = 1 + c.primeFactors.card + k := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, hbpf, Finset.card_insert_of_notMem h2nc, hk]
    ring
  -- the 2-adic valuation of `N` is `a`
  have h2S : 2 ∉ S := by
    intro h
    exact (hS 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) c)
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p hp).ne_zero
  have hfac2 : (2 ^ a * c * ∏ p ∈ S, p).factorization 2 = a := by
    rw [Nat.factorization_mul hb hP, Finsupp.add_apply,
      OMA.SW1052H2.factorization_prod_primes hSp, if_neg h2S, add_zero,
      Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have hmem : a ∈ (fun n => n.factorization 2) ''
      {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = 1 + c.primeFactors.card + k} :=
    ⟨2 ^ a * c * ∏ p ∈ S, p, ⟨hU, hcard⟩, hfac2⟩
  exact hA hmem
