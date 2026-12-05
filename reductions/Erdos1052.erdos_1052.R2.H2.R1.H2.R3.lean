import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

/-!
# Forced-prime closure stripping and seed-divisibility dichotomy for single prime-power cores

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2` (finiteness of `a ≥ 5` for every single odd
prime-power core `c = q^k ≠ 9`) via arbitrary-depth forced-prime closure stripping,
completely independent of `.R1` (1-step collisions + exponent parity) and `.R2`
(support-cardinality / 2-adic valuation splitting).

Unconditionally proved below:
1. Non-Mersenne-like property of `1 + q^k` (`one_lt_ordCompl_two_one_add_prime_pow`):
   for every odd prime `q` and every `k ≥ 2`, `1 < ordCompl[2] (1 + q^k)` (using `q^k ≡ 1`
   mod `4` for even `k`, and an explicit odd cofactor of `1 + q` for odd `k ≥ 3`).
2. Arbitrary-depth forced-prime closure (`forced_closure_strip`): whenever at least one
   solution `(a₀, S₀)` exists for `c = q^k`, the closure `T` of `(ordCompl[2](1 + c)).primeFactors`
   under `p ↦ (ordCompl[2](1 + p)).primeFactors.erase q` stabilizes inside `S₀`, is nonempty,
   lies inside `S` for every solution `(a, S)`, and determines an exact factorization
   `(1 + c) * ∏ p ∈ T, (1 + p) = 2^{k₀} * q^{v_q} * ∏ p ∈ T, p` with `2 ≤ k₀` and `v_q ≤ k`.
3. Stripped residual equation and arithmetic invariants: cancelling `2^{k₀} * q^{v_q} * ∏ p ∈ T, p`
   eliminates `c` and `T` completely for all `a ≥ k₀`, producing the stripped equation
   `(2^a + 1) * ∏ p ∈ S', (1 + p) = 2^{a + 1 - k₀} * q^j * ∏ p ∈ S', p` (`j = k - v_q`),
   along with `2^{k₀ - 1} < q^j`, `1 ≤ j`, `1 ≤ S'.card ≤ a + 1 - k₀`, `(2^a + 1).factorization q ≤ j`,
   and squarefree absorption `ordCompl[q] (2^a + 1) ∣ ∏ p ∈ S', p`.

This splits the stripped residual equation cleanly by whether `q ∣ 2^a + 1`:
- `H1`: `¬ q ∣ 2^a + 1` (pure shift-supplied `q^j ∣ ∏ p ∈ S', (1 + p)`, with squarefree
  `2^a + 1 ∣ ∏ p ∈ S', p`).
- `H2`: `q ∣ 2^a + 1` (seed-supplied `q`, with `1 ≤ v_q(2^a + 1) ≤ j` and squarefree
  `ordCompl[q] (2^a + 1) ∣ ∏ p ∈ S', p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

/-- Stripped residual finiteness when q does not divide 2^a + 1: the seed 2^a + 1 is
squarefree and absorbed entirely into S', while q^j is supplied by ∏ p ∈ S', (1 + p). -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

/-- Stripped residual finiteness when q divides 2^a + 1: the q-adic valuation of 2^a + 1
is bounded by j and its q-free part is squarefree and absorbed into S'. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

/-- Odd cofactor identity for 1 + q^(2m + 1) when q is odd. -/
lemma exists_odd_cofactor_one_add_odd_pow {q : ℕ} (hq : Odd q) (m : ℕ) :
    ∃ t : ℕ, Odd t ∧ (1 + q) * t = 1 + q ^ (2 * m + 1) := by
  induction m with
  | zero =>
    exact ⟨1, odd_one, by ring⟩
  | succ m ih =>
    obtain ⟨t, ht, hmul⟩ := ih
    have hq1 : 1 ≤ q := hq.pos
    have ht1 : 1 ≤ t := ht.pos
    have hge : q - 1 ≤ q ^ 2 * t := calc
      q - 1 ≤ q := Nat.sub_le q 1
      _ ≤ q * q := Nat.le_mul_self q
      _ = q ^ 2 := (sq q).symm
      _ ≤ q ^ 2 * t := Nat.le_mul_of_pos_right _ ht1
    refine ⟨q ^ 2 * t - (q - 1), ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hq.pow (n := 2) |>.mul ht
      obtain ⟨v, hv⟩ : Even (q - 1) := by obtain ⟨a, rfl⟩ := hq; exact ⟨a, by omega⟩
      exact ⟨u - v, by omega⟩
    · zify [hq1, hge]
      have hmulZ : (1 + (q : ℤ)) * (t : ℤ) = 1 + (q : ℤ) ^ (2 * m + 1) := by exact_mod_cast hmul
      calc
        (1 + (q : ℤ)) * ((q : ℤ) ^ 2 * (t : ℤ) - ((q : ℤ) - 1))
            = (q : ℤ) ^ 2 * ((1 + (q : ℤ)) * (t : ℤ)) - ((q : ℤ) ^ 2 - 1) := by ring
        _ = (q : ℤ) ^ 2 * (1 + (q : ℤ) ^ (2 * m + 1)) - ((q : ℤ) ^ 2 - 1) := by rw [hmulZ]
        _ = 1 + (q : ℤ) ^ (2 * (m + 1) + 1) := by ring

/-- For every odd prime q and exponent k ≥ 2, 1 + q^k is never a power of 2. -/
lemma one_lt_ordCompl_two_one_add_prime_pow {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hk : 2 ≤ k) :
    1 < ordCompl[2] (1 + q ^ k) := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even k = 2m: q^k ≡ 1 (mod 4), so 1 + q^k ≡ 2 (mod 4) and v_2(1 + q^k) = 1.
    have hq2mod : q ^ 2 % 4 = 1 := by
      obtain ⟨r, rfl⟩ := hqodd
      have : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
      omega
    have hmod4 : ∀ n : ℕ, (q ^ 2) ^ n % 4 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.mul_mod, ih, hq2mod]
    have hqk_mod : q ^ k % 4 = 1 := by
      rw [hm, ← two_mul, pow_mul]
      exact hmod4 m
    have hnot4 : ¬ 4 ∣ 1 + q ^ k := by omega
    have hv_le : (1 + q ^ k).factorization 2 ≤ 1 := by
      by_contra! hv2
      have h4 : 2 ^ 2 ∣ 1 + q ^ k :=
        (Nat.pow_dvd_pow 2 hv2).trans (Nat.ordProj_dvd (1 + q ^ k) 2)
      exact hnot4 h4
    have hsplit : 2 ^ (1 + q ^ k).factorization 2 * ordCompl[2] (1 + q ^ k) = 1 + q ^ k :=
      Nat.ordProj_mul_ordCompl_eq_self (1 + q ^ k) 2
    have hpow2_le : 2 ^ (1 + q ^ k).factorization 2 ≤ 2 := by
      calc
        2 ^ (1 + q ^ k).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hv_le
        _ = 2 := by decide
    have hqk_ge : 9 ≤ q ^ k := calc
      9 = 3 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
    by_contra! hx
    have hmul_le : 2 ^ (1 + q ^ k).factorization 2 * ordCompl[2] (1 + q ^ k) ≤ 2 * 1 :=
      Nat.mul_le_mul hpow2_le hx
    omega
  · -- Odd k = 2m + 1 ≥ 3: (1 + q) * t = 1 + q^k with t odd and t > 1.
    have hm1 : 1 ≤ m := by omega
    obtain ⟨t, htodd, hmul⟩ := exists_odd_cofactor_one_add_odd_pow hqodd m
    rw [← hm] at hmul
    have ht_gt : 1 < t := by
      have hlt : q < q ^ k := lt_self_pow₀ (by omega) (by omega)
      nlinarith
    have hsplit : 2 ^ (1 + q ^ k).factorization 2 * ordCompl[2] (1 + q ^ k) = 1 + q ^ k :=
      Nat.ordProj_mul_ordCompl_eq_self (1 + q ^ k) 2
    have htdvd : t ∣ 2 ^ (1 + q ^ k).factorization 2 * ordCompl[2] (1 + q ^ k) := by
      rw [hsplit]
      exact ⟨1 + q, by linarith⟩
    have hcop : Nat.Coprime t (2 ^ (1 + q ^ k).factorization 2) :=
      (Nat.coprime_two_right.mpr htodd).pow_right _
    have ht_ord : t ∣ ordCompl[2] (1 + q ^ k) := hcop.dvd_of_dvd_mul_left htdvd
    have hpos : 0 < ordCompl[2] (1 + q ^ k) := Nat.ordCompl_pos 2 (by positivity)
    exact lt_of_lt_of_le ht_gt (Nat.le_of_dvd hpos ht_ord)

/-- Product of distinct primes is squarefree. -/
lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime x (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs p hp).dvd_iff_eq hx.ne_one).mp hd ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- Factorization of a product of distinct primes at any prime r. -/
lemma factorization_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (r : ℕ) :
    (∏ p ∈ T, p).factorization r = if r ∈ T then 1 else 0 := by
  classical
  have hne : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcongr : ∑ p ∈ T, p.factorization r = ∑ p ∈ T, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hT p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq T r (fun _ => (1 : ℕ))]

/-- Simplifying the unitary divisor product u for b = 2^a * q^k (a ≥ 1, q odd prime, k ≥ 1). -/
lemma u_eq_of_single_prime_power {a q k : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (hk : 1 ≤ k) :
    let b := 2 ^ a * q ^ k
    (∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)) = (2 ^ a + 1) * (1 + q ^ k) := by
  intro b
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq.ne_zero
  have hpf : b.primeFactors = {2, q} := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hqk0, Nat.primeFactors_pow 2 (by omega),
      Nat.primeFactors_pow q (by omega), Nat.prime_two.primeFactors, hq.primeFactors]
    ext x
    simp
  have hf2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqk0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      hq.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hq2.symm, add_zero]
  have hfq : b.factorization q = k := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqk0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      hq.factorization_pow, Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same, zero_add]
  rw [hpf, Finset.prod_pair hq2.symm, hf2, hfq, add_comm 1 (2 ^ a)]

/-- Stabilizing iteration of a monotone map on subsets of a finite set S₀. -/
lemma exists_fixed_point_iter {S₀ : Finset ℕ} (step : Finset ℕ → Finset ℕ)
    (hmono : ∀ X, X ⊆ step X) (P₀ : Finset ℕ)
    (hbound : ∀ n, Nat.iterate step n P₀ ⊆ S₀) :
    ∃ n ≤ S₀.card, step (Nat.iterate step n P₀) = Nat.iterate step n P₀ := by
  by_contra hno
  push Not at hno
  have hstrict : ∀ n ≤ S₀.card, (Nat.iterate step n P₀).card < (Nat.iterate step (n + 1) P₀).card := by
    intro n hn
    rw [Function.iterate_succ_apply']
    exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hmono _, (hno n hn).symm⟩)
  have hgrow : ∀ n ≤ S₀.card + 1, n ≤ (Nat.iterate step n P₀).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstrict n (by omega)
      omega
  have hbig := hgrow (S₀.card + 1) le_rfl
  have hle := Finset.card_le_card (hbound (S₀.card + 1))
  omega

/-- Every odd prime r ≠ q dividing 1 + q^k or 1 + p (for p ∈ S) must belong to S. -/
lemma mem_S_of_dvd_lhs {a q k r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (_hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ k)
    (heq : (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hdvd : r ∣ (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p)) :
    r ∈ S := by
  rw [heq] at hdvd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
  have hcopq : Nat.Coprime r (q ^ k) :=
    (hr.coprime_iff_not_dvd.mpr fun h => hrq ((hq.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
  have hr_prod : r ∣ ∏ p ∈ S, p := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hdvd
  obtain ⟨p, hpS, hrp⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hr_prod
  have hreq : r = p := ((hS p hpS).1.dvd_iff_eq hr.ne_one).mp hrp |>.symm
  exact hreq ▸ hpS

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H2 := by
  intro h1 h2 c hc_odd hc_pow hc_card _hc_ne9
  classical
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  obtain ⟨q, hq_pf⟩ := Finset.card_eq_one.mp hc_card
  have hq_mem : q ∈ c.primeFactors := by rw [hq_pf]; exact Finset.mem_singleton_self q
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq2 : q ≠ 2 := by
    intro h2
    have h2c : 2 ∣ c := h2 ▸ Nat.dvd_of_mem_primeFactors hq_mem
    obtain ⟨m, hm⟩ := hc_odd
    omega
  set k := c.factorization q
  have hk2 : 2 ≤ k := hc_pow q hq_mem
  have hc_eq : c = q ^ k := by
    have hprod := Nat.prod_factorization_pow_eq_self hc0
    rw [Finsupp.prod, Nat.support_factorization, hq_pf, Finset.prod_singleton] at hprod
    exact hprod.symm
  set A_sol := {a : ℕ | let b := 2 ^ a * c
                        let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
                        5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}
  -- Rewrite any solution into the simplified single-prime-power balance equation.
  have hsol_simp : ∀ a ∈ A_sol, ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k) ∧
      (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
    intro a ha
    obtain ⟨ha5, S, _, _, hS, heq⟩ := ha
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpp, hpnd⟩ := hS p hp
      rw [hc_eq] at hpnd
      have hp2 : p ≠ 2 := by
        intro h
        rw [h] at hpnd
        exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      have hpq : p ≠ q := by
        intro h
        rw [h] at hpnd
        exact hpnd (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
      exact ⟨hpp, hp2, hpq, hpnd⟩
    · have hu := u_eq_of_single_prime_power (show 1 ≤ a by omega) hq hq2 (by omega : 1 ≤ k)
      rw [hc_eq] at heq
      rw [hu] at heq
      calc
        (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p) = 2 * (2 ^ a * q ^ k) * ∏ p ∈ S, p := heq
        _ = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by rw [pow_succ]; ring
  -- If A_sol is empty, finiteness is immediate.
  by_cases hempty : A_sol = ∅
  · rw [hempty]
    exact Set.finite_empty
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨S₀, hS₀, heq₀⟩ := hsol_simp a₀ ha₀
  -- Define the forced-prime closure starting from P₀ = (ordCompl[2] (1 + q^k)).primeFactors.
  let P₀ : Finset ℕ := (ordCompl[2] (1 + q ^ k)).primeFactors
  let step : Finset ℕ → Finset ℕ := fun X =>
    X ∪ X.biUnion (fun p => (ordCompl[2] (1 + p)).primeFactors.erase q)
  have hstep_mono : ∀ X, X ⊆ step X := fun X => Finset.subset_union_left
  -- For ANY solution (a, S), every iterate of step on P₀ stays inside S.
  have hiter_sub : ∀ (a : ℕ) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k) →
      (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p →
      ∀ n : ℕ, Nat.iterate step n P₀ ⊆ S := by
    intro a S hS heq n
    induction n with
    | zero =>
      intro r hr
      simp only [Function.iterate_zero_apply, P₀, Nat.mem_primeFactors] at hr
      obtain ⟨hrp, hrdvd, _⟩ := hr
      have hr2 : r ≠ 2 := fun h =>
        Nat.not_dvd_ordCompl Nat.prime_two (by positivity : 1 + q ^ k ≠ 0) (h ▸ hrdvd)
      have hr_1c : r ∣ 1 + q ^ k := hrdvd.trans (Nat.ordCompl_dvd (1 + q ^ k) 2)
      have hrq : r ≠ q := by
        intro h
        subst h
        have hq_qk : r ∣ r ^ k := dvd_pow_self r (by omega)
        have hq1 : r ∣ 1 := (Nat.dvd_add_left hq_qk).mp hr_1c
        exact hrp.not_dvd_one hq1
      exact mem_S_of_dvd_lhs hq hq2 (fun p hp => ⟨(hS p hp).1, (hS p hp).2.2.2⟩) heq hrp hr2 hrq
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_1c _) _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      rcases Finset.mem_union.mp hr with hrprev | hrb
      · exact ih hrprev
      · obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hrb
        obtain ⟨hrq, hrpf⟩ := Finset.mem_erase.mp hrp
        obtain ⟨hrp', hrdvd, _⟩ := Nat.mem_primeFactors.mp hrpf
        have hr2 : r ≠ 2 := fun h =>
          Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h ▸ hrdvd)
        have hr_1p : r ∣ 1 + p := hrdvd.trans (Nat.ordCompl_dvd (1 + p) 2)
        have hr_prod : r ∣ ∏ x ∈ S, (1 + x) :=
          hr_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) (ih hp))
        exact mem_S_of_dvd_lhs hq hq2 (fun x hx => ⟨(hS x hx).1, (hS x hx).2.2.2⟩) heq hrp' hr2 hrq
          (dvd_mul_of_dvd_right hr_prod _)
  -- Stabilize the forced closure inside S₀.
  obtain ⟨n_fix, _, hT_fix⟩ := exists_fixed_point_iter step hstep_mono P₀ (hiter_sub a₀ S₀ hS₀ heq₀)
  let T : Finset ℕ := Nat.iterate step n_fix P₀
  have hT_sub_all : ∀ a S,
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k) →
      (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p →
      T ⊆ S := fun a S hS heq => hiter_sub a S hS heq n_fix
  have hT_primes : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q := fun p hp =>
    let h := hS₀ p (hT_sub_all a₀ S₀ hS₀ heq₀ hp)
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hP0_sub_T : P₀ ⊆ T := by
    have hinc : ∀ n, P₀ ⊆ Nat.iterate step n P₀ := by
      intro n
      induction n with
      | zero => exact Finset.Subset.rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hstep_mono _)
    exact hinc n_fix
  have hT_nonempty : T.Nonempty := by
    have hgt1 : 1 < ordCompl[2] (1 + q ^ k) := one_lt_ordCompl_two_one_add_prime_pow hq hq2 hk2
    obtain ⟨r, hr⟩ := Nat.exists_prime_and_dvd (by omega : ordCompl[2] (1 + q ^ k) ≠ 1)
    exact ⟨r, hP0_sub_T (Nat.mem_primeFactors.mpr ⟨hr.1, hr.2, by omega⟩)⟩
  -- Every prime in T divides F₀ = (1 + q^k) * ∏ p ∈ T, (1 + p).
  let F₀ : ℕ := (1 + q ^ k) * ∏ p ∈ T, (1 + p)
  have hF0_pos : 0 < F₀ :=
    Nat.mul_pos (by positivity) (Finset.prod_pos fun p _ => by omega)
  have hT_dvd_F0 : ∀ r ∈ T, r ∣ F₀ := by
    have haux : ∀ n, ∀ r ∈ Nat.iterate step n P₀,
        r ∣ (1 + q ^ k) * ∏ p ∈ Nat.iterate step n P₀, (1 + p) := by
      intro n
      induction n with
      | zero =>
        intro r hr
        have hd : r ∣ 1 + q ^ k :=
          (Nat.dvd_of_mem_primeFactors hr).trans (Nat.ordCompl_dvd (1 + q ^ k) 2)
        exact dvd_mul_of_dvd_left hd _
      | succ n ih =>
        intro r hr
        rw [Function.iterate_succ_apply'] at hr ⊢
        set X := Nat.iterate step n P₀
        have hsub : X ⊆ step X := hstep_mono X
        have hprod_dvd : ∏ p ∈ X, (1 + p) ∣ ∏ p ∈ step X, (1 + p) :=
          Finset.prod_dvd_prod_of_subset X (step X) (fun p => 1 + p) hsub
        rcases Finset.mem_union.mp hr with hrX | hrb
        · exact (ih r hrX).trans (Nat.mul_dvd_mul_left _ hprod_dvd)
        · obtain ⟨p, hpX, hrp⟩ := Finset.mem_biUnion.mp hrb
          have hd : r ∣ 1 + p :=
            (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hrp).2).trans (Nat.ordCompl_dvd (1 + p) 2)
          exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) (hsub hpX))) _
    exact haux n_fix
  -- Every odd prime ≠ q dividing F₀ belongs to T (by closure of T).
  have hdvd_F0_mem_T : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ F₀ → r ∈ T := by
    intro r hr hr2 hrq hrdvd
    rcases hr.dvd_mul.mp hrdvd with h1c | hprod
    · have hcop : Nat.Coprime r (2 ^ (1 + q ^ k).factorization 2) :=
        (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
      have hrord : r ∣ ordCompl[2] (1 + q ^ k) := by
        rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + q ^ k) 2] at h1c
        exact hcop.dvd_of_dvd_mul_left h1c
      exact hP0_sub_T (Nat.mem_primeFactors.mpr ⟨hr, hrord, (Nat.ordCompl_pos 2 (by positivity)).ne'⟩)
    · obtain ⟨p, hpT, hr1p⟩ := (hr.prime.dvd_finsetProd_iff (fun x => 1 + x)).mp hprod
      have hcop : Nat.Coprime r (2 ^ (1 + p).factorization 2) :=
        (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
      have hrord : r ∣ ordCompl[2] (1 + p) := by
        rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2] at hr1p
        exact hcop.dvd_of_dvd_mul_left hr1p
      have hmem : r ∈ step T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpT,
        Finset.mem_erase.mpr ⟨hrq, Nat.mem_primeFactors.mpr ⟨hr, hrord, (Nat.ordCompl_pos 2 (by omega)).ne'⟩⟩⟩)
      change r ∈ Nat.iterate step n_fix P₀
      rw [← hT_fix]
      exact hmem
  -- Exact factorization of F₀: F₀ = 2^k₀ * q^v_q * ∏ p ∈ T, p.
  let k₀ : ℕ := F₀.factorization 2
  let vq : ℕ := F₀.factorization q
  have hk0_ge2 : 2 ≤ k₀ := by
    obtain ⟨p₀, hp₀T⟩ := hT_nonempty
    have h2_1c : 2 ∣ 1 + q ^ k := by
      have := hq.odd_of_ne_two hq2
      obtain ⟨m, hm⟩ := this.pow (n := k)
      omega
    have h2_1p : 2 ∣ 1 + p₀ := by
      have hp0odd := (hT_primes p₀ hp₀T).1.odd_of_ne_two (hT_primes p₀ hp₀T).2.1
      obtain ⟨m, hm⟩ := hp0odd
      omega
    have h4 : 2 ^ 2 ∣ F₀ := by
      have h2prod : 2 ∣ ∏ p ∈ T, (1 + p) := h2_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp₀T)
      have := Nat.mul_dvd_mul h2_1c h2prod
      simpa [sq, F₀] using this
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hF0_pos.ne').mp h4
  -- Using the witness (a₀, S₀), prove F₀.factorization r = 1 for all r ∈ T and vq ≤ k.
  have hF0_dvd_rhs0 : F₀ ∣ 2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p := by
    have hT0 : T ⊆ S₀ := hT_sub_all a₀ S₀ hS₀ heq₀
    have hpd : ∏ p ∈ T, (1 + p) ∣ ∏ p ∈ S₀, (1 + p) :=
      Finset.prod_dvd_prod_of_subset T S₀ (fun p => 1 + p) hT0
    have h1 : F₀ ∣ (2 ^ a₀ + 1) * (1 + q ^ k) * ∏ p ∈ S₀, (1 + p) := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left (1 + q ^ k) hpd) _
    exact heq₀ ▸ h1
  have hrhs0_ne : 2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero k hq.ne_zero)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hS₀ p hp).1.ne_zero
  have hvq_le_k : vq ≤ k := by
    have hle := (Nat.factorization_le_iff_dvd hF0_pos.ne' hrhs0_ne).mpr hF0_dvd_rhs0 q
    have hrhs_q : (2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p).factorization q = k := by
      rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero k hq.ne_zero))
            (Finset.prod_ne_zero_iff.mpr fun p hp => (hS₀ p hp).1.ne_zero),
          Nat.factorization_mul (by positivity) (pow_ne_zero k hq.ne_zero),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.prime_two.factorization_pow, hq.factorization_pow,
          Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same,
          factorization_prod_primes (fun p hp => (hS₀ p hp).1) q]
      have hqnS0 : q ∉ S₀ := fun h => (hS₀ q h).2.2.1 rfl
      simp [hqnS0]
    exact hrhs_q ▸ hle
  have hF0_eq : F₀ = 2 ^ k₀ * q ^ vq * ∏ p ∈ T, p := by
    have hprodT_ne : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT_primes p hp).1.ne_zero
    have hrhs_ne : 2 ^ k₀ * q ^ vq * ∏ p ∈ T, p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero vq hq.ne_zero)) hprodT_ne
    refine Nat.eq_of_factorization_eq hF0_pos.ne' hrhs_ne fun r => ?_
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero vq hq.ne_zero)) hprodT_ne,
        Nat.factorization_mul (by positivity) (pow_ne_zero vq hq.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, hq.factorization_pow,
        factorization_prod_primes (fun p hp => (hT_primes p hp).1) r]
    by_cases hr2 : r = 2
    · subst hr2
      have h2nT : 2 ∉ T := fun h => (hT_primes 2 h).2.1 rfl
      simp [k₀, hq2.symm, h2nT]
    by_cases hrq : r = q
    · rw [hrq]
      have hqnT : q ∉ T := fun h => (hT_primes q h).2.2 rfl
      simp [vq, hq2, hqnT]
    simp only [Finsupp.single_eq_of_ne hr2, Finsupp.single_eq_of_ne hrq, zero_add]
    by_cases hrT : r ∈ T
    · simp only [if_pos hrT]
      have hrp : r.Prime := (hT_primes r hrT).1
      have hge1 : 1 ≤ F₀.factorization r := (hrp.dvd_iff_one_le_factorization hF0_pos.ne').mp (hT_dvd_F0 r hrT)
      have hle1 : F₀.factorization r ≤ 1 := by
        have hle := (Nat.factorization_le_iff_dvd hF0_pos.ne' hrhs0_ne).mpr hF0_dvd_rhs0 r
        have hrhs_r : (2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p).factorization r = 1 := by
          rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero k hq.ne_zero))
                (Finset.prod_ne_zero_iff.mpr fun p hp => (hS₀ p hp).1.ne_zero),
              Nat.factorization_mul (by positivity) (pow_ne_zero k hq.ne_zero),
              Finsupp.add_apply, Finsupp.add_apply,
              Nat.prime_two.factorization_pow, hq.factorization_pow,
              Finsupp.single_eq_of_ne hr2, Finsupp.single_eq_of_ne hrq,
              factorization_prod_primes (fun p hp => (hS₀ p hp).1) r]
          simp [hT_sub_all a₀ S₀ hS₀ heq₀ hrT]
        exact hrhs_r ▸ hle
      omega
    · simp only [if_neg hrT]
      by_contra hne0
      have hmem : r ∈ F₀.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hne0
      exact hrT (hdvd_F0_mem_T r (Nat.prime_of_mem_primeFactors hmem) hr2 hrq
        (Nat.dvd_of_mem_primeFactors hmem))
  -- Split A_sol into {a ∈ A_sol | a < k₀} (trivially finite) and A_big = {a ∈ A_sol | k₀ ≤ a}.
  set j : ℕ := k - vq
  set A_big : Set ℕ := {a ∈ A_sol | k₀ ≤ a}
  have hsub_union : A_sol ⊆ (Finset.range k₀ : Set ℕ) ∪ A_big := by
    intro a ha
    by_cases hlt : a < k₀
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
    · exact Or.inr ⟨ha, by omega⟩
  refine ((Finset.range k₀).finite_toSet.union ?_).subset hsub_union
  by_cases hbig_empty : A_big = ∅
  · rw [hbig_empty]
    exact Set.finite_empty
  -- Extract the stripped equation for every a ∈ A_big.
  have hstrip : ∀ a ∈ A_big, ∃ S' : Finset ℕ,
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
    intro a ⟨ha_sol, ha_ge⟩
    obtain ⟨S, hS, heq⟩ := hsol_simp a ha_sol
    have hTS : T ⊆ S := hT_sub_all a S hS heq
    refine ⟨S \ T, fun p hp => let h := hS p (Finset.mem_sdiff.mp hp).1; ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    have hprod1 : ∏ p ∈ S, (1 + p) = (∏ p ∈ T, (1 + p)) * ∏ p ∈ S \ T, (1 + p) := by
      rw [← Finset.prod_sdiff hTS, mul_comm]
    have hprod2 : ∏ p ∈ S, p = (∏ p ∈ T, p) * ∏ p ∈ S \ T, p := by
      rw [← Finset.prod_sdiff hTS, mul_comm]
    have hpow2 : 2 ^ (a + 1) = 2 ^ k₀ * 2 ^ (a + 1 - k₀) := by
      rw [← pow_add]; congr 1; omega
    have hpowq : q ^ k = q ^ vq * q ^ j := by
      rw [← pow_add]; congr 1; omega
    have hcancel : (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * ((2 ^ a + 1) * ∏ p ∈ S \ T, (1 + p)) =
        (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * (2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S \ T, p) := by
      calc
        (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * ((2 ^ a + 1) * ∏ p ∈ S \ T, (1 + p))
            = F₀ * ((2 ^ a + 1) * ∏ p ∈ S \ T, (1 + p)) := by rw [← hF0_eq]
        _ = (2 ^ a + 1) * (1 + q ^ k) * ((∏ p ∈ T, (1 + p)) * ∏ p ∈ S \ T, (1 + p)) := by
            dsimp only [F₀]; ring
        _ = (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p) := by rw [← hprod1]
        _ = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := heq
        _ = (2 ^ k₀ * 2 ^ (a + 1 - k₀)) * (q ^ vq * q ^ j) * ((∏ p ∈ T, p) * ∏ p ∈ S \ T, p) := by
            rw [hpow2, hpowq, hprod2]
        _ = (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * (2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S \ T, p) := by ring
    exact Nat.eq_of_mul_eq_mul_left (hF0_eq ▸ hF0_pos) hcancel
  -- From any single element of A_big, deduce 2^(k₀ - 1) < q^j and 1 ≤ j.
  obtain ⟨a₁, ha₁⟩ := Set.nonempty_iff_ne_empty.mpr hbig_empty
  obtain ⟨S₁, hS₁, hst₁⟩ := hstrip a₁ ha₁
  have hwindow : 2 ^ (k₀ - 1) < q ^ j := by
    have hprod_pos : 0 < ∏ p ∈ S₁, p := Finset.prod_pos fun p hp => (hS₁ p hp).1.pos
    have hprod_le : ∏ p ∈ S₁, p ≤ ∏ p ∈ S₁, (1 + p) :=
      Finset.prod_le_prod' fun p _ => by omega
    have hineq : (2 ^ a₁ + 1) * ∏ p ∈ S₁, p ≤ (2 ^ (a₁ + 1 - k₀) * q ^ j) * ∏ p ∈ S₁, p := by
      rw [← hst₁]
      exact Nat.mul_le_mul_left _ hprod_le
    have hle : 2 ^ a₁ + 1 ≤ 2 ^ (a₁ + 1 - k₀) * q ^ j := Nat.le_of_mul_le_mul_right hineq hprod_pos
    have h2split : 2 ^ a₁ = 2 ^ (a₁ + 1 - k₀) * 2 ^ (k₀ - 1) := by
      rw [← pow_add]; congr 1; have := ha₁.2; omega
    have hlt : 2 ^ (a₁ + 1 - k₀) * 2 ^ (k₀ - 1) < 2 ^ (a₁ + 1 - k₀) * q ^ j := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hj1 : 1 ≤ j := by
    by_contra! hj0
    have hjeq : j = 0 := by omega
    rw [hjeq, pow_zero] at hwindow
    have : 2 ≤ 2 ^ (k₀ - 1) := calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Now split A_big into H1 (¬ q ∣ 2^a + 1) and H2 (q ∣ 2^a + 1).
  refine ((h1 q k₀ j hq hq2 hk0_ge2 hj1 hwindow).union
    (h2 q k₀ j hq hq2 hk0_ge2 hj1 hwindow)).subset ?_
  intro a ha_big
  obtain ⟨S', hS', hst⟩ := hstrip a ha_big
  have ha_ge : k₀ ≤ a := ha_big.2
  have hS'_ne : 1 ≤ S'.card := by
    by_contra! h0
    have hsemp : S' = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hsemp, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one] at hst
    have h2even : 2 ∣ 2 ^ (a + 1 - k₀) * q ^ j :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hodd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
    rw [hst] at hodd
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨t, ht⟩ := h2even
    omega
  have hS'_card : S'.card ≤ a + 1 - k₀ := by
    have h2S : 2 ^ S'.card ∣ ∏ p ∈ S', (1 + p) := by
      have : ∏ _p ∈ S', (2 : ℕ) ∣ ∏ p ∈ S', (1 + p) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
          obtain ⟨m, hm⟩ := (hS' p hp).1.odd_of_ne_two (hS' p hp).2.1
          exact ⟨m + 1, by omega⟩
      simpa using this
    have h2rhs : 2 ^ S'.card ∣ 2 ^ (a + 1 - k₀) * (q ^ j * ∏ p ∈ S', p) := by
      rw [← mul_assoc, ← hst]
      exact dvd_mul_of_dvd_right h2S _
    have hodd_rhs : Odd (q ^ j * ∏ p ∈ S', p) := by
      refine (hq.odd_of_ne_two hq2).pow.mul ?_
      exact Finset.prod_induction _ (fun x => Odd x) (fun _ _ hx hy => hx.mul hy) odd_one
        fun p hp => (hS' p hp).1.odd_of_ne_two (hS' p hp).2.1
    have hcop : Nat.Coprime (2 ^ S'.card) (q ^ j * ∏ p ∈ S', p) :=
      (Nat.coprime_two_left.mpr hodd_rhs).pow_left _
    have hdvd2 : 2 ^ S'.card ∣ 2 ^ (a + 1 - k₀) := hcop.dvd_of_dvd_mul_right h2rhs
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd2
  have hsq_S' : Squarefree (∏ p ∈ S', p) := squarefree_prod_primes fun p hp => (hS' p hp).1
  have hord_dvd_S' : ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p := by
    have h1 : ordCompl[q] (2 ^ a + 1) ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
      rw [← hst]
      exact dvd_mul_of_dvd_left (Nat.ordCompl_dvd (2 ^ a + 1) q) _
    have hodd_ord : Odd (ordCompl[q] (2 ^ a + 1)) :=
      ((even_two.pow_of_ne_zero (by omega)).add_odd odd_one).of_dvd_nat (Nat.ordCompl_dvd _ q)
    have hcop2 : Nat.Coprime (ordCompl[q] (2 ^ a + 1)) (2 ^ (a + 1 - k₀)) :=
      (Nat.coprime_two_right.mpr hodd_ord).pow_right _
    have hcopq : Nat.Coprime (ordCompl[q] (2 ^ a + 1)) (q ^ j) :=
      ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))).symm).pow_right _
    exact (hcop2.mul_right hcopq).dvd_of_dvd_mul_left h1
  have hsq_ord : Squarefree (ordCompl[q] (2 ^ a + 1)) := hsq_S'.squarefree_of_dvd hord_dvd_S'
  by_cases hq_seed : q ∣ 2 ^ a + 1
  · right
    have hfacq_le : (2 ^ a + 1).factorization q ≤ j := by
      have h1 : q ^ (2 ^ a + 1).factorization q ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
        rw [← hst]
        exact dvd_mul_of_dvd_left (Nat.ordProj_dvd (2 ^ a + 1) q) _
      have hcop2 : Nat.Coprime (q ^ (2 ^ a + 1).factorization q) (2 ^ (a + 1 - k₀)) :=
        ((hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h).symm).pow_left _).pow_right _
      have hcopS : Nat.Coprime (q ^ (2 ^ a + 1).factorization q) (∏ p ∈ S', p) :=
        (Nat.coprime_prod_right_iff.mpr fun p hp =>
          hq.coprime_iff_not_dvd.mpr fun h => (hS' p hp).2.2 (((hS' p hp).1.dvd_iff_eq hq.ne_one).mp h)).pow_left _
      have h2 : q ^ (2 ^ a + 1).factorization q ∣ q ^ j := by
        have hmul_eq : 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p = (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) * q ^ j := by ring
        rw [hmul_eq] at h1
        exact (hcop2.mul_right hcopS).dvd_of_dvd_mul_left h1
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp h2
    exact ⟨ha_ge, hq_seed, hfacq_le, hsq_ord, S', hS'_ne, hS'_card, hS', hord_dvd_S', hst⟩
  · left
    have hord_eq : ordCompl[q] (2 ^ a + 1) = 2 ^ a + 1 := by
      have h0 : (2 ^ a + 1).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_seed
      show (2 ^ a + 1) / q ^ (2 ^ a + 1).factorization q = 2 ^ a + 1
      rw [h0, pow_zero, Nat.div_one]
    have hqj_dvd : q ^ j ∣ ∏ p ∈ S', (1 + p) := by
      have h1 : q ^ j ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by
        rw [hst]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hcop : Nat.Coprime (q ^ j) (2 ^ a + 1) :=
        (hq.coprime_iff_not_dvd.mpr hq_seed).pow_left _
      exact hcop.dvd_of_dvd_mul_left h1
    exact ⟨ha_ge, hq_seed, hord_eq ▸ hsq_ord, S', hS'_ne, hS'_card, hS',
      hord_eq ▸ hord_dvd_S', hqj_dvd, hst⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3
