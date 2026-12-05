import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

/-!
# Unique-parent classification and unary vs branching Mersenne-sink dichotomy

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H1` (uniformly bounding the number of simple
Mersenne primes `q ∈ S` with `ordCompl[2] (1 + q) = 1` for a fixed odd powerful core `c`)
by classifying the unique shift-parent `p ∈ S` of every non-core Mersenne prime `q > 3`
according to whether `q` is the sole odd prime factor of `1 + p` (a unary Mersenne-sink
step) or shares `1 + p` with another odd prime factor `r ≠ q` (a branching shift).

This decomposition is completely independent of:
- `.R1` (`Ω`-conservation splitting into seed-prime count and total shift excess),
- `.R2` finite odd-prime sieve + per-shift multiplicity bound, and
- `.R2` 2-adic threshold `32 ∣ 1 + p` split.

Unconditionally proved below:
1. Mersenne-Fermat exclusion (`mersenne_not_dvd_two_pow_add_one`): no Mersenne prime
   `q > 3` divides `2^a + 1`, and every such `q` satisfies `q % 8 = 7` and `q % 3 = 1`.
2. Core-sum factorization and unique-parent tracing (`mersenne_unique_parent`):
   every simple Mersenne prime `q ∈ S` with `3 < q` that does not divide the fixed core
   unitary divisor sum `σ*(c) = ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)` has a
   unique parent `p ∈ S` with `q ∣ 1 + p` (and `q^2 ∤ 1 + p`, `2 * q ≤ 1 + p`).
3. Exact parent-child bijection for unary Mersenne sinks: counting Mersenne primes
   `q ∈ S` (`3 < q`) whose unique parent `p ∈ S` satisfies `ordCompl[2] (1 + p) = q` is
   bounded by the count of such unary parents `p ∈ S` via the injective map `p ↦ ordCompl[2] (1 + p)`.
4. Branching-parent cofactor extraction: whenever `q < ordCompl[2] (1 + p)`, there is a
   distinct odd prime `r ≠ q` with `q * r ∣ 1 + p` and `r ∣ c ∨ r ∈ S`.

This reduces `Erdos1052.erdos_1052.R2.H2.R3.H1` cleanly to:
- `H1`: uniform bound on unary Mersenne-sink parents `p ∈ S` (`ordCompl[2] (1 + p) ∈ S`,
  `3 < ordCompl[2] (1 + p)`, and `ordCompl[2] (1 + ordCompl[2] (1 + p)) = 1`).
- `H2`: uniform bound on simple Mersenne primes `q > 3` spawned by a branching shift
  `1 + p` (`∃ p ∈ S, ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ (r ∣ c ∨ r ∈ S) ∧ q * r ∣ 1 + p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4

open scoped Classical

/-- Uniform bound on unary Mersenne-sink parents p ∈ S whose shifted odd part
q = ordCompl[2] (1 + p) is a Mersenne prime q ∈ S with q > 3 (and q % 8 = 7, q % 3 = 1). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p =>
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).card ≤ K

/-- Uniform bound on simple Mersenne primes q ∈ S (q > 3, q % 8 = 7, q % 3 = 1)
spawned by a branching shift 1 + p (p ∈ S) carrying a distinct odd prime factor r ≠ q
with r ∣ c or r ∈ S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun q =>
        3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1 ∧
        ∃ p ∈ S, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ (r ∣ c ∨ r ∈ S) ∧ q * r ∣ 1 + p)).card ≤ K

/-- Factorization of σ*(2^a * c) for a > 0 and odd c. -/
lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- A product of distinct primes in a Finset is squarefree. -/
lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime) :
    Squarefree (∏ s ∈ T, s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ t ∈ s, t.Prime := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime x (∏ t ∈ s, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs t ht).dvd_iff_eq hx.ne_one).mp hd ▸ ht)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- A prime not dividing c that divides c * ∏ s ∈ S, s lies in S. -/
lemma mem_S_of_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hpnc : ¬ p ∣ c)
    (hdvd : p ∣ c * ∏ s ∈ S, s) : p ∈ S := by
  have hcop : Nat.Coprime p c := hp.coprime_iff_not_dvd.mpr hpnc
  have hprod : p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨s, hsS, hps⟩ := (hp.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hprod
  have hEq : p = s := ((hS s hsS).dvd_iff_eq hp.ne_one).mp hps |>.symm
  exact hEq ▸ hsS

/-- A prime whose square divides c * ∏ s ∈ S, s must divide c. -/
lemma dvd_c_of_sq_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hsq : p * p ∣ c * ∏ s ∈ S, s) : p ∣ c := by
  by_contra hpnc
  have hcop : Nat.Coprime (p * p) c :=
    (hp.coprime_iff_not_dvd.mpr hpnc).mul_left (hp.coprime_iff_not_dvd.mpr hpnc)
  have hprod : p * p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hsq
  exact hp.not_isUnit (squarefree_prod_primes hS p hprod)

/-- Every Mersenne prime q > 3 has odd exponent k ≥ 3, satisfies q % 8 = 7 and q % 3 = 1,
and cannot divide 2^a + 1 for any a. -/
lemma mersenne_props {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hord : ordCompl[2] (1 + q) = 1) :
    q % 8 = 7 ∧ q % 3 = 1 ∧ ∀ a : ℕ, ¬ q ∣ 2 ^ a + 1 := by
  let u := (1 + q).factorization 2
  have hpow : 1 + q = 2 ^ u := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hord, mul_one] at h
    exact h.symm
  have hu3 : 3 ≤ u := by
    by_contra! hlt
    have : 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have huodd : Odd u := by
    by_contra hnotodd
    rw [Nat.not_odd_iff_even] at hnotodd
    obtain ⟨k, hk⟩ := hnotodd
    have hk2 : 2 ≤ k := by omega
    have hpowk : 4 ≤ 2 ^ k := calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    have hfac : (2 ^ k - 1) * (2 ^ k + 1) = q := by
      have h2u : 2 ^ u = 2 ^ k * 2 ^ k := by rw [hk, pow_add]
      zify [show 1 ≤ 2 ^ k by omega, show 1 ≤ 2 ^ u by omega]
      have h1 : (1 : ℤ) + q = (2 ^ k : ℤ) * (2 ^ k : ℤ) := by exact_mod_cast hpow.trans h2u
      linarith
    rcases hq.eq_one_or_self_of_dvd (2 ^ k - 1) ⟨2 ^ k + 1, hfac.symm⟩ with h1 | h2
    · omega
    · have hpos : 0 < q := hq.pos
      have : 2 ^ k + 1 = 1 := by nlinarith
      omega
  have hmod8 : q % 8 = 7 := by
    have h8dvd : 8 ∣ 2 ^ u := by
      have : 2 ^ 3 ∣ 2 ^ u := Nat.pow_dvd_pow 2 hu3
      simpa using this
    omega
  have hmod3 : q % 3 = 1 := by
    obtain ⟨m, hm⟩ := huodd
    have h4 : ∀ n : ℕ, (4 ^ n) % 3 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have h2u_mod : (2 ^ u) % 3 = 2 := by
      rw [hm, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_mod, h4 m]
    omega
  refine ⟨hmod8, hmod3, fun a hdvd => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2d
    omega
  have h2u : (2 : ZMod q) ^ u = 1 := by
    have hcast : ((1 + q : ℕ) : ZMod q) = ((2 ^ u : ℕ) : ZMod q) := congrArg Nat.cast hpow
    push_cast at hcast
    rw [ZMod.natCast_self, add_zero] at hcast
    exact hcast.symm
  have h2a : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hbad : (1 : ZMod q) = -1 := calc
    1 = ((2 : ZMod q) ^ u) ^ a := by rw [h2u, one_pow]
    _ = ((2 : ZMod q) ^ a) ^ u := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = (-1 : ZMod q) ^ u := by rw [h2a]
    _ = -1 := huodd.neg_one_pow
  have h2zero : (2 : ZMod q) = 0 := by
    have : (1 : ZMod q) + 1 = 0 := by linear_combination hbad
    simpa [one_add_one_eq_two] using this
  exact h2ne h2zero

/-- Odd-part divisibility derived from the unitary balance equation. -/
lemma prod_ordCompl_dvd {a c : ℕ} (_ha : 0 < a) (_hc : Odd c) (S : Finset ℕ)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ c * ∏ p ∈ S, p := by
  have hdiv : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h1 : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd (1 + p) 2
    have h2 : (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
      rw [← hbal]
      exact dvd_mul_left _ _
    have h3 : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ]; ring
    exact h3 ▸ h1.trans h2
  have hcop : Nat.Coprime (∏ p ∈ S, ordCompl[2] (1 + p)) (2 ^ (a + 1)) := by
    refine (Nat.coprime_prod_left_iff.mpr fun p _ => ?_).pow_right _
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0))).symm
  exact hcop.dvd_of_dvd_mul_left hdiv

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 := by
  intro h1 h2 c hc hpow
  classical
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  let σc : ℕ := ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)
  have hσc_pos : 0 < σc := Finset.prod_pos fun _ _ => by positivity
  refine ⟨1 + σc.primeFactors.card + K₁ + K₂, ?_⟩
  intro a S b u ha hcard hsub hS heq
  have hu_eq : u = (2 ^ a + 1) * σc := sigma_power_two_times (by omega) hc
  have hprod_dvd : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ c * ∏ p ∈ S, p :=
    prod_ordCompl_dvd (by omega) hc S heq
  let M := S.filter (fun q => ordCompl[2] (1 + q) = 1)
  let M_small := M.filter (fun q => q ≤ 3)
  let M_core := M.filter (fun q => 3 < q ∧ q ∣ σc)
  let M_unary := M.filter (fun q => 3 < q ∧ ¬ q ∣ σc ∧ ∃ p ∈ S, ordCompl[2] (1 + p) = q)
  let M_branch := M.filter (fun q => 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1 ∧
    ∃ p ∈ S, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ (r ∣ c ∨ r ∈ S) ∧ q * r ∣ 1 + p)
  -- Every q ∈ M falls into one of the four subsets.
  have hcover : M ⊆ M_small ∪ M_core ∪ M_unary ∪ M_branch := by
    intro q hqM
    obtain ⟨hqS, hqord⟩ := Finset.mem_filter.mp hqM
    by_cases hq3 : q ≤ 3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqM, hq3⟩)))
    have hqgt3 : 3 < q := by omega
    by_cases hqc : q ∣ σc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqM, hqgt3, hqc⟩)))
    obtain ⟨hqP, hqnb⟩ := hS q hqS
    have hqnc : ¬ q ∣ c := fun hd => hqnb (dvd_mul_of_dvd_right hd _)
    obtain ⟨hq8, hq3m, hq_nseed⟩ := mersenne_props hqP hqgt3 hqord
    -- Trace q from RHS back to a parent p ∈ S with q ∣ 1 + p.
    have hq_lhs : q ∣ (2 ^ a + 1) * σc * ∏ p ∈ S, (1 + p) := by
      rw [← hu_eq, heq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hqS) _
    have hq_prod1 : q ∣ ∏ p ∈ S, (1 + p) := by
      rcases hqP.dvd_mul.mp hq_lhs with hq_u | hq_p
      · rcases hqP.dvd_mul.mp hq_u with hq_s | hq_sc
        · exact False.elim (hq_nseed a hq_s)
        · exact False.elim (hqc hq_sc)
      · exact hq_p
    obtain ⟨p, hpS, hqp⟩ := (hqP.prime.dvd_finsetProd_iff (fun x => 1 + x)).mp hq_prod1
    have hq_ordp : q ∣ ordCompl[2] (1 + p) := by
      have h1 : q ∣ 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hqp
      have hcop : Nat.Coprime q (2 ^ (1 + p).factorization 2) :=
        (hqP.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_two.dvd_iff_eq hqP.ne_one).mp h; omega).pow_right _
      exact hcop.dvd_of_dvd_mul_left h1
    by_cases hunary : ordCompl[2] (1 + p) = q
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqM, hqgt3, hqc, p, hpS, hunary⟩))
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqM, hqgt3, hq8, hq3m, hqord, p, hpS, ?_⟩)
      set m := ordCompl[2] (1 + p) / q
      have hm_mul : q * m = ordCompl[2] (1 + p) := Nat.mul_div_cancel' hq_ordp
      have hm_ne1 : m ≠ 1 := fun h1 => hunary (by rw [← hm_mul, h1, mul_one])
      obtain ⟨r, hrP, hrm⟩ := Nat.exists_prime_and_dvd hm_ne1
      have hr_ordp : r ∣ ordCompl[2] (1 + p) := hrm.trans ⟨q, by rw [mul_comm, hm_mul]⟩
      have hr2 : r ≠ 2 := fun h =>
        Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h ▸ hr_ordp)
      have hrq : r ≠ q := by
        intro h; subst h
        have hq2_ord : r * r ∣ ordCompl[2] (1 + p) := by
          rw [← hm_mul]
          exact Nat.mul_dvd_mul_left r hrm
        have hdem : ordCompl[2] (1 + p) ∣ c * ∏ s ∈ S, s :=
          (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (1 + x)) hpS).trans hprod_dvd
        exact hqnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hrP (hq2_ord.trans hdem))
      have hqr_dvd : q * r ∣ 1 + p := by
        have h1 : q * r ∣ ordCompl[2] (1 + p) := by
          rw [← hm_mul]
          exact Nat.mul_dvd_mul_left q hrm
        exact h1.trans (Nat.ordCompl_dvd (1 + p) 2)
      have hr_loc : r ∣ c ∨ r ∈ S := by
        by_cases hrc : r ∣ c
        · exact Or.inl hrc
        · right
          have hdem : ordCompl[2] (1 + p) ∣ c * ∏ s ∈ S, s :=
            (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (1 + x)) hpS).trans hprod_dvd
          exact mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hrP hrc (hr_ordp.trans hdem)
      exact ⟨r, hrP, hr2, hrq, hr_loc, hqr_dvd⟩
  -- Bound each of the four pieces cleanly.
  have hsmall_le : M_small.card ≤ 1 := by
    have hsub3 : M_small ⊆ {3} := by
      intro q hq
      obtain ⟨hqM, hq3⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hqM
      have hq3_lo : 3 ≤ q := (Finset.mem_Icc.mp (hsub hqS)).1
      exact Finset.mem_singleton.mpr (by omega)
    exact (Finset.card_le_card hsub3).trans (by simp)
  have hcore_le : M_core.card ≤ σc.primeFactors.card := by
    have hsub_pf : M_core ⊆ σc.primeFactors := by
      intro q hq
      obtain ⟨hqM, _, hqc⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hqM
      exact Nat.mem_primeFactors.mpr ⟨(hS q hqS).1, hqc, hσc_pos.ne'⟩
    exact Finset.card_le_card hsub_pf
  have hunary_le : M_unary.card ≤ K₁ := by
    let P_unary := S.filter (fun p =>
      let q := ordCompl[2] (1 + p)
      q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
    have himg : M_unary ⊆ P_unary.image (fun p => ordCompl[2] (1 + p)) := by
      intro q hq
      obtain ⟨hqM, hq3, _, p, hpS, hun⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, hqord⟩ := Finset.mem_filter.mp hqM
      obtain ⟨hq8, hq3m, _⟩ := mersenne_props (hS q hqS).1 hq3 hqord
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, ?_⟩, hun⟩
      dsimp only
      rw [hun]
      exact ⟨hqS, hq3, hq8, hq3m, hqord⟩
    calc
      M_unary.card ≤ (P_unary.image (fun p => ordCompl[2] (1 + p))).card := Finset.card_le_card himg
      _ ≤ P_unary.card := Finset.card_image_le
      _ ≤ K₁ := hK₁ a S ha hcard hsub hS heq
  have hbranch_le : M_branch.card ≤ K₂ := by
    have hsub_b : M_branch ⊆ S.filter (fun q =>
        3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1 ∧
        ∃ p ∈ S, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ (r ∣ c ∨ r ∈ S) ∧ q * r ∣ 1 + p) := by
      intro q hq
      obtain ⟨hqM, hrest⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqM).1, hrest⟩
    exact (Finset.card_le_card hsub_b).trans (hK₂ a S ha hcard hsub hS heq)
  have htot : M.card ≤ M_small.card + M_core.card + M_unary.card + M_branch.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right ((Finset.card_union_le ..).trans
        (Nat.add_le_add_right (Finset.card_union_le ..) _)) _))
  change M.card ≤ 1 + σc.primeFactors.card + K₁ + K₂
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4
