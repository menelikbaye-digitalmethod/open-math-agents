import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-!
# Seed-exponent parity lock and mod-4 valuation rigidity for seed-root forks

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1` (bounding `min p r` when `p, r ∈ S`
are distinct primes dividing `1 + q` for a seed root `q ∈ S`, `q ∣ 2^a + 1`) via the
arithmetic parity of the seed exponent `a` and its mod-4 rigidity on `1 + q`, completely
independent of `.R1` (half-order quotient prime-order companion split).

Unconditionally proved below:
1. Small-root elimination (`B ≥ 4`): if `q = 3`, then `min p r ≤ p * r ≤ 1 + q = 4`.
2. Strict descent, seed-disjointness, and unique-parent invariants for `p, r`:
   `p < q`, `r < q`, `¬ p ∣ 2^a + 1`, `¬ r ∣ 2^a + 1`, and `∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s`.
3. Even-exponent mod-4 lock (`mod_four_and_val_two_of_dvd_two_pow_even_add_one`):
   when `Even a`, `2^(a/2)` has exact multiplicative order `4` in `(ZMod q)ˣ`, forcing
   `q % 4 = 1` and `(1 + q).factorization 2 = 1` — so `1 + q = 2 * ordCompl[2] (1 + q)`
   has exact 2-adic valuation `1` and `2 * (p * r) ∣ 1 + q` with `¬ 4 ∣ 1 + q`.
4. Odd-exponent 3-divisibility lock: when `Odd a`, `3 ∣ 2^a + 1`, forcing `3 ∣ c ∨ 3 ∈ S`
   and `3 * q ∣ 2^a + 1` (since `3 < q`).

This splits `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1` cleanly into `H1` (`Even a`, rigid
`v_2(1 + q) = 1`) and `H2` (`Odd a`, forced `3 ∣ c ∨ 3 ∈ S` and `3 * q ∣ 2^a + 1`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2

/-- Even seed exponent: q > 3 dividing 2^a + 1 satisfies q % 4 = 1 and (1 + q).factorization 2 = 1,
locking 1 + q = 2 * ordCompl[2] (1 + q) with ¬ 4 ∣ 1 + q. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q → min p r ≤ B

/-- Odd seed exponent: 3 divides 2^a + 1, forcing 3 ∣ c or 3 ∈ S and 3 * q ∣ 2^a + 1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q → min p r ≤ B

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

/-- Every prime q > 2 dividing 2^a + 1 with Even a satisfies q % 4 = 1 and (1 + q).factorization 2 = 1. -/
lemma mod_four_and_val_two_of_dvd_two_pow_even_add_one {q a : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha : Even a) (hdvd : q ∣ 2 ^ a + 1) :
    q % 4 = 1 ∧ (1 + q).factorization 2 = 1 := by
  obtain ⟨k, hk⟩ := ha
  have ha2k : a = 2 * k := by omega
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2d
    have := hq.two_le
    omega
  let y : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ k) (pow_ne_zero k h2ne)
  have hy2 : (y ^ 2 : ZMod q) = -1 := by
    change ((2 : ZMod q) ^ k) ^ 2 = -1
    rw [← pow_mul, mul_comm k 2, ← ha2k]
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hy4 : y ^ 4 = 1 := by
    apply Units.ext
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
    change ((y ^ 2 : ZMod q)) ^ 2 = 1
    rw [hy2]
    norm_num
  have hy2_ne1 : y ^ 2 ≠ 1 := by
    intro h1
    have hcontra : (1 : ZMod q) = -1 := by
      have := congrArg Units.val h1
      rw [Units.val_one] at this
      exact this.symm.trans hy2
    have h2zero : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination hcontra
      simpa [one_add_one_eq_two] using this
    exact h2ne h2zero
  have hord4 : orderOf y = 4 := by
    have hd4 : orderOf y ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hy4
    have hne1 : orderOf y ≠ 1 := fun h => hy2_ne1 (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have hne2 : orderOf y ≠ 2 := fun h => hy2_ne1 (h ▸ pow_orderOf_eq_one y)
    have hpos : 0 < orderOf y := orderOf_pos y
    have hle4 : orderOf y ≤ 4 := Nat.le_of_dvd (by decide) hd4
    have hcases : orderOf y = 1 ∨ orderOf y = 2 ∨ orderOf y = 3 ∨ orderOf y = 4 := by omega
    rcases hcases with h | h | h | h
    · exact False.elim (hne1 h)
    · exact False.elim (hne2 h)
    · rw [h] at hd4; omega
    · exact h
  have hdvd_card : orderOf y ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [hord4, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
  have hqmod4 : q % 4 = 1 := by
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    omega
  refine ⟨hqmod4, ?_⟩
  have h2dvd : 2 ^ 1 ∣ 1 + q := by omega
  have h4not : ¬ 2 ^ 2 ∣ 1 + q := by omega
  have hge1 : 1 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2dvd
  have hlt2 : (1 + q).factorization 2 < 2 := by
    by_contra! hge2
    exact h4not ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
  omega

/-- For every odd exponent a, 3 divides 2^a + 1. -/
lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := ha
  have h4 : ∀ n : ℕ, (4 ^ n) % 3 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hmod : (2 ^ (2 * m + 1)) % 3 = 2 := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_mod, h4 m]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]

/-- Unique-parent and non-seed invariants for a shift child x ∈ S dividing 1 + q. -/
lemma unique_parent_and_nonseed {a c q x : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hxS : x ∈ S) (hxdvd : x ∣ 1 + q) :
    ¬ x ∣ 2 ^ a + 1 ∧ ∀ s ∈ S.erase q, ¬ x ∣ 1 + s := by
  have hxP : x.Prime := (hS x hxS).1
  have hxnb : ¬ x ∣ 2 ^ a * c := (hS x hxS).2
  have hx2 : x ≠ 2 := by
    intro h
    rw [h] at hxnb
    exact hxnb (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have hxnc : ¬ x ∣ c := fun h => hxnb (dvd_mul_of_dvd_right h _)
  have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hcop2 : ∀ m : ℕ, Nat.Coprime x (2 ^ m) := fun m =>
    (hxP.coprime_iff_not_dvd.mpr fun h => hx2 ((Nat.prime_two.dvd_iff_eq hxP.ne_one).mp h).symm).pow_right m
  have hx_ordq : x ∣ ordCompl[2] (1 + q) := by
    have h1 : x ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxdvd
    exact (hcop2 _).dvd_of_dvd_mul_left h1
  constructor
  · intro hxs
    have hsq : x * x ∣ (2 ^ a + 1) * ∏ s ∈ S, ordCompl[2] (1 + s) :=
      Nat.mul_dvd_mul hxs (hx_ordq.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS))
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hxP (hsq.trans hseed))
  · intro s hs hxs
    have hx_ords : x ∣ ordCompl[2] (1 + s) := by
      have h1 : x ∣ 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxs
      exact (hcop2 _).dvd_of_dvd_mul_left h1
    have hpair : ordCompl[2] (1 + q) * ordCompl[2] (1 + s) ∣ ∏ u ∈ S, ordCompl[2] (1 + u) := by
      rw [← Finset.mul_prod_erase S _ hqS, ← Finset.mul_prod_erase (S.erase q) _ hs, ← mul_assoc]
      exact dvd_mul_right _ _
    have hsq : x * x ∣ c * ∏ u ∈ S, u :=
      ((Nat.mul_dvd_mul hx_ordq hx_ords).trans (dvd_mul_of_dvd_right hpair _)).trans hseed
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun u hu => (hS u hu).1) hxP hsq)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  refine ⟨max (max B₁ B₂) 4, ?_⟩
  intro a S b u ha hcard hsub hS heq q hqS hq_seed p r hp hr hpS hrS hpr_ne hpr
  by_cases hq3 : q ≤ 3
  · have hp_le : p ≤ 1 + q := Nat.le_of_dvd (by omega) ((dvd_mul_right p r).trans hpr)
    exact (min_le_left p r).trans ((by omega : p ≤ 4).trans (le_max_right _ _))
  have hqgt3 : 3 < q := by omega
  have hqP : q.Prime := (hS q hqS).1
  have hp2 : p ≠ 2 := by
    intro h
    have hnb := (hS p hpS).2
    rw [h] at hnb
    exact hnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hr2 : r ≠ 2 := by
    intro h
    have hnb := (hS r hrS).2
    rw [h] at hnb
    exact hnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hpr_le : p * r ≤ 1 + q := Nat.le_of_dvd (by omega) hpr
  have hp_lt_q : p < q := by nlinarith
  have hr_lt_q : r < q := by nlinarith
  have hp_inv := unique_parent_and_nonseed (by omega) hc hS heq hqS hpS ((dvd_mul_right p r).trans hpr)
  have hr_inv := unique_parent_and_nonseed (by omega) hc hS heq hqS hrS ((dvd_mul_left r p).trans hpr)
  have hpr_uniq : ∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s :=
    fun s hs => ⟨hp_inv.2 s hs, hr_inv.2 s hs⟩
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · obtain ⟨hq4, hqv⟩ := mod_four_and_val_two_of_dvd_two_pow_even_add_one hqP (by omega) ha_even hq_seed
    exact (hB₁ a S ha ha_even hcard hsub hS heq q hqS hqgt3 hq_seed hq4 hqv
      p r hpS hrS hpr_ne hp_lt_q hr_lt_q hp_inv.1 hr_inv.1 hpr_uniq hpr).trans
      ((le_max_left B₁ B₂).trans (le_max_left _ _))
  · have h3seed : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_odd_add_one ha_odd
    have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq
    have h3loc : 3 ∣ c ∨ 3 ∈ S := by
      by_cases h3c : 3 ∣ c
      · exact Or.inl h3c
      · exact Or.inr (mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) Nat.prime_three h3c
          ((dvd_mul_of_dvd_left h3seed _).trans hseed))
    have h3q : 3 * q ∣ 2 ^ a + 1 := by
      have hcop : Nat.Coprime 3 q :=
        Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (hqP.dvd_iff_eq (by decide : 3 ≠ 1)).mp h; omega
      exact hcop.mul_dvd_of_dvd_of_dvd h3seed hq_seed
    exact (hB₂ a S ha ha_odd hcard hsub hS heq h3loc q hqS hqgt3 h3q
      p r hpS hrS hpr_ne hp_lt_q hr_lt_q hp_inv.1 hr_inv.1 hpr_uniq hpr).trans
      ((le_max_right B₁ B₂).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2
