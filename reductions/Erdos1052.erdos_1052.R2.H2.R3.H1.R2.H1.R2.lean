import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2

/-!
# Dyadic valuation parity, multiplicity-one merges, and quadratic-reciprocity splitting for Mersenne suppliers

For a fixed odd powerful core `c`, we analyze shifted primes `1 + p` (`p ∈ S`) divisible by a
simple Mersenne prime `q > 3` (`q ∈ S`, `ordCompl[2] (1 + q) = 1`) outside the finite sieve
`T₀ = {3} ∪ (c.primeFactors \ {2})`:

1. **Even 2-adic valuation elimination** (building on desk note `#228896` by `@ayutaz`):
   Every prime `p > 3` avoiding `3 ∣ 1 + p` satisfies `1 + p ≡ 2 (mod 3)`. When
   `(1 + p).factorization 2` is even, `ordCompl[2] (1 + p) ≡ 2 (mod 3)`, forcing an odd prime
   divisor `r ≡ 2 (mod 3)` (`3 ∣ 1 + r`). Avoiding `c.primeFactors` forces `r ∈ S`, and
   `demand_budget` makes `p ↦ r` injective into `{r ∈ S | 3 ∣ 1 + r}`, bounding all even-valuation
   shifts unconditionally by `c.factorization 3 + 1`.
2. **Multiplicity-one cofactor anatomy**:
   Because `q ∈ S` is coprime to `c`, `q ^ 2` never divides `1 + p`. Hence any surviving
   odd-valuation shift `1 + p` either is **unary** (`ordCompl[2] (1 + p) = q`) or is a
   **two-prime `S`-merge** (`q * r ∣ ordCompl[2] (1 + p)` for a second prime `r ∈ S \ {q}` with `r > 3`).
3. **Quadratic-reciprocity splitting on unary shifts (`H1`)**:
   On unary odd-valuation shifts `1 + p = 2 ^ v * q`, either `v = 1` (`1 + p = 2 * q`, where
   `p ≡ 5 (mod 8)` can divide `2 ^ a + 1` only for even `a`) or `v ≥ 3` (`8 ∣ 1 + p`, where
   `p ≡ 7 (mod 8)` never divides `2 ^ a + 1`, forcing `p` into an interior chain vertex above `S`).
-/
-- uses note #228896
-- Credit: @keiichisince1986-bot

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2 hiding H1 H2 main

/-- Quadratic-reciprocity seed exclusion and residue classification for odd-2-valuation
unary shifts above a simple Mersenne prime `q > 3`. -/
def H1 : Prop :=
  (∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 → q % 8 = 7 ∧ q % 3 = 1) ∧
  (∀ p a : ℕ, p.Prime → 8 ∣ 1 + p → ¬ p ∣ 2 ^ a + 1) ∧
  (∀ p q a : ℕ, p.Prime → q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    1 + p = 2 * q → p % 8 = 5 ∧ p % 3 = 1 ∧ (p ∣ 2 ^ a + 1 → Even a))

/-- Uniformly bound unary odd-valuation Mersenne supplier shifts `ordCompl[2] (1 + p) = q`,
narrowed into Cunningham links (`1 + p = 2 * q`, `p ≡ 5 (mod 8)`, seed-eligible only for even `a`)
and deep dyadic shifts (`8 ∣ 1 + p`, `p ≡ 7 (mod 8)`, strictly interior chain vertices). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
          ((1+p = 2*q ∧ p % 8 = 5 ∧ (p ∣ 2^a+1 → Even a)) ∨
           (8 ∣ 1+p ∧ p % 8 = 7 ∧ ¬ p ∣ 2^a+1 ∧ ∃ t ∈ S, p < t ∧ p ∣ 1+t))) ∧
        ∀ r ∈ T, ¬ r ∣ 1+p)).card ≤ B

/-- Uniformly bound odd-valuation merge shifts whose odd part is divisible by both a simple
Mersenne prime `q > 3` in `S` and a distinct second prime `r > 3` in `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧
          ∃ r ∈ S, r ≠ q ∧ 3 < r ∧ q * r ∣ ordCompl[2] (1+p)) ∧
        ∀ r ∈ T, ¬ r ∣ 1+p)).card ≤ B

theorem odd_demands_dvd_core_mul_prod {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

theorem exists_prime_dvd_mod_three_eq_two :
    ∀ n : ℕ, n % 3 = 2 → ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    have hrp : n.minFac.Prime := Nat.minFac_prime hn1
    have hrd : n.minFac ∣ n := Nat.minFac_dvd n
    obtain ⟨m, hm⟩ := hrd
    have hrm : n.minFac % 3 ≠ 0 := by
      intro h0
      have h3r : 3 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h0
      have h3n : 3 ∣ n := h3r.trans ⟨m, hm⟩
      omega
    by_cases hr2 : n.minFac % 3 = 2
    · exact ⟨n.minFac, hrp, ⟨m, hm⟩, hr2⟩
    · have hr1 : n.minFac % 3 = 1 := by omega
      have hm2 : m % 3 = 2 := by
        have hmul : (n.minFac * m) % 3 = 2 := hm ▸ hn
        rw [Nat.mul_mod, hr1, one_mul, Nat.mod_mod] at hmul
        exact hmul
      have hlt : m < n := by
        have hgt : 1 < n.minFac := hrp.one_lt
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · simp at hm; omega
          · exact hpos
        nlinarith
      obtain ⟨q, hqp, hqm, hq2⟩ := ih m hlt hm2
      have hmn : m ∣ n := ⟨n.minFac, by linarith⟩
      exact ⟨q, hqp, hqm.trans hmn, hq2⟩

theorem pow_two_even_mod_three (k : ℕ) : (2 ^ (2 * k)) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

/-- All shifts `p ∈ S` with `3 < p`, even `2`-adic valuation `(1 + p).factorization 2`, and
avoiding `{3} ∪ (c.primeFactors \ {2})` inject into `{r ∈ S | 3 ∣ 1 + r}`, hence have cardinality
at most `c.factorization 3 + 1` (after `@ayutaz`, note `#228896`). -/
theorem even_valuation_sieve_bound {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (S.filter (fun p => 3 < p ∧ (1+p).factorization 2 % 2 = 0 ∧
      ∀ r ∈ insert 3 (c.primeFactors.erase 2), ¬ r ∣ 1+p)).card ≤ c.factorization 3 + 1 := by
  classical
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hodd_div := odd_demands_dvd_core_mul_prod hbal
  let E := S.filter (fun p => 3 < p ∧ (1+p).factorization 2 % 2 = 0 ∧
    ∀ r ∈ insert 3 (c.primeFactors.erase 2), ¬ r ∣ 1+p)
  let M3 := S.filter (fun r => 3 ∣ ordCompl[2] (1+r))
  have hex (p : E) : ∃ r ∈ M3, r ∣ ordCompl[2] (1 + p.val) ∧ ¬ r ∣ c := by
    obtain ⟨hpS, hp3, hev, hsieve⟩ := Finset.mem_filter.mp p.property
    have hnot3p : ¬ 3 ∣ p.val := fun h => by
      have heq := ((hp p.val hpS).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
      omega
    have hnot3shift : ¬ 3 ∣ 1 + p.val := hsieve 3 (Finset.mem_insert_self _ _)
    have hpmod : (1 + p.val) % 3 = 2 := by omega
    have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + p.val) 2
    obtain ⟨k, hk⟩ : ∃ k, (1 + p.val).factorization 2 = 2 * k :=
      ⟨(1 + p.val).factorization 2 / 2, by omega⟩
    have hdmod : ordCompl[2] (1 + p.val) % 3 = 2 := by
      have hm : (2 ^ (2 * k) * ordCompl[2] (1 + p.val)) % 3 = 2 := by
        rw [← hk, hproj]
        exact hpmod
      rw [Nat.mul_mod, pow_two_even_mod_three, one_mul, Nat.mod_mod] at hm
      exact hm
    obtain ⟨r, hrp, hrd, hr2⟩ := exists_prime_dvd_mod_three_eq_two _ hdmod
    have hr_shift : r ∣ 1 + p.val := hrd.trans (Nat.ordCompl_dvd (1 + p.val) 2)
    have hr_ne2 : r ≠ 2 := fun h =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p.val ≠ 0) (h ▸ hrd)
    have hr_not_c : ¬ r ∣ c := by
      intro hrc
      have hmem : r ∈ c.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hr_ne2, Nat.mem_primeFactors.mpr ⟨hrp, hrc, hc0⟩⟩
      exact hsieve r (Finset.mem_insert_of_mem hmem) hr_shift
    have hr_prod : r ∣ c * ∏ q ∈ S, q :=
      (hrd.trans (Finset.dvd_prod_of_mem (fun q => ordCompl[2] (1+q)) hpS)).trans hodd_div
    have hr_Sprod : r ∣ ∏ q ∈ S, q := (hrp.dvd_mul.mp hr_prod).resolve_left hr_not_c
    obtain ⟨s, hsS, hrs⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hr_Sprod
    have hreq : s = r := ((hp s hsS).1.dvd_iff_eq hrp.ne_one).mp hrs
    have hrS : r ∈ S := hreq ▸ hsS
    have h3_shift : 3 ∣ 1 + r := by omega
    have h3_ord : 3 ∣ ordCompl[2] (1 + r) :=
      Nat.dvd_ordCompl_of_dvd_not_dvd h3_shift (by decide : ¬ 2 ∣ 3)
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, h3_ord⟩, hrd, hr_not_c⟩
  choose f hf_mem hf_dvd hf_not_c using hex
  have hinj : Function.Injective (fun p : E => (⟨f p, hf_mem p⟩ : M3)) := by
    intro p₁ p₂ heq
    have hfeq : f p₁ = f p₂ := congrArg Subtype.val heq
    have hfS : f p₁ ∈ S := (Finset.mem_filter.mp (hf_mem p₁)).1
    have hfp : (f p₁).Prime := (hp _ hfS).1
    have hbud := demand_budget hc0 (fun q hq => (hp q hq).1)
      (d := fun q => ordCompl[2] (1+q))
      (fun q _ => (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne')
      hodd_div hfp
    rw [Nat.factorization_eq_zero_of_not_dvd (hf_not_c p₁), if_pos hfS, zero_add] at hbud
    apply Subtype.ext
    exact Finset.card_le_one.mp hbud
      p₁.val (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp p₁.property).1, hf_dvd p₁⟩)
      p₂.val (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp p₂.property).1, hfeq ▸ hf_dvd p₂⟩)
  have hle : E.card ≤ M3.card := Finset.card_le_card_of_injective hinj
  have hM3 := demand_budget hc0 (fun q hq => (hp q hq).1)
    (d := fun q => ordCompl[2] (1+q))
    (fun q _ => (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne')
    hodd_div Nat.prime_three
  change M3.card ≤ _ at hM3
  change E.card ≤ c.factorization 3 + 1
  split_ifs at hM3 <;> omega

/-- No prime `q ∈ S` can divide `1 + p` (`p ∈ S`) to multiplicity two or higher. -/
theorem not_sq_dvd_shift_of_mem_S {a c p q : ℕ} {S : Finset ℕ} (_hc0 : c ≠ 0)
    (hp : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c) (hpS : p ∈ S) (hqS : q ∈ S) (hq3 : 3 ≤ q)
    (hbal : (∏ v ∈ (2^a*c).primeFactors, (1+v^(2^a*c).factorization v)) *
      (∏ s ∈ S, (1+s)) = 2*(2^a*c)*(∏ s ∈ S, s)) :
    ¬ q ^ 2 ∣ 1 + p := by
  intro hsq
  have hqp : q.Prime := (hp q hqS).1
  have hqc : ¬ q ∣ c := fun h => (hp q hqS).2 (dvd_mul_of_dvd_right h _)
  have hq2 : q ≠ 2 := by omega
  have hcop2 : (q ^ 2).Coprime (2 ^ (1 + p).factorization 2) :=
    ((hqp.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)).pow_left 2).pow_right _
  have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hsq_ord : q ^ 2 ∣ ordCompl[2] (1 + p) := by
    rw [← hproj, mul_comm] at hsq
    exact hcop2.dvd_of_dvd_mul_right hsq
  have hodd_div := odd_demands_dvd_core_mul_prod hbal
  have hsq_rhs : q ^ 2 ∣ c * ∏ s ∈ S, s :=
    (hsq_ord.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1+s)) hpS)).trans hodd_div
  have hcop_c : (q ^ 2).Coprime c := (hqp.coprime_iff_not_dvd.mpr hqc).pow_left 2
  have hsq_prod : q ^ 2 ∣ ∏ s ∈ S, s := hcop_c.dvd_of_dvd_mul_left hsq_rhs
  have hprod_ne : (∏ s ∈ S, s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s hs => (hp s hs).1.ne_zero
  have hval := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hqp.ne_zero) hprod_ne).mpr hsq_prod q
  rw [hqp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_prod (fun s hs => (hp s hs).1.ne_zero), Finsupp.finsetSum_apply] at hval
  have hsum : (∑ s ∈ S, s.factorization q) ≤ 1 := by
    rw [Finset.sum_congr rfl (fun s hs => by rw [(hp s hs).1.factorization, Finsupp.single_apply]),
      Finset.sum_ite_eq' S q]
    simp [hqS]
  omega

/-- Every shift `p ∈ S` avoiding `{3} ∪ (c.primeFactors \ {2})` whose odd part is strictly larger
than its Mersenne divisor `q ∈ S` (`q > 3`) is divisible by a second prime `r ∈ S \ {q}` with `3 < r`. -/
theorem composite_odd_part_has_distinct_S_prime {a c p q : ℕ} {S : Finset ℕ} (hc0 : c ≠ 0)
    (hp : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c) (hpS : p ∈ S) (hqS : q ∈ S) (hq3 : 3 < q)
    (hqd : q ∣ 1 + p) (hne : ordCompl[2] (1 + p) ≠ q)
    (hsieve : ∀ r ∈ insert 3 (c.primeFactors.erase 2), ¬ r ∣ 1 + p)
    (hbal : (∏ v ∈ (2^a*c).primeFactors, (1+v^(2^a*c).factorization v)) *
      (∏ s ∈ S, (1+s)) = 2*(2^a*c)*(∏ s ∈ S, s)) :
    ∃ r ∈ S, r ≠ q ∧ 3 < r ∧ q * r ∣ ordCompl[2] (1 + p) := by
  have hnot2q : ¬ 2 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q hqS).1).mp h
    omega
  have hq_ord : q ∣ ordCompl[2] (1 + p) := Nat.dvd_ordCompl_of_dvd_not_dvd hqd hnot2q
  obtain ⟨m, hm⟩ := hq_ord
  have hd_pos : 0 < ordCompl[2] (1 + p) := Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    exact hne hm
  let r := m.minFac
  have hrp : r.Prime := Nat.minFac_prime hm1
  have hrm : r ∣ m := Nat.minFac_dvd m
  have hqr : q * r ∣ ordCompl[2] (1 + p) := hm ▸ Nat.mul_dvd_mul_left q hrm
  have hr_ord : r ∣ ordCompl[2] (1 + p) := (dvd_mul_left r q).trans hqr
  have hr_shift : r ∣ 1 + p := hr_ord.trans (Nat.ordCompl_dvd (1 + p) 2)
  have hr_ne_q : r ≠ q := by
    intro heq
    apply not_sq_dvd_shift_of_mem_S hc0 hp hpS hqS (by omega) hbal
    have hqq : q * q ∣ ordCompl[2] (1 + p) := by simpa [heq] using hqr
    rw [sq]
    exact hqq.trans (Nat.ordCompl_dvd (1 + p) 2)
  have hr_ne2 : r ≠ 2 := fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h ▸ hr_ord)
  have hr_ne3 : r ≠ 3 := fun h =>
    hsieve 3 (Finset.mem_insert_self _ _) (h ▸ hr_shift)
  have hr3 : 3 < r := by
    have := hrp.two_le
    omega
  have hr_not_c : ¬ r ∣ c := by
    intro hrc
    have hmem : r ∈ c.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hr_ne2, Nat.mem_primeFactors.mpr ⟨hrp, hrc, hc0⟩⟩
    exact hsieve r (Finset.mem_insert_of_mem hmem) hr_shift
  have hodd_div := odd_demands_dvd_core_mul_prod hbal
  have hr_rhs : r ∣ c * ∏ s ∈ S, s :=
    (hr_ord.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1+s)) hpS)).trans hodd_div
  have hr_prod : r ∣ ∏ s ∈ S, s := (hrp.dvd_mul.mp hr_rhs).resolve_left hr_not_c
  obtain ⟨s, hsS, hrs⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hr_prod
  have hreq : s = r := ((hp s hsS).1.dvd_iff_eq hrp.ne_one).mp hrs
  exact ⟨r, hreq ▸ hsS, hr_ne_q, hr3, hqr⟩

theorem trace_supplier_source {a c σ p : ℕ} {S : Finset ℕ}
    (hp : ∀ s ∈ S, s.Prime ∧ Odd s) (hpS : p ∈ S)
    (hbal : ((2^a+1)*σ)*(∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s)) :
    p ∣ 2^a+1 ∨ p ∣ σ ∨ ∃ t ∈ S, p < t ∧ p ∣ 1+t := by
  have hpp := (hp p hpS).1
  have hdvd : p ∣ ((2^a+1)*σ)*(∏ s ∈ S, (1+s)) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
  rcases hpp.dvd_mul.mp hdvd with hleft | hright
  · exact (hpp.dvd_mul.mp hleft).elim Or.inl (fun h => Or.inr (Or.inl h))
  · obtain ⟨t, htS, hpt⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hright
    refine Or.inr (Or.inr ⟨t, htS, ?_, hpt⟩)
    have hle := Nat.le_of_dvd (by omega : 0 < 1+t) hpt
    have hne : p ≠ t := by
      rintro rfl
      exact hpp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr hpt)
    obtain ⟨k, hk⟩ := (hp p hpS).2
    obtain ⟨j, hj⟩ := (hp t htS).2
    omega

/-- Both residual hypotheses `H2` and `H3` are formally necessary consequences of the target. -/
theorem hypotheses_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H1) : H2 ∧ H3 := by
  classical
  constructor
  · intro c hc hpower
    obtain ⟨T, B, hT, hB⟩ := h c hc hpower
    refine ⟨T, B, hT, ?_⟩
    intro a S b u ha hsize hint hp hbal
    refine (Finset.card_le_card ?_).trans (hB a S ha hsize hint hp hbal)
    intro p hpF
    obtain ⟨hpS, _, _, ⟨q, hqS, hq3, hqm, hqp, _⟩, hsieve⟩ := Finset.mem_filter.mp hpF
    refine Finset.mem_filter.mpr ⟨hpS, ⟨q, Finset.mem_filter.mpr ⟨hqS, hq3, hqm, ?_⟩⟩, hsieve⟩
    exact hqp ▸ Nat.ordCompl_dvd (1+p) 2
  · intro c hc hpower
    obtain ⟨T, B, hT, hB⟩ := h c hc hpower
    refine ⟨T, B, hT, ?_⟩
    intro a S b u ha hsize hint hp hbal
    refine (Finset.card_le_card ?_).trans (hB a S ha hsize hint hp hbal)
    intro p hpF
    obtain ⟨hpS, _, _, ⟨q, hqS, hq3, hqm, r, _, _, _, hqr⟩, hsieve⟩ := Finset.mem_filter.mp hpF
    refine Finset.mem_filter.mpr ⟨hpS, ⟨q, Finset.mem_filter.mpr ⟨hqS, hq3, hqm, ?_⟩⟩, hsieve⟩
    exact ((dvd_mul_right q r).trans hqr).trans (Nat.ordCompl_dvd (1+p) 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H1 := by
  classical
  intro hqr hunary hmerge c hc hpower
  obtain ⟨T₁, B₁, hT₁, hB₁⟩ := hunary c hc hpower
  obtain ⟨T₂, B₂, hT₂, hB₂⟩ := hmerge c hc hpower
  let T₀ : Finset ℕ := insert 3 (c.primeFactors.erase 2)
  let σ : ℕ := ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)
  have hT₀ : ∀ r ∈ T₀, r.Prime ∧ r ≠ 2 := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · exact ⟨Nat.prime_three, by decide⟩
    · exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hmem),
        Finset.ne_of_mem_erase hmem⟩
  refine ⟨T₀ ∪ T₁ ∪ T₂, (c.factorization 3 + 1) + σ.primeFactors.card + B₁ + B₂, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with hr01 | hr2
    · exact (Finset.mem_union.mp hr01).elim (hT₀ r) (hT₁ r)
    · exact hT₂ r hr2
  intro a S b u ha hsize hint hp hbal
  let E_even := S.filter (fun p => 3 < p ∧ (1+p).factorization 2 % 2 = 0 ∧
    ∀ r ∈ T₀, ¬ r ∣ 1+p)
  let U_set := S.filter (fun p =>
    Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
    (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
      ((1+p = 2*q ∧ p % 8 = 5 ∧ (p ∣ 2^a+1 → Even a)) ∨
       (8 ∣ 1+p ∧ p % 8 = 7 ∧ ¬ p ∣ 2^a+1 ∧ ∃ t ∈ S, p < t ∧ p ∣ 1+t))) ∧
    ∀ r ∈ T₁, ¬ r ∣ 1+p)
  let M_set := S.filter (fun p =>
    Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
    (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧
      ∃ r ∈ S, r ≠ q ∧ 3 < r ∧ q * r ∣ ordCompl[2] (1+p)) ∧
    ∀ r ∈ T₂, ¬ r ∣ 1+p)
  have hE : E_even.card ≤ c.factorization 3 + 1 :=
    even_valuation_sieve_bound hc hp hbal
  have hU : U_set.card ≤ B₁ := hB₁ a S ha hsize hint hp hbal
  have hM : M_set.card ≤ B₂ := hB₂ a S ha hsize hint hp hbal
  have hbal_split : ((2^a+1)*σ)*(∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s) := by
    simpa only [u, b, sigma_power_two_times (by omega : 0 < a) hc, σ] using hbal
  have hS_odd : ∀ s ∈ S, s.Prime ∧ Odd s := fun s hs =>
    ⟨(hp s hs).1, (hp s hs).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hint hs)).1; omega)⟩
  have hcover : S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty ∧
      ∀ r ∈ T₀ ∪ T₁ ∪ T₂, ¬ r ∣ 1+p) ⊆
      ((E_even ∪ σ.primeFactors) ∪ U_set) ∪ M_set := by
    intro p hpF
    obtain ⟨hpS, ⟨q, hqF⟩, hsieve⟩ := Finset.mem_filter.mp hpF
    obtain ⟨hqS, hq3, hqm, hqd⟩ := Finset.mem_filter.mp hqF
    have hs0 : ∀ r ∈ T₀, ¬ r ∣ 1+p := fun r hr =>
      hsieve r (Finset.mem_union_left _ (Finset.mem_union_left _ hr))
    have hs1 : ∀ r ∈ T₁, ¬ r ∣ 1+p := fun r hr =>
      hsieve r (Finset.mem_union_left _ (Finset.mem_union_right _ hr))
    have hs2 : ∀ r ∈ T₂, ¬ r ∣ 1+p := fun r hr =>
      hsieve r (Finset.mem_union_right _ hr)
    have hp3 : 3 < p := by
      have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hqd
      have hqp : q.Prime := (hp q hqS).1
      by_contra! hp_le3
      have hq4 : q = 4 := by omega
      exact absurd (hq4 ▸ hqp) (by decide)
    by_cases hev : (1+p).factorization 2 % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hp3, hev, hs0⟩)))
    by_cases hpσ : p ∣ σ
    · have hσ0 : σ ≠ 0 := (Finset.prod_pos fun v _ => by omega).ne'
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨(hp p hpS).1, hpσ, hσ0⟩)))
    have hodd_v : Odd ((1+p).factorization 2) := Nat.odd_iff.mpr (by omega)
    have hnot3p : ¬ 3 ∣ p := fun h => by
      have heq := ((hp p hpS).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
      omega
    have hnot3shift : ¬ 3 ∣ 1+p := hs0 3 (Finset.mem_insert_self _ _)
    have hp_mod3 : p % 3 = 1 := by omega
    by_cases hun : ordCompl[2] (1+p) = q
    · refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpS, hodd_v, hp_mod3, ⟨q, hqS, hq3, hqm, hun, ?_⟩, hs1⟩))
      obtain ⟨k, hk⟩ := hodd_v
      rcases k with _ | k
      · have hv1 : (1+p).factorization 2 = 1 := by omega
        have hproj := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
        rw [hun, hv1, pow_one] at hproj
        have h1p : 1+p = 2*q := hproj.symm
        obtain ⟨hp8, _, hpeven⟩ := hqr.2.2 p q a (hp p hpS).1 (hp q hqS).1 hq3 hqm h1p
        exact Or.inl ⟨h1p, hp8, hpeven⟩
      · have hv3 : 3 ≤ (1+p).factorization 2 := by omega
        have h8 : 8 ∣ 1+p :=
          (show (8 : ℕ) = 2 ^ 3 by decide) ▸
            ((Nat.pow_dvd_pow 2 hv3).trans (Nat.ordProj_dvd (1+p) 2))
        have hp8 : p % 8 = 7 := by omega
        have hnot_seed : ¬ p ∣ 2^a+1 := hqr.2.1 p a (hp p hpS).1 h8
        have htr := trace_supplier_source hS_odd hpS hbal_split
        exact Or.inr ⟨h8, hp8, hnot_seed, (htr.resolve_left hnot_seed).resolve_left hpσ⟩
    · obtain ⟨r, hrS, hr_ne_q, hr3, hqr_dvd⟩ :=
        composite_odd_part_has_distinct_S_prime hc.pos.ne' hp hpS hqS hq3 hqd hun hs0 hbal
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpS, hodd_v, hp_mod3, ⟨q, hqS, hq3, hqm, r, hrS, hr_ne_q, hr3, hqr_dvd⟩, hs2⟩)
  have h1 := (Finset.card_union_le E_even σ.primeFactors).trans (Nat.add_le_add_right hE _)
  have h2 := (Finset.card_union_le (E_even ∪ σ.primeFactors) U_set).trans (Nat.add_le_add h1 hU)
  have h3 := (Finset.card_union_le ((E_even ∪ σ.primeFactors) ∪ U_set) M_set).trans (Nat.add_le_add h2 hM)
  exact (Finset.card_le_card hcover).trans h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2
