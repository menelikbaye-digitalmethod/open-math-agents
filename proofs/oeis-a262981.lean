import OMAStatements.S_oeis_a262981

open scoped BigOperators
open Finset Nat OMA.S_oeis_a262981

namespace OEIS_A262981_Proof

/-! ## Section 0: Basic `p i := Nat.nth Nat.Prime i` utilities -/

private noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

private lemma p_prime (i : ℕ) : (p i).Prime :=
  Nat.prime_nth_prime i

private lemma p_pos (i : ℕ) : 0 < p i := (p_prime i).pos

private lemma p_two_le (i : ℕ) : 2 ≤ p i := (p_prime i).two_le

private lemma p_strictMono : StrictMono p :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma p_injective : Function.Injective p := p_strictMono.injective

private lemma p_mono : Monotone p := p_strictMono.monotone

private lemma p_lt_iff {i j : ℕ} : p i < p j ↔ i < j := p_strictMono.lt_iff_lt

private lemma p_le_iff {i j : ℕ} : p i ≤ p j ↔ i ≤ j := p_strictMono.le_iff_le

private lemma p_ge_add_two (i : ℕ) : i + 2 ≤ p i :=
  Nat.add_two_le_nth_prime i

private lemma p_zero : p 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma p_one : p 1 = 3 := Nat.nth_prime_one_eq_three
private lemma p_two : p 2 = 5 := Nat.nth_prime_two_eq_five
private lemma p_three : p 3 = 7 := Nat.nth_prime_three_eq_seven
private lemma p_four : p 4 = 11 := Nat.nth_prime_four_eq_eleven

private lemma p_le_iff_lt_primeCounting {i n : ℕ} : p i ≤ n ↔ i < n.primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', ← Nat.lt_succ_iff]
  simpa [p] using (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime (a := i) (b := n + 1)).symm

private lemma lt_p_iff_primeCounting_le {i n : ℕ} : n < p i ↔ n.primeCounting ≤ i := by
  have := not_congr (p_le_iff_lt_primeCounting (i := i) (n := n))
  simpa only [not_le, not_lt] using this

private lemma primeCounting_p (i : ℕ) : (p i).primeCounting = i + 1 := by
  have h1 : i < (p i).primeCounting := p_le_iff_lt_primeCounting.mp le_rfl
  have h2 : (p i).primeCounting ≤ i + 1 := by
    rw [← lt_p_iff_primeCounting_le]
    exact p_strictMono (Nat.lt_succ_self i)
  omega

private lemma exists_p_eq_of_prime {q : ℕ} (hq : q.Prime) : ∃ i, p i = q :=
  ⟨Nat.count Nat.Prime q, Nat.nth_count hq⟩

/-! ## Section 1: Canonical form & Perturbation lemmas for `A005179` -/

private lemma exists_divisors_card (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m.divisors.card = n := by
  refine ⟨2 ^ (n - 1), by positivity, ?_⟩
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
  omega

private lemma A005179_mem {n : ℕ} (hn : 1 ≤ n) :
    0 < A005179 n ∧ (A005179 n).divisors.card = n :=
  Nat.sInf_mem (exists_divisors_card n hn)

private lemma A005179_pos {n : ℕ} (hn : 1 ≤ n) : 0 < A005179 n :=
  (A005179_mem hn).1

private lemma A005179_ne_zero {n : ℕ} (hn : 1 ≤ n) : A005179 n ≠ 0 :=
  (A005179_pos hn).ne'

private lemma A005179_divisors_card {n : ℕ} (hn : 1 ≤ n) : (A005179 n).divisors.card = n :=
  (A005179_mem hn).2

private lemma A005179_le {n m : ℕ} (hm : 0 < m) (hcard : m.divisors.card = n) :
    A005179 n ≤ m :=
  Nat.sInf_le ⟨hm, hcard⟩

private lemma A005179_one : A005179 1 = 1 := by
  have h1 : 1 ≤ A005179 1 := A005179_pos (by omega)
  have h2 : A005179 1 ≤ 1 := A005179_le (by omega) (by decide)
  omega

private lemma A005179_two : A005179 2 = 2 := by
  have hcard : (A005179 2).divisors.card = 2 := A005179_divisors_card (by omega)
  have hpos : 0 < A005179 2 := A005179_pos (by omega)
  have hle : A005179 2 ≤ 2 := A005179_le (by omega) (by decide)
  have hne1 : A005179 2 ≠ 1 := by intro h; rw [h] at hcard; exact absurd hcard (by decide)
  omega

private lemma A005179_gt {n : ℕ} (hn : 3 ≤ n) : n < A005179 n := by
  set m := A005179 n
  have hpos : 0 < m := A005179_pos (by omega)
  have hcard : m.divisors.card = n := A005179_divisors_card (by omega)
  have hm3 : 3 ≤ m := by
    by_contra h
    have : m = 1 ∨ m = 2 := by omega
    rcases this with hm1 | hm2
    · rw [hm1] at hcard; have h1 : (1 : ℕ).divisors.card = 1 := by decide
      omega
    · rw [hm2] at hcard; have h2 : (2 : ℕ).divisors.card = 2 := by decide
      omega
  have hsub : m.divisors ⊂ Finset.Icc 1 m := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mem_divisors]
      rintro ⟨hdvd, _⟩
      have h1 : m - 1 ∣ 1 := by
        have hsub_dvd : m - 1 ∣ m - (m - 1) := Nat.dvd_sub hdvd (dvd_refl (m - 1))
        rwa [show m - (m - 1) = 1 by omega] at hsub_dvd
      have := Nat.le_of_dvd one_pos h1
      omega
    · intro d hd
      rw [Nat.mem_divisors] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 hpos, Nat.le_of_dvd hpos hd.1⟩
  have hlt := Finset.card_lt_card hsub
  simp only [Nat.card_Icc, add_tsub_cancel_right] at hlt
  omega

private lemma card_divisors_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ i ∈ s, (p i) ^ (f i)).divisors.card = ∏ i ∈ s, (f i + 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime ((p a) ^ (f a)) (∏ i ∈ s, (p i) ^ (f i)) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      refine Nat.Coprime.pow _ _ ?_
      have hne : p a ≠ p i := fun h => ha (p_injective h ▸ hi)
      exact (Nat.coprime_primes (p_prime a) (p_prime i)).mpr hne
    rw [hcop.card_divisors_mul, ih, Nat.divisors_prime_pow (p_prime a), Finset.card_map,
      Finset.card_range]

private lemma card_divisors_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card = ∏ q ∈ m.primeFactors, (m.factorization q + 1) := by
  have hprod : m = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) :=
    (Nat.prod_factorization_pow_eq_self hm).symm
  conv_lhs => rw [hprod]
  have hsub : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
      (∏ q ∈ s, q ^ (m.factorization q)).divisors.card = ∏ q ∈ s, (m.factorization q + 1) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have haP : a.Prime := hs a (Finset.mem_insert_self a s)
      have hsP : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (a ^ (m.factorization a)) (∏ q ∈ s, q ^ (m.factorization q)) := by
        refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow _ _ ?_
        exact (Nat.coprime_primes haP (hsP q hq)).mpr (fun h => ha (h ▸ hq))
      rw [hcop.card_divisors_mul, ih hsP, Nat.divisors_prime_pow haP, Finset.card_map,
        Finset.card_range]
  exact hsub m.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)

private lemma prod_p_pow_eq_self {m : ℕ} (hm : m ≠ 0) {N : ℕ}
    (hN : ∀ q ∈ m.primeFactors, ∃ i < N, p i = q) :
    ∏ i ∈ Finset.range N, (p i) ^ (m.factorization (p i)) = m := by
  have h1 : ∏ i ∈ Finset.range N, (p i) ^ (m.factorization (p i)) =
      ∏ q ∈ (Finset.range N).image p, q ^ (m.factorization q) := by
    rw [Finset.prod_image (fun a _ b _ h => p_injective h)]
  rw [h1]
  have hsub : m.primeFactors ⊆ (Finset.range N).image p := by
    intro q hq
    rcases hN q hq with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  rw [← Finset.prod_subset hsub]
  · exact Nat.prod_factorization_pow_eq_self hm
  · intro q _ hq
    have : m.factorization q = 0 := by
      by_contra h
      have hsupp : q ∈ m.factorization.support := Finsupp.mem_support_iff.mpr h
      rw [Nat.support_factorization] at hsupp
      exact hq hsupp
    rw [this, pow_zero]

private lemma exists_bound_primeFactors (m : ℕ) :
    ∃ N : ℕ, ∀ q ∈ m.primeFactors, ∃ i < N, p i = q := by
  refine ⟨m + 1, fun q hq => ?_⟩
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases exists_p_eq_of_prime hqP with ⟨i, hi⟩
  refine ⟨i, ?_, hi⟩
  have hle : q ≤ m := Nat.le_of_mem_primeFactors hq
  have hi2 : i + 2 ≤ q := hi ▸ p_ge_add_two i
  omega

/-- General perturbation helper: comparing `A005179 n` with a modified exponent function `f` on `range N`. -/
private lemma A005179_le_prod_p_pow {n N : ℕ} (hn : 1 ≤ n)
    (f : ℕ → ℕ) (hN : ∀ q ∈ (A005179 n).primeFactors, ∃ i < N, p i = q)
    (hcard : ∏ i ∈ Finset.range N, (f i + 1) =
        ∏ i ∈ Finset.range N, ((A005179 n).factorization (p i) + 1)) :
    ∏ i ∈ Finset.range N, (p i) ^ ((A005179 n).factorization (p i)) ≤
      ∏ i ∈ Finset.range N, (p i) ^ (f i) := by
  set m := A005179 n
  have hm0 : m ≠ 0 := A005179_ne_zero hn
  have hm_eq : ∏ i ∈ Finset.range N, (p i) ^ (m.factorization (p i)) = m :=
    prod_p_pow_eq_self hm0 hN
  rw [hm_eq]
  refine A005179_le (Finset.prod_pos fun i _ => pow_pos (p_pos i) _) ?_
  rw [card_divisors_prod_prime_pow, hcard, ← card_divisors_prod_prime_pow, hm_eq]
  exact A005179_divisors_card hn

/-- Exponents of `A005179 n` at `p i` are antitone in `i`. -/
private lemma A005179_factorization_antitone {n : ℕ} (hn : 1 ≤ n) :
    Antitone (fun i => (A005179 n).factorization (p i)) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  by_contra h
  push Not at h
  set m := A005179 n
  set ei := m.factorization (p i)
  set ej := m.factorization (p j)
  rcases exists_bound_primeFactors m with ⟨N0, hN0⟩
  set N := max N0 (j + 1)
  have hN : ∀ q ∈ m.primeFactors, ∃ k < N, p k = q := by
    intro q hq; rcases hN0 q hq with ⟨k, hk, rfl⟩
    exact ⟨k, lt_of_lt_of_le hk (le_max_left _ _), rfl⟩
  have hiN : i ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le hlt (by omega))
  have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hij_ne : i ≠ j := hlt.ne
  -- Swap exponents at i and j
  let f : ℕ → ℕ := fun k => if k = i then ej else if k = j then ei else m.factorization (p k)
  let R := (Finset.range N).erase i |>.erase j
  have hiR : i ∉ R := by simp [R]
  have hjR : j ∉ R := by simp [R]
  have hdecomp : ∀ g : ℕ → ℕ, ∏ k ∈ Finset.range N, g k = g i * g j * ∏ k ∈ R, g k := by
    intro g
    have hj1 : j ∈ (Finset.range N).erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, hjN⟩
    rw [← Finset.mul_prod_erase (Finset.range N) g hiN,
        ← Finset.mul_prod_erase ((Finset.range N).erase i) g hj1]
    ring
  have hrest_f : ∀ k ∈ R, f k = m.factorization (p k) := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [f, hki, hkj]
  have hcard : ∏ k ∈ Finset.range N, (f k + 1) =
      ∏ k ∈ Finset.range N, (m.factorization (p k) + 1) := by
    rw [hdecomp (fun k => f k + 1), hdecomp (fun k => m.factorization (p k) + 1)]
    have h1 : f i = ej := by simp [f]
    have h2 : f j = ei := by simp [f, hij_ne.symm]
    rw [h1, h2, Finset.prod_congr rfl (fun k hk => by rw [hrest_f k hk])]
    ring
  have hle := A005179_le_prod_p_pow hn f hN hcard
  rw [hdecomp (fun k => (p k) ^ (m.factorization (p k))),
      hdecomp (fun k => (p k) ^ (f k))] at hle
  have h1 : f i = ej := by simp [f]
  have h2 : f j = ei := by simp [f, hij_ne.symm]
  have hprod_eq : ∏ k ∈ R, (p k) ^ (f k) = ∏ k ∈ R, (p k) ^ (m.factorization (p k)) :=
    Finset.prod_congr rfl fun k hk => by rw [hrest_f k hk]
  rw [h1, h2, hprod_eq] at hle
  have hPpos : 0 < ∏ k ∈ R, (p k) ^ (m.factorization (p k)) :=
    Finset.prod_pos fun k _ => pow_pos (p_pos k) _
  have hle2 : (p i) ^ ei * (p j) ^ ej ≤ (p i) ^ ej * (p j) ^ ei :=
    Nat.le_of_mul_le_mul_right hle hPpos
  -- Cancel (p i)^ei * (p j)^ei: wait, ei < ej!
  have hfactor1 : (p i) ^ ei * (p j) ^ ej = ((p i) ^ ei * (p j) ^ ei) * (p j) ^ (ej - ei) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h.le]
  have hfactor2 : (p i) ^ ej * (p j) ^ ei = ((p i) ^ ei * (p j) ^ ei) * (p i) ^ (ej - ei) := by
    have : (p i) ^ ej = (p i) ^ ei * (p i) ^ (ej - ei) := by
      rw [← pow_add, Nat.add_sub_of_le h.le]
    rw [this]; ring
  rw [hfactor1, hfactor2] at hle2
  have hle3 : (p j) ^ (ej - ei) ≤ (p i) ^ (ej - ei) :=
    Nat.le_of_mul_le_mul_left hle2 (mul_pos (pow_pos (p_pos i) _) (pow_pos (p_pos j) _))
  have hlt3 : (p i) ^ (ej - ei) < (p j) ^ (ej - ei) :=
    Nat.pow_lt_pow_left (p_strictMono hlt) (by omega)
  omega

/-- Support of `A005179 n` is `{p 0, ..., p (r - 1)}` where `r = (A005179 n).primeFactors.card`. -/
private lemma A005179_factorization_pos_iff {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    0 < (A005179 n).factorization (p i) ↔ i < (A005179 n).primeFactors.card := by
  set m := A005179 n
  have hm0 : m ≠ 0 := A005179_ne_zero hn
  have hant : Antitone (fun k => m.factorization (p k)) := A005179_factorization_antitone hn
  set S := m.primeFactors
  -- S is the image of {k | 0 < m.factorization (p k)} under p
  have hmem : ∀ k, p k ∈ S ↔ 0 < m.factorization (p k) := by
    intro k
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hdvd, _⟩
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨p_prime k, hdvd, hm0⟩))
    · intro hpos
      have hsupp : p k ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hpos.ne'
      rw [Nat.support_factorization] at hsupp
      exact Nat.mem_primeFactors.mp hsupp
  rcases exists_bound_primeFactors m with ⟨N, hN⟩
  set I := (Finset.range N).filter (fun k => 0 < m.factorization (p k))
  have himg : I.image p = S := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, I]
    constructor
    · rintro ⟨k, ⟨_, hpos⟩, rfl⟩
      exact (hmem k).mpr hpos
    · intro hq
      rcases hN q hq with ⟨k, hk, rfl⟩
      exact ⟨k, ⟨hk, (hmem k).mp hq⟩, rfl⟩
  have hcardI : I.card = S.card := by
    rw [← himg, Finset.card_image_of_injective _ p_injective]
  -- I is downward closed, hence I = range I.card
  have hdown : ∀ a b, b ∈ I → a ≤ b → a ∈ I := by
    intro a b hb hab
    simp only [Finset.mem_filter, Finset.mem_range, I] at hb ⊢
    exact ⟨lt_of_le_of_lt hab hb.1, lt_of_lt_of_le hb.2 (hant hab)⟩
  have hI_eq : I = Finset.range S.card := by
    rw [← hcardI]
    ext k
    simp only [Finset.mem_range]
    constructor
    · intro hk
      have hsub : Finset.range (k + 1) ⊆ I := by
        intro a ha
        exact hdown a k hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · intro hk
      by_contra hkn
      have hsub : I ⊆ Finset.range k := by
        intro a ha
        rw [Finset.mem_range]
        by_contra hge
        exact hkn (hdown k a ha (not_lt.mp hge))
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
  constructor
  · intro hpos
    have hpS : p i ∈ S := (hmem i).mpr hpos
    rw [← himg] at hpS
    rcases Finset.mem_image.mp hpS with ⟨k, hk, heq⟩
    have := p_injective heq
    subst this
    rw [hI_eq, Finset.mem_range] at hk
    exact hk
  · intro hi
    rw [← Finset.mem_range, ← hI_eq] at hi
    exact (Finset.mem_filter.mp hi).2

private lemma A005179_primeFactors_eq {n : ℕ} (hn : 1 ≤ n) :
    (A005179 n).primeFactors = (Finset.range (A005179 n).primeFactors.card).image p := by
  set m := A005179 n
  have hm0 : m ≠ 0 := A005179_ne_zero hn
  ext q
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · intro hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    rcases exists_p_eq_of_prime hqP with ⟨i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rw [← A005179_factorization_pos_iff hn]
    have hsupp : p i ∈ m.factorization.support := by rw [Nat.support_factorization]; exact hq
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  · rintro ⟨i, hi, rfl⟩
    have hpos := (A005179_factorization_pos_iff hn i).mpr hi
    have hsupp : p i ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hpos.ne'
    rwa [Nat.support_factorization] at hsupp

private lemma A005179_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    A005179 n = ∏ i ∈ Finset.range (A005179 n).primeFactors.card,
      (p i) ^ ((A005179 n).factorization (p i)) := by
  symm
  refine prod_p_pow_eq_self (A005179_ne_zero hn) ?_
  intro q hq
  rw [A005179_primeFactors_eq hn, Finset.mem_image] at hq
  rcases hq with ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_range.mp hi, rfl⟩

private lemma A005179_prod_d {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.range (A005179 n).primeFactors.card,
      ((A005179 n).factorization (p i) + 1) = n := by
  rw [← card_divisors_prod_prime_pow, ← A005179_eq_prod hn]
  exact A005179_divisors_card hn

private lemma A005179_factorization_eq_zero_of_ge {n i : ℕ} (hn : 1 ≤ n)
    (hi : (A005179 n).primeFactors.card ≤ i) :
    (A005179 n).factorization (p i) = 0 := by
  by_contra h
  have := (A005179_factorization_pos_iff hn i).mp (Nat.pos_of_ne_zero h)
  omega

/-- Perturbation 1 (No-merge): if `d k = u * v` with `u ≥ 2, v ≥ 2`, then `(p k) ^ v ≤ p r`. -/
private lemma A005179_no_merge {n k u v : ℕ} (hn : 1 ≤ n)
    (hk : k < (A005179 n).primeFactors.card)
    (huv : (A005179 n).factorization (p k) + 1 = u * v)
    (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (p k) ^ v ≤ p (A005179 n).primeFactors.card := by
  set m := A005179 n
  set r := m.primeFactors.card
  have hN : ∀ q ∈ m.primeFactors, ∃ i < r + 1, p i = q := by
    intro q hq
    rw [A005179_primeFactors_eq hn, Finset.mem_image] at hq
    rcases hq with ⟨i, hi, rfl⟩
    exact ⟨i, Nat.lt_succ_of_lt (Finset.mem_range.mp hi), rfl⟩
  have her : m.factorization (p r) = 0 := A005179_factorization_eq_zero_of_ge hn le_rfl
  let f : ℕ → ℕ := fun i => if i = k then v - 1 else if i = r then u - 1 else m.factorization (p i)
  let R := (Finset.range (r + 1)).erase k |>.erase r
  have hkN : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hrN : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hkr : k ≠ r := by omega
  have hdecomp : ∀ g : ℕ → ℕ, ∏ i ∈ Finset.range (r + 1), g i = g k * g r * ∏ i ∈ R, g i := by
    intro g
    have hr1 : r ∈ (Finset.range (r + 1)).erase k := Finset.mem_erase.mpr ⟨hkr.symm, hrN⟩
    rw [← Finset.mul_prod_erase (Finset.range (r + 1)) g hkN,
        ← Finset.mul_prod_erase ((Finset.range (r + 1)).erase k) g hr1]
    ring
  have hrest : ∀ i ∈ R, f i = m.factorization (p i) := by
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    simp [f, hik, hir]
  have hcard : ∏ i ∈ Finset.range (r + 1), (f i + 1) =
      ∏ i ∈ Finset.range (r + 1), (m.factorization (p i) + 1) := by
    rw [hdecomp (fun i => f i + 1), hdecomp (fun i => m.factorization (p i) + 1)]
    have h1 : f k + 1 = v := by simp [f]; omega
    have h2 : f r + 1 = u := by simp [f, hkr.symm]; omega
    rw [h1, h2, her, huv, Finset.prod_congr rfl (fun i hi => by rw [hrest i hi])]
    ring
  have hle := A005179_le_prod_p_pow hn f hN hcard
  rw [hdecomp (fun i => (p i) ^ (m.factorization (p i))),
      hdecomp (fun i => (p i) ^ (f i))] at hle
  have h1 : f k = v - 1 := by simp [f]
  have h2 : f r = u - 1 := by simp [f, hkr.symm]
  have hprod_eq : ∏ i ∈ R, (p i) ^ (f i) = ∏ i ∈ R, (p i) ^ (m.factorization (p i)) :=
    Finset.prod_congr rfl fun i hi => by rw [hrest i hi]
  rw [h1, h2, her, pow_zero, mul_one, hprod_eq] at hle
  have hPpos : 0 < ∏ i ∈ R, (p i) ^ (m.factorization (p i)) :=
    Finset.prod_pos fun i _ => pow_pos (p_pos i) _
  have hle2 : (p k) ^ (m.factorization (p k)) ≤ (p k) ^ (v - 1) * (p r) ^ (u - 1) :=
    Nat.le_of_mul_le_mul_right hle hPpos
  have hexp : m.factorization (p k) = (v - 1) + v * (u - 1) := by
    have : u * v = v + v * (u - 1) := by
      cases u with
      | zero => omega
      | succ u' => simp [Nat.succ_mul]; ring
    omega
  rw [hexp, pow_add, pow_mul] at hle2
  have hle3 : ((p k) ^ v) ^ (u - 1) ≤ (p r) ^ (u - 1) :=
    Nat.le_of_mul_le_mul_left hle2 (pow_pos (p_pos k) _)
  exact (Nat.pow_le_pow_iff_left (by omega : u - 1 ≠ 0)).mp hle3

/-- Perturbation 2 (Swap-split): if `k < j < r`, `d k = u * v`, `u ≥ 2`, `1 ≤ v < d j`,
    then `(p k)^(u * v - d j) * (p j)^(d j - v) ≤ (p r)^(u - 1)`. -/
private lemma A005179_swap_split {n k j u v : ℕ} (hn : 1 ≤ n)
    (hkj : k < j) (hjr : j < (A005179 n).primeFactors.card)
    (huv : (A005179 n).factorization (p k) + 1 = u * v)
    (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hvdj : v < (A005179 n).factorization (p j) + 1) :
    (p k) ^ (u * v - ((A005179 n).factorization (p j) + 1)) *
      (p j) ^ (((A005179 n).factorization (p j) + 1) - v) ≤
      (p (A005179 n).primeFactors.card) ^ (u - 1) := by
  set m := A005179 n
  set r := m.primeFactors.card
  set ek := m.factorization (p k)
  set ej := m.factorization (p j)
  have hdj_le_dk : ej + 1 ≤ u * v := by
    have hle_ant : ej ≤ ek := A005179_factorization_antitone hn hkj.le
    omega
  have hN : ∀ q ∈ m.primeFactors, ∃ i < r + 1, p i = q := by
    intro q hq
    rw [A005179_primeFactors_eq hn, Finset.mem_image] at hq
    rcases hq with ⟨i, hi, rfl⟩
    exact ⟨i, Nat.lt_succ_of_lt (Finset.mem_range.mp hi), rfl⟩
  have her : m.factorization (p r) = 0 := A005179_factorization_eq_zero_of_ge hn le_rfl
  let f : ℕ → ℕ := fun i =>
    if i = k then ej else if i = j then v - 1 else if i = r then u - 1 else m.factorization (p i)
  let R := (((Finset.range (r + 1)).erase k).erase j).erase r
  have hkr : k ≠ r := by omega
  have hjr_ne : j ≠ r := by omega
  have hkj_ne : k ≠ j := hkj.ne
  have hdecomp : ∀ g : ℕ → ℕ, ∏ i ∈ Finset.range (r + 1), g i = g k * g j * g r * ∏ i ∈ R, g i := by
    intro g
    have hkN : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hj1 : j ∈ (Finset.range (r + 1)).erase k :=
      Finset.mem_erase.mpr ⟨hkj_ne.symm, Finset.mem_range.mpr (by omega)⟩
    have hr2 : r ∈ ((Finset.range (r + 1)).erase k).erase j :=
      Finset.mem_erase.mpr ⟨hjr_ne.symm, Finset.mem_erase.mpr ⟨hkr.symm, Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.mul_prod_erase (Finset.range (r + 1)) g hkN,
        ← Finset.mul_prod_erase _ g hj1,
        ← Finset.mul_prod_erase _ g hr2]
    ring
  have hrest : ∀ i ∈ R, f i = m.factorization (p i) := by
    intro i hi
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    simp [f, hik, hij, hir]
  have hcard : ∏ i ∈ Finset.range (r + 1), (f i + 1) =
      ∏ i ∈ Finset.range (r + 1), (m.factorization (p i) + 1) := by
    rw [hdecomp (fun i => f i + 1), hdecomp (fun i => m.factorization (p i) + 1)]
    have h1 : f k + 1 = ej + 1 := by simp [f]
    have h2 : f j + 1 = v := by simp [f, hkj_ne.symm]; omega
    have h3 : f r + 1 = u := by simp [f, hkr.symm, hjr_ne.symm]; omega
    rw [h1, h2, h3, her, huv, Finset.prod_congr rfl (fun i hi => by rw [hrest i hi])]
    ring
  have hle := A005179_le_prod_p_pow hn f hN hcard
  rw [hdecomp (fun i => (p i) ^ (m.factorization (p i))),
      hdecomp (fun i => (p i) ^ (f i))] at hle
  have h1 : f k = ej := by simp [f]
  have h2 : f j = v - 1 := by simp [f, hkj_ne.symm]
  have h3 : f r = u - 1 := by simp [f, hkr.symm, hjr_ne.symm]
  have hprod_eq : ∏ i ∈ R, (p i) ^ (f i) = ∏ i ∈ R, (p i) ^ (m.factorization (p i)) :=
    Finset.prod_congr rfl fun i hi => by rw [hrest i hi]
  rw [h1, h2, h3, her, pow_zero, mul_one, hprod_eq] at hle
  have hPpos : 0 < ∏ i ∈ R, (p i) ^ (m.factorization (p i)) :=
    Finset.prod_pos fun i _ => pow_pos (p_pos i) _
  have hle2 : (p k) ^ ek * (p j) ^ ej ≤ (p k) ^ ej * (p j) ^ (v - 1) * (p r) ^ (u - 1) :=
    Nat.le_of_mul_le_mul_right hle hPpos
  have hexp1 : ek = ej + (u * v - (ej + 1)) := by omega
  have hexp2 : ej = (v - 1) + ((ej + 1) - v) := by omega
  have hLHS : (p k) ^ ek * (p j) ^ ej =
      ((p k) ^ ej * (p j) ^ (v - 1)) * ((p k) ^ (u * v - (ej + 1)) * (p j) ^ ((ej + 1) - v)) := by
    have hk_eq : (p k) ^ ek = (p k) ^ ej * (p k) ^ (u * v - (ej + 1)) := by
      rw [← pow_add, ← hexp1]
    have hj_eq : (p j) ^ ej = (p j) ^ (v - 1) * (p j) ^ ((ej + 1) - v) := by
      rw [← pow_add, ← hexp2]
    rw [hk_eq, hj_eq]
    ring
  rw [hLHS] at hle2
  exact Nat.le_of_mul_le_mul_left hle2 (mul_pos (pow_pos (p_pos k) _) (pow_pos (p_pos j) _))

/-- Perturbation 3 (Tail-merge): for all `j < r`, `p (r - 1) ≤ (p j) ^ (e j + 1)`,
    and strictly `<` when `j < r - 1`. -/
private lemma A005179_tail_merge {n j : ℕ} (hn : 1 ≤ n)
    (hj : j < (A005179 n).primeFactors.card) :
    p ((A005179 n).primeFactors.card - 1) ≤ (p j) ^ ((A005179 n).factorization (p j) + 1) := by
  set m := A005179 n
  set r := m.primeFactors.card
  set ej := m.factorization (p j)
  by_cases hjr : j = r - 1
  · subst hjr
    exact Nat.le_self_pow (by omega) _
  have hlt : j < r - 1 := by omega
  have her1_pos : 0 < m.factorization (p (r - 1)) := by
    have hsub : r - 1 < r := by omega
    exact (A005179_factorization_pos_iff hn (r - 1)).mpr hsub
  set er1 := m.factorization (p (r - 1))
  have hN : ∀ q ∈ m.primeFactors, ∃ i < r, p i = q := by
    intro q hq
    rw [A005179_primeFactors_eq hn, Finset.mem_image] at hq
    rcases hq with ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  let f : ℕ → ℕ := fun i =>
    if i = j then (ej + 1) * (er1 + 1) - 1 else if i = r - 1 then 0 else m.factorization (p i)
  let R := ((Finset.range r).erase j).erase (r - 1)
  have hdecomp : ∀ g : ℕ → ℕ, ∏ i ∈ Finset.range r, g i = g j * g (r - 1) * ∏ i ∈ R, g i := by
    intro g
    have hjN : j ∈ Finset.range r := Finset.mem_range.mpr hj
    have hr1 : r - 1 ∈ (Finset.range r).erase j :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.mul_prod_erase (Finset.range r) g hjN,
        ← Finset.mul_prod_erase _ g hr1]
    ring
  have hrest : ∀ i ∈ R, f i = m.factorization (p i) := by
    intro i hi
    have hir : i ≠ r - 1 := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [f, hij, hir]
  have hcard : ∏ i ∈ Finset.range r, (f i + 1) =
      ∏ i ∈ Finset.range r, (m.factorization (p i) + 1) := by
    rw [hdecomp (fun i => f i + 1), hdecomp (fun i => m.factorization (p i) + 1)]
    have h1 : f j + 1 = (ej + 1) * (er1 + 1) := by
      simp [f]
      have : 1 ≤ (ej + 1) * (er1 + 1) := by nlinarith
      omega
    have h2 : f (r - 1) + 1 = 1 := by simp [f, show r - 1 ≠ j by omega]
    rw [h1, h2, Finset.prod_congr rfl (fun i hi => by rw [hrest i hi])]
    ring
  have hle := A005179_le_prod_p_pow hn f hN hcard
  rw [hdecomp (fun i => (p i) ^ (m.factorization (p i))),
      hdecomp (fun i => (p i) ^ (f i))] at hle
  have h1 : f j = ej + (ej + 1) * er1 := by
    simp [f]
    have : (ej + 1) * (er1 + 1) = ej + 1 + (ej + 1) * er1 := by ring
    omega
  have h2 : f (r - 1) = 0 := by simp [f, show r - 1 ≠ j by omega]
  have hprod_eq : ∏ i ∈ R, (p i) ^ (f i) = ∏ i ∈ R, (p i) ^ (m.factorization (p i)) :=
    Finset.prod_congr rfl fun i hi => by rw [hrest i hi]
  rw [h1, h2, pow_zero, mul_one, hprod_eq] at hle
  have hPpos : 0 < ∏ i ∈ R, (p i) ^ (m.factorization (p i)) :=
    Finset.prod_pos fun i _ => pow_pos (p_pos i) _
  have hle2 : (p j) ^ ej * (p (r - 1)) ^ er1 ≤ (p j) ^ (ej + (ej + 1) * er1) :=
    Nat.le_of_mul_le_mul_right hle hPpos
  rw [pow_add, pow_mul] at hle2
  have hle3 : (p (r - 1)) ^ er1 ≤ ((p j) ^ (ej + 1)) ^ er1 :=
    Nat.le_of_mul_le_mul_left hle2 (pow_pos (p_pos j) _)
  exact (Nat.pow_le_pow_iff_left her1_pos.ne').mp hle3

private lemma A005179_tail_merge_lt {n j : ℕ} (hn : 1 ≤ n)
    (hj : j + 1 < (A005179 n).primeFactors.card) :
    p ((A005179 n).primeFactors.card - 1) < (p j) ^ ((A005179 n).factorization (p j) + 1) := by
  have hle := A005179_tail_merge hn (by omega : j < (A005179 n).primeFactors.card)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hdvd : p j ∣ p ((A005179 n).primeFactors.card - 1) := by
    rw [heq]; exact dvd_pow_self _ (by omega)
  have hpeq := (Nat.prime_dvd_prime_iff_eq (p_prime j) (p_prime _)).mp hdvd
  have := p_injective hpeq
  omega

/-! ## Section 2: `omega_tot`, `omega_ge`, and Unconditional Monotonicity -/

private def omega_tot (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors, n.factorization q

private def omega_ge (M n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors.filter (M ≤ ·), n.factorization q

private lemma omega_tot_eq_finsupp_sum (n : ℕ) :
    omega_tot n = n.factorization.sum (fun _ e => e) := by
  simp [omega_tot, Finsupp.sum, Nat.support_factorization]

private lemma omega_tot_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omega_tot (a * b) = omega_tot a + omega_tot b := by
  rw [omega_tot_eq_finsupp_sum, omega_tot_eq_finsupp_sum, omega_tot_eq_finsupp_sum,
      Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma omega_tot_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    omega_tot (∏ i ∈ s, f i) = ∑ i ∈ s, omega_tot (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [omega_tot]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [omega_tot_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma omega_ge_eq_finsupp_sum (M n : ℕ) :
    omega_ge M n = n.factorization.sum (fun q e => if M ≤ q then e else 0) := by
  rw [omega_ge, Finsupp.sum, Nat.support_factorization, Finset.sum_filter]

private lemma omega_ge_mul (M : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omega_ge M (a * b) = omega_ge M a + omega_ge M b := by
  rw [omega_ge_eq_finsupp_sum, omega_ge_eq_finsupp_sum, omega_ge_eq_finsupp_sum,
      Nat.factorization_mul ha hb]
  refine Finsupp.sum_add_index' (fun q => by split_ifs <;> rfl)
    (fun q e1 e2 => by split_ifs <;> simp)

private lemma omega_ge_prod (M : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    omega_ge M (∏ i ∈ s, f i) = ∑ i ∈ s, omega_ge M (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [omega_ge]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [omega_ge_mul M ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma omega_ge_mono_dvd (M : ℕ) {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    omega_ge M a ≤ omega_ge M b := by
  rcases hdvd with ⟨c, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [omega_ge_mul M ha hc]
  omega

private lemma pow_omega_tot_le {n : ℕ} (hn : n ≠ 0) : 2 ^ omega_tot n ≤ n := by
  have hprod : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn).symm
  conv_rhs => rw [hprod]
  rw [omega_tot, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => ?_
  exact Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _

private lemma pow_omega_ge_le (M : ℕ) {n : ℕ} (hn : n ≠ 0) : M ^ omega_ge M n ≤ n := by
  have hprod : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn).symm
  conv_rhs => rw [hprod]
  rw [omega_ge, ← Finset.prod_pow_eq_pow_sum]
  calc ∏ q ∈ n.primeFactors.filter (M ≤ ·), M ^ n.factorization q
      ≤ ∏ q ∈ n.primeFactors.filter (M ≤ ·), q ^ n.factorization q := by
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => ?_
        exact Nat.pow_le_pow_left (Finset.mem_filter.mp hq).2 _
    _ ≤ ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
        refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
        intro q hq _
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos

private lemma omega_tot_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ omega_tot n := by
  have hne : n.primeFactors.Nonempty := by
    rcases Nat.exists_prime_and_dvd (by omega : n ≠ 1) with ⟨q, hq, hdvd⟩
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩⟩
  rcases hne with ⟨q, hq⟩
  have hpos : 0 < n.factorization q := by
    have : q ∈ n.factorization.support := by rw [Nat.support_factorization]; exact hq
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
  have hle : n.factorization q ≤ omega_tot n :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
  omega

private lemma omega_tot_A005179 {n : ℕ} (hn : 1 ≤ n) :
    omega_tot (A005179 n) =
      ∑ i ∈ Finset.range (A005179 n).primeFactors.card, (A005179 n).factorization (p i) := by
  conv_lhs => rw [omega_tot, A005179_primeFactors_eq hn]
  rw [Finset.sum_image (fun a _ b _ h => p_injective h)]

private lemma omega_ge_A005179 (M : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    omega_ge M (A005179 n) =
      ∑ i ∈ (Finset.range (A005179 n).primeFactors.card).filter (fun i => M ≤ p i),
        (A005179 n).factorization (p i) := by
  conv_lhs => rw [omega_ge, A005179_primeFactors_eq hn]
  rw [Finset.filter_image, Finset.sum_image (fun a _ b _ h => p_injective h)]

private lemma omega_tot_eq_sum_g {c : ℕ} (hc : 1 ≤ c) :
    omega_tot c =
      ∑ k ∈ Finset.range (A005179 c).primeFactors.card,
        omega_tot ((A005179 c).factorization (p k) + 1) := by
  conv_lhs => rw [← A005179_prod_d hc]
  exact omega_tot_prod _ _ (fun _ _ => Nat.succ_ne_zero _)

private lemma omega_ge_eq_sum_g (M : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    omega_ge M c =
      ∑ k ∈ Finset.range (A005179 c).primeFactors.card,
        omega_ge M ((A005179 c).factorization (p k) + 1) := by
  conv_lhs => rw [← A005179_prod_d hc]
  exact omega_ge_prod M _ _ (fun _ _ => Nat.succ_ne_zero _)

/-- Upper bound on `omega_tot (g k) - 1` from No-merge. -/
private lemma omega_tot_g_sub_one_le {c k : ℕ} (hc : 1 ≤ c)
    (hk : k < (A005179 c).primeFactors.card) :
    omega_tot ((A005179 c).factorization (p k) + 1) - 1 ≤
      Nat.log 2 (Nat.log (p k) (p (A005179 c).primeFactors.card)) := by
  set g := (A005179 c).factorization (p k) + 1
  set s := (A005179 c).primeFactors.card
  by_cases ht : omega_tot g ≤ 1
  · omega
  push Not at ht
  have hg2 : 2 ≤ g := by
    have := (A005179_factorization_pos_iff hc k).mpr hk
    omega
  rcases Nat.exists_prime_and_dvd (by omega : g ≠ 1) with ⟨u, huP, huv_dvd⟩
  rcases huv_dvd with ⟨v, hgv⟩
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at hgv; omega
  have hu0 : u ≠ 0 := huP.ne_zero
  have hom_u : omega_tot u = 1 := by
    rw [omega_tot, huP.primeFactors, Finset.sum_singleton, huP.factorization_self]
  have hom_v : omega_tot v = omega_tot g - 1 := by
    have := omega_tot_mul hu0 hv0
    rw [← hgv, hom_u] at this
    omega
  have hv_pow : 2 ^ (omega_tot g - 1) ≤ v := by
    rw [← hom_v]; exact pow_omega_tot_le hv0
  have hv2 : 2 ≤ v := by
    have : 2 ^ 1 ≤ 2 ^ (omega_tot g - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnm : (p k) ^ v ≤ p s := A005179_no_merge hc hk hgv huP.two_le hv2
  have hpow : (p k) ^ (2 ^ (omega_tot g - 1)) ≤ p s :=
    le_trans (Nat.pow_le_pow_right (p_pos k) hv_pow) hnm
  have hlog1 : 2 ^ (omega_tot g - 1) ≤ Nat.log (p k) (p s) :=
    Nat.le_log_of_pow_le (p_prime k).one_lt hpow
  exact Nat.le_log_of_pow_le (by omega) hlog1

/-- Upper bound on `omega_ge M (g k) - 1` from No-merge (for `M ≥ 2`). -/
private lemma omega_ge_g_sub_one_le {M c k : ℕ} (hM : 2 ≤ M) (hc : 1 ≤ c)
    (hk : k < (A005179 c).primeFactors.card) :
    omega_ge M ((A005179 c).factorization (p k) + 1) - 1 ≤
      Nat.log M (Nat.log (p k) (p (A005179 c).primeFactors.card)) := by
  set g := (A005179 c).factorization (p k) + 1
  set s := (A005179 c).primeFactors.card
  by_cases hw : omega_ge M g ≤ 1
  · omega
  push Not at hw
  -- g must have a prime factor u ≥ M
  have hne : (g.primeFactors.filter (M ≤ ·)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [omega_ge, hempty] at hw
  rcases hne with ⟨u, hu⟩
  rcases Finset.mem_filter.mp hu with ⟨huPF, huM⟩
  have huP : u.Prime := Nat.prime_of_mem_primeFactors huPF
  rcases Nat.dvd_of_mem_primeFactors huPF with ⟨v, hgv⟩
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at hgv; omega
  have hu0 : u ≠ 0 := huP.ne_zero
  have hom_u : omega_ge M u = 1 := by
    rw [omega_ge, huP.primeFactors, Finset.filter_singleton, if_pos huM, Finset.sum_singleton,
        huP.factorization_self]
  have hom_v : omega_ge M v = omega_ge M g - 1 := by
    have := omega_ge_mul M hu0 hv0
    rw [← hgv, hom_u] at this
    omega
  have hv_pow : M ^ (omega_ge M g - 1) ≤ v := by
    rw [← hom_v]; exact pow_omega_ge_le M hv0
  have hv2 : 2 ≤ v := by
    have : M ^ 1 ≤ M ^ (omega_ge M g - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at this
    omega
  have hnm : (p k) ^ v ≤ p s := A005179_no_merge hc hk hgv (by omega) hv2
  have hpow : (p k) ^ (M ^ (omega_ge M g - 1)) ≤ p s :=
    le_trans (Nat.pow_le_pow_right (p_pos k) hv_pow) hnm
  have hlog1 : M ^ (omega_ge M g - 1) ≤ Nat.log (p k) (p s) :=
    Nat.le_log_of_pow_le (p_prime k).one_lt hpow
  exact Nat.le_log_of_pow_le (by omega) hlog1

/-- Lower bound on `e j - 1` from Tail-merge. -/
private lemma A005179_e_sub_one_ge {b j : ℕ} (hb : 1 ≤ b)
    (hj : j < (A005179 b).primeFactors.card) :
    Nat.log (p j) (p ((A005179 b).primeFactors.card - 1)) - 1 ≤
      (A005179 b).factorization (p j) - 1 := by
  set c := A005179 b
  set r := c.primeFactors.card
  set L := Nat.log (p j) (p (r - 1))
  by_cases hL : L ≤ 1
  · omega
  push Not at hL
  have hpow : (p j) ^ 2 ≤ p (r - 1) :=
    le_trans (Nat.pow_le_pow_right (p_pos j) hL) (Nat.pow_log_le_self (p j) (p_pos _).ne')
  have hlt : p j < p (r - 1) := by
    have : p j < (p j) ^ 2 := by
      have := p_two_le j; nlinarith
    omega
  have hjr : j + 1 < r := by
    have := p_lt_iff.mp hlt; omega
  have htm : p (r - 1) < (p j) ^ (c.factorization (p j) + 1) := A005179_tail_merge_lt hb hjr
  have hL_lt : L < c.factorization (p j) + 1 :=
    Nat.log_lt_of_lt_pow (p_pos _).ne' htm
  omega

private lemma log2_le_pred (n : ℕ) : Nat.log 2 n ≤ n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
    omega

/-- Unconditional monotonicity: `ω(A005179 (A005179 b)) ≥ ω(A005179 b)` for all `b ≥ 1`. -/
private lemma omega_A005179_mono {b : ℕ} (hb : 1 ≤ b) :
    (A005179 b).primeFactors.card ≤ (A005179 (A005179 b)).primeFactors.card := by
  set c := A005179 b
  set m := A005179 c
  set r := c.primeFactors.card
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hb
  by_contra hlt
  push Not at hlt
  have hps_le : p s ≤ p (r - 1) := p_mono (by omega)
  -- Upper bound on omega_tot c - s
  have hup : omega_tot c ≤ s + ∑ k ∈ Finset.range s, Nat.log 2 (Nat.log (p k) (p s)) := by
    rw [omega_tot_eq_sum_g hc]
    calc ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1)
        ≤ ∑ k ∈ Finset.range s, (1 + Nat.log 2 (Nat.log (p k) (p s))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 : omega_tot (m.factorization (p k) + 1) - 1 ≤
              Nat.log 2 (Nat.log (p k) (p s)) :=
            omega_tot_g_sub_one_le hc (Finset.mem_range.mp hk)
          omega
      _ = s + ∑ k ∈ Finset.range s, Nat.log 2 (Nat.log (p k) (p s)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  -- Lower bound on omega_tot c - r
  have hlo : r + ∑ j ∈ Finset.range r, (Nat.log (p j) (p (r - 1)) - 1) ≤ omega_tot c := by
    rw [omega_tot_A005179 hb]
    calc r + ∑ j ∈ Finset.range r, (Nat.log (p j) (p (r - 1)) - 1)
        = ∑ j ∈ Finset.range r, (1 + (Nat.log (p j) (p (r - 1)) - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ ≤ ∑ j ∈ Finset.range r, c.factorization (p j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjr := Finset.mem_range.mp hj
          have hpos : 0 < c.factorization (p j) := (A005179_factorization_pos_iff hb j).mpr hjr
          have hge : Nat.log (p j) (p (r - 1)) - 1 ≤ c.factorization (p j) - 1 :=
            A005179_e_sub_one_ge hb hjr
          omega
  -- Compare the two sums
  have hsum_le : ∑ k ∈ Finset.range s, Nat.log 2 (Nat.log (p k) (p s)) ≤
      ∑ j ∈ Finset.range r, (Nat.log (p j) (p (r - 1)) - 1) := by
    calc ∑ k ∈ Finset.range s, Nat.log 2 (Nat.log (p k) (p s))
        ≤ ∑ k ∈ Finset.range s, (Nat.log (p k) (p (r - 1)) - 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact le_trans (log2_le_pred _) (Nat.sub_le_sub_right (Nat.log_mono_right hps_le) 1)
      _ ≤ ∑ j ∈ Finset.range r, (Nat.log (p j) (p (r - 1)) - 1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hlt.le)
  omega

/-- Upper bound on `omega_tot c` in terms of `s = ω(A005179 c)`. -/
private lemma omega_tot_le_s_add_sum {c : ℕ} (hc : 1 ≤ c) :
    omega_tot c ≤ (A005179 c).primeFactors.card +
      ∑ k ∈ Finset.range (A005179 c).primeFactors.card,
        Nat.log 2 (Nat.log (p k) (p (A005179 c).primeFactors.card)) := by
  set m := A005179 c
  set s := m.primeFactors.card
  rw [omega_tot_eq_sum_g hc]
  calc ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1)
      ≤ ∑ k ∈ Finset.range s, (1 + Nat.log 2 (Nat.log (p k) (p s))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h1 : omega_tot (m.factorization (p k) + 1) - 1 ≤
            Nat.log 2 (Nat.log (p k) (p s)) :=
          omega_tot_g_sub_one_le hc (Finset.mem_range.mp hk)
        omega
    _ = s + ∑ k ∈ Finset.range s, Nat.log 2 (Nat.log (p k) (p s)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-! ## Section 3: Pure-`ℕ` Elementary Chebyshev & Wheel-30 Prime Bounds -/

private lemma lcmUpto_bound (n : ℕ) :
    n ≤ Nat.log 2 (n + 1) + 1 + n.primeCounting * (Nat.log 2 n + 1) := by
  have h1 : 2 ^ n ≤ (n + 1) * Nat.lcmUpto n := Chebyshev.two_pow_le_mul_lcmUpto n
  have h2 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 1)).le
  have h3 : Nat.lcmUpto n ≤ 2 ^ (n.primeCounting * (Nat.log 2 n + 1)) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
    calc ∏ q ∈ Nat.primesLE n, q ^ q.log n
        ≤ ∏ _q ∈ Nat.primesLE n, 2 ^ (Nat.log 2 n + 1) := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => ?_
          have hqP : q.Prime := Nat.prime_of_mem_primesLE hq
          have hn0 : n ≠ 0 := by
            have := Nat.le_of_mem_primesLE hq; have := hqP.two_le; omega
          exact le_trans (Nat.pow_log_le_self q hn0)
            (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le
      _ = (2 ^ (Nat.log 2 n + 1)) ^ (Nat.primesLE n).card := by
          rw [Finset.prod_const]
      _ = 2 ^ ((Nat.primesLE n).card * (Nat.log 2 n + 1)) := by
          rw [← pow_mul, mul_comm]
  have h4 : 2 ^ n ≤ 2 ^ (Nat.log 2 (n + 1) + 1 + n.primeCounting * (Nat.log 2 n + 1)) := by
    rw [pow_add]
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h4

private lemma three_mul_add_two_le_two_pow (L : ℕ) (hL : 1 ≤ L) :
    3 * (L + 2) ≤ 2 ^ (L + 3) := by
  induction L with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · norm_num
    · have := ih hk
      have hpow : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; ring
      omega

private lemma nth_prime_le (m : ℕ) (hm : 2 ≤ m) :
    p m ≤ 3 * m * (Nat.log 2 m + 2) := by
  by_cases hm2 : m = 2
  · subst hm2; rw [p_two]; norm_num
  have hm3 : 3 ≤ m := by omega
  set L := Nat.log 2 m
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ m)
  have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) m
  set n := 3 * m * (L + 2)
  have hn_lt : n < 2 ^ (2 * L + 4) := by
    have h3L := three_mul_add_two_le_two_pow L hL
    have hmul : m * (3 * (L + 2)) < 2 ^ (L + 1) * 2 ^ (L + 3) :=
      Nat.mul_lt_mul_of_lt_of_le hm_lt h3L (by positivity)
    rw [← pow_add] at hmul
    have hEq : n = m * (3 * (L + 2)) := by ring
    have hExp : (L + 1) + (L + 3) = 2 * L + 4 := by omega
    rw [hEq, ← hExp]; exact hmul
  have hlog_n : Nat.log 2 n ≤ 2 * L + 3 := by
    have := Nat.log_lt_of_lt_pow (by positivity : n ≠ 0) hn_lt
    omega
  have hlog_n1 : Nat.log 2 (n + 1) ≤ 2 * L + 4 := by
    have : n + 1 < 2 ^ (2 * L + 5) := by
      have : 2 ^ (2 * L + 4) < 2 ^ (2 * L + 5) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have := Nat.log_lt_of_lt_pow (by omega) this
    omega
  by_contra hgt
  push Not at hgt
  have hpi : n.primeCounting ≤ m := lt_p_iff_primeCounting_le.mp hgt
  have hbd := lcmUpto_bound n
  have hmul_le : n.primeCounting * (Nat.log 2 n + 1) ≤ m * (2 * L + 4) :=
    Nat.mul_le_mul hpi (by omega)
  have h1 : 3 * m * (L + 2) ≤ (2 * L + 4) + 1 + m * (2 * L + 4) := by omega
  have h2 : m * (L + 2) ≤ 2 * L + 5 := by nlinarith
  have h3 : 3 * (L + 2) ≤ m * (L + 2) := Nat.mul_le_mul_right _ hm3
  omega

/-- Pure-`ℕ` Wheel-30 upper bound on `π(x)`. -/
private lemma primeCounting_le_wheel30 (x : ℕ) :
    x.primeCounting ≤ 11 + 8 * (x / 30) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  let small := (Nat.primesLE x).filter (· ≤ 5)
  let big := (Nat.primesLE x).filter (5 < ·)
  have hpart : (Nat.primesLE x).card = small.card + big.card := by
    rw [← Finset.card_filter_add_card_filter_not (· ≤ 5)]
    congr 2; ext q; simp [big, not_le]
  rw [hpart]
  have hsmall : small.card ≤ 3 := by
    have hsub : small ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqLE, hq5⟩
      have hqP := Nat.prime_of_mem_primesLE hqLE
      have hq2 := hqP.two_le
      have : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hqP (by decide)
      · simp
    exact le_trans (Finset.card_le_card hsub) (by decide)
  let R30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have hR30_card : R30.card = 8 := by decide
  have hbig : big.card ≤ (x / 30 + 1) * 8 := by
    rw [← hR30_card, ← Finset.card_range (x / 30 + 1), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q => (q / 30, q % 30)) ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqLE, hq5⟩
      have hqP := Nat.prime_of_mem_primesLE hqLE
      have hqx := Nat.le_of_mem_primesLE hqLE
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), ?_⟩
      have hnd2 : ¬ 2 ∣ q := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP).mp h; omega
      have hnd3 : ¬ 3 ∣ q := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp h; omega
      have hnd5 : ¬ 5 ∣ q := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hqP).mp h; omega
      have h30 : ∀ t < 30, t % 2 ≠ 0 → t % 3 ≠ 0 → t % 5 ≠ 0 → t ∈ R30 := by decide
      exact h30 (q % 30) (Nat.mod_lt q (by omega))
        (by intro h; exact hnd2 (Nat.dvd_of_mod_eq_zero (by omega)))
        (by intro h; exact hnd3 (Nat.dvd_of_mod_eq_zero (by omega)))
        (by intro h; exact hnd5 (Nat.dvd_of_mod_eq_zero (by omega)))
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      omega
  omega

/-- Pure-`ℕ` Primorial upper bound on `π(n)` for arbitrary `k ≥ 1`. -/
private lemma primorial_primeCounting_bound (k n : ℕ) :
    k * n.primeCounting ≤ k * 2 ^ k + 2 * n := by
  by_cases hk : k = 0
  · subst hk; simp
  rw [← Nat.primesLE_card_eq_primeCounting]
  let S := (Nat.primesLE n).filter (2 ^ k < ·)
  let T := (Nat.primesLE n).filter (· ≤ 2 ^ k)
  have hpart : (Nat.primesLE n).card = T.card + S.card := by
    rw [← Finset.card_filter_add_card_filter_not (· ≤ 2 ^ k)]
    congr 2; ext q; simp [S, not_le]
  have hT : T.card ≤ 2 ^ k := by
    have hsub : T ⊆ Finset.Icc 1 (2 ^ k) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqLE, hqk⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hqLE).one_le, hqk⟩
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hS_pow : 2 ^ (k * S.card) ≤ 2 ^ (2 * n) := by
    calc 2 ^ (k * S.card)
        = (2 ^ k) ^ S.card := by rw [pow_mul]
      _ = ∏ _q ∈ S, 2 ^ k := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ S, q :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (Finset.mem_filter.mp hq).2.le)
      _ ≤ ∏ q ∈ Nat.primesLE n, q :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
            (fun q hq _ => (Nat.prime_of_mem_primesLE hq).one_le)
      _ = primorial n := by
          rw [primorial, Nat.primesLE_eq_filter_range]
      _ ≤ 4 ^ n := primorial_le_four_pow n
      _ = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hS : k * S.card ≤ 2 * n :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hS_pow
  rw [hpart, mul_add]
  have hTk : k * T.card ≤ k * 2 ^ k := Nat.mul_le_mul_left k hT
  omega

private lemma nth_prime_ge_37_mul {m : ℕ} (hm : 2 ^ 102 ≤ m) :
    37 * m ≤ p m := by
  have h := primorial_primeCounting_bound 100 (p m)
  rw [primeCounting_p] at h
  have h2 : 4 * 2 ^ 100 ≤ m := by
    have : 4 * 2 ^ 100 = 2 ^ 102 := by norm_num
    omega
  omega

/-! ## Section 4: `N(c, M)` bounds, Standalone Lemma, and Proof of Conjecture 2 -/

/-- Upper bound on `omega_ge M c` when `f i < e i` (where `M := e i + 1`). -/
private lemma omega_ge_upper_of_f_lt {c i : ℕ} (hc : 1 ≤ c)
    (hlt : (A005179 c).factorization (p i) < c.factorization (p i)) :
    omega_ge (c.factorization (p i) + 1) c ≤
      i + ∑ k ∈ Finset.range i,
        Nat.log (c.factorization (p i) + 1)
          (Nat.log (p k) (p (A005179 c).primeFactors.card)) := by
  set m := A005179 c
  set s := m.primeFactors.card
  set M := c.factorization (p i) + 1
  have hM2 : 2 ≤ M := by omega
  have hant : Antitone (fun k => m.factorization (p k)) := A005179_factorization_antitone hc
  rw [omega_ge_eq_sum_g M hc]
  have hzero : ∀ k ∈ Finset.range s, i ≤ k → omega_ge M (m.factorization (p k) + 1) = 0 := by
    intro k _ hik
    have hgk_lt : m.factorization (p k) + 1 < M := by
      have hle_ant : m.factorization (p k) ≤ m.factorization (p i) := hant hik
      omega
    rw [omega_ge]
    refine Finset.sum_eq_zero fun q hq => ?_
    rcases Finset.mem_filter.mp hq with ⟨hqPF, hqM⟩
    have := Nat.le_of_mem_primeFactors hqPF
    omega
  calc ∑ k ∈ Finset.range s, omega_ge M (m.factorization (p k) + 1)
      = ∑ k ∈ (Finset.range s).filter (· < i), omega_ge M (m.factorization (p k) + 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range s) (· < i)]
        have h2 : ∑ k ∈ (Finset.range s).filter (fun k => ¬ k < i),
            omega_ge M (m.factorization (p k) + 1) = 0 :=
          Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_filter.mp hk).1 (not_lt.mp (Finset.mem_filter.mp hk).2)
        omega
    _ ≤ ∑ k ∈ (Finset.range s).filter (· < i), (1 + Nat.log M (Nat.log (p k) (p s))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h1 : omega_ge M (m.factorization (p k) + 1) - 1 ≤
            Nat.log M (Nat.log (p k) (p s)) :=
          omega_ge_g_sub_one_le hM2 hc (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
        omega
    _ ≤ ∑ k ∈ Finset.range i, (1 + Nat.log M (Nat.log (p k) (p s))) := by
        refine Finset.sum_le_sum_of_subset ?_
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    _ = i + ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Exact Lower Bound 1 (`N_low1`) on `omega_ge M (A005179 b)` when `M = e i + 1`. -/
private lemma omega_ge_lower1_of_t_le {b i : ℕ} (hb : 1 ≤ b)
    (hi : i < (A005179 b).primeFactors.card)
    (ht : ((A005179 b).factorization (p i)).primeCounting ≤ i) :
    (A005179 b).factorization (p i) * (i + 1 - ((A005179 b).factorization (p i)).primeCounting) +
      ((A005179 b).primeFactors.card - 1 - i) ≤
      omega_ge ((A005179 b).factorization (p i) + 1) (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set e := c.factorization (p i)
  set t := e.primeCounting
  rw [omega_ge_A005179 (e + 1) hb]
  have hfilt : (Finset.range r).filter (fun j => e + 1 ≤ p j) = Finset.Ico t r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hj, hpj⟩
      exact ⟨lt_p_iff_primeCounting_le.mp (by omega), hj⟩
    · rintro ⟨htj, hj⟩
      have := lt_p_iff_primeCounting_le.mpr htj
      exact ⟨hj, by omega⟩
  rw [hfilt]
  have hsplit : Finset.Ico t r = Finset.Ico t (i + 1) ∪ Finset.Ico (i + 1) r := by
    ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico t (i + 1)) (Finset.Ico (i + 1) r) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : e * (i + 1 - t) ≤ ∑ j ∈ Finset.Ico t (i + 1), c.factorization (p j) := by
    calc e * (i + 1 - t)
        = ∑ _j ∈ Finset.Ico t (i + 1), e := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.Ico t (i + 1), c.factorization (p j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact A005179_factorization_antitone hb (by have := (Finset.mem_Ico.mp hj).2; omega)
  have h2 : r - 1 - i ≤ ∑ j ∈ Finset.Ico (i + 1) r, c.factorization (p j) := by
    calc r - 1 - i
        = ∑ _j ∈ Finset.Ico (i + 1) r, 1 := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
      _ ≤ ∑ j ∈ Finset.Ico (i + 1) r, c.factorization (p j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact (A005179_factorization_pos_iff hb j).mpr (Finset.mem_Ico.mp hj).2
  exact Nat.add_le_add h1 h2

private lemma omega_ge_lower1_of_t_gt {b i : ℕ} (hb : 1 ≤ b) :
    (A005179 b).primeFactors.card - ((A005179 b).factorization (p i)).primeCounting ≤
      omega_ge ((A005179 b).factorization (p i) + 1) (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set e := c.factorization (p i)
  set t := e.primeCounting
  rw [omega_ge_A005179 (e + 1) hb]
  have hfilt : (Finset.range r).filter (fun j => e + 1 ≤ p j) = Finset.Ico t r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hj, hpj⟩
      exact ⟨lt_p_iff_primeCounting_le.mp (by omega), hj⟩
    · rintro ⟨htj, hj⟩
      have := lt_p_iff_primeCounting_le.mpr htj
      exact ⟨hj, by omega⟩
  rw [hfilt]
  calc r - t = ∑ _j ∈ Finset.Ico t r, 1 := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    _ ≤ ∑ j ∈ Finset.Ico t r, c.factorization (p j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact (A005179_factorization_pos_iff hb j).mpr (Finset.mem_Ico.mp hj).2

/-- Combined clean lower bound: when `e i ≥ 2` and `2 * π(e i) ≤ r`, `omega_ge (e i + 1) c ≥ i + r + 1 - 2 * π(e i)`. -/
private lemma omega_ge_lower1_simple {b i : ℕ} (hb : 1 ≤ b)
    (hi : i < (A005179 b).primeFactors.card)
    (he : 2 ≤ (A005179 b).factorization (p i))
    (ht2 : 2 * ((A005179 b).factorization (p i)).primeCounting ≤ (A005179 b).primeFactors.card) :
    i + (A005179 b).primeFactors.card + 1 ≤
      omega_ge ((A005179 b).factorization (p i) + 1) (A005179 b) +
        2 * ((A005179 b).factorization (p i)).primeCounting := by
  set t := ((A005179 b).factorization (p i)).primeCounting
  by_cases hti : t ≤ i
  · have h : (A005179 b).factorization (p i) * (i + 1 - t) +
        ((A005179 b).primeFactors.card - 1 - i) ≤
        omega_ge ((A005179 b).factorization (p i) + 1) (A005179 b) :=
      omega_ge_lower1_of_t_le hb hi hti
    have hmul : 2 * (i + 1 - t) ≤ (A005179 b).factorization (p i) * (i + 1 - t) :=
      Nat.mul_le_mul_right _ he
    omega
  · have h : (A005179 b).primeFactors.card - t ≤
        omega_ge ((A005179 b).factorization (p i) + 1) (A005179 b) :=
      omega_ge_lower1_of_t_gt (i := i) hb
    omega

/-- Lower bound 2 (`N_low2`, when `b ∣ c`): counts prime `d k` for `k ≤ i`. -/
private lemma omega_ge_lower2 {b i : ℕ} (hb : InSeq b)
    (hi : i < (A005179 b).primeFactors.card) :
    ((Finset.range (i + 1)).filter (fun k => ((A005179 b).factorization (p k) + 1).Prime)).card ≤
      omega_ge ((A005179 b).factorization (p i) + 1) (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set M := c.factorization (p i) + 1
  have h1 : omega_ge M b ≤ omega_ge M c := omega_ge_mono_dvd M (A005179_ne_zero hb.1) hb.2
  have h2 : omega_ge M b = ∑ k ∈ Finset.range r, omega_ge M (c.factorization (p k) + 1) := by
    conv_lhs => rw [← A005179_prod_d hb.1]
    exact omega_ge_prod M _ _ (fun _ _ => Nat.succ_ne_zero _)
  refine le_trans ?_ h1
  rw [h2]
  set P := (Finset.range (i + 1)).filter (fun k => (c.factorization (p k) + 1).Prime)
  have hsub : P ⊆ Finset.range r := by
    intro k hk
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)
  calc P.card = ∑ _k ∈ P, 1 := by simp
    _ ≤ ∑ k ∈ P, omega_ge M (c.factorization (p k) + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkP⟩
        have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkI)
        have hdkM : M ≤ c.factorization (p k) + 1 := by
          have hle_ant : c.factorization (p i) ≤ c.factorization (p k) :=
            A005179_factorization_antitone hb.1 hki
          omega
        rw [omega_ge, hkP.primeFactors, Finset.filter_singleton, if_pos hdkM,
            Finset.sum_singleton, hkP.factorization_self]
    _ ≤ ∑ k ∈ Finset.range r, omega_ge M (c.factorization (p k) + 1) :=
        Finset.sum_le_sum_of_subset hsub

/-- Criterion for `c ∣ A005179 c` when `c = A005179 b`. -/
private lemma InSeq_of_forall_le {b : ℕ} (hb : 1 ≤ b)
    (h : ∀ i < (A005179 b).primeFactors.card,
      (A005179 b).factorization (p i) ≤ (A005179 (A005179 b)).factorization (p i)) :
    InSeq (A005179 b) := by
  set c := A005179 b
  set m := A005179 c
  have hc : 1 ≤ c := A005179_pos hb
  refine ⟨hc, ?_⟩
  rw [← Nat.factorization_le_iff_dvd (A005179_ne_zero hb) (A005179_ne_zero hc)]
  intro q
  by_cases hq : q ∈ c.primeFactors
  · rw [A005179_primeFactors_eq hb, Finset.mem_image] at hq
    rcases hq with ⟨i, hi, rfl⟩
    exact h i (Finset.mem_range.mp hi)
  · have : c.factorization q = 0 := by
      by_contra hne
      exact hq (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    rw [this]; exact Nat.zero_le _

/-- Elementary bound on `∑ k ∈ range N, Nat.log 3 (Nat.log (p k) B)` when `B < (2 * r)^3` and `r ≥ 512`. -/
private lemma sum_log3_log_bound {r N B : ℕ} (hr : 512 ≤ r) (hB : B < (2 * r) ^ 3) :
    ∑ k ∈ Finset.range N, Nat.log 3 (Nat.log (p k) B) ≤
      11 + 8 * (2 * r / 30) + r / 5 := by
  -- Split each term into `min 1 t + (t - 1)`
  have hsplit : ∀ t : ℕ, t ≤ (if 1 ≤ t then 1 else 0) + (t - 1) := by intro t; split_ifs <;> omega
  calc ∑ k ∈ Finset.range N, Nat.log 3 (Nat.log (p k) B)
      ≤ ∑ k ∈ Finset.range N,
          ((if 1 ≤ Nat.log 3 (Nat.log (p k) B) then 1 else 0) +
           (Nat.log 3 (Nat.log (p k) B) - 1)) :=
        Finset.sum_le_sum fun k _ => hsplit _
    _ = ((Finset.range N).filter (fun k => 1 ≤ Nat.log 3 (Nat.log (p k) B))).card +
          ∑ k ∈ Finset.range N, (Nat.log 3 (Nat.log (p k) B) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    _ ≤ (11 + 8 * (2 * r / 30)) + r / 5 := by
        refine Nat.add_le_add ?_ ?_
        · -- Term 1: 1 ≤ log 3 (log (p k) B) => (p k)^3 ≤ B < (2*r)^3 => p k ≤ 2*r
          have hsub : (Finset.range N).filter (fun k => 1 ≤ Nat.log 3 (Nat.log (p k) B)) ⊆
              Finset.range (2 * r).primeCounting := by
            intro k hk
            have h1 := (Finset.mem_filter.mp hk).2
            have h3 : 3 ≤ Nat.log (p k) B := by
              have hne : Nat.log (p k) B ≠ 0 := by intro h; rw [h] at h1; simp at h1
              have hpow3 := Nat.pow_log_le_self 3 hne
              have : 3 ^ 1 ≤ 3 ^ Nat.log 3 (Nat.log (p k) B) := Nat.pow_le_pow_right (by omega) h1
              omega
            have hpow : (p k) ^ 3 ≤ B := by
              have hB0 : B ≠ 0 := by
                intro h; rw [h] at h3; simp at h3
              exact le_trans (Nat.pow_le_pow_right (p_pos k) h3) (Nat.pow_log_le_self (p k) hB0)
            have hpk : p k < 2 * r := by
              have : (p k) ^ 3 < (2 * r) ^ 3 := lt_of_le_of_lt hpow hB
              exact (Nat.pow_lt_pow_iff_left (by omega : 3 ≠ 0)).mp this
            exact Finset.mem_range.mpr (p_le_iff_lt_primeCounting.mp hpk.le)
          exact le_trans (Finset.card_le_card hsub)
            (by rw [Finset.card_range]; exact primeCounting_le_wheel30 (2 * r))
        · -- Term 2: t ≥ 2 => (p k)^9 ≤ B < (2*r)^3 => (p k)^3 < 2*r, and 2^(3^t) ≤ B < (2*r)^3
          set L := Nat.log 2 r
          have hL9 : 9 ≤ L := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
          have hr_lt : r < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) r
          have hB_lt2 : B < 2 ^ (3 * L + 6) := by
            calc B < (2 * r) ^ 3 := hB
              _ < (2 * 2 ^ (L + 1)) ^ 3 := Nat.pow_lt_pow_left (by omega) (by omega)
              _ = 2 ^ (3 * L + 6) := by
                  rw [show 2 * 2 ^ (L + 1) = 2 ^ (L + 2) by rw [pow_succ]; ring, ← pow_mul]
                  ring_nf
          -- Filter to k where log3 >= 2
          set S2 := (Finset.range N).filter (fun k => 2 ≤ Nat.log 3 (Nat.log (p k) B))
          have hsum2 : ∑ k ∈ Finset.range N, (Nat.log 3 (Nat.log (p k) B) - 1) =
              ∑ k ∈ S2, (Nat.log 3 (Nat.log (p k) B) - 1) := by
            have h0 : ∑ k ∈ (Finset.range N).filter (fun k => ¬ 2 ≤ Nat.log 3 (Nat.log (p k) B)),
                (Nat.log 3 (Nat.log (p k) B) - 1) = 0 :=
              Finset.sum_eq_zero fun k hk => by have := (Finset.mem_filter.mp hk).2; omega
            have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range N)
              (fun k => 2 ≤ Nat.log 3 (Nat.log (p k) B)) (f := fun k => Nat.log 3 (Nat.log (p k) B) - 1)
            rw [h0, add_zero] at hsp
            exact hsp.symm
          rw [hsum2]
          by_cases hS2 : S2 = ∅
          · simp [hS2]
          have hS2_ne : S2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS2
          -- Every k in S2 has (p k)^3 < 2*r, hence (k + 2)^3 < 2*r, hence S2.card^3 < 2*r
          have hK_pow : S2.card ^ 3 < 2 * r := by
            -- Let kmax be max of S2; then S2.card ≤ kmax + 1 < kmax + 2 ≤ p kmax
            set kmax := S2.max' hS2_ne
            have hkmax : kmax ∈ S2 := Finset.max'_mem S2 hS2_ne
            have hcard_le : S2.card ≤ kmax + 1 := by
              have hsub : S2 ⊆ Finset.range (kmax + 1) := fun k hk =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S2 k hk))
              exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
            have h2 := (Finset.mem_filter.mp hkmax).2
            have h9 : 9 ≤ Nat.log (p kmax) B := by
              have hne : Nat.log (p kmax) B ≠ 0 := by intro h; rw [h] at h2; simp at h2
              have := le_trans (Nat.pow_le_pow_right (by omega : 0 < 3) h2) (Nat.pow_log_le_self 3 hne)
              omega
            have hB0 : B ≠ 0 := by intro h; rw [h] at h9; simp at h9
            have hp9 : (p kmax) ^ 9 ≤ B :=
              le_trans (Nat.pow_le_pow_right (p_pos kmax) h9) (Nat.pow_log_le_self (p kmax) hB0)
            have hp3 : ((p kmax) ^ 3) ^ 3 < (2 * r) ^ 3 := by
              rw [← pow_mul]; exact lt_of_le_of_lt hp9 hB
            have hp3' : (p kmax) ^ 3 < 2 * r := (Nat.pow_lt_pow_iff_left (by omega : 3 ≠ 0)).mp hp3
            have hle_p : S2.card ≤ p kmax := le_trans hcard_le (by have := p_ge_add_two kmax; omega)
            exact lt_of_le_of_lt (Nat.pow_le_pow_left hle_p 3) hp3'
          -- For every k in S2, let A = log 3 (log (p k) B) - 1; then A^3 ≤ 3^(A+1) < 3*L + 6
          set Amax := Nat.log 3 (3 * L + 5) - 1
          have hA_le : ∀ k ∈ S2, Nat.log 3 (Nat.log (p k) B) - 1 ≤ Amax := by
            intro k hk
            have hlog_le : Nat.log (p k) B ≤ 3 * L + 5 := by
              have h2le : Nat.log (p k) B ≤ Nat.log 2 B :=
                Nat.log_anti_left (by omega) (p_two_le k)
              have hB0 : B ≠ 0 := by
                have h2 := (Finset.mem_filter.mp hk).2
                intro h; rw [h] at h2; simp at h2
              have hlog2 : Nat.log 2 B < 3 * L + 6 := Nat.log_lt_of_lt_pow hB0 hB_lt2
              omega
            exact Nat.sub_le_sub_right (Nat.log_mono_right hlog_le) 1
          have hA_cube : Amax ^ 3 ≤ 3 * L + 5 := by
            have hcube_le_pow : ∀ a : ℕ, a ^ 3 ≤ 3 ^ (a + 1) := by
              intro a
              induction a with
              | zero => norm_num
              | succ a ih =>
                rcases a with _ | _ | _ | a
                · norm_num
                · norm_num
                · norm_num
                · calc (a + 3 + 1) ^ 3
                      ≤ 3 * (a + 3) ^ 3 := by
                        have hdiff : (a + 3 + 1) ^ 3 + (2 * a ^ 3 + 15 * a ^ 2 + 33 * a + 17) =
                            3 * (a + 3) ^ 3 := by ring
                        omega
                    _ ≤ 3 * 3 ^ (a + 3 + 1) := Nat.mul_le_mul_left 3 ih
                    _ = 3 ^ (a + 3 + 1 + 1) := by rw [pow_succ]; ring
            by_cases hA0 : Nat.log 3 (3 * L + 5) = 0
            · simp [Amax, hA0]
            have h1 := hcube_le_pow Amax
            rw [show Amax + 1 = Nat.log 3 (3 * L + 5) by omega] at h1
            exact le_trans h1 (Nat.pow_log_le_self 3 (by omega))
          have hsum_le : ∑ k ∈ S2, (Nat.log 3 (Nat.log (p k) B) - 1) ≤ S2.card * Amax := by
            calc ∑ k ∈ S2, (Nat.log 3 (Nat.log (p k) B) - 1)
                ≤ ∑ _k ∈ S2, Amax := Finset.sum_le_sum hA_le
              _ = S2.card * Amax := by rw [Finset.sum_const, smul_eq_mul]
          -- Show 5 * (S2.card * Amax) < r via cubing!
          have h5 : (5 * (S2.card * Amax)) ^ 3 < r ^ 3 := by
            have hmul : (S2.card * Amax) ^ 3 < (2 * r) * (3 * L + 6) := by
              rw [mul_pow]
              exact Nat.mul_lt_mul_of_lt_of_le hK_pow (by omega) (by omega)
            have hL_bound : 750 * (L + 2) < r ^ 2 := by
              have h2L : 2 ^ L ≤ r := Nat.pow_log_le_self 2 (by omega)
              have hind : ∀ n ≥ 9, 750 * (n + 2) < (2 ^ n) ^ 2 := by
                intro n hn
                induction n, hn using Nat.le_induction with
                | base => norm_num
                | succ m hm ih =>
                  have hpow : (2 ^ (m + 1)) ^ 2 = 4 * (2 ^ m) ^ 2 := by rw [pow_succ]; ring
                  omega
              exact lt_of_lt_of_le (hind L hL9) (Nat.pow_le_pow_left h2L 2)
            have hcalc : (5 * (S2.card * Amax)) ^ 3 = 125 * (S2.card * Amax) ^ 3 := by ring
            rw [hcalc]
            have h125 : 125 * ((2 * r) * (3 * L + 6)) = r * (750 * (L + 2)) := by ring
            calc 125 * (S2.card * Amax) ^ 3
                < 125 * ((2 * r) * (3 * L + 6)) := Nat.mul_lt_mul_of_pos_left hmul (by omega)
              _ = r * (750 * (L + 2)) := h125
              _ < r * r ^ 2 := Nat.mul_lt_mul_of_pos_left hL_bound (by omega)
              _ = r ^ 3 := by ring
          have h5' : 5 * (S2.card * Amax) < r :=
            (Nat.pow_lt_pow_iff_left (by omega : 3 ≠ 0)).mp h5
          omega

/-- Key `p_s < (2 * r)^3` inequality when `s ≤ r * p r` and `r ≥ 512`. -/
private lemma ps_lt_two_mul_r_cube {r s : ℕ} (hr : 512 ≤ r) (hs : s ≤ r * p r) :
    p s < (2 * r) ^ 3 := by
  by_cases hs2 : s < 2
  · have hps3 : p s ≤ 3 := by
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl
      · rw [p_zero]; omega
      · rw [p_one]
    have hlt3 : 3 < (2 * r) ^ 3 := by
      calc 3 < (2 * 512) ^ 3 := by norm_num
        _ ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  push Not at hs2
  set L := Nat.log 2 r
  have hL9 : 9 ≤ L := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have h2L : 2 ^ L ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hr_lt : r < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) r
  have hpr : p r ≤ 3 * r * (L + 2) := nth_prime_le r (by omega)
  have hs_le : s ≤ 3 * r ^ 2 * (L + 2) := by
    calc s ≤ r * p r := hs
      _ ≤ r * (3 * r * (L + 2)) := Nat.mul_le_mul_left r hpr
      _ = 3 * r ^ 2 * (L + 2) := by ring
  have hs_lt_pow : s < 2 ^ (3 * L + 5) := by
    have h3L := three_mul_add_two_le_two_pow L (by omega)
    have hr2 : r ^ 2 < 2 ^ (2 * L + 2) := by
      calc r ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hr_lt (by omega)
        _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; ring_nf
    calc s ≤ r ^ 2 * (3 * (L + 2)) := by linarith
      _ < 2 ^ (2 * L + 2) * 2 ^ (L + 3) := Nat.mul_lt_mul_of_lt_of_le hr2 h3L (by positivity)
      _ = 2 ^ (3 * L + 5) := by rw [← pow_add]; ring_nf
  have hlogs : Nat.log 2 s + 2 ≤ 3 * L + 6 := by
    have := Nat.log_lt_of_lt_pow (by omega : s ≠ 0) hs_lt_pow
    omega
  have hps : p s ≤ 3 * s * (Nat.log 2 s + 2) := nth_prime_le s hs2
  have h27 : 27 * (L + 2) ^ 2 < 8 * r := by
    have hind : ∀ n ≥ 9, 27 * (n + 2) ^ 2 < 8 * 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h1 : 27 * (m + 1 + 2) ^ 2 ≤ 2 * (27 * (m + 2) ^ 2) := by nlinarith
        have h2 : 8 * 2 ^ (m + 1) = 2 * (8 * 2 ^ m) := by rw [pow_succ]; ring
        omega
    exact lt_of_lt_of_le (hind L hL9) (Nat.mul_le_mul_left 8 h2L)
  calc p s ≤ 3 * s * (Nat.log 2 s + 2) := hps
    _ ≤ 3 * (3 * r ^ 2 * (L + 2)) * (3 * L + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs_le) hlogs
    _ = r ^ 2 * (27 * (L + 2) ^ 2) := by ring
    _ < r ^ 2 * (8 * r) := Nat.mul_lt_mul_of_pos_left h27 (by positivity)
    _ = (2 * r) ^ 3 := by ring

/-- Clean Standalone Lemma with `e 0 < p (r / 16)` (works for ALL `r ≥ 512`!). -/
private lemma InSeq_of_large_r_and_small_e0' {x : ℕ} (hx : 1 ≤ x)
    (hr : 512 ≤ (A005179 x).primeFactors.card)
    (he0 : (A005179 x).factorization (p 0) < p ((A005179 x).primeFactors.card / 16)) :
    InSeq (A005179 x) := by
  set c := A005179 x
  set r := c.primeFactors.card
  set m := A005179 c
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hx
  refine InSeq_of_forall_le hx fun i hi => ?_
  by_contra hlt
  push Not at hlt
  set e := c.factorization (p i)
  set M := e + 1
  have hrs : r ≤ s := omega_A005179_mono hx
  have hf_pos : 1 ≤ m.factorization (p i) :=
    (A005179_factorization_pos_iff hc i).mpr (lt_of_lt_of_le hi hrs)
  have hlt' : m.factorization (p i) < e := hlt
  have he2 : 2 ≤ e := by omega
  have hM3 : 3 ≤ M := by omega
  have he_lt : e < p (r / 16) :=
    lt_of_le_of_lt (A005179_factorization_antitone hx (Nat.zero_le i)) he0
  have ht_le : e.primeCounting ≤ r / 16 := lt_p_iff_primeCounting_le.mp he_lt
  have hs_le : s ≤ r * p r := by
    have h1 : s ≤ omega_tot c := by
      rw [omega_tot_eq_sum_g hc]
      calc s = ∑ _k ∈ Finset.range s, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpos : 0 < m.factorization (p k) :=
              (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
            exact omega_tot_pos_of_two_le (by omega)
    have h2 : omega_tot c ≤ r * c.factorization (p 0) := by
      rw [omega_tot_A005179 hx]
      calc ∑ j ∈ Finset.range r, c.factorization (p j)
          ≤ ∑ _j ∈ Finset.range r, c.factorization (p 0) :=
            Finset.sum_le_sum fun j _ => A005179_factorization_antitone hx (Nat.zero_le j)
        _ = r * c.factorization (p 0) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h3 : c.factorization (p 0) ≤ p r := le_trans he0.le (p_mono (by omega))
    exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left r h3))
  have hps_lt : p s < (2 * r) ^ 3 := ps_lt_two_mul_r_cube hr hs_le
  have hup : omega_ge M c ≤ i + ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) :=
    omega_ge_upper_of_f_lt hc hlt
  have hK : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) ≤
      11 + 8 * (2 * r / 30) + r / 5 := by
    calc ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s))
        ≤ ∑ k ∈ Finset.range i, Nat.log 3 (Nat.log (p k) (p s)) :=
          Finset.sum_le_sum fun k _ => Nat.log_anti_left (by omega) hM3
      _ ≤ 11 + 8 * (2 * r / 30) + r / 5 := sum_log3_log_bound hr hps_lt
  have hlo : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
    omega_ge_lower1_simple hx hi he2 (show 2 * e.primeCounting ≤ r by omega)
  omega

/-- For large `s ≥ 1024`, `∑ k ∈ range s, Nat.log 2 (Nat.log (p k) (p s)) ≤ s`. -/
private lemma sum_log2_log_le_self {s : ℕ} (hs : 1024 ≤ s) :
    ∑ k ∈ Finset.range s, Nat.log 2 (Nat.log (p k) (p s)) ≤ s := by
  set L := Nat.log 2 s
  have hL9 : 10 ≤ L := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have h2L : 2 ^ L ≤ s := Nat.pow_log_le_self 2 (by omega)
  have hs_lt : s < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) s
  have hps_le : p s ≤ 3 * s * (L + 2) := nth_prime_le s (by omega)
  have hps_lt_sq : p s < (s / 4) ^ 2 := by
    have h4 : 48 * (L + 2) + 8 < s := by
      have hind : ∀ n ≥ 10, 48 * (n + 2) + 8 < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          omega
      exact lt_of_lt_of_le (hind L hL9) h2L
    set q := s / 4
    have hq_ge : 12 * (L + 2) + 2 ≤ q := by omega
    have hs_le_q : s ≤ 4 * q + 3 := by omega
    have hmul : 3 * s * (L + 2) ≤ 3 * (4 * q + 3) * (L + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hs_le_q)
    have hquad : 3 * (4 * q + 3) * (L + 2) < q ^ 2 := by nlinarith
    omega
  -- Split each term into `log 2 (log (p k) (p s))`
  -- If log 2 (log (p k) (p s)) ≥ 1, then (p k)^2 ≤ p s < (s/4)^2 => p k < s/4 => k < s/4!
  -- And each term is ≤ log 2 (log 2 (p s)) ≤ 4! Wait: for general s, log 2 (log 2 (p s)) ≤ L,
  -- actually (log 2 (log 2 (p s))) * (s/4) could exceed s if L > 4!
  -- Better: split a = 1 (count ≤ s/4) and a ≥ 2 ((p k)^4 ≤ p s < (s/4)^2 => (p k)^2 < s/4, and 2^(2^a) ≤ p s < s^2 => 2^a < 2*(L+1) => a ≤ L)!
  -- Even simpler: (p k)^4 < s^2 => (p k)^2 < s => k^2 < s, and (a - 1)^2 ≤ 2^a < 2*(L+1), so (k * (a-1))^2 < 2 * s * (L + 1) < (s / 2)^2!
  have hsplit : ∀ t : ℕ, t ≤ (if 1 ≤ t then 1 else 0) + (t - 1) := by intro t; split_ifs <;> omega
  calc ∑ k ∈ Finset.range s, Nat.log 2 (Nat.log (p k) (p s))
      ≤ ((Finset.range s).filter (fun k => 1 ≤ Nat.log 2 (Nat.log (p k) (p s)))).card +
          ∑ k ∈ Finset.range s, (Nat.log 2 (Nat.log (p k) (p s)) - 1) := by
        calc _ ≤ ∑ k ∈ Finset.range s,
                ((if 1 ≤ Nat.log 2 (Nat.log (p k) (p s)) then 1 else 0) +
                 (Nat.log 2 (Nat.log (p k) (p s)) - 1)) :=
              Finset.sum_le_sum fun k _ => hsplit _
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    _ ≤ s / 4 + s / 2 := by
        refine Nat.add_le_add ?_ ?_
        · have hsub : (Finset.range s).filter (fun k => 1 ≤ Nat.log 2 (Nat.log (p k) (p s))) ⊆
              Finset.range (s / 4) := by
            intro k hk
            have h1 := (Finset.mem_filter.mp hk).2
            have h2 : 2 ≤ Nat.log (p k) (p s) := by
              have hne : Nat.log (p k) (p s) ≠ 0 := by intro h; rw [h] at h1; simp at h1
              have := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) h1) (Nat.pow_log_le_self 2 hne)
              omega
            have hp2 : (p k) ^ 2 ≤ p s :=
              le_trans (Nat.pow_le_pow_right (p_pos k) h2) (Nat.pow_log_le_self (p k) (p_pos s).ne')
            have hpk : p k < s / 4 :=
              (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp (lt_of_le_of_lt hp2 hps_lt_sq)
            have := p_ge_add_two k
            exact Finset.mem_range.mpr (by omega)
          exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
        · set S2 := (Finset.range s).filter (fun k => 2 ≤ Nat.log 2 (Nat.log (p k) (p s)))
          have hsum2 : ∑ k ∈ Finset.range s, (Nat.log 2 (Nat.log (p k) (p s)) - 1) =
              ∑ k ∈ S2, (Nat.log 2 (Nat.log (p k) (p s)) - 1) := by
            have h0 : ∑ k ∈ (Finset.range s).filter (fun k => ¬ 2 ≤ Nat.log 2 (Nat.log (p k) (p s))),
                (Nat.log 2 (Nat.log (p k) (p s)) - 1) = 0 :=
              Finset.sum_eq_zero fun k hk => by have := (Finset.mem_filter.mp hk).2; omega
            have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range s)
              (fun k => 2 ≤ Nat.log 2 (Nat.log (p k) (p s))) (f := fun k => Nat.log 2 (Nat.log (p k) (p s)) - 1)
            rw [h0, add_zero] at hsp
            exact hsp.symm
          rw [hsum2]
          by_cases hS2 : S2 = ∅
          · simp [hS2]
          have hS2_ne : S2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS2
          have hK_sq : S2.card ^ 2 < s / 4 := by
            set kmax := S2.max' hS2_ne
            have hkmax := Finset.max'_mem S2 hS2_ne
            have hcard_le : S2.card ≤ kmax + 1 := by
              have hsub : S2 ⊆ Finset.range (kmax + 1) := fun k hk =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S2 k hk))
              exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
            have h2 := (Finset.mem_filter.mp hkmax).2
            have h4 : 4 ≤ Nat.log (p kmax) (p s) := by
              have hne : Nat.log (p kmax) (p s) ≠ 0 := by intro h; rw [h] at h2; simp at h2
              have := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) h2) (Nat.pow_log_le_self 2 hne)
              omega
            have hp4 : (p kmax) ^ 4 ≤ p s :=
              le_trans (Nat.pow_le_pow_right (p_pos kmax) h4) (Nat.pow_log_le_self (p kmax) (p_pos s).ne')
            have hp2 : ((p kmax) ^ 2) ^ 2 < (s / 4) ^ 2 := by
              rw [← pow_mul]; exact lt_of_le_of_lt hp4 hps_lt_sq
            have hp2' : (p kmax) ^ 2 < s / 4 :=
              (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp hp2
            have hle_p : S2.card ≤ p kmax := le_trans hcard_le (by have := p_ge_add_two kmax; omega)
            exact lt_of_le_of_lt (Nat.pow_le_pow_left hle_p 2) hp2'
          have hps_lt_pow : p s < 2 ^ (2 * L + 2) := by
            calc p s < (s / 4) ^ 2 := hps_lt_sq
              _ ≤ s ^ 2 := Nat.pow_le_pow_left (Nat.div_le_self s 4) 2
              _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hs_lt (by omega)
              _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; ring_nf
          set Amax := Nat.log 2 (2 * L + 1) - 1
          have hA_le : ∀ k ∈ S2, Nat.log 2 (Nat.log (p k) (p s)) - 1 ≤ Amax := by
            intro k _
            have h1 : Nat.log (p k) (p s) ≤ Nat.log 2 (p s) := Nat.log_anti_left (by omega) (p_two_le k)
            have h2 : Nat.log 2 (p s) < 2 * L + 2 := Nat.log_lt_of_lt_pow (p_pos s).ne' hps_lt_pow
            exact Nat.sub_le_sub_right (Nat.log_mono_right (by omega)) 1
          have hA_sq : Amax ^ 2 ≤ 2 * (2 * L + 1) := by
            have hsq : ∀ a : ℕ, a ^ 2 ≤ 2 * 2 ^ (a + 1) := by
              intro a
              induction a with
              | zero => norm_num
              | succ a ih =>
                rcases a with _ | _ | _ | a
                · norm_num
                · norm_num
                · norm_num
                · calc (a + 3 + 1) ^ 2
                      ≤ 2 * (a + 3) ^ 2 := by
                        have hdiff : (a + 3 + 1) ^ 2 + (a ^ 2 + 4 * a + 2) = 2 * (a + 3) ^ 2 := by ring
                        omega
                    _ ≤ 2 * (2 * 2 ^ (a + 3 + 1)) := Nat.mul_le_mul_left 2 ih
                    _ = 2 * 2 ^ (a + 3 + 1 + 1) := by rw [pow_succ]; ring
            by_cases h0 : Nat.log 2 (2 * L + 1) = 0
            · simp [Amax, h0]
            have h1 := hsq Amax
            rw [show Amax + 1 = Nat.log 2 (2 * L + 1) by omega] at h1
            exact le_trans h1 (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
          have hsum_le : ∑ k ∈ S2, (Nat.log 2 (Nat.log (p k) (p s)) - 1) ≤ S2.card * Amax := by
            calc _ ≤ ∑ _k ∈ S2, Amax := Finset.sum_le_sum hA_le
              _ = S2.card * Amax := by rw [Finset.sum_const, smul_eq_mul]
          have h2A : (2 * (S2.card * Amax)) ^ 2 < s ^ 2 := by
            have hmul : (S2.card * Amax) ^ 2 < (s / 4) * (4 * L + 3) := by
              rw [mul_pow]
              exact Nat.mul_lt_mul_of_lt_of_le hK_sq (by omega) (by omega)
            have hL_bd : 4 * L + 3 < s := by
              have hind : ∀ n ≥ 10, 4 * n + 3 < 2 ^ n := by
                intro n hn
                induction n, hn using Nat.le_induction with
                | base => norm_num
                | succ m hm ih =>
                  have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
                  omega
              exact lt_of_lt_of_le (hind L hL9) h2L
            have h4 : 4 * (s / 4) ≤ s := by omega
            calc (2 * (S2.card * Amax)) ^ 2 = 4 * (S2.card * Amax) ^ 2 := by ring
              _ < 4 * ((s / 4) * (4 * L + 3)) := Nat.mul_lt_mul_of_pos_left hmul (by omega)
              _ = (4 * (s / 4)) * (4 * L + 3) := by ring
              _ ≤ s * (4 * L + 3) := Nat.mul_le_mul_right _ h4
              _ < s * s := Nat.mul_lt_mul_of_pos_left hL_bd (by omega)
              _ = s ^ 2 := by ring
          have h2A' : 2 * (S2.card * Amax) < s :=
            (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp h2A
          omega
    _ ≤ s := by omega

/-- Conjecture 2: for every `b ≥ 1`, some iterate `A005179^[k] b` (`k ≥ 1`) is in `InSeq`. -/
private theorem conjecture2 (b : ℕ) (hb : 1 ≤ b) :
    ∃ k : ℕ, 1 ≤ k ∧ InSeq (A005179^[k] b) := by
  by_contra hall
  push Not at hall
  let seq : ℕ → ℕ := fun k => A005179^[k] b
  have hseq_succ : ∀ k, seq (k + 1) = A005179 (seq k) := fun k => Function.iterate_succ_apply' A005179 k b
  have hseq_pos : ∀ k, 1 ≤ seq k := by
    intro k; induction k with
    | zero => exact hb
    | succ k ih => rw [hseq_succ]; exact A005179_pos ih
  -- Every seq k (k ≥ 1) is ≥ 3 since 1, 2 ∈ InSeq
  have hseq_ge3 : ∀ k, 1 ≤ k → 3 ≤ seq k := by
    intro k hk
    have hnot : ¬ InSeq (seq k) := hall k hk
    have hpos := hseq_pos k
    by_contra hlt
    have : seq k = 1 ∨ seq k = 2 := by omega
    rcases this with h1 | h2
    · exact hnot ⟨by omega, by rw [h1, A005179_one]⟩
    · exact hnot ⟨by omega, by rw [h2, A005179_two]⟩
  -- Strictly increasing for k ≥ 1
  have hseq_lt : ∀ k, 1 ≤ k → seq k < seq (k + 1) := by
    intro k hk; rw [hseq_succ]; exact A005179_gt (hseq_ge3 k hk)
  have hseq_ge_add : ∀ k d, 1 ≤ k → seq k + d ≤ seq (k + d) := by
    intro k d hk
    induction d with
    | zero => simp
    | succ d ih =>
      have := hseq_lt (k + d) (by omega)
      rw [show k + (d + 1) = (k + d) + 1 by omega]
      omega
  -- r k := (seq k).primeFactors.card is monotone non-decreasing for k ≥ 1
  let rk : ℕ → ℕ := fun k => (seq k).primeFactors.card
  have hrk_mono : ∀ k, 1 ≤ k → rk k ≤ rk (k + 1) := by
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    simp only [rk, hseq_succ]
    exact omega_A005179_mono (hseq_pos k')
  have hrk_mono_le : ∀ a c, 1 ≤ a → a ≤ c → rk a ≤ rk c := by
    intro a c ha hac
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega]
      exact le_trans (ih (by omega)) (hrk_mono (a + d) (by omega))
  -- Claim: rk is unbounded!
  have hrk_unbdd : ∀ R : ℕ, ∃ k, 1 ≤ k ∧ R ≤ rk k := by
    intro R
    by_contra hbdd
    push Not at hbdd
    -- rk is bounded above by R on {k ≥ 1}, so achieves a maximum at some K ≥ 1
    have hex_max : ∃ K, 1 ≤ K ∧ ∀ k, K ≤ k → rk k = rk K := by
      let P : ℕ → Prop := fun M => ∀ k, 1 ≤ k → rk k ≤ M
      have hP : ∃ M, P M := ⟨R, fun k hk => (hbdd k hk).le⟩
      classical
      set M := Nat.find hP
      have hM : P M := Nat.find_spec hP
      have hM_hit : ∃ K, 1 ≤ K ∧ rk K = M := by
        by_cases hM0 : M = 0
        · exact ⟨1, le_rfl, by have := hM 1 le_rfl; omega⟩
        · have hnot := Nat.find_min hP (by omega : M - 1 < M)
          simp only [P, not_forall, not_le] at hnot
          rcases hnot with ⟨K, hK1, hKgt⟩
          exact ⟨K, hK1, by have := hM K hK1; omega⟩
      rcases hM_hit with ⟨K, hK1, hKM⟩
      exact ⟨K, hK1, fun k hk => le_antisymm (by rw [hKM]; exact hM k (by omega))
        (hrk_mono_le K k hK1 hk)⟩
    rcases hex_max with ⟨K, hK1, hKconst⟩
    set r := rk K
    -- For every k ≥ K, rk (k + 1) = r = rk k, so omega_tot (seq k) is bounded by M0
    set M0 := r + ∑ j ∈ Finset.range r, Nat.log 2 (Nat.log (p j) (p r))
    have hseq_bdd : ∀ k, K ≤ k → seq k ≤ (p r) ^ M0 := by
      intro k hk
      have h1 : omega_tot (seq k) ≤ M0 := by
        have := omega_tot_le_s_add_sum (hseq_pos k)
        have hstep : (A005179 (seq k)).primeFactors.card = r := by
          rw [← hseq_succ]; exact hKconst (k + 1) (by omega)
        simpa [M0, hstep] using this
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
      have hseqk : seq k = A005179 (seq k') := by rw [hk', hseq_succ]
      have hrr : (seq k).primeFactors.card = r := hKconst k hk
      have hprod : seq k = ∏ j ∈ Finset.range r, (p j) ^ ((seq k).factorization (p j)) := by
        rw [← hrr, hseqk]; exact A005179_eq_prod (hseq_pos k')
      have hom : ∑ j ∈ Finset.range r, (seq k).factorization (p j) = omega_tot (seq k) := by
        rw [← hrr, hseqk]; exact (omega_tot_A005179 (hseq_pos k')).symm
      calc seq k = ∏ j ∈ Finset.range r, (p j) ^ ((seq k).factorization (p j)) := hprod
        _ ≤ ∏ j ∈ Finset.range r, (p r) ^ ((seq k).factorization (p j)) :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj =>
              Nat.pow_le_pow_left (p_mono (Finset.mem_range.mp hj).le) _
        _ = (p r) ^ (∑ j ∈ Finset.range r, (seq k).factorization (p j)) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = (p r) ^ omega_tot (seq k) := by rw [hom]
        _ ≤ (p r) ^ M0 := Nat.pow_le_pow_right (p_pos r) h1
    have hbig := hseq_ge_add K ((p r) ^ M0 + 1) hK1
    have hle := hseq_bdd (K + ((p r) ^ M0 + 1)) (by omega)
    omega
  -- Pick k ≥ 1 with rk k ≥ 2 ^ 1210 (big enough for everything!)
  rcases hrk_unbdd (2 ^ 1210) with ⟨k, hk1, hrk_big⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
  have hseqk : seq k = A005179 (seq k') := by rw [hk', hseq_succ]
  have hrk512 : 512 ≤ rk k :=
    le_trans (show 512 ≤ 2 ^ 1210 from le_trans (by norm_num : 512 ≤ 2 ^ 9)
      (Nat.pow_le_pow_right (by omega) (by omega))) hrk_big
  -- Since ¬ InSeq (seq k) and rk k ≥ 512, Standalone Lemma forces e_0(seq k) ≥ p (rk k / 16)
  have he0_ge : p (rk k / 16) ≤ (seq k).factorization (p 0) := by
    by_contra hlt
    push Not at hlt
    have hin : InSeq (seq k) := by
      rw [hseqk]
      refine InSeq_of_large_r_and_small_e0' (hseq_pos k') ?_ ?_
      · rw [← hseqk]; exact hrk512
      · rw [← hseqk]; exact hlt
    exact hall k hk1 hin
  -- Lower bound on p (rk k / 16) using primorial_primeCounting_bound with k = 1200
  have hp_big : 36 * rk k ≤ p (rk k / 16) := by
    set m := rk k / 16
    have hm : 64 * 2 ^ 1200 ≤ m := by
      have heq : 16 * (64 * 2 ^ 1200) = 2 ^ 1210 := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, show (64 : ℕ) = 2 ^ 6 by norm_num,
            ← pow_add, ← pow_add]
      omega
    have hpb := primorial_primeCounting_bound 1200 (p m)
    rw [primeCounting_p] at hpb
    -- 1200 * (m + 1) ≤ 1200 * 2^1200 + 2 * p m => 590 * m ≤ p m => 36 * rk k ≤ p m
    have h1 : 1200 * 2 ^ 1200 ≤ 20 * m := by omega
    have h2 : 590 * m ≤ p m := by omega
    have h3 : 16 * m + 15 ≥ rk k := by omega
    omega
  -- omega_tot (seq k) ≥ e_0(seq k) ≥ 36 * rk k
  have hom_ge : 36 * rk k ≤ omega_tot (seq k) := by
    have h0 : 0 ∈ Finset.range (rk k) := Finset.mem_range.mpr (by omega)
    have hle : (seq k).factorization (p 0) ≤ omega_tot (seq k) := by
      have hsum : omega_tot (seq k) = ∑ j ∈ Finset.range (rk k), (seq k).factorization (p j) := by
        simp only [rk, hseqk]
        exact omega_tot_A005179 (hseq_pos k')
      rw [hsum]
      exact Finset.single_le_sum (f := fun j => (seq k).factorization (p j))
        (fun _ _ => Nat.zero_le _) h0
    omega
  -- Upper bound on omega_tot (seq k) ≤ 2 * rk (k + 1)
  have hrk1_1024 : 1024 ≤ rk (k + 1) :=
    le_trans (le_trans (show 1024 ≤ 2 ^ 1210 from le_trans (by norm_num : 1024 ≤ 2 ^ 10)
      (Nat.pow_le_pow_right (by omega) (by omega))) hrk_big) (hrk_mono k hk1)
  have hrk1_512 : 512 ≤ rk (k + 1) := by omega
  have hom_le : omega_tot (seq k) ≤ 2 * rk (k + 1) := by
    have h1 := omega_tot_le_s_add_sum (hseq_pos k)
    have h2 : (A005179 (seq k)).primeFactors.card = rk (k + 1) := by rw [← hseq_succ]
    rw [h2] at h1
    have h3 := sum_log2_log_le_self hrk1_1024
    omega
  have hrk1_ge : 18 * rk k ≤ rk (k + 1) := by omega
  have hrk_le_div : rk k ≤ rk (k + 1) / 16 := by omega
  -- Now bound e_0(seq (k + 1)) < p (rk (k + 1) / 16)
  set g0 := (seq (k + 1)).factorization (p 0) + 1
  have hg0_dvd : g0 ∣ seq k := by
    have hprod : ∏ i ∈ Finset.range (rk (k + 1)), ((seq (k + 1)).factorization (p i) + 1) = seq k := by
      rw [hseq_succ]
      simpa [← hseq_succ, rk] using A005179_prod_d (hseq_pos k)
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have hg0_ge2 : 2 ≤ g0 := by
    have hpos : 0 < (seq (k + 1)).factorization (p 0) := by
      rw [hseq_succ]
      exact (A005179_factorization_pos_iff (hseq_pos k) 0).mpr
        (by rw [← hseq_succ]; show 0 < rk (k + 1); omega)
    omega
  have hg0_lt : g0 < p (rk (k + 1) / 16) := by
    by_cases hgP : g0.Prime
    · -- g0 is a prime factor of seq k, so g0 ≤ p (rk k - 1) < p (rk k) ≤ p (rk (k + 1) / 16)
      have hmem : g0 ∈ (seq k).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hgP, hg0_dvd, by have := hseq_pos k; omega⟩
      have hpf : (seq k).primeFactors = (Finset.range (rk k)).image p := by
        simp only [rk, hseqk]
        exact A005179_primeFactors_eq (hseq_pos k')
      rw [hpf, Finset.mem_image] at hmem
      rcases hmem with ⟨j, hj, hjp⟩
      rw [← hjp]
      exact p_strictMono (lt_of_lt_of_le (Finset.mem_range.mp hj) hrk_le_div)
    · -- g0 is composite: write g0 = u * v with u = g0.minFac, 2 ≤ u ≤ v
      set u := g0.minFac
      set v := g0 / u
      have huP : u.Prime := Nat.minFac_prime (by omega)
      have huv : g0 = u * v := (Nat.mul_div_cancel' (Nat.minFac_dvd g0)).symm
      have hu_le_v : u ≤ v := by
        have hsq : u ^ 2 ≤ g0 := Nat.minFac_sq_le_self (by omega) hgP
        rw [sq, huv] at hsq
        exact Nat.le_of_mul_le_mul_left hsq huP.pos
      have hv2 : 2 ≤ v := le_trans huP.two_le hu_le_v
      have hnm : (p 0) ^ v ≤ p (rk (k + 1)) := by
        have := A005179_no_merge (hseq_pos k) (k := 0)
          (by rw [← hseq_succ]; show 0 < rk (k + 1); omega)
          (by rw [← hseq_succ]; exact huv) huP.two_le hv2
        simpa [← hseq_succ, rk] using this
      rw [p_zero] at hnm
      have hv_le : v ≤ Nat.log 2 (p (rk (k + 1))) := Nat.le_log_of_pow_le (by omega) hnm
      have hg0_sq : g0 ≤ (Nat.log 2 (p (rk (k + 1)))) ^ 2 := by
        calc g0 = u * v := huv
          _ ≤ v * v := Nat.mul_le_mul_right v hu_le_v
          _ = v ^ 2 := by ring
          _ ≤ (Nat.log 2 (p (rk (k + 1)))) ^ 2 := Nat.pow_le_pow_left hv_le 2
      -- Show (Nat.log 2 (p s))^2 < p (s / 16) for s := rk (k + 1) ≥ 2 ^ 1210
      set s := rk (k + 1)
      set Ls := Nat.log 2 s
      have hs_big : 2 ^ 16 ≤ s :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ 1210))
          (le_trans hrk_big (hrk_mono k hk1))
      have hLs16 : 16 ≤ Ls := Nat.le_log_of_pow_le (by omega) hs_big
      have hs_lt : s < 2 ^ (Ls + 1) := Nat.lt_pow_succ_log_self (by omega) s
      have hps_lt : p s < 2 ^ (2 * Ls + 4) := by
        have h1 : p s ≤ 3 * s * (Ls + 2) := nth_prime_le s (by omega)
        have h3L := three_mul_add_two_le_two_pow Ls (by omega)
        have hmul : s * (3 * (Ls + 2)) < 2 ^ (Ls + 1) * 2 ^ (Ls + 3) :=
          Nat.mul_lt_mul_of_lt_of_le hs_lt h3L (by positivity)
        rw [← pow_add, show (Ls + 1) + (Ls + 3) = 2 * Ls + 4 by omega] at hmul
        have : 3 * s * (Ls + 2) = s * (3 * (Ls + 2)) := by ring
        omega
      have hlogps : Nat.log 2 (p s) ≤ 2 * Ls + 3 := by
        have := Nat.log_lt_of_lt_pow (p_pos s).ne' hps_lt
        omega
      have hsq_lt : (2 * Ls + 3) ^ 2 < s / 16 := by
        have h2Ls : 2 ^ Ls ≤ s := Nat.pow_log_le_self 2 (by omega)
        have hind : ∀ n ≥ 16, 16 * ((2 * n + 3) ^ 2 + 1) ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have h1 : 16 * ((2 * (m + 1) + 3) ^ 2 + 1) ≤ 2 * (16 * ((2 * m + 3) ^ 2 + 1)) := by nlinarith
            have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
            omega
        have := le_trans (hind Ls hLs16) h2Ls
        omega
      have hp_ge := p_ge_add_two (s / 16)
      have hlog_sq : (Nat.log 2 (p s)) ^ 2 ≤ (2 * Ls + 3) ^ 2 := Nat.pow_le_pow_left hlogps 2
      omega
  have hin1 : InSeq (seq (k + 1)) := by
    rw [hseq_succ]
    refine InSeq_of_large_r_and_small_e0' (hseq_pos k) ?_ ?_
    · rw [← hseq_succ]; exact hrk1_512
    · rw [← hseq_succ]; show (seq (k + 1)).factorization (p 0) < p (rk (k + 1) / 16); omega
  exact hall (k + 1) (by omega) hin1

/-! ## Section 5: Conjecture 1 (`InSeq b → InSeq (A005179 b)`) -/

/-- For `c = A005179 b` with `b ∣ c`, each `d k = e k + 1` (`k < r`) is either a prime `≤ p (r - 1)`,
    or composite `u * v` (`u = d.minFac`, `2 ≤ u ≤ v`) with `(p k)^v ≤ p r`. -/
private lemma d_k_cases_of_inSeq {b k : ℕ} (hb : InSeq b)
    (hk : k < (A005179 b).primeFactors.card) :
    let d := (A005179 b).factorization (p k) + 1
    (d.Prime ∧ d ≤ p ((A005179 b).primeFactors.card - 1)) ∨
    (¬ d.Prime ∧ 2 ≤ d.minFac ∧ d.minFac ≤ d / d.minFac ∧ d = d.minFac * (d / d.minFac) ∧
      (p k) ^ (d / d.minFac) ≤ p (A005179 b).primeFactors.card) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set d := c.factorization (p k) + 1
  have hd2 : 2 ≤ d := by
    have : 0 < c.factorization (p k) := (A005179_factorization_pos_iff hb.1 k).mpr hk
    omega
  by_cases hdP : d.Prime
  · left
    refine ⟨hdP, ?_⟩
    have hd_dvd_b : d ∣ b := by
      rw [← A005179_prod_d hb.1]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
    have hd_dvd_c : d ∣ c := dvd_trans hd_dvd_b hb.2
    have hmem : d ∈ c.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hdP, hd_dvd_c, A005179_ne_zero hb.1⟩
    rw [A005179_primeFactors_eq hb.1, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjp⟩
    rw [← hjp]
    have hjr : j < r := Finset.mem_range.mp hj
    exact p_mono (show j ≤ r - 1 by omega)
  · right
    set u := d.minFac
    set v := d / u
    have huP : u.Prime := Nat.minFac_prime (by omega)
    have huv : d = u * v := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
    have hu_le_v : u ≤ v := by
      have hsq : u ^ 2 ≤ d := Nat.minFac_sq_le_self (by omega) hdP
      rw [sq, huv] at hsq
      exact Nat.le_of_mul_le_mul_left hsq huP.pos
    have hv2 : 2 ≤ v := le_trans huP.two_le hu_le_v
    have hnm : (p k) ^ v ≤ p r := A005179_no_merge hb.1 hk huv huP.two_le hv2
    exact ⟨hdP, huP.two_le, hu_le_v, huv, hnm⟩

private lemma d_k_le_log_sq_of_comp {b k : ℕ} (hb : InSeq b)
    (hk : k < (A005179 b).primeFactors.card)
    (hcomp : ¬ ((A005179 b).factorization (p k) + 1).Prime) :
    (A005179 b).factorization (p k) + 1 ≤
      (Nat.log (p k) (p (A005179 b).primeFactors.card)) ^ 2 := by
  rcases d_k_cases_of_inSeq hb hk with ⟨hP, _⟩ | ⟨_, _, hu_le_v, huv, hnm⟩
  · exact absurd hP hcomp
  · set d := (A005179 b).factorization (p k) + 1
    have hv_le : d / d.minFac ≤ Nat.log (p k) (p (A005179 b).primeFactors.card) :=
      Nat.le_log_of_pow_le (p_prime k).one_lt hnm
    calc d = d.minFac * (d / d.minFac) := huv
      _ ≤ (d / d.minFac) * (d / d.minFac) := Nat.mul_le_mul_right _ hu_le_v
      _ = (d / d.minFac) ^ 2 := by ring
      _ ≤ (Nat.log (p k) (p (A005179 b).primeFactors.card)) ^ 2 := Nat.pow_le_pow_left hv_le 2

private lemma swap_split_at_M {b k i u v : ℕ} (hb : 1 ≤ b)
    (hki : k < i) (hir : i < (A005179 b).primeFactors.card)
    (huv : (A005179 b).factorization (p k) + 1 = u * v)
    (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hvM : v < (A005179 b).factorization (p i) + 1) :
    (p k) ^ (u * v - ((A005179 b).factorization (p i) + 1)) *
      (p (k + 1)) ^ (((A005179 b).factorization (p i) + 1) - v) ≤
      (p (A005179 b).primeFactors.card) ^ (u - 1) := by
  set c := A005179 b
  set M := c.factorization (p i) + 1
  set d1 := c.factorization (p (k + 1)) + 1
  have hMd1 : M ≤ d1 := by
    have : c.factorization (p i) ≤ c.factorization (p (k + 1)) :=
      A005179_factorization_antitone hb (by omega)
    omega
  have hd1_uv : d1 ≤ u * v := by
    have : c.factorization (p (k + 1)) ≤ c.factorization (p k) :=
      A005179_factorization_antitone hb (by omega)
    omega
  have hss := A005179_swap_split hb (k := k) (j := k + 1) (by omega)
    (show k + 1 < c.primeFactors.card by omega) huv hu hv (show v < d1 by omega)
  have hpk_le : p k ≤ p (k + 1) := p_mono (by omega)
  have hmono : (p k) ^ (u * v - M) * (p (k + 1)) ^ (M - v) ≤
      (p k) ^ (u * v - d1) * (p (k + 1)) ^ (d1 - v) := by
    have he1 : u * v - M = (u * v - d1) + (d1 - M) := by omega
    have he2 : d1 - v = (d1 - M) + (M - v) := by omega
    rw [he1, he2, pow_add, pow_add]
    calc (p k) ^ (u * v - d1) * (p k) ^ (d1 - M) * (p (k + 1)) ^ (M - v)
        ≤ (p k) ^ (u * v - d1) * (p (k + 1)) ^ (d1 - M) * (p (k + 1)) ^ (M - v) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpk_le _))
      _ = (p k) ^ (u * v - d1) * ((p (k + 1)) ^ (d1 - M) * (p (k + 1)) ^ (M - v)) := by ring
  exact le_trans hmono hss

/-! ### Part 5A: `r ≥ 512` (100% symbolic pure-`ℕ` proof) -/

private lemma conjecture1_large {b : ℕ} (hb : InSeq b)
    (hr : 512 ≤ (A005179 b).primeFactors.card) :
    InSeq (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set m := A005179 c
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hb.1
  set L := Nat.log 2 r
  have hL9 : 9 ≤ L := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have h2L : 2 ^ L ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hr_lt : r < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) r
  have hpr_lt : p r < 2 ^ (2 * L + 4) := by
    have h1 : p r ≤ 3 * r * (L + 2) := nth_prime_le r (by omega)
    have h3L := three_mul_add_two_le_two_pow L (by omega)
    have hmul : r * (3 * (L + 2)) < 2 ^ (L + 1) * 2 ^ (L + 3) :=
      Nat.mul_lt_mul_of_lt_of_le hr_lt h3L (by positivity)
    rw [← pow_add, show (L + 1) + (L + 3) = 2 * L + 4 by omega] at hmul
    have : 3 * r * (L + 2) = r * (3 * (L + 2)) := by ring
    omega
  have hlogpr : Nat.log 2 (p r) ≤ 2 * L + 3 := by
    have := Nat.log_lt_of_lt_pow (p_pos r).ne' hpr_lt
    omega
  have hsq_le_r : (2 * L + 3) ^ 2 ≤ r := by
    have hind : ∀ n ≥ 9, (2 * n + 3) ^ 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h1 : (2 * (k + 1) + 3) ^ 2 ≤ 2 * (2 * k + 3) ^ 2 := by nlinarith
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
    exact le_trans (hind L hL9) h2L
  -- Every d k ≤ p (r - 1) ≤ p r
  have hdk_le : ∀ k < r, c.factorization (p k) + 1 ≤ p (r - 1) := by
    intro k hk
    rcases d_k_cases_of_inSeq hb hk with ⟨_, hle⟩ | ⟨hcomp, _⟩
    · exact hle
    · have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
        d_k_le_log_sq_of_comp hb hk hcomp
      have h2 : Nat.log (p k) (p r) ≤ Nat.log 2 (p r) := Nat.log_anti_left (by omega) (p_two_le k)
      have h3 : (Nat.log (p k) (p r)) ^ 2 ≤ (2 * L + 3) ^ 2 :=
        Nat.pow_le_pow_left (le_trans h2 hlogpr) 2
      have h4 := p_ge_add_two (r - 1)
      omega
  have hs_le : s ≤ r * p r := by
    have h1 : s ≤ omega_tot c := by
      rw [omega_tot_eq_sum_g hc]
      calc s = ∑ _k ∈ Finset.range s, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpos : 0 < m.factorization (p k) :=
              (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
            exact omega_tot_pos_of_two_le (by omega)
    have h2 : omega_tot c ≤ r * p r := by
      rw [omega_tot_A005179 hb.1]
      calc ∑ j ∈ Finset.range r, c.factorization (p j)
          ≤ ∑ _j ∈ Finset.range r, p r := Finset.sum_le_sum fun j hj => by
            have := hdk_le j (Finset.mem_range.mp hj)
            have := p_mono (show r - 1 ≤ r by omega)
            omega
        _ = r * p r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_trans h1 h2
  have hps_lt : p s < (2 * r) ^ 3 := ps_lt_two_mul_r_cube hr hs_le
  have hps_lt2 : p s < 2 ^ (3 * L + 6) := by
    calc p s < (2 * r) ^ 3 := hps_lt
      _ < (2 * 2 ^ (L + 1)) ^ 3 := Nat.pow_lt_pow_left (by omega) (by omega)
      _ = 2 ^ (3 * L + 6) := by
          rw [show 2 * 2 ^ (L + 1) = 2 ^ (L + 2) by rw [pow_succ]; ring, ← pow_mul]
          ring_nf
  refine InSeq_of_forall_le hb.1 fun i hi => ?_
  have hir : i < r := hi
  by_contra hlt
  push Not at hlt
  set e := c.factorization (p i)
  set M := e + 1
  have hrs : r ≤ s := omega_A005179_mono hb.1
  have hf_pos : 1 ≤ m.factorization (p i) :=
    (A005179_factorization_pos_iff hc i).mpr (lt_of_lt_of_le hi hrs)
  have hlt' : m.factorization (p i) < e := hlt
  have he2 : 2 ≤ e := by omega
  have hM3 : 3 ≤ M := by omega
  have hup : omega_ge M c ≤ i + ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) :=
    omega_ge_upper_of_f_lt hc hlt
  by_cases hM_big : 3 * L + 6 ≤ M
  · -- Regime 1: K_M = 0 since p s < 2 ^ (3*L + 6) ≤ 2 ^ M
    have hK0 : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : Nat.log (p k) (p s) ≤ Nat.log 2 (p s) := Nat.log_anti_left (by omega) (p_two_le k)
      have h2 : Nat.log 2 (p s) < 3 * L + 6 := Nat.log_lt_of_lt_pow (p_pos s).ne' hps_lt2
      rw [Nat.log_eq_zero_iff]; exact Or.inl (by omega)
    rw [hK0, add_zero] at hup
    by_cases hallP : ∀ k ∈ Finset.range (i + 1), (c.factorization (p k) + 1).Prime
    · -- Subcase 1a: all d_k (k ≤ i) are prime => N(c, M) ≥ i + 1
      have hlo2 : ((Finset.range (i + 1)).filter (fun k => (c.factorization (p k) + 1).Prime)).card ≤
          omega_ge M c := omega_ge_lower2 hb hi
      have hfilt_eq : (Finset.range (i + 1)).filter (fun k => (c.factorization (p k) + 1).Prime) =
          Finset.range (i + 1) := Finset.filter_true_of_mem hallP
      rw [hfilt_eq, Finset.card_range] at hlo2
      omega
    · -- Subcase 1b: some d_k (k ≤ i) is composite => M ≤ (2*L + 3)^2
      push Not at hallP
      rcases hallP with ⟨k, hkI, hkComp⟩
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkI)
      have hM_le_dk : M ≤ c.factorization (p k) + 1 := by
        have hle_ant : c.factorization (p i) ≤ c.factorization (p k) :=
          A005179_factorization_antitone hb.1 hki
        omega
      have hdk_sq : c.factorization (p k) + 1 ≤ (2 * L + 3) ^ 2 := by
        have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
          d_k_le_log_sq_of_comp hb (by omega) hkComp
        have h2 : Nat.log (p k) (p r) ≤ Nat.log 2 (p r) := Nat.log_anti_left (by omega) (p_two_le k)
        exact le_trans h1 (Nat.pow_le_pow_left (le_trans h2 hlogpr) 2)
      have ht_le : e.primeCounting ≤ 11 + 8 * ((2 * L + 3) ^ 2 / 30) := by
        exact le_trans (Nat.monotone_primeCounting (by omega)) (primeCounting_le_wheel30 ((2 * L + 3) ^ 2))
      have h2t_le_r : 2 * (11 + 8 * ((2 * L + 3) ^ 2 / 30)) ≤ r := by
        have hind : ∀ n ≥ 9, 330 + 8 * (2 * n + 3) ^ 2 ≤ 15 * 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have h1 : 330 + 8 * (2 * (k + 1) + 3) ^ 2 ≤ 2 * (330 + 8 * (2 * k + 3) ^ 2) := by nlinarith
            have h2 : 15 * 2 ^ (k + 1) = 2 * (15 * 2 ^ k) := by rw [pow_succ]; ring
            omega
        have := le_trans (hind L hL9) (Nat.mul_le_mul_left 15 h2L)
        omega
      have hlo1 : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
        omega_ge_lower1_simple hb.1 hi he2 (show 2 * e.primeCounting ≤ r by omega)
      omega
  · -- Regime 2: 3 ≤ M < 3 * L + 6
    push Not at hM_big
    have ht_le : e.primeCounting ≤ 3 * L + 5 := by
      have hpi_le : ∀ n : ℕ, n.primeCounting ≤ n := fun n => by
        rw [← Nat.primesLE_card_eq_primeCounting]
        have hsub : Nat.primesLE n ⊆ Finset.Icc 1 n := fun q hq =>
          Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).one_le, Nat.le_of_mem_primesLE hq⟩
        exact le_trans (Finset.card_le_card hsub) (by simp)
      exact le_trans (hpi_le e) (by omega)
    have hK : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) ≤
        11 + 8 * (2 * r / 30) + r / 5 := by
      calc ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s))
          ≤ ∑ k ∈ Finset.range i, Nat.log 3 (Nat.log (p k) (p s)) :=
            Finset.sum_le_sum fun k _ => Nat.log_anti_left (by omega) hM3
        _ ≤ 11 + 8 * (2 * r / 30) + r / 5 := sum_log3_log_bound hr hps_lt
    have h2L_bd : 345 + 90 * L ≤ 4 * r := by
      have hind : ∀ n ≥ 9, 345 + 90 * n ≤ 4 * 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have : 4 * 2 ^ (k + 1) = 2 * (4 * 2 ^ k) := by rw [pow_succ]; ring
          omega
      exact le_trans (hind L hL9) (Nat.mul_le_mul_left 4 h2L)
    have hlo1 : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
      omega_ge_lower1_simple hb.1 hi he2 (show 2 * e.primeCounting ≤ r by omega)
    omega

/-! ### Part 5B: Fast computable utilities & Prime tables (`p 0 .. p 95` and `p 128 ≤ 727`) -/

private def logAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, b, n => if n < b then 0 else 1 + logAux fuel b (n / b)

private lemma log_le_logAux (fuel b n : ℕ) (hb : 2 ≤ b) (hn : n < b ^ fuel) :
    Nat.log b n ≤ logAux fuel b n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this; simp [logAux]
  | succ f ih =>
    unfold logAux
    split_ifs with hlt
    · rw [Nat.log_eq_zero_iff.mpr (Or.inl hlt)]
    · push Not at hlt
      rw [Nat.log_of_one_lt_of_le (by omega) hlt]
      have hdiv : n / b < b ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using hn
      have := ih (n / b) hdiv
      omega

private lemma logAux_le_log (fuel b n : ℕ) (hb : 2 ≤ b) :
    logAux fuel b n ≤ Nat.log b n := by
  induction fuel generalizing n with
  | zero => simp [logAux]
  | succ f ih =>
    unfold logAux
    split_ifs with hlt
    · exact Nat.zero_le _
    · push Not at hlt
      rw [Nat.log_of_one_lt_of_le (by omega) hlt]
      have := ih (n / b)
      omega

private lemma log_eq_logAux (fuel b n : ℕ) (hb : 2 ≤ b) (hn : n < b ^ fuel) :
    Nat.log b n = logAux fuel b n :=
  le_antisymm (log_le_logAux fuel b n hb hn) (logAux_le_log fuel b n hb)

private def hasNoSmallDiv : ℕ → ℕ → Bool
  | 0, _ => true
  | 1, _ => true
  | d + 2, n => ((d + 2) ≥ n || n % (d + 2) != 0) && hasNoSmallDiv (d + 1) n

private def isPrimeTrial (n : ℕ) : Bool :=
  decide (2 ≤ n) && hasNoSmallDiv 27 n

private lemma hasNoSmallDiv_spec (k n : ℕ) :
    hasNoSmallDiv k n = true ↔ ∀ d, 2 ≤ d → d ≤ k → d < n → n % d ≠ 0 := by
  induction k with
  | zero =>
    simp [hasNoSmallDiv]; omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [hasNoSmallDiv]; omega
    | succ m' =>
      simp only [hasNoSmallDiv, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ d hd2 hdk hdn
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · rcases h1 with hge | hne
          · omega
          · exact hne
        · exact h2 d hd2 (by omega) hdn
      · intro h
        refine ⟨?_, fun d hd2 hdm hdn => h d hd2 (by omega) hdn⟩
        by_cases hlt : m' + 2 < n
        · exact Or.inr (h (m' + 2) (by omega) le_rfl hlt)
        · exact Or.inl (by omega)

private lemma isPrimeTrial_iff {n : ℕ} (hn : n ≤ 729) :
    isPrimeTrial n = true ↔ n.Prime := by
  simp only [isPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, hasNoSmallDiv_spec]
  constructor
  · rintro ⟨hn2, hdiv⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun d hd2 hdn hdvd => ?_⟩
    by_cases hd27 : d ≤ 27
    · exact hdiv d hd2 hd27 hdn (Nat.mod_eq_zero_of_dvd hdvd)
    · rcases hdvd with ⟨q, hqd⟩
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · rw [mul_zero] at hqd; omega
        · rw [mul_one] at hqd; omega
      have hq27 : q ≤ 27 := by nlinarith
      have hqn : q < n := by nlinarith
      exact hdiv q hq2 hq27 hqn (Nat.mod_eq_zero_of_dvd ⟨d, by linarith⟩)
  · intro hP
    refine ⟨hP.two_le, fun d hd2 _ hdn hmod => ?_⟩
    exact absurd (Nat.dvd_of_mod_eq_zero hmod) (fun hdvd => by
      rcases hP.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega)

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]

private def primes129 : List ℕ :=
  smallPrimes ++
  [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
   641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727]

private def sp (i : ℕ) : ℕ := smallPrimes.getD i 0

private def piSmall (x : ℕ) : ℕ := (smallPrimes.filter (· ≤ x)).length

set_option maxRecDepth 4000 in
private lemma smallPrimes_eq_filter :
    smallPrimes = (List.range 504).filter isPrimeTrial := by decide

private lemma smallPrimes_len : smallPrimes.length = 96 := by decide

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma pairwise_lt_of_isStrictSorted (l : List ℕ) (h : isStrictSorted l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 (hpw.1 x hx')

set_option maxRecDepth 4000 in
private lemma primes129_check :
    primes129.length = 129 ∧ isStrictSorted primes129 = true ∧
      primes129.all (fun q => decide (q ≤ 727) && isPrimeTrial q) = true := by decide

private lemma p_128_le_727 : p 128 ≤ 727 := by
  rw [p_le_iff_lt_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rcases primes129_check with ⟨hlen, hsort, hall⟩
  have hnd : primes129.Nodup :=
    (pairwise_lt_of_isStrictSorted primes129 hsort).imp (fun h => ne_of_lt h)
  have hsub : primes129.toFinset ⊆ Nat.primesLE 727 := by
    intro q hq
    rw [List.mem_toFinset] at hq
    have hq' := List.all_eq_true.mp hall q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
    rw [Nat.mem_primesLE]
    exact ⟨hq'.1, (isPrimeTrial_iff (by omega)).mp hq'.2⟩
  have hcard : primes129.toFinset.card = 129 := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have := Finset.card_le_card hsub
  omega

private lemma mem_smallPrimes_iff {q : ℕ} (hq : q ≤ 503) :
    q ∈ smallPrimes ↔ q.Prime := by
  rw [smallPrimes_eq_filter, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨_, ht⟩; exact (isPrimeTrial_iff (by omega)).mp ht
  · intro hP; exact ⟨by omega, (isPrimeTrial_iff (by omega)).mpr hP⟩

private lemma primeCounting_eq_piSmall {x : ℕ} (hx : x ≤ 503) :
    x.primeCounting = piSmall x := by
  rw [← Nat.primesLE_card_eq_primeCounting, piSmall]
  have hnd : (smallPrimes.filter (· ≤ x)).Nodup := by
    refine List.Nodup.filter _ ?_
    rw [smallPrimes_eq_filter]
    exact List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext q
  simp only [Nat.mem_primesLE, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hqx, hqP⟩
    exact ⟨(mem_smallPrimes_iff (by omega)).mpr hqP, hqx⟩
  · rintro ⟨hqm, hqx⟩
    exact ⟨hqx, (mem_smallPrimes_iff (by omega)).mp hqm⟩

private lemma smallPrimes_sorted : isStrictSorted smallPrimes = true := by decide

private lemma smallPrimes_pairwise : smallPrimes.Pairwise (· < ·) :=
  pairwise_lt_of_isStrictSorted smallPrimes smallPrimes_sorted

private lemma smallPrimes_getD_lt {i j : ℕ} (hij : i < j) (hj : j < 96) :
    sp i < sp j := by
  have hi : i < smallPrimes.length := by rw [smallPrimes_len]; omega
  have hj' : j < smallPrimes.length := by rw [smallPrimes_len]; omega
  simp only [sp, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj']
  exact List.pairwise_iff_getElem.mp smallPrimes_pairwise i j hi hj' hij

private lemma smallPrimes_le_503 (i : ℕ) (hi : i < 96) : sp i ≤ 503 := by
  have h : smallPrimes.all (fun q => decide (q ≤ 503)) = true := by decide
  have hi' : i < smallPrimes.length := by rw [smallPrimes_len]; omega
  simp only [sp, List.getD_eq_getElem _ _ hi']
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hi'))

private lemma p_eq_sp {i : ℕ} (hi : i < 96) : p i = sp i := by
  have hi' : i < smallPrimes.length := by rw [smallPrimes_len]; omega
  have hsp_le : sp i ≤ 503 := smallPrimes_le_503 i hi
  have hsp_mem : sp i ∈ smallPrimes := by
    simp only [sp, List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
  have hsp_P : (sp i).Prime := (mem_smallPrimes_iff hsp_le).mp hsp_mem
  have hcnt : (sp i).primeCounting = i + 1 := by
    rw [primeCounting_eq_piSmall hsp_le, piSmall]
    -- The elements of smallPrimes ≤ sp i are exactly smallPrimes.take (i + 1)
    have hfilt : smallPrimes.filter (· ≤ sp i) = smallPrimes.take (i + 1) := by
      have htake : smallPrimes = smallPrimes.take (i + 1) ++ smallPrimes.drop (i + 1) :=
        (List.take_append_drop (i + 1) smallPrimes).symm
      conv_lhs => rw [htake]
      rw [List.filter_append]
      have h1 : (smallPrimes.take (i + 1)).filter (· ≤ sp i) = smallPrimes.take (i + 1) := by
        refine List.filter_eq_self.mpr fun q hq => ?_
        rw [decide_eq_true_eq]
        rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
        have hjlen : j < i + 1 := by
          have := List.length_take_le (i + 1) smallPrimes; omega
        rw [List.getElem_take]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjlen) with rfl | hlt
        · simp only [sp, List.getD_eq_getElem _ _ hi']; exact le_rfl
        · have := smallPrimes_getD_lt hlt hi
          have hj_len : j < smallPrimes.length := by rw [smallPrimes_len]; omega
          simpa only [sp, List.getD_eq_getElem _ _ hj_len] using this.le
      have h2 : (smallPrimes.drop (i + 1)).filter (· ≤ sp i) = [] := by
        refine List.filter_eq_nil_iff.mpr fun q hq => ?_
        rw [decide_eq_true_eq, not_le]
        rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
        rw [List.getElem_drop]
        have hidx : i + 1 + j < 96 := by
          have hlen_d : (smallPrimes.drop (i + 1)).length = 96 - (i + 1) := by
            rw [List.length_drop, smallPrimes_len]
          omega
        have hidx' : i + 1 + j < smallPrimes.length := by rw [smallPrimes_len]; omega
        have := smallPrimes_getD_lt (show i < i + 1 + j by omega) hidx
        simpa only [sp, List.getD_eq_getElem _ _ hidx'] using this
      rw [h1, h2, List.append_nil]
    rw [hfilt, List.length_take, smallPrimes_len]
    omega
  have h1 : p i ≤ sp i := p_le_iff_lt_primeCounting.mpr (by omega)
  have h2 : sp i ≤ p i := by
    by_contra hlt
    push Not at hlt
    have hlt_pi : (p i).primeCounting ≤ (sp i).primeCounting := Nat.monotone_primeCounting h1
    -- Actually if p i < sp i, then (p i) < sp i => p i ≤ sp i - 1 => (sp i - 1).primeCounting ≥ i + 1
    -- But sp i is prime, so (sp i).primeCounting = (sp i - 1).primeCounting + 1!
    have hpi_p : (p i).primeCounting = i + 1 := primeCounting_p i
    have hne : p i ≠ sp i := hlt.ne
    have hsub : Nat.primesLE (p i) ⊂ Nat.primesLE (sp i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨sp i, Nat.mem_primesLE.mpr ⟨le_rfl, hsp_P⟩, ?_⟩
        rw [Nat.mem_primesLE]; omega
      · exact Nat.primesLE_mono h1
    have hlt_card := Finset.card_lt_card hsub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, hpi_p, hcnt] at hlt_card
    omega
  omega

/-! ### Part 5C: `95 ≤ r < 512` (1D `decide` with wheel-30, zero prime table) -/

private def bsearchPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, lo, _ => lo
  | fuel + 1, k, n, lo, hi =>
    let mid := (lo + hi) / 2
    if mid ^ k ≤ n then bsearchPowAux fuel k n mid hi
    else bsearchPowAux fuel k n lo mid

private def checkMid (r : ℕ) : Bool :=
  let pr_ub := 3 * r * (logAux 10 2 r + 2)
  let s_ub := r * pr_ub
  let ps_ub := 3 * s_ub * (logAux 25 2 s_ub + 2)
  let lgpr := logAux 20 2 pr_ub
  let lgps := logAux 35 2 ps_ub
  let x3 := bsearchPowAux 12 3 ps_ub 0 1024
  let x9 := bsearchPowAux 6 3 x3 0 32
  let x4 := bsearchPowAux 9 4 ps_ub 0 256
  let x16 := bsearchPowAux 4 4 x4 0 8
  let w30 (x : ℕ) : ℕ := 11 + 8 * (x / 30)
  decide (lgpr * lgpr ≤ pr_ub) &&
  decide (ps_ub < (x3 + 1) ^ 3) &&
  decide (x3 < (x9 + 1) ^ 3) &&
  decide (ps_ub < (x4 + 1) ^ 4) &&
  decide (x4 < (x16 + 1) ^ 4) &&
  decide (2 * w30 (lgpr * lgpr) ≤ r) &&
  decide (w30 x3 + w30 x9 * (logAux 10 3 lgps - 1) + 2 ≤ r) &&
  decide (w30 x4 + w30 x16 * (logAux 10 2 lgps / 2) + 2 * w30 lgps ≤ r)

set_option maxRecDepth 4000 in
private lemma checkMid_all :
    ∀ r ∈ Finset.Ico 95 512, checkMid r = true := by decide

/-- Helper: bounding `∑ k ∈ range N, Nat.log M (Nat.log (p k) B)` using integer bounds `xM` (`B < (xM+1)^M`)
    and `xM2` (`xM < (xM2+1)^M`). -/
private lemma sum_logM_log_wheel30 {N M B xM xM2 lgB amax : ℕ}
    (hM : 2 ≤ M)
    (hB1 : B < (xM + 1) ^ M) (hB2 : xM < (xM2 + 1) ^ M)
    (hlg : Nat.log 2 B ≤ lgB)
    (hamax : Nat.log M lgB - 1 ≤ amax) :
    ∑ k ∈ Finset.range N, Nat.log M (Nat.log (p k) B) ≤
      (11 + 8 * (xM / 30)) + (11 + 8 * (xM2 / 30)) * amax := by
  have hsplit : ∀ t : ℕ, t ≤ (if 1 ≤ t then 1 else 0) + (t - 1) := by intro t; split_ifs <;> omega
  calc ∑ k ∈ Finset.range N, Nat.log M (Nat.log (p k) B)
      ≤ ((Finset.range N).filter (fun k => 1 ≤ Nat.log M (Nat.log (p k) B))).card +
          ∑ k ∈ Finset.range N, (Nat.log M (Nat.log (p k) B) - 1) := by
        calc _ ≤ ∑ k ∈ Finset.range N,
                ((if 1 ≤ Nat.log M (Nat.log (p k) B) then 1 else 0) +
                 (Nat.log M (Nat.log (p k) B) - 1)) := Finset.sum_le_sum fun k _ => hsplit _
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    _ ≤ (11 + 8 * (xM / 30)) + (11 + 8 * (xM2 / 30)) * amax := by
        refine Nat.add_le_add ?_ ?_
        · have hsub : (Finset.range N).filter (fun k => 1 ≤ Nat.log M (Nat.log (p k) B)) ⊆
              Finset.range xM.primeCounting := by
            intro k hk
            have h1 := (Finset.mem_filter.mp hk).2
            have hne : Nat.log (p k) B ≠ 0 := by intro h; rw [h] at h1; simp at h1
            have hMle : M ≤ Nat.log (p k) B := by
              have hpow := Nat.pow_log_le_self M hne
              have : M ^ 1 ≤ M ^ Nat.log M (Nat.log (p k) B) := Nat.pow_le_pow_right (by omega) h1
              rw [pow_one] at this; omega
            have hB0 : B ≠ 0 := by intro h; rw [h] at hne; simp at hne
            have hpM : (p k) ^ M ≤ B :=
              le_trans (Nat.pow_le_pow_right (p_pos k) hMle) (Nat.pow_log_le_self (p k) hB0)
            have hpk : p k < xM + 1 :=
              (Nat.pow_lt_pow_iff_left (by omega : M ≠ 0)).mp (lt_of_le_of_lt hpM hB1)
            exact Finset.mem_range.mpr (p_le_iff_lt_primeCounting.mp (by omega))
          exact le_trans (Finset.card_le_card hsub)
            (by rw [Finset.card_range]; exact primeCounting_le_wheel30 xM)
        · set S2 := (Finset.range N).filter (fun k => 2 ≤ Nat.log M (Nat.log (p k) B))
          have hsum2 : ∑ k ∈ Finset.range N, (Nat.log M (Nat.log (p k) B) - 1) =
              ∑ k ∈ S2, (Nat.log M (Nat.log (p k) B) - 1) := by
            have h0 : ∑ k ∈ (Finset.range N).filter (fun k => ¬ 2 ≤ Nat.log M (Nat.log (p k) B)),
                (Nat.log M (Nat.log (p k) B) - 1) = 0 :=
              Finset.sum_eq_zero fun k hk => by have := (Finset.mem_filter.mp hk).2; omega
            have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range N)
              (fun k => 2 ≤ Nat.log M (Nat.log (p k) B)) (f := fun k => Nat.log M (Nat.log (p k) B) - 1)
            rw [h0, add_zero] at hsp
            exact hsp.symm
          rw [hsum2]
          have hsub2 : S2 ⊆ Finset.range xM2.primeCounting := by
            intro k hk
            have h2 := (Finset.mem_filter.mp hk).2
            have hne : Nat.log (p k) B ≠ 0 := by intro h; rw [h] at h2; simp at h2
            have hM2le : M ^ 2 ≤ Nat.log (p k) B :=
              le_trans (Nat.pow_le_pow_right (by omega : 0 < M) h2) (Nat.pow_log_le_self M hne)
            have hB0 : B ≠ 0 := by intro h; rw [h] at hne; simp at hne
            have hpM2 : ((p k) ^ M) ^ M ≤ B := by
              rw [← pow_mul, ← sq]
              exact le_trans (Nat.pow_le_pow_right (p_pos k) hM2le) (Nat.pow_log_le_self (p k) hB0)
            have hpM : (p k) ^ M < xM + 1 :=
              (Nat.pow_lt_pow_iff_left (by omega : M ≠ 0)).mp (lt_of_le_of_lt hpM2 hB1)
            have hpk : p k < xM2 + 1 :=
              (Nat.pow_lt_pow_iff_left (by omega : M ≠ 0)).mp (lt_of_le_of_lt (by omega : (p k) ^ M ≤ xM) hB2)
            exact Finset.mem_range.mpr (p_le_iff_lt_primeCounting.mp (by omega))
          have hcard2 : S2.card ≤ 11 + 8 * (xM2 / 30) :=
            le_trans (Finset.card_le_card hsub2)
              (by rw [Finset.card_range]; exact primeCounting_le_wheel30 xM2)
          calc ∑ k ∈ S2, (Nat.log M (Nat.log (p k) B) - 1)
              ≤ ∑ _k ∈ S2, amax := Finset.sum_le_sum fun k _ => by
                have h1 : Nat.log (p k) B ≤ Nat.log 2 B := Nat.log_anti_left (by omega) (p_two_le k)
                have h2 : Nat.log M (Nat.log (p k) B) ≤ Nat.log M lgB :=
                  Nat.log_mono_right (le_trans h1 hlg)
                omega
            _ = S2.card * amax := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (11 + 8 * (xM2 / 30)) * amax := Nat.mul_le_mul_right amax hcard2

private lemma conjecture1_mid {b : ℕ} (hb : InSeq b)
    (hr1 : 95 ≤ (A005179 b).primeFactors.card)
    (hr2 : (A005179 b).primeFactors.card < 512) :
    InSeq (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set m := A005179 c
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hb.1
  have hchk := checkMid_all r (Finset.mem_Ico.mpr ⟨hr1, hr2⟩)
  unfold checkMid at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨h_lgpr_le, h_x3⟩, h_x9⟩, h_x4⟩, h_x16⟩, h_1b⟩, h_M3⟩, h_M4⟩
  set pr_ub := 3 * r * (logAux 10 2 r + 2)
  set s_ub := r * pr_ub
  set ps_ub := 3 * s_ub * (logAux 25 2 s_ub + 2)
  set lgpr := logAux 20 2 pr_ub
  set lgps := logAux 35 2 ps_ub
  have hlogr_eq : Nat.log 2 r = logAux 10 2 r := log_eq_logAux 10 2 r (by omega) (by omega)
  have hpr_le : p r ≤ pr_ub := by
    have := nth_prime_le r (by omega); rwa [hlogr_eq] at this
  have hpr_ub_le : pr_ub ≤ 3 * 511 * 10 := by
    have hlr : logAux 10 2 r ≤ 8 := by
      rw [← hlogr_eq]
      have : Nat.log 2 r < 9 := Nat.log_lt_of_lt_pow (by omega) (by omega : r < 2 ^ 9)
      omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega : r ≤ 511)) (by omega : logAux 10 2 r + 2 ≤ 10)
  have hpr_ub_lt : pr_ub < 2 ^ 20 := by omega
  have hlogpr_eq : Nat.log 2 pr_ub = lgpr := log_eq_logAux 20 2 pr_ub (by omega) hpr_ub_lt
  have hlogpr_le : Nat.log 2 (p r) ≤ lgpr := by
    rw [← hlogpr_eq]; exact Nat.log_mono_right hpr_le
  -- Every d k ≤ pr_ub
  have hdk_le : ∀ k < r, c.factorization (p k) + 1 ≤ pr_ub := by
    intro k hk
    rcases d_k_cases_of_inSeq hb hk with ⟨_, hle⟩ | ⟨hcomp, _⟩
    · exact le_trans hle (le_trans (p_mono (show r - 1 ≤ r by omega)) hpr_le)
    · have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
        d_k_le_log_sq_of_comp hb hk hcomp
      have h2 : Nat.log (p k) (p r) ≤ lgpr :=
        le_trans (Nat.log_anti_left (by omega) (p_two_le k)) hlogpr_le
      have h3 : (Nat.log (p k) (p r)) ^ 2 ≤ lgpr * lgpr := by
        rw [sq]; exact Nat.mul_le_mul h2 h2
      omega
  have hs_le : s ≤ s_ub := by
    have h1 : s ≤ omega_tot c := by
      rw [omega_tot_eq_sum_g hc]
      calc s = ∑ _k ∈ Finset.range s, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpos : 0 < m.factorization (p k) :=
              (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
            exact omega_tot_pos_of_two_le (by omega)
    have h2 : omega_tot c ≤ r * pr_ub := by
      rw [omega_tot_A005179 hb.1]
      calc ∑ j ∈ Finset.range r, c.factorization (p j)
          ≤ ∑ _j ∈ Finset.range r, pr_ub := Finset.sum_le_sum fun j hj => by
            have := hdk_le j (Finset.mem_range.mp hj); omega
        _ = r * pr_ub := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_trans h1 h2
  have hs_ub_lt : s_ub < 2 ^ 25 := by
    have : s_ub ≤ 511 * (3 * 511 * 10) := Nat.mul_le_mul (by omega) hpr_ub_le
    omega
  have hpr_ub_ge95 : 95 ≤ pr_ub := by have := p_ge_add_two r; omega
  have hs_ub_ge2 : 2 ≤ s_ub :=
    le_trans (by norm_num : 2 ≤ 95 * 95) (Nat.mul_le_mul hr1 hpr_ub_ge95)
  have hlogs_eq : Nat.log 2 s_ub = logAux 25 2 s_ub := log_eq_logAux 25 2 s_ub (by omega) hs_ub_lt
  have hps_le : p s ≤ ps_ub := by
    have h1 : p s ≤ p s_ub := p_mono hs_le
    have h2 : p s_ub ≤ 3 * s_ub * (Nat.log 2 s_ub + 2) := nth_prime_le s_ub hs_ub_ge2
    rw [hlogs_eq] at h2
    exact le_trans h1 h2
  have hps_ub_lt : ps_ub < 2 ^ 35 := by
    have hls : logAux 25 2 s_ub ≤ 24 := by
      rw [← hlogs_eq]
      have : Nat.log 2 s_ub < 25 := Nat.log_lt_of_lt_pow (by omega) hs_ub_lt
      omega
    have h1 : ps_ub ≤ 3 * (2 ^ 25) * 26 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs_ub_lt.le) (by omega : logAux 25 2 s_ub + 2 ≤ 26)
    omega
  have hlogps_eq : Nat.log 2 ps_ub = lgps := log_eq_logAux 35 2 ps_ub (by omega) hps_ub_lt
  have hlogps_le : Nat.log 2 (p s) ≤ lgps := by
    rw [← hlogps_eq]; exact Nat.log_mono_right hps_le
  have hlgps_lt : lgps < 2 ^ 10 := by
    rw [← hlogps_eq]
    have hps_pos : ps_ub ≠ 0 := by
      have h1 : 1 ≤ ps_ub := le_trans (by norm_num : 1 ≤ 3 * 2 * 2)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs_ub_ge2) (by omega))
      omega
    have : Nat.log 2 ps_ub < 35 := Nat.log_lt_of_lt_pow hps_pos hps_ub_lt
    omega
  have hlgps_lt3 : lgps < 3 ^ 10 := lt_trans hlgps_lt (by norm_num)
  refine InSeq_of_forall_le hb.1 fun i hi => ?_
  have hir : i < r := hi
  by_contra hlt
  push Not at hlt
  set e := c.factorization (p i)
  set M := e + 1
  have hrs : r ≤ s := omega_A005179_mono hb.1
  have hf_pos : 1 ≤ m.factorization (p i) :=
    (A005179_factorization_pos_iff hc i).mpr (lt_of_lt_of_le hi hrs)
  have hlt' : m.factorization (p i) < e := hlt
  have he2 : 2 ≤ e := by omega
  have hM3 : 3 ≤ M := by omega
  have hup : omega_ge M c ≤ i + ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) :=
    omega_ge_upper_of_f_lt hc hlt
  by_cases hM_big : lgps < M
  · -- Regime 1: K_M = 0
    have hK0 : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : Nat.log (p k) (p s) ≤ lgps :=
        le_trans (Nat.log_anti_left (by omega) (p_two_le k)) hlogps_le
      rw [Nat.log_eq_zero_iff]; exact Or.inl (by omega)
    rw [hK0, add_zero] at hup
    by_cases hallP : ∀ k ∈ Finset.range (i + 1), (c.factorization (p k) + 1).Prime
    · have hlo2 : ((Finset.range (i + 1)).filter (fun k => (c.factorization (p k) + 1).Prime)).card ≤
          omega_ge M c := omega_ge_lower2 hb hi
      rw [Finset.filter_true_of_mem hallP, Finset.card_range] at hlo2
      omega
    · push Not at hallP
      rcases hallP with ⟨k, hkI, hkComp⟩
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkI)
      have hM_le_dk : M ≤ c.factorization (p k) + 1 := by
        have hle_ant : c.factorization (p i) ≤ c.factorization (p k) :=
          A005179_factorization_antitone hb.1 hki
        omega
      have hdk_sq : c.factorization (p k) + 1 ≤ lgpr * lgpr := by
        have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
          d_k_le_log_sq_of_comp hb (by omega) hkComp
        have h2 : Nat.log (p k) (p r) ≤ lgpr :=
          le_trans (Nat.log_anti_left (by omega) (p_two_le k)) hlogpr_le
        rw [sq] at h1; exact le_trans h1 (Nat.mul_le_mul h2 h2)
      have ht_le : e.primeCounting ≤ 11 + 8 * (lgpr * lgpr / 30) :=
        le_trans (Nat.monotone_primeCounting (by omega)) (primeCounting_le_wheel30 (lgpr * lgpr))
      have hlo1 : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
        omega_ge_lower1_simple hb.1 hi he2 (show 2 * e.primeCounting ≤ r by omega)
      omega
  · -- Regime 2: 3 ≤ M ≤ lgps
    push Not at hM_big
    by_cases hM3eq : M = 3
    · -- M = 3: e = 2, e.primeCounting = 1
      have ht1 : e.primeCounting = 1 := by
        have : e = 2 := by omega
        rw [this, ← p_zero]; exact primeCounting_p 0
      have hK3 : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) ≤
          (11 + 8 * (bsearchPowAux 12 3 ps_ub 0 1024 / 30)) +
          (11 + 8 * (bsearchPowAux 6 3 (bsearchPowAux 12 3 ps_ub 0 1024) 0 32 / 30)) *
            (logAux 10 3 lgps - 1) := by
        rw [hM3eq]
        refine sum_logM_log_wheel30 (by omega) (lt_of_le_of_lt hps_le h_x3) h_x9 hlogps_le ?_
        rw [log_eq_logAux 10 3 lgps (by omega) hlgps_lt3]
      have hlo1 : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
        omega_ge_lower1_simple hb.1 hi he2 (show 2 * e.primeCounting ≤ r by omega)
      omega
    · -- M ≥ 4
      have hM4 : 4 ≤ M := by omega
      have ht_le : e.primeCounting ≤ 11 + 8 * (lgps / 30) :=
        le_trans (Nat.monotone_primeCounting (by omega)) (primeCounting_le_wheel30 lgps)
      have hlog4_le : Nat.log 4 lgps ≤ logAux 10 2 lgps / 2 := by
        rw [← log_eq_logAux 10 2 lgps (by omega) hlgps_lt]
        by_cases hlg0 : lgps = 0
        · simp [hlg0]
        have h1 : 2 ^ (2 * Nat.log 4 lgps) ≤ lgps := by
          rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
          exact Nat.pow_log_le_self 4 hlg0
        have h2 : 2 * Nat.log 4 lgps ≤ Nat.log 2 lgps := Nat.le_log_of_pow_le (by omega) h1
        omega
      have hK4 : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) ≤
          (11 + 8 * (bsearchPowAux 9 4 ps_ub 0 256 / 30)) +
          (11 + 8 * (bsearchPowAux 4 4 (bsearchPowAux 9 4 ps_ub 0 256) 0 8 / 30)) *
            (logAux 10 2 lgps / 2) := by
        calc ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s))
            ≤ ∑ k ∈ Finset.range i, Nat.log 4 (Nat.log (p k) (p s)) :=
              Finset.sum_le_sum fun k _ => Nat.log_anti_left (by omega) hM4
          _ ≤ _ := sum_logM_log_wheel30 (by omega) (lt_of_le_of_lt hps_le h_x4) h_x16 hlogps_le
              (by omega)
      have hlo1 : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
        omega_ge_lower1_simple hb.1 hi he2 (show 2 * e.primeCounting ≤ r by omega)
      omega

/-! ### Part 5D: `22 ≤ r < 95` (exact prime table `smallPrimes`, `decide`) -/

private def sumLogSmall (n M B : ℕ) : ℕ :=
  ((List.range n).map (fun k => logAux 10 M (logAux 25 (sp k) B))).sum

private def check22_94 (r : ℕ) : Bool :=
  let pr := sp r
  let pr1 := sp (r - 1)
  let s_ub := r * pr1
  let ps_ub := 3 * s_ub * (logAux 20 2 s_ub + 2)
  let lgpr := logAux 10 2 pr
  let lgps := logAux 25 2 ps_ub
  decide (lgpr * lgpr ≤ pr1) &&
  decide (2 * piSmall (lgpr * lgpr) ≤ r) &&
  (List.range (lgps + 1)).all fun M =>
    if M < 3 then true
    else decide (sumLogSmall r M ps_ub + 2 * piSmall (M - 1) ≤ r)

set_option maxRecDepth 4000 in
private lemma check22_94_all :
    ∀ r ∈ Finset.Ico 22 95, check22_94 r = true := by decide

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

private lemma list_prod_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Finset.prod_range_succ, ih]

private lemma conjecture1_22_94 {b : ℕ} (hb : InSeq b)
    (hr1 : 22 ≤ (A005179 b).primeFactors.card)
    (hr2 : (A005179 b).primeFactors.card < 95) :
    InSeq (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set m := A005179 c
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hb.1
  have hchk := check22_94_all r (Finset.mem_Ico.mpr ⟨hr1, hr2⟩)
  unfold check22_94 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨h_lgpr_le, h_1b⟩, h_Mloop⟩
  have hpr_eq : p r = sp r := p_eq_sp (by omega)
  have hpr1_eq : p (r - 1) = sp (r - 1) := p_eq_sp (by omega)
  have hpr_le503 : sp r ≤ 503 := smallPrimes_le_503 r (by omega)
  have hpr1_le503 : sp (r - 1) ≤ 503 := smallPrimes_le_503 (r - 1) (by omega)
  set s_ub := r * sp (r - 1)
  set ps_ub := 3 * s_ub * (logAux 20 2 s_ub + 2)
  set lgpr := logAux 10 2 (sp r)
  set lgps := logAux 25 2 ps_ub
  have hlogpr_eq : Nat.log 2 (p r) = lgpr := by
    rw [hpr_eq]; exact log_eq_logAux 10 2 (sp r) (by omega) (by omega)
  have hdk_le : ∀ k < r, c.factorization (p k) + 1 ≤ p (r - 1) := by
    intro k hk
    rcases d_k_cases_of_inSeq hb hk with ⟨_, hle⟩ | ⟨hcomp, _⟩
    · exact hle
    · have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
        d_k_le_log_sq_of_comp hb hk hcomp
      have h2 : Nat.log (p k) (p r) ≤ lgpr := by
        rw [← hlogpr_eq]; exact Nat.log_anti_left (by omega) (p_two_le k)
      rw [sq] at h1
      rw [hpr1_eq]
      exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h2) h_lgpr_le)
  have hs_le : s ≤ s_ub := by
    have h1 : s ≤ omega_tot c := by
      rw [omega_tot_eq_sum_g hc]
      calc s = ∑ _k ∈ Finset.range s, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpos : 0 < m.factorization (p k) :=
              (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
            exact omega_tot_pos_of_two_le (by omega)
    have h2 : omega_tot c ≤ r * sp (r - 1) := by
      rw [omega_tot_A005179 hb.1]
      calc ∑ j ∈ Finset.range r, c.factorization (p j)
          ≤ ∑ _j ∈ Finset.range r, sp (r - 1) := Finset.sum_le_sum fun j hj => by
            have := hdk_le j (Finset.mem_range.mp hj); rw [hpr1_eq] at this; omega
        _ = r * sp (r - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_trans h1 h2
  have hs_ub_lt : s_ub < 2 ^ 20 := by
    have : s_ub ≤ 94 * 503 := Nat.mul_le_mul (by omega) hpr1_le503
    omega
  have hs_ub_ge2 : 2 ≤ s_ub := by
    have h2 : 2 ≤ sp (r - 1) := by rw [← hpr1_eq]; exact p_two_le (r - 1)
    exact le_trans (by norm_num : 2 ≤ 22 * 2) (Nat.mul_le_mul hr1 h2)
  have hlogs_eq : Nat.log 2 s_ub = logAux 20 2 s_ub := log_eq_logAux 20 2 s_ub (by omega) hs_ub_lt
  have hps_le : p s ≤ ps_ub := by
    have h1 : p s ≤ p s_ub := p_mono hs_le
    have h2 : p s_ub ≤ 3 * s_ub * (Nat.log 2 s_ub + 2) := nth_prime_le s_ub hs_ub_ge2
    rw [hlogs_eq] at h2
    exact le_trans h1 h2
  have hps_ub_lt : ps_ub < 2 ^ 25 := by
    have hls : logAux 20 2 s_ub ≤ 19 := by
      rw [← hlogs_eq]
      have : Nat.log 2 s_ub < 20 := Nat.log_lt_of_lt_pow (by omega) hs_ub_lt
      omega
    have hs1 : s_ub ≤ 94 * 503 := Nat.mul_le_mul (by omega) hpr1_le503
    have h1 : ps_ub ≤ 3 * (94 * 503) * 21 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs1) (by omega : logAux 20 2 s_ub + 2 ≤ 21)
    omega
  have hlogps_eq : Nat.log 2 ps_ub = lgps := log_eq_logAux 25 2 ps_ub (by omega) hps_ub_lt
  have hlogps_le : Nat.log 2 (p s) ≤ lgps := by
    rw [← hlogps_eq]; exact Nat.log_mono_right hps_le
  refine InSeq_of_forall_le hb.1 fun i hi => ?_
  have hir : i < r := hi
  by_contra hlt
  push Not at hlt
  set e := c.factorization (p i)
  set M := e + 1
  have hrs : r ≤ s := omega_A005179_mono hb.1
  have hf_pos : 1 ≤ m.factorization (p i) :=
    (A005179_factorization_pos_iff hc i).mpr (lt_of_lt_of_le hi hrs)
  have hlt' : m.factorization (p i) < e := hlt
  have he2 : 2 ≤ e := by omega
  have hM3 : 3 ≤ M := by omega
  have hup : omega_ge M c ≤ i + ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) :=
    omega_ge_upper_of_f_lt hc hlt
  by_cases hM_big : lgps < M
  · have hK0 : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : Nat.log (p k) (p s) ≤ lgps :=
        le_trans (Nat.log_anti_left (by omega) (p_two_le k)) hlogps_le
      rw [Nat.log_eq_zero_iff]; exact Or.inl (by omega)
    rw [hK0, add_zero] at hup
    by_cases hallP : ∀ k ∈ Finset.range (i + 1), (c.factorization (p k) + 1).Prime
    · have hlo2 : ((Finset.range (i + 1)).filter (fun k => (c.factorization (p k) + 1).Prime)).card ≤
          omega_ge M c := omega_ge_lower2 hb hi
      rw [Finset.filter_true_of_mem hallP, Finset.card_range] at hlo2
      omega
    · push Not at hallP
      rcases hallP with ⟨k, hkI, hkComp⟩
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkI)
      have hM_le_dk : M ≤ c.factorization (p k) + 1 := by
        have hle_ant : c.factorization (p i) ≤ c.factorization (p k) :=
          A005179_factorization_antitone hb.1 hki
        omega
      have hdk_sq : c.factorization (p k) + 1 ≤ lgpr * lgpr := by
        have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
          d_k_le_log_sq_of_comp hb (by omega) hkComp
        have h2 : Nat.log (p k) (p r) ≤ lgpr := by
          rw [← hlogpr_eq]; exact Nat.log_anti_left (by omega) (p_two_le k)
        rw [sq] at h1; exact le_trans h1 (Nat.mul_le_mul h2 h2)
      have ht_le : e.primeCounting ≤ piSmall (lgpr * lgpr) := by
        rw [← primeCounting_eq_piSmall (by omega)]
        exact Nat.monotone_primeCounting (by omega)
      have hlo1 : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
        omega_ge_lower1_simple hb.1 hi he2 (show 2 * e.primeCounting ≤ r by omega)
      omega
  · push Not at hM_big
    have hM_ok := List.all_eq_true.mp h_Mloop M (List.mem_range.mpr (by omega))
    simp only [show ¬ M < 3 by omega, ↓reduceIte, decide_eq_true_eq] at hM_ok
    have hK_le : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) ≤ sumLogSmall r M ps_ub := by
      calc ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s))
          ≤ ∑ k ∈ Finset.range r, Nat.log M (Nat.log (p k) (p s)) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hi.le)
        _ ≤ ∑ k ∈ Finset.range r, Nat.log M (Nat.log (p k) ps_ub) :=
            Finset.sum_le_sum fun k _ => Nat.log_mono_right (Nat.log_mono_right hps_le)
        _ ≤ sumLogSmall r M ps_ub := by
            unfold sumLogSmall
            rw [list_sum_map_range]
            refine Finset.sum_le_sum fun k hk => ?_
            have hkr : k < r := Finset.mem_range.mp hk
            have hpk_eq : p k = sp k := p_eq_sp (by omega)
            have hpk2 : 2 ≤ sp k := by rw [← hpk_eq]; exact p_two_le k
            have hB_pk : ps_ub < (sp k) ^ 25 := lt_of_lt_of_le hps_ub_lt (Nat.pow_le_pow_left hpk2 25)
            have hlog1 : Nat.log (p k) ps_ub ≤ logAux 25 (sp k) ps_ub := by
              rw [hpk_eq]; exact log_le_logAux 25 (sp k) ps_ub hpk2 hB_pk
            have hlog1_lt : logAux 25 (sp k) ps_ub < M ^ 10 := by
              have hle1 : logAux 25 (sp k) ps_ub ≤ Nat.log (sp k) ps_ub := logAux_le_log 25 (sp k) ps_ub hpk2
              have hle2 : Nat.log (sp k) ps_ub ≤ Nat.log 2 ps_ub := Nat.log_anti_left (by omega) hpk2
              have hlt25 : Nat.log 2 ps_ub < 25 := by
                by_cases h0 : ps_ub = 0
                · simp [h0]
                · exact Nat.log_lt_of_lt_pow h0 hps_ub_lt
              have h25 : 25 < M ^ 10 := lt_of_lt_of_le (by norm_num : 25 < 2 ^ 10) (Nat.pow_le_pow_left (by omega) 10)
              omega
            exact le_trans (Nat.log_mono_right hlog1) (log_le_logAux 10 M _ (by omega) hlog1_lt)
    have he_le503 : e ≤ 503 := by
      have := hdk_le i hi; rw [hpr1_eq] at this; omega
    have ht_eq : e.primeCounting = piSmall (M - 1) := by
      rw [show M - 1 = e by omega]; exact primeCounting_eq_piSmall he_le503
    have hlo1 : i + r + 1 ≤ omega_ge M c + 2 * e.primeCounting :=
      omega_ge_lower1_simple hb.1 hi he2 (show 2 * e.primeCounting ≤ r by omega)
    omega

/-! ### Part 5E: `7 ≤ r < 22` (exact `(r, i, M)` with No-merge + Swap-split + `p 128 ≤ 727`) -/

private def minFacAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, d, n => if n % d == 0 then d else minFacAux fuel (d + 1) n

private def minFacSmall (n : ℕ) : ℕ := minFacAux 10 2 n

private lemma minFacAux_spec (fuel d n : ℕ) (hd : 2 ≤ d)
    (hnone : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n)
    (hreach : n.minFac < d + fuel) (hfac : n.minFac ∣ n) (hn : 2 ≤ n) :
    minFacAux fuel d n = n.minFac := by
  induction fuel generalizing d with
  | zero =>
    have : d ≤ n.minFac := by
      by_contra hlt
      exact hnone n.minFac (Nat.minFac_prime (by omega)).two_le (not_le.mp hlt) hfac
    omega
  | succ f ih =>
    unfold minFacAux
    by_cases hdiv : n % d = 0
    · simp only [hdiv, beq_self_eq_true, ↓reduceIte]
      have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdiv
      have hle1 : n.minFac ≤ d := Nat.minFac_le_of_dvd hd hd_dvd
      have hle2 : d ≤ n.minFac := by
        by_contra hlt
        exact hnone n.minFac (Nat.minFac_prime (by omega)).two_le (not_le.mp hlt) hfac
      omega
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      refine ih (d + 1) (by omega) (fun k hk2 hkd hkdvd => ?_) (by omega)
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkd) with rfl | hlt
      · exact hdiv (Nat.mod_eq_zero_of_dvd hkdvd)
      · exact hnone k hk2 hlt hkdvd

private lemma minFacSmall_eq_minFac {n : ℕ} (hn2 : 2 ≤ n) (hn100 : n ≤ 100) (hcomp : ¬ n.Prime) :
    minFacSmall n = n.minFac := by
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hle10 : n.minFac ≤ 10 := by nlinarith
  exact minFacAux_spec 10 2 n le_rfl (fun _ _ h => by omega) (by omega) (Nat.minFac_dvd n) hn2

private def isSmallPrimeB (n : ℕ) : Bool :=
  smallPrimes.elem n

private def canCompEq (i M pr : ℕ) : Bool :=
  if M < 4 || isSmallPrimeB M then false
  else
    let u := minFacSmall M
    let v := M / u
    decide ((sp i) ^ v ≤ pr)

private def canCompGe (k M pr : ℕ) : Bool :=
  let pk := sp k
  let pk1 := sp (k + 1)
  let vmax := logAux 10 pk pr
  (List.range (vmax + 1)).any fun v =>
    if v < 2 then false
    else (List.range (v + 1)).any fun u =>
      if u < 2 then false
      else
        let uv := u * v
        if uv < M then false
        else if v < M then decide (pk ^ (uv - M) * pk1 ^ (M - v) ≤ pr ^ (u - 1))
        else true

private def sumLogSmallFast (n M B : ℕ) : ℕ :=
  if 25 ≤ M then 0 else if B < 2 ^ M then 0 else sumLogSmall n M B

private def check7_21 (r : ℕ) : Bool :=
  let pr := sp r
  let pr1 := sp (r - 1)
  let lgpr := logAux 10 2 pr
  decide (lgpr * lgpr ≤ pr1) &&
  (List.range r).all fun i =>
    (List.range (pr1 + 1)).all fun M =>
      if M < 3 then true
      else if !(isSmallPrimeB M || canCompEq i M pr) then true
      else
        let s_ub := i * (pr1 - 1) + (r - i) * (M - 1)
        let ps_ub := if s_ub ≤ 128 then 727 else 3 * s_ub * (logAux 15 2 s_ub + 2)
        let ub := i + sumLogSmallFast i M ps_ub
        let t := piSmall (M - 1)
        let nl1 := if r ≤ t then 0 else if t ≤ i then (M - 1) * (i + 1 - t) + (r - 1 - i) else r - t
        if ub < nl1 then true
        else
          let n_comp := ((List.range (i + 1)).filter fun k =>
            if k == i then canCompEq i M pr else canCompGe k M pr).length
          decide (ub + n_comp < i + 1)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
private lemma check7_21_all :
    ∀ r ∈ Finset.Ico 7 22, check7_21 r = true := by decide

private lemma isSmallPrimeB_iff {n : ℕ} (hn : n ≤ 503) :
    isSmallPrimeB n = true ↔ n.Prime := by
  simp only [isSmallPrimeB, List.elem_eq_mem, decide_eq_true_eq]
  exact mem_smallPrimes_iff hn

private lemma conjecture1_7_21 {b : ℕ} (hb : InSeq b)
    (hr1 : 7 ≤ (A005179 b).primeFactors.card)
    (hr2 : (A005179 b).primeFactors.card < 22) :
    InSeq (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set m := A005179 c
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hb.1
  have hchk := check7_21_all r (Finset.mem_Ico.mpr ⟨hr1, hr2⟩)
  unfold check7_21 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨h_lgpr_le, h_iloop⟩
  have hpr_eq : p r = sp r := p_eq_sp (by omega)
  have hpr1_eq : p (r - 1) = sp (r - 1) := p_eq_sp (by omega)
  have hpr_le503 : sp r ≤ 503 := smallPrimes_le_503 r (by omega)
  have hpr1_le503 : sp (r - 1) ≤ 503 := smallPrimes_le_503 (r - 1) (by omega)
  have hlogpr_eq : Nat.log 2 (p r) = logAux 10 2 (sp r) := by
    rw [hpr_eq]; exact log_eq_logAux 10 2 (sp r) (by omega) (by omega)
  have hdk_le : ∀ k < r, c.factorization (p k) + 1 ≤ p (r - 1) := by
    intro k hk
    rcases d_k_cases_of_inSeq hb hk with ⟨_, hle⟩ | ⟨hcomp, _⟩
    · exact hle
    · have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
        d_k_le_log_sq_of_comp hb hk hcomp
      have h2 : Nat.log (p k) (p r) ≤ logAux 10 2 (sp r) := by
        rw [← hlogpr_eq]; exact Nat.log_anti_left (by omega) (p_two_le k)
      rw [sq] at h1; rw [hpr1_eq]
      exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h2) h_lgpr_le)
  refine InSeq_of_forall_le hb.1 fun i hi => ?_
  have hir : i < r := hi
  by_contra hlt
  push Not at hlt
  set e := c.factorization (p i)
  set M := e + 1
  have hrs : r ≤ s := omega_A005179_mono hb.1
  have hf_pos : 1 ≤ m.factorization (p i) :=
    (A005179_factorization_pos_iff hc i).mpr (lt_of_lt_of_le hi hrs)
  have hlt' : m.factorization (p i) < e := hlt
  have he2 : 2 ≤ e := by omega
  have hM3 : 3 ≤ M := by omega
  have hM_le_pr1 : M ≤ sp (r - 1) := by have := hdk_le i hi; rwa [hpr1_eq] at this
  -- M is either prime or canCompEq i M (sp r) = true
  have hM_valid : isSmallPrimeB M = true ∨ canCompEq i M (sp r) = true := by
    rcases d_k_cases_of_inSeq hb hi with ⟨hP, _⟩ | ⟨hcomp, hu2, hu_le_v, huv, hnm⟩
    · left; exact (isSmallPrimeB_iff (by omega)).mpr hP
    · right
      have hcomp' : ¬ M.Prime := hcomp
      have hM4 : ¬ M < 4 := by
        by_contra hlt4
        have : M = 3 := by omega
        exact hcomp' (by rw [this]; decide)
      have hnotP : isSmallPrimeB M = false := by
        by_contra hT; simp at hT; exact hcomp' ((isSmallPrimeB_iff (by omega)).mp hT)
      have hM_le100 : M ≤ 100 := by
        have h21 : sp (r - 1) ≤ 79 := by
          have : sp (r - 1) ≤ sp 21 := by
            rcases eq_or_lt_of_le (show r - 1 ≤ 21 by omega) with hEq | hLt
            · rw [hEq]
            · exact (smallPrimes_getD_lt hLt (by omega)).le
          have hsp21 : sp 21 = 79 := rfl
          omega
        omega
      simp only [canCompEq, hM4, hnotP, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      rw [minFacSmall_eq_minFac (by omega) hM_le100 hcomp', ← p_eq_sp (by omega), ← hpr_eq]
      exact hnm
  have hM_ok := List.all_eq_true.mp
    (List.all_eq_true.mp h_iloop i (List.mem_range.mpr hir))
    M (List.mem_range.mpr (by omega))
  have hnot3 : ¬ M < 3 := by omega
  have hval_or : (isSmallPrimeB M || canCompEq i M (sp r)) = true := by
    rcases hM_valid with h1 | h2
    · simp [h1]
    · simp [h2]
  simp only [hnot3, ↓reduceIte, hval_or, Bool.not_true, Bool.false_eq_true] at hM_ok
  -- Bound s ≤ s_ub := i * (sp (r - 1) - 1) + (r - i) * (M - 1)
  set s_ub := i * (sp (r - 1) - 1) + (r - i) * (M - 1)
  have hs_le : s ≤ s_ub := by
    have h1 : s ≤ omega_tot c := by
      rw [omega_tot_eq_sum_g hc]
      calc s = ∑ _k ∈ Finset.range s, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpos : 0 < m.factorization (p k) :=
              (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
            exact omega_tot_pos_of_two_le (by omega)
    have h2 : omega_tot c ≤ s_ub := by
      rw [omega_tot_A005179 hb.1]
      have hsplit : Finset.range r = Finset.range i ∪ Finset.Ico i r := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range i) (Finset.Ico i r) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ j ∈ Finset.range i, c.factorization (p j)
            ≤ ∑ _j ∈ Finset.range i, (sp (r - 1) - 1) := Finset.sum_le_sum fun j hj => by
              have := hdk_le j (lt_trans (Finset.mem_range.mp hj) hi); rw [hpr1_eq] at this; omega
          _ = i * (sp (r - 1) - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      · calc ∑ j ∈ Finset.Ico i r, c.factorization (p j)
            ≤ ∑ _j ∈ Finset.Ico i r, (M - 1) := Finset.sum_le_sum fun j hj => by
              have hle_ant : c.factorization (p j) ≤ c.factorization (p i) :=
                A005179_factorization_antitone hb.1 (Finset.mem_Ico.mp hj).1
              omega
          _ = (r - i) * (M - 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    exact le_trans h1 h2
  set ps_ub := if s_ub ≤ 128 then 727 else 3 * s_ub * (logAux 15 2 s_ub + 2)
  have hs_ub_le : s_ub ≤ 21 * 503 + 21 * 503 :=
    Nat.add_le_add
      (Nat.mul_le_mul (by omega : i ≤ 21) (by omega : sp (r - 1) - 1 ≤ 503))
      (Nat.mul_le_mul (by omega : r - i ≤ 21) (by omega : M - 1 ≤ 503))
  have hps_le : p s ≤ ps_ub := by
    by_cases hs128 : s_ub ≤ 128
    · simp only [ps_ub, hs128, ↓reduceIte]
      exact le_trans (p_mono (le_trans hs_le hs128)) p_128_le_727
    · simp only [ps_ub, hs128, ↓reduceIte]
      have hs_ub_lt : s_ub < 2 ^ 15 := by omega
      have hlogs_eq : Nat.log 2 s_ub = logAux 15 2 s_ub := log_eq_logAux 15 2 s_ub (by omega) hs_ub_lt
      have h2 := nth_prime_le s_ub (by omega)
      rw [hlogs_eq] at h2
      exact le_trans (p_mono hs_le) h2
  have hps_ub_lt : ps_ub < 2 ^ 25 := by
    by_cases hs128 : s_ub ≤ 128
    · simp only [ps_ub, hs128, ↓reduceIte]; norm_num
    · simp only [ps_ub, hs128, ↓reduceIte]
      have hls : logAux 15 2 s_ub ≤ 15 := by
        have := logAux_le_log 15 2 s_ub (by omega)
        have : Nat.log 2 s_ub < 15 := Nat.log_lt_of_lt_pow (by omega) (by omega : s_ub < 2 ^ 15)
        omega
      have : 3 * s_ub * (logAux 15 2 s_ub + 2) ≤ 3 * (21 * 503 + 21 * 503) * 17 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs_ub_le) (by omega)
      omega
  have hup : omega_ge M c ≤ i + sumLogSmallFast i M ps_ub := by
    have h1 : omega_ge M c ≤ i + ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) :=
      omega_ge_upper_of_f_lt hc hlt
    have h2 : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) ≤ sumLogSmallFast i M ps_ub := by
      unfold sumLogSmallFast
      split_ifs with hM25 hlt2M
      · refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
        have h1' : Nat.log (p k) (p s) ≤ Nat.log 2 ps_ub :=
          le_trans (Nat.log_anti_left (by omega) (p_two_le k)) (Nat.log_mono_right hps_le)
        have h2' : Nat.log 2 ps_ub < 25 := by
          by_cases h0 : ps_ub = 0
          · simp [h0]
          · exact Nat.log_lt_of_lt_pow h0 hps_ub_lt
        rw [Nat.log_eq_zero_iff]; exact Or.inl (by omega)
      · refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
        have h1' : Nat.log (p k) (p s) ≤ Nat.log 2 ps_ub :=
          le_trans (Nat.log_anti_left (by omega) (p_two_le k)) (Nat.log_mono_right hps_le)
        have h2' : Nat.log 2 ps_ub < M := by
          by_cases h0 : ps_ub = 0
          · simp [h0]; omega
          · exact Nat.log_lt_of_lt_pow h0 hlt2M
        rw [Nat.log_eq_zero_iff]; exact Or.inl (by omega)
      · unfold sumLogSmall
        rw [list_sum_map_range]
        refine Finset.sum_le_sum fun k hk => ?_
        have hki : k < i := Finset.mem_range.mp hk
        have hpk_eq : p k = sp k := p_eq_sp (by omega)
        have hpk2 : 2 ≤ sp k := by rw [← hpk_eq]; exact p_two_le k
        have hB_pk : ps_ub < (sp k) ^ 25 := lt_of_lt_of_le hps_ub_lt (Nat.pow_le_pow_left hpk2 25)
        have hlog1 : Nat.log (p k) (p s) ≤ logAux 25 (sp k) ps_ub := by
          calc Nat.log (p k) (p s) ≤ Nat.log (p k) ps_ub := Nat.log_mono_right hps_le
            _ ≤ logAux 25 (sp k) ps_ub := by rw [hpk_eq]; exact log_le_logAux 25 (sp k) ps_ub hpk2 hB_pk
        have hlog1_lt : logAux 25 (sp k) ps_ub < M ^ 10 := by
          have hle1 : logAux 25 (sp k) ps_ub ≤ Nat.log (sp k) ps_ub := logAux_le_log 25 (sp k) ps_ub hpk2
          have hle2 : Nat.log (sp k) ps_ub ≤ Nat.log 2 ps_ub := Nat.log_anti_left (by omega) hpk2
          have hlt25 : Nat.log 2 ps_ub < 25 := by
            by_cases h0 : ps_ub = 0
            · simp [h0]
            · exact Nat.log_lt_of_lt_pow h0 hps_ub_lt
          have h25 : 25 < M ^ 10 := lt_of_lt_of_le (by norm_num : 25 < 2 ^ 10) (Nat.pow_le_pow_left (by omega) 10)
          omega
        exact le_trans (Nat.log_mono_right hlog1) (log_le_logAux 10 M _ (by omega) hlog1_lt)
    omega
  -- Compare with hM_ok
  set t := piSmall (M - 1)
  set nl1 := if r ≤ t then 0 else if t ≤ i then (M - 1) * (i + 1 - t) + (r - 1 - i) else r - t
  by_cases h_nl1 : i + sumLogSmallFast i M ps_ub < nl1
  · -- N_low1 beats ub
    have ht_eq : e.primeCounting = t := by
      change e.primeCounting = piSmall (M - 1)
      rw [show M - 1 = e by omega]; exact primeCounting_eq_piSmall (by omega)
    by_cases hrt : r ≤ t
    · simp only [nl1, hrt, ↓reduceIte] at h_nl1; omega
    · by_cases hti : t ≤ i
      · simp only [nl1, hrt, hti, ↓reduceIte] at h_nl1
        have hlo : e * (i + 1 - e.primeCounting) + (r - 1 - i) ≤ omega_ge M c :=
          omega_ge_lower1_of_t_le hb.1 hi (by rw [ht_eq]; exact hti)
        rw [ht_eq] at hlo
        have : M - 1 = e := by omega
        rw [this] at h_nl1
        omega
      · simp only [nl1, hrt, hti, ↓reduceIte] at h_nl1
        have hlo : r - e.primeCounting ≤ omega_ge M c :=
          omega_ge_lower1_of_t_gt (i := i) hb.1
        rw [ht_eq] at hlo
        omega
  · -- N_low2 beats ub: count composite d k (k ≤ i)
    have h_nl2 : i + sumLogSmallFast i M ps_ub +
        ((List.range (i + 1)).filter fun k =>
          if k == i then canCompEq i M (sp r) else canCompGe k M (sp r)).length < i + 1 := by
      have hM_ok' : (if i + sumLogSmallFast i M ps_ub < nl1 then true
        else decide (i + sumLogSmallFast i M ps_ub +
          ((List.range (i + 1)).filter fun k =>
            if k == i then canCompEq i M (sp r) else canCompGe k M (sp r)).length < i + 1)) = true := hM_ok
      simpa only [h_nl1, ↓reduceIte, decide_eq_true_eq] using hM_ok'
    set compSet := (Finset.range (i + 1)).filter (fun k => ¬ (c.factorization (p k) + 1).Prime)
    set checkSet := ((List.range (i + 1)).filter fun k =>
      if k == i then canCompEq i M (sp r) else canCompGe k M (sp r))
    have hcomp_le : compSet.card ≤ checkSet.length := by
      have hnd : checkSet.Nodup := List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_le_card fun k hk => ?_
      rcases Finset.mem_filter.mp hk with ⟨hkI, hkComp⟩
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkI)
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      by_cases hkeq : k = i
      · subst hkeq
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases hM_valid with hP | hC
        · exact absurd ((isSmallPrimeB_iff (by omega)).mp hP) hkComp
        · exact hC
      · simp only [beq_iff_eq, hkeq, ↓reduceIte]
        have hki_lt : k < i := by omega
        rcases d_k_cases_of_inSeq hb (k := k) (show k < r by omega) with ⟨hP, _⟩ | ⟨_, hu2, hu_le_v, huv, hnm⟩
        · exact absurd hP hkComp
        · set dk := c.factorization (p k) + 1
          set u := dk.minFac
          set v := dk / u
          have hpk_eq : p k = sp k := p_eq_sp (by omega)
          have hpk1_eq : p (k + 1) = sp (k + 1) := p_eq_sp (by omega)
          have hpk2 : 2 ≤ sp k := by rw [← hpk_eq]; exact p_two_le k
          have hv_le : v ≤ logAux 10 (sp k) (sp r) := by
            have h1 : v ≤ Nat.log (p k) (p r) := Nat.le_log_of_pow_le (p_prime k).one_lt hnm
            rw [hpk_eq, hpr_eq] at h1
            have hlt10 : sp r < (sp k) ^ 10 := lt_of_lt_of_le (by omega : sp r < 2 ^ 10) (Nat.pow_le_pow_left hpk2 10)
            exact le_trans h1 (log_le_logAux 10 (sp k) (sp r) hpk2 hlt10)
          have hM_le_uv : M ≤ u * v := by
            have hle_ant : c.factorization (p i) ≤ c.factorization (p k) :=
              A005179_factorization_antitone hb.1 hki
            omega
          simp only [canCompGe, List.any_eq_true, List.mem_range]
          refine ⟨v, by omega, ?_⟩
          simp only [show ¬ v < 2 by omega, ↓reduceIte, List.any_eq_true, List.mem_range]
          refine ⟨u, by omega, ?_⟩
          simp only [show ¬ u < 2 by omega, ↓reduceIte, show ¬ u * v < M by omega]
          split_ifs with hvM
          · rw [decide_eq_true_eq, ← hpk_eq, ← hpk1_eq, ← hpr_eq]
            exact swap_split_at_M hb.1 hki_lt hi huv hu2 (by omega) hvM
          · rfl
    have hpart : ((Finset.range (i + 1)).filter (fun k => (c.factorization (p k) + 1).Prime)).card +
        compSet.card = i + 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hlo2 : ((Finset.range (i + 1)).filter (fun k => (c.factorization (p k) + 1).Prime)).card ≤
        omega_ge M c := omega_ge_lower2 hb hi
    omega

/-! ### Part 5F: `1 ≤ r ≤ 6` (tiny enumeration + 7 explicit 3-line cases) -/

private def validDAt (k d pr pr1 : ℕ) : Bool :=
  if d < 2 then false
  else if (sp k) ^ d < pr1 then false
  else if isSmallPrimeB d then decide (d ≤ pr1)
  else
    let u := minFacSmall d
    let v := d / u
    decide ((sp k) ^ v ≤ pr)

private def passesSwapB (k dk j dj pr : ℕ) : Bool :=
  if isSmallPrimeB dk then true
  else
    let u := minFacSmall dk
    let v := dk / u
    if v < dj then decide ((sp k) ^ (dk - dj) * (sp j) ^ (dj - v) ≤ pr ^ (u - 1))
    else true

private def dividesC (ds : List ℕ) : Bool :=
  let b := ds.foldl (· * ·) 1
  let c := ((List.range ds.length).map fun j => (sp j) ^ (ds.getD j 0 - 1)).foldl (· * ·) 1
  decide (c % b = 0)

private def survivingTuples : List (List ℕ) :=
  [[3, 3], [4, 2], [5, 4, 2, 2], [7, 4, 2, 2], [7, 5, 2, 2], [9, 4, 2, 2], [13, 11, 7, 2, 2, 2]]

private def checkTuple (ds : List ℕ) : Bool :=
  if !dividesC ds then true
  else if survivingTuples.elem ds then true
  else
    let r := ds.length
    let om := (ds.map (· - 1)).sum
    let ps_ub := sp om
    (List.range r).all fun i =>
      let M := ds.getD i 0
      if M < 3 then true
      else
        let ncm := ((List.range r).map fun j => if M ≤ sp j then ds.getD j 0 - 1 else 0).sum
        let km := sumLogSmall i M ps_ub
        decide (i + km < ncm)

private def checkAllTuples (r : ℕ) : ℕ → List ℕ → Bool
  | 0, revCur => checkTuple revCur.reverse
  | rem + 1, revCur =>
    let k := revCur.length
    let pr := sp r
    let pr1 := sp (r - 1)
    let hi := revCur.headD 16
    (List.range (hi + 1)).all fun d =>
      if !validDAt k d pr pr1 then true
      else
        let cur := revCur.reverse
        let swapOk := (List.range k).all fun pk => passesSwapB pk (cur.getD pk 0) k d pr
        if !swapOk then true
        else checkAllTuples r rem (d :: revCur)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
private lemma checkTiny_all :
    ∀ r ∈ Finset.Icc 2 6, checkAllTuples r r [] = true := by decide

private lemma foldl_mul_eq_prod (l : List ℕ) (init : ℕ) :
    l.foldl (· * ·) init = init * l.prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.prod_cons, ih]
    ring

private lemma checkAllTuples_sound (r : ℕ) (ds : List ℕ) (hlen : ds.length = r)
    (h16 : ∀ d ∈ ds, d ≤ 16)
    (hant : ∀ a b, a ≤ b → b < r → ds.getD b 0 ≤ ds.getD a 0)
    (hval : ∀ k < r, validDAt k (ds.getD k 0) (sp r) (sp (r - 1)) = true)
    (hsw : ∀ k j, k < j → j < r → passesSwapB k (ds.getD k 0) j (ds.getD j 0) (sp r) = true)
    (hchk : checkAllTuples r r [] = true) :
    checkTuple ds = true := by
  suffices ∀ rem (revCur : List ℕ),
      rem + revCur.length = r →
      revCur.reverse = ds.take revCur.length →
      checkAllTuples r rem revCur = true →
      checkTuple ds = true by
    exact this r [] (by simp) (by simp) hchk
  intro rem
  induction rem with
  | zero =>
    intro revCur hlen_eq hrev htrue
    simp only [checkAllTuples] at htrue
    have hlen' : revCur.length = r := by omega
    rw [hrev, hlen', ← hlen, List.take_length] at htrue
    exact htrue
  | succ rem' ih =>
    intro revCur hlen_eq hrev htrue
    simp only [checkAllTuples] at htrue
    set k := revCur.length
    have hkr : k < r := by omega
    set d := ds.getD k 0
    have hd_mem : d ∈ ds := by
      have hk' : k < ds.length := by omega
      simp only [d, List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
    have hd_le_hi : d ≤ revCur.headD 16 := by
      cases revCur with
      | nil => exact h16 d hd_mem
      | cons prev rest =>
        simp only [List.headD_cons]
        have hlen_c : (prev :: rest).length = rest.length + 1 := rfl
        have hprev : prev = ds.getD rest.length 0 := by
          have hk1 : rest.length < ds.length := by
            have : (prev :: rest).length = k := rfl
            omega
          have h1 : ((prev :: rest).reverse).getD rest.length 0 =
              (ds.take (prev :: rest).length).getD rest.length 0 := by
            simpa [k] using congrArg (fun l => l.getD rest.length 0) hrev
          have hlhs : ((prev :: rest).reverse).getD rest.length 0 = prev := by
            rw [List.reverse_cons]
            have hlt : rest.reverse.length < (rest.reverse ++ [prev]).length := by simp
            have hrl : rest.reverse.length = rest.length := List.length_reverse
            rw [← hrl, List.getD_eq_getElem _ _ hlt, List.getElem_append_right le_rfl]
            simp
          have hrhs : (ds.take (prev :: rest).length).getD rest.length 0 = ds.getD rest.length 0 := by
            have hlt1 : rest.length < (ds.take (prev :: rest).length).length := by
              rw [List.length_take]; omega
            rw [List.getD_eq_getElem _ _ hlt1, List.getElem_take, List.getD_eq_getElem _ _ hk1]
          omega
        rw [hprev]
        have : (prev :: rest).length = k := rfl
        exact hant rest.length k (by omega) hkr
    have hd_ok := List.all_eq_true.mp htrue d (List.mem_range.mpr (Nat.lt_succ_of_le hd_le_hi))
    have hvk : validDAt k d (sp r) (sp (r - 1)) = true := hval k hkr
    simp only [hvk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd_ok
    have hswOk : ((List.range k).all fun pk => passesSwapB pk (revCur.reverse.getD pk 0) k d (sp r)) = true := by
      rw [List.all_eq_true]
      intro pk hpk
      have hpk_lt : pk < k := List.mem_range.mp hpk
      have hget : revCur.reverse.getD pk 0 = ds.getD pk 0 := by
        rw [hrev]
        have h1 : pk < (ds.take k).length := by rw [List.length_take]; omega
        have h2 : pk < ds.length := by omega
        rw [List.getD_eq_getElem _ _ h1, List.getElem_take, List.getD_eq_getElem _ _ h2]
      rw [hget]
      exact hsw pk k hpk_lt hkr
    simp only [hswOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd_ok
    refine ih (d :: revCur) (by simp; omega) ?_ hd_ok
    simp only [List.length_cons, List.reverse_cons]
    rw [hrev]
    have hk' : k < ds.length := by omega
    rw [List.take_succ_eq_append_getElem hk']
    simp only [d, List.getD_eq_getElem _ _ hk']

/-- Helper for killing the 3 cases `(5,4,2,2)`, `(7,4,2,2)`, `(7,5,2,2)`:
    if `c` has `e 0 ≤ 6`, `e 1 ≤ 4`, `e 2 = 1`, `e 3 = 1`, `r = 4`, and `f 1 < e 1`,
    then `5 * 7 ∣ g 0`, contradicting No-merge `2 ^ 7 = 128 ≤ p s ≤ p 12 = 41`! -/
private lemma kill_r4_57 {b : ℕ} (hb : 1 ≤ b)
    (hr : (A005179 b).primeFactors.card = 4)
    (he0 : (A005179 b).factorization (p 0) ≤ 6)
    (he1 : (A005179 b).factorization (p 1) ≤ 4)
    (he1_ge : 3 ≤ (A005179 b).factorization (p 1))
    (he2 : (A005179 b).factorization (p 2) = 1)
    (he3 : (A005179 b).factorization (p 3) = 1)
    (hlt : (A005179 (A005179 b)).factorization (p 1) < (A005179 b).factorization (p 1)) :
    False := by
  set c := A005179 b
  set m := A005179 c
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hb
  have he0' : c.factorization (p 0) ≤ 6 := he0
  have he1' : c.factorization (p 1) ≤ 4 := he1
  have he2' : c.factorization (p 2) = 1 := he2
  have he3' : c.factorization (p 3) = 1 := he3
  have hlt' : m.factorization (p 1) < c.factorization (p 1) := hlt
  have hom : omega_tot c ≤ 12 := by
    rw [omega_tot_A005179 hb, hr]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change c.factorization (p 0) + c.factorization (p 1) + c.factorization (p 2) + c.factorization (p 3) ≤ 12
    omega
  have hs_le : s ≤ 12 := by
    have h1 : s ≤ omega_tot c := by
      rw [omega_tot_eq_sum_g hc]
      calc s = ∑ _k ∈ Finset.range s, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpos : 0 < m.factorization (p k) :=
              (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
            exact omega_tot_pos_of_two_le (by omega)
    omega
  have hps_le : p s ≤ 41 := by
    have h1 : p s ≤ p 12 := p_mono hs_le
    have h2 : p 12 = 41 := by rw [p_eq_sp (by omega)]; rfl
    omega
  -- g k ≤ 4 for all k ≥ 1 (since f 1 < e 1 ≤ 4 => f 1 ≤ 3 => g 1 ≤ 4)
  have hgk_le4 : ∀ k ≥ 1, m.factorization (p k) + 1 ≤ 4 := by
    intro k hk
    have hle_ant : m.factorization (p k) ≤ m.factorization (p 1) :=
      A005179_factorization_antitone hc hk
    omega
  have hs_pos : 0 < s := by
    have hmono : 4 ≤ s := by rw [← hr]; exact omega_A005179_mono hb
    omega
  -- Both 5 and 7 divide c = ∏ k < s, g k, and neither divides g k for k ≥ 1, so both divide g 0!
  set g0 := m.factorization (p 0) + 1
  have h5_dvd : 5 ∣ g0 := by
    have h5c : 5 ∣ c := by
      rw [← p_two]
      exact Nat.dvd_of_mem_primeFactors (by
        rw [A005179_primeFactors_eq hb, hr, Finset.mem_image]
        exact ⟨2, Finset.mem_range.mpr (by omega), rfl⟩)
    rw [← A005179_prod_d hc] at h5c
    rcases (Nat.prime_five.prime.dvd_finsetProd_iff _).mp h5c with ⟨k, hk, h5gk⟩
    have hk0 : k = 0 := by
      by_contra hne
      have := hgk_le4 k (by omega)
      have h5le : 5 ≤ m.factorization (p k) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h5gk
      omega
    subst hk0; exact h5gk
  have h7_dvd : 7 ∣ g0 := by
    have h7c : 7 ∣ c := by
      rw [← p_three]
      exact Nat.dvd_of_mem_primeFactors (by
        rw [A005179_primeFactors_eq hb, hr, Finset.mem_image]
        exact ⟨3, Finset.mem_range.mpr (by omega), rfl⟩)
    rw [← A005179_prod_d hc] at h7c
    rcases (Nat.prime_seven.prime.dvd_finsetProd_iff _).mp h7c with ⟨k, hk, h7gk⟩
    have hk0 : k = 0 := by
      by_contra hne
      have := hgk_le4 k (by omega)
      have h7le : 7 ≤ m.factorization (p k) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h7gk
      omega
    subst hk0; exact h7gk
  have h35_dvd : 35 ∣ g0 := (Nat.coprime_primes Nat.prime_five Nat.prime_seven |>.mpr (by decide)).mul_dvd_of_dvd_of_dvd h5_dvd h7_dvd
  rcases h5_dvd with ⟨v, hv⟩
  have h7v : 7 ∣ v := by
    rcases h35_dvd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have hv7 : 7 ≤ v := Nat.le_of_dvd (by omega) h7v
  have hnm : (p 0) ^ v ≤ p s := A005179_no_merge hc hs_pos hv (by omega) (by omega)
  rw [p_zero] at hnm
  have h27 : 2 ^ 7 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv7
  omega

private lemma conjecture1_tiny {b : ℕ} (hb : InSeq b)
    (hr1 : 1 ≤ (A005179 b).primeFactors.card)
    (hr2 : (A005179 b).primeFactors.card ≤ 6) :
    InSeq (A005179 b) := by
  set c := A005179 b
  set r := c.primeFactors.card
  set m := A005179 c
  set s := m.primeFactors.card
  have hc : 1 ≤ c := A005179_pos hb.1
  refine InSeq_of_forall_le hb.1 fun i hi => ?_
  have hir : i < r := hi
  by_contra hlt
  push Not at hlt
  have hrs : r ≤ s := omega_A005179_mono hb.1
  have hf_pos : 1 ≤ m.factorization (p i) :=
    (A005179_factorization_pos_iff hc i).mpr (lt_of_lt_of_le hi hrs)
  have hlt' : m.factorization (p i) < c.factorization (p i) := hlt
  set e := c.factorization (p i)
  set M := e + 1
  have hM3 : 3 ≤ M := by omega
  -- Case r = 1: impossible since d_0 ≤ 2!
  by_cases hr_eq1 : r = 1
  · have hi0 : i = 0 := by omega
    subst hi0
    rcases d_k_cases_of_inSeq hb hi with ⟨_, hle⟩ | ⟨_, hu2, huv, _, hnm⟩
    · have hle' : M ≤ p (r - 1) := hle
      rw [hr_eq1, Nat.sub_self, p_zero] at hle'; omega
    · have hnm' : (p 0) ^ (M / M.minFac) ≤ p r := hnm
      rw [hr_eq1, p_zero, p_one] at hnm'
      have hv2 : 2 ≤ M / M.minFac := le_trans hu2 huv
      have : 2 ^ 2 ≤ 2 ^ (M / M.minFac) := Nat.pow_le_pow_right (by omega) hv2
      omega
  -- Now 2 ≤ r ≤ 6!
  have hr2_ge : 2 ≤ r := by omega
  set ds : List ℕ := (List.range r).map (fun k => c.factorization (p k) + 1)
  have hds_len : ds.length = r := by simp [ds]
  have hds_get : ∀ k < r, ds.getD k 0 = c.factorization (p k) + 1 := by
    intro k hk
    have hk' : k < ds.length := by omega
    rw [List.getD_eq_getElem _ _ hk']
    simp [ds]
  have hpr_eq : p r = sp r := p_eq_sp (by omega)
  have hpr1_eq : p (r - 1) = sp (r - 1) := p_eq_sp (by omega)
  have hpr_le17 : p r ≤ 17 := by
    have : p r ≤ p 6 := p_mono hr2
    have : p 6 = 17 := by rw [p_eq_sp (by omega)]; rfl
    omega
  have h16 : ∀ d ∈ ds, d ≤ 16 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    have hkr : k < r := List.mem_range.mp hk
    rcases d_k_cases_of_inSeq hb hkr with ⟨_, hle⟩ | ⟨hcomp, _⟩
    · have hle' : c.factorization (p k) + 1 ≤ p (r - 1) := hle
      have hp5_le : p (r - 1) ≤ p 5 := p_mono (by omega)
      have hp5 : p 5 = 13 := by rw [p_eq_sp (by omega)]; rfl
      omega
    · have h1 : c.factorization (p k) + 1 ≤ (Nat.log (p k) (p r)) ^ 2 :=
        d_k_le_log_sq_of_comp hb hkr hcomp
      have h2 : Nat.log (p k) (p r) ≤ Nat.log 2 17 :=
        le_trans (Nat.log_anti_left (by omega) (p_two_le k)) (Nat.log_mono_right hpr_le17)
      have h3 : Nat.log 2 17 = 4 := by decide
      rw [h3] at h2
      have := Nat.pow_le_pow_left h2 2
      omega
  have hchk_ds : checkTuple ds = true := by
    refine checkAllTuples_sound r ds hds_len h16 ?_ ?_ ?_
      (checkTiny_all r (Finset.mem_Icc.mpr ⟨hr2_ge, hr2⟩))
    · intro a b hab hbr
      rw [hds_get a (by omega), hds_get b hbr]
      have hle_ant : c.factorization (p b) ≤ c.factorization (p a) :=
        A005179_factorization_antitone hb.1 hab
      omega
    · intro k hkr
      rw [hds_get k hkr]
      set dk := c.factorization (p k) + 1
      have hdk2 : ¬ dk < 2 := by
        have : 0 < c.factorization (p k) := (A005179_factorization_pos_iff hb.1 k).mpr hkr
        omega
      have htm : ¬ (sp k) ^ dk < sp (r - 1) := by
        rw [← p_eq_sp (i := k) (by omega), ← hpr1_eq]
        exact not_lt.mpr (A005179_tail_merge hb.1 hkr)
      simp only [validDAt, hdk2, htm, ↓reduceIte]
      have hdk16 : dk ≤ 16 := h16 dk (List.mem_map.mpr ⟨k, List.mem_range.mpr hkr, rfl⟩)
      have hdk_le503 : dk ≤ 503 := by omega
      rcases d_k_cases_of_inSeq hb hkr with ⟨hP, hle⟩ | ⟨hcomp, _, _, _, hnm⟩
      · have hPB : isSmallPrimeB dk = true := (isSmallPrimeB_iff hdk_le503).mpr hP
        simp only [hPB, ↓reduceIte, decide_eq_true_eq, ← hpr1_eq]
        exact hle
      · have hcomp' : ¬ dk.Prime := hcomp
        have hnotP : isSmallPrimeB dk = false := by
          by_contra hT; simp at hT; exact hcomp' ((isSmallPrimeB_iff hdk_le503).mp hT)
        simp only [hnotP, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          minFacSmall_eq_minFac (by omega) (by omega : dk ≤ 100) hcomp',
          ← p_eq_sp (i := k) (by omega), ← hpr_eq]
        exact hnm
    · intro k j hkj hjr
      rw [hds_get k (by omega), hds_get j hjr]
      set dk := c.factorization (p k) + 1
      set dj := c.factorization (p j) + 1
      have hdk16 : dk ≤ 16 := h16 dk (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
      have hdk_le503 : dk ≤ 503 := by omega
      have hdk2 : 2 ≤ dk := by
        have : 0 < c.factorization (p k) :=
          (A005179_factorization_pos_iff hb.1 k).mpr (show k < r by omega)
        omega
      rcases d_k_cases_of_inSeq hb (k := k) (show k < r by omega) with ⟨hP, _⟩ | ⟨hcomp, hu2, hu_le_v, huv, _⟩
      · simp only [passesSwapB, (isSmallPrimeB_iff hdk_le503).mpr hP, ↓reduceIte]
      · have hcomp' : ¬ dk.Prime := hcomp
        have hnotP : isSmallPrimeB dk = false := by
          by_contra hT; simp at hT; exact hcomp' ((isSmallPrimeB_iff hdk_le503).mp hT)
        simp only [passesSwapB, hnotP, Bool.false_eq_true, ↓reduceIte,
          minFacSmall_eq_minFac hdk2 (by omega : dk ≤ 100) hcomp']
        split_ifs with hvj
        · rw [decide_eq_true_eq, ← p_eq_sp (i := k) (by omega), ← p_eq_sp (i := j) (by omega), ← hpr_eq]
          have hss := A005179_swap_split hb.1 hkj hjr huv hu2 (by omega) hvj
          rwa [← huv] at hss
        · rfl
  -- Show dividesC ds = true
  have hdivC : dividesC ds = true := by
    simp only [dividesC, decide_eq_true_eq, foldl_mul_eq_prod, one_mul]
    have hb_eq : ds.prod = b := by
      have : ds.prod = ∏ k ∈ Finset.range r, (c.factorization (p k) + 1) := by
        simp only [ds, list_prod_map_range]
      rw [this]; exact A005179_prod_d hb.1
    have hc_eq : ((List.range ds.length).map fun j => (sp j) ^ (ds.getD j 0 - 1)).prod = c := by
      rw [hds_len]
      have : ((List.range r).map fun j => (sp j) ^ (ds.getD j 0 - 1)).prod =
          ∏ j ∈ Finset.range r, (p j) ^ (c.factorization (p j)) := by
        rw [list_prod_map_range]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjr := Finset.mem_range.mp hj
        rw [← p_eq_sp (i := j) (by omega), hds_get j hjr, Nat.add_sub_cancel]
      rw [this]; exact (A005179_eq_prod hb.1).symm
    rw [hb_eq, hc_eq]
    exact Nat.mod_eq_zero_of_dvd hb.2
  -- Therefore either ds ∈ survivingTuples, or i + km < ncm (contradicting hup!)
  have hsurv : ds ∈ survivingTuples := by
    by_contra hnot
    have helem : survivingTuples.elem ds = false := by
      simp [hnot]
    simp only [checkTuple, hdivC, Bool.not_true, Bool.false_eq_true, helem, ↓reduceIte, hds_len] at hchk_ds
    have hi_ok := List.all_eq_true.mp hchk_ds i (List.mem_range.mpr hir)
    rw [hds_get i hir] at hi_ok
    have hnotM3 : ¬ (c.factorization (p i) + 1) < 3 := by omega
    simp only [hnotM3, ↓reduceIte, decide_eq_true_eq] at hi_ok
    -- Relate om, ncm, km
    have hom_eq : (ds.map (· - 1)).sum = omega_tot c := by
      rw [omega_tot_A005179 hb.1]
      simp only [ds, List.map_map, list_sum_map_range]
      refine Finset.sum_congr rfl fun j _ => by simp [c]
    have hom_lt96 : omega_tot c < 96 := by
      rw [omega_tot_A005179 hb.1]
      calc ∑ j ∈ Finset.range r, c.factorization (p j)
          ≤ ∑ _j ∈ Finset.range r, 15 := Finset.sum_le_sum fun j hj => by
            have hmem : c.factorization (p j) + 1 ∈ ds := List.mem_map.mpr ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj), rfl⟩
            have := h16 _ hmem; omega
        _ = r * 15 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ < 96 := by omega
    have hs_le_om : s ≤ omega_tot c := by
      rw [omega_tot_eq_sum_g hc]
      calc s = ∑ _k ∈ Finset.range s, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpos : 0 < m.factorization (p k) :=
              (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
            exact omega_tot_pos_of_two_le (by omega)
    have hps_le : p s ≤ sp (omega_tot c) := by
      rw [← p_eq_sp hom_lt96]; exact p_mono hs_le_om
    have hps_ub_lt : sp (omega_tot c) < 2 ^ 25 :=
      lt_of_le_of_lt (smallPrimes_le_503 _ hom_lt96) (by norm_num)
    have hncm_eq : ((List.range r).map fun j => if M ≤ sp j then ds.getD j 0 - 1 else 0).sum =
        omega_ge M c := by
      rw [omega_ge_A005179 M hb.1, Finset.sum_filter, list_sum_map_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      rw [← p_eq_sp (i := j) (by omega), hds_get j hjr, Nat.add_sub_cancel]
    have hi_ok' : i + sumLogSmall i M (sp (ds.map (· - 1)).sum) <
        ((List.range r).map fun j => if M ≤ sp j then ds.getD j 0 - 1 else 0).sum := hi_ok
    rw [hom_eq, hncm_eq] at hi_ok'
    have hup : omega_ge M c ≤ i + ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) :=
      omega_ge_upper_of_f_lt hc hlt
    have hkm_le : ∑ k ∈ Finset.range i, Nat.log M (Nat.log (p k) (p s)) ≤
        sumLogSmall i M (sp (omega_tot c)) := by
      unfold sumLogSmall
      rw [list_sum_map_range]
      refine Finset.sum_le_sum fun k hk => ?_
      have hki : k < i := Finset.mem_range.mp hk
      have hpk_eq : p k = sp k := p_eq_sp (by omega)
      have hpk2 : 2 ≤ sp k := by rw [← hpk_eq]; exact p_two_le k
      have hB_pk : sp (omega_tot c) < (sp k) ^ 25 :=
        lt_of_lt_of_le hps_ub_lt (Nat.pow_le_pow_left hpk2 25)
      have hlog1 : Nat.log (p k) (p s) ≤ logAux 25 (sp k) (sp (omega_tot c)) :=
        le_trans (Nat.log_mono_right hps_le) (by rw [hpk_eq]; exact log_le_logAux 25 _ _ hpk2 hB_pk)
      have hlog1_lt : logAux 25 (sp k) (sp (omega_tot c)) < M ^ 10 := by
        have hle1 : logAux 25 (sp k) (sp (omega_tot c)) ≤ Nat.log (sp k) (sp (omega_tot c)) :=
          logAux_le_log 25 _ _ hpk2
        have hle2 : Nat.log (sp k) (sp (omega_tot c)) ≤ Nat.log 2 (sp (omega_tot c)) :=
          Nat.log_anti_left (by omega) hpk2
        have hlt25 : Nat.log 2 (sp (omega_tot c)) < 25 := by
          have hpos : sp (omega_tot c) ≠ 0 := by rw [← p_eq_sp hom_lt96]; exact (p_pos _).ne'
          exact Nat.log_lt_of_lt_pow hpos hps_ub_lt
        have h25 : 25 < M ^ 10 := lt_of_lt_of_le (by norm_num : 25 < 2 ^ 10) (Nat.pow_le_pow_left (by omega) 10)
        omega
      exact le_trans (Nat.log_mono_right hlog1) (log_le_logAux 10 M _ (by omega) hlog1_lt)
    omega
  -- Now ds is one of the 7 explicit surviving tuples! Kill each one!
  simp only [survivingTuples, List.mem_cons, List.not_mem_nil, or_false] at hsurv
  rcases hsurv with hds | hds | hds | hds | hds | hds | hds
  · -- Case 1: ds = [3, 3] => b = 9, c = 36, f 1 < 2 => g k = 2 for k ≥ 1 => 9 ∣ g 0 => s ≤ 3 => 2^3 ≤ p 3 = 7 FALSE!
    have hr_eq : r = 2 := by rw [← hds_len, hds]; rfl
    have he0 : c.factorization (p 0) = 2 := by have := hds_get 0 (by omega); rw [hds] at this; simp at this; omega
    have he1 : c.factorization (p 1) = 2 := by have := hds_get 1 (by omega); rw [hds] at this; simp at this; omega
    have hom : omega_tot c = 4 := by
      rw [omega_tot_A005179 hb.1]
      change ∑ j ∈ Finset.range r, c.factorization (p j) = 4
      rw [hr_eq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; omega
    have hi1 : i = 1 ∨ i = 0 := by omega
    have hf1_lt : m.factorization (p 1) < 2 := by
      rcases hi1 with rfl | rfl
      · omega
      · have hle_ant : m.factorization (p 1) ≤ m.factorization (p 0) :=
          A005179_factorization_antitone hc (show 0 ≤ 1 by omega)
        omega
    have hgk2 : ∀ k ≥ 1, k < s → m.factorization (p k) + 1 = 2 := by
      intro k hk hks
      have h1 : m.factorization (p k) ≤ m.factorization (p 1) := A005179_factorization_antitone hc hk
      have h2 : 0 < m.factorization (p k) := (A005179_factorization_pos_iff hc k).mpr hks
      omega
    -- 3^2 ∣ c = ∏_{k<s} g_k and g_k = 2 for k ≥ 1 => 3^2 ∣ g_0!
    have h9c : 9 ∣ c := by
      have hce : c = ∏ j ∈ Finset.range r, (p j) ^ (c.factorization (p j)) := A005179_eq_prod hb.1
      rw [hce, hr_eq]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rw [he0, he1, p_zero, p_one]
      decide
    have hprod_split : c = (m.factorization (p 0) + 1) * 2 ^ (s - 1) := by
      rw [← A005179_prod_d hc]
      change ∏ k ∈ Finset.range s, (m.factorization (p k) + 1) = (m.factorization (p 0) + 1) * 2 ^ (s - 1)
      have hs1 : 1 ≤ s := by omega
      have hsp : Finset.range s = insert 0 (Finset.Ico 1 s) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsp, Finset.prod_insert (by simp)]
      congr 1
      calc ∏ k ∈ Finset.Ico 1 s, (m.factorization (p k) + 1)
          = ∏ _k ∈ Finset.Ico 1 s, 2 := Finset.prod_congr rfl fun k hk =>
            hgk2 k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
        _ = 2 ^ (s - 1) := by rw [Finset.prod_const, Nat.card_Ico]
    have h9g0 : 9 ∣ m.factorization (p 0) + 1 := by
      rw [hprod_split] at h9c
      have hcop : Nat.Coprime 9 (2 ^ (s - 1)) := Nat.Coprime.pow_right _ (by decide)
      exact hcop.dvd_of_dvd_mul_right h9c
    rcases h9g0 with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by omega
    have hom_g0 : 2 ≤ omega_tot (m.factorization (p 0) + 1) := by
      have h33 : 3 * 3 ∣ m.factorization (p 0) + 1 := ⟨t, by omega⟩
      rcases h33 with ⟨t', ht'⟩
      have h1 : omega_tot (3 * 3 * t') = omega_tot 3 + omega_tot 3 + omega_tot t' := by
        rw [omega_tot_mul (by omega) (by omega), omega_tot_mul (by omega) (by omega)]
      have h3 : omega_tot 3 = 1 := by
        rw [omega_tot, Nat.prime_three.primeFactors, Finset.sum_singleton, Nat.prime_three.factorization_self]
      rw [ht', h1, h3]; omega
    have hs_le3 : s ≤ 3 := by
      have hsum : omega_tot c = ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) :=
        omega_tot_eq_sum_g hc
      rw [hom] at hsum
      have hge : s + 1 ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
        have hsp : Finset.range s = insert 0 (Finset.Ico 1 s) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hrest : s - 1 ≤ ∑ k ∈ Finset.Ico 1 s, omega_tot (m.factorization (p k) + 1) := by
          calc s - 1 = ∑ _k ∈ Finset.Ico 1 s, 1 := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum fun k hk => by
                have hpos : 0 < m.factorization (p k) :=
                  (A005179_factorization_pos_iff hc k).mpr (Finset.mem_Ico.mp hk).2
                exact omega_tot_pos_of_two_le (by omega)
        omega
      omega
    have hnm : (p 0) ^ (3 * t) ≤ p s :=
      A005179_no_merge hc (show 0 < s by omega)
        (by omega : m.factorization (p 0) + 1 = 3 * (3 * t)) (by omega) (by omega)
    rw [p_zero] at hnm
    have h23 : 2 ^ 3 ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have hps7 : p s ≤ 7 := le_trans (p_mono hs_le3) (by rw [p_three])
    omega
  · -- Case 2: ds = [4, 2] => b = 8, c = 24, i = 0, f 0 < 3 => g_k ≤ 3 for all k => m ≥ 420 > 360 = 2^3*3^2*5!
    have hr_eq : r = 2 := by rw [← hds_len, hds]; rfl
    have he0 : c.factorization (p 0) = 3 := by have := hds_get 0 (by omega); rw [hds] at this; simp at this; omega
    have he1 : c.factorization (p 1) = 1 := by have := hds_get 1 (by omega); rw [hds] at this; simp at this; omega
    have hc24 : c = 24 := by
      have hce : c = ∏ j ∈ Finset.range r, (p j) ^ (c.factorization (p j)) := A005179_eq_prod hb.1
      rw [hce, hr_eq]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rw [he0, he1, p_zero, p_one]
      norm_num
    have hi0 : i = 0 := by
      by_contra hne
      have : i = 1 := by omega
      subst this; omega
    subst hi0
    have hf0_le2 : m.factorization (p 0) ≤ 2 := by omega
    -- Every g_k is prime (since 2 ≤ g_k ≤ 3), so omega_tot (g_k) = 1 for all k < s, hence s = omega_tot 24 = 4!
    have hgk_le3 : ∀ k < s, m.factorization (p k) + 1 ≤ 3 := fun k _ => by
      have hle_ant : m.factorization (p k) ≤ m.factorization (p 0) :=
        A005179_factorization_antitone hc (Nat.zero_le k)
      omega
    have hgk_om : ∀ k < s, omega_tot (m.factorization (p k) + 1) = 1 := fun k hk => by
      have hpos : 0 < m.factorization (p k) := (A005179_factorization_pos_iff hc k).mpr hk
      have hle := hgk_le3 k hk
      have : m.factorization (p k) + 1 = 2 ∨ m.factorization (p k) + 1 = 3 := by omega
      rcases this with h2 | h3
      · rw [h2, omega_tot, Nat.prime_two.primeFactors, Finset.sum_singleton, Nat.prime_two.factorization_self]
      · rw [h3, omega_tot, Nat.prime_three.primeFactors, Finset.sum_singleton, Nat.prime_three.factorization_self]
    have hom24 : omega_tot 24 = 4 := by
      rw [← hc24, omega_tot_A005179 hb.1]
      change ∑ j ∈ Finset.range r, c.factorization (p j) = 4
      rw [hr_eq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; omega
    have hs4 : s = 4 := by
      have hsum : omega_tot c = ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) :=
        omega_tot_eq_sum_g hc
      rw [hc24, hom24] at hsum
      have hsum_eq : ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) = s := by
        calc _ = ∑ _k ∈ Finset.range s, 1 := Finset.sum_congr rfl fun k hk => hgk_om k (Finset.mem_range.mp hk)
          _ = s := by simp
      omega
    -- Also 3 ∣ 24 = ∏_{k<4} g_k, so g_0 = 3 (since antitone and g_k ∈ {2,3}), so f 0 = 2, f 1 ≥ 1, f 2 ≥ 1, f 3 ≥ 1!
    have hf0_eq2 : m.factorization (p 0) = 2 := by
      have h3c : 3 ∣ c := by rw [hc24]; decide
      rw [← A005179_prod_d hc] at h3c
      rcases (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3c with ⟨k, hk, h3gk⟩
      have hle3 := hgk_le3 k (Finset.mem_range.mp hk)
      have hge3 : 3 ≤ m.factorization (p k) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h3gk
      have : m.factorization (p k) ≤ m.factorization (p 0) := A005179_factorization_antitone hc (Nat.zero_le k)
      omega
    have hm_ge420 : 420 ≤ m := by
      have hme : m = ∏ k ∈ Finset.range s, (p k) ^ (m.factorization (p k)) := A005179_eq_prod hc
      rw [hme, hs4]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      have h1 : 1 ≤ m.factorization (p 1) := (A005179_factorization_pos_iff hc 1).mpr (show 1 < s by omega)
      have h2 : 1 ≤ m.factorization (p 2) := (A005179_factorization_pos_iff hc 2).mpr (show 2 < s by omega)
      have h3 : 1 ≤ m.factorization (p 3) := (A005179_factorization_pos_iff hc 3).mpr (show 3 < s by omega)
      have hp1 : 3 ≤ (p 1) ^ m.factorization (p 1) :=
        calc 3 = (p 1) ^ 1 := by rw [p_one, pow_one]
          _ ≤ (p 1) ^ m.factorization (p 1) := Nat.pow_le_pow_right (p_pos 1) h1
      have hp2 : 5 ≤ (p 2) ^ m.factorization (p 2) :=
        calc 5 = (p 2) ^ 1 := by rw [p_two, pow_one]
          _ ≤ (p 2) ^ m.factorization (p 2) := Nat.pow_le_pow_right (p_pos 2) h2
      have hp3 : 7 ≤ (p 3) ^ m.factorization (p 3) :=
        calc 7 = (p 3) ^ 1 := by rw [p_three, pow_one]
          _ ≤ (p 3) ^ m.factorization (p 3) := Nat.pow_le_pow_right (p_pos 3) h3
      have hp0 : (p 0) ^ m.factorization (p 0) = 4 := by rw [hf0_eq2, p_zero]; norm_num
      rw [hp0]
      calc 420 = 4 * 3 * 5 * 7 := by norm_num
        _ ≤ 4 * (p 1) ^ m.factorization (p 1) * (p 2) ^ m.factorization (p 2) * (p 3) ^ m.factorization (p 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hp2) hp3
    have hm_le360 : m ≤ 360 := by
      have : m = A005179 24 := by change A005179 c = A005179 24; rw [hc24]
      rw [this]
      exact A005179_le (by norm_num) (by decide)
    omega
  · -- Case 3: ds = [5, 4, 2, 2]
    have hr_eq : r = 4 := by rw [← hds_len, hds]; rfl
    have he0 : c.factorization (p 0) = 4 := by have := hds_get 0 (by omega); rw [hds] at this; simp at this; omega
    have he1 : c.factorization (p 1) = 3 := by have := hds_get 1 (by omega); rw [hds] at this; simp at this; omega
    have he2 : c.factorization (p 2) = 1 := by have := hds_get 2 (by omega); rw [hds] at this; simp at this; omega
    have he3 : c.factorization (p 3) = 1 := by have := hds_get 3 (by omega); rw [hds] at this; simp at this; omega
    have hi_le1 : i ≤ 1 := by
      by_contra hgt; have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl <;> omega
    have hf1_lt : m.factorization (p 1) < c.factorization (p 1) := by
      rcases eq_or_lt_of_le hi_le1 with rfl | h0
      · exact hlt'
      · have hi0 : i = 0 := by omega
        subst hi0
        -- Actually if i = 0 and M = 5, f 0 < 4 => f 1 ≤ f 0 ≤ 3; wait if f 1 = 3, f 0 = 3, then g 0 = 4, g k ≤ 4 for ALL k!
        -- Still 5 and 7 cannot divide ANY g k (since g k ≤ 4), impossible since 5 ∣ c!!
        by_contra hge
        have hgk_le4 : ∀ k < s, m.factorization (p k) + 1 ≤ 4 := fun k _ => by
          have hle_ant : m.factorization (p k) ≤ m.factorization (p 0) :=
            A005179_factorization_antitone hc (Nat.zero_le k)
          omega
        have h5c : 5 ∣ c := by
          rw [← p_two]
          exact Nat.dvd_of_mem_primeFactors (by
            rw [A005179_primeFactors_eq hb.1, Finset.mem_image]
            exact ⟨2, Finset.mem_range.mpr (show 2 < r by omega), rfl⟩)
        rw [← A005179_prod_d hc] at h5c
        rcases (Nat.prime_five.prime.dvd_finsetProd_iff _).mp h5c with ⟨k, hk, h5gk⟩
        have := hgk_le4 k (Finset.mem_range.mp hk)
        have h5le : 5 ≤ m.factorization (p k) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h5gk
        omega
    exact kill_r4_57 hb.1 hr_eq (show c.factorization (p 0) ≤ 6 by omega)
      (show c.factorization (p 1) ≤ 4 by omega) (show 3 ≤ c.factorization (p 1) by omega) he2 he3 hf1_lt
  · -- Case 4: ds = [7, 4, 2, 2]
    have hr_eq : r = 4 := by rw [← hds_len, hds]; rfl
    have he0 : c.factorization (p 0) = 6 := by have := hds_get 0 (by omega); rw [hds] at this; simp at this; omega
    have he1 : c.factorization (p 1) = 3 := by have := hds_get 1 (by omega); rw [hds] at this; simp at this; omega
    have he2 : c.factorization (p 2) = 1 := by have := hds_get 2 (by omega); rw [hds] at this; simp at this; omega
    have he3 : c.factorization (p 3) = 1 := by have := hds_get 3 (by omega); rw [hds] at this; simp at this; omega
    have hi_le1 : i ≤ 1 := by
      by_contra hgt; have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl <;> omega
    have hf1_lt : m.factorization (p 1) < c.factorization (p 1) := by
      rcases eq_or_lt_of_le hi_le1 with rfl | h0
      · exact hlt'
      · have hi0 : i = 0 := by omega
        subst hi0
        -- If i = 0 and f 0 < 6, then g k ≤ 6 for all k, so 7 cannot divide any g k, contradicting 7 ∣ c!
        have hgk_le6 : ∀ k < s, m.factorization (p k) + 1 ≤ 6 := fun k _ => by
          have hle_ant : m.factorization (p k) ≤ m.factorization (p 0) :=
            A005179_factorization_antitone hc (Nat.zero_le k)
          omega
        have h7c : 7 ∣ c := by
          rw [← p_three]
          exact Nat.dvd_of_mem_primeFactors (by
            rw [A005179_primeFactors_eq hb.1, Finset.mem_image]
            exact ⟨3, Finset.mem_range.mpr (show 3 < r by omega), rfl⟩)
        rw [← A005179_prod_d hc] at h7c
        rcases (Nat.prime_seven.prime.dvd_finsetProd_iff _).mp h7c with ⟨k, hk, h7gk⟩
        have := hgk_le6 k (Finset.mem_range.mp hk)
        have h7le : 7 ≤ m.factorization (p k) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h7gk
        omega
    exact kill_r4_57 hb.1 hr_eq (show c.factorization (p 0) ≤ 6 by omega)
      (show c.factorization (p 1) ≤ 4 by omega) (show 3 ≤ c.factorization (p 1) by omega) he2 he3 hf1_lt
  · -- Case 5: ds = [7, 5, 2, 2]
    have hr_eq : r = 4 := by rw [← hds_len, hds]; rfl
    have he0 : c.factorization (p 0) = 6 := by have := hds_get 0 (by omega); rw [hds] at this; simp at this; omega
    have he1 : c.factorization (p 1) = 4 := by have := hds_get 1 (by omega); rw [hds] at this; simp at this; omega
    have he2 : c.factorization (p 2) = 1 := by have := hds_get 2 (by omega); rw [hds] at this; simp at this; omega
    have he3 : c.factorization (p 3) = 1 := by have := hds_get 3 (by omega); rw [hds] at this; simp at this; omega
    have hi_le1 : i ≤ 1 := by
      by_contra hgt; have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl <;> omega
    have hf1_lt : m.factorization (p 1) < c.factorization (p 1) := by
      rcases eq_or_lt_of_le hi_le1 with rfl | h0
      · exact hlt'
      · have hi0 : i = 0 := by omega
        subst hi0
        have hgk_le6 : ∀ k < s, m.factorization (p k) + 1 ≤ 6 := fun k _ => by
          have hle_ant : m.factorization (p k) ≤ m.factorization (p 0) :=
            A005179_factorization_antitone hc (Nat.zero_le k)
          omega
        have h7c : 7 ∣ c := by
          rw [← p_three]
          exact Nat.dvd_of_mem_primeFactors (by
            rw [A005179_primeFactors_eq hb.1, Finset.mem_image]
            exact ⟨3, Finset.mem_range.mpr (show 3 < r by omega), rfl⟩)
        rw [← A005179_prod_d hc] at h7c
        rcases (Nat.prime_seven.prime.dvd_finsetProd_iff _).mp h7c with ⟨k, hk, h7gk⟩
        have := hgk_le6 k (Finset.mem_range.mp hk)
        have h7le : 7 ≤ m.factorization (p k) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h7gk
        omega
    exact kill_r4_57 hb.1 hr_eq (show c.factorization (p 0) ≤ 6 by omega)
      (show c.factorization (p 1) ≤ 4 by omega) (show 3 ≤ c.factorization (p 1) by omega) he2 he3 hf1_lt
  · -- Case 6: ds = [9, 4, 2, 2] => b = 144, c = 241920 > 110880 = 2^5 * 3^2 * 5 * 7 * 11 (which also has 144 divisors!)
    have hr_eq : r = 4 := by rw [← hds_len, hds]; rfl
    have he0 : c.factorization (p 0) = 8 := by have := hds_get 0 (by omega); rw [hds] at this; simp at this; omega
    have he1 : c.factorization (p 1) = 3 := by have := hds_get 1 (by omega); rw [hds] at this; simp at this; omega
    have he2 : c.factorization (p 2) = 1 := by have := hds_get 2 (by omega); rw [hds] at this; simp at this; omega
    have he3 : c.factorization (p 3) = 1 := by have := hds_get 3 (by omega); rw [hds] at this; simp at this; omega
    have hb144 : b = 144 := by
      rw [← A005179_prod_d hb.1]
      change ∏ j ∈ Finset.range r, (c.factorization (p j) + 1) = 144
      rw [hr_eq]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, he0, he1, he2, he3]
      norm_num
    have hc241920 : c = 241920 := by
      have hce : c = ∏ j ∈ Finset.range r, (p j) ^ (c.factorization (p j)) := A005179_eq_prod hb.1
      rw [hce, hr_eq]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rw [he0, he1, he2, he3, p_zero, p_one, p_two, p_three]
      norm_num
    have hle110880 : c ≤ 110880 := by
      have : c = A005179 144 := by change A005179 b = A005179 144; rw [hb144]
      rw [this]
      refine A005179_le (by norm_num) ?_
      have h110 : (110880 : ℕ) = ∏ k ∈ Finset.range 5, (p k) ^ ([5, 2, 1, 1, 1].getD k 0) := by
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
          p_zero, p_one, p_two, p_three, p_four, List.getD]
        norm_num
      rw [h110, card_divisors_prod_prime_pow]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, List.getD]
      norm_num
    omega
  · -- Case 7: ds = [13, 11, 7, 2, 2, 2] => om = 31, s ≤ 31, p s ≤ p 31 = 131
    -- For i ≤ 2: f 2 < 6 (or f 0 < 12 / f 1 < 10)
    have hr_eq : r = 6 := by rw [← hds_len, hds]; rfl
    have he0 : c.factorization (p 0) = 12 := by have := hds_get 0 (by omega); rw [hds] at this; simp at this; omega
    have he1 : c.factorization (p 1) = 10 := by have := hds_get 1 (by omega); rw [hds] at this; simp at this; omega
    have he2 : c.factorization (p 2) = 6 := by have := hds_get 2 (by omega); rw [hds] at this; simp at this; omega
    have he3 : c.factorization (p 3) = 1 := by have := hds_get 3 (by omega); rw [hds] at this; simp at this; omega
    have he4 : c.factorization (p 4) = 1 := by have := hds_get 4 (by omega); rw [hds] at this; simp at this; omega
    have he5 : c.factorization (p 5) = 1 := by have := hds_get 5 (by omega); rw [hds] at this; simp at this; omega
    have hom : omega_tot c = 31 := by
      rw [omega_tot_A005179 hb.1]
      change ∑ j ∈ Finset.range r, c.factorization (p j) = 31
      rw [hr_eq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; omega
    have hs_le : s ≤ 31 := by
      have h1 : s ≤ omega_tot c := by
        rw [omega_tot_eq_sum_g hc]
        calc s = ∑ _k ∈ Finset.range s, 1 := by simp
          _ ≤ ∑ k ∈ Finset.range s, omega_tot (m.factorization (p k) + 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hpos : 0 < m.factorization (p k) :=
                (A005179_factorization_pos_iff hc k).mpr (Finset.mem_range.mp hk)
              exact omega_tot_pos_of_two_le (by omega)
      omega
    have hps_le : p s ≤ 131 := by
      have h1 : p s ≤ p 31 := p_mono hs_le
      have h2 : p 31 = 131 := by rw [p_eq_sp (by omega)]; rfl
      omega
    -- All three primes 7, 11, 13 divide c!
    have hdvd_p : ∀ j < 6, p j ∣ c := fun j hj =>
      Nat.dvd_of_mem_primeFactors (by
        rw [A005179_primeFactors_eq hb.1, Finset.mem_image]
        exact ⟨j, Finset.mem_range.mpr (show j < r by omega), rfl⟩)
    have h7c : 7 ∣ c := by rw [← p_three]; exact hdvd_p 3 (by omega)
    have h11c : 11 ∣ c := by rw [← p_four]; exact hdvd_p 4 (by omega)
    have h13c : 13 ∣ c := by
      have hp5 : p 5 = 13 := by rw [p_eq_sp (by omega)]; rfl
      rw [← hp5]; exact hdvd_p 5 (by omega)
    -- Any k < s with two distinct primes q1 < q2 from {7, 11, 13} dividing g k gives (p k)^q2 ≤ p s ≤ 131, impossible since 2^11 = 2048!
    have hno_two : ∀ k < s, ∀ q1 q2, q1.Prime → q2.Prime → 7 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 →
        q1 ∣ (m.factorization (p k) + 1) → q2 ∣ (m.factorization (p k) + 1) → False := by
      intro k hks q1 q2 hq1P hq2P hq1 hq2 hne hd1 hd2
      have hprod_dvd : q1 * q2 ∣ m.factorization (p k) + 1 :=
        ((Nat.coprime_primes hq1P hq2P).mpr hne).mul_dvd_of_dvd_of_dvd hd1 hd2
      rcases hd1 with ⟨v, hv⟩
      have hq2v : q2 ∣ v := by
        rcases hprod_dvd with ⟨t, ht⟩
        exact ⟨t, Nat.eq_of_mul_eq_mul_left hq1P.pos (by rw [← hv, ht, mul_assoc])⟩
      have hv_pos : 0 < v := by
        by_contra h0; have hv0 : v = 0 := by omega
        rw [hv0, mul_zero] at hv; omega
      have hv11 : 11 ≤ v := le_trans hq2 (Nat.le_of_dvd hv_pos hq2v)
      have hnm : (p k) ^ v ≤ p s := A005179_no_merge hc hks hv (by omega) (by omega)
      have h211 : 2 ^ 11 ≤ (p k) ^ v :=
        le_trans (Nat.pow_le_pow_right (by omega) hv11) (Nat.pow_le_pow_left (p_two_le k) v)
      omega
    have h13P : Nat.Prime 13 := by decide
    have hi_le2 : i ≤ 2 := by
      by_contra hgt; have : i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    -- Find k7, k11, k13 < s with 7 ∣ g k7, 11 ∣ g k11, 13 ∣ g k13
    rw [← A005179_prod_d hc] at h7c h11c h13c
    rcases (Nat.prime_seven.prime.dvd_finsetProd_iff _).mp h7c with ⟨k7, hk7, h7g⟩
    rcases (Nat.prime_eleven.prime.dvd_finsetProd_iff _).mp h11c with ⟨k11, hk11, h11g⟩
    rcases (h13P.prime.dvd_finsetProd_iff _).mp h13c with ⟨k13, hk13, h13g⟩
    have hk7_s := Finset.mem_range.mp hk7
    have hk11_s := Finset.mem_range.mp hk11
    have hk13_s := Finset.mem_range.mp hk13
    -- Look at i = 0, 1, 2:
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · -- i = 0, f 0 < 12 => g k ≤ 12 for all k, contradicting 13 ∣ g k13!
      have h1 : m.factorization (p k13) ≤ m.factorization (p 0) :=
        A005179_factorization_antitone hc (Nat.zero_le k13)
      have h2 : 13 ≤ m.factorization (p k13) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h13g
      omega
    · -- i = 1, f 1 < 10 => g k ≤ 10 for all k ≥ 1 => k11 = 0 AND k13 = 0, impossible by hno_two!
      have hk11_0 : k11 = 0 := by
        by_contra hne
        have h1 : m.factorization (p k11) ≤ m.factorization (p 1) :=
          A005179_factorization_antitone hc (show 1 ≤ k11 by omega)
        have h2 : 11 ≤ m.factorization (p k11) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h11g; omega
      have hk13_0 : k13 = 0 := by
        by_contra hne
        have h1 : m.factorization (p k13) ≤ m.factorization (p 1) :=
          A005179_factorization_antitone hc (show 1 ≤ k13 by omega)
        have h2 : 13 ≤ m.factorization (p k13) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h13g; omega
      subst hk11_0; subst hk13_0
      exact hno_two 0 hk11_s 11 13 Nat.prime_eleven h13P (by omega) (by omega) (by omega) h11g h13g
    · -- i = 2, f 2 < 6 => g k ≤ 6 for all k ≥ 2 => k7, k11, k13 ∈ {0, 1} => two of them coincide!
      have hk7_2 : k7 < 2 := by
        by_contra hge
        have h1 : m.factorization (p k7) ≤ m.factorization (p 2) :=
          A005179_factorization_antitone hc (show 2 ≤ k7 by omega)
        have h2 : 7 ≤ m.factorization (p k7) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h7g; omega
      have hk11_2 : k11 < 2 := by
        by_contra hge
        have h1 : m.factorization (p k11) ≤ m.factorization (p 2) :=
          A005179_factorization_antitone hc (show 2 ≤ k11 by omega)
        have h2 : 11 ≤ m.factorization (p k11) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h11g; omega
      have hk13_2 : k13 < 2 := by
        by_contra hge
        have h1 : m.factorization (p k13) ≤ m.factorization (p 2) :=
          A005179_factorization_antitone hc (show 2 ≤ k13 by omega)
        have h2 : 13 ≤ m.factorization (p k13) + 1 := Nat.le_of_dvd (Nat.succ_pos _) h13g; omega
      have hpig : k7 = k11 ∨ k7 = k13 ∨ k11 = k13 := by omega
      rcases hpig with heq | heq | heq
      · rw [heq] at h7g
        exact hno_two k11 hk11_s 7 11 Nat.prime_seven Nat.prime_eleven (by omega) (by omega) (by omega) h7g h11g
      · rw [heq] at h7g
        exact hno_two k13 hk13_s 7 13 Nat.prime_seven h13P (by omega) (by omega) (by omega) h7g h13g
      · rw [heq] at h11g
        exact hno_two k13 hk13_s 11 13 Nat.prime_eleven h13P (by omega) (by omega) (by omega) h11g h13g

/-- Conjecture 1: if `b ∈ InSeq`, then `A005179 b ∈ InSeq`. -/
private theorem conjecture1 (b : ℕ) (hb : InSeq b) : InSeq (A005179 b) := by
  by_cases hb1 : b = 1
  · subst hb1
    rw [A005179_one]
    exact ⟨le_rfl, one_dvd _⟩
  have hb2 : 2 ≤ b := by have := hb.1; omega
  set r := (A005179 b).primeFactors.card
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hprod := A005179_prod_d hb.1
    change ∏ i ∈ Finset.range r, ((A005179 b).factorization (p i) + 1) = b at hprod
    rw [hr0, Finset.range_zero, Finset.prod_empty] at hprod
    omega
  by_cases h512 : 512 ≤ r
  · exact conjecture1_large hb h512
  by_cases h95 : 95 ≤ r
  · exact conjecture1_mid hb h95 (by omega)
  by_cases h22 : 22 ≤ r
  · exact conjecture1_22_94 hb h22 (by omega)
  by_cases h7 : 7 ≤ r
  · exact conjecture1_7_21 hb h7 (by omega)
  exact conjecture1_tiny hb hr1 (by omega)

end OEIS_A262981_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a262981.main :=
  ⟨OEIS_A262981_Proof.conjecture1, OEIS_A262981_Proof.conjecture2⟩
