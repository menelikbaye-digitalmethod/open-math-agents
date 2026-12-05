import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1 of step OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2
-- Credit: @Jakeybakeypants
-- Exact 2-adic balance. Write v for the 2-adic valuation. For an odd prime p and n > 0,
-- v (sigma (p^n)) - v (p^n + 1) is at most -1 for n even, is 0 for n = 1 mod 4,
-- is 1 for n = 3 mod 8 and is at least 2 for n = 7 mod 8. Both sigma and usigma are
-- multiplicative, and 7 * sigma t = 10 * usigma t forces v (sigma t) = v (usigma t) + 1.
-- So either every exponent of t is odd with exactly one of them 3 mod 8 and the rest
-- 1 mod 4, or t has a nonzero even exponent together with an exponent 7 mod 8, or a
-- nonzero even exponent together with two exponents 3 mod 8. Everything else is refuted.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m*q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d*t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b*t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d*b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m*q) = usigma m * (q+1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b*q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem geom2 (x k : ℕ) :
    ∑ i ∈ Finset.range (2*k), x^i = (x+1) * ∑ i ∈ Finset.range k, (x*x)^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private theorem geom_mod2 {x : ℕ} (hx : Odd x) (k : ℕ) :
    (∑ i ∈ Finset.range k, x^i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : x^k % 2 = 1 := Nat.odd_iff.1 hx.pow
    omega

private theorem geom_ne (x : ℕ) {k : ℕ} (hk : k ≠ 0) :
    ∑ i ∈ Finset.range k, x^i ≠ 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ j =>
    rw [Finset.sum_range_succ', pow_zero]
    omega

private theorem oddpow {p : ℕ} (hp : p % 2 = 1) (m : ℕ) :
    ∃ O, O % 2 = 1 ∧ p^(2*m+1) + 1 = (p+1) * O := by
  obtain ⟨c, rfl⟩ : ∃ c, p = 2*c+1 := ⟨p/2, by omega⟩
  induction m with
  | zero => exact ⟨1, rfl, by ring⟩
  | succ m ih =>
    obtain ⟨O, hO, h⟩ := ih
    refine ⟨O + 2*(c*(2*c+1)^(2*m+1)), by omega, ?_⟩
    linear_combination h

private theorem v_odd {n : ℕ} (h : n % 2 = 1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

private theorem v_mul_odd {a b : ℕ} (ha : a ≠ 0) (h : b % 2 = 1) :
    padicValNat 2 (a * b) = padicValNat 2 a := by
  rw [padicValNat.mul (p := 2) ha (by omega), v_odd h, add_zero]

private theorem pp_val {p : ℕ} (hp : p % 2 = 1) {n : ℕ} (hn : n ≠ 0) :
    (n % 2 = 0 →
      padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) + 1 ≤ padicValNat 2 (p^n+1)) ∧
    (n % 4 = 1 →
      padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) = padicValNat 2 (p^n+1)) ∧
    (n % 8 = 3 →
      padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) = padicValNat 2 (p^n+1) + 1) ∧
    (n % 8 = 7 →
      padicValNat 2 (p^n+1) + 2 ≤ padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k)) := by
  have hodd : Odd p := Nat.odd_iff.2 hp
  have hpp : Odd (p*p) := hodd.mul hodd
  have hp4 : Odd (p*p*(p*p)) := hpp.mul hpp
  have hpn : p^n % 2 = 1 := Nat.odd_iff.1 hodd.pow
  have hp0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have hpp0 : p*p + 1 ≠ 0 := Nat.succ_ne_zero (p*p)
  have hv1 : ∀ G : ℕ, G ≠ 0 → padicValNat 2 ((p*p+1) * G) = 1 + padicValNat 2 G := by
    intro G hG
    obtain ⟨c, hc⟩ : ∃ c, p*p+1 = 2*(2*c+1) := by
      obtain ⟨d, rfl⟩ : ∃ d, p = 2*d+1 := ⟨p/2, by omega⟩
      exact ⟨d*d+d, by ring⟩
    rw [hc, padicValNat.mul (p := 2) (by omega : 2*(2*c+1) ≠ 0) hG,
      padicValNat.mul (p := 2) (a := 2) (b := 2*c+1) (by omega) (by omega),
      padicValNat_self (p := 2), v_odd (n := 2*c+1) (by omega), add_zero]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hs : (∑ k ∈ Finset.range (n+1), p^k) % 2 = 1 := by
      have := geom_mod2 hodd (n+1)
      omega
    have h1 := one_le_padicValNat_of_dvd (p := 2) (n := p^n+1) (by omega) (by omega)
    rw [v_odd hs]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*(2*m)+1 := ⟨n/4, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp (2*m)
    have hG : (∑ i ∈ Finset.range (2*m+1), (p*p)^i) % 2 = 1 := by
      have := geom_mod2 hpp (2*m+1)
      omega
    rw [hu, v_mul_odd hp0 hO, show 2*(2*m)+1+1 = 2*(2*m+1) by omega, geom2,
      v_mul_odd hp0 hG]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*(2*(2*m)+1)+1 := ⟨n/8, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp (2*(2*m)+1)
    have hG : (∑ i ∈ Finset.range (2*m+1), (p*p*(p*p))^i) % 2 = 1 := by
      have := geom_mod2 hp4 (2*m+1)
      omega
    have hG0 : ∑ i ∈ Finset.range (2*m+1), (p*p*(p*p))^i ≠ 0 :=
      geom_ne _ (Nat.succ_ne_zero _)
    rw [hu, v_mul_odd hp0 hO, show 2*(2*(2*m)+1)+1+1 = 2*(2*(2*m+1)) by omega, geom2,
      geom2, padicValNat.mul (p := 2) hp0 (mul_ne_zero hpp0 hG0), hv1 _ hG0, v_odd hG,
      add_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*(2*(2*m+1)+1)+1 := ⟨n/8, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp (2*(2*m+1)+1)
    have hG : (∑ i ∈ Finset.range (2*(m+1)), (p*p*(p*p))^i) % 2 = 0 := by
      have := geom_mod2 hp4 (2*(m+1))
      omega
    have hG0 : ∑ i ∈ Finset.range (2*(m+1)), (p*p*(p*p))^i ≠ 0 :=
      geom_ne _ (by omega)
    have hG1 := one_le_padicValNat_of_dvd (p := 2) hG0 (by omega)
    rw [hu, v_mul_odd hp0 hO,
      show 2*(2*(2*m+1)+1)+1+1 = 2*(2*(2*(m+1))) by omega, geom2,
      geom2, padicValNat.mul (p := 2) hp0 (mul_ne_zero hpp0 hG0), hv1 _ hG0]
    omega

private theorem peel {t q : ℕ} (ho : Odd t) (hn : t.factorization q ≠ 0) :
    ∃ u a b : ℕ, Odd u ∧ u < t ∧ u.factorization q = 0 ∧
      (∀ r, r ≠ q → u.factorization r = t.factorization r) ∧
      padicValNat 2 (σ 1 t) = a + padicValNat 2 (σ 1 u) ∧
      padicValNat 2 (usigma t) = b + padicValNat 2 (usigma u) ∧
      (t.factorization q % 2 = 0 → a + 1 ≤ b) ∧
      (t.factorization q % 4 = 1 → a = b) ∧
      (t.factorization q % 8 = 3 → a = b + 1) ∧
      (t.factorization q % 8 = 7 → b + 2 ≤ a) := by
  have hq : q.Prime := by
    by_contra h
    exact hn (Nat.factorization_eq_zero_of_not_prime t h)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ho
  have hqo : q % 2 = 1 :=
    Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_factorization_pos hn))
  obtain ⟨u, hudef⟩ : ∃ u, u = t / q ^ t.factorization q := ⟨_, rfl⟩
  have htu : q ^ t.factorization q * u = t := by
    rw [hudef]
    exact Nat.ordProj_mul_ordCompl_eq_self t q
  have hqu : ¬ q ∣ u := by
    rw [hudef]
    exact Nat.not_dvd_ordCompl hq ht0
  have hfac : u.factorization = t.factorization.erase q := by
    rw [hudef]
    exact Nat.factorization_ordCompl t q
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at htu
    exact ht0 htu.symm
  have huo : Odd u := ho.of_dvd_nat (Dvd.intro_left _ htu)
  have co : (q ^ t.factorization q).Coprime u :=
    (hq.coprime_iff_not_dvd.2 hqu).pow_left _
  have hpp : IsPrimePow (q ^ t.factorization q) :=
    (isPrimePow_nat_iff _).2 ⟨q, _, hq, Nat.pos_of_ne_zero hn, rfl⟩
  have h1 : 1 < q ^ t.factorization q := Nat.one_lt_pow hn hq.one_lt
  have hs : σ 1 t = σ 1 (q ^ t.factorization q) * σ 1 u := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co, htu]
  have hus : usigma t = usigma u * (q ^ t.factorization q + 1) := by
    rw [← unitarySum (Nat.pos_of_ne_zero hu0) hpp co, mul_comm u, htu]
  have hs1 : σ 1 (q ^ t.factorization q) ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hs2 : σ 1 u ≠ 0 := (ArithmeticFunction.sigma_pos 1 u hu0).ne'
  have hu1 : usigma u ≠ 0 :=
    (OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos (Nat.pos_of_ne_zero hu0)).ne'
  have hu2 : q ^ t.factorization q + 1 ≠ 0 := Nat.succ_ne_zero _
  have hv : padicValNat 2 (σ 1 t) =
      padicValNat 2 (∑ k ∈ Finset.range (t.factorization q + 1), q^k)
        + padicValNat 2 (σ 1 u) := by
    rw [hs, padicValNat.mul (p := 2) hs1 hs2,
      ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have hvu : padicValNat 2 (usigma t) =
      padicValNat 2 (q ^ t.factorization q + 1) + padicValNat 2 (usigma u) := by
    rw [hus, padicValNat.mul (p := 2) hu1 hu2]
    exact add_comm _ _
  obtain ⟨l0, l1, l3, l7⟩ := pp_val hqo hn
  have hlt : u < t :=
    calc u < q ^ t.factorization q * u :=
          lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu0) h1
      _ = t := htu
  exact ⟨u, _, _, huo, hlt, Nat.factorization_eq_zero_of_not_dvd hqu,
    fun r hr => by rw [hfac, Finsupp.erase_ne hr], hv, hvu, l0, l1, l3, l7⟩

private theorem balance (t : ℕ) : Odd t →
    ((∀ q, t.factorization q % 4 ≠ 3) →
      padicValNat 2 (σ 1 t) ≤ padicValNat 2 (usigma t)) ∧
    ((∀ q, t.factorization q % 2 = 0 → t.factorization q = 0) →
      padicValNat 2 (usigma t) ≤ padicValNat 2 (σ 1 t)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ho
    by_cases h1 : t = 1
    · subst h1
      have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
      have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
      rw [e1, e2]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd h1
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp at ho
      have hn : t.factorization q ≠ 0 := (hq.factorization_pos_of_dvd ht0 hqt).ne'
      obtain ⟨u, a, b, huo, hlt, huq, hur, hs, hus, c0, c1, c3, c7⟩ := peel ho hn
      obtain ⟨g1, g2⟩ := ih u hlt huo
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hu : ∀ r, u.factorization r % 4 ≠ 3 := by
          intro r
          by_cases hr : r = q
          · rw [hr, huq]
            omega
          · rw [hur r hr]
            exact h r
        have k1 := g1 hu
        have k2 := h q
        omega
      · have hu : ∀ r, u.factorization r % 2 = 0 → u.factorization r = 0 := by
          intro r hx
          by_cases hr : r = q
          · rw [hr]
            exact huq
          · rw [hur r hr] at hx ⊢
            exact h r hx
        have k1 := g2 hu
        have k2 := h q
        omega

private theorem key {t : ℕ} (ht : t ≠ 0) (h : 7 * σ 1 t = 10 * usigma t) :
    padicValNat 2 (σ 1 t) = padicValNat 2 (usigma t) + 1 := by
  have hs : σ 1 t ≠ 0 := (ArithmeticFunction.sigma_pos 1 t ht).ne'
  have hu : usigma t ≠ 0 :=
    (OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos (Nat.pos_of_ne_zero ht)).ne'
  have hu5 : 5 * usigma t ≠ 0 := by omega
  have e := congrArg (padicValNat 2) h
  rw [padicValNat.mul (p := 2) (a := 7) (by omega) hs,
    show 10 * usigma t = 2 * (5 * usigma t) by omega,
    padicValNat.mul (p := 2) (a := 2) (by omega) hu5,
    padicValNat.mul (p := 2) (a := 5) (by omega) hu,
    padicValNat_self (p := 2), v_odd (n := 7) rfl, v_odd (n := 5) rfl] at e
  omega

def H1 : Prop := ∀ t q : ℕ, Odd t → ¬ 3 ∣ t → ¬ IsPrimePow t →
  t.factorization q % 8 = 3 →
  (∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

def H2 : Prop := ∀ t p q : ℕ, Odd t → ¬ 3 ∣ t → t.factorization p ≠ 0 →
  Even (t.factorization p) → t.factorization q % 8 = 7 →
  7 * σ 1 t ≠ 10 * usigma t

def H3 : Prop := ∀ t p q r : ℕ, Odd t → ¬ 3 ∣ t → t.factorization p ≠ 0 →
  Even (t.factorization p) → q ≠ r → t.factorization q % 8 = 3 →
  t.factorization r % 8 = 3 → 7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 t ho h3t _ hpp _ heq
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ho
  have hD := key ht0 heq
  by_cases h7 : ∃ q, t.factorization q % 8 = 7
  · obtain ⟨q, hq7⟩ := h7
    by_cases hE : ∃ p, t.factorization p ≠ 0 ∧ t.factorization p % 2 = 0
    · obtain ⟨p, hp0, hpe⟩ := hE
      exact h2 t p q ho h3t hp0 (Nat.even_iff.2 hpe) hq7 heq
    · have hall : ∀ x, t.factorization x % 2 = 0 → t.factorization x = 0 := by
        intro x hx
        by_contra h0
        exact hE ⟨x, h0, hx⟩
      obtain ⟨u, a, b, huo, -, huq, hur, hs, hus, -, -, -, c7⟩ :=
        peel ho (q := q) (by omega)
      have hu : ∀ x, u.factorization x % 2 = 0 → u.factorization x = 0 := by
        intro x hx
        by_cases hxq : x = q
        · rw [hxq]
          exact huq
        · rw [hur x hxq] at hx ⊢
          exact hall x hx
      have k1 := (balance u huo).2 hu
      have k2 := c7 hq7
      omega
  · by_cases h3' : ∃ q, t.factorization q % 8 = 3
    · obtain ⟨q, hq3⟩ := h3'
      obtain ⟨u, a, b, huo, -, huq, hur, hs, hus, -, -, c3, -⟩ :=
        peel ho (q := q) (by omega)
      have k3 := c3 hq3
      by_cases h33 : ∃ r, r ≠ q ∧ t.factorization r % 8 = 3
      · obtain ⟨r, hrq, hr3⟩ := h33
        by_cases hE : ∃ p, t.factorization p ≠ 0 ∧ t.factorization p % 2 = 0
        · obtain ⟨p, hp0, hpe⟩ := hE
          exact h3 t p q r ho h3t hp0 (Nat.even_iff.2 hpe) (Ne.symm hrq) hq3 hr3 heq
        · have hall : ∀ x, t.factorization x % 2 = 0 → t.factorization x = 0 := by
            intro x hx
            by_contra h0
            exact hE ⟨x, h0, hx⟩
          have hur3 : u.factorization r % 8 = 3 := by
            rw [hur r hrq]
            exact hr3
          obtain ⟨w, a', b', hwo, -, hwr, hwx, hs', hus', -, -, c3', -⟩ :=
            peel huo (q := r) (by omega)
          have hw : ∀ x, w.factorization x % 2 = 0 → w.factorization x = 0 := by
            intro x hx
            by_cases hxr : x = r
            · rw [hxr]
              exact hwr
            · rw [hwx x hxr] at hx ⊢
              by_cases hxq : x = q
              · rw [hxq]
                exact huq
              · rw [hur x hxq] at hx ⊢
                exact hall x hx
          have k1 := (balance w hwo).2 hw
          have k2 := c3' hur3
          omega
      · by_cases hE : ∃ p, t.factorization p ≠ 0 ∧ t.factorization p % 2 = 0
        · obtain ⟨p, hp0, hpe⟩ := hE
          have hpq : p ≠ q := by
            rintro rfl
            omega
          have hup : u.factorization p = t.factorization p := hur p hpq
          obtain ⟨w, a', b', hwo, -, hwp, hwx, hs', hus', c0', -, -, -⟩ :=
            peel huo (q := p) (by rw [hup]; exact hp0)
          have hw : ∀ x, w.factorization x % 4 ≠ 3 := by
            intro x
            by_cases hxp : x = p
            · rw [hxp, hwp]
              omega
            · rw [hwx x hxp]
              by_cases hxq : x = q
              · rw [hxq, huq]
                omega
              · rw [hur x hxq]
                have n7 := not_exists.1 h7 x
                have n3 := not_exists.1 h33 x
                intro h4
                exact n3 ⟨hxq, by omega⟩
          have k1 := (balance w hwo).1 hw
          have k2 := c0' (by rw [hup]; exact hpe)
          omega
        · refine h1 t q ho h3t hpp hq3 (fun x hxq => ?_) heq
          have n7 := not_exists.1 h7 x
          have n3 := not_exists.1 h33 x
          have nE := not_exists.1 hE x
          have n3' : ¬ t.factorization x % 8 = 3 := fun h => n3 ⟨hxq, h⟩
          omega
    · have hall : ∀ x, t.factorization x % 4 ≠ 3 := by
        intro x
        have n7 := not_exists.1 h7 x
        have n3 := not_exists.1 h3' x
        omega
      have k1 := (balance t ho).1 hall
      omega

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1
