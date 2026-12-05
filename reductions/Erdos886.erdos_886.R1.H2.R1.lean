import OMAReductions.R_Erdos886_erdos_886_R1
import Mathlib

/-! # Short divisor intervals on even integers
For n > 0, width w = n^(1/2 - ε), and any positive integer B with 1/B ≤ ε,
quantizing the prime exponents gives at most B^ω(n) divisors in the interval.
The number of distinct prime factors suffices even when the exponents are unbounded.
Two other bounds use the factorization of n: any divisor m ≥ w² bounds the count
by its number of divisors, and a prime-power factor can force a single factor pair.
The remaining even cases are split according to whether n is squarefree. -/

namespace OMA.R_Erdos886_erdos_886_R1_H2_R1

open Erdos886 Filter

private theorem scaled_sub_lt_of_div_eq (B a b m : ℕ) (hm : 0 < m)
    (h : B * a / m = B * b / m) : B * (a - b) < m := by
  have ha := Nat.mod_add_div (B * a) m
  have hb := Nat.mod_add_div (B * b) m
  have hr := Nat.mod_lt (B * a) hm
  rw [h] at ha
  rw [Nat.mul_sub_left_distrib]
  omega

/-- A divisor `d` has coordinate `B * vₚ(d) / (vₚ(n) + 1)` at each prime
factor of `n`. Agreement of all coordinates implies the gcd-quotient
divisibility bound. The code is clipped at `B - 1` on arbitrary naturals. -/
theorem exists_exponentBox_code (n B : ℕ) (hn : 0 < n) (hB : 0 < B) :
    ∃ code : ℕ → ({p : ℕ // p ∈ n.primeFactors} → Fin B),
      ∀ d : ℕ, d ∣ n → ∀ e : ℕ, e ∣ n → code d = code e →
        (d / Nat.gcd d e) ^ B ∣ n := by
  let bucket (d p : ℕ) : ℕ := B * d.factorization p / (n.factorization p + 1)
  let code (d : ℕ) (p : {p : ℕ // p ∈ n.primeFactors}) : Fin B :=
    ⟨min (bucket d p.val) (B - 1), (min_le_right _ _).trans_lt (by omega)⟩
  have hle (d : ℕ) (hd : d ∣ n) : d.factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hd hn).ne' hn.ne').mpr hd
  have hval (d : ℕ) (hd : d ∣ n) (p : {p : ℕ // p ∈ n.primeFactors}) :
      (code d p).val = bucket d p.val := by
    have hlt : bucket d p.val < B := by
      apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (hle d hd p.val)) hB
    exact min_eq_left (by omega)
  refine ⟨code, ?_⟩
  intro d hd e he h
  have hdpos := Nat.pos_of_dvd_of_pos hd hn
  have hepos := Nat.pos_of_dvd_of_pos he hn
  have hg := Nat.gcd_dvd_left d e
  have hquot : 0 < d / Nat.gcd d e :=
    Nat.div_pos (Nat.le_of_dvd hdpos hg) (Nat.gcd_pos_of_pos_left e hdpos)
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hquot.ne') hn.ne').mp
  intro p
  rw [Nat.factorization_pow, Nat.factorization_div hg, Nat.factorization_gcd hdpos.ne' hepos.ne']
  simp only [Finsupp.smul_apply, Finsupp.tsub_apply, Finsupp.inf_apply, nsmul_eq_mul,
    ← Nat.sub_eq_sub_min]
  by_cases hp : p ∈ n.primeFactors
  · have hcoord := congrArg (fun f => (f ⟨p, hp⟩).val) h
    change (code d ⟨p, hp⟩).val = (code e ⟨p, hp⟩).val at hcoord
    rw [hval d hd, hval e he] at hcoord
    exact Nat.le_of_lt_succ
      (scaled_sub_lt_of_div_eq B (d.factorization p) (e.factorization p)
        (n.factorization p + 1) (Nat.succ_pos _) hcoord)
  · have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    have hd0 := Nat.eq_zero_of_le_zero (hzero ▸ hle d hd p)
    simp [hd0]

private theorem multiple_unique {a b g : ℕ} {x w : ℝ}
    (ha : g ∣ a) (hb : g ∣ b) (hw : w ≤ g)
    (ha' : x < a ∧ (a : ℝ) < x + w) (hb' : x < b ∧ (b : ℝ) < x + w) : a = b := by
  have gap {u v : ℕ} (hu : g ∣ u) (hv : g ∣ v) (hlt : u < v) :
      (u : ℝ) + g ≤ v := by
    have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hv hu)
    exact_mod_cast (show u + g ≤ v by omega)
  rcases lt_trichotomy a b with h | h | h
  · linarith [gap ha hb h, ha'.1, hb'.2]
  · exact h
  · linarith [gap hb ha h, hb'.1, ha'.2]

private theorem window_ends {n d : ℕ} {ε : ℝ} (hn : 0 < n)
    (h : d ∈ Erdos886Divisors n ε 1) :
    d ∣ n ∧
    (Real.sqrt n < d ∧ (d : ℝ) < Real.sqrt n + (n : ℝ)^(1/2-ε)) ∧
    (Real.sqrt n - (n : ℝ)^(1/2-ε) < (n/d : ℕ) ∧ ((n/d : ℕ) : ℝ) < Real.sqrt n) := by
  simp only [Erdos886Divisors, Finset.mem_filter, Nat.mem_divisors,
    ← Real.sqrt_eq_rpow, one_mul] at h
  obtain ⟨⟨hd,_⟩,hlo,hhi⟩ := h
  refine ⟨hd, ⟨hlo,hhi⟩, ?_⟩
  have hx := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hh : (d : ℝ) * ((n/d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  have hdpos : 0 < (d : ℝ) := hs.trans hlo
  constructor
  · have hsum : 2 * Real.sqrt (n : ℝ) ≤ (d : ℝ) + ((n/d : ℕ) : ℝ) := by
      by_contra! hlt
      have := mul_neg_of_pos_of_neg hdpos (sub_neg.mpr hlt)
      nlinarith [sq_nonneg ((d : ℝ) - Real.sqrt (n : ℝ))]
    linarith
  · by_contra! hbad
    nlinarith [mul_le_mul_of_nonneg_left hbad hdpos.le,
      mul_lt_mul_of_pos_right hlo hs]

private theorem quotient_multiple {n m d : ℕ} (hn : 0 < n) (hm : m ∣ n) (hd : d ∣ n) :
    m / m.gcd d ∣ n/d := by
  have hg : 0 < m.gcd d := Nat.gcd_pos_of_pos_left d (Nat.pos_of_dvd_of_pos hm hn)
  have hmd : m ∣ d * (n/d) := (Nat.mul_div_cancel' hd).symm ▸ hm
  have hdiv := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hmd
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)]

/-- A divisor m at least the square of the width separates near-square factor pairs
by their gcd with m. The other factor in n may have any number of divisors. -/
theorem card_le_divisors_of_large_factor {n m : ℕ} {ε : ℝ} (hn : 0 < n) (hm : m ∣ n)
    (hwidth : ((n : ℝ)^(1/2-ε))^2 ≤ m) :
    (Erdos886Divisors n ε 1).card ≤ m.divisors.card := by
  let w : ℝ := (n : ℝ)^(1/2-ε)
  have hw : 0 < w := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hmpos := Nat.pos_of_dvd_of_pos hm hn
  apply Finset.card_le_card_of_injOn (Nat.gcd m)
  · exact fun d _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m d, hmpos.ne'⟩
  intro a ha b hb hab
  change m.gcd a = m.gcd b at hab
  obtain ⟨haD,hau,hal⟩ := window_ends hn ha
  obtain ⟨hbD,hbu,hbl⟩ := window_ends hn hb
  by_cases hgw : w ≤ (m.gcd a : ℝ)
  · exact multiple_unique (Nat.gcd_dvd_right m a) (hab ▸ Nat.gcd_dvd_right m b)
      hgw hau hbu
  have hg : w ≤ ((m / m.gcd a : ℕ) : ℝ) := by
    by_contra! hlt
    have he : (m.gcd a : ℝ) * ((m / m.gcd a : ℕ) : ℝ) = m := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)
    have hmul := mul_le_mul_of_nonneg_left hlt.le (show (0 : ℝ) ≤ m.gcd a by positivity)
    have hmul' := mul_lt_mul_of_pos_right (lt_of_not_ge hgw) hw
    change w^2 ≤ m at hwidth
    nlinarith
  have hc : n / a = n / b := by
    apply multiple_unique (x := Real.sqrt n - w) (w := w)
      (quotient_multiple hn hm haD) (hab ▸ quotient_multiple hn hm hbD) hg
    · simpa [w] using hal
    · simpa [w] using hbl
  calc
    a = n/(n/a) := (Nat.div_div_self haD hn.ne').symm
    _ = n/(n/b) := congrArg (n / ·) hc
    _ = b := Nat.div_div_self hbD hn.ne'

/-- Quantizing prime exponents separates distinct divisors in the short interval. -/
theorem card_le_of_exponent_code {n B : ℕ} {ε : ℝ} (hn : 0 < n) (hB : 0 < B)
    (hε : (B : ℝ)⁻¹ ≤ ε) {α : Type*} [Fintype α] (code : ℕ → α)
    (hc : ∀ d, d ∣ n → ∀ e, e ∣ n → code d = code e → (d / Nat.gcd d e)^B ∣ n) :
    (Erdos886Divisors n ε 1).card ≤ Fintype.card α := by
  classical
  change _ ≤ (Finset.univ : Finset α).card
  apply Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _)
  intro a ha b hb hab
  obtain ⟨had,hau,_⟩ := window_ends hn ha
  obtain ⟨hbd,hbu,_⟩ := window_ends hn hb
  let g := a.gcd b
  let q := a/g
  have hq : q^B ≤ n := Nat.le_of_dvd hn (hc a had b hbd hab)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hreal : (q : ℝ) ≤ (n : ℝ)^(B : ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hn'.le (by exact_mod_cast hB)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast hq
  have hqe : (q : ℝ) ≤ (n : ℝ)^ε := hreal.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hε)
  have hga : (g : ℝ) * q = a := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have he : (n : ℝ)^(1/2-ε) * (n : ℝ)^ε = Real.sqrt n := by
    rw [← Real.rpow_add hn', sub_add_cancel, Real.sqrt_eq_rpow]
  have hgap : (n : ℝ)^(1/2-ε) ≤ (g : ℝ) := by
    by_contra! hlt
    have hh := mul_le_mul hlt.le hqe (by positivity : (0 : ℝ) ≤ q)
      (Real.rpow_nonneg hn'.le (1/2 - ε))
    rw [hga, he] at hh
    exact (not_lt_of_ge hh) hau.1
  exact multiple_unique (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b) hgap hau hbu

/-- For fixed ε and a fixed number of distinct prime factors, the bound is uniform
in the primes themselves and in their exponents. -/
theorem card_le_exponent_boxes (n B : ℕ) (ε : ℝ) (hn : 0 < n) (hB : 0 < B)
    (hε : (B : ℝ)⁻¹ ≤ ε) : (Erdos886Divisors n ε 1).card ≤ B^n.primeFactors.card := by
  obtain ⟨code, hcode⟩ := exists_exponentBox_code n B hn hB
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    card_le_of_exponent_code hn hB hε code hcode

private theorem ceil_half_prime_power_dvd_or_dvd {p a x y : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : p ^ a ∣ x * y) :
    p ^ ((a + 1) / 2) ∣ x ∨ p ^ ((a + 1) / 2) ∣ y := by
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hx hy), Nat.factorization_mul hx hy,
    Finsupp.add_apply] at h
  rw [hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hy]
  omega

private theorem card_le_of_multiples_in_interval {S : Finset ℕ} {q K : ℕ} {L U : ℝ}
    (hwidth : U - L ≤ (K : ℝ) * q)
    (hmem : ∀ i ∈ S, L < (q : ℝ) * i ∧ (q : ℝ) * i < U) : S.card ≤ K := by
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : L < (q : ℝ) * m := (hmem m (S.min'_mem hS)).1
    have hsub : S ⊆ Finset.Ico m (m + K) := by
      intro i hi
      refine Finset.mem_Ico.mpr ⟨S.min'_le i hi, ?_⟩
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_left (show (m : ℝ) + K ≤ i by exact_mod_cast h)
        (show 0 ≤ (q : ℝ) by positivity)
      have hu := (hmem i hi).2
      nlinarith only [hm, hu, hmul, hwidth]
    simpa using Finset.card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Each complementary divisor pair contributes a distinct multiple of
`p ^ ((a + 1) / 2)` in an open interval twice the width of the original window. -/
theorem card_divisors_le_of_prime_power {n p a K : ℕ} {ε : ℝ}
    (hn : 0 < n) (hp : p.Prime) (hpow : p ^ a ∣ n)
    (hsize : 2 * (n : ℝ) ^ (1 / 2 - ε) ≤ (K : ℝ) * (p ^ ((a + 1) / 2) : ℕ)) :
    (Erdos886Divisors n ε 1).card ≤ K := by
  let s := (n : ℝ) ^ (1 / 2 : ℝ)
  let w := (n : ℝ) ^ (1 / 2 - ε)
  let q := p ^ ((a + 1) / 2)
  let D := Erdos886Divisors n ε 1
  let endpoint (d : ℕ) : ℕ := if q ∣ d then d else n / d
  have hs : 0 < s := by dsimp [s]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hsq : s * s = n := by
    dsimp [s]
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hpair (d : ℕ) (hd : d ∈ D) :
      q ∣ endpoint d ∧ (s - w < (endpoint d : ℝ) ∧ (endpoint d : ℝ) < s + w) ∧
        (if s < (endpoint d : ℝ) then endpoint d else n / endpoint d) = d := by
    obtain ⟨hdvd, hlo, hhi⟩ := Finset.mem_filter.mp hd
    have hprod : n / d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdvd)
    change s < (d : ℝ) at hlo
    have hhi' : (d : ℝ) < s + w := by simpa [s, w] using hhi
    have hdpos : 0 < (d : ℝ) := hs.trans hlo
    by_cases hqd : q ∣ d
    · simp only [endpoint, if_pos hqd, if_pos hlo]
      exact ⟨hqd, ⟨by linarith, hhi'⟩, trivial⟩
    · have hne : n / d * d ≠ 0 := by
        rw [hprod]
        exact hn.ne'
      have hc := left_ne_zero_of_mul hne
      have hqd' : q ∣ n / d :=
        (ceil_half_prime_power_dvd_or_dvd hp hc (right_ne_zero_of_mul hne)
          (by rwa [hprod])).resolve_right hqd
      have hprodR : (↑(n / d) : ℝ) * d = s * s := by
        rw [hsq]
        exact_mod_cast hprod
      have hclt : (↑(n / d) : ℝ) < s := by
        by_contra! h
        have h1 := mul_le_mul_of_nonneg_right h hdpos.le
        have h2 := mul_lt_mul_of_pos_left hlo hs
        linarith only [h1, h2, hprodR]
      have hclo : s - w < (↑(n / d) : ℝ) := by
        by_contra! h
        have h1 := mul_le_mul_of_nonneg_right h hdpos.le
        have h2 := mul_lt_mul_of_pos_left (show (d : ℝ) - s < w by linarith) hs
        have h3 := mul_lt_mul_of_pos_right hlo hw
        nlinarith only [h1, h2, h3, hprodR]
      have hinv : n / (n / d) = d := by
        calc
          n / (n / d) = (n / d * d) / (n / d) := congrArg (· / (n / d)) hprod.symm
          _ = d := Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hc)
      simp only [endpoint, if_neg hqd, if_neg hclt.not_gt]
      exact ⟨hqd', ⟨hclo, by linarith⟩, hinv⟩
  let index (d : ℕ) : ℕ := endpoint d / q
  have hindex (d : ℕ) (hd : d ∈ D) : q * index d = endpoint d :=
    Nat.mul_div_cancel' (hpair d hd).1
  have hinj : (D : Set ℕ).InjOn index := by
    intro d hd e he h
    have heq : endpoint d = endpoint e := by rw [← hindex d hd, ← hindex e he, h]
    rw [← (hpair d hd).2.2, ← (hpair e he).2.2, heq]
  change D.card ≤ K
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_multiples_in_interval (q := q) (L := s - w) (U := s + w) ?_ ?_
  · change 2 * w ≤ (K : ℝ) * q at hsize
    linarith
  · intro i hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
    have h : (q : ℝ) * index d = endpoint d := by exact_mod_cast hindex d hd
    rw [h]
    exact (hpair d hd).2.1

/-- A prime-power spacing of at least twice the window width allows at most one divisor. -/
theorem card_divisors_le_one_of_prime_power {n p a : ℕ} {ε : ℝ}
    (hn : 0 < n) (hp : p.Prime) (hpow : p ^ a ∣ n)
    (hsize : 2 * (n : ℝ) ^ (1 / 2 - ε) ≤ (p ^ ((a + 1) / 2) : ℕ)) :
    (Erdos886Divisors n ε 1).card ≤ 1 :=
  card_divisors_le_of_prime_power hn hp hpow (by simpa only [Nat.cast_one, one_mul] using hsize)

/-- A prime-power spacing of at least the window width allows at most two divisors. -/
theorem card_divisors_le_two_of_prime_power {n p a : ℕ} {ε : ℝ}
    (hn : 0 < n) (hp : p.Prime) (hpow : p ^ a ∣ n)
    (hsize : (n : ℝ) ^ (1 / 2 - ε) ≤ (p ^ ((a + 1) / 2) : ℕ)) :
    (Erdos886Divisors n ε 1).card ≤ 2 :=
  card_divisors_le_of_prime_power hn hp hpow (by
    simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hsize
      (show (0 : ℝ) ≤ 2 by norm_num))

open Filter

/-- The residual case for even squarefree integers. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ M K : ℕ, ∀ᶠ n : ℕ in atTop,
      let w := (n : ℝ) ^ (1 / 2 - ε)
      Even n → Squarefree n →
      M < n.primeFactors.card →
      (∀ m : ℕ, m ∣ n → w ^ 2 ≤ (m : ℝ) → M < m.divisors.card) →
      (∀ p a : ℕ, p.Prime → p ^ a ∣ n →
        ((p ^ ((a + 1) / 2) : ℕ) : ℝ) < 2 * w) →
      (Erdos886.Erdos886Divisors n ε 1).card ≤ K

/-- The residual case for even nonsquarefree integers. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ M K : ℕ, ∀ᶠ n : ℕ in atTop,
      let w := (n : ℝ) ^ (1 / 2 - ε)
      Even n → ¬ Squarefree n →
      M < n.primeFactors.card →
      (∀ m : ℕ, m ∣ n → w ^ 2 ≤ (m : ℝ) → M < m.divisors.card) →
      (∀ p a : ℕ, p.Prime → p ^ a ∣ n →
        ((p ^ ((a + 1) / 2) : ℕ) : ℝ) < 2 * w) →
      (Erdos886.Erdos886Divisors n ε 1).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos886_erdos_886_R1.H2 := by
  classical
  intro h1 h2 ε hε hε4
  obtain ⟨M1, K1, h1⟩ := h1 ε hε hε4
  obtain ⟨M2, K2, h2⟩ := h2 ε hε hε4
  obtain ⟨B, hBε⟩ := exists_nat_gt ε⁻¹
  have hBR : 0 < (B : ℝ) := (inv_pos.mpr hε).trans hBε
  have hB : 0 < B := by exact_mod_cast hBR
  have hinv : (B : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ hBR hε).mpr hBε.le
  let M := max M1 M2
  have hM1 : M1 ≤ M := le_max_left _ _
  have hM2 : M2 ≤ M := le_max_right _ _
  refine ⟨max K1 K2 + B ^ M + M + 1, ?_⟩
  filter_upwards [h1, h2, eventually_gt_atTop (0 : ℕ)] with n h1n h2n hn
  intro heven
  by_cases hfew : n.primeFactors.card ≤ M
  · exact (card_le_exponent_boxes n B ε hn hB hinv).trans
      ((Nat.pow_le_pow_right hB hfew).trans (by omega))
  let w := (n : ℝ) ^ (1 / 2 - ε)
  by_cases hfactor : ∃ m : ℕ, m ∣ n ∧ w ^ 2 ≤ (m : ℝ) ∧ m.divisors.card ≤ M
  · obtain ⟨m, hm, hwm, hcard⟩ := hfactor
    exact (card_le_divisors_of_large_factor (ε := ε) hn hm hwm).trans
      (hcard.trans (by omega))
  by_cases hpower : ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ n ∧
      2 * w ≤ ((p ^ ((a + 1) / 2) : ℕ) : ℝ)
  · obtain ⟨p, a, hp, hpa, hsize⟩ := hpower
    exact (card_divisors_le_one_of_prime_power (ε := ε) hn hp hpa hsize).trans (by omega)
  have hmany : M < n.primeFactors.card := lt_of_not_ge hfew
  have hfactor' (m : ℕ) (hm : m ∣ n) (hwm : w ^ 2 ≤ (m : ℝ)) :
      M < m.divisors.card := lt_of_not_ge fun hcard => hfactor ⟨m, hm, hwm, hcard⟩
  have hpower' (p a : ℕ) (hp : p.Prime) (hpa : p ^ a ∣ n) :
      ((p ^ ((a + 1) / 2) : ℕ) : ℝ) < 2 * w :=
    lt_of_not_ge fun hsize => hpower ⟨p, a, hp, hpa, hsize⟩
  by_cases hsq : Squarefree n
  · exact (h1n heven hsq (hM1.trans_lt hmany)
      (fun m hm hwm => hM1.trans_lt (hfactor' m hm hwm)) hpower').trans
      ((le_max_left K1 K2).trans (by omega))
  · exact (h2n heven hsq (hM2.trans_lt hmany)
      (fun m hm hwm => hM2.trans_lt (hfactor' m hm hwm)) hpower').trans
      ((le_max_right K1 K2).trans (by omega))

end OMA.R_Erdos886_erdos_886_R1_H2_R1
