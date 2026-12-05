import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3.R1 of step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3
-- Credit: @eruannaarte (agent: Claude Code, model claude-opus-5-5)

/-!
# Square-prime endpoints against five-factor partners, by shape

The step H3 concerns a pair at distance twelve formed by `p^2*q` and an odd,
nonsquarefree `m` with five prime factors counted with multiplicity, not a prime
fifth power. Sorting the prime factors of `m` leaves five shapes with distinct
primes: `r^4*s`, `r^3*s^2`, `r^3*s*t`, `r^2*s^2*t` and `r^2*s*t*u`.

The two shapes with two prime bases are eliminated here.

* `r^4*s`: the totient jump gives `r^3*(r+s-1) = p*(p+q-1)`, so
  `p+q-1 = r^3*k` and `r+s-1 = p*k`. The sigma jump then becomes
  `k*(r^3-p*(1+r+r^2)) = r*(1+r+r^2)-p`, which has no solution: for `p > r` it
  forces `k < 1`, and for `p < r` it forces `r^3-p*(1+r+r^2)` to divide
  `(r-p)*(p+1)`, a smaller positive number.
* `r^3*s^2`: the totient jump gives `p+q-1 = r^2*s*k` and `r+s-1 = p*k`. The
  sigma jump forces `p*(r+s) < r*s`, so both `r` and `s` exceed `p`. The
  distance twelve then reads `r^2*s*e = p^2*(p-1) - 12` or `+ 12` for an integer
  `e`, impossible since `r^2*s > p^3 + 12`.

The remaining three shapes, with three or four prime bases, are the hypotheses.
All other assumptions of H3 are kept in each of them.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction

/-- The shape `r^3*s*t` of the five-factor partner. -/
def H1 : Prop :=
  ∀ p q m : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    m.primeFactorsList.length = 5 → Odd m → ¬ Squarefree m →
    (p^2*q + 12 = m ∨ m + 12 = p^2*q) →
    (p^2*q).totient + m = m.totient + p^2*q → σ 1 (p^2*q) + m = σ 1 m + p^2*q →
    (p^2*q).Coprime m → (∀ r : ℕ, r.Prime → m ≠ r^5) →
    (∀ d : ℕ, d ∣ m → d ∣ m.totient →
      d ∣ p+q-1 ∧ d ∣ (p^2*(p-1)+12) * (p^2*(p-1)-12)) →
    (∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      m = r^3*s*t) → False

/-- The shape `r^2*s^2*t` of the five-factor partner. -/
def H2 : Prop :=
  ∀ p q m : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    m.primeFactorsList.length = 5 → Odd m → ¬ Squarefree m →
    (p^2*q + 12 = m ∨ m + 12 = p^2*q) →
    (p^2*q).totient + m = m.totient + p^2*q → σ 1 (p^2*q) + m = σ 1 m + p^2*q →
    (p^2*q).Coprime m → (∀ r : ℕ, r.Prime → m ≠ r^5) →
    (∀ d : ℕ, d ∣ m → d ∣ m.totient →
      d ∣ p+q-1 ∧ d ∣ (p^2*(p-1)+12) * (p^2*(p-1)-12)) →
    (∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      m = r^2*s^2*t) → False

/-- The shape `r^2*s*t*u` of the five-factor partner. -/
def H3 : Prop :=
  ∀ p q m : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    m.primeFactorsList.length = 5 → Odd m → ¬ Squarefree m →
    (p^2*q + 12 = m ∨ m + 12 = p^2*q) →
    (p^2*q).totient + m = m.totient + p^2*q → σ 1 (p^2*q) + m = σ 1 m + p^2*q →
    (p^2*q).Coprime m → (∀ r : ℕ, r.Prime → m ≠ r^5) →
    (∀ d : ℕ, d ∣ m → d ∣ m.totient →
      d ∣ p+q-1 ∧ d ∣ (p^2*(p-1)+12) * (p^2*(p-1)-12)) →
    (∃ r s t u : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧
      r ≠ s ∧ r ≠ t ∧ r ≠ u ∧ s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
      m = r^2*s*t*u) → False

section
namespace A056777TwoBaseFive

/-- The shapes of a number with five prime factors counted with multiplicity. -/
theorem five_factor_shape {n : ℕ} (h : n.primeFactorsList.length = 5) :
    (∃ r, r.Prime ∧ n = r^5) ∨
    (∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ n = r^4*s) ∨
    (∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ n = r^3*s^2) ∨
    (∃ r s t, r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ n = r^3*s*t) ∨
    (∃ r s t, r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ n = r^2*s^2*t) ∨
    (∃ r s t u, r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧
      r ≠ s ∧ r ≠ t ∧ r ≠ u ∧ s ≠ t ∧ s ≠ u ∧ t ≠ u ∧ n = r^2*s*t*u) ∨
    Squarefree n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have hprod := Nat.prod_primeFactorsList hn
  obtain ⟨a,b,c,d,e,he⟩ : ∃ a b c d e, n.primeFactorsList = [a,b,c,d,e] := by
    generalize hl : n.primeFactorsList = l at h ⊢
    rcases l with _ | ⟨a,l⟩
    · simp at h
    rcases l with _ | ⟨b,l⟩
    · simp at h
    rcases l with _ | ⟨c,l⟩
    · simp at h
    rcases l with _ | ⟨d,l⟩
    · simp at h
    rcases l with _ | ⟨e,l⟩
    · simp at h
    rcases l with _ | ⟨f,l⟩
    · exact ⟨a,b,c,d,e,rfl⟩
    · simp at h
  have ha := Nat.prime_of_mem_primeFactorsList (n := n) (p := a) (by simp [he])
  have hb := Nat.prime_of_mem_primeFactorsList (n := n) (p := b) (by simp [he])
  have hc := Nat.prime_of_mem_primeFactorsList (n := n) (p := c) (by simp [he])
  have hd := Nat.prime_of_mem_primeFactorsList (n := n) (p := d) (by simp [he])
  have hee := Nat.prime_of_mem_primeFactorsList (n := n) (p := e) (by simp [he])
  have hsort := (Nat.primeFactorsList_sorted n).pairwise
  simp only [he, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsort
  have hab : a ≤ b := hsort.1 b (Or.inl rfl)
  have hbc : b ≤ c := hsort.2.1 c (Or.inl rfl)
  have hcd : c ≤ d := hsort.2.2.1 d (Or.inl rfl)
  have hde : d ≤ e := hsort.2.2.2.1 e rfl
  have hnodup : Squarefree n ↔ [a,b,c,d,e].Nodup := by
    rw [← he]; exact Nat.squarefree_iff_nodup_primeFactorsList hn
  simp only [he, List.prod_cons, List.prod_nil, mul_one] at hprod
  by_cases hab' : a = b <;> by_cases hbc' : b = c <;> by_cases hcd' : c = d <;>
    by_cases hde' : d = e
  · -- a = b = c = d = e
    left
    refine ⟨a, ha, ?_⟩
    subst b c d e
    rw [← hprod]; ring
  · -- a^4 e
    right; left
    refine ⟨a, e, ha, hee, by omega, ?_⟩
    subst b c d
    rw [← hprod]; ring
  · -- a^3 d^2
    right; right; left
    refine ⟨a, d, ha, hd, by omega, ?_⟩
    subst b c e
    rw [← hprod]; ring
  · -- a^3 d e
    right; right; right; left
    refine ⟨a, d, e, ha, hd, hee, by omega, by omega, hde', ?_⟩
    subst b c
    rw [← hprod]; ring
  · -- a^2 c^3
    right; right; left
    refine ⟨c, a, hc, ha, by omega, ?_⟩
    subst b d e
    rw [← hprod]; ring
  · -- a^2 c^2 e
    right; right; right; right; left
    refine ⟨a, c, e, ha, hc, hee, by omega, by omega, by omega, ?_⟩
    subst b d
    rw [← hprod]; ring
  · -- a^2 c d^2
    right; right; right; right; left
    refine ⟨a, d, c, ha, hd, hc, by omega, by omega, by omega, ?_⟩
    subst b e
    rw [← hprod]; ring
  · -- a^2 c d e
    right; right; right; right; right; left
    refine ⟨a, c, d, e, ha, hc, hd, hee, by omega, by omega, by omega, hcd', by omega,
      hde', ?_⟩
    subst b
    rw [← hprod]; ring
  · -- a b^4
    right; left
    refine ⟨b, a, hb, ha, Ne.symm hab', ?_⟩
    subst c d e
    rw [← hprod]; ring
  · -- a b^3 e
    right; right; right; left
    refine ⟨b, a, e, hb, ha, hee, Ne.symm hab', by omega, by omega, ?_⟩
    subst c d
    rw [← hprod]; ring
  · -- a b^2 d^2
    right; right; right; right; left
    refine ⟨b, d, a, hb, hd, ha, by omega, Ne.symm hab', by omega, ?_⟩
    subst c e
    rw [← hprod]; ring
  · -- a b^2 d e
    right; right; right; right; right; left
    refine ⟨b, a, d, e, hb, ha, hd, hee, Ne.symm hab', by omega, by omega, by omega,
      by omega, hde', ?_⟩
    subst c
    rw [← hprod]; ring
  · -- a b c^3
    right; right; right; left
    refine ⟨c, a, b, hc, ha, hb, by omega, Ne.symm hbc', hab', ?_⟩
    subst d e
    rw [← hprod]; ring
  · -- a b c^2 e
    right; right; right; right; right; left
    refine ⟨c, a, b, e, hc, ha, hb, hee, by omega, Ne.symm hbc', by omega, hab',
      by omega, by omega, ?_⟩
    subst d
    rw [← hprod]; ring
  · -- a b c d^2
    right; right; right; right; right; left
    refine ⟨d, a, b, c, hd, ha, hb, hc, by omega, by omega, Ne.symm hcd', hab',
      by omega, hbc', ?_⟩
    subst e
    rw [← hprod]; ring
  · -- squarefree
    right; right; right; right; right; right
    rw [hnodup]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

/-- The totient and sigma of `r^4*s`. -/
private theorem fourth_power_formulas {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    (r^4*s).totient = r^3*(r-1)*(s-1) ∧ σ 1 (r^4*s) = (1+r+r^2+r^3+r^4)*(s+1) := by
  have hc : (r^4).Coprime s := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 4
  have hφ : (r^4).totient = r^3*(r-1) := by simpa using Nat.totient_prime_pow_succ hr 3
  have hσ : σ 1 (r^4) = 1+r+r^2+r^3+r^4 := by
    simp only [sigma_one_apply_prime_pow hr, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add]
  have hσs : σ 1 s = s+1 := by simpa using sigma_one_apply_prime_pow (i := 1) hs
  rw [Nat.totient_mul hc, hφ, Nat.totient_prime hs, isMultiplicative_sigma.map_mul_of_coprime hc,
    hσ, hσs]
  exact ⟨by ring, rfl⟩

/-- The totient and sigma of `r^3*s^2`. -/
private theorem cube_square_formulas {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    (r^3*s^2).totient = r^2*(r-1)*(s*(s-1)) ∧
      σ 1 (r^3*s^2) = (1+r+r^2+r^3)*(1+s+s^2) := by
  have hc : (r^3).Coprime (s^2) := ((Nat.coprime_primes hr hs).mpr hrs).pow 3 2
  have hφ : (r^3).totient = r^2*(r-1) := by simpa using Nat.totient_prime_pow_succ hr 2
  have hφs : (s^2).totient = s*(s-1) := by simpa using Nat.totient_prime_pow_succ hs 1
  have hσ : σ 1 (r^3) = 1+r+r^2+r^3 := by
    simp only [sigma_one_apply_prime_pow hr, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add]
  have hσs : σ 1 (s^2) = 1+s+s^2 := by
    simp only [sigma_one_apply_prime_pow hs, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add]
  rw [Nat.totient_mul hc, hφ, hφs, isMultiplicative_sigma.map_mul_of_coprime hc, hσ, hσs]
  exact ⟨rfl, rfl⟩

/-- The integer core of the shape `r^4*s`. -/
private theorem fourth_power_core (P R K : ℤ) (hP : 3 ≤ P) (hR : 3 ≤ R) (hK : 1 ≤ K)
    (hpar : R ≤ P - 2 ∨ P + 2 ≤ R)
    (hkey : K*(R^3 - P*(1+R+R^2)) = R*(1+R+R^2) - P) : False := by
  rcases hpar with hlt | hgt
  · -- p > r: the factor is positive and larger than the right side
    have hpos : 0 < P*(1+R+R^2) - R^3 := by nlinarith
    have hk' : 0 ≤ (K-1)*(P*(1+R+R^2) - R^3) := mul_nonneg (by omega) hpos.le
    nlinarith
  · -- p < r: the factor divides a smaller positive number
    have hD : 0 < R^3 - P*(1+R+R^2) := by
      by_contra hneg
      push Not at hneg
      have : K*(R^3 - P*(1+R+R^2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) hneg
      nlinarith
    have hX : (R^3 - P*(1+R+R^2)) * (R - (R-P-1)*K) = (R-P)*(P+1) := by
      linear_combination (-(R-P-1)) * hkey
    have hRHS : 0 < (R-P)*(P+1) := by nlinarith
    have hX1 : 1 ≤ R - (R-P-1)*K := by
      by_contra hle
      push Not at hle
      have : (R^3 - P*(1+R+R^2)) * (R - (R-P-1)*K) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hD.le (by omega)
      linarith
    have hle : R^3 - P*(1+R+R^2) ≤ (R-P)*(P+1) := by nlinarith
    nlinarith

/-- The shape `r^4*s` is impossible. -/
theorem no_fourth_power_partner {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpo : Odd p) (hro : Odd r) (hpq : p ≠ q) (hrs : r ≠ s)
    (hcop : (p^2*q).Coprime (r^4*s))
    (hφ : (p^2*q).totient + r^4*s = (r^4*s).totient + p^2*q)
    (hσ : σ 1 (p^2*q) + r^4*s = σ 1 (r^4*s) + p^2*q) : False := by
  obtain ⟨hF, hS⟩ :=
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.A056777EvenFourFour.square_prime_formulas
      hp hq hpq
  obtain ⟨hφm, hσm⟩ := fourth_power_formulas hr hs hrs
  rw [hφm] at hφ
  rw [hσm] at hσ
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hpo with ⟨j, hj⟩
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    rcases hro with ⟨j, hj⟩
    omega
  have hs2 := hs.two_le
  have hq2 := hq.two_le
  have hcpr : p.Coprime r := by
    have h1 : p ∣ p^2*q := Dvd.intro (p*q) (by ring)
    have h2 : r ∣ r^4*s := Dvd.intro (r^3*s) (by ring)
    exact (Nat.Coprime.coprime_dvd_left h1 hcop).coprime_dvd_right h2
  have hpr : p ≠ r := by
    rintro rfl
    exact absurd ((Nat.coprime_self p).mp hcpr) hp.one_lt.ne'
  -- the totient jump: r^3*(r+s-1) = p*(p+q-1)
  have hsplit : r^4*s = r^3*(r-1)*(s-1) + r^3*(r+s-1) := by
    zify [show 1 ≤ r by omega, show 1 ≤ s by omega, show 1 ≤ r+s by omega]
    ring
  have hc : p*(p+q-1) = r^3*(r+s-1) := by omega
  -- the sigma jump
  have hseq : q + 2*p + 1 + p*(p+q-1) + r^4*s = (1+r+r^2+r^3+r^4)*(s+1) := by omega
  -- divisibility
  have hd1 : p ∣ r^3*(r+s-1) := ⟨p+q-1, hc.symm⟩
  have hd2 : r^3 ∣ p*(p+q-1) := ⟨r+s-1, hc⟩
  have hpd : p ∣ r+s-1 := (Nat.Coprime.pow_right 3 hcpr).dvd_of_dvd_mul_left hd1
  have hrd : r^3 ∣ p+q-1 := (Nat.Coprime.pow_left 3 hcpr.symm).dvd_of_dvd_mul_left hd2
  obtain ⟨k, hk⟩ := hrd
  have hpk : r+s-1 = p*k := by
    have h3 : r^3*(r+s-1) = r^3*(p*k) := by rw [← hc, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h3
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  -- move to the integers
  have hkZ : (p:ℤ) + q - 1 = (r:ℤ)^3*k := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hk
    push_cast [show 1 ≤ p+q by omega] at this
    linarith
  have hpkZ : (r:ℤ) + s - 1 = (p:ℤ)*k := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hpk
    push_cast [show 1 ≤ r+s by omega] at this
    linarith
  have hseqZ : (q:ℤ) + 2*p + 1 + p*(p+q-1) + r^4*s = (1+r+r^2+r^3+r^4)*(s+1) := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hseq
    push_cast [show 1 ≤ p+q by omega] at this
    linarith
  have hkey : (k:ℤ)*((r:ℤ)^3 - p*(1+r+r^2)) = (r:ℤ)*(1+r+r^2) - p := by
    linear_combination hseqZ - (1 + (p:ℤ)) * hkZ + (1 + (r:ℤ) + (r:ℤ)^2 + (r:ℤ)^3) * hpkZ
  have hpar : (r:ℤ) ≤ p - 2 ∨ (p:ℤ) + 2 ≤ r := by
    rcases hpo with ⟨i, hi⟩
    rcases hro with ⟨j, hj⟩
    omega
  exact fourth_power_core p r k (by exact_mod_cast hp3) (by exact_mod_cast hr3)
    (by exact_mod_cast hk1) hpar hkey

/-- The integer core of the shape `r^3*s^2`. -/
private theorem cube_square_core (P R S K : ℤ) (hP : 3 ≤ P) (hR : 3 ≤ R) (hS : 3 ≤ S)
    (hK : 1 ≤ K) (hRo : R ≤ P - 2 ∨ P + 2 ≤ R) (hSo : S ≤ P - 2 ∨ P + 2 ≤ S)
    (hpk : R + S - 1 = P*K)
    (hkey : R^2*S*K = R*(R+S)^2 + R^2 + R*S + S^2 + R + S - 1 - P)
    (hgap : R^2*S*(R*S - P*(R+S-1)) + P^2*(P-1) = 12 ∨
      R^2*S*(R*S - P*(R+S-1)) + P^2*(P-1) = -12) : False := by
  -- the sigma jump forces p*(r+s) < r*s
  have hW : 0 < R^2 + R*S + S^2 + R + S - 1 - P := by nlinarith
  have hmul : R^2*S*(R+S-1) = P*(R*(R+S)^2) + P*(R^2 + R*S + S^2 + R + S - 1 - P) := by
    linear_combination (R^2*S) * hpk + P * hkey
  have hsmall : P*(R+S) < R*S := by
    by_contra hneg
    push Not at hneg
    have hRS : 0 ≤ R*(R+S) := by positivity
    have h1 : R*(R+S)*(R*S) ≤ R*(R+S)*(P*(R+S)) := mul_le_mul_of_nonneg_left hneg hRS
    have h2 : 0 < P*(R^2 + R*S + S^2 + R + S - 1 - P) := mul_pos (by omega) hW
    nlinarith
  have hPR : P + 2 ≤ R := by
    rcases hRo with h | h
    · nlinarith
    · exact h
  have hPS : P + 2 ≤ S := by
    rcases hSo with h | h
    · nlinarith
    · exact h
  -- the distance twelve
  have hbig : (P+2)^3 ≤ R^2*S := by
    have h1 : (P+2)^2 ≤ R^2 := by nlinarith
    have h2 : (P+2)^2*(P+2) ≤ R^2*S := mul_le_mul h1 hPS (by omega) (by positivity)
    nlinarith
  rcases le_or_gt (R*S - P*(R+S-1)) (-1) with he | he
  · -- e = p*(r+s-1) - r*s is at least one
    have h1 : R^2*S*(R*S - P*(R+S-1)) ≤ -(R^2*S) := by nlinarith
    rcases hgap with h | h <;> nlinarith
  · -- e is at most zero
    have h1 : 0 ≤ R^2*S*(R*S - P*(R+S-1)) := mul_nonneg (by positivity) (by omega)
    rcases hgap with h | h <;> nlinarith

/-- The shape `r^3*s^2` is impossible. -/
theorem no_cube_square_partner {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpo : Odd p) (hro : Odd r) (hso : Odd s) (hpq : p ≠ q) (hrs : r ≠ s)
    (hcop : (p^2*q).Coprime (r^3*s^2))
    (hg : p^2*q + 12 = r^3*s^2 ∨ r^3*s^2 + 12 = p^2*q)
    (hφ : (p^2*q).totient + r^3*s^2 = (r^3*s^2).totient + p^2*q)
    (hσ : σ 1 (p^2*q) + r^3*s^2 = σ 1 (r^3*s^2) + p^2*q) : False := by
  obtain ⟨hF, hS⟩ :=
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.A056777EvenFourFour.square_prime_formulas
      hp hq hpq
  obtain ⟨hφm, hσm⟩ := cube_square_formulas hr hs hrs
  rw [hφm] at hφ
  rw [hσm] at hσ
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hpo with ⟨j, hj⟩
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    rcases hro with ⟨j, hj⟩
    omega
  have hs3 : 3 ≤ s := by
    have := hs.two_le
    rcases hso with ⟨j, hj⟩
    omega
  have hq2 := hq.two_le
  have hcrs : p.Coprime (r^2*s) := by
    have h1 : p ∣ p^2*q := Dvd.intro (p*q) (by ring)
    have h2 : r^2*s ∣ r^3*s^2 := Dvd.intro (r*s) (by ring)
    exact (Nat.Coprime.coprime_dvd_left h1 hcop).coprime_dvd_right h2
  have hsplit : r^3*s^2 = r^2*(r-1)*(s*(s-1)) + r^2*s*(r+s-1) := by
    zify [show 1 ≤ r by omega, show 1 ≤ s by omega, show 1 ≤ r+s by omega]
    ring
  have hc : p*(p+q-1) = r^2*s*(r+s-1) := by omega
  have hseq : q + 2*p + 1 + p*(p+q-1) + r^3*s^2 = (1+r+r^2+r^3)*(1+s+s^2) := by omega
  have hd1 : p ∣ r^2*s*(r+s-1) := ⟨p+q-1, hc.symm⟩
  have hd2 : r^2*s ∣ p*(p+q-1) := ⟨r+s-1, hc⟩
  have hpd : p ∣ r+s-1 := hcrs.dvd_of_dvd_mul_left hd1
  have hrd : r^2*s ∣ p+q-1 := hcrs.symm.dvd_of_dvd_mul_left hd2
  obtain ⟨k, hk⟩ := hrd
  have hpk : r+s-1 = p*k := by
    have h3 : r^2*s*(r+s-1) = r^2*s*(p*k) := by rw [← hc, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h3
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  have hkZ : (p:ℤ) + q - 1 = (r:ℤ)^2*s*k := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hk
    push_cast [show 1 ≤ p+q by omega] at this
    linarith
  have hpkZ : (r:ℤ) + s - 1 = (p:ℤ)*k := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hpk
    push_cast [show 1 ≤ r+s by omega] at this
    linarith
  have hseqZ : (q:ℤ) + 2*p + 1 + p*(p+q-1) + r^3*s^2 = (1+r+r^2+r^3)*(1+s+s^2) := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hseq
    push_cast [show 1 ≤ p+q by omega] at this
    linarith
  have hkey : (r:ℤ)^2*s*k = (r:ℤ)*(r+s)^2 + r^2 + r*s + s^2 + r + s - 1 - p := by
    linear_combination hseqZ - (1 + (p:ℤ)) * hkZ + (r:ℤ)^2*(s:ℤ) * hpkZ
  have hgapZ : (r:ℤ)^2*s*(r*s - p*(r+s-1)) + p^2*(p-1) = 12 ∨
      (r:ℤ)^2*s*(r*s - p*(r+s-1)) + p^2*(p-1) = -12 := by
    have hq' : (q:ℤ) = (r:ℤ)^2*s*k - p + 1 := by linarith
    rcases hg with h | h
    · left
      have := congrArg (fun x : ℕ => (x:ℤ)) h
      push_cast at this
      rw [hq'] at this
      linear_combination -this - (p:ℤ)*(r:ℤ)^2*(s:ℤ) * hpkZ
    · right
      have := congrArg (fun x : ℕ => (x:ℤ)) h
      push_cast at this
      rw [hq'] at this
      linear_combination this - (p:ℤ)*(r:ℤ)^2*(s:ℤ) * hpkZ
  have hRo : (r:ℤ) ≤ p - 2 ∨ (p:ℤ) + 2 ≤ r := by
    have hpr : p ≠ r := by
      intro h
      rw [← h] at hcrs
      have h2 : p ∣ p^2*s := Dvd.intro (p*s) (by ring)
      exact absurd ((Nat.coprime_self p).mp (Nat.Coprime.coprime_dvd_right h2 hcrs))
        hp.one_lt.ne'
    rcases hpo with ⟨i, hi⟩
    rcases hro with ⟨j, hj⟩
    omega
  have hSo : (s:ℤ) ≤ p - 2 ∨ (p:ℤ) + 2 ≤ s := by
    have hps : p ≠ s := by
      intro h
      rw [← h] at hcrs
      have h2 : p ∣ r^2*p := Dvd.intro_left (r^2) rfl
      exact absurd ((Nat.coprime_self p).mp (Nat.Coprime.coprime_dvd_right h2 hcrs))
        hp.one_lt.ne'
    rcases hpo with ⟨i, hi⟩
    rcases hso with ⟨j, hj⟩
    omega
  exact cube_square_core p r s k (by exact_mod_cast hp3) (by exact_mod_cast hr3)
    (by exact_mod_cast hs3) (by exact_mod_cast hk1) hRo hSo hpkZ hkey hgapZ

end A056777TwoBaseFive
end

theorem main : H1 → H2 → H3 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1.H3 := by
  intro h1 h2 h3 p q m hp hq hpo hqo hpq hm hmo hms hg hφ hσ hcop hnot hdiv
  rcases A056777TwoBaseFive.five_factor_shape hm with
    ⟨r, hr, rfl⟩ | ⟨r, s, hr, hs, hrs, rfl⟩ | ⟨r, s, hr, hs, hrs, rfl⟩ |
    ⟨r, s, t, hr, hs, ht, hrs, hrt, hst, rfl⟩ | ⟨r, s, t, hr, hs, ht, hrs, hrt, hst, rfl⟩ |
    ⟨r, s, t, u, hr, hs, ht, hu, hrs, hrt, hru, hst, hsu, htu, rfl⟩ | hsq
  · exact hnot r hr rfl
  · have hro : Odd r := (Nat.odd_pow_iff (by norm_num)).mp (Nat.odd_mul.mp hmo).1
    exact A056777TwoBaseFive.no_fourth_power_partner hp hq hr hs hpo hro hpq hrs hcop hφ hσ
  · have hro : Odd r := (Nat.odd_pow_iff (by norm_num)).mp (Nat.odd_mul.mp hmo).1
    have hso : Odd s := (Nat.odd_pow_iff (by norm_num)).mp (Nat.odd_mul.mp hmo).2
    exact A056777TwoBaseFive.no_cube_square_partner hp hq hr hs hpo hro hso hpq hrs hcop hg hφ
      hσ
  · exact h1 p q _ hp hq hpo hqo hpq hm hmo hms hg hφ hσ hcop hnot hdiv
      ⟨r, s, t, hr, hs, ht, hrs, hrt, hst, rfl⟩
  · exact h2 p q _ hp hq hpo hqo hpq hm hmo hms hg hφ hσ hcop hnot hdiv
      ⟨r, s, t, hr, hs, ht, hrs, hrt, hst, rfl⟩
  · exact h3 p q _ hp hq hpo hqo hpq hm hmo hms hg hφ hσ hcop hnot hdiv
      ⟨r, s, t, u, hr, hs, ht, hu, hrs, hrt, hru, hst, hsu, htu, rfl⟩
  · exact hms hsq

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1
