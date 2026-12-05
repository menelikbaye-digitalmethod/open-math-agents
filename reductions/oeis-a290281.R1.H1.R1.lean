import OMAReductions.R_oeis_a290281_R1
import Mathlib

/-!
# A finite search at each number of prime factors for OEIS A290281

Suppose a squarefree counterexample satisfies `n - 1 = t * φ(n) + λ(n)` with `t ≥ 2`.
The coprimality of `n` and `φ(n)` and Korselt's divisibilities exclude up to four prime
factors. Write `n = a * b`, with `a` a prefix of the ordered prime factors and `b > 1`.
With `f = φ(a)` and `g = φ(b)`, the gap between the two totient ratios exceeds `1/f²`.
Indeed the full ratio `(n-1)/φ(n)` lies on the grid `t + 1/D` for `D = φ(n)/λ(n)`.
When `a > t*f`, comparison with `a/f` bounds the denominator `D < f`. When `a < t*f`,
the integer `t` already gives the gap. Parity rules out equality at nonempty prefixes.

If `p` is the next prime and `r` factors remain, counting residues removed by each factor
gives `p*(b-g) ≤ r*b`. The ratio gap then yields `p ≤ r*(a*f+1)`. Iterating gives
`n ≤ (2*k+1)^(4^k)` for `k` prime factors.

For each proper cofactor `m` obtained by removing the largest prime, the quotient `t`
determines the single candidate for that prime. The two remaining searches cover
`t = 2` and `t ≥ 3`. Their ranges are finite for each fixed number of prime factors.

Source: https://oeis.org/A290281
Credit: @i-kacba
-/

namespace OMA.R_oeis_a290281_R1_H1_R1



namespace CarmichaelCofactor

open ArithmeticFunction

theorem exponent_dvd_pred {n : ℕ} (h : (n - 1) % n.totient = carmichael n) :
    carmichael n ∣ n - 1 := by
  have hd := Nat.div_add_mod (n - 1) n.totient
  rw [h] at hd
  rw [← hd]
  exact dvd_add (dvd_mul_of_dvd_left (carmichael_dvd_totient n) _) dvd_rfl

theorem coprime_totient {n : ℕ} (hn : 0 < n) (h : (n - 1) % n.totient = carmichael n) :
    n.Coprime n.totient := by
  by_contra hc
  obtain ⟨p, hp, hpn, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  let : NeZero n := ⟨hn.ne'⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.card_units_eq_totient] at hpt
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hpt
  have hpl : p ∣ carmichael n := by
    rw [carmichael_eq_exponent', ← hu]
    exact Monoid.order_dvd_exponent u
  have hboth := Nat.dvd_sub hpn (hpl.trans (exponent_dvd_pred h))
  rw [show n - (n - 1) = 1 by omega] at hboth
  exact hp.not_dvd_one hboth

theorem carmichael_prime {p : ℕ} (hp : p.Prime) : carmichael p = p - 1 := by
  by_cases h2 : p = 2
  · subst p
    simpa using carmichael_two_pow_of_le_two (n := 1) (by decide)
  · simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h2

/-- Removing a prime factor turns the original equation into one on divisors of the cofactor minus one. -/
theorem cofactor_equation {a p t : ℕ} (ha : 0 < a) (hp : p.Prime) (hc : a.Coprime p) :
    (a * p - 1 = t * (a * p).totient + carmichael (a * p)) ↔
      (p - 1 ∣ a - 1 ∧ a + (a - 1) / (p - 1) =
        t * a.totient + (carmichael a).lcm (p - 1) / (p - 1)) := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp, carmichael_mul hc, carmichael_prime hp]
  let b := p - 1
  have hb : 0 < b := Nat.sub_pos_of_lt hp.one_lt
  have hp' : p = b + 1 := by dsimp [b]; omega
  have hl := Nat.div_mul_cancel (Nat.dvd_lcm_right (carmichael a) b)
  have he : a * p - 1 = a * b + (a - 1) := by rw [hp', Nat.mul_add]; simp; omega
  change a * p - 1 = t * (a.totient * b) + (carmichael a).lcm b ↔ _
  conv_lhs => rw [he, ← hl, ← Nat.mul_assoc, ← Nat.add_mul]
  change a * b + (a - 1) = (t * a.totient + (carmichael a).lcm b / b) * b ↔
    b ∣ a - 1 ∧ a + (a - 1) / b = t * a.totient + (carmichael a).lcm b / b
  constructor
  · intro eq
    have hd : b ∣ a - 1 := (Nat.dvd_add_right (Nat.dvd_mul_left b a)).mp (eq ▸ Nat.dvd_mul_left _ _)
    refine ⟨hd, Nat.eq_of_mul_eq_mul_right hb ?_⟩
    rw [Nat.add_mul, Nat.div_mul_cancel hd, eq]
  · rintro ⟨hd, eq⟩
    rw [← eq, Nat.add_mul, Nat.div_mul_cancel hd]

end CarmichaelCofactor

namespace CarmichaelSmallSupport

private theorem not_dvd_sub_one {k p q : ℕ} (hcop : k.Coprime k.totient)
    (hp : p ∈ k.primeFactorsList) (hq : q ∈ k.primeFactorsList) : ¬ p ∣ q - 1 := by
  intro hdvd
  have htot := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactorsList hq)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactorsList hq)] at htot
  exact (Nat.prime_of_mem_primeFactorsList hp).ne_one
    (Nat.eq_one_of_dvd_coprimes hcop (Nat.dvd_of_mem_primeFactorsList hp) (hdvd.trans htot))

private theorem three_le_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hndvd : ¬ p ∣ q - 1) : 3 ≤ p := by
  have hp2 := hp.two_le
  by_contra! h
  have hpeq : p = 2 := by omega
  subst p
  exact hndvd (hq.even_sub_one (by omega)).two_dvd

private theorem triple_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hpndvdq : ¬ p ∣ q - 1)
    (hpndvdr : ¬ p ∣ r - 1) (hqndvdr : ¬ q ∣ r - 1) :
    p * (q * r) ≤ 2 * ((p - 1) * ((q - 1) * (r - 1))) := by
  have hp3 := three_le_of_prime_lt hp hq hpq hpndvdq
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  by_cases hp5 : 5 ≤ p
  -- Each (p - 1) / p is at least 4 / 5, and 2 * (4 / 5)^3 > 1.
  · have h₁ : 4 * p ≤ 5 * (p - 1) := by omega
    have h₂ : 4 * q ≤ 5 * (q - 1) := by omega
    have h₃ : 4 * r ≤ 5 * (r - 1) := by omega
    have h : 64 * (p * (q * r)) ≤ 125 * ((p - 1) * ((q - 1) * (r - 1))) := by
      convert Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃) using 1 <;> ring
    omega
  have hpeq : p = 3 := by omega
  subst p
  by_cases hqeq : q = 5
  · subst q
    have hr16 : 16 ≤ r := by
      by_contra! h
      have hsmall : r = 7 ∨ r = 11 ∨ r = 13 := by
        interval_cases r <;> (try norm_num at hr) <;> decide
      rcases hsmall with rfl | rfl | rfl
      · exact hpndvdr (by decide)
      · exact hqndvdr (by decide)
      · exact hpndvdr (by decide)
    norm_num
    omega
  -- The lower bounds 3, 7, and 8 give 2 * (2 / 3) * (6 / 7) * (7 / 8) = 1.
  · have hq7 : 7 ≤ q := by omega
    have h₁ : 6 * q ≤ 7 * (q - 1) := by omega
    have h₂ : 7 * r ≤ 8 * (r - 1) := by omega
    have h : 42 * (q * r) ≤ 56 * ((q - 1) * (r - 1)) := by
      convert Nat.mul_le_mul h₁ h₂ using 1 <;> ring
    norm_num
    omega

/-- A squarefree number coprime to its totient with at most three prime factors
satisfies the totient bound used for the Carmichael remainder condition. -/
theorem sub_one_lt_two_mul_totient_of_gcd_eq_one {k : ℕ} (hsf : Squarefree k)
    (hcard : k.primeFactors.card ≤ 3) (hgcd : k.gcd k.totient = 1) :
    k - 1 < 2 * k.totient := by
  have hcop : k.Coprime k.totient := Nat.coprime_iff_gcd_eq_one.mpr hgcd
  have hnodup := hsf.nodup_primeFactorsList
  have hlen : k.primeFactorsList.length ≤ 3 := by
    rwa [← List.toFinset_card_of_nodup hnodup, Nat.toFinset_factors]
  have hk := Nat.prod_primeFactorsList hsf.ne_zero
  have hphi : k.totient = (k.primeFactorsList.map (fun p => p - 1)).prod := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
      Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero), one_mul,
      ← Nat.toFinset_factors, List.prod_toFinset _ hnodup]
  have hsorted : k.primeFactorsList.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨(Nat.primeFactorsList_sorted k).pairwise,
      List.nodup_iff_pairwise_ne.mp hnodup⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hprime : ∀ p ∈ k.primeFactorsList, p.Prime := fun _ => Nat.prime_of_mem_primeFactorsList
  have hndvd : ∀ p ∈ k.primeFactorsList, ∀ q ∈ k.primeFactorsList, ¬ p ∣ q - 1 :=
    fun _ hp _ hq => not_dvd_sub_one hcop hp hq
  rw [hphi]
  conv_lhs => rw [← hk]
  generalize k.primeFactorsList = l at hlen hsorted hprime hndvd ⊢
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, l⟩⟩⟩⟩
  · decide
  · have hp := (hprime p (by simp)).two_le
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    omega
  · have hp := hprime p (by simp)
    have hq := hprime q (by simp)
    have hpq := (List.pairwise_cons.mp hsorted).1 q (by simp)
    have hp3 := three_le_of_prime_lt hp hq hpq (hndvd p (by simp) q (by simp))
    have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
    have hq5 : 5 ≤ q := by omega
    have h₁ : 2 * p ≤ 3 * (p - 1) := by omega
    have h₂ : 4 * q ≤ 5 * (q - 1) := by omega
    have h : 8 * (p * q) ≤ 15 * ((p - 1) * (q - 1)) := by
      convert Nat.mul_le_mul h₁ h₂ using 1 <;> ring
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hpqpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    omega
  · have hp := hprime p (by simp)
    have hq := hprime q (by simp)
    have hr := hprime r (by simp)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    have h := triple_bound hp hq hr (hhead q (by simp)) ((List.pairwise_cons.mp htail).1 r (by simp))
      (hndvd p (by simp) q (by simp)) (hndvd p (by simp) r (by simp))
      (hndvd q (by simp) r (by simp))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hpos : 0 < p * (q * r) := Nat.mul_pos hp.pos (Nat.mul_pos hq.pos hr.pos)
    omega
  · simp only [List.length_cons] at hlen
    omega

end CarmichaelSmallSupport

namespace CarmichaelFourFactors

private theorem scaled_sub_one_le {a p : ℕ} (h : a ≤ p) :
    (a - 1) * p ≤ a * (p - 1) := by
  rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one, Nat.mul_comm a p]
  omega

private theorem four_bound_of_le {a b c d p q r s : ℕ}
    (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ r) (hd : d ≤ s)
    (hpos : 0 < a * b * c * d)
    (hbase : a * b * c * d ≤ 2 * ((a - 1) * (b - 1) * ((c - 1) * (d - 1)))) :
    p * q * r * s - 1 < 2 * ((p - 1) * (q - 1) * ((r - 1) * (s - 1))) := by
  have hscaled :
      ((a - 1) * (b - 1) * ((c - 1) * (d - 1))) * (p * q * r * s) ≤
        (a * b * c * d) * ((p - 1) * (q - 1) * ((r - 1) * (s - 1))) := by
    convert Nat.mul_le_mul
      (Nat.mul_le_mul (scaled_sub_one_le ha) (scaled_sub_one_le hb))
      (Nat.mul_le_mul (scaled_sub_one_le hc) (scaled_sub_one_le hd)) using 1 <;> ring
  have hprod : p * q * r * s ≤ 2 * ((p - 1) * (q - 1) * ((r - 1) * (s - 1))) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      (a * b * c * d) * (p * q * r * s)
        ≤ (2 * ((a - 1) * (b - 1) * ((c - 1) * (d - 1)))) * (p * q * r * s) :=
          Nat.mul_le_mul_right _ hbase
      _ = 2 * (((a - 1) * (b - 1) * ((c - 1) * (d - 1))) * (p * q * r * s)) := by ring
      _ ≤ 2 * ((a * b * c * d) * ((p - 1) * (q - 1) * ((r - 1) * (s - 1)))) :=
          Nat.mul_le_mul_left _ hscaled
      _ = (a * b * c * d) * (2 * ((p - 1) * (q - 1) * ((r - 1) * (s - 1)))) := by ring
  have hprodpos := lt_of_lt_of_le hpos
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd)
  omega

private theorem possible_third_prime {r : ℕ} (hr : r.Prime) (hr5 : 5 < r) (hr31 : r < 31)
    (h3 : ¬ 3 ∣ r - 1) (h5 : ¬ 5 ∣ r - 1) : r = 17 ∨ r = 23 ∨ r = 29 := by
  have h : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
    interval_cases r <;> (try norm_num at hr) <;> decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h3 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact (h3 (by decide)).elim
  · decide
  · exact (h3 (by decide)).elim
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem finite_cofactor_check {r : ℕ} (hr : r = 17 ∨ r = 23 ∨ r = 29) :
    ∀ s : Fin 257, r < s.val → s.val - 1 ∣ 15 * r - 1 →
      (r - 16) * (s.val - 1) ≤ 15 * r - 1 → ¬ s.val.Prime := by
  rcases hr with rfl | rfl | rfl <;> decide

private theorem ordered_four_bound {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hpq_dvd : ¬ p ∣ q - 1) (hpr_dvd : ¬ p ∣ r - 1) (hqr_dvd : ¬ q ∣ r - 1)
    (hs_dvd : s - 1 ∣ p * q * r * s - 1) :
    p * q * r * s - 1 < 2 * ((p - 1) * (q - 1) * ((r - 1) * (s - 1))) := by
  by_cases hp5 : 5 ≤ p
  -- The comparison only needs ordered integers above the smallest prime.
  · exact four_bound_of_le (a := 5) (b := 6) (c := 7) (d := 8)
      hp5 (by omega) (by omega) (by omega) (by decide) (by decide)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpq_dvd (hq.even_sub_one (by omega)).two_dvd
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have hqodd := hq.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
  have hp3 : p = 3 := by have := hp.two_le; omega
  subst p
  by_cases hq6 : 6 ≤ q
  · have hq7 : q ≠ 7 := by rintro rfl; exact hpq_dvd (by decide)
    have hq9 : q ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hq
    have hq11 : 11 ≤ q := by omega
    exact four_bound_of_le (a := 3) (b := 11) (c := 12) (d := 13)
      le_rfl hq11 (by omega) (by omega) (by decide) (by decide)
  have hq5 : q = 5 := by omega
  subst q
  by_cases hr31 : 31 ≤ r
  · exact four_bound_of_le (a := 3) (b := 5) (c := 31) (d := 32)
      le_rfl le_rfl hr31 (by omega) (by decide) (by decide)
  have hthird := possible_third_prime hr hqr (by omega) hpr_dvd hqr_dvd
  change 15 * r * s - 1 < 2 * (8 * ((r - 1) * (s - 1)))
  rw [← Nat.mul_assoc]
  change 15 * r * s - 1 < 16 * ((r - 1) * (s - 1))
  by_contra! hbad
  have hsplit : 15 * r * s - 1 = 15 * r * (s - 1) + (15 * r - 1) := by
    rw [Nat.mul_sub_one]
    have hle := Nat.le_mul_of_pos_right (15 * r) hs.pos
    omega
  have hdiv : s - 1 ∣ 15 * r - 1 := by
    change s - 1 ∣ 15 * r * s - 1 at hs_dvd
    rw [hsplit] at hs_dvd
    exact (Nat.dvd_add_right (Nat.dvd_mul_left _ _)).mp hs_dvd
  have hcut : (r - 16) * (s - 1) ≤ 15 * r - 1 := by
    have hcoeff : 16 * (r - 1) = 15 * r + (r - 16) := by omega
    rw [← Nat.mul_assoc, hcoeff, Nat.add_mul, hsplit] at hbad
    omega
  have hs257 : s < 257 := by
    rcases hthird with rfl | rfl | rfl <;> norm_num at hcut <;> omega
  exact finite_cofactor_check hthird ⟨s, hs257⟩ hrs hdiv hcut hs

/-- The four-factor bound from coprimality with the totient and Korselt divisibility. -/
theorem sub_one_lt_two_mul_totient_of_coprime_of_korselt {k : ℕ} (hsf : Squarefree k)
    (hcard : k.primeFactors.card = 4) (hcop : k.Coprime k.totient)
    (hkorselt : ∀ p ∈ k.primeFactors, p - 1 ∣ k - 1) : k - 1 < 2 * k.totient := by
  have hnodup := hsf.nodup_primeFactorsList
  have hlen : k.primeFactorsList.length = 4 := by
    rwa [← List.toFinset_card_of_nodup hnodup, Nat.toFinset_factors]
  obtain ⟨p, q, r, s, hlist⟩ := List.length_eq_four.mp hlen
  have hmem {a : ℕ} (ha : a ∈ [p, q, r, s]) : a ∈ k.primeFactorsList := hlist.symm ▸ ha
  have hprime {a : ℕ} (ha : a ∈ [p, q, r, s]) : a.Prime :=
    Nat.prime_of_mem_primeFactorsList (hmem ha)
  have hndvd {a b : ℕ} (ha : a ∈ [p, q, r, s]) (hb : b ∈ [p, q, r, s]) :
      ¬ a ∣ b - 1 := by
    intro hab
    have hbtot := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactorsList (hmem hb))
    rw [Nat.totient_prime (hprime hb)] at hbtot
    exact (hprime ha).ne_one (Nat.eq_one_of_dvd_coprimes hcop
      (Nat.dvd_of_mem_primeFactorsList (hmem ha)) (hab.trans hbtot))
  have hsorted : k.primeFactorsList.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨(Nat.primeFactorsList_sorted k).pairwise,
      List.nodup_iff_pairwise_ne.mp hnodup⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
  rw [hlist] at hsorted
  obtain ⟨hp_order, hqrs⟩ := List.pairwise_cons.mp hsorted
  obtain ⟨hq_order, hrs⟩ := List.pairwise_cons.mp hqrs
  obtain ⟨hr_order, _⟩ := List.pairwise_cons.mp hrs
  have hk : k = p * q * r * s := by
    simpa [hlist, mul_assoc] using (Nat.prod_primeFactorsList hsf.ne_zero).symm
  have hphi : k.totient = (p - 1) * (q - 1) * ((r - 1) * (s - 1)) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
      Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero), one_mul,
      ← Nat.toFinset_factors, List.prod_toFinset _ hnodup, hlist]
    simp [mul_assoc]
  have hs_dvd := hkorselt s
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (hmem (by simp)))
  rw [hk] at hs_dvd
  rw [hphi, hk]
  exact ordered_four_bound (hprime (by simp)) (hprime (by simp)) (hprime (by simp))
    (hprime (by simp)) (hp_order q (by simp)) (hq_order r (by simp))
    (hr_order s (by simp)) (hndvd (by simp) (by simp)) (hndvd (by simp) (by simp))
    (hndvd (by simp) (by simp)) hs_dvd

/-- The Carmichael remainder equation implies the totient bound for squarefree numbers
with exactly four prime factors. -/
theorem sub_one_lt_two_mul_totient {k : ℕ} (hsf : Squarefree k)
    (hcard : k.primeFactors.card = 4)
    (hrem : (k - 1) % k.totient = ArithmeticFunction.carmichael k) :
    k - 1 < 2 * k.totient := by
  apply sub_one_lt_two_mul_totient_of_coprime_of_korselt hsf hcard
    (CarmichaelCofactor.coprime_totient (Nat.pos_of_ne_zero hsf.ne_zero) hrem)
  intro p hp
  rw [← CarmichaelCofactor.carmichael_prime (Nat.prime_of_mem_primeFactors hp)]
  exact (ArithmeticFunction.carmichael_dvd (Nat.dvd_of_mem_primeFactors hp)).trans
    (CarmichaelCofactor.exponent_dvd_pred hrem)

end CarmichaelFourFactors

namespace CarmichaelRatioGap

private theorem scaled_pred_lt {a b f g t lam : ℕ}
    (hf : 0 < f) (hg : 0 < g) (hgb : g < b) (ht : 2 ≤ t)
    (hlam : 0 < lam) (hdvd : lam ∣ f * g)
    (heq : a * b - 1 = t * (f * g) + lam) (hne : a ≠ t * f) :
    (a * f + 1) * g < f * (a * b - 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : a * f + 1 ≤ t * f * f :=
      Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right hlt hf)
    calc
      (a * f + 1) * g ≤ (t * f * f) * g := Nat.mul_le_mul_right g hstep
      _ = f * (t * (f * g)) := by ring
      _ < f * (a * b - 1) := by
        rw [heq]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right hlam) hf
  · have htf : 0 < t * f := Nat.mul_pos (by omega) hf
    have hprefix : a * g < a * b - 1 := by
      have h := Nat.mul_le_mul_left a (show g + 1 ≤ b by omega)
      rw [Nat.mul_add, mul_one] at h
      omega
    obtain ⟨d, hd⟩ := hdvd
    have hdpos : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ Nat.mul_pos hf hg)
    have hscaled : d * (a * b - 1) = (d * t + 1) * (f * g) := by
      rw [heq, Nat.mul_add, Nat.add_mul, one_mul]
      calc
        d * (t * (f * g)) + d * lam = d * t * (f * g) + lam * d := by ring
        _ = d * t * (f * g) + f * g := by rw [← hd]
    have hgap : d * a < (d * t + 1) * f := by
      apply Nat.lt_of_mul_lt_mul_right (a := g)
      calc
        d * a * g = d * (a * g) := by rw [mul_assoc]
        _ < d * (a * b - 1) := Nat.mul_lt_mul_of_pos_left hprefix hdpos
        _ = (d * t + 1) * f * g := by rw [hscaled, mul_assoc]
    have hdlt : d < f := by
      have hstep : d * (t * f + 1) ≤ d * a :=
        Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_add, mul_one] at hstep
      have hgap' := hgap
      rw [Nat.add_mul, one_mul, mul_assoc] at hgap'
      omega
    have hstep : (d * a + 1) * g ≤ d * (a * b - 1) := by
      rw [hscaled, ← mul_assoc]
      exact Nat.mul_le_mul_right g (Nat.succ_le_of_lt hgap)
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc
      d * ((a * f + 1) * g) = (d * a * f + d) * g := by ring
      _ < (d * a * f + f) * g :=
        Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hdlt _) hg
      _ = f * ((d * a + 1) * g) := by ring
      _ ≤ f * (d * (a * b - 1)) := Nat.mul_le_mul_left f hstep
      _ = d * (f * (a * b - 1)) := by rw [mul_left_comm]

theorem gap (a f b g t lam : ℕ) (_ha : 0 < a) (hf : 0 < f) (hgb : g < b) (hg : 0 < g)
    (ht : 2 ≤ t) (hl : 0 < lam) (hd : lam ∣ f * g) (he : a * b = t * (f * g) + lam + 1)
    (hne : a ≠ t * f) : g ≤ a * f * (b - g) := by
  have h := scaled_pred_lt hf hg hgb ht hl hd (show a*b-1=t*(f*g)+lam by omega) hne
  have hbound := h.le.trans (Nat.mul_le_mul_left f (Nat.sub_le (a*b) 1))
  have hs := congrArg (fun z : ℕ => (a*f)*z) (Nat.sub_add_cancel hgb.le)
  nlinarith only [hbound,hs]

end CarmichaelRatioGap

namespace CarmichaelSupportBound


private lemma survivors_le (ps : List ℕ) : (ps.map (· - 1)).prod ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih => exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- Union bound for the residues removed by the prime divisors in the tail. -/
private lemma sieve_bound (p : ℕ) (hp : 1 ≤ p) (ps : List ℕ) (hl : ∀ q ∈ ps, p ≤ q) :
    p * ps.prod ≤ p * (ps.map (· - 1)).prod + ps.length * ps.prod := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    have hpq := hl q (by simp)
    have hq : 1 ≤ q := le_trans hp hpq
    have hq' : q - 1 + 1 = q := by omega
    specialize ih (fun x hx => hl x (by simp [hx]))
    have cross := Nat.mul_le_mul hpq (survivors_le qs)
    change p * (q * qs.prod) ≤ p * ((q - 1) * (qs.map (· - 1)).prod) + (qs.length + 1) * (q * qs.prod)
    calc
      _ ≤ q * (p * (qs.map (· - 1)).prod + qs.length * qs.prod) := by
        simpa only [Nat.mul_left_comm] using (Nat.mul_le_mul_left q ih)
      _ = p * ((q - 1) * (qs.map (· - 1)).prod) + qs.length * (q * qs.prod) + p * (qs.map (· - 1)).prod := by
        nlinarith only [congrArg (fun u : ℕ => u * (p * (qs.map (· - 1)).prod)) hq']
      _ ≤ _ := by linarith

/-- Upper bound for the next prime from the lower bound on the change of the totient ratio. -/
theorem next_factor_bound {a f p : ℕ} {ps : List ℕ} (hp : 1 ≤ p)
    (hl : ∀ q ∈ ps, p ≤ q) (hstrict : (ps.map (· - 1)).prod < ps.prod)
    (hgap : (ps.map (· - 1)).prod ≤ a * f * (ps.prod - (ps.map (· - 1)).prod)) :
    p ≤ ps.length * (a * f + 1) := by
  let d := ps.prod - (ps.map (· - 1)).prod
  have hd : 0 < d := Nat.sub_pos_of_lt hstrict
  have hb : ps.prod = (ps.map (· - 1)).prod + d := by dsimp [d]; omega
  have h := sieve_bound p hp ps hl
  rw [hb, Nat.mul_add, Nat.add_le_add_iff_left] at h
  apply Nat.le_of_mul_le_mul_right (c := d) _ hd
  calc
    p * d ≤ ps.length * ((ps.map (· - 1)).prod + d) := h
    _ ≤ ps.length * ((a * f) * d + d) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hgap _)
    _ = _ := by ring


private lemma survivors_pos (ps : List ℕ) (h : ∀ q ∈ ps, 2 ≤ q) : 0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    exact Nat.mul_pos (Nat.sub_pos_of_lt (h p (by simp))) (ih fun q hq => h q (by simp [hq]))

private lemma grow {a f p r k i : ℕ} (hk : r ≤ k) (ha : 0 < a) (hf : f ≤ a)
    (h : p ≤ r * (a * f + 1)) (hle : a ≤ (2 * k + 1) ^ (4 ^ i)) :
    a * p ≤ (2 * k + 1) ^ (4 ^ (i + 1)) := by
  let C := 2 * k + 1
  have h1 : 1 ≤ a * a := Nat.mul_pos ha ha
  have h2 : a * f + 1 ≤ 2 * (a * a) := by have := Nat.mul_le_mul_left a hf; omega
  have h3 := Nat.mul_le_mul hk h2
  have h4 : a * p ≤ C * a ^ 3 := by
    calc
      _ ≤ a * (k * (2 * (a * a))) := Nat.mul_le_mul_left _ (h.trans h3)
      _ ≤ C * a ^ 3 := by dsimp [C]; nlinarith only
  calc
    a * p ≤ C * a ^ 3 := h4
    _ ≤ C * (C ^ (4 ^ i)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = C ^ (4 ^ i * 3 + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by dsimp [C]; omega)
      rw [pow_succ]
      have hpos : 0 < 4 ^ i := by positivity
      omega

private lemma walk
    (gap : ∀ a f b g t lam : ℕ, 0 < a → 0 < f → g < b → 0 < g →
      2 ≤ t → 0 < lam → lam ∣ f * g → a * b = t * (f * g) + lam + 1 →
      a ≠ t * f → g ≤ a * f * (b - g))
    (ps : List ℕ) (k i a f t lam : ℕ) (hs : ps.Pairwise (· ≤ ·))
    (hp : ∀ p ∈ ps, 3 ≤ p ∧ Odd p) (hk : ps.length ≤ k)
    (ha : Odd a) (hfa : f ≤ a) (hf : 0 < f) (hpar : Even f ∨ a = 1 ∧ f = 1)
    (ht : 2 ≤ t) (hl : 0 < lam) (hd : lam ∣ f * (ps.map (· - 1)).prod)
    (he : a * ps.prod = t * (f * (ps.map (· - 1)).prod) + lam + 1)
    (hab : a ≤ (2 * k + 1) ^ (4 ^ i)) :
    a * ps.prod ≤ (2 * k + 1) ^ (4 ^ (i + ps.length)) := by
  induction ps generalizing i a f with
  | nil => simpa using hab
  | cons p ps ih =>
    obtain ⟨hp3, hpo⟩ := hp p (by simp)
    have hp' : ∀ q ∈ ps, 3 ≤ q ∧ Odd q := fun q hq => hp q (by simp [hq])
    have hsp := survivors_pos ps (fun q hq => by have := (hp' q hq).1; omega)
    have hstrict : ((p :: ps).map (· - 1)).prod < (p :: ps).prod := by
      exact (Nat.mul_lt_mul_of_pos_right (by omega : p - 1 < p) hsp).trans_le
        (Nat.mul_le_mul_left p (survivors_le ps))
    have hspos : 0 < ((p :: ps).map (· - 1)).prod := Nat.mul_pos (by omega : 0 < p - 1) hsp
    have hne : a ≠ t * f := by
      rcases hpar with h | ⟨rfl,rfl⟩
      · obtain ⟨u, hu⟩ := h.mul_left t
        obtain ⟨v, hv⟩ := ha
        omega
      · simp; omega
    have hapos : 0 < a := lt_of_lt_of_le hf hfa
    have hg := gap a f _ _ t lam hapos hf hstrict hspos ht hl hd he hne
    obtain ⟨hmin, hsorted⟩ := List.pairwise_cons.mp hs
    have hsize := next_factor_bound (by omega : 1 ≤ p)
      (ps := p :: ps) (fun q hq => by rcases List.mem_cons.mp hq with rfl|hq; exact le_rfl; exact hmin q hq) hstrict hg
    have hnew := grow hk hapos hfa hsize hab
    have hpred : Even (p - 1) := by obtain ⟨d, hd⟩ := hpo; exact ⟨d, by omega⟩
    have hnew' := ih (i+1) (a*p) (f*(p-1)) hsorted hp' (by simpa using (Nat.le_of_succ_le hk))
      (ha.mul hpo) (Nat.mul_le_mul hfa (Nat.sub_le ..)) (Nat.mul_pos hf (by omega))
      (Or.inl (hpred.mul_left _)) (by simpa only [List.map_cons, List.prod_cons, mul_assoc] using hd)
      (by simpa only [List.map_cons, List.prod_cons, mul_assoc] using he) hnew
    simpa only [List.prod_cons, List.length_cons, Nat.succ_eq_add_one, mul_assoc, Nat.add_right_comm i 1, Nat.add_assoc] using hnew'

theorem list_bound_of_gap
    (gap : ∀ a f b g t lam : ℕ, 0 < a → 0 < f → g < b → 0 < g →
      2 ≤ t → 0 < lam → lam ∣ f * g → a * b = t * (f * g) + lam + 1 →
      a ≠ t * f → g ≤ a * f * (b - g))
    (ps : List ℕ) (t lam : ℕ) (hs : ps.Pairwise (· ≤ ·))
    (hp : ∀ p ∈ ps, 3 ≤ p ∧ Odd p) (ht : 2 ≤ t) (hl : 0 < lam)
    (hd : lam ∣ (ps.map (· - 1)).prod)
    (he : ps.prod = t * (ps.map (· - 1)).prod + lam + 1) :
    ps.prod ≤ (2 * ps.length + 1) ^ (4 ^ ps.length) := by
  simpa using walk gap ps ps.length 0 1 1 t lam hs hp le_rfl (by decide) le_rfl (by decide)
    (Or.inr ⟨rfl,rfl⟩) ht hl (by simpa using hd) (by simpa using he) (by simp)

end CarmichaelSupportBound

namespace CarmichaelCounterexampleBound

/-- Apply the abstract list bound to a squarefree solution whose quotient is at least two. -/
theorem counterexample_bound
    (hB : ∀ (ps : List ℕ) (t lam : ℕ), ps.Pairwise (· ≤ ·) →
      (∀ p ∈ ps, 3 ≤ p ∧ Odd p) → 2 ≤ t → 0 < lam →
      lam ∣ (ps.map (· - 1)).prod →
      ps.prod = t * (ps.map (· - 1)).prod + lam + 1 →
      ps.prod ≤ (2 * ps.length + 1) ^ (4 ^ ps.length))
    {n : ℕ} (hsf : Squarefree n)
    (hrem : (n - 1) % n.totient = ArithmeticFunction.carmichael n)
    (hquot : 2 * n.totient ≤ n - 1) :
    5 ≤ n.primeFactors.card ∧
      n ≤ (2 * n.primeFactors.card + 1) ^ (4 ^ n.primeFactors.card) := by
  have hnpos := Nat.pos_of_ne_zero hsf.ne_zero
  have htotpos := Nat.totient_pos.mpr hnpos
  have hcop := CarmichaelCofactor.coprime_totient hnpos hrem
  have hcard : 5 ≤ n.primeFactors.card := by
    by_contra! hsmall
    apply (not_lt_of_ge hquot)
    by_cases hfour : n.primeFactors.card = 4
    · exact CarmichaelFourFactors.sub_one_lt_two_mul_totient hsf hfour hrem
    · exact CarmichaelSmallSupport.sub_one_lt_two_mul_totient_of_gcd_eq_one hsf (by omega)
        (Nat.coprime_iff_gcd_eq_one.mp hcop)
  have hn2 : 2 < n := by omega
  have hn_odd : ¬ 2 ∣ n := by
    intro htwo
    exact (by decide : (2 : ℕ) ≠ 1)
      (Nat.eq_one_of_dvd_coprimes hcop htwo (Nat.totient_even hn2).two_dvd)
  have hodd : ∀ p ∈ n.primeFactorsList, 3 ≤ p ∧ Odd p := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hn_odd (Nat.dvd_of_mem_primeFactorsList hp)
    have hpodd := hpprime.odd_of_ne_two hp2
    exact ⟨hpprime.odd_iff.mp hpodd, hpodd⟩

  have hnodup := hsf.nodup_primeFactorsList
  have hlen : n.primeFactorsList.length = n.primeFactors.card := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hnodup]
  have hprod := Nat.prod_primeFactorsList hsf.ne_zero
  have hphi : n.totient = (n.primeFactorsList.map (· - 1)).prod := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
      Nat.div_self hnpos, one_mul, ← Nat.toFinset_factors, List.prod_toFinset _ hnodup]

  let t := (n - 1) / n.totient
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le htotpos).mpr hquot
  have hlam_dvd := ArithmeticFunction.carmichael_dvd_totient n
  have hlam_pos : 0 < ArithmeticFunction.carmichael n :=
    Nat.pos_of_dvd_of_pos hlam_dvd htotpos
  have heq : n.primeFactorsList.prod =
      t * (n.primeFactorsList.map (· - 1)).prod + ArithmeticFunction.carmichael n + 1 := by
    have hdiv := Nat.div_add_mod (n - 1) n.totient
    rw [hrem, Nat.mul_comm] at hdiv
    change t * n.totient + ArithmeticFunction.carmichael n = n - 1 at hdiv
    rw [hprod, ← hphi]
    omega
  refine ⟨hcard, ?_⟩
  simpa only [hprod, hlen] using hB n.primeFactorsList t (ArithmeticFunction.carmichael n)
    (Nat.primeFactorsList_sorted n).pairwise hodd ht hlam_pos (hphi ▸ hlam_dvd) heq

end CarmichaelCounterexampleBound

/-- Split off the greatest prime factor of a squarefree number. -/
theorem split_largest_prime {n : ℕ} (hsf : Squarefree n) (hk : 5 ≤ n.primeFactors.card) :
    ∃ m p : ℕ, n = m * p ∧ 1 < m ∧ p.Prime ∧ Squarefree m ∧ m.Coprime p ∧
      n.primeFactors.card = m.primeFactors.card + 1 ∧
      (∀ q ∈ m.primeFactors, q < p) := by
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ hne
  let m := ∏ q ∈ n.primeFactors.erase p, q
  have hmul : n = m * p := by
    calc
      n = ∏ q ∈ n.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsf).symm
      _ = m * p := (Finset.prod_erase_mul _ (fun q => q) hp).symm
  have hm_factors : m.primeFactors = n.primeFactors.erase p :=
    Nat.primeFactors_prod (fun _ hq => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
  have hcard : n.primeFactors.card = m.primeFactors.card + 1 := by
    rw [hm_factors, Finset.card_erase_add_one hp]
  have hm : 1 < m := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega))
  have hsf_mul : Squarefree (m * p) := hmul ▸ hsf
  obtain ⟨hcop, hmsf, _⟩ := Nat.squarefree_mul_iff.mp hsf_mul
  refine ⟨m, p, hmul, hm, Nat.prime_of_mem_primeFactors hp, hmsf, hcop, hcard, ?_⟩
  intro q hq
  obtain ⟨hne_q, hq_mem⟩ := Finset.mem_erase.mp (hm_factors ▸ hq)
  exact lt_of_le_of_ne (Finset.le_max' _ q hq_mem) hne_q

namespace CarmichaelLastPrime

open ArithmeticFunction

private theorem gcd_pred_eq_of_dvd_mul_pred {k m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hk : k ∣ m * p - 1) : k.gcd (p - 1) = k.gcd (m - 1) := by
  have transfer {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
      (hab : d ∣ a * b - 1) (hdb : d ∣ b - 1) : d ∣ a - 1 := by
    have hsplit : a * b - 1 = a * (b - 1) + (a - 1) := by
      calc
        a * b - 1 = a * ((b - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hb]
        _ = a * (b - 1) + (a - 1) := by rw [Nat.mul_add, mul_one, Nat.add_sub_assoc ha]
    rw [hsplit] at hab
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdb a)).mp hab
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_left k (p - 1)
    exact Nat.dvd_gcd hd (transfer hm hp (hd.trans hk) (Nat.gcd_dvd_right _ _))
  · have hk' : k ∣ p * m - 1 := by simpa only [mul_comm p m] using hk
    have hd := Nat.gcd_dvd_left k (m - 1)
    exact Nat.dvd_gcd hd (transfer hp hm (hd.trans hk') (Nat.gcd_dvd_right _ _))

/-- The remainder condition determines a positive divisor quotient of the cofactor minus one. -/
theorem last_prime_obstruction {m p : ℕ} (hm : 1 < m) (hp : p.Prime) (hc : m.Coprime p)
    (hrem : (m * p - 1) % (m * p).totient = carmichael (m * p)) :
    ∃ d : ℕ, 0 < d ∧
      d + m = ((m * p - 1) / (m * p).totient) * m.totient +
        carmichael m / (carmichael m).gcd (m - 1) ∧
      (p - 1) * d = m - 1 := by
  have hmpos : 0 < m := by omega
  have hppred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hcpred : carmichael m ∣ m * p - 1 :=
    (carmichael_dvd (Nat.dvd_mul_right m p)).trans (CarmichaelCofactor.exponent_dvd_pred hrem)
  have hgcd := gcd_pred_eq_of_dvd_mul_pred hmpos hp.pos hcpred
  have hlcm : (carmichael m).lcm (p - 1) / (p - 1) =
      carmichael m / (carmichael m).gcd (m - 1) := by
    rw [Nat.lcm_eq_mul_div, mul_comm (carmichael m) (p - 1),
      Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel_left _ hppred, hgcd]
  have heq : m * p - 1 = ((m * p - 1) / (m * p).totient) * (m * p).totient +
      carmichael (m * p) := by
    simpa only [hrem] using (Nat.div_add_mod' (m * p - 1) (m * p).totient).symm
  obtain ⟨hdvd, hquot⟩ := (CarmichaelCofactor.cofactor_equation hmpos hp hc).mp heq
  refine ⟨(m - 1) / (p - 1), Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hm) hdvd) hppred,
    ?_, Nat.mul_div_cancel_left' hdvd⟩
  rw [← hlcm, add_comm]
  exact hquot

end CarmichaelLastPrime

theorem bounded_candidates {n : ℕ} (hsf : Squarefree n)
    (hrem : (n-1) % n.totient = ArithmeticFunction.carmichael n) (hbad : 2*n.totient ≤ n-1) :
    5 ≤ n.primeFactors.card ∧ n ≤ (2*n.primeFactors.card+1)^(4^n.primeFactors.card) :=
  CarmichaelCounterexampleBound.counterexample_bound
    (CarmichaelSupportBound.list_bound_of_gap CarmichaelRatioGap.gap) hsf hrem hbad

private theorem squarefree_exponent {m : ℕ} (hm : Squarefree m) :
    ArithmeticFunction.carmichael m = m.primeFactors.lcm (fun p => p - 1) := by
  let : NeZero m := ⟨hm.ne_zero⟩
  rw [ArithmeticFunction.carmichael_factorization]
  apply Finset.lcm_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hm hprime (Nat.dvd_of_mem_primeFactors hp), pow_one,
    CarmichaelCofactor.carmichael_prime hprime]

/-- Exclude the single last-prime candidate for quotient two. -/
def H1 : Prop :=
  ∀ m d : ℕ, 1 < m → Squarefree m → 4 ≤ m.primeFactors.card →
    m ≤ (2 * (m.primeFactors.card + 1) + 1) ^ (4 ^ (m.primeFactors.card + 1)) →
    let L := m.primeFactors.lcm (fun q => q - 1)
    0 < d → d ∣ m - 1 → d + m = 2 * m.totient + L / L.gcd (m - 1) →
    let p := (m - 1) / d + 1
    (∀ q ∈ m.primeFactors, q < p) → m.Coprime p → L ∣ m * p - 1 → ¬ p.Prime

/-- Exclude the single last-prime candidate for each higher quotient. -/
def H2 : Prop :=
  ∀ m d t : ℕ, 3 ≤ t → t ≤ 2 * m → 1 < m → Squarefree m → 4 ≤ m.primeFactors.card →
    m ≤ (2 * (m.primeFactors.card + 1) + 1) ^ (4 ^ (m.primeFactors.card + 1)) →
    let L := m.primeFactors.lcm (fun q => q - 1)
    0 < d → d ∣ m - 1 → d + m = t * m.totient + L / L.gcd (m - 1) →
    let p := (m - 1) / d + 1
    (∀ q ∈ m.primeFactors, q < p) → m.Coprime p → L ∣ m * p - 1 → ¬ p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a290281_R1.H1 := by
  intro h₂ h₃ n hn hsf hrem
  by_contra! hbad
  change (n - 1) % n.totient = Monoid.exponent (ZMod n)ˣ at hrem
  rw [← ArithmeticFunction.carmichael_eq_exponent hsf.ne_zero] at hrem
  obtain ⟨hfive, hbound⟩ := bounded_candidates hsf hrem hbad
  obtain ⟨m, p, rfl, hm, hp, hmsf, hc, hcard, hmax⟩ := split_largest_prime hsf hfive
  rw [hcard] at hfive hbound
  have hfour : 4 ≤ m.primeFactors.card := by omega
  have hmb := (Nat.le_mul_of_pos_right m hp.pos).trans hbound
  let t := (m*p-1)/(m*p).totient
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsf.ne_zero)
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le hpos).mpr hbad
  obtain ⟨d, hd, he, hprod⟩ := CarmichaelLastPrime.last_prime_obstruction hm hp hc hrem
  change d + m = t * m.totient + _ at he
  have hdvd : d ∣ m - 1 := ⟨p - 1, by rw [← hprod, mul_comm]⟩
  have hdt := Nat.le_of_dvd (Nat.sub_pos_of_lt hm) hdvd
  have htm : t ≤ 2 * m := by
    calc
      t ≤ t * m.totient := Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (by omega : 0 < m))
      _ ≤ t * m.totient + ArithmeticFunction.carmichael m / (ArithmeticFunction.carmichael m).gcd (m - 1) := Nat.le_add_right _ _
      _ = d + m := he.symm
      _ ≤ m + m := Nat.add_le_add_right (hdt.trans (Nat.sub_le _ _)) _
      _ = 2 * m := (two_mul m).symm
  have hrecover : (m - 1) / d + 1 = p := by
    rw [← hprod, Nat.mul_div_cancel _ hd, Nat.sub_add_cancel hp.pos]
  have hL := squarefree_exponent hmsf
  have hcdiv := (ArithmeticFunction.carmichael_dvd (Nat.dvd_mul_right m p)).trans
    (CarmichaelCofactor.exponent_dvd_pred hrem)
  rw [hL] at he hcdiv
  by_cases ht2 : t = 2
  · rw [ht2] at he
    have h := h₂ m d hm hmsf hfour hmb hd hdvd he
    dsimp only at h
    rw [hrecover] at h
    exact h hmax hc hcdiv hp
  · have h := h₃ m d t (by omega) htm hm hmsf hfour hmb hd hdvd he
    dsimp only at h
    rw [hrecover] at h
    exact h hmax hc hcdiv hp

end OMA.R_oeis_a290281_R1_H1_R1
