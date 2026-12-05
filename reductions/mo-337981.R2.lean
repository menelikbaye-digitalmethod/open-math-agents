import OMAStatements.S_mo_337981
import Mathlib

/-!
# Two infinite families in the divisor-variance problem

Scaling all divisors of a by b produces a subset of the divisors of ab.
The sum of squared deviations on that subset bounds the variance on the
whole set, giving strict growth along every proper multiple. Multiplicative
divisor moments also compare two numbers that differ by a single prime.
-/

namespace OMA.R_mo_337981_R2

open ArithmeticFunction OMA.S_mo_337981
open scoped BigOperators

theorem moment_pos (j n : ℕ) (hn : 0 < n) :
    0 < (sigma j n : ℚ) / (sigma 0 n : ℚ) := by
  apply div_pos <;> exact_mod_cast sigma_pos _ n (by omega)

theorem moment_mul (j : ℕ) {m n : ℕ} (hc : m.Coprime n) :
    (sigma j (m*n) : ℚ) / (sigma 0 (m*n) : ℚ) =
      ((sigma j m : ℚ) / (sigma 0 m : ℚ)) * ((sigma j n : ℚ) / (sigma 0 n : ℚ)) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
    isMultiplicative_sigma.map_mul_of_coprime hc, Nat.cast_mul, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem variance_formula (n : ℕ) (hn : 0 < n) :
    divisorVariance n = (sigma 2 n : ℚ) / (sigma 0 n : ℚ) -
      ((sigma 1 n : ℚ) / (sigma 0 n : ℚ))^2 := by
  let D := n.divisors
  let C : ℚ := D.card
  let A : ℚ := ∑ d ∈ D, (d : ℚ)
  let B : ℚ := ∑ d ∈ D, (d : ℚ)^2
  have hc : (sigma 0 n : ℚ) = C := by simp [sigma_zero_apply,C,D]
  have ha : (sigma 1 n : ℚ) = A := by simp [A, D, sigma_one_apply]
  have hb : (sigma 2 n : ℚ) = B := by simp [B, D, sigma_apply]
  have hC : C ≠ 0 := by
    have pos : 0 < (sigma 0 n : ℚ) := by exact_mod_cast sigma_pos 0 n (by omega)
    exact hc ▸ pos.ne'
  rw [hc,ha,hb]
  change (∑ d ∈ D, ((d : ℚ) - A/C)^2) / C = B/C - (A/C)^2
  simp_rw [sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  change (B - 2*A*(A/C) + C*(A/C)^2) / C = _
  field_simp [hC] <;> ring

theorem variance_nonneg (n : ℕ) : 0 ≤ divisorVariance n := by
  unfold divisorVariance
  positivity

theorem variance_pos {n : ℕ} (hn : 1 < n) : 0 < divisorVariance n := by
  let D := n.divisors
  let mean : ℚ := (∑ d ∈ D, (d : ℚ)) / D.card
  have h1 : 1 ∈ D := Nat.one_mem_divisors.mpr (by omega)
  have hnD : n ∈ D := Nat.mem_divisors_self n (by omega)
  have witness : ∃ d ∈ D, (d : ℚ) ≠ mean := by
    by_cases h : (1 : ℚ) = mean
    · refine ⟨n, hnD, ?_⟩
      rw [← h]
      exact_mod_cast (show n ≠ 1 by omega)
    · exact ⟨1, h1, by simpa using h⟩
  change 0 < (∑ d ∈ D, ((d : ℚ)-mean)^2) / (D.card : ℚ)
  apply div_pos
  · obtain ⟨d,hd,hm⟩ := witness
    exact Finset.sum_pos' (fun i _ => sq_nonneg ((i : ℚ)-mean))
      ⟨d,hd,sq_pos_of_ne_zero (sub_ne_zero.mpr hm)⟩
  · exact_mod_cast Finset.card_pos.mpr ⟨1,h1⟩

/-- The sum of squared distances from a fixed center in terms of raw moments. -/
theorem square_sum (D : Finset ℕ) (t : ℚ) :
    (∑ d ∈ D, ((d : ℚ)-t)^2) = (∑ d ∈ D, (d : ℚ)^2) -
      2*(∑ d ∈ D, (d : ℚ))*t + (D.card : ℚ)*t^2 := by
  simp_rw [sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The mean minimizes the sum of squared deviations. -/
theorem centered_minimum (D : Finset ℕ) (hD : D.Nonempty) (t : ℚ) :
    let μ := (∑ d ∈ D, (d : ℚ))/(D.card : ℚ)
    (∑ d ∈ D, ((d : ℚ)-μ)^2) ≤ ∑ d ∈ D, ((d : ℚ)-t)^2 := by
  intro μ
  have hC : (0 : ℚ) < D.card := by exact_mod_cast Finset.card_pos.mpr hD
  have mean : (D.card : ℚ)*μ = ∑ d ∈ D, (d : ℚ) := by
    dsimp only [μ]
    field_simp [hC.ne']
  rw [square_sum,square_sum,← mean]
  nlinarith only [mul_nonneg hC.le (sq_nonneg (t-μ))]

theorem mean_gt_one {n : ℕ} (hn : 1 < n) :
    1 < (∑ d ∈ n.divisors, (d : ℚ))/(n.divisors.card : ℚ) := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hC : (0 : ℚ) < n.divisors.card := by exact_mod_cast Finset.card_pos.mpr ⟨n,hmem⟩
  apply (lt_div_iff₀ hC).mpr
  have strict : (∑ _d ∈ n.divisors, (1 : ℚ)) < ∑ d ∈ n.divisors, (d : ℚ) := by
    apply Finset.sum_lt_sum
    · intro d hd
      exact_mod_cast (show 1 ≤ d from Nat.pos_of_mem_divisors hd)
    · exact ⟨n,hmem,by exact_mod_cast hn⟩
  simpa using strict

/-- A proper multiple has strictly larger variance after division by its index. -/
theorem variance_growth {a b : ℕ} (ha : 0 < a) (hb : 1 < b) :
    (b : ℚ)*divisorVariance a < divisorVariance (a*b) := by
  let A := a.divisors
  let D := (a*b).divisors
  let μ := (∑ d ∈ D, (d : ℚ))/(D.card : ℚ)
  let embed : ℕ ↪ ℕ := ⟨fun d => b*d,fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0<b) h⟩
  let scaled := A.map embed
  have hprod : 1 < a*b := hb.trans_le (Nat.le_mul_of_pos_left b ha)
  have hone : 1 ∈ D := Nat.one_mem_divisors.mpr (by omega)
  have hA : A.Nonempty := ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩
  have hAc : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hDc : (0 : ℚ) < D.card := by exact_mod_cast Finset.card_pos.mpr ⟨1,hone⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have sub : scaled ⊆ D := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    change b*i ∣ a*b
    rw [Nat.mul_comm a b]
    exact Nat.mul_dvd_mul_left b (Nat.mem_divisors.mp hi).1
  have missing : 1 ∉ scaled := by
    intro h
    obtain ⟨d,_,eq⟩ := Finset.mem_map.mp h
    change b*d = 1 at eq
    have hd : b ∣ 1 := ⟨d,eq.symm⟩
    exact (show b ≠ 1 by omega) (Nat.dvd_one.mp hd)
  have μgt : 1 < μ := mean_gt_one hprod
  let f : ℕ → ℚ := fun d => ((d : ℚ) - μ)^2
  have extra : 0 < f 1 := by simpa [f] using sq_pos_of_ne_zero (sub_ne_zero.mpr μgt.ne)
  have strict : scaled.sum f < D.sum f := calc
    scaled.sum f < f 1 + scaled.sum f := lt_add_of_pos_left _ extra
    _ = (insert 1 scaled).sum f := by rw [Finset.sum_insert missing]
    _ ≤ D.sum f := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hone
        · exact sub hd
      · exact fun d _ _ => sq_nonneg ((d : ℚ)-μ)
  have scale : scaled.sum f = (b : ℚ)^2 * ∑ d ∈ A, ((d : ℚ)-μ/(b : ℚ))^2 := by
    change (A.map embed).sum f = _
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change (((b*d : ℕ) : ℚ)-μ)^2 = _
    push_cast
    field_simp [hb'] <;> ring
  have hmin := centered_minimum A hA (μ/(b : ℚ))
  have scaledBound : (b : ℚ)^2 * ((A.card : ℚ)*divisorVariance a) ≤ scaled.sum f := by
    rw [scale]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (b : ℚ))
    have haSum : (A.card : ℚ)*divisorVariance a =
        ∑ d ∈ A, ((d : ℚ)-(∑ i ∈ A, (i : ℚ))/(A.card : ℚ))^2 := by
      let S := ∑ d ∈ A, ((d : ℚ)-(∑ i ∈ A, (i : ℚ))/(A.card : ℚ))^2
      change (A.card : ℚ)*(S/(A.card : ℚ)) = S
      rw [mul_comm,div_mul_cancel₀ _ hAc.ne']
    rw [haSum]
    exact hmin
  have output : D.sum f = (D.card : ℚ)*divisorVariance (a*b) := by
    change D.sum f = (D.card : ℚ)*(D.sum f/(D.card : ℚ))
    field_simp [hDc.ne']
  have cardBound : D.card ≤ b*A.card := by
    change (a*b).divisors.card ≤ b*a.divisors.card
    rw [Nat.divisors_mul]
    calc
      _ ≤ a.divisors.card*b.divisors.card := Finset.card_mul_le
      _ ≤ a.divisors.card*b := Nat.mul_le_mul_left _ (Nat.card_divisors_le_self b)
      _ = _ := Nat.mul_comm _ _
  have Cbound : (D.card : ℚ) ≤ (b : ℚ)*A.card := by exact_mod_cast cardBound
  have scaled_lt : (D.card : ℚ)*((b : ℚ)*divisorVariance a) <
      (D.card : ℚ)*divisorVariance (a*b) := calc
    (D.card : ℚ)*((b : ℚ)*divisorVariance a)
        ≤ ((b : ℚ)*A.card)*((b : ℚ)*divisorVariance a) :=
          mul_le_mul_of_nonneg_right Cbound (mul_nonneg (by positivity) (variance_nonneg a))
    _ = (b : ℚ)^2*((A.card : ℚ)*divisorVariance a) := by ring
    _ ≤ scaled.sum f := scaledBound
    _ < D.sum f := strict
    _ = _ := output
  by_contra! opposite
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left opposite hDc.le)) scaled_lt

theorem multiple_ratios_ne {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    (a : ℚ)/divisorVariance a ≠ ((a*b : ℕ) : ℚ)/divisorVariance (a*b) := by
  intro equality
  have hab : 1 < a*b := hb.trans_le (Nat.le_mul_of_pos_left b (by omega))
  have cross := (div_eq_div_iff (variance_pos ha).ne' (variance_pos hab).ne').mp equality
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have eq : divisorVariance (a*b) = (b : ℚ)*divisorVariance a := by
    apply mul_left_cancel₀ ha'
    simpa only [Nat.cast_mul, mul_assoc] using cross
  exact (variance_growth (by omega) hb).ne eq.symm

theorem prime_moment (j : ℕ) {p : ℕ} (hp : p.Prime) :
    (sigma j p : ℚ)/(sigma 0 p : ℚ) = (1+(p : ℚ)^j)/2 := by
  have sum (k : ℕ) : sigma k p = 1+p^k := by
    simpa [Finset.sum_range_succ] using (sigma_apply_prime_pow (i:=1) (k:=k) hp)
  rw [sum j,sum 0]
  push_cast <;> ring

theorem variance_prime (a : ℕ) (ha : 0 < a) {p : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    divisorVariance (a*p) =
      ((sigma 2 a : ℚ)/(sigma 0 a : ℚ))*((1+(p : ℚ)^2)/2) -
      (((sigma 1 a : ℚ)/(sigma 0 a : ℚ))*((1+(p : ℚ))/2))^2 := by
  rw [variance_formula (a*p) (Nat.mul_pos ha hp.pos), moment_mul 2 hc, moment_mul 1 hc,
    prime_moment 2 hp, prime_moment 1 hp, pow_one]

theorem prime_exchange {a p q : ℕ} (ha : 0 < a) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hc : a.Coprime p) (hd : a.Coprime q) :
    (p : ℚ)*divisorVariance (a*q) > (q : ℚ)*divisorVariance (a*p) := by
  let A : ℚ := (sigma 2 a : ℚ)/(sigma 0 a : ℚ)
  let B : ℚ := ((sigma 1 a : ℚ)/(sigma 0 a : ℚ))^2
  have hA : 0 < A := moment_pos 2 a ha
  have hV : 0 ≤ A-B := by
    change 0 ≤ (sigma 2 a : ℚ)/(sigma 0 a : ℚ) - ((sigma 1 a : ℚ)/(sigma 0 a : ℚ))^2
    rw [← variance_formula a ha]
    exact variance_nonneg a
  have hdiff : 0 < (q : ℚ)-p := sub_pos.mpr (by exact_mod_cast hpq)
  have hp1 : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hq1 : 1 < (q : ℚ) := by exact_mod_cast hq.one_lt
  have hprod : 0 < (p : ℚ)*q-1 := by nlinarith [mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)]
  have factor : (p : ℚ)*divisorVariance (a*q) - (q : ℚ)*divisorVariance (a*p) =
      (2*A-B)*((q : ℚ)-p)*((p : ℚ)*q-1)/4 := by
    rw [variance_prime a ha hq hd, variance_prime a ha hp hc]
    dsimp only [A,B]
    ring
  apply sub_pos.mp
  rw [factor]
  exact div_pos (mul_pos (mul_pos (by linarith : 0 < 2*A-B) hdiff) hprod) (by norm_num)

theorem exchanged_ratios_ne {a p q : ℕ} (ha : 0 < a) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hc : a.Coprime p) (hd : a.Coprime q) :
    ((a*p : ℕ) : ℚ)/divisorVariance (a*p) ≠ ((a*q : ℕ) : ℚ)/divisorVariance (a*q) := by
  have hp' := hp.one_lt
  have hq' := hq.one_lt
  have hap : 1 < a*p := hp'.trans_le (Nat.le_mul_of_pos_left p ha)
  have haq : 1 < a*q := hq'.trans_le (Nat.le_mul_of_pos_left q ha)
  intro eq
  have cross := (div_eq_div_iff (variance_pos hap).ne' (variance_pos haq).ne').mp eq
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have same : (p : ℚ)*divisorVariance (a*q) = (q : ℚ)*divisorVariance (a*p) := by
    apply mul_left_cancel₀ ha'
    simpa only [Nat.cast_mul, mul_assoc] using cross
  exact (prime_exchange ha hp hq hpq hc hd).ne same.symm

/-- Coprime pairs still to compare once pairs of primes are removed. -/
def H1 : Prop := ∀ m n : ℕ, 2 ≤ m → m < n → m.Coprime n → ¬ (m.Prime ∧ n.Prime) →
  (m : ℚ)/divisorVariance m ≠ (n : ℚ)/divisorVariance n

/-- Pairs with a common factor that are neither multiples nor single coprime prime replacements. -/
def H2 : Prop := ∀ m n : ℕ, 2 ≤ m → m < n → ¬ m ∣ n → ¬ m.Coprime n →
  (¬ ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ a.Coprime p ∧ a.Coprime q ∧
    m = a*p ∧ n = a*q) → (m : ℚ)/divisorVariance m ≠ (n : ℚ)/divisorVariance n

theorem main : H1 → H2 → type_of% @OMA.S_mo_337981.main := by
  intro coprimes shared
  have ordered (m n : ℕ) (hm : 2 ≤ m) (hlt : m < n) :
      (m : ℚ)/divisorVariance m ≠ (n : ℚ)/divisorVariance n := by
    by_cases hd : m ∣ n
    · obtain ⟨b,rfl⟩ := hd
      have hb : 2 ≤ b := by
        by_contra h
        have small : b = 0 ∨ b = 1 := by omega
        rcases small with rfl | rfl <;> simp_all
      exact multiple_ratios_ne hm hb
    · by_cases hc : m.Coprime n
      · by_cases primes : m.Prime ∧ n.Prime
        · simpa using exchanged_ratios_ne (a:=1) (by decide) primes.1 primes.2 hlt
            (by simp) (by simp)
        · exact coprimes m n hm hlt hc primes
      · by_cases exchange : ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
            a.Coprime p ∧ a.Coprime q ∧ m = a*p ∧ n = a*q
        · obtain ⟨a,p,q,hp,hq,hpq,hap,haq,rfl,rfl⟩ := exchange
          have ha : 0 < a := by
            by_contra hz
            have zero : a = 0 := by omega
            simp [zero] at hm
          exact exchanged_ratios_ne ha hp hq hpq hap haq
        · exact shared m n hm hlt hd hc exchange
  intro m n hm hn eq
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (ordered m n hm h eq)
  · exact h
  · exact False.elim (ordered n m hn h eq.symm)

end OMA.R_mo_337981_R2
