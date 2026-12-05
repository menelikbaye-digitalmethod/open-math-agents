import OMAStatements.S_oeis_a351458

/-!
# OEIS A351458: reduction by abundancy index

For a prime-power index the divisor-sum question reduces to divisibility of the exponent.
For an index with several prime factors, all divisor-sum factors away from those primes
cancel. The prime-index cases whose primorial prefixes divide the input are settled here.

Source: OEIS A351458, https://oeis.org/A351458. The entry discusses even triperfect
inputs not divisible by 3 and related five-perfect cases. The proof handles general
prime indices satisfying the prefix condition and also gives a prime-power criterion.
Credit: @YouXiangyu (Codex).
-/

namespace OMA.R_oeis_a351458_R1

open OMA.S_oeis_a351458

private theorem prefix_succ (k l : ℕ) :
    (∏ j ∈ Finset.range (l+1), Nat.nth Nat.Prime (k+j)) =
    Nat.nth Nat.Prime k * ∏ j ∈ Finset.range l, Nat.nth Nat.Prime ((k+1)+j) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [show k+(j+1)=(k+1)+j by omega]

private theorem sigma_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    sigma (m*n) = sigma m * sigma n := by
  simpa only [sigma, ← ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private theorem sigma_pos {n : ℕ} (hn : 0 < n) : 0 < sigma n := by
  simpa only [sigma, ← ArithmeticFunction.sigma_one_apply] using
    ((ArithmeticFunction.sigma_pos_iff (k := 1)).mpr hn)

private theorem sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma (p^(a+1)) = p*sigma (p^a)+1 := by
  simp only [sigma, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ' _ (a+1)]
  simp [pow_succ', Finset.mul_sum]

/-- Multiplying a positive input by a prime preserves divisibility of its divisor sum
precisely when the prime is new to the input. -/
theorem sigma_dvd_sigma_prime_mul_iff {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    sigma m ∣ sigma (p*m) ↔ ¬ p∣m := by
  by_cases hpm : p ∣ m
  · simp only [hpm, not_true_eq_false, iff_false]
    let a := m.factorization p
    let u := m / p^a
    have ha : 0 < a := Nat.Prime.factorization_pos_of_dvd hp hm.ne' hpm
    have hu : 0 < u := Nat.ordCompl_pos p hm.ne'
    have hcu : p.Coprime u := Nat.coprime_ordCompl hp hm.ne'
    have hd : m = p^a*u := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
    have hd' : p*m = p^(a+1)*u := by rw [hd, pow_succ']; ac_rfl
    have hsm : sigma m = sigma (p^a)*sigma u := by
      conv_lhs => rw [hd]
      exact sigma_mul_coprime (hcu.pow_left a)
    have hsm' : sigma (p*m) = sigma (p^(a+1))*sigma u := by
      rw [hd']
      exact sigma_mul_coprime (hcu.pow_left (a+1))
    rw [hsm, hsm', Nat.mul_dvd_mul_iff_right (sigma_pos hu), sigma_prime_pow_succ hp]
    intro hh
    have hone : sigma (p^a) ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr hh
    have hsmall := Nat.le_of_dvd (by decide : 0<1) hone
    obtain ⟨b, hb⟩ : ∃ b, a=b+1 := ⟨a-1, by omega⟩
    rw [hb, sigma_prime_pow_succ hp] at hsmall
    have hs := sigma_pos (Nat.pow_pos hp.pos (n:=b))
    have hpos := Nat.mul_pos hp.pos hs
    omega
  · simp only [hpm, not_false_eq_true, iff_true]
    rw [sigma_mul_coprime (hp.coprime_iff_not_dvd.mpr hpm)]
    exact dvd_mul_left _ _

/-- For a prime-power multiplier the right side is decided by one valuation. -/
theorem sigma_dvd_sigma_prime_power_mul_iff {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (b : ℕ) :
    sigma m ∣ sigma (p^b*m) ↔ m.factorization p + 1 ∣ b := by
  let a := m.factorization p
  let u := m / p^a
  have hu : 0 < u := Nat.ordCompl_pos p hm.ne'
  have hcu : p.Coprime u := Nat.coprime_ordCompl hp hm.ne'
  have hd : m = p^a*u := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have hd' : p^b*m = p^(a+b)*u := by rw [hd, pow_add]; ac_rfl
  have hsm : sigma m = sigma (p^a)*sigma u := by
    conv_lhs => rw [hd]
    exact sigma_mul_coprime (hcu.pow_left a)
  have hsm' : sigma (p^b*m) = sigma (p^(a+b))*sigma u := by
    rw [hd']
    exact sigma_mul_coprime (hcu.pow_left (a+b))
  rw [hsm, hsm', Nat.mul_dvd_mul_iff_right (sigma_pos hu)]
  have hpre : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← Nat.mul_dvd_mul_iff_right (a:=sigma (p^a)) (b:=sigma (p^(a+b))) hpre]
  simp only [sigma, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le (show 1 ≤ p by exact hp.pos)]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one]
  have powzero (r : ℕ) : p^r-1 = 0 ↔ r=0 := by
    constructor
    · intro h
      by_contra hn
      have hb := one_lt_pow₀ hp.one_lt hn
      omega
    · rintro rfl
      simp
  rw [powzero, show a+b+1 = a+1+b by omega, Nat.add_mod_left]
  exact Nat.dvd_iff_mod_eq_zero.symm

private theorem no_earlier_prime {p k n : ℕ} (hp : p.Prime) (hlt : p < Nat.nth Nat.Prime k) :
    ¬ p ∣ pexp k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [pexp]
    split
    · exact hp.not_dvd_one
    · rename_i hn
      intro hdiv
      rcases hp.dvd_mul.mp hdiv with h | h
      · have hsame := hp.dvd_of_dvd_pow h
        exact (Nat.not_le_of_gt hlt) ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k)).mp hsame).ge
      · have hlt' : p < Nat.nth Nat.Prime (k+1) :=
          hlt.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self k))
        exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Nat.prime_nth_prime k).one_lt) hlt' h

private theorem current_prime_dvd (k n : ℕ) :
    Nat.nth Nat.Prime k ∣ pexp k n ↔ ¬ Nat.nth Nat.Prime k ∣ n := by
  have hp := Nat.prime_nth_prime k
  rw [pexp]
  split
  · rename_i he
    simp [he, hp.not_dvd_one]
  · have hl : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k+1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self k)
    rw [hp.dvd_mul, or_iff_left (no_earlier_prime hp hl)]
    change Nat.nth Nat.Prime k ∣ Nat.nth Nat.Prime k^(n%Nat.nth Nat.Prime k) ↔ ¬Nat.nth Nat.Prime k∣n
    by_cases he : n%Nat.nth Nat.Prime k = 0
    · have hne : Nat.nth Nat.Prime k ≠ 1 := hp.ne_one
      simp [he, Nat.dvd_iff_mod_eq_zero, hne]
    · refine ⟨fun _ => fun h => he (Nat.dvd_iff_mod_eq_zero.mp h), fun _ => ?_⟩
      exact dvd_pow_self _ he

private theorem pexp_prime_mul (k m : ℕ) :
    pexp k (Nat.nth Nat.Prime k*m) = pexp (k+1) m := by
  by_cases hm : m = 0
  · subst m
    simp [pexp]
  · have hp := (Nat.prime_nth_prime k).pos
    have hn := Nat.mul_ne_zero hp.ne' hm
    rw [pexp]
    simp at hn hp ⊢
    simp [hn]

private theorem prime_dvd_under_prefix (k l m : ℕ) (hm : (∏ j ∈ Finset.range l, Nat.nth Nat.Prime (k+j)) ∣ m) :
    Nat.nth Nat.Prime (k+l) ∣ pexp k m ↔ ¬Nat.nth Nat.Prime (k+l) ∣ m := by
  induction l generalizing k m with
  | zero => simpa using current_prime_dvd k m
  | succ l ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [prefix_succ]
    let t := (∏ j ∈ Finset.range l, Nat.nth Nat.Prime ((k+1)+j)) * v
    have hv : (∏ j ∈ Finset.range l, Nat.nth Nat.Prime ((k+1)+j)) ∣ t := dvd_mul_right _ _
    have hr : k+(l+1) = (k+1)+l := by omega
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k+(l+1)) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hne : ¬ Nat.nth Nat.Prime (k+(l+1)) ∣ Nat.nth Nat.Prime k := by
      intro h
      exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (Nat.prime_nth_prime k).pos h)
    simp only [Nat.mul_assoc]
    rw [pexp_prime_mul]
    rw [(Nat.prime_nth_prime (k+(l+1))).dvd_mul, or_iff_right hne]
    rw [hr]
    exact ih (k+1) t hv

private theorem gcd_criterion {p m x : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : p∣x ↔ ¬p∣m) :
    (m * (p*m).gcd x = p*m * m.gcd x) ↔ ¬p∣m := by
  by_cases hd : p∣m
  · simp only [hd, not_true_eq_false, iff_false]
    intro hh
    have he : (p*m).gcd x = p * m.gcd x := by
      apply Nat.eq_of_mul_eq_mul_left hm
      convert hh using 1
      ac_rfl
    exact h.mp ((show p ∣ (p*m).gcd x by rw [he]; exact dvd_mul_right _ _).trans
      (Nat.gcd_dvd_right _ _)) hd
  · simp only [hd, not_false_eq_true, iff_true]
    obtain ⟨b, hb⟩ := h.mpr hd
    rw [hb, Nat.gcd_mul_left, (hp.coprime_iff_not_dvd.mpr hd).gcd_mul_left_cancel_right b]
    ac_rfl

/-- The catalogue equivalence holds at prime abundancy index provided every earlier
prime divides the input. -/
theorem prime_index_case (k m : ℕ) (hm : 0 < m)
    (hprefix : (∏ j ∈ Finset.range k, Nat.nth Nat.Prime (0+j)) ∣ m) (hindex : sigma m = Nat.nth Nat.Prime k*m) :
    IsTerm m ↔ sigma m ∣ sigma (sigma m) := by
  have hp := Nat.prime_nth_prime k
  have hd : Nat.nth Nat.Prime k ∣ A276086 m ↔ ¬Nat.nth Nat.Prime k ∣ m := by
    simpa [A276086] using prime_dvd_under_prefix 0 k m hprefix
  have right : sigma m ∣ sigma (sigma m) ↔ ¬ Nat.nth Nat.Prime k ∣ m := by
    conv_lhs => rhs; rw [hindex]
    exact sigma_dvd_sigma_prime_mul_iff hm hp
  rw [right]
  have hm' : 1 ≤ m := hm
  simpa [IsTerm, hm', hindex] using gcd_criterion hp hm hd

/-- At a prime-power abundancy index, when the underlying prime divides the input as well
as all earlier primes, the conjectured equivalence holds exactly for these exponents. -/
theorem prime_power_case_criterion (k m b : ℕ) (hm : 0 < m) (hb : b ≠ 0)
    (hprefix : (∏ j ∈ Finset.range k, Nat.nth Nat.Prime (0+j)) ∣ m) (hpm : Nat.nth Nat.Prime k ∣ m)
    (hindex : sigma m = (Nat.nth Nat.Prime k)^b*m) :
    (IsTerm m ↔ sigma m ∣ sigma (sigma m)) ↔ ¬ (m.factorization (Nat.nth Nat.Prime k) + 1 ∣ b) := by
  let p := Nat.nth Nat.Prime k
  have hp : p.Prime := Nat.prime_nth_prime k
  have hd : ¬ p ∣ A276086 m := by
    have hh : p ∣ A276086 m ↔ ¬ p ∣ m := by
      simpa [p, A276086] using prime_dvd_under_prefix 0 k m hprefix
    exact fun h => hh.mp h hpm
  have hnot : ¬ IsTerm m := by
    rintro ⟨_, he⟩
    have hmul : (sigma m).gcd (A276086 m) = p^b * m.gcd (A276086 m) := by
      apply Nat.eq_of_mul_eq_mul_left hm
      rw [he]
      rw [hindex]
      ac_rfl
    have hdiv : p ∣ (sigma m).gcd (A276086 m) := by
      rw [hmul]
      exact (dvd_pow_self _ hb).trans (dvd_mul_right _ _)
    exact hd (hdiv.trans (Nat.gcd_dvd_right _ _))
  have hright : sigma m ∣ sigma (sigma m) ↔ (m.factorization p + 1) ∣ b := by
    conv_lhs => rhs; rw [hindex]
    exact sigma_dvd_sigma_prime_power_mul_iff hm hp b
  simp only [hnot, false_iff, hright, p]


/-- Ratios of gcds test divisibility in the normalized second argument. -/
private theorem term_iff_normalized {m r : ℕ} (hm : 0 < m) (hr : sigma m = r*m) :
    IsTerm m ↔ r ∣ A276086 m / m.gcd (A276086 m) := by
  let x := A276086 m
  let g := m.gcd x
  let u := m/g
  let v := x/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hmu : u*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hxv : v*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have he : (r*m).gcd x = (r.gcd v)*g := by
    calc
      (r*m).gcd x = ((r*u)*g).gcd (v*g) := by rw [Nat.mul_assoc, hmu, hxv]
      _ = (r*u).gcd v * g := Nat.gcd_mul_right _ _ _
      _ = r.gcd v * g := by rw [hc.gcd_mul_right_cancel r]
  have hm' : 1 ≤ m := hm
  simp only [IsTerm, hm', true_and, hr]
  change m * (r*m).gcd x = r*m * g ↔ r ∣ v
  rw [he, show r*m*g = m*(r*g) by ac_rfl, Nat.mul_right_inj hm.ne', Nat.mul_left_inj hg.ne']
  exact Nat.gcd_eq_left_iff_dvd

private theorem sigma_prod_over {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    sigma n = (∏ p ∈ S, ∑ j ∈ Finset.range ((n : ℕ).factorization p+1), p^j) := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  simp only [mul_one]
  apply Finset.prod_subset hs
  intro p _hp hnp
  have hz : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hnp
  simp [hz]

private theorem sigmaProd_pos (S : Finset ℕ) (n : ℕ) : 0 < (∏ p ∈ S, ∑ j ∈ Finset.range ((n : ℕ).factorization p+1), p^j) := by
  apply Finset.prod_pos
  intro p _
  have ht : 0 ∈ Finset.range (n.factorization p+1) := by simp
  have h := Finset.single_le_sum (f := fun j : ℕ => p^j) (fun _ _ => Nat.zero_le _) ht
  simp only [pow_zero] at h
  omega

private theorem local_sigma_iff {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    sigma m ∣ sigma (r*m) ↔ (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range ((m : ℕ).factorization p+1), p^j) ∣ (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range ((r*m : ℕ).factorization p+1), p^j) := by
  let R := r.primeFactors
  let D := m.primeFactors \ R
  have hd : Disjoint R D := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hs : m.primeFactors ⊆ R ∪ D := by
    intro p hp
    by_cases h : p ∈ R
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  have hsr : (r*m).primeFactors ⊆ R ∪ D := by
    rw [Nat.primeFactors_mul hr.ne' hm.ne']
    exact Finset.union_subset Finset.subset_union_left hs
  have hu (n : ℕ) : (∏ p ∈ (R ∪ D), ∑ j ∈ Finset.range ((n : ℕ).factorization p+1), p^j) = (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range ((n : ℕ).factorization p+1), p^j) * (∏ p ∈ D, ∑ j ∈ Finset.range ((n : ℕ).factorization p+1), p^j) := by
    exact Finset.prod_union hd
  have hkeep : (∏ p ∈ D, ∑ j ∈ Finset.range ((r*m : ℕ).factorization p+1), p^j) = (∏ p ∈ D, ∑ j ∈ Finset.range ((m : ℕ).factorization p+1), p^j) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := (Finset.mem_sdiff.mp hp).2
    have hz : r.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp'
    simp [Nat.factorization_mul hr.ne' hm.ne', hz]
  rw [sigma_prod_over hm hs, sigma_prod_over (Nat.mul_pos hr hm) hsr, hu, hu, hkeep,
    Nat.mul_dvd_mul_iff_right (sigmaProd_pos D m)]

/-- Prime-power indices outside the proved prime-index family. When the input is divisible
by all primes through p, the remaining obstruction is a divisibility condition on b alone. -/
def H1 : Prop :=
  ∀ k m b : ℕ, 0 < m → 0 < b → sigma m = (Nat.nth Nat.Prime k)^b*m →
    (b ≠ 1 ∨ ¬(∏ j ∈ Finset.range k, Nat.nth Nat.Prime (0+j)) ∣ m) →
    if (∏ j ∈ Finset.range k, Nat.nth Nat.Prime (0+j)) ∣ m ∧ Nat.nth Nat.Prime k ∣ m then
      ¬ (m.factorization (Nat.nth Nat.Prime k) + 1 ∣ b)
    else
      ((Nat.nth Nat.Prime k)^b ∣ A276086 m / m.gcd (A276086 m) ↔ m.factorization (Nat.nth Nat.Prime k) + 1 ∣ b)

/-- Indices with at least two prime divisors. Only the primes dividing the multiplier
need to be used in either of the divisor-sum products. -/
def H2 : Prop :=
  ∀ m r : ℕ, 0 < m → 1 < r → (¬ ∃ k b : ℕ, 0 < b ∧ r = (Nat.nth Nat.Prime k)^b) →
    sigma m = r*m → (r ∣ A276086 m / m.gcd (A276086 m) ↔
      (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range ((m : ℕ).factorization p+1), p^j) ∣ (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range ((r*m : ℕ).factorization p+1), p^j))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351458.main := by
  intro h1 h2 m hm hd
  obtain ⟨r, he'⟩ := hd
  have he : sigma m = r*m := he'.trans (Nat.mul_comm _ _)
  have hr : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    have hpos := sigma_pos hm
    simp [hz] at he
    omega
  by_cases hunit : r = 1
  · subst r
    have hh : sigma m = m := by simpa using he
    simp [IsTerm, hm, hh]
  by_cases hpp : ∃ k b : ℕ, 0 < b ∧ r = (Nat.nth Nat.Prime k)^b
  · obtain ⟨k,b,hb,rfl⟩ := hpp
    by_cases hbase : b = 1 ∧ (∏ j ∈ Finset.range k, Nat.nth Nat.Prime (0+j)) ∣ m
    · obtain ⟨rfl, hprefix⟩ := hbase
      exact prime_index_case k m hm hprefix (by simpa using he)
    have hx : b ≠ 1 ∨ ¬(∏ j ∈ Finset.range k, Nat.nth Nat.Prime (0+j)) ∣ m := by tauto
    have hh := h1 k m b hm hb he hx
    by_cases hcommon : (∏ j ∈ Finset.range k, Nat.nth Nat.Prime (0+j)) ∣ m ∧ Nat.nth Nat.Prime k ∣ m
    · rw [if_pos hcommon] at hh
      exact (prime_power_case_criterion k m b hm hb.ne' hcommon.1 hcommon.2 he).mpr hh
    · rw [if_neg hcommon] at hh
      rw [term_iff_normalized hm he]
      conv_rhs => rhs; rw [he]
      exact hh.trans (sigma_dvd_sigma_prime_power_mul_iff hm (Nat.prime_nth_prime k) b).symm
  · have hh := h2 m r hm (by omega) hpp he
    rw [term_iff_normalized hm he]
    conv_rhs => rhs; rw [he]
    exact hh.trans (local_sigma_iff hm hr).symm

end OMA.R_oeis_a351458_R1
