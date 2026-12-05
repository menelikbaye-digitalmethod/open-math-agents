import OMAStatements.S_wp_agrawal_s_conjecture

-- Reduction wp-agrawal-s-conjecture.R1 of Agrawal's conjecture
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_agrawal_s_conjecture_R1

open Polynomial Finset

/-- Cyclotomic-norm Fermat and Wieferich obstruction: for any prime `p` coprime to `n > 1`,
the polynomial congruence `(X - 1)^n ≡ X^n - 1 (mod n, X^p - 1)` forces `n` to be a base-`p`
Fermat pseudoprime (`p^(n - 1) ≡ 1 [MOD n]`) and every prime `q` with `q^2 ∣ n` to be a
base-`p` Wieferich prime (`p^(q - 1) ≡ 1 [MOD q^2]`).
Known and provable directly by taking the norm from `(ZMod n)[X] / (Φ_p(X))` to `ZMod n`
(cf. Agrawal, Kayal, Saxena, Ann. of Math. 160 (2004), and Popovych's Wieferich obstructions). -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 < n → p.Prime → Nat.Coprime n p →
    ((X : (ZMod n)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ^ (n - 1) ≡ 1 [MOD n] ∧
      ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]

/-- Prime-power `n` sharp modulus bound: if `n = q^a` (`q` prime, `a ≥ 2`) and
`(X^d - 1) ∣ (X - 1)^n - (X^n - 1)` in `(ZMod n)[X]` with `gcd(q, d) = 1`, then `d < q`.
Known and provable via `q`-adic lifting modulo `q^2`:
`(X - 1)^(q^a) - (X^(q^a) - 1) ≡ (X^(q^(a-1)) - 1)^q - (X^(q^a) - 1) (mod q^2)`,
whose `k = 1` binomial term cannot cancel modulo `X^d - 1` when `d ≥ q`. -/
def H2 : Prop :=
  ∀ q a d : ℕ, q.Prime → 2 ≤ a → 0 < d → Nat.Coprime q d →
    ((X : (ZMod (q ^ a))[X]) ^ d - 1) ∣ (X - 1) ^ (q ^ a) - (X ^ (q ^ a) - 1) →
    d < q

/-- Prime-modulus core (`p ≥ 5` prime) with formal-derivative multiplicity `minFac n`,
sharp degree bounds, prime-power modulus bound, and base-`p` Fermat/Wieferich obstructions. -/
def H3 : Prop :=
  ∀ n p : ℕ, 1 < n → ¬ n.Prime → p.Prime → 5 ≤ p → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ∣ n ^ 2 - 1

/-- Prime-power lifting (`p^k → p^(k+1)` for `p^(k+1) ∤ 24`) given `p^k ∣ n^2 - 1`,
formal-derivative multiplicity `minFac n`, sharp degree bounds, prime-power modulus bound,
and base-`p` Fermat/Wieferich obstructions. -/
def H4 : Prop :=
  ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → Nat.Coprime n p →
    ((p = 2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k)) →
    p ^ k ∣ n ^ 2 - 1 →
    (p ^ (k + 1) + 1) * n.minFac ≤ n →
    (Odd n → (p ^ (k + 1) + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p ^ (k + 1) < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ (p ^ (k + 1)) - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ^ (k + 1) ∣ n ^ 2 - 1

lemma intermediate_coeff (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (((X - 1 : (ZMod n)[X]) ^ n - (X ^ n - 1)).coeff k) =
      (-1 : ZMod n) ^ (n - k) * (n.choose k : ZMod n) := by
  rw [show (X - 1 : (ZMod n)[X]) = X + C (-1) by simp [sub_eq_add_neg]]
  rw [coeff_sub, coeff_X_add_C_pow]
  simp [coeff_X_pow, coeff_one, Nat.ne_of_lt hkn, Nat.ne_of_gt hk]

lemma difference_ne_zero {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) :
    (X - 1 : (ZMod n)[X]) ^ n - (X ^ n - 1) ≠ 0 := by
  intro hz
  have hd : n ∣ (Icc 1 (n - 1)).gcd n.choose := by
    apply dvd_gcd_iff.mpr
    intro k hk
    obtain ⟨hk, hk'⟩ := mem_Icc.mp hk
    have h := congrArg (fun f : (ZMod n)[X] => f.coeff k) hz
    change ((X - 1 : (ZMod n)[X]) ^ n - (X ^ n - 1)).coeff k = 0 at h
    rw [intermediate_coeff n k (by omega) (by omega)] at h
    have hu : IsUnit ((-1 : ZMod n) ^ (n - k)) := (isUnit_one.neg).pow _
    exact (ZMod.natCast_eq_zero_iff _ _).mp (hu.mul_right_eq_zero.mp h)
  by_cases h : IsPrimePow n
  · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow h] at hd
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have he := le_antisymm (Nat.le_of_dvd hp.pos hd) (Nat.minFac_le (by omega))
    exact hc (he ▸ hp)
  · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow hn h, Nat.dvd_one] at hd
    omega

lemma choose_dvd {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hsmall : j < n.minFac) :
    n ∣ n.choose j := by
  have e := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hj] at e
  exact (Nat.coprime_of_lt_minFac hj.ne' hsmall).dvd_of_dvd_mul_right ⟨_, e.symm⟩

lemma degree_bound {n : ℕ} (hn : 1 < n) :
    ((X - 1 : (ZMod n)[X]) ^ n - (X ^ n - 1)).natDegree ≤ n - n.minFac := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hk0 : 0 < k := by omega
  by_cases hkn : k < n
  · rw [intermediate_coeff n k hk0 hkn]
    have hbin := choose_dvd (n := n) (j := n - k) (by omega) (by omega) (by omega)
    rw [Nat.choose_symm (by omega : k ≤ n)] at hbin
    simp [(ZMod.natCast_eq_zero_iff _ _).mpr hbin]
  · rw [show (X - 1 : (ZMod n)[X]) = X + C (-1) by simp [sub_eq_add_neg]]
    rw [coeff_sub, coeff_X_add_C_pow]
    rcases eq_or_lt_of_le (Nat.le_of_not_gt hkn) with rfl | lt
    · simp [coeff_X_pow, coeff_one, hk0.ne']
    · simp [coeff_X_pow, coeff_one, lt.ne', hk0.ne', Nat.choose_eq_zero_of_lt lt]

lemma raise_multiplicity {R : Type*} [CommRing R] {g f : R[X]}
    (mon : g.Monic) (sep : g.Separable) (stationary : derivative f = 0)
    {q : ℕ} (units : ∀ k : ℕ, 0 < k → k < q → IsUnit (k : R))
    (one : g ∣ f) : g ^ q ∣ f := by
  suffices all : ∀ j : ℕ, j ≤ q → g ^ j ∣ f from all q le_rfl
  intro j
  induction j with
  | zero => simp
  | succ k ih =>
    intro h
    cases k with
    | zero => simpa using one
    | succ m =>
      obtain ⟨u, eq⟩ := ih (by omega)
      have hu := (units (m + 1) (by omega) (by omega)).map (C : R →+* R[X])
      have d := stationary
      rw [eq, derivative_mul, derivative_pow, Nat.add_sub_cancel] at d
      have cancel : C ((m + 1 : ℕ) : R) * derivative g * u + g * derivative u = 0 := by
        apply (mon.pow m).mul_right_eq_zero_iff.mp
        linear_combination (norm := ring_nf) d
      have dvd' : g ∣ C ((m + 1 : ℕ) : R) * (derivative g * u) := by
        refine ⟨-derivative u, ?_⟩
        linear_combination cancel
      obtain ⟨v, hv⟩ := sep.dvd_of_dvd_mul_left (hu.dvd_mul_left.mp dvd')
      exact ⟨v, by rw [eq, hv, pow_succ g (m + 1), mul_assoc]⟩

lemma minFac_multiplicity {n d : ℕ} (hn : 1 < n) (hd : 0 < d) (cop : Nat.Coprime n d)
    (h : ((X : (ZMod n)[X]) ^ d - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ((X : (ZMod n)[X]) ^ d - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) := by
  let _ : Fact (1 < n) := ⟨hn⟩
  have mon : (X ^ d - 1 : (ZMod n)[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod n) hd.ne'
  have sep : (X ^ d - 1 : (ZMod n)[X]).Separable := by
    simpa using separable_X_pow_sub_C_unit (n := d) (1 : (ZMod n)ˣ)
      ((ZMod.isUnit_iff_coprime d n).2 cop.symm)
  have stat : derivative ((X - 1 : (ZMod n)[X]) ^ n - (X ^ n - 1)) = 0 := by
    simp [derivative_pow]
  exact raise_multiplicity mon sep stat
    (fun k hk hkn => (ZMod.isUnit_iff_coprime k n).2 (Nat.coprime_of_lt_minFac hk.ne' hkn).symm) h

lemma necessary_range {n d : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hd : 0 < d)
    (hmult : ((X : (ZMod n)[X]) ^ d - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1)) :
    (d + 1) * n.minFac ≤ n := by
  let _ : Fact (1 < n) := ⟨hn⟩
  have mon : (X ^ d - 1 : (ZMod n)[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod n) hd.ne'
  obtain ⟨u, e⟩ := hmult
  have nonz := difference_ne_zero hn hc
  have hune : u ≠ 0 := fun h0 => nonz (by simpa [h0] using e)
  have b := degree_bound hn
  rw [e, (mon.pow _).natDegree_mul' hune, mon.natDegree_pow,
    show (X ^ d - 1 : (ZMod n)[X]).natDegree = d by
      simpa using (natDegree_X_pow_sub_C (n := d) (r := (1 : ZMod n)))] at b
  have := Nat.minFac_le (by omega : 0 < n)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d]
  omega

lemma necessary_range_odd {n d : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hd : 0 < d)
    (cop : Nat.Coprime n d) (odd : Odd n)
    (h : ((X : (ZMod n)[X]) ^ d - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    (d + 2) * n.minFac ≤ n := by
  let _ : Fact (1 < n) := ⟨hn⟩
  let f : (ZMod n)[X] := (X - 1) ^ n - (X ^ n - 1)
  let g : (ZMod n)[X] := X ^ d - 1
  have mon : g.Monic := by simpa [g] using monic_X_pow_sub_C (1 : ZMod n) hd.ne'
  have sd : derivative f = 0 := by simp [f, derivative_pow]
  have units (k : ℕ) (hk : 0 < k) (hkn : k < n.minFac) : IsUnit (k : ZMod n) :=
    (ZMod.isUnit_iff_coprime k n).2 (Nat.coprime_of_lt_minFac hk.ne' hkn).symm
  have hx : X ∣ f := by
    apply X_dvd_iff.mpr
    rw [coeff_zero_eq_eval_zero]
    simp [f, show n ≠ 0 by omega, odd.neg_one_pow]
  have cp : IsCoprime (X : (ZMod n)[X]) g := by
    refine ⟨X ^ (d - 1), -1, ?_⟩
    rw [← pow_succ, Nat.sub_add_cancel hd]
    simp [g]
  have both := (cp.pow).mul_dvd (raise_multiplicity monic_X separable_X sd units hx)
    (minFac_multiplicity hn hd cop h)
  obtain ⟨u, e⟩ := both
  have ne : f ≠ 0 := difference_ne_zero hn hc
  have un : u ≠ 0 := fun hz => ne (by simpa [hz] using e)
  have b : f.natDegree ≤ n - n.minFac := degree_bound hn
  have gd : g.natDegree = d := by
    simpa [g] using (natDegree_X_pow_sub_C (n := d) (r := (1 : ZMod n)))
  rw [e, ((monic_X.pow _).mul (mon.pow _)).natDegree_mul' un,
    (monic_X.pow _).natDegree_mul (mon.pow _), mon.natDegree_pow, gd, natDegree_X_pow] at b
  have := Nat.minFac_le (by omega : 0 < n)
  rw [Nat.add_mul, Nat.mul_comm d]
  omega

lemma dvd_two_pow_le_three {n k : ℕ} (hcop : Nat.Coprime n 2) (hk : k ≤ 3) :
    2 ^ k ∣ n ^ 2 - 1 := by
  have hodd : n % 2 = 1 := by
    have h2 : ¬ 2 ∣ n := (Nat.prime_two.coprime_iff_not_dvd.mp hcop.symm)
    omega
  have h8 : 8 ∣ n ^ 2 - 1 := by
    have hmod : 1 ≤ n ^ 2 := by
      have : 1 ≤ n := by omega
      nlinarith
    apply (Nat.modEq_iff_dvd' hmod).mp
    change 1 % 8 = n ^ 2 % 8
    rw [Nat.pow_mod]
    have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases this with h | h | h | h <;> norm_num [h]
  have hpow : 2 ^ k ∣ 2 ^ 3 := pow_dvd_pow 2 hk
  exact hpow.trans h8

lemma dvd_three_of_coprime {n : ℕ} (hn : 1 < n) (hcop : Nat.Coprime n 3) :
    3 ∣ n ^ 2 - 1 := by
  have h3 : ¬ 3 ∣ n := Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm
  have hmod : 1 ≤ n ^ 2 := by nlinarith
  apply (Nat.modEq_iff_dvd' hmod).mp
  change 1 % 3 = n ^ 2 % 3
  rw [Nat.pow_mod]
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h <;> norm_num [h]

lemma prime_pow_bound_from_H2 (h2 : H2) {n d : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hd : 0 < d) (cop : Nat.Coprime n d)
    (h : ((X : (ZMod n)[X]) ^ d - 1) ∣ (X - 1) ^ n - (X ^ n - 1))
    (hpp : IsPrimePow n) : d < n.minFac := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨q, a, hq, ha, rfl⟩ := hpp
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    subst ha1
    exact hc (by simpa using hq)
  have hmf : (q ^ a).minFac = q := by
    have hp : (q ^ a).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (q ^ a).minFac ∣ q ^ a := Nat.minFac_dvd _
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)
  have hcopq : Nat.Coprime q d := cop.coprime_dvd_left (dvd_pow_self q (by omega))
  rw [hmf]
  exact h2 q a d hq ha2 hd hcopq h

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_agrawal_s_conjecture.main := by
  intro h1 h2 h3 h4 n r hn hr hcop hdiv
  by_cases hp : n.Prime
  · exact Or.inl hp
  right
  by_cases hn1 : n = 1
  · subst hn1
    simpa using (Nat.ModEq.refl (1 : ℕ))
  have hn' : 1 < n := by omega
  have descend : ∀ d : ℕ, d ∣ r →
      ((X : (ZMod n)[X]) ^ d - 1) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    intro d hdr
    obtain ⟨a, rfl⟩ := hdr
    have hdvd : (X : (ZMod n)[X]) ^ d - 1 ∣ (X : (ZMod n)[X]) ^ (d * a) - 1 := by
      rw [pow_mul]
      exact sub_one_dvd_pow_sub_one _ _
    exact hdvd.trans hdiv
  have hdiv_r : r ∣ n ^ 2 - 1 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p k hpr
    induction k with
    | zero => simp
    | succ k ih =>
      intro hpk
      have hpd : p ∣ p ^ (k + 1) := dvd_pow_self _ (by omega)
      have hpr_dvd : p ∣ r := hpd.trans hpk
      have hcop_p : Nat.Coprime n p := Nat.Coprime.of_dvd_right hpr_dvd hcop
      have hfw := h1 n p hn' hpr hcop_p (descend p hpr_dvd)
      cases k with
      | zero =>
        simp only [zero_add, pow_one] at hpk ⊢
        by_cases hp2 : p = 2
        · subst hp2
          simpa using dvd_two_pow_le_three hcop_p (by omega : 1 ≤ 3)
        by_cases hp3 : p = 3
        · subst hp3
          exact dvd_three_of_coprime hn' hcop_p
        have hp5 : 5 ≤ p := by
          have := hpr.two_le
          have hne4 : p ≠ 4 := by rintro rfl; exact absurd hpr (by norm_num)
          omega
        have hdp := descend p hpk
        have hmult := minFac_multiplicity hn' hpr.pos hcop_p hdp
        exact h3 n p hn' hp hpr hp5 hcop_p
          (necessary_range hn' hp hpr.pos hmult)
          (fun hodd => necessary_range_odd hn' hp hpr.pos hcop_p hodd hdp)
          (fun hpp => prime_pow_bound_from_H2 h2 hn' hp hpr.pos hcop_p hdp hpp)
          hfw.1 hfw.2 hmult
      | succ j =>
        by_cases hsmall2 : p = 2 ∧ j + 2 ≤ 3
        · rcases hsmall2 with ⟨rfl, hj⟩
          exact dvd_two_pow_le_three hcop_p hj
        have hprev : p ^ (j + 1) ∣ n ^ 2 - 1 :=
          ih ((pow_dvd_pow p (by omega : j + 1 ≤ j + 2)).trans hpk)
        have hcond : (p = 2 ∧ 3 ≤ j + 1) ∨ (3 ≤ p ∧ 1 ≤ j + 1) := by
          have := hpr.two_le
          by_cases hp2 : p = 2
          · left; exact ⟨hp2, by omega⟩
          · right; exact ⟨by omega, by omega⟩
        have hd_pos : 0 < p ^ (j + 2) := pow_pos hpr.pos _
        have hcop_pk : Nat.Coprime n (p ^ (j + 2)) := hcop_p.pow_right _
        have hdpk := descend (p ^ (j + 2)) hpk
        have hmult := minFac_multiplicity hn' hd_pos hcop_pk hdpk
        exact h4 n p (j + 1) hn' hp hpr hcop_p hcond hprev
          (necessary_range hn' hp hd_pos hmult)
          (fun hodd => necessary_range_odd hn' hp hd_pos hcop_pk hodd hdpk)
          (fun hpp => prime_pow_bound_from_H2 h2 hn' hp hd_pos hcop_pk hdpk hpp)
          hfw.1 hfw.2 hmult
  have hm := (Nat.modEq_iff_dvd' (show 1 ≤ n ^ 2 by nlinarith)).2 hdiv_r
  exact hm.symm

end OMA.R_wp_agrawal_s_conjecture_R1
