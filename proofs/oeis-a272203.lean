import OMAStatements.S_oeis_a272203

-- Problem: A272203: P-defects p - N(p) of y^2 = x^3 - 1 (mod p) for primes p = 1 (mod 3)
-- Proves 4 * p - d(p)^2 = 12 * B^2 when p = A^2 + 3 * B^2 via a cubic-quadratic Jacobi sum.

namespace OMA.A272203Proof

open OMA.S_oeis_a272203

private noncomputable def ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 := by
  apply Complex.ext
  · simp only [ω, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [ω, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

private lemma ω_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * ω_sq_add_ω_add_one

private lemma ω_ne_one : ω ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [ω] at hre
  linarith

private lemma ω_sq_ne_one : ω ^ 2 ≠ 1 := by
  intro h
  have h1 : ω + 2 = 0 := by linear_combination ω_sq_add_ω_add_one - h
  have hre := congr_arg Complex.re h1
  simp [ω] at hre
  linarith

private lemma neg_ω_ne_one : -ω ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [ω] at hre

private lemma star_ω : star ω = ω ^ 2 := by
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re, ω, sq, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.star_def, Complex.conj_im, ω, sq, Complex.mul_im]
    ring

private lemma ω_pow_mod_three (k : ℕ) : ω ^ k = ω ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, ω_cube, one_pow, one_mul]

private lemma ω_pow_mul_star (k : ℕ) : ω ^ k * star (ω ^ k) = 1 := by
  rw [star_pow, star_ω, ← pow_mul, ← pow_add]
  have h : k + 2 * k = 3 * k := by ring
  rw [h, pow_mul, ω_cube, one_pow]

private lemma eisenstein_add_star (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * ω) + star ((a : ℂ) + (b : ℂ) * ω) = ((2 * a - b : ℤ) : ℂ) := by
  simp only [star_add, star_mul', star_intCast, star_ω]
  push_cast
  linear_combination (b : ℂ) * ω_sq_add_ω_add_one

private lemma eisenstein_mul_star (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * ω) * star ((a : ℂ) + (b : ℂ) * ω) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  simp only [star_add, star_mul', star_intCast, star_ω]
  push_cast
  linear_combination ((a : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 * (ω - 1)) * ω_sq_add_ω_add_one

private lemma unique_rep_sq_add_three_sq {p A B A' B' : ℕ} (hp : p.Prime)
    (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B')
    (h1 : p = A ^ 2 + 3 * B ^ 2) (h2 : p = A' ^ 2 + 3 * B' ^ 2) :
    B' = B := by
  have hp1 : (p : ℤ) = (A : ℤ) ^ 2 + 3 * (B : ℤ) ^ 2 := by exact_mod_cast h1
  have hp2 : (p : ℤ) = (A' : ℤ) ^ 2 + 3 * (B' : ℤ) ^ 2 := by exact_mod_cast h2
  have hprod : ((A : ℤ) * B' - A' * B) * ((A : ℤ) * B' + A' * B) =
      (p : ℤ) * ((B' : ℤ) ^ 2 - (B : ℤ) ^ 2) := by
    nlinarith
  have hdvd : (p : ℤ) ∣ ((A : ℤ) * B' - A' * B) * ((A : ℤ) * B' + A' * B) :=
    ⟨(B' : ℤ) ^ 2 - (B : ℤ) ^ 2, hprod⟩
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hprime.dvd_or_dvd hdvd with hsub | hadd
  · have hbrah : (p : ℤ) ^ 2 = ((A : ℤ) * A' + 3 * B * B') ^ 2 +
        3 * ((A : ℤ) * B' - A' * B) ^ 2 := by
      nlinarith
    have hpos : 0 < (A : ℤ) * A' + 3 * B * B' := by positivity
    have hzero : (A : ℤ) * B' - A' * B = 0 := by
      obtain ⟨k, hk⟩ := hsub
      by_contra hne
      have hk0 : k ≠ 0 := by
        intro h0
        apply hne
        rw [hk, h0, mul_zero]
      have hk2 : 1 ≤ k ^ 2 := by
        rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
      have hsq : (p : ℤ) ^ 2 ≤ ((A : ℤ) * B' - A' * B) ^ 2 := by
        rw [hk]
        nlinarith [sq_nonneg (p : ℤ)]
      nlinarith
    have hBeq : (p : ℤ) * (B' : ℤ) ^ 2 = (p : ℤ) * (B : ℤ) ^ 2 := by
      have hABeq : (A : ℤ) * B' = A' * B := by linarith
      calc
        (p : ℤ) * (B' : ℤ) ^ 2 = ((A : ℤ) * B') ^ 2 + 3 * (B : ℤ) ^ 2 * (B' : ℤ) ^ 2 := by
          rw [hp1]; ring
        _ = ((A' : ℤ) * B) ^ 2 + 3 * (B : ℤ) ^ 2 * (B' : ℤ) ^ 2 := by rw [hABeq]
        _ = (p : ℤ) * (B : ℤ) ^ 2 := by rw [hp2]; ring
    have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hBsq : (B' : ℤ) ^ 2 = (B : ℤ) ^ 2 := mul_left_cancel₀ (ne_of_gt hppos) hBeq
    nlinarith
  · have hbrah : (p : ℤ) ^ 2 = ((A : ℤ) * A' - 3 * B * B') ^ 2 +
        3 * ((A : ℤ) * B' + A' * B) ^ 2 := by
      nlinarith
    have hpos : 0 < (A : ℤ) * B' + A' * B := by positivity
    obtain ⟨k, hk⟩ := hadd
    have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hk1 : 1 ≤ k := by nlinarith
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have hsq : (p : ℤ) ^ 2 ≤ ((A : ℤ) * B' + A' * B) ^ 2 := by
      rw [hk]
      nlinarith [sq_nonneg (p : ℤ)]
    have hX : 0 ≤ ((A : ℤ) * A' - 3 * B * B') ^ 2 := sq_nonneg _
    have hp2pos : 0 < (p : ℤ) ^ 2 := by positivity
    linarith [hbrah, hsq, hX, hp2pos]

section PrimeField

variable {p : ℕ} [Fact p.Prime]

private lemma card_units_zmod : Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

private lemma exists_pow_eq_of_generator (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (u : (ZMod p)ˣ) :
    ∃ k : ℕ, g ^ k = u := by
  obtain ⟨n, hn⟩ := hg u
  have hpos : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast orderOf_pos g
  have hm : 0 ≤ n % (orderOf g : ℤ) := Int.emod_nonneg n (ne_of_gt hpos)
  refine ⟨(n % (orderOf g : ℤ)).toNat, ?_⟩
  have hdiv : (orderOf g : ℤ) * (n / (orderOf g : ℤ)) + n % (orderOf g : ℤ) = n :=
    Int.mul_ediv_add_emod n (orderOf g : ℤ)
  have hz : g ^ ((orderOf g : ℤ) * (n / (orderOf g : ℤ)) + n % (orderOf g : ℤ)) = u := by
    rwa [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul] at hz
  rwa [← zpow_natCast, Int.toNat_of_nonneg hm]

private noncomputable def dlog (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (u : (ZMod p)ˣ) : ℕ :=
  Classical.choose (exists_pow_eq_of_generator g hg u)

private lemma pow_dlog (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (u : (ZMod p)ˣ) :
    g ^ dlog g hg u = u :=
  Classical.choose_spec (exists_pow_eq_of_generator g hg u)

private noncomputable def chi (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (u : ZMod p) : ℂ :=
  if hu : u = 0 then 0 else ω ^ dlog g hg (Units.mk0 u hu)

private noncomputable def rho (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (u : ZMod p) : ℤ :=
  if hu : u = 0 then 0 else (-1 : ℤ) ^ dlog g hg (Units.mk0 u hu)

private lemma orderOf_generator (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, card_units_zmod]

private lemma chi_pow_gen (hp3 : p % 3 = 1) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (k : ℕ) :
    chi g hg ((g ^ k : (ZMod p)ˣ) : ZMod p) = ω ^ k := by
  have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
  simp only [chi, dif_neg hne]
  have hmk : Units.mk0 ((g ^ k : (ZMod p)ˣ) : ZMod p) hne = g ^ k := Units.ext rfl
  rw [hmk]
  have heq : g ^ dlog g hg (g ^ k) = g ^ k := pow_dlog g hg (g ^ k)
  have hmod : dlog g hg (g ^ k) ≡ k [MOD orderOf g] :=
    (pow_eq_pow_iff_modEq (x := g)).mp heq
  rw [orderOf_generator g hg] at hmod
  have h3dvd : 3 ∣ p - 1 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    omega
  have hmod3 : dlog g hg (g ^ k) ≡ k [MOD 3] := hmod.of_dvd h3dvd
  rw [ω_pow_mod_three (dlog g hg (g ^ k)), ω_pow_mod_three k, hmod3]

private lemma rho_pow_gen (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (k : ℕ) :
    rho g hg ((g ^ k : (ZMod p)ˣ) : ZMod p) = (-1 : ℤ) ^ k := by
  have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
  simp only [rho, dif_neg hne]
  have hmk : Units.mk0 ((g ^ k : (ZMod p)ˣ) : ZMod p) hne = g ^ k := Units.ext rfl
  rw [hmk]
  have heq : g ^ dlog g hg (g ^ k) = g ^ k := pow_dlog g hg (g ^ k)
  have hmod : dlog g hg (g ^ k) ≡ k [MOD orderOf g] :=
    (pow_eq_pow_iff_modEq (x := g)).mp heq
  rw [orderOf_generator g hg] at hmod
  have h2dvd : 2 ∣ p - 1 := by
    have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m, by omega⟩
  have hmod2 : dlog g hg (g ^ k) % 2 = k % 2 := hmod.of_dvd h2dvd
  have hpar : Even (dlog g hg (g ^ k)) ↔ Even k := by
    simp only [Nat.even_iff, hmod2]
  by_cases hk : Even k
  · rw [(hpar.mpr hk).neg_one_pow, hk.neg_one_pow]
  · have hko : Odd k := Nat.not_even_iff_odd.mp hk
    have hdo : Odd (dlog g hg (g ^ k)) := Nat.not_even_iff_odd.mp (mt hpar.mp hk)
    rw [hdo.neg_one_pow, hko.neg_one_pow]

private lemma chi_zero (g : (ZMod p)ˣ) (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    chi g hg 0 = 0 := by simp [chi]

private lemma rho_zero (g : (ZMod p)ˣ) (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    rho g hg 0 = 0 := by simp [rho]

private lemma chi_one (hp3 : p % 3 = 1) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    chi g hg 1 = 1 := by
  have h := chi_pow_gen hp3 g hg 0
  simpa using h

private lemma rho_one (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    rho g hg 1 = 1 := by
  have h := rho_pow_gen hp2 g hg 0
  simpa using h

private lemma chi_mul (hp3 : p % 3 = 1) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (x y : ZMod p) :
    chi g hg (x * y) = chi g hg x * chi g hg y := by
  by_cases hx : x = 0
  · simp [hx, chi_zero]
  by_cases hy : y = 0
  · simp [hy, chi_zero]
  obtain ⟨k, hk⟩ := exists_pow_eq_of_generator g hg (Units.mk0 x hx)
  obtain ⟨l, hl⟩ := exists_pow_eq_of_generator g hg (Units.mk0 y hy)
  have hx' : x = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
    rw [hk]; rfl
  have hy' : y = ((g ^ l : (ZMod p)ˣ) : ZMod p) := by
    rw [hl]; rfl
  rw [hx', hy', ← Units.val_mul, ← pow_add, chi_pow_gen hp3, chi_pow_gen hp3, chi_pow_gen hp3,
    pow_add]

private lemma rho_mul (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (x y : ZMod p) :
    rho g hg (x * y) = rho g hg x * rho g hg y := by
  by_cases hx : x = 0
  · simp [hx, rho_zero]
  by_cases hy : y = 0
  · simp [hy, rho_zero]
  obtain ⟨k, hk⟩ := exists_pow_eq_of_generator g hg (Units.mk0 x hx)
  obtain ⟨l, hl⟩ := exists_pow_eq_of_generator g hg (Units.mk0 y hy)
  have hx' : x = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
    rw [hk]; rfl
  have hy' : y = ((g ^ l : (ZMod p)ˣ) : ZMod p) := by
    rw [hl]; rfl
  rw [hx', hy', ← Units.val_mul, ← pow_add, rho_pow_gen hp2, rho_pow_gen hp2, rho_pow_gen hp2,
    pow_add]

private lemma chi_mul_star (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) {u : ZMod p} (hu : u ≠ 0) :
    chi g hg u * star (chi g hg u) = 1 := by
  simp only [chi, dif_neg hu]
  exact ω_pow_mul_star _

private lemma rho_sq (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) {u : ZMod p} (hu : u ≠ 0) :
    rho g hg u * rho g hg u = 1 := by
  simp only [rho, dif_neg hu]
  rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

private lemma rho_inv (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) {u : ZMod p} (hu : u ≠ 0) :
    rho g hg u⁻¹ = rho g hg u := by
  have h1 : rho g hg u * rho g hg u⁻¹ = 1 := by
    rw [← rho_mul hp2, mul_inv_cancel₀ hu, rho_one hp2]
  have h2 : rho g hg u * rho g hg u = 1 := rho_sq g hg hu
  have hne : rho g hg u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    norm_num at h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_mul_char_eq_zero {f : ZMod p → ℂ} (a : ZMod p) (ha : a ≠ 0)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hfa : f a ≠ 1) :
    ∑ u : ZMod p, f u = 0 := by
  have h1 : f a * ∑ u : ZMod p, f u = ∑ u : ZMod p, f u := by
    rw [Finset.mul_sum]
    calc
      ∑ u : ZMod p, f a * f u = ∑ u : ZMod p, f (a * u) := by
        refine Finset.sum_congr rfl fun u _ => (hmul a u).symm
      _ = ∑ u : ZMod p, f u :=
        Equiv.sum_comp (Equiv.mulLeft₀ a ha) f
  have h2 : (f a - 1) * ∑ u : ZMod p, f u = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hfa)

private lemma sum_chi_eq_zero (hp3 : p % 3 = 1) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    ∑ u : ZMod p, chi g hg u = 0 := by
  refine sum_mul_char_eq_zero (g : ZMod p) (Units.ne_zero g) (chi_mul hp3 g hg) ?_
  have h : chi g hg (g : ZMod p) = ω := by simpa using chi_pow_gen hp3 g hg 1
  rw [h]
  exact ω_ne_one

private lemma sum_rho_eq_zero (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    ∑ u : ZMod p, (rho g hg u : ℂ) = 0 := by
  refine sum_mul_char_eq_zero (g : ZMod p) (Units.ne_zero g)
    (fun x y => by exact_mod_cast rho_mul hp2 g hg x y) ?_
  have h := rho_pow_gen hp2 g hg 1
  have h1 : (rho g hg (g : ZMod p) : ℂ) = -1 := by
    simpa using congr_arg (Int.cast (R := ℂ)) h
  rw [h1]
  norm_num

private lemma sum_chi_mul_rho_eq_zero (hp3 : p % 3 = 1) (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    ∑ u : ZMod p, chi g hg u * (rho g hg u : ℂ) = 0 := by
  refine sum_mul_char_eq_zero (g : ZMod p) (Units.ne_zero g)
    (fun x y => by
      rw [chi_mul hp3, rho_mul hp2]
      push_cast
      ring) ?_
  have hc := chi_pow_gen hp3 g hg 1
  have hr := rho_pow_gen hp2 g hg 1
  have hc1 : chi g hg (g : ZMod p) = ω := by simpa using hc
  have hr1 : (rho g hg (g : ZMod p) : ℂ) = -1 := by
    simpa using congr_arg (Int.cast (R := ℂ)) hr
  rw [hc1, hr1]
  simpa using neg_ω_ne_one

private lemma card_sq_eq (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (a : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = a).card : ℤ) = 1 + rho g hg a := by
  by_cases ha : a = 0
  · subst ha
    have hf : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hf, Finset.card_singleton, rho_zero]
    norm_num
  · obtain ⟨k, hk⟩ := exists_pow_eq_of_generator g hg (Units.mk0 a ha)
    have ha' : a = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
    rw [ha', rho_pow_gen hp2]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : Even (m + m) := ⟨m, rfl⟩
      rw [h2m.neg_one_pow]
      set r : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
      have hr : r ≠ 0 := Units.ne_zero _
      have hr2 : r ^ 2 = ((g ^ (m + m) : (ZMod p)ˣ) : ZMod p) := by
        simp [r, sq, pow_add]
      have hne : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
          have hp2' : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hpge : 2 ≤ p := (Fact.out : p.Prime).two_le
          omega
        exact (mul_eq_zero.mp h2r).elim h2ne hr
      have hf : (Finset.univ.filter fun y : ZMod p => y ^ 2 = ((g ^ (m + m) : (ZMod p)ˣ) : ZMod p)) =
          {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hr2]
        constructor
        · intro hy
          have hsub : (y - r) * (y + r) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp hsub with h1 | h2
          · left; linear_combination h1
          · right; linear_combination h2
        · rintro (rfl | rfl) <;> ring
      rw [hf, Finset.card_pair hne]
      norm_num
    · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [hodd.neg_one_pow]
      have hf : (Finset.univ.filter fun y : ZMod p =>
          y ^ 2 = ((g ^ (2 * m + 1) : (ZMod p)ˣ) : ZMod p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        have hy0 : y ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num)] at hy
          exact Units.ne_zero _ hy.symm
        have h1 : rho g hg (y ^ 2) = 1 := by
          rw [sq, rho_mul hp2, rho_sq g hg hy0]
        rw [hy, rho_pow_gen hp2, hodd.neg_one_pow] at h1
        norm_num at h1
      rw [hf, Finset.card_empty]
      norm_num

private lemma card_cube_eq (hp3 : p % 3 = 1) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (u : ZMod p) :
    ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : ℂ) =
      1 + chi g hg u + star (chi g hg u) := by
  by_cases hu : u = 0
  · subst hu
    have hf : (Finset.univ.filter fun x : ZMod p => x ^ 3 = 0) = {0} := by
      ext x
      simp
    rw [hf, Finset.card_singleton, chi_zero, star_zero]
    norm_num
  · obtain ⟨k, hk⟩ := exists_pow_eq_of_generator g hg (Units.mk0 u hu)
    have hu' : u = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
    rw [hu', chi_pow_gen hp3]
    by_cases h3 : 3 ∣ k
    · obtain ⟨m, rfl⟩ := h3
      have hω1 : ω ^ (3 * m) = 1 := by rw [pow_mul, ω_cube, one_pow]
      rw [hω1, star_one]
      set q : ℕ := (p - 1) / 3
      have h3q : 3 * q = p - 1 := by
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
        omega
      have hqpos : 0 < q := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        omega
      set z : ZMod p := ((g ^ q : (ZMod p)ˣ) : ZMod p)
      have hz3 : z ^ 3 = 1 := by
        have hgu : (g ^ q) ^ 3 = 1 := by
          rw [← pow_mul, mul_comm q 3, h3q, ← orderOf_generator g hg, pow_orderOf_eq_one]
        simpa [z] using congr_arg Units.val hgu
      have hzne1 : z ≠ 1 := by
        intro h1
        have hgu : g ^ q = 1 := Units.ext h1
        have hdvd : orderOf g ∣ q := orderOf_dvd_of_pow_eq_one hgu
        rw [orderOf_generator g hg] at hdvd
        have hle : p - 1 ≤ q := Nat.le_of_dvd hqpos hdvd
        omega
      have hz2ne1 : z ^ 2 ≠ 1 := by
        intro h1
        have hgu : g ^ (2 * q) = 1 := by
          apply Units.ext
          simpa [z, sq, pow_mul, mul_comm 2 q] using h1
        have hdvd : orderOf g ∣ 2 * q := orderOf_dvd_of_pow_eq_one hgu
        rw [orderOf_generator g hg] at hdvd
        have hle : p - 1 ≤ 2 * q := Nat.le_of_dvd (by omega) hdvd
        omega
      have hz2nez : z ^ 2 ≠ z := by
        intro h1
        have hsub : z * (z - 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.mp hsub with hz0 | hz1
        · exact Units.ne_zero _ hz0
        · exact hzne1 (sub_eq_zero.mp hz1)
      have hzpoly : z ^ 2 + z + 1 = 0 := by
        have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz3
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hzne1)
      set r : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
      have hr : r ≠ 0 := Units.ne_zero _
      have hr3 : r ^ 3 = ((g ^ (3 * m) : (ZMod p)ˣ) : ZMod p) := by
        have : (g ^ m) ^ 3 = g ^ (3 * m) := by rw [← pow_mul, mul_comm]
        simpa [r] using congr_arg Units.val this
      have hf : (Finset.univ.filter fun x : ZMod p =>
          x ^ 3 = ((g ^ (3 * m) : (ZMod p)ˣ) : ZMod p)) = {r, r * z, r * z ^ 2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hr3]
        constructor
        · intro hx
          have hfac : (x - r) * (x - r * z) * (x - r * z ^ 2) = 0 := by
            linear_combination hx - r * x ^ 2 * hzpoly + r ^ 2 * x * hzpoly +
              r ^ 2 * x * hz3 - r ^ 3 * hz3
          rcases mul_eq_zero.mp hfac with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1' | h2'
            · left; linear_combination h1'
            · right; left; linear_combination h2'
          · right; right; linear_combination h3'
        · rintro (rfl | rfl | rfl)
          · rfl
          · rw [mul_pow, hz3, mul_one]
          · rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz3, one_pow, mul_one]
      have hne1 : r ≠ r * z := by
        intro h
        exact hzne1 (mul_left_cancel₀ hr (by simpa using h.symm))
      have hne2 : r ≠ r * z ^ 2 := by
        intro h
        exact hz2ne1 (mul_left_cancel₀ hr (by simpa using h.symm))
      have hne3 : r * z ≠ r * z ^ 2 := by
        intro h
        exact hz2nez (mul_left_cancel₀ hr h.symm)
      rw [hf, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
      norm_num
    · have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hsum : 1 + ω ^ k + star (ω ^ k) = 0 := by
        rw [ω_pow_mod_three k]
        rcases hmod with h1 | h2
        · rw [h1, pow_one, star_ω]
          linear_combination ω_sq_add_ω_add_one
        · rw [h2, star_pow, star_ω, ← pow_mul]
          have h4 : ω ^ 4 = ω := by
            calc ω ^ 4 = ω ^ 3 * ω := by ring
            _ = ω := by rw [ω_cube, one_mul]
          rw [show 2 * 2 = 4 by norm_num, h4]
          linear_combination ω_sq_add_ω_add_one
      rw [hsum]
      have hf : (Finset.univ.filter fun x : ZMod p =>
          x ^ 3 = ((g ^ k : (ZMod p)ˣ) : ZMod p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num)] at hx
          exact Units.ne_zero _ hx.symm
        have hc3 : chi g hg (x ^ 3) = 1 := by
          simp only [pow_succ, pow_zero, one_mul, chi_mul hp3]
          simp only [chi, dif_neg hx0]
          calc
            ω ^ dlog g hg (Units.mk0 x hx0) * ω ^ dlog g hg (Units.mk0 x hx0) *
                ω ^ dlog g hg (Units.mk0 x hx0)
                = (ω ^ 3) ^ dlog g hg (Units.mk0 x hx0) := by ring
            _ = 1 := by rw [ω_cube, one_pow]
        rw [hx, chi_pow_gen hp3, ω_pow_mod_three k] at hc3
        rcases hmod with h1 | h2
        · rw [h1, pow_one] at hc3
          exact ω_ne_one hc3
        · rw [h2] at hc3
          exact ω_sq_ne_one hc3
      rw [hf, Finset.card_empty]
      norm_num

private lemma jacobi_norm_sq (hp3 : p % 3 = 1) (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    let J : ℂ := ∑ u : ZMod p, chi g hg u * (rho g hg (u - 1) : ℂ)
    J * star J = (p : ℂ) := by
  intro J
  set J0 : ℂ := ∑ u : ZMod p, chi g hg u * (rho g hg (1 - u) : ℂ)
  have hJ : J = (rho g hg (-1) : ℂ) * J0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsub : u - 1 = (-1 : ZMod p) * (1 - u) := by ring
    rw [hsub, rho_mul hp2]
    push_cast
    ring
  have hrneg : (rho g hg (-1) : ℂ) * star (rho g hg (-1) : ℂ) = 1 := by
    rw [star_intCast]
    have hne : (-1 : ZMod p) ≠ 0 := by simp
    exact_mod_cast rho_sq g hg hne
  have hJnorm : J * star J = J0 * star J0 := by
    rw [hJ, star_mul']
    linear_combination (J0 * star J0) * hrneg
  rw [hJnorm]
  set U : Finset (ZMod p) := Finset.univ.erase 0
  have hJ0_eq : J0 = ∑ u ∈ U, chi g hg u * (rho g hg (1 - u) : ℂ) := by
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 Finset.univ) fun u _ hu => ?_
    have hu0 : u = 0 := by
      by_contra h
      exact hu (Finset.mem_erase.mpr ⟨h, Finset.mem_univ u⟩)
    rw [hu0, chi_zero, zero_mul]
  have hstar_J0 : star J0 = ∑ v ∈ U, star (chi g hg v) * (rho g hg (1 - v) : ℂ) := by
    rw [hJ0_eq, star_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul', star_intCast, mul_comm]
  have hexpand : J0 * star J0 =
      ∑ t ∈ U, chi g hg t * ∑ v ∈ U, ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) := by
    calc
      J0 * star J0 =
          (∑ u ∈ U, chi g hg u * (rho g hg (1 - u) : ℂ)) *
          (∑ v ∈ U, star (chi g hg v) * (rho g hg (1 - v) : ℂ)) := by
        rw [hstar_J0, hJ0_eq]
      _ = ∑ u ∈ U, ∑ v ∈ U,
          chi g hg u * (rho g hg (1 - u) : ℂ) * (star (chi g hg v) * (rho g hg (1 - v) : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      _ = ∑ v ∈ U, ∑ u ∈ U,
          chi g hg u * (rho g hg (1 - u) : ℂ) * (star (chi g hg v) * (rho g hg (1 - v) : ℂ)) :=
        Finset.sum_comm
      _ = ∑ v ∈ U, ∑ t ∈ U,
          chi g hg t * ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
        refine Finset.sum_bij (fun u _ => u * v⁻¹)
          (fun u hu => Finset.mem_erase.mpr
            ⟨mul_ne_zero (Finset.mem_erase.mp hu).1 (inv_ne_zero hv0), Finset.mem_univ _⟩)
          (fun u1 _ u2 _ h => mul_right_cancel₀ (inv_ne_zero hv0) h)
          (fun t ht => ⟨t * v, Finset.mem_erase.mpr
            ⟨mul_ne_zero (Finset.mem_erase.mp ht).1 hv0, Finset.mem_univ _⟩,
            by rw [mul_inv_cancel_right₀ hv0]⟩)
          (fun u _ => ?_)
        have htv : u * v⁻¹ * v = u := inv_mul_cancel_right₀ hv0 u
        rw [htv, show chi g hg (u * v⁻¹) = chi g hg u * star (chi g hg v) from by
          have h1 : chi g hg (u * v⁻¹) * chi g hg v = chi g hg u := by
            rw [← chi_mul hp3, inv_mul_cancel_right₀ hv0]
          calc
            chi g hg (u * v⁻¹) = chi g hg (u * v⁻¹) * (chi g hg v * star (chi g hg v)) := by
              rw [chi_mul_star g hg hv0, mul_one]
            _ = (chi g hg (u * v⁻¹) * chi g hg v) * star (chi g hg v) := by ring
            _ = chi g hg u * star (chi g hg v) := by rw [h1]]
        push_cast
        ring
      _ = ∑ t ∈ U, ∑ v ∈ U,
            chi g hg t * ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) :=
        Finset.sum_comm
      _ = ∑ t ∈ U, chi g hg t *
            ∑ v ∈ U, ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) := by
        refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  rw [hexpand]
  have hinner : ∀ t ∈ U,
      ∑ v ∈ U, ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) =
        if t = 1 then (p : ℂ) - 2 else -(rho g hg t : ℂ) - 1 := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hadd0 : ∑ v : ZMod p, ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) =
        (∑ v ∈ U, ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ)) + 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun v : ZMod p => ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ)) (Finset.mem_univ 0)
      have h0 : ((rho g hg (1 - t * 0) * rho g hg (1 - 0) : ℤ) : ℂ) = 1 := by
        simp [rho_one hp2]
      rw [h0] at hsplit
      linear_combination hsplit.symm
    split_ifs with ht1
    · subst ht1
      have hfull : ∑ v : ZMod p, ((rho g hg (1 - 1 * v) * rho g hg (1 - v) : ℤ) : ℂ) =
          (p : ℂ) - 1 := by
        have h1split := Finset.add_sum_erase Finset.univ
          (fun v : ZMod p => ((rho g hg (1 - 1 * v) * rho g hg (1 - v) : ℤ) : ℂ))
          (Finset.mem_univ 1)
        have hv1 : ((rho g hg (1 - 1 * 1) * rho g hg (1 - 1) : ℤ) : ℂ) = 0 := by
          simp [rho_zero]
        have hrest : ∑ v ∈ Finset.univ.erase (1 : ZMod p),
            ((rho g hg (1 - 1 * v) * rho g hg (1 - v) : ℤ) : ℂ) =
            ∑ _v ∈ Finset.univ.erase (1 : ZMod p), (1 : ℂ) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hv).1)
          rw [one_mul]
          exact_mod_cast rho_sq g hg hne
        rw [← h1split, hv1, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 1),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
        rw [Nat.cast_sub hp1, Nat.cast_one]
      linear_combination hfull - hadd0
    · have hfull : ∑ v : ZMod p, ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) =
          -(rho g hg t : ℂ) := by
        have h1split := Finset.add_sum_erase Finset.univ
          (fun v : ZMod p => ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ))
          (Finset.mem_univ 1)
        have hv1 : ((rho g hg (1 - t * 1) * rho g hg (1 - 1) : ℤ) : ℂ) = 0 := by
          simp [rho_zero]
        have hbij : ∑ v ∈ Finset.univ.erase (1 : ZMod p),
            ((rho g hg (1 - t * v) * rho g hg (1 - v) : ℤ) : ℂ) =
            ∑ w ∈ Finset.univ.erase t, (rho g hg w : ℂ) := by
          refine Finset.sum_bij (fun v _ => (1 - t * v) * (1 - v)⁻¹)
            (fun v hv => by
              have hv1' : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hv).1)
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro heq
              have hmul : 1 - t * v = t * (1 - v) := by
                have := congr_arg (· * (1 - v)) heq
                rwa [inv_mul_cancel_right₀ hv1'] at this
              have : (1 : ZMod p) = t := by linear_combination hmul
              exact ht1 this.symm)
            (fun v1 hv1' v2 hv2' heq => by
              have h1ne : 1 - v1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hv1').1)
              have h2ne : 1 - v2 ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hv2').1)
              have hcross : (1 - t * v1) * (1 - v2) = (1 - t * v2) * (1 - v1) := by
                have h := congr_arg (fun z => z * (1 - v1) * (1 - v2)) heq
                have hL : (1 - t * v1) * (1 - v1)⁻¹ * (1 - v1) * (1 - v2) =
                    (1 - t * v1) * (1 - v2) := by rw [inv_mul_cancel_right₀ h1ne]
                have hR : (1 - t * v2) * (1 - v2)⁻¹ * (1 - v1) * (1 - v2) =
                    (1 - t * v2) * (1 - v1) := by
                  rw [mul_right_comm, inv_mul_cancel_right₀ h2ne]
                rwa [hL, hR] at h
              have hdiff : (t - 1) * (v2 - v1) = 0 := by linear_combination hcross
              have hv21 : v2 - v1 = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht1)
              linear_combination -hv21)
            (fun w hw => by
              have hwt : t - w ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hw).1)
              refine ⟨(1 - w) * (t - w)⁻¹, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
              · intro heq
                have hmul : 1 - w = t - w := by
                  have := congr_arg (· * (t - w)) heq
                  simpa [inv_mul_cancel_right₀ hwt] using this
                exact ht1 (by linear_combination -hmul)
              · have hden : 1 - (1 - w) * (t - w)⁻¹ = (t - 1) * (t - w)⁻¹ := by
                  field_simp [hwt]
                  ring
                have hnum : 1 - t * ((1 - w) * (t - w)⁻¹) = w * (t - 1) * (t - w)⁻¹ := by
                  field_simp [hwt]
                  ring
                have ht1ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
                rw [hnum, hden]
                field_simp [hwt, ht1ne])
            (fun v hv => by
              have hv1' : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hv).1)
              rw [rho_mul hp2, rho_inv hp2 g hg hv1'])
        have htot := Finset.add_sum_erase Finset.univ (fun w : ZMod p => (rho g hg w : ℂ))
          (Finset.mem_univ t)
        rw [sum_rho_eq_zero hp2 g hg] at htot
        rw [← h1split, hv1, zero_add, hbij]
        linear_combination htot
      linear_combination hfull - hadd0
  rw [Finset.sum_congr rfl fun t ht => by rw [hinner t ht]]
  have h1mem : (1 : ZMod p) ∈ U := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  rw [← Finset.add_sum_erase U _ h1mem]
  rw [if_pos rfl, chi_one hp3, one_mul]
  have hrest : ∑ t ∈ U.erase 1, chi g hg t * (if t = 1 then (p : ℂ) - 2 else -(rho g hg t : ℂ) - 1) =
      -(∑ t ∈ U.erase 1, chi g hg t * (rho g hg t : ℂ)) - ∑ t ∈ U.erase 1, chi g hg t := by
    rw [← neg_add', ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
    rw [if_neg ht1]
    ring
  rw [hrest]
  have hsum1 : ∑ t ∈ U.erase 1, chi g hg t = -1 := by
    have h0 := Finset.add_sum_erase Finset.univ (chi g hg) (Finset.mem_univ 0)
    rw [chi_zero, zero_add, sum_chi_eq_zero hp3 g hg] at h0
    have h1 := Finset.add_sum_erase U (chi g hg) h1mem
    rw [chi_one hp3, h0] at h1
    linear_combination h1
  have hsum2 : ∑ t ∈ U.erase 1, chi g hg t * (rho g hg t : ℂ) = -1 := by
    have h0 := Finset.add_sum_erase Finset.univ
      (fun t => chi g hg t * (rho g hg t : ℂ)) (Finset.mem_univ 0)
    rw [chi_zero, zero_mul, zero_add, sum_chi_mul_rho_eq_zero hp3 hp2 g hg] at h0
    have h1 := Finset.add_sum_erase U (fun t => chi g hg t * (rho g hg t : ℂ)) h1mem
    rw [chi_one hp3, rho_one hp2, Int.cast_one, mul_one, h0] at h1
    linear_combination h1
  rw [hsum1, hsum2]
  ring

private lemma N_eq_zmod_card (p : ℕ) [NeZero p] :
    N p = (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 1).card := by
  unfold N
  refine Finset.card_bij (fun xy _ => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
    (fun xy hxy => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
        true_and] at hxy ⊢
      have hdvd : (p : ℤ) ∣ ((xy.2 : ℤ) ^ 2 - ((xy.1 : ℤ) ^ 3 - 1)) :=
        Int.dvd_of_emod_eq_zero hxy.2
      have hz : ((((xy.2 : ℤ) ^ 2 - ((xy.1 : ℤ) ^ 3 - 1) : ℤ) : ZMod p)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      push_cast at hz
      linear_combination hz)
    (fun xy1 h1 xy2 h2 heq => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      have h1' : (xy1.1 : ZMod p) = (xy2.1 : ZMod p) := congr_arg Prod.fst heq
      have h2' : (xy1.2 : ZMod p) = (xy2.2 : ZMod p) := congr_arg Prod.snd heq
      have hx : xy1.1 = xy2.1 := by
        have := congr_arg ZMod.val h1'
        rwa [ZMod.val_natCast_of_lt h1.1.1, ZMod.val_natCast_of_lt h2.1.1] at this
      have hy : xy1.2 = xy2.2 := by
        have := congr_arg ZMod.val h2'
        rwa [ZMod.val_natCast_of_lt h1.1.2, ZMod.val_natCast_of_lt h2.1.2] at this
      exact Prod.ext hx hy)
    (fun ab hab => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      refine ⟨(ab.1.val, ab.2.val), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨ab.1.val_lt, ab.2.val_lt⟩, ?_⟩
      apply Int.emod_eq_zero_of_dvd
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [hab])

private lemma d_eq_neg_sum_rho (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    d p = -∑ x : ZMod p, rho g hg (x ^ 3 - 1) := by
  have hN : (N p : ℤ) = ∑ x : ZMod p, (1 + rho g hg (x ^ 3 - 1)) := by
    rw [N_eq_zmod_card p]
    have hcard : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 1).card =
        ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - 1).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.card_bij (fun xy _ => xy.2)
        (fun xy hxy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
          rw [← hxy.2]; exact hxy.1)
        (fun xy1 h1 xy2 h2 heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) heq)
        (fun y hy => ⟨(x, y), by simpa using hy, rfl⟩)
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => card_sq_eq hp2 g hg (x ^ 3 - 1)
  unfold d
  rw [hN, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one]
  ring

private lemma neg_d_eq_jacobi_add_star (hp3 : p % 3 = 1) (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    -(d p : ℂ) =
      (∑ u : ZMod p, chi g hg u * (rho g hg (u - 1) : ℂ)) +
      star (∑ u : ZMod p, chi g hg u * (rho g hg (u - 1) : ℂ)) := by
  have hd := d_eq_neg_sum_rho hp2 g hg
  have h1 : -(d p : ℂ) = ∑ x : ZMod p, (rho g hg (x ^ 3 - 1) : ℂ) := by
    rw [hd]
    push_cast
    ring
  rw [h1]
  have hfib : ∑ x : ZMod p, (rho g hg (x ^ 3 - 1) : ℂ) =
      ∑ u : ZMod p, ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : ℂ) *
        (rho g hg (u - 1) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 3)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc
      ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = u), (rho g hg (x ^ 3 - 1) : ℂ)
          = ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = u), (rho g hg (u - 1) : ℂ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      _ = ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : ℂ) *
            (rho g hg (u - 1) : ℂ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hexp : ∑ u : ZMod p, ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : ℂ) *
        (rho g hg (u - 1) : ℂ) =
      (∑ u : ZMod p, (rho g hg (u - 1) : ℂ)) +
      (∑ u : ZMod p, chi g hg u * (rho g hg (u - 1) : ℂ)) +
      (∑ u : ZMod p, star (chi g hg u) * (rho g hg (u - 1) : ℂ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [card_cube_eq hp3 g hg u]
    ring
  rw [hexp]
  have hshift : ∑ u : ZMod p, (rho g hg (u - 1) : ℂ) = 0 := by
    calc
      ∑ u : ZMod p, (rho g hg (u - 1) : ℂ) = ∑ u : ZMod p, (rho g hg u : ℂ) :=
        Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) (fun u => (rho g hg u : ℂ))
      _ = 0 := sum_rho_eq_zero hp2 g hg
  rw [hshift, zero_add, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [star_mul', star_intCast, mul_comm]

private lemma even_d (hp3 : p % 3 = 1) (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    Even (d p) := by
  have hd := d_eq_neg_sum_rho hp2 g hg
  have hodd_p : Odd (p : ℤ) := by
    obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    exact ⟨m, by exact_mod_cast hm⟩
  have hsum_mod : (∑ x : ZMod p, rho g hg (x ^ 3 - 1)) % 2 =
      ((Finset.univ.filter fun x : ZMod p => x ^ 3 ≠ 1).card : ℤ) % 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : ZMod p => x ^ 3 = 1) (fun x => rho g hg (x ^ 3 - 1))
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = 1),
        rho g hg (x ^ 3 - 1) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2, sub_self, rho_zero]
    rw [← hsplit, hzero, zero_add]
    have hcongr : (2 : ℤ) ∣ (∑ x ∈ Finset.univ.filter (fun x : ZMod p => ¬ x ^ 3 = 1),
        rho g hg (x ^ 3 - 1)) -
        ((Finset.univ.filter fun x : ZMod p => x ^ 3 ≠ 1).card : ℤ) := by
      have hcard_eq : ((Finset.univ.filter fun x : ZMod p => x ^ 3 ≠ 1).card : ℤ) =
          ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => ¬ x ^ 3 = 1), (1 : ℤ) := by
        simp [ne_eq]
      rw [hcard_eq, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun x hx => ?_
      have hne : x ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hx).2
      have hsq : rho g hg (x ^ 3 - 1) * rho g hg (x ^ 3 - 1) = 1 := rho_sq g hg hne
      have hval : rho g hg (x ^ 3 - 1) = 1 ∨ rho g hg (x ^ 3 - 1) = -1 := by
        have : (rho g hg (x ^ 3 - 1) - 1) * (rho g hg (x ^ 3 - 1) + 1) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hval with h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
    obtain ⟨t, ht⟩ := hcongr
    omega
  have hcard3 : (Finset.univ.filter fun x : ZMod p => x ^ 3 = 1).card = 3 := by
    have h := card_cube_eq hp3 g hg 1
    rw [chi_one hp3, star_one] at h
    have h3 : (((Finset.univ.filter fun x : ZMod p => x ^ 3 = 1).card : ℕ) : ℂ) = (3 : ℕ) := by
      simpa [Nat.cast_ofNat] using by linear_combination h
    exact Nat.cast_injective h3
  have hcard_tot : (Finset.univ.filter fun x : ZMod p => x ^ 3 = 1).card +
      (Finset.univ.filter fun x : ZMod p => x ^ 3 ≠ 1).card = p := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun x : ZMod p => x ^ 3 = 1)
    simpa [Finset.card_univ, ZMod.card] using h
  have heven_ne : Even (Finset.univ.filter fun x : ZMod p => x ^ 3 ≠ 1).card := by
    obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    refine ⟨m - 1, ?_⟩
    omega
  rw [hd]
  obtain ⟨m, hm⟩ := heven_ne
  rw [Int.even_iff]
  omega

private lemma jacobi_mem_eisenstein (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    ∃ a b : ℤ, (∑ u : ZMod p, chi g hg u * (rho g hg (u - 1) : ℂ)) =
      (a : ℂ) + (b : ℂ) * ω := by
  have hterm : ∀ u : ZMod p,
      ∃ a b : ℤ, chi g hg u * (rho g hg (u - 1) : ℂ) = (a : ℂ) + (b : ℂ) * ω := by
    intro u
    have hchi : ∃ a b : ℤ, chi g hg u = (a : ℂ) + (b : ℂ) * ω := by
      by_cases hu : u = 0
      · exact ⟨0, 0, by simp [hu, chi_zero]⟩
      · simp only [chi, dif_neg hu]
        rw [ω_pow_mod_three]
        have hlt : dlog g hg (Units.mk0 u hu) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases (dlog g hg (Units.mk0 u hu) % 3)
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
        · exact ⟨-1, -1, by push_cast; linear_combination ω_sq_add_ω_add_one⟩
    obtain ⟨a, b, hab⟩ := hchi
    refine ⟨a * rho g hg (u - 1), b * rho g hg (u - 1), ?_⟩
    rw [hab]
    push_cast
    ring
  have hgen : ∀ s : Finset (ZMod p),
      ∃ a b : ℤ, (∑ u ∈ s, chi g hg u * (rho g hg (u - 1) : ℂ)) =
        (a : ℂ) + (b : ℂ) * ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | insert u s hu ih =>
      rw [Finset.sum_insert hu]
      obtain ⟨a1, b1, h1⟩ := hterm u
      obtain ⟨a2, b2, h2⟩ := ih
      exact ⟨a1 + a2, b1 + b2, by rw [h1, h2]; push_cast; ring⟩
  exact hgen Finset.univ

end PrimeField

theorem main_proof :
    ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ A B : ℕ, 0 < A → 0 < B →
      p = A ^ 2 + 3 * B ^ 2 → 4 * (p : ℤ) - d p ^ 2 = 12 * (B : ℤ) ^ 2 := by
  intro p hp hp3 A B hA hB hpAB
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨a, b, hJ⟩ := jacobi_mem_eisenstein g hg
  have htr := neg_d_eq_jacobi_add_star hp3 hp2 g hg
  have hnorm := jacobi_norm_sq hp3 hp2 g hg
  dsimp only at hnorm
  rw [hJ] at htr hnorm
  rw [eisenstein_add_star] at htr
  rw [eisenstein_mul_star] at hnorm
  have htrZ : -d p = 2 * a - b := by
    have : ((-d p : ℤ) : ℂ) = ((2 * a - b : ℤ) : ℂ) := by simpa using htr
    exact Int.cast_injective this
  have hnormZ : a ^ 2 - a * b + b ^ 2 = (p : ℤ) := by
    have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) = ((p : ℤ) : ℂ) := by simpa using hnorm
    exact Int.cast_injective this
  have hd_even : Even (d p) := even_d hp3 hp2 g hg
  obtain ⟨k, hk⟩ := hd_even
  have hb_even : Even b := by
    refine ⟨a + k, ?_⟩
    linarith
  obtain ⟨B0, hB0⟩ := hb_even
  set A' : ℕ := (a - B0).natAbs
  set B' : ℕ := B0.natAbs
  have hA'sq : (A' : ℤ) ^ 2 = (a - B0) ^ 2 := Int.natAbs_sq (a - B0)
  have hB'sq : (B' : ℤ) ^ 2 = B0 ^ 2 := Int.natAbs_sq B0
  have hpAB'Z : (p : ℤ) = (A' : ℤ) ^ 2 + 3 * (B' : ℤ) ^ 2 := by
    rw [hA'sq, hB'sq, ← hnormZ, hB0]
    ring
  have hpAB' : p = A' ^ 2 + 3 * B' ^ 2 := by exact_mod_cast hpAB'Z
  have hA'pos : 0 < A' := by
    by_contra h0
    have hA'0 : A' = 0 := by omega
    rw [hA'0] at hpAB'
    omega
  have hB'pos : 0 < B' := by
    by_contra h0
    have hB'0 : B' = 0 := by omega
    rw [hB'0] at hpAB'
    have hpsq : p = A' * A' := by linarith [sq A']
    have h1 : A' ∣ p := ⟨A', hpsq⟩
    rcases hp.eq_one_or_self_of_dvd A' h1 with hA1 | hAp
    · rw [hA1] at hpsq
      have hp2' : 2 ≤ p := hp.two_le
      omega
    · rw [hAp] at hpsq
      have hp2' : 2 ≤ p := hp.two_le
      nlinarith
  have hBeq : B' = B := unique_rep_sq_add_three_sq hp hA hB hA'pos hB'pos hpAB hpAB'
  have hdsq : d p ^ 2 = 4 * (A' : ℤ) ^ 2 := by
    have hd2 : d p = -2 * (a - B0) := by linarith
    rw [hA'sq, hd2]
    ring
  rw [← hBeq]
  nlinarith

end OMA.A272203Proof

open OMA.A272203Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a272203.main := main_proof
