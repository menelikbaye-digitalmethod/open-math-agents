import OMAReductions.R_oeis_a262816_R1

/-!
Proof of `oeis-a262816.R1.H1`: exact representation count for a square plus a nonzero
generalized pentagonal number via quadratic reciprocity, Thue's lemma, and prime-ideal
recurrences for the binary quadratic form `x ^ 2 + 6 * y ^ 2`.
-/

-- Credit: @perturbedmuffin, @JeremyDevs

namespace OeisA262816R1H1

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private lemma mod3_eq_one_or_two_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h3
    · omega
    · exact hp3 h3.symm
  omega

private lemma prime_ge_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  have hge := hp.two_le
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  omega

private lemma prime_int_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ (p : ℤ) ∣ 2 := by
  have hp5 := prime_ge_five hp hp2 hp3
  intro h
  have hN : p ∣ 2 := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((2 : ℕ) : ℤ) from h)
  have hle := Nat.le_of_dvd (by decide) hN
  omega

private lemma prime_int_not_dvd_six {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ (p : ℤ) ∣ 6 := by
  have hp5 := prime_ge_five hp hp2 hp3
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  intro h
  have hN : p ∣ 6 := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((6 : ℕ) : ℤ) from h)
  have hle := Nat.le_of_dvd (by decide) hN
  have hp_eq5 : p = 5 := by omega
  rw [hp_eq5] at hN
  omega

/- Section 1: Character modulo 24 and divisor sum -/

private def chiMod24 (r : ℕ) : ℤ :=
  if r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 then 1
  else if r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 then -1
  else 0

private def chi (n : ℕ) : ℤ :=
  chiMod24 (n % 24)

private lemma chi_one : chi 1 = 1 := by decide

private lemma chiMod24_mul_fin :
    ∀ a b : Fin 24, chiMod24 ((a.1 * b.1) % 24) = chiMod24 a.1 * chiMod24 b.1 := by
  decide

private lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  exact chiMod24_mul_fin ⟨a % 24, Nat.mod_lt a (by decide)⟩ ⟨b % 24, Nat.mod_lt b (by decide)⟩

private lemma chi_pow (a : ℕ) : ∀ k : ℕ, chi (a ^ k) = (chi a) ^ k
  | 0 => by simp [chi_one]
  | k + 1 => by rw [pow_succ, pow_succ, chi_mul, chi_pow a k]

private lemma chiMod24_of_coprime24_fin :
    ∀ r : Fin 24, Nat.Coprime r.1 24 → chiMod24 r.1 = if r.1 < 12 then 1 else -1 := by
  decide

private lemma chi_eq_of_coprime24 {d : ℕ} (hd : Nat.Coprime d 24) :
    chi d = if d % 24 < 12 then 1 else -1 := by
  have hrmod : Nat.Coprime (d % 24) 24 := by
    rw [Nat.Coprime, ← Nat.gcd_rec 24 d, Nat.gcd_comm]
    exact hd
  exact chiMod24_of_coprime24_fin ⟨d % 24, Nat.mod_lt d (by decide)⟩ hrmod

private lemma chi_prime_eq_one_or_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    chi p = 1 ∨ chi p = -1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_mod3 := mod3_eq_one_or_two_of_prime hp hp3
  unfold chi chiMod24
  omega

private def gSum (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, chi d

private lemma gSum_one : gSum 1 = 1 := by
  simp [gSum, chi_one]

private lemma gSum_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gSum (p ^ k) = ∑ i ∈ Finset.range (k + 1), (chi p) ^ i := by
  unfold gSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact chi_pow p i

private lemma gSum_prime_pow_mul {p k m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    gSum (p ^ k * m) = (∑ i ∈ Finset.range (k + 1), (chi p) ^ i) * gSum m := by
  have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
  rw [← gSum_prime_pow hp k]
  unfold gSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hmem
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hmem
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hmem.1.1 hmem.2.1, mul_ne_zero (pow_ne_zero k hp.ne_zero) hm.ne'⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    dsimp at heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
    have hcop12 : Nat.Coprime a₁ b₂ := hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1
    have hcop21 : Nat.Coprime a₂ b₁ := hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1
    have ha12 : a₁ ∣ a₂ := hcop12.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩
    have ha21 : a₂ ∣ a₁ := hcop21.dvd_of_dvd_mul_right ⟨b₂, heq⟩
    have ha : a₁ = a₂ := Nat.dvd_antisymm ha12 ha21
    subst ha
    have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (pow_pos hp.pos k)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha_pos heq)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd.1
    refine ⟨(d₁, d₂), ?_, rfl⟩
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨hd₁, pow_ne_zero k hp.ne_zero⟩, ⟨hd₂, hm.ne'⟩⟩
  · rintro ⟨d₁, d₂⟩ _
    exact (chi_mul d₁ d₂).symm

private lemma sum_neg_one_pow :
    ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i) = if k % 2 = 0 then 1 else 0
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_neg_one_pow k]
    have hpair : (-1 : ℤ) ^ (k + 1) + (-1 : ℤ) ^ (k + 1 + 1) = 0 := by ring
    rw [add_assoc, hpair, add_zero]
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    rw [hmod]

/- Section 2: Quadratic reciprocity for -6 -/

private lemma legendreSym_neg_six {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    legendreSym p (-6) = chi p := by
  have hp : p.Prime := Fact.out
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_mod3 := mod3_eq_one_or_two_of_prime hp hp3
  have h1_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  have h2_ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact prime_int_not_dvd_two hp hp2 hp3 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
  have hleg_neg1 : legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
    split_ifs with h4
    · rw [legendreSym.eq_one_iff p h1_ne]
      simpa using ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · rw [legendreSym.eq_neg_one_iff p]
      simpa using mt ZMod.exists_sq_eq_neg_one_iff.mp (by omega)
  have hleg_2 : legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
    split_ifs with h8
    · rw [legendreSym.eq_one_iff p h2_ne]
      simpa using (ZMod.exists_sq_eq_two_iff hp2).mpr h8
    · rw [legendreSym.eq_neg_one_iff p]
      simpa using mt (ZMod.exists_sq_eq_two_iff hp2).mp h8
  have hqr : legendreSym 3 p * legendreSym p 3 = (-1 : ℤ) ^ (p / 2) := by
    have h := legendreSym.quadratic_reciprocity (p := p) (q := 3) hp2 (by decide) hp3
    simpa using h
  have hpow_neg1 : (-1 : ℤ) ^ (p / 2) = if p % 4 = 1 then 1 else -1 := by
    split_ifs with h4
    · exact Even.neg_one_pow ⟨p / 4, by omega⟩
    · exact Odd.neg_one_pow ⟨p / 4, by omega⟩
  have hleg_3p : legendreSym 3 p = if p % 3 = 1 then 1 else -1 := by
    rw [legendreSym.mod 3 p]
    split_ifs with h3
    · have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
      have h1_3 : ((1 : ℤ) : ZMod 3) ≠ 0 := by
        intro h0
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 3).mp h0
        omega
      rw [hm, legendreSym.eq_one_iff 3 h1_3]
      exact ⟨1, by norm_num⟩
    · have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
      rw [hm, legendreSym.eq_neg_one_iff 3]
      rintro ⟨c, hc⟩
      have hdvd : ((3 : ℕ) : ℤ) ∣ (c.val : ℤ) * (c.val : ℤ) - 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ← hc]
        ring
      have hlt : c.val < 3 := ZMod.val_lt c
      rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2) with hc0 | hc1 | hc2
      · rw [hc0] at hdvd; omega
      · rw [hc1] at hdvd; omega
      · rw [hc2] at hdvd; omega
  have hmul : legendreSym p (-6) = legendreSym p (-1) * (legendreSym p 2 * legendreSym p 3) := by
    have h6 : (-6 : ℤ) = (-1) * (2 * 3) := by norm_num
    rw [h6, legendreSym.mul, legendreSym.mul]
  rw [hpow_neg1, hleg_3p] at hqr
  rw [hmul, hleg_neg1, hleg_2]
  set L : ℤ := legendreSym p 3
  unfold chi chiMod24
  have hcases :
      p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  all_goals
    have hp4 : p % 4 = (p % 24) % 4 := (Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)).symm
    have hp8 : p % 8 = (p % 24) % 8 := (Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)).symm
    have hp3' : p % 3 = (p % 24) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)).symm
    rw [h] at hp4 hp8 hp3' ⊢
    norm_num [hp4, hp8, hp3'] at hqr ⊢
    omega

private lemma exists_sq_add_six_dvd_of_chi_eq_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : chi p = 1) :
    ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 + 6 := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p (-6) = 1 := (legendreSym_neg_six hp2 hp3).trans hchi
  have h6_ne : ((-6 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ -6 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-6) p).mp h0
    exact prime_int_not_dvd_six hp hp2 hp3 (dvd_neg.mp hdvd)
  obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff p h6_ne).mp hleg
  refine ⟨(s.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hs]
  simp

private lemma dvd_both_of_chi_eq_neg_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : chi p = -1) {x y : ℤ}
    (hdvd : (p : ℤ) ∣ x ^ 2 + 6 * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p (-6) = -1 := (legendreSym_neg_six hp2 hp3).trans hchi
  have hnot_sq : ¬ IsSquare ((-6 : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
  have hy_dvd : (p : ℤ) ∣ y := by
    by_contra hy_ndvd
    have hy_ne : (y : ZMod p) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy_ndvd
    have hz0 : ((x ^ 2 + 6 * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hz0
    let s : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹
    have hyi : (y : ZMod p) * (y : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hy_ne
    have hs2 : s * s + 6 = 0 := by
      calc s * s + 6
          = (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 + 6 * 1 ^ 2 := by dsimp [s]; ring
        _ = (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 + 6 * ((y : ZMod p) * (y : ZMod p)⁻¹) ^ 2 := by
            rw [hyi]
        _ = ((x : ZMod p) ^ 2 + 6 * (y : ZMod p) ^ 2) * ((y : ZMod p)⁻¹) ^ 2 := by ring
        _ = 0 := by rw [hz0, zero_mul]
    have hs : ((-6 : ℤ) : ZMod p) = s * s := by
      push_cast
      linear_combination -hs2
    exact hnot_sq ⟨s, hs⟩
  have hx2_dvd : (p : ℤ) ∣ x ^ 2 := by
    obtain ⟨k, rfl⟩ := hy_dvd
    have hdiff : x ^ 2 = (x ^ 2 + 6 * ((p : ℤ) * k) ^ 2) - (p : ℤ) * (6 * (p : ℤ) * k ^ 2) := by
      ring
    rw [hdiff]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hx_dvd : (p : ℤ) ∣ x := by
    rw [sq] at hx2_dvd
    exact (hpZ.dvd_or_dvd hx2_dvd).elim id id
  exact ⟨hx_dvd, hy_dvd⟩

/- Section 3: Thue's lemma for split primes -/

private def cMod3 (n : ℕ) : ℕ :=
  if n % 3 = 1 then 1 else 2

private lemma cMod3_pos (n : ℕ) : 0 < cMod3 n := by
  unfold cMod3; split_ifs <;> decide

private lemma cMod3_le_two (n : ℕ) : cMod3 n ≤ 2 := by
  unfold cMod3; split_ifs <;> decide

private lemma thue_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {r : ℤ}
    (hr_dvd : (p : ℤ) ∣ r ^ 2 + 6) :
    ∃ x y : ℤ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ x ^ 2 + 6 * y ^ 2 = (k : ℤ) * (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let A := Nat.sqrt (5 * p / 2)
  let B := Nat.sqrt (2 * p / 5)
  have hcard_gt : p < (A + 1) * (B + 1) := by
    have hA1 : 5 * p / 2 < (A + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (5 * p / 2)
    have hB1 : 2 * p / 5 < (B + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (2 * p / 5)
    set u := (A + 1) ^ 2
    set v := (B + 1) ^ 2
    have hu : 5 * p + 1 ≤ 2 * u := by omega
    have hv : 2 * p + 1 ≤ 5 * v := by omega
    set M := (A + 1) * (B + 1)
    have hM2 : M ^ 2 = u * v := by dsimp [M, u, v]; ring
    have hmul : (5 * p + 1) * (2 * p + 1) ≤ (2 * u) * (5 * v) := Nat.mul_le_mul hu hv
    nlinarith
  have hsum_lt : A ^ 2 + 6 * B ^ 2 < 5 * p := by
    have hA0 : A ^ 2 ≤ 5 * p / 2 := by rw [sq]; exact Nat.sqrt_le (5 * p / 2)
    have hB0 : B ^ 2 ≤ 2 * p / 5 := by rw [sq]; exact Nat.sqrt_le (2 * p / 5)
    set u0 := A ^ 2
    set v0 := B ^ 2
    have hu0 : 2 * u0 ≤ 5 * p - 1 := by omega
    have hv0 : 5 * v0 ≤ 2 * p := by omega
    omega
  let φ : Fin (A + 1) × Fin (B + 1) → ZMod p :=
    fun ij => (ij.1.1 : ZMod p) + (r : ZMod p) * (ij.2.1 : ZMod p)
  have hlt_fintype : Fintype.card (ZMod p) < Fintype.card (Fin (A + 1) × Fin (B + 1)) := by
    rw [ZMod.card p, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard_gt
  obtain ⟨ij₁, ij₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt_fintype
  let x : ℤ := (ij₁.1.1 : ℤ) - (ij₂.1.1 : ℤ)
  let y : ℤ := (ij₁.2.1 : ℤ) - (ij₂.2.1 : ℤ)
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    rw [not_or, Decidable.not_not, Decidable.not_not] at hboth
    apply hne
    ext
    · dsimp [x] at hboth; omega
    · dsimp [y] at hboth; omega
  have hnorm_pos : 0 < x ^ 2 + 6 * y ^ 2 := by
    rcases hxy_ne with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]
  have hx_sq : x ^ 2 ≤ (A : ℤ) ^ 2 := by
    have h1 := ij₁.1.2
    have h2 := ij₂.1.2
    have hxl : -(A : ℤ) ≤ x := by dsimp [x]; omega
    have hxr : x ≤ (A : ℤ) := by dsimp [x]; omega
    nlinarith
  have hy_sq : y ^ 2 ≤ (B : ℤ) ^ 2 := by
    have h1 := ij₁.2.2
    have h2 := ij₂.2.2
    have hyl : -(B : ℤ) ≤ y := by dsimp [y]; omega
    have hyr : y ≤ (B : ℤ) := by dsimp [y]; omega
    nlinarith
  have hnorm_lt : x ^ 2 + 6 * y ^ 2 < 5 * (p : ℤ) := by
    have hsumZ : (A : ℤ) ^ 2 + 6 * (B : ℤ) ^ 2 < 5 * (p : ℤ) := by exact_mod_cast hsum_lt
    linarith
  have hnorm_dvd : (p : ℤ) ∣ x ^ 2 + 6 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hrel : (x : ZMod p) + (r : ZMod p) * (y : ZMod p) = 0 := by
      dsimp [φ] at heq
      dsimp [x, y]
      push_cast
      linear_combination heq
    have hx_eq : (x : ZMod p) = -(r : ZMod p) * (y : ZMod p) := by
      linear_combination hrel
    have hr0 : ((r ^ 2 + 6 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr_dvd
    push_cast at hr0 ⊢
    rw [hx_eq]
    linear_combination ((y : ZMod p) ^ 2) * hr0
  obtain ⟨kZ, hkZ⟩ := hnorm_dvd
  have hpZ_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hk1 : 1 ≤ kZ := by nlinarith
  have hk4 : kZ ≤ 4 := by nlinarith
  refine ⟨x, y, kZ.toNat, by omega, by omega, ?_⟩
  have hk_cast : ((kZ.toNat : ℕ) : ℤ) = kZ := Int.toNat_of_nonneg (by omega)
  rw [hk_cast]
  linarith

private lemma reduce_k_le_four {p k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {x y : ℤ}
    (hxy : x ^ 2 + 6 * y ^ 2 = (k : ℤ) * (p : ℤ)) :
    ∃ a b : ℤ, a ^ 2 + 6 * b ^ 2 = (p : ℤ) ∨ a ^ 2 + 6 * b ^ 2 = 2 * (p : ℤ) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact ⟨x, y, Or.inl (by simpa using hxy)⟩
  · exact ⟨x, y, Or.inr (by push_cast at hxy; linarith)⟩
  · push_cast at hxy
    set qx := x / 3
    set rx := x % 3
    have hx_div : x = 3 * qx + rx := by omega
    have hrx : 0 ≤ rx ∧ rx < 3 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
    have hrx0 : rx = 0 := by
      have hexp : x ^ 2 + 6 * y ^ 2 = 3 * (3 * qx ^ 2 + 2 * qx * rx + 2 * y ^ 2) + rx ^ 2 := by
        rw [hx_div]; ring
      rcases (by omega : rx = 0 ∨ rx = 1 ∨ rx = 2) with h0 | h1 | h2
      · exact h0
      · rw [h1] at hexp; omega
      · rw [h2] at hexp; omega
    have hx3 : x = 3 * qx := by omega
    rw [hx3] at hxy
    exact ⟨2 * y, qx, Or.inr (by nlinarith)⟩
  · push_cast at hxy
    set qx := x / 2
    set rx := x % 2
    set qy := y / 2
    set ry := y % 2
    have hx_div : x = 2 * qx + rx := by omega
    have hy_div : y = 2 * qy + ry := by omega
    have hrx : rx = 0 ∨ rx = 1 := Int.emod_two_eq_zero_or_one x
    have hry : ry = 0 ∨ ry = 1 := Int.emod_two_eq_zero_or_one y
    have hboth0 : rx = 0 ∧ ry = 0 := by
      rcases hrx with hx0 | hx1 <;> rcases hry with hy0 | hy1
      · exact ⟨hx0, hy0⟩
      · exfalso
        have hexp : x ^ 2 + 6 * y ^ 2 = 4 * (qx ^ 2 + 6 * qy ^ 2 + 6 * qy + 1) + 2 := by
          rw [hx_div, hy_div, hx0, hy1]; ring
        omega
      · exfalso
        have hexp : x ^ 2 + 6 * y ^ 2 = 4 * (qx ^ 2 + qx + 6 * qy ^ 2) + 1 := by
          rw [hx_div, hy_div, hx1, hy0]; ring
        omega
      · exfalso
        have hexp : x ^ 2 + 6 * y ^ 2 = 4 * (qx ^ 2 + qx + 6 * qy ^ 2 + 6 * qy + 1) + 3 := by
          rw [hx_div, hy_div, hx1, hy1]; ring
        omega
    have hx2 : x = 2 * qx := by omega
    have hy2 : y = 2 * qy := by omega
    rw [hx2, hy2] at hxy
    exact ⟨qx, qy, Or.inl (by nlinarith)⟩

private lemma exists_rep_of_chi_eq_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : chi p = 1) :
    ∃ a b : ℤ, a ^ 2 + 6 * b ^ 2 = (cMod3 p : ℤ) * (p : ℤ) ∧
      ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b := by
  have hp5 := prime_ge_five hp hp2 hp3
  have hp6 := prime_int_not_dvd_six hp hp2 hp3
  obtain ⟨r, hr_dvd⟩ := exists_sq_add_six_dvd_of_chi_eq_one hp hp2 hp3 hchi
  obtain ⟨x, y, k, hk1, hk4, hxy⟩ := thue_step hp hp2 hr_dvd
  obtain ⟨a, b, hab⟩ := reduce_k_le_four hk1 hk4 hxy
  have ha_mod3 : (a ^ 2 + 6 * b ^ 2) % 3 = 1 := by
    have hnot3 : ¬ (3 : ℤ) ∣ a := by
      rintro ⟨t, rfl⟩
      have h3p : (3 : ℤ) ∣ ((2 * p : ℕ) : ℤ) := by
        push_cast
        rcases hab with h1 | h2
        · exact ⟨2 * (3 * t ^ 2 + 2 * b ^ 2), by linarith⟩
        · exact ⟨3 * t ^ 2 + 2 * b ^ 2, by linarith⟩
      have h3pN : 3 ∣ 2 * p := Int.natCast_dvd_natCast.mp h3p
      have h3dvd : 3 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) h3pN
      rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3
      · omega
      · exact hp3 h3.symm
    have ha_div : a = 3 * (a / 3) + a % 3 := by omega
    set qa := a / 3
    set ra := a % 3
    have hra0 : ra ≠ 0 := fun h0 => hnot3 (Int.dvd_of_emod_eq_zero h0)
    have hra_b : 0 ≤ ra ∧ ra < 3 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
    rcases (by omega : ra = 1 ∨ ra = 2) with h1 | h2
    · rw [h1] at ha_div
      have hexp : a ^ 2 + 6 * b ^ 2 = 3 * (3 * qa ^ 2 + 2 * qa + 2 * b ^ 2) + 1 := by nlinarith
      omega
    · rw [h2] at ha_div
      have hexp : a ^ 2 + 6 * b ^ 2 = 3 * (3 * qa ^ 2 + 4 * qa + 2 * b ^ 2 + 1) + 1 := by nlinarith
      omega
  have hab_cp : a ^ 2 + 6 * b ^ 2 = (cMod3 p : ℤ) * (p : ℤ) := by
    unfold cMod3
    rcases hab with h1 | h2
    · rw [h1] at ha_mod3 ⊢
      have hp1 : p % 3 = 1 := by omega
      simp [hp1]
    · rw [h2] at ha_mod3 ⊢
      have hp2' : p % 3 ≠ 1 := by omega
      simp [hp2']
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpa : ¬ (p : ℤ) ∣ a := by
    rintro ⟨u, rfl⟩
    have hpb2 : (p : ℤ) ∣ 6 * b ^ 2 :=
      ⟨(cMod3 p : ℤ) - (p : ℤ) * u ^ 2, by nlinarith [hab_cp]⟩
    have hpb : (p : ℤ) ∣ b := by
      have hb2 := (hpZ.dvd_or_dvd hpb2).resolve_left hp6
      rw [sq] at hb2
      exact (hpZ.dvd_or_dvd hb2).elim id id
    obtain ⟨v, rfl⟩ := hpb
    have hdiv : (p : ℤ) * (u ^ 2 + 6 * v ^ 2) = (cMod3 p : ℤ) := by
      have h1 : (p : ℤ) * ((p : ℤ) * (u ^ 2 + 6 * v ^ 2)) = (p : ℤ) * (cMod3 p : ℤ) := by
        linear_combination hab_cp
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h1
    have hc_pos : (0 : ℤ) < cMod3 p := by exact_mod_cast cMod3_pos p
    have hc_le : (cMod3 p : ℤ) ≤ 2 := by exact_mod_cast cMod3_le_two p
    have hpZ5 : (5 : ℤ) ≤ p := by omega
    have huv_pos : 1 ≤ u ^ 2 + 6 * v ^ 2 := by nlinarith
    nlinarith
  have hpb : ¬ (p : ℤ) ∣ b := by
    rintro ⟨v, rfl⟩
    have hpa2 : (p : ℤ) ∣ a ^ 2 :=
      ⟨(cMod3 p : ℤ) - 6 * (p : ℤ) * v ^ 2, by nlinarith [hab_cp]⟩
    rw [sq] at hpa2
    exact hpa ((hpZ.dvd_or_dvd hpa2).elim id id)
  exact ⟨a, b, hab_cp, hpa, hpb⟩

/- Section 4: Brahmagupta identities, representation sets, and prime-power recurrences -/

private lemma brahmagupta_plus (a b x y : ℤ) :
    (a * x + 6 * b * y) ^ 2 + 6 * (a * y - b * x) ^ 2 =
      (a ^ 2 + 6 * b ^ 2) * (x ^ 2 + 6 * y ^ 2) := by ring

private lemma brahmagupta_minus (a b x y : ℤ) :
    (a * x - 6 * b * y) ^ 2 + 6 * (a * y + b * x) ^ 2 =
      (a ^ 2 + 6 * b ^ 2) * (x ^ 2 + 6 * y ^ 2) := by ring

private lemma brahmagupta_prod (a b x y : ℤ) :
    (a * x + 6 * b * y) * (a * x - 6 * b * y) =
      a ^ 2 * (x ^ 2 + 6 * y ^ 2) - 6 * (a ^ 2 + 6 * b ^ 2) * y ^ 2 := by ring

private lemma brahmagupta_inv1 (a b x y : ℤ) :
    a * (a * x + 6 * b * y) - 6 * b * (a * y - b * x) = (a ^ 2 + 6 * b ^ 2) * x := by ring

private lemma brahmagupta_inv2 (a b x y : ℤ) :
    a * (a * y - b * x) + b * (a * x + 6 * b * y) = (a ^ 2 + 6 * b ^ 2) * y := by ring

private lemma brahmagupta_fwd1 (a b u v : ℤ) :
    a * (a * u - 6 * b * v) + 6 * b * (a * v + b * u) = (a ^ 2 + 6 * b ^ 2) * u := by ring

private lemma brahmagupta_fwd2 (a b u v : ℤ) :
    a * (a * v + b * u) - b * (a * u - 6 * b * v) = (a ^ 2 + 6 * b ^ 2) * v := by ring

private noncomputable def repSet (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
    (fun xy => xy.1 ^ 2 + 6 * xy.2 ^ 2 = (M : ℤ))

private lemma mem_repSet {M : ℕ} {xy : ℤ × ℤ} :
    xy ∈ repSet M ↔ xy.1 ^ 2 + 6 * xy.2 ^ 2 = (M : ℤ) := by
  unfold repSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hM0 : (0 : ℤ) ≤ M := Nat.cast_nonneg M
  have hM_sq : (M : ℤ) ≤ (M : ℤ) ^ 2 := by
    rcases eq_or_ne M 0 with rfl | hne
    · simp
    · have : (1 : ℤ) ≤ M := by omega
      nlinarith
  have hx2 : xy.1 ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith [sq_nonneg xy.2]
  have hy2 : xy.2 ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith [sq_nonneg xy.1, sq_nonneg xy.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private noncomputable def TSet (n : ℕ) : Finset (ℤ × ℤ) :=
  repSet (cMod3 n * n)

private lemma mem_TSet {n : ℕ} {xy : ℤ × ℤ} :
    xy ∈ TSet n ↔ xy.1 ^ 2 + 6 * xy.2 ^ 2 = (cMod3 n : ℤ) * (n : ℤ) := by
  rw [TSet, mem_repSet, Nat.cast_mul]

private lemma card_TSet_one : (TSet 1).card = 2 := by
  have heq : TSet 1 = {(1, 0), (-1, 0)} := by
    ext ⟨x, y⟩
    rw [mem_TSet]
    simp only [cMod3, ↓reduceIte, Nat.cast_one, mul_one, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have hy0 : y = 0 := by nlinarith [sq_nonneg x]
      subst hy0
      have hfac : (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact ⟨by omega, rfl⟩
      · right; exact ⟨by omega, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [heq]
  decide

/- Inert prime recurrences -/

private lemma card_TSet_prime_mul_of_neg {p m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : chi p = -1) (hpm : ¬ p ∣ m) :
    (TSet (p * m)).card = 0 := by
  have hp5 := prime_ge_five hp hp2 hp3
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hxy
  rw [mem_TSet, Nat.cast_mul] at hxy
  have hdvd : (p : ℤ) ∣ x ^ 2 + 6 * y ^ 2 := ⟨(cMod3 (p * m) : ℤ) * m, by linear_combination hxy⟩
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := dvd_both_of_chi_eq_neg_one hp hp2 hp3 hchi hdvd
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcancel : (p : ℤ) * (u ^ 2 + 6 * v ^ 2) = (cMod3 (p * m) : ℤ) * (m : ℤ) := by
    refine mul_left_cancel₀ hpZ_ne ?_
    linear_combination hxy
  have hdvd_cm : p ∣ cMod3 (p * m) * m := by
    refine Int.natCast_dvd_natCast.mp ⟨u ^ 2 + 6 * v ^ 2, ?_⟩
    push_cast
    exact hcancel.symm
  rcases hp.dvd_mul.mp hdvd_cm with hcp | hm_dvd
  · have hle := Nat.le_of_dvd (cMod3_pos _) hcp
    have := cMod3_le_two (p * m)
    omega
  · exact hpm hm_dvd

private lemma cMod3_prime_sq_mul {p q : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    cMod3 (p ^ 2 * q) = cMod3 q := by
  have hp_mod3 := mod3_eq_one_or_two_of_prime hp hp3
  have hp2_mod3 : (p ^ 2) % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases hp_mod3 with h1 | h2
    · rw [h1]
    · rw [h2]
  have hmul_mod : (p ^ 2 * q) % 3 = q % 3 := by
    rw [Nat.mul_mod, hp2_mod3, one_mul, Nat.mod_mod]
  unfold cMod3
  rw [hmul_mod]

private lemma card_TSet_prime_sq_mul_of_neg {p q : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : chi p = -1) :
    (TSet (p ^ 2 * q)).card = (TSet q).card := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  symm
  refine Finset.card_bij (fun uv _ => ((p : ℤ) * uv.1, (p : ℤ) * uv.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    rw [mem_TSet] at huv ⊢
    rw [cMod3_prime_sq_mul hp hp3, Nat.cast_mul, Nat.cast_pow]
    dsimp at huv ⊢
    linear_combination ((p : ℤ) ^ 2) * huv
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    rw [Prod.mk.injEq] at heq
    exact Prod.ext (mul_left_cancel₀ hpZ_ne heq.1) (mul_left_cancel₀ hpZ_ne heq.2)
  · rintro ⟨x, y⟩ hxy
    rw [mem_TSet, cMod3_prime_sq_mul hp hp3, Nat.cast_mul, Nat.cast_pow] at hxy
    dsimp at hxy
    have hdvd : (p : ℤ) ∣ x ^ 2 + 6 * y ^ 2 := ⟨(cMod3 q : ℤ) * (p : ℤ) * q, by linear_combination hxy⟩
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := dvd_both_of_chi_eq_neg_one hp hp2 hp3 hchi hdvd
    refine ⟨(u, v), ?_, rfl⟩
    rw [mem_TSet]
    dsimp
    refine mul_left_cancel₀ (pow_ne_zero 2 hpZ_ne) ?_
    linear_combination hxy

private lemma card_TSet_prime_pow_mul_of_neg {p m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : chi p = -1) (hpm : ¬ p ∣ m) :
    ∀ k : ℕ, (TSet (p ^ k * m)).card = (if k % 2 = 0 then 1 else 0) * (TSet m).card
  | 0 => by simp
  | 1 => by simp [card_TSet_prime_mul_of_neg hp hp2 hp3 hchi hpm]
  | k + 2 => by
    have hassoc : p ^ (k + 2) * m = p ^ 2 * (p ^ k * m) := by ring
    rw [hassoc, card_TSet_prime_sq_mul_of_neg hp hp2 hp3 hchi,
      card_TSet_prime_pow_mul_of_neg hp hp2 hp3 hchi hpm k]
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    rw [hmod]

/- Split prime recurrences -/

private lemma even_of_sq_add_six_sq_even {x y k : ℤ} (h : x ^ 2 + 6 * y ^ 2 = 2 * k) :
    (2 : ℤ) ∣ x := by
  rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
  · exact Int.dvd_of_emod_eq_zero hx0
  · exfalso
    have hx_div : x = 2 * (x / 2) + x % 2 := by omega
    rw [hx1] at hx_div
    set qx := x / 2
    have hodd : x ^ 2 + 6 * y ^ 2 = 2 * (2 * qx ^ 2 + 2 * qx + 3 * y ^ 2) + 1 := by nlinarith
    omega

private lemma even_of_odd_mul_even {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u : ℤ}
    (h : (2 : ℤ) ∣ (p : ℤ) * u) : (2 : ℤ) ∣ u := by
  have hp_oddZ : (p : ℤ) % 2 = 1 := by exact_mod_cast hp.eq_two_or_odd.resolve_left hp2
  rcases Int.emod_two_eq_zero_or_one u with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · exfalso
    have hm : ((p : ℤ) * u) % 2 = 1 := by rw [Int.mul_emod, hp_oddZ, h1]; decide
    obtain ⟨t, ht⟩ := h
    omega

private lemma card_PPlus_of_cp_one {p q : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1)
    {a b : ℤ} (hab : a ^ 2 + 6 * b ^ 2 = (p : ℤ)) :
    ((TSet (p * q)).filter (fun xy =>
      (p : ℤ) ∣ a * xy.1 + 6 * b * xy.2 ∧ (p : ℤ) ∣ a * xy.2 - b * xy.1)).card =
      (TSet q).card := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcpq : cMod3 (p * q) = cMod3 q := by
    unfold cMod3
    have : (p * q) % 3 = q % 3 := by rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod]
    rw [this]
  refine Finset.card_bij'
    (fun xy _ => ((a * xy.1 + 6 * b * xy.2) / (p : ℤ), (a * xy.2 - b * xy.1) / (p : ℤ)))
    (fun uv _ => (a * uv.1 - 6 * b * uv.2, a * uv.2 + b * uv.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, mem_TSet, hcpq, Nat.cast_mul] at hmem
    rcases hmem with ⟨hxy, ⟨u, hu⟩, ⟨v, hv⟩⟩
    dsimp at hxy hu hv ⊢
    rw [mem_TSet]
    dsimp
    rw [hu, hv, Int.mul_ediv_cancel_left _ hpZ_ne, Int.mul_ediv_cancel_left _ hpZ_ne]
    refine mul_left_cancel₀ (pow_ne_zero 2 hpZ_ne) ?_
    have hbp := brahmagupta_plus a b x y
    rw [hu, hv, hab, hxy] at hbp
    linear_combination hbp
  · rintro ⟨u, v⟩ huv
    rw [mem_TSet] at huv
    rw [Finset.mem_filter, mem_TSet, hcpq, Nat.cast_mul]
    dsimp at huv ⊢
    refine ⟨?_, ⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · have hbm := brahmagupta_minus a b u v
      rw [hab, huv] at hbm
      linear_combination hbm
    · rw [brahmagupta_fwd1, hab]
    · rw [brahmagupta_fwd2, hab]
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter] at hmem
    rcases hmem with ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩
    dsimp at hu hv ⊢
    rw [hu, hv, Int.mul_ediv_cancel_left _ hpZ_ne, Int.mul_ediv_cancel_left _ hpZ_ne]
    ext
    · refine mul_left_cancel₀ hpZ_ne ?_
      have hi1 := brahmagupta_inv1 a b x y
      rw [hu, hv, hab] at hi1
      linear_combination hi1
    · refine mul_left_cancel₀ hpZ_ne ?_
      have hi2 := brahmagupta_inv2 a b x y
      rw [hu, hv, hab] at hi2
      linear_combination hi2
  · rintro ⟨u, v⟩ _
    dsimp
    rw [brahmagupta_fwd1, brahmagupta_fwd2, hab,
      Int.mul_ediv_cancel_left _ hpZ_ne, Int.mul_ediv_cancel_left _ hpZ_ne]

private lemma card_PPlus_of_cp_two_cq_one {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp2_3 : p % 3 = 2) (hq1 : q % 3 = 1)
    {a b : ℤ} (hab : a ^ 2 + 6 * b ^ 2 = 2 * (p : ℤ)) :
    ((TSet (p * q)).filter (fun xy =>
      (p : ℤ) ∣ a * xy.1 + 6 * b * xy.2 ∧ (p : ℤ) ∣ a * xy.2 - b * xy.1)).card =
      (TSet q).card := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2p_ne : 2 * (p : ℤ) ≠ 0 := mul_ne_zero (by decide) hpZ_ne
  obtain ⟨a0, rfl⟩ := even_of_sq_add_six_sq_even hab
  have hcq : cMod3 q = 1 := by unfold cMod3; simp [hq1]
  have hcpq : cMod3 (p * q) = 2 := by
    unfold cMod3
    have : (p * q) % 3 = 2 := by rw [Nat.mul_mod, hp2_3, hq1]
    simp [this]
  refine Finset.card_bij'
    (fun xy _ => ((2 * a0 * xy.1 + 6 * b * xy.2) / (2 * (p : ℤ)),
      (2 * a0 * xy.2 - b * xy.1) / (2 * (p : ℤ))))
    (fun uv _ => (2 * a0 * uv.1 - 6 * b * uv.2, 2 * a0 * uv.2 + b * uv.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, mem_TSet, hcpq, Nat.cast_ofNat, Nat.cast_mul] at hmem
    rcases hmem with ⟨hxy, ⟨u1, hu1⟩, ⟨v1, hv1⟩⟩
    dsimp at hxy hu1 hv1 ⊢
    obtain ⟨x0, rfl⟩ := even_of_sq_add_six_sq_even (show x ^ 2 + 6 * y ^ 2 = 2 * ((p : ℤ) * q) by linear_combination hxy)
    obtain ⟨u, rfl⟩ := even_of_odd_mul_even hp hp2 (u := u1) ⟨2 * a0 * x0 + 3 * b * y, by linear_combination -hu1⟩
    obtain ⟨v, rfl⟩ := even_of_odd_mul_even hp hp2 (u := v1) ⟨a0 * y - b * x0, by linear_combination -hv1⟩
    have hu : 2 * a0 * (2 * x0) + 6 * b * y = (2 * (p : ℤ)) * u := by linear_combination hu1
    have hv : 2 * a0 * y - b * (2 * x0) = (2 * (p : ℤ)) * v := by linear_combination hv1
    rw [mem_TSet, hcq, Nat.cast_one, one_mul]
    dsimp
    rw [hu, hv, Int.mul_ediv_cancel_left _ h2p_ne, Int.mul_ediv_cancel_left _ h2p_ne]
    refine mul_left_cancel₀ (pow_ne_zero 2 h2p_ne) ?_
    have hbp := brahmagupta_plus (2 * a0) b (2 * x0) y
    rw [hu, hv, hab, hxy] at hbp
    linear_combination hbp
  · rintro ⟨u, v⟩ huv
    rw [mem_TSet, hcq, Nat.cast_one, one_mul] at huv
    rw [Finset.mem_filter, mem_TSet, hcpq, Nat.cast_ofNat, Nat.cast_mul]
    dsimp at huv ⊢
    refine ⟨?_, ⟨2 * u, ?_⟩, ⟨2 * v, ?_⟩⟩
    · have hbm := brahmagupta_minus (2 * a0) b u v
      rw [hab, huv] at hbm
      linear_combination hbm
    · have hf1 := brahmagupta_fwd1 (2 * a0) b u v
      rw [hab] at hf1
      linear_combination hf1
    · have hf2 := brahmagupta_fwd2 (2 * a0) b u v
      rw [hab] at hf2
      linear_combination hf2
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, mem_TSet, hcpq, Nat.cast_ofNat, Nat.cast_mul] at hmem
    rcases hmem with ⟨hxy, ⟨u1, hu1⟩, ⟨v1, hv1⟩⟩
    dsimp at hxy hu1 hv1 ⊢
    obtain ⟨x0, rfl⟩ := even_of_sq_add_six_sq_even (show x ^ 2 + 6 * y ^ 2 = 2 * ((p : ℤ) * q) by linear_combination hxy)
    obtain ⟨u, rfl⟩ := even_of_odd_mul_even hp hp2 (u := u1) ⟨2 * a0 * x0 + 3 * b * y, by linear_combination -hu1⟩
    obtain ⟨v, rfl⟩ := even_of_odd_mul_even hp hp2 (u := v1) ⟨a0 * y - b * x0, by linear_combination -hv1⟩
    have hu : 2 * a0 * (2 * x0) + 6 * b * y = (2 * (p : ℤ)) * u := by linear_combination hu1
    have hv : 2 * a0 * y - b * (2 * x0) = (2 * (p : ℤ)) * v := by linear_combination hv1
    rw [hu, hv, Int.mul_ediv_cancel_left _ h2p_ne, Int.mul_ediv_cancel_left _ h2p_ne]
    ext
    · refine mul_left_cancel₀ h2p_ne ?_
      have hi1 := brahmagupta_inv1 (2 * a0) b (2 * x0) y
      rw [hu, hv, hab] at hi1
      linear_combination hi1
    · refine mul_left_cancel₀ h2p_ne ?_
      have hi2 := brahmagupta_inv2 (2 * a0) b (2 * x0) y
      rw [hu, hv, hab] at hi2
      linear_combination hi2
  · rintro ⟨u, v⟩ _
    dsimp
    have hf1 := brahmagupta_fwd1 (2 * a0) b u v
    have hf2 := brahmagupta_fwd2 (2 * a0) b u v
    rw [hab] at hf1 hf2
    rw [hf1, hf2, Int.mul_ediv_cancel_left _ h2p_ne, Int.mul_ediv_cancel_left _ h2p_ne]

private lemma card_PPlus_of_cp_two_cq_two {p q : ℕ} (hp : p.Prime)
    (hp2_3 : p % 3 = 2) (hq2 : q % 3 = 2)
    {a b : ℤ} (hab : a ^ 2 + 6 * b ^ 2 = 2 * (p : ℤ)) :
    ((TSet (p * q)).filter (fun xy =>
      (p : ℤ) ∣ a * xy.1 + 6 * b * xy.2 ∧ (p : ℤ) ∣ a * xy.2 - b * xy.1)).card =
      (TSet q).card := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a0, rfl⟩ := even_of_sq_add_six_sq_even hab
  have hcq : cMod3 q = 2 := by unfold cMod3; simp [show q % 3 ≠ 1 by omega]
  have hcpq : cMod3 (p * q) = 1 := by
    unfold cMod3
    have : (p * q) % 3 = 1 := by rw [Nat.mul_mod, hp2_3, hq2]
    simp [this]
  refine Finset.card_bij'
    (fun xy _ => ((2 * a0 * xy.1 + 6 * b * xy.2) / (p : ℤ),
      (2 * a0 * xy.2 - b * xy.1) / (p : ℤ)))
    (fun uv _ => ((2 * a0 * uv.1 - 6 * b * uv.2) / 2,
      (2 * a0 * uv.2 + b * uv.1) / 2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, mem_TSet, hcpq, Nat.cast_one, one_mul, Nat.cast_mul] at hmem
    rcases hmem with ⟨hxy, ⟨u, hu⟩, ⟨v, hv⟩⟩
    dsimp at hxy hu hv ⊢
    rw [mem_TSet, hcq, Nat.cast_ofNat]
    dsimp
    rw [hu, hv, Int.mul_ediv_cancel_left _ hpZ_ne, Int.mul_ediv_cancel_left _ hpZ_ne]
    refine mul_left_cancel₀ (pow_ne_zero 2 hpZ_ne) ?_
    have hbp := brahmagupta_plus (2 * a0) b x y
    rw [hu, hv, hab, hxy] at hbp
    linear_combination hbp
  · rintro ⟨u, v⟩ huv
    rw [mem_TSet, hcq, Nat.cast_ofNat] at huv
    dsimp at huv
    obtain ⟨u0, rfl⟩ := even_of_sq_add_six_sq_even huv
    have hx_div : (2 * a0 * (2 * u0) - 6 * b * v) / 2 = 2 * a0 * u0 - 3 * b * v := by
      rw [show 2 * a0 * (2 * u0) - 6 * b * v = 2 * (2 * a0 * u0 - 3 * b * v) by ring,
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hy_div : (2 * a0 * v + b * (2 * u0)) / 2 = a0 * v + b * u0 := by
      rw [show 2 * a0 * v + b * (2 * u0) = 2 * (a0 * v + b * u0) by ring,
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    rw [Finset.mem_filter, mem_TSet, hcpq, Nat.cast_one, one_mul, Nat.cast_mul]
    dsimp
    rw [hx_div, hy_div]
    refine ⟨?_, ⟨2 * u0, ?_⟩, ⟨v, ?_⟩⟩
    · refine mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) ?_
      have hbm := brahmagupta_minus (2 * a0) b (2 * u0) v
      rw [hab, huv] at hbm
      linear_combination hbm
    · refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
      have hf1 := brahmagupta_fwd1 (2 * a0) b (2 * u0) v
      rw [hab] at hf1
      linear_combination hf1
    · refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
      have hf2 := brahmagupta_fwd2 (2 * a0) b (2 * u0) v
      rw [hab] at hf2
      linear_combination hf2
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter] at hmem
    rcases hmem with ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩
    dsimp at hu hv ⊢
    rw [hu, hv, Int.mul_ediv_cancel_left _ hpZ_ne, Int.mul_ediv_cancel_left _ hpZ_ne]
    have hx2 : 2 * a0 * u - 6 * b * v = 2 * x := by
      refine mul_left_cancel₀ hpZ_ne ?_
      have hi1 := brahmagupta_inv1 (2 * a0) b x y
      rw [hu, hv, hab] at hi1
      linear_combination hi1
    have hy2 : 2 * a0 * v + b * u = 2 * y := by
      refine mul_left_cancel₀ hpZ_ne ?_
      have hi2 := brahmagupta_inv2 (2 * a0) b x y
      rw [hu, hv, hab] at hi2
      linear_combination hi2
    ext <;> omega
  · rintro ⟨u, v⟩ huv
    rw [mem_TSet, hcq, Nat.cast_ofNat] at huv
    dsimp at huv
    obtain ⟨u0, rfl⟩ := even_of_sq_add_six_sq_even huv
    dsimp
    have hx_div : (2 * a0 * (2 * u0) - 6 * b * v) / 2 = 2 * a0 * u0 - 3 * b * v := by
      rw [show 2 * a0 * (2 * u0) - 6 * b * v = 2 * (2 * a0 * u0 - 3 * b * v) by ring,
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hy_div : (2 * a0 * v + b * (2 * u0)) / 2 = a0 * v + b * u0 := by
      rw [show 2 * a0 * v + b * (2 * u0) = 2 * (a0 * v + b * u0) by ring,
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    rw [hx_div, hy_div]
    have h1 : 2 * a0 * (2 * a0 * u0 - 3 * b * v) + 6 * b * (a0 * v + b * u0) =
        (p : ℤ) * (2 * u0) := by
      refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
      have hf1 := brahmagupta_fwd1 (2 * a0) b (2 * u0) v
      rw [hab] at hf1
      linear_combination hf1
    have h2 : 2 * a0 * (a0 * v + b * u0) - b * (2 * a0 * u0 - 3 * b * v) =
        (p : ℤ) * v := by
      refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
      have hf2 := brahmagupta_fwd2 (2 * a0) b (2 * u0) v
      rw [hab] at hf2
      linear_combination hf2
    rw [h1, h2, Int.mul_ediv_cancel_left _ hpZ_ne, Int.mul_ediv_cancel_left _ hpZ_ne]

private lemma card_TSet_split_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {a b : ℤ} (hab : a ^ 2 + 6 * b ^ 2 = (cMod3 p : ℤ) * (p : ℤ))
    (hpa : ¬ (p : ℤ) ∣ a) (hpb : ¬ (p : ℤ) ∣ b)
    (q : ℕ) (hq3 : q % 3 ≠ 0) :
    ((TSet (p * q)).card + ((TSet (p * q)).filter (fun xy => (p : ℤ) ∣ xy.1 ∧ (p : ℤ) ∣ xy.2)).card) =
      2 * (TSet q).card := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2Z := prime_int_not_dvd_two hp hp2 hp3
  have hp6 := prime_int_not_dvd_six hp hp2 hp3
  have hp12 : ¬ (p : ℤ) ∣ 12 := by
    intro h12
    have h12' : (12 : ℤ) = 2 * 6 := by norm_num
    rw [h12'] at h12
    exact (hpZ.dvd_or_dvd h12).elim hp2Z hp6
  let PPlus := (TSet (p * q)).filter (fun xy =>
    (p : ℤ) ∣ a * xy.1 + 6 * b * xy.2 ∧ (p : ℤ) ∣ a * xy.2 - b * xy.1)
  let PMinus := (TSet (p * q)).filter (fun xy =>
    (p : ℤ) ∣ a * xy.1 - 6 * b * xy.2 ∧ (p : ℤ) ∣ a * xy.2 + b * xy.1)
  have hunion : PPlus ∪ PMinus = TSet (p * q) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, PPlus, PMinus, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hxy => ?_⟩
    have hxy_eq := mem_TSet.mp hxy
    rw [Nat.cast_mul] at hxy_eq
    dsimp at hxy_eq ⊢
    have hprod_dvd : (p : ℤ) ∣ (a * x + 6 * b * y) * (a * x - 6 * b * y) := by
      rw [brahmagupta_prod, hxy_eq, hab]
      exact ⟨a ^ 2 * (cMod3 (p * q) : ℤ) * (q : ℤ) - 6 * (cMod3 p : ℤ) * y ^ 2, by ring⟩
    rcases hpZ.dvd_or_dvd hprod_dvd with hd1 | hd2
    · left
      refine ⟨hxy, hd1, ?_⟩
      obtain ⟨u, hu⟩ := hd1
      have hbp := brahmagupta_plus a b x y
      rw [hu, hab, hxy_eq] at hbp
      have h6_dvd : (p : ℤ) ^ 2 ∣ 6 * (a * y - b * x) ^ 2 :=
        ⟨(cMod3 p : ℤ) * (cMod3 (p * q) : ℤ) * (q : ℤ) - u ^ 2, by linear_combination hbp⟩
      have hp_dvd1 : (p : ℤ) ∣ 6 * (a * y - b * x) ^ 2 :=
        dvd_of_mul_left_dvd (by rw [← sq]; exact h6_dvd)
      have hp_dvd2 : (p : ℤ) ∣ (a * y - b * x) ^ 2 := (hpZ.dvd_or_dvd hp_dvd1).resolve_left hp6
      rw [sq] at hp_dvd2
      exact (hpZ.dvd_or_dvd hp_dvd2).elim id id
    · right
      refine ⟨hxy, hd2, ?_⟩
      obtain ⟨u, hu⟩ := hd2
      have hbm := brahmagupta_minus a b x y
      rw [hu, hab, hxy_eq] at hbm
      have h6_dvd : (p : ℤ) ^ 2 ∣ 6 * (a * y + b * x) ^ 2 :=
        ⟨(cMod3 p : ℤ) * (cMod3 (p * q) : ℤ) * (q : ℤ) - u ^ 2, by linear_combination hbm⟩
      have hp_dvd1 : (p : ℤ) ∣ 6 * (a * y + b * x) ^ 2 :=
        dvd_of_mul_left_dvd (by rw [← sq]; exact h6_dvd)
      have hp_dvd2 : (p : ℤ) ∣ (a * y + b * x) ^ 2 := (hpZ.dvd_or_dvd hp_dvd1).resolve_left hp6
      rw [sq] at hp_dvd2
      exact (hpZ.dvd_or_dvd hp_dvd2).elim id id
  have hinter : PPlus ∩ PMinus = (TSet (p * q)).filter (fun xy => (p : ℤ) ∣ xy.1 ∧ (p : ℤ) ∣ xy.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, PPlus, PMinus, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxy, hd1, _⟩, ⟨_, hd2, _⟩⟩
      have h2ax : (p : ℤ) ∣ (2 * a) * x := by
        have : (2 * a) * x = (a * x + 6 * b * y) + (a * x - 6 * b * y) := by ring
        rw [this]
        exact dvd_add hd1 hd2
      have h12by : (p : ℤ) ∣ (12 * b) * y := by
        have : (12 * b) * y = (a * x + 6 * b * y) - (a * x - 6 * b * y) := by ring
        rw [this]
        exact dvd_sub hd1 hd2
      have hx_dvd : (p : ℤ) ∣ x := by
        rcases hpZ.dvd_or_dvd h2ax with h2a | hx
        · exact ((hpZ.dvd_or_dvd h2a).elim hp2Z hpa).elim
        · exact hx
      have hy_dvd : (p : ℤ) ∣ y := by
        rcases hpZ.dvd_or_dvd h12by with h12b | hy
        · exact ((hpZ.dvd_or_dvd h12b).elim hp12 hpb).elim
        · exact hy
      exact ⟨hxy, hx_dvd, hy_dvd⟩
    · rintro ⟨hxy, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
      refine ⟨⟨hxy, ⟨a * u + 6 * b * v, by ring⟩, ⟨a * v - b * u, by ring⟩⟩,
        ⟨hxy, ⟨a * u - 6 * b * v, by ring⟩, ⟨a * v + b * u, by ring⟩⟩⟩
  have hcard_minus : PMinus.card = PPlus.card := by
    refine Finset.card_bij' (fun xy _ => (xy.1, -xy.2)) (fun xy _ => (xy.1, -xy.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hmem
      simp only [PMinus, PPlus, Finset.mem_filter, mem_TSet] at hmem ⊢
      dsimp at hmem ⊢
      refine ⟨by linear_combination hmem.1, ?_, ?_⟩
      · simpa [sub_eq_add_neg, mul_neg] using hmem.2.1
      · obtain ⟨k, hk⟩ := hmem.2.2
        exact ⟨-k, by linear_combination -hk⟩
    · rintro ⟨x, y⟩ hmem
      simp only [PMinus, PPlus, Finset.mem_filter, mem_TSet] at hmem ⊢
      dsimp at hmem ⊢
      refine ⟨by linear_combination hmem.1, ?_, ?_⟩
      · simpa [sub_eq_add_neg, mul_neg] using hmem.2.1
      · obtain ⟨k, hk⟩ := hmem.2.2
        exact ⟨-k, by linear_combination -hk⟩
    · rintro ⟨x, y⟩ _; simp
    · rintro ⟨x, y⟩ _; simp
  have hcard_plus : PPlus.card = (TSet q).card := by
    rcases mod3_eq_one_or_two_of_prime hp hp3 with hp1 | hp2_3
    · have hcp : cMod3 p = 1 := by unfold cMod3; simp [hp1]
      rw [hcp, Nat.cast_one, one_mul] at hab
      exact card_PPlus_of_cp_one hp hp1 hab
    · have hcp : cMod3 p = 2 := by unfold cMod3; simp [show p % 3 ≠ 1 by omega]
      rw [hcp, Nat.cast_ofNat] at hab
      rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with hq1 | hq2
      · exact card_PPlus_of_cp_two_cq_one hp hp2 hp2_3 hq1 hab
      · exact card_PPlus_of_cp_two_cq_two hp hp2_3 hq2 hab
  have hinc := Finset.card_union_add_card_inter PPlus PMinus
  rw [hunion, hinter, hcard_minus, hcard_plus] at hinc
  omega

private lemma card_filter_dvd_both_prime_sq {p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ((TSet (p * (p * r))).filter (fun xy => (p : ℤ) ∣ xy.1 ∧ (p : ℤ) ∣ xy.2)).card =
      (TSet r).card := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  symm
  refine Finset.card_bij (fun uv _ => ((p : ℤ) * uv.1, (p : ℤ) * uv.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_filter, mem_TSet]
    rw [mem_TSet] at huv
    have hmul : p * (p * r) = p ^ 2 * r := by ring
    rw [hmul, cMod3_prime_sq_mul hp hp3, Nat.cast_mul, Nat.cast_pow]
    dsimp at huv ⊢
    exact ⟨by linear_combination ((p : ℤ) ^ 2) * huv, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    rw [Prod.mk.injEq] at heq
    exact Prod.ext (mul_left_cancel₀ hpZ_ne heq.1) (mul_left_cancel₀ hpZ_ne heq.2)
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, mem_TSet] at hmem
    rcases hmem with ⟨hxy, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
    have hmul : p * (p * r) = p ^ 2 * r := by ring
    rw [hmul, cMod3_prime_sq_mul hp hp3, Nat.cast_mul, Nat.cast_pow] at hxy
    dsimp at hxy
    refine ⟨(u, v), ?_, rfl⟩
    rw [mem_TSet]
    dsimp
    refine mul_left_cancel₀ (pow_ne_zero 2 hpZ_ne) ?_
    linear_combination hxy

private lemma card_TSet_prime_pow_mul_of_pos {p m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : chi p = 1)
    (hm3 : m % 3 ≠ 0) (hpm : ¬ p ∣ m) :
    ∀ k : ℕ, (TSet (p ^ k * m)).card = (k + 1) * (TSet m).card := by
  obtain ⟨a, b, hab, hpa, hpb⟩ := exists_rep_of_chi_eq_one hp hp2 hp3 hchi
  have hp5 := prime_ge_five hp hp2 hp3
  have hp_mod3_ne : p % 3 ≠ 0 := by
    have := mod3_eq_one_or_two_of_prime hp hp3
    omega
  have hpow_m_mod3 : ∀ j : ℕ, (p ^ j * m) % 3 ≠ 0 := by
    intro j h0
    rcases (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0)) with hpj | hm0
    · exact hp_mod3_ne (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow hpj))
    · exact hm3 (Nat.mod_eq_zero_of_dvd hm0)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [pow_one]
      have hempty : ((TSet (p * m)).filter (fun xy => (p : ℤ) ∣ xy.1 ∧ (p : ℤ) ∣ xy.2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x, y⟩ hmem
        rw [Finset.mem_filter, mem_TSet, Nat.cast_mul] at hmem
        rcases hmem with ⟨hxy, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
        dsimp at hxy
        have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hcancel : (p : ℤ) * (u ^ 2 + 6 * v ^ 2) = (cMod3 (p * m) : ℤ) * m := by
          refine mul_left_cancel₀ hpZ_ne ?_
          linear_combination hxy
        have hdvd_cm : p ∣ cMod3 (p * m) * m := by
          refine Int.natCast_dvd_natCast.mp ⟨u ^ 2 + 6 * v ^ 2, ?_⟩
          push_cast; exact hcancel.symm
        rcases hp.dvd_mul.mp hdvd_cm with hcp | hm_dvd
        · have := Nat.le_of_dvd (cMod3_pos _) hcp
          have := cMod3_le_two (p * m)
          omega
        · exact hpm hm_dvd
      have hstep := card_TSet_split_step hp hp2 hp3 hab hpa hpb m hm3
      omega
    · have hassoc : p ^ (k + 1 + 1) * m = p * (p * (p ^ k * m)) := by ring
      have hassoc1 : p * (p ^ k * m) = p ^ (k + 1) * m := by ring
      have hq3 : (p * (p ^ k * m)) % 3 ≠ 0 := by
        rw [hassoc1]
        exact hpow_m_mod3 (k + 1)
      have hstep := card_TSet_split_step hp hp2 hp3 hab hpa hpb (p * (p ^ k * m)) hq3
      rw [card_filter_dvd_both_prime_sq hp hp3, ← hassoc, hassoc1] at hstep
      have ih0 := ih k (by omega)
      have ih1 := ih (k + 1) (by omega)
      rw [ih0, ih1] at hstep
      have halg : (k + 1 + 1 + 1) * (TSet m).card + (k + 1) * (TSet m).card =
          2 * ((k + 1 + 1) * (TSet m).card) := by ring
      linarith

/- Factoring out a prime power and main representation theorem -/

private lemma factor_out_prime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ k m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hpn : p ∣ n
    · obtain ⟨n', rfl⟩ := hpn
      have hn'_pos : 0 < n' := Nat.pos_of_mul_pos_left hn
      have hn'_lt : n' < p * n' := lt_mul_of_one_lt_left hn'_pos hp.one_lt
      obtain ⟨k, m, hm_pos, hpm, rfl⟩ := ih n' hn'_lt hn'_pos
      exact ⟨k + 1, m, hm_pos, hpm, by ring⟩
    · exact ⟨0, n, hn, hpn, by simp⟩

private lemma card_TSet_eq_two_mul_gSum :
    ∀ n : ℕ, 0 < n → Nat.Coprime n 6 → ((TSet n).card : ℤ) = 2 * gSum n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hcop
    by_cases hn1 : n = 1
    · subst hn1
      rw [card_TSet_one, gSum_one]
      norm_num
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_cop6 : Nat.Coprime p 6 := hcop.coprime_dvd_left hp_dvd
      have hp2 : p ≠ 2 := by
        intro hp_eq
        rw [hp_eq] at hp_cop6
        exact absurd hp_cop6 (by decide)
      have hp3 : p ≠ 3 := by
        intro hp_eq
        rw [hp_eq] at hp_cop6
        exact absurd hp_cop6 (by decide)
      obtain ⟨k, m, hm_pos, hpm, hfac⟩ := factor_out_prime hp n hn
      have hk_pos : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp at hfac
          subst hfac
          exact (hpm hp_dvd).elim
        · omega
      have hm_lt : m < n := by
        rw [hfac]
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        exact lt_mul_of_one_lt_left hm_pos hpk_gt1
      have hm_cop6 : Nat.Coprime m 6 := hcop.coprime_dvd_left ⟨p ^ k, by rw [hfac, mul_comm]⟩
      have hm3 : m % 3 ≠ 0 := by
        intro hm0
        have h3m : 3 ∣ m := Nat.dvd_of_mod_eq_zero hm0
        have : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd h3m (by decide)
        rw [hm_cop6] at this
        omega
      have ihm := ih m hm_lt hm_pos hm_cop6
      rw [hfac, gSum_prime_pow_mul hp hm_pos hpm]
      rcases chi_prime_eq_one_or_neg_one hp hp2 hp3 with hchi1 | hchi_neg1
      · rw [card_TSet_prime_pow_mul_of_pos hp hp2 hp3 hchi1 hm3 hpm k, hchi1]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast
        rw [ihm]
        ring
      · rw [card_TSet_prime_pow_mul_of_neg hp hp2 hp3 hchi_neg1 hpm k, hchi_neg1, sum_neg_one_pow k]
        split_ifs
        · push_cast; rw [ihm]; ring
        · simp

/- Section 5: Counting pentagonal-square representations for N = 24 * r + 1 -/

private lemma two_dvd_pent (z : ℤ) : (2 : ℤ) ∣ z * (3 * z - 1) := by
  rcases Int.emod_two_eq_zero_or_one z with h0 | h1
  · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    exact ⟨k * (3 * (2 * k) - 1), by ring⟩
  · set k := z / 2
    have hz : z = 2 * k + 1 := by omega
    exact ⟨(2 * k + 1) * (3 * k + 1), by rw [hz]; ring⟩

private lemma pent_eq_iff (v z : ℤ) (r : ℕ) :
    v ^ 2 + z * (3 * z - 1) / 2 = (r : ℤ) ↔
      (6 * z - 1) ^ 2 + 6 * (2 * v) ^ 2 = ((24 * r + 1 : ℕ) : ℤ) := by
  obtain ⟨t, ht⟩ := two_dvd_pent z
  have h6z : (6 * z - 1) ^ 2 = 12 * (z * (3 * z - 1)) + 1 := by ring
  rw [ht] at h6z
  rw [ht, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  push_cast
  have h24 : 6 * (2 * v) ^ 2 = 24 * v ^ 2 := by ring
  rw [h6z, h24]
  omega

private noncomputable def QSet (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r + 1 : ℤ)) (r + 1 : ℤ) ×ˢ Finset.Icc (-(r + 1 : ℤ)) (r + 1 : ℤ)).filter
    (fun vz => vz.1 ^ 2 + vz.2 * (3 * vz.2 - 1) / 2 = (r : ℤ))

private lemma mem_QSet {r : ℕ} {vz : ℤ × ℤ} :
    vz ∈ QSet r ↔ vz.1 ^ 2 + vz.2 * (3 * vz.2 - 1) / 2 = (r : ℤ) := by
  unfold QSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [pent_eq_iff] at h
  push_cast at h
  have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  have hv2 : vz.1 ^ 2 ≤ ((r : ℤ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (6 * vz.2 - 1), sq_nonneg (r : ℤ)]
  have hz2 : vz.2 ^ 2 ≤ ((r : ℤ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (2 * vz.1), sq_nonneg (2 * vz.2 - 1), sq_nonneg (r : ℤ)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private lemma card_repSet_24r_add_1 (r : ℕ) :
    (repSet (24 * r + 1)).card = 2 * (QSet r).card := by
  let φ₁ : ℤ × ℤ → ℤ × ℤ := fun vz => (6 * vz.2 - 1, 2 * vz.1)
  let φ₂ : ℤ × ℤ → ℤ × ℤ := fun vz => (-(6 * vz.2 - 1), 2 * vz.1)
  have hinj₁ : Function.Injective φ₁ := by
    rintro ⟨v₁, z₁⟩ ⟨v₂, z₂⟩ h
    dsimp [φ₁] at h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hinj₂ : Function.Injective φ₂ := by
    rintro ⟨v₁, z₁⟩ ⟨v₂, z₂⟩ h
    dsimp [φ₂] at h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hdisj : Disjoint ((QSet r).image φ₁) ((QSet r).image φ₂) := by
    rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨⟨v₁, z₁⟩, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨v₂, z₂⟩, _, heq⟩ := Finset.mem_image.mp h₂
    dsimp [φ₁, φ₂] at heq
    rw [Prod.mk.injEq] at heq
    omega
  have hunion : (QSet r).image φ₁ ∪ (QSet r).image φ₂ = repSet (24 * r + 1) := by
    ext ⟨u, w⟩
    simp only [Finset.mem_union, Finset.mem_image, mem_QSet, mem_repSet]
    constructor
    · rintro (⟨⟨v, z⟩, hvz, huv⟩ | ⟨⟨v, z⟩, hvz, huv⟩)
      · dsimp [φ₁] at huv
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        exact (pent_eq_iff v z r).mp hvz
      · dsimp [φ₂] at huv
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        have h := (pent_eq_iff v z r).mp hvz
        push_cast at h ⊢
        linear_combination h
    · intro huw
      dsimp at huw
      have hw_even : (2 : ℤ) ∣ w := by
        set qu := u / 8
        set ru := u % 8
        set qw := w / 4
        set rw_ := w % 4
        have hu_div : u = 8 * qu + ru := by omega
        have hw_div : w = 4 * qw + rw_ := by omega
        have hru : 0 ≤ ru ∧ ru < 8 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
        have hrw : 0 ≤ rw_ ∧ rw_ < 4 := ⟨Int.emod_nonneg w (by decide), Int.emod_lt_of_pos w (by decide)⟩
        have hmod8 : (ru ^ 2 + 6 * rw_ ^ 2) % 8 = 1 := by
          have hexp : u ^ 2 + 6 * w ^ 2 =
              8 * (8 * qu ^ 2 + 2 * qu * ru + 12 * qw ^ 2 + 6 * qw * rw_) + (ru ^ 2 + 6 * rw_ ^ 2) := by
            rw [hu_div, hw_div]; ring
          omega
        have hrw_even : rw_ = 0 ∨ rw_ = 2 := by
          rcases (by omega : rw_ = 0 ∨ rw_ = 1 ∨ rw_ = 2 ∨ rw_ = 3) with hw0 | hw1 | hw2 | hw3
          · left; exact hw0
          · exfalso
            rw [hw1] at hmod8
            rcases (by omega : ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5 ∨ ru = 6 ∨ ru = 7) with
              h | h | h | h | h | h | h | h <;> (rw [h] at hmod8; omega)
          · right; exact hw2
          · exfalso
            rw [hw3] at hmod8
            rcases (by omega : ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5 ∨ ru = 6 ∨ ru = 7) with
              h | h | h | h | h | h | h | h <;> (rw [h] at hmod8; omega)
        rcases hrw_even with h0 | h2
        · exact ⟨2 * qw, by omega⟩
        · exact ⟨2 * qw + 1, by omega⟩
      obtain ⟨v, rfl⟩ := hw_even
      set qu := u / 6
      set ru := u % 6
      have hu_div6 : u = 6 * qu + ru := by omega
      have hru : 0 ≤ ru ∧ ru < 6 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
      have hmod6 : (ru ^ 2) % 6 = 1 := by
        have hexp : u ^ 2 + 6 * (2 * v) ^ 2 = 6 * (6 * qu ^ 2 + 2 * qu * ru + 4 * v ^ 2) + ru ^ 2 := by
          rw [hu_div6]; ring
        omega
      have hru_15 : ru = 1 ∨ ru = 5 := by
        rcases (by omega : ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5) with
          h | h | h | h | h | h
        · rw [h] at hmod6; omega
        · left; exact h
        · rw [h] at hmod6; omega
        · rw [h] at hmod6; omega
        · rw [h] at hmod6; omega
        · right; exact h
      rcases hru_15 with h1 | h5
      · right
        refine ⟨(v, -qu), ?_, ?_⟩
        · dsimp
          rw [pent_eq_iff]
          push_cast
          have hu_eq : 6 * (-qu) - 1 = -u := by omega
          rw [hu_eq]
          linear_combination huw
        · dsimp [φ₂]; ext <;> omega
      · left
        refine ⟨(v, qu + 1), ?_, ?_⟩
        · dsimp
          rw [pent_eq_iff]
          push_cast
          have hu_eq : 6 * (qu + 1) - 1 = u := by omega
          rw [hu_eq]
          exact huw
        · dsimp [φ₁]; ext <;> omega
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂, two_mul]

private noncomputable def PSet (r : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Iic (r + 1) ×ˢ Finset.Icc (-(r + 1 : ℤ)) (r + 1 : ℤ)).filter
    (fun yz => (yz.1 : ℤ) ^ 2 + yz.2 * (3 * yz.2 - 1) / 2 = (r : ℤ))

private lemma mem_PSet {r : ℕ} {yz : ℕ × ℤ} :
    yz ∈ PSet r ↔ (yz.1 : ℤ) ^ 2 + yz.2 * (3 * yz.2 - 1) / 2 = (r : ℤ) := by
  unfold PSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hQ : ((yz.1 : ℤ), yz.2) ∈ QSet r := mem_QSet.mpr h
  unfold QSet at hQ
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hQ
  exact ⟨by omega, hQ.1.2⟩

private lemma card_PSet_y_zero (r : ℕ) :
    ((PSet r).filter (fun yz => yz.1 = 0)).card =
      if (24 * r + 1).sqrt ^ 2 = 24 * r + 1 then 1 else 0 := by
  set N := 24 * r + 1
  split_ifs with hsq
  · set m := N.sqrt
    have hm2 : (m : ℤ) ^ 2 = (N : ℤ) := by exact_mod_cast hsq
    have hm_div := Nat.div_add_mod m 6
    set qm := m / 6
    set rm := m % 6
    have hrm : rm < 6 := Nat.mod_lt m (by decide)
    have hmod6 : (rm ^ 2) % 6 = 1 := by
      have hexp : m ^ 2 = 6 * (6 * qm ^ 2 + 2 * qm * rm) + rm ^ 2 := by
        have hm_eq : m = 6 * qm + rm := by omega
        rw [hm_eq]; ring
      have hN6 : N % 6 = 1 := by omega
      omega
    have hrm_15 : rm = 1 ∨ rm = 5 := by
      rcases (by omega : rm = 0 ∨ rm = 1 ∨ rm = 2 ∨ rm = 3 ∨ rm = 4 ∨ rm = 5) with
        h | h | h | h | h | h
      · rw [h] at hmod6; omega
      · left; exact h
      · rw [h] at hmod6; omega
      · rw [h] at hmod6; omega
      · rw [h] at hmod6; omega
      · right; exact h
    let z0 : ℤ := if rm = 5 then (qm : ℤ) + 1 else -(qm : ℤ)
    have hz0_sq : (6 * z0 - 1) ^ 2 = (N : ℤ) := by
      dsimp [z0]
      rcases hrm_15 with h1 | h5
      · rw [if_neg (by omega)]
        have : 6 * (-(qm : ℤ)) - 1 = -(m : ℤ) := by omega
        rw [this]; linear_combination hm2
      · rw [if_pos h5]
        have : 6 * ((qm : ℤ) + 1) - 1 = (m : ℤ) := by omega
        rw [this]; exact hm2
    have heq_set : (PSet r).filter (fun yz => yz.1 = 0) = {(0, z0)} := by
      ext ⟨y, z⟩
      rw [Finset.mem_filter, mem_PSet, Finset.mem_singleton, Prod.mk.injEq]
      dsimp
      constructor
      · rintro ⟨hyz, rfl⟩
        refine ⟨rfl, ?_⟩
        have h6z : (6 * z - 1) ^ 2 = (N : ℤ) := by
          have h := (pent_eq_iff 0 z r).mp (by simpa using hyz)
          simpa [N] using h
        have hdiff : ((6 * z - 1) - (6 * z0 - 1)) * ((6 * z - 1) + (6 * z0 - 1)) = 0 := by
          linear_combination h6z - hz0_sq
        rcases mul_eq_zero.mp hdiff with h1 | h2 <;> omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        have h : (0 : ℤ) ^ 2 + z0 * (3 * z0 - 1) / 2 = (r : ℤ) :=
          (pent_eq_iff 0 z0 r).mpr (by simpa [N] using hz0_sq)
        exact h
    rw [heq_set, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨y, z⟩ hmem
    rw [Finset.mem_filter, mem_PSet] at hmem
    rcases hmem with ⟨hyz, rfl⟩
    have h6z : (6 * z - 1) ^ 2 = (N : ℤ) := by
      have h := (pent_eq_iff 0 z r).mp (by simpa using hyz)
      simpa [N] using h
    let m := (6 * z - 1).natAbs
    have hm_sq : m ^ 2 = N := by
      have hmZ : (m : ℤ) ^ 2 = (N : ℤ) := by
        dsimp [m]
        rw [Int.natAbs_sq, h6z]
      exact_mod_cast hmZ
    have hsqrt : N.sqrt = m := by
      rw [← hm_sq, sq, Nat.sqrt_eq]
    exact hsq (by rw [hsqrt, hm_sq])

private lemma two_mul_card_PSet (r : ℕ) :
    2 * (PSet r).card =
      (QSet r).card + if (24 * r + 1).sqrt ^ 2 = 24 * r + 1 then 1 else 0 := by
  let P0 := (PSet r).filter (fun yz => yz.1 = 0)
  let PPos := (PSet r).filter (fun yz => ¬ yz.1 = 0)
  let Q0 := (QSet r).filter (fun vz => vz.1 = 0)
  let QNz := (QSet r).filter (fun vz => ¬ vz.1 = 0)
  have hP_split : P0.card + PPos.card = (PSet r).card := card_filter_add_not (PSet r) _
  have hQ_split : Q0.card + QNz.card = (QSet r).card := card_filter_add_not (QSet r) _
  have hQ0_eq : Q0.card = P0.card := by
    refine Finset.card_bij' (fun vz _ => (0, vz.2)) (fun yz _ => (0, yz.2)) ?_ ?_ ?_ ?_
    · rintro ⟨v, z⟩ hmem
      simp only [Q0, P0, Finset.mem_filter, mem_QSet, mem_PSet] at hmem ⊢
      rcases hmem with ⟨hvz, rfl⟩
      exact ⟨hvz, trivial⟩
    · rintro ⟨y, z⟩ hmem
      simp only [Q0, P0, Finset.mem_filter, mem_QSet, mem_PSet] at hmem ⊢
      rcases hmem with ⟨hyz, rfl⟩
      exact ⟨hyz, trivial⟩
    · rintro ⟨v, z⟩ hmem
      simp only [Q0, Finset.mem_filter] at hmem
      ext <;> simp [hmem.2]
    · rintro ⟨y, z⟩ hmem
      simp only [P0, Finset.mem_filter] at hmem
      ext <;> simp [hmem.2]
  have hQNz_eq : QNz.card = 2 * PPos.card := by
    let ψ₁ : ℕ × ℤ → ℤ × ℤ := fun yz => ((yz.1 : ℤ), yz.2)
    let ψ₂ : ℕ × ℤ → ℤ × ℤ := fun yz => (-(yz.1 : ℤ), yz.2)
    have hinj₁ : Function.Injective ψ₁ := by
      rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h
      dsimp [ψ₁] at h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    have hinj₂ : Function.Injective ψ₂ := by
      rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h
      dsimp [ψ₂] at h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    have hdisj : Disjoint (PPos.image ψ₁) (PPos.image ψ₂) := by
      rw [Finset.disjoint_left]
      rintro _ h₁ h₂
      obtain ⟨⟨y₁, z₁⟩, hy₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨y₂, z₂⟩, _, heq⟩ := Finset.mem_image.mp h₂
      simp only [PPos, Finset.mem_filter] at hy₁
      dsimp [ψ₁, ψ₂] at heq
      rw [Prod.mk.injEq] at heq
      omega
    have hunion : PPos.image ψ₁ ∪ PPos.image ψ₂ = QNz := by
      ext ⟨v, z⟩
      simp only [Finset.mem_union, Finset.mem_image, PPos, QNz, Finset.mem_filter, mem_PSet, mem_QSet]
      constructor
      · rintro (⟨⟨y, z'⟩, ⟨hyz, hy_ne⟩, heq⟩ | ⟨⟨y, z'⟩, ⟨hyz, hy_ne⟩, heq⟩)
        · dsimp [ψ₁] at heq hyz hy_ne
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨hyz, by omega⟩
        · dsimp [ψ₂] at heq hyz hy_ne
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨by simpa using hyz, by omega⟩
      · rintro ⟨hvz, hv_ne⟩
        rcases lt_or_gt_of_ne hv_ne with hneg | hpos
        · right
          refine ⟨(v.natAbs, z), ⟨?_, by omega⟩, ?_⟩
          · dsimp
            rw [Int.natAbs_sq]
            exact hvz
          · dsimp [ψ₂]; ext <;> omega
        · left
          refine ⟨(v.natAbs, z), ⟨?_, by omega⟩, ?_⟩
          · dsimp
            rw [Int.natAbs_sq]
            exact hvz
          · dsimp [ψ₁]; ext <;> omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂, two_mul]
  rw [← card_PSet_y_zero r]
  change 2 * (PSet r).card = (QSet r).card + P0.card
  omega

private lemma card_PSet_z_zero (r : ℕ) :
    ((PSet r).filter (fun yz => yz.2 = 0)).card =
      if r.sqrt ^ 2 = r then 1 else 0 := by
  split_ifs with hsq
  · have heq : (PSet r).filter (fun yz => yz.2 = 0) = {(r.sqrt, 0)} := by
      ext ⟨y, z⟩
      rw [Finset.mem_filter, mem_PSet, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hyz, rfl⟩
        simp at hyz
        have hy2 : y ^ 2 = r := by exact_mod_cast hyz
        have hy_eq : y = r.sqrt := by rw [← hy2, sq, Nat.sqrt_eq]
        exact ⟨hy_eq, rfl⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        simp
        exact_mod_cast hsq
    rw [heq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨y, z⟩ hmem
    rw [Finset.mem_filter, mem_PSet] at hmem
    rcases hmem with ⟨hyz, rfl⟩
    simp at hyz
    have hy2 : y ^ 2 = r := by exact_mod_cast hyz
    have hsqrt : r.sqrt = y := by rw [← hy2, sq, Nat.sqrt_eq]
    exact hsq (by rw [hsqrt, hy2])

end OeisA262816R1H1

open OeisA262816R1H1 in
theorem OMA.solution : OMA.R_oeis_a262816_R1.H1 := by
  intro r N D
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hN_cop24 : Nat.Coprime N 24 := by
    dsimp [N]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 24 (24 * r + 1)]
    have hmod : (24 * r + 1) % 24 = 1 := by omega
    rw [hmod, Nat.gcd_one_left]
  have hN_cop6 : Nat.Coprime N 6 :=
    hN_cop24.coprime_dvd_right (by decide : 6 ∣ 24)
  have hcN : cMod3 N = 1 := by
    unfold cMod3
    have : N % 3 = 1 := by dsimp [N]; omega
    simp [this]
  have hT_eq : TSet N = repSet N := by
    rw [TSet, hcN, one_mul]
  have hg_eq : gSum N =
      2 * ((N.divisors.filter (fun d => d % 24 < 12)).card : ℤ) - (N.divisors.card : ℤ) := by
    unfold gSum
    have hcongr : ∑ d ∈ N.divisors, chi d =
        ∑ d ∈ N.divisors, (if d % 24 < 12 then (1 : ℤ) else -1) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ N := (Nat.mem_divisors.mp hd).1
      exact chi_eq_of_coprime24 (hN_cop24.coprime_dvd_left hd_dvd)
    rw [hcongr]
    let A := N.divisors.filter (fun d => d % 24 < 12)
    let B := N.divisors.filter (fun d => ¬ d % 24 < 12)
    have hcard_ab : A.card + B.card = N.divisors.card := card_filter_add_not N.divisors _
    have hsum_ab : (∑ d ∈ A, (if d % 24 < 12 then (1 : ℤ) else -1)) +
        (∑ d ∈ B, (if d % 24 < 12 then (1 : ℤ) else -1)) =
        ∑ d ∈ N.divisors, (if d % 24 < 12 then (1 : ℤ) else -1) :=
      Finset.sum_filter_add_sum_filter_not N.divisors (fun d => d % 24 < 12) _
    have hsumA : ∑ d ∈ A, (if d % 24 < 12 then (1 : ℤ) else -1) = (A.card : ℤ) := by
      calc ∑ d ∈ A, (if d % 24 < 12 then (1 : ℤ) else -1)
          = ∑ _ ∈ A, (1 : ℤ) := Finset.sum_congr rfl fun d hd => if_pos (Finset.mem_filter.mp hd).2
        _ = (A.card : ℤ) := by simp
    have hsumB : ∑ d ∈ B, (if d % 24 < 12 then (1 : ℤ) else -1) = -(B.card : ℤ) := by
      calc ∑ d ∈ B, (if d % 24 < 12 then (1 : ℤ) else -1)
          = ∑ _ ∈ B, (-1 : ℤ) := Finset.sum_congr rfl fun d hd => if_neg (Finset.mem_filter.mp hd).2
        _ = -(B.card : ℤ) := by simp
    rw [hsumA, hsumB] at hsum_ab
    change _ = 2 * (A.card : ℤ) - (N.divisors.card : ℤ)
    omega
  have hrep_g : ((repSet N).card : ℤ) = 2 * gSum N := by
    rw [← hT_eq]
    exact card_TSet_eq_two_mul_gSum N hN_pos hN_cop6
  have hD_eq_Q : (QSet r).card = D := by
    have hrep_Q : (repSet N).card = 2 * (QSet r).card := card_repSet_24r_add_1 r
    dsimp [D]
    omega
  have hP_card : (PSet r).card = (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 := by
    have h2P := two_mul_card_PSet r
    change 2 * (PSet r).card = (QSet r).card + (if N.sqrt ^ 2 = N then 1 else 0) at h2P
    rw [hD_eq_Q] at h2P
    omega
  let PNz := (PSet r).filter (fun yz => yz.2 ≠ 0)
  let PZ0 := (PSet r).filter (fun yz => ¬ yz.2 ≠ 0)
  have hPZ_split : PNz.card + PZ0.card = (PSet r).card := card_filter_add_not (PSet r) _
  have hPZ0_eq : PZ0 = (PSet r).filter (fun yz => yz.2 = 0) := by
    ext yz
    simp [PZ0]
  have hPZ0_card : PZ0.card = if r.sqrt ^ 2 = r then 1 else 0 := by
    rw [hPZ0_eq, card_PSet_z_zero]
  have hset_eq : {yz : ℕ × ℤ | yz.2 ≠ 0 ∧
      (yz.1 : ℤ) ^ 2 + yz.2 * (3 * yz.2 - 1) / 2 = (r : ℤ)} = (PNz : Set (ℕ × ℤ)) := by
    ext yz
    simp [PNz, mem_PSet, and_comm]
  rw [hset_eq, Set.ncard_coe_finset]
  omega
