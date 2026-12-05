import OMAStatements.S_oeis_a223942

-- Credit: @GearoidDC
-- Agent: codex

namespace OMA.R_oeis_a223942_R2

def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 2791 →
  ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p

def H2 : Prop := ∀ p : ℕ, p.Prime → 2791 < p → ¬ (p / 2).Prime →
  ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p

/-- Least positive escape from the subgroup defined by x^e = 1.
The Euclidean division argument gives q(q-1) ≤ p. -/
theorem small_prime_outside_power_kernel {p e : ℕ} (hp : p.Prime)
    (hex : ∃ n : ℕ, 0 < n ∧ n < p ∧ (n : ZMod p) ^ e ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (q : ZMod p) ^ e ≠ 1 ∧ q * (q - 1) ≤ p := by
  classical
  let q := Nat.find hex
  obtain ⟨hq0, hqp, hbad⟩ := Nat.find_spec hex
  change 0 < q at hq0
  change q < p at hqp
  change (q : ZMod p) ^ e ≠ 1 at hbad
  have hq2 : 2 ≤ q := by
    by_contra! h
    have h1 : q = 1 := by omega
    simp [h1] at hbad
  have good (m : ℕ) (hm : 0 < m) (hmq : m < q) : (m : ZMod p) ^ e = 1 := by
    by_contra h
    exact Nat.find_min hex hmq ⟨hm, hmq.trans hqp, h⟩
  have hprime : q.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨hq2, ?_⟩
    rintro a ha haq ⟨b, hb⟩
    have hb0 : 0 < b := by by_contra! hz; simp_all
    have hbq : b < q := by nlinarith
    apply hbad
    rw [hb, Nat.cast_mul, mul_pow, good a (by omega) haq, good b hb0 hbq, one_mul]
  refine ⟨q, hprime, hqp, hbad, ?_⟩
  have hrlt := Nat.mod_lt p hq0
  have hrpos : 0 < p % q := by
    by_contra! hz
    have hd := Nat.dvd_of_mod_eq_zero (by omega : p % q = 0)
    exact (ne_of_lt hqp) ((Nat.prime_dvd_prime_iff_eq hprime hp).mp hd)
  let t := p / q + 1
  let b := q - p % q
  have hb : 0 < b := by dsimp [b]; omega
  have hbq : b < q := by dsimp [b]; omega
  have hdiv := Nat.mod_add_div p q
  have hprod : q * t = p + b := by dsimp [t,b]; rw [Nat.mul_add, Nat.mul_one]; omega
  have ht : q ≤ t := by
    by_contra! h
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hprod
    push_cast at hc
    simp only [ZMod.natCast_self, zero_add] at hc
    have hz := congrArg (fun z : ZMod p => z ^ e) hc
    simp only [mul_pow, good t (Nat.succ_pos _) h, mul_one, good b hb hbq] at hz
    exact hbad hz
  have hle : q - 1 ≤ p / q := by dsimp [t] at ht; omega
  exact (Nat.mul_le_mul_left q hle).trans (by omega)

/-- For p = 2r+1 with odd prime r a nonresidue other than -1 generates the unit group. -/
theorem safe_prime_root {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hpr : p = 2 * r + 1) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 2 * p := by
  let : Fact p.Prime := ⟨hp⟩
  have hr0 := hr.two_le
  have hp0 := hp.two_le
  have hpm : p - 1 = 2 * r := by omega
  have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hneq : (-1 : ZMod p) ≠ 1 := by
    intro he
    have hc : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hc
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have escape : ∃ n : ℕ, 0 < n ∧ n < p ∧ (n : ZMod p) ^ r ≠ 1 :=
    ⟨p - 1, by omega, by omega, by rw [hneg, (hr.odd_of_ne_two hr2).neg_one_pow]; exact hneq⟩
  obtain ⟨q, hq, hqp, he, hb⟩ := small_prime_outside_power_kernel hp escape
  have hq0 := hq.two_le
  have hmul : q * (q - 1) + q = q ^ 2 := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ q)
    nlinarith only [congrArg (fun n => q * n) this]
  have hs : q + 1 < p := by
    by_contra! h
    have h3 : 3 ≤ q - 1 := by omega
    have hle := (Nat.mul_le_mul_left q h3).trans hb
    omega
  have hn : (q : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff q p).mp h
    have := Nat.le_of_dvd hq.pos hd
    omega
  refine ⟨q, hq, hqp, orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one hn) ?_, by nlinarith⟩
  intro l hl hd
  rw [hpm] at hd ⊢
  rcases hl.dvd_mul.mp hd with hl2 | hlr
  · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hl2
    subst l
    simpa using he
  · have := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr
    subst l
    rw [Nat.mul_div_cancel _ hr.pos]
    intro h
    rcases sq_eq_one_iff.mp h with h | h
    · have h' : (q : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
      have hm := (ZMod.natCast_eq_natCast_iff' q 1 p).mp h'
      simp [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
      omega
    · have h' : ((q + 1 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; simp
      have hd' := (ZMod.natCast_eq_zero_iff (q+1) p).mp h'
      have := Nat.le_of_dvd (by omega : 0 < q + 1) hd'
      omega


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223942.main := by
  intro hsmall hlarge p hp
  have h : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p := by
    by_cases hcut : p ≤ 2791
    · exact hsmall p hp hcut
    · by_cases hr : (p / 2).Prime
      · have ho := hp.eq_two_or_odd
        have heq : p = 2 * (p / 2) + 1 := by omega
        obtain ⟨q, hq, hlt, horder, hb⟩ := safe_prime_root hp hr (by omega) heq
        exact ⟨q, hq, hlt.ne, horder, by omega⟩
      · exact hlarge p hp (by omega) hr
  obtain ⟨q, hq, hne, hord, hb⟩ := h
  let : Fact q.Prime := ⟨hq⟩
  have hn : ¬ q ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  refine ⟨q, hq, ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hn dvd_rfl ?_, hb⟩
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp, ← orderOf_units,
      ZMod.coe_unitOfCoprime, hord]

end OMA.R_oeis_a223942_R2
