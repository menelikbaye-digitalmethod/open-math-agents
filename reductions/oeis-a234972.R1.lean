import OMAStatements.S_oeis_a234972

/-!
Reduction of the prime-exponent Mersenne primitive-root conjecture in A234972.
For prime q with q - 1 a power of two, the exponent 2 works. When (q - 1)/2
is prime and q > 7, exponent 2 fails and exponent 3 works exactly in three
residue classes modulo 7. The remaining safe primes require only a nonsquare.
Source: https://oeis.org/A234972
Credit: @speech115
-/

namespace OMA.R_oeis_a234972_R1

theorem safe_test {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (x : ZMod q) (hne : x ≠ -1) :
    IsPrimitiveRoot x (q-1) ↔ ¬ IsSquare x := by
  have hr0 := hr.pos
  have hqr : q/2 = r := by omega
  have horder : q-1 = 2*r := by omega
  constructor
  · intro h hs
    have hx : x ≠ 0 := by
      rintro rfl
      have he := h.pow_eq_one
      simp [zero_pow (by omega : q-1 ≠ 0)] at he
    have eq := (ZMod.euler_criterion q hx).mp hs
    rw [hqr] at eq
    have div := h.dvd_of_pow_eq_one r eq
    have := Nat.le_of_dvd hr0 div
    omega
  · intro hs
    have hx : x ≠ 0 := by rintro rfl; exact hs IsSquare.zero
    have hx1 : x ≠ 1 := by rintro rfl; exact hs IsSquare.one
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx)
    intro d hd hdiv
    rw [horder] at hdiv ⊢
    rcases hd.dvd_mul.mp hdiv with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h
      subst d
      simpa [hqr] using mt (ZMod.euler_criterion q hx).mpr hs
    · have := (Nat.prime_dvd_prime_iff_eq hd hr).mp h
      subst d
      simpa [Nat.mul_div_cancel _ hr0, sq_eq_one_iff] using
        (show ¬ (x = 1 ∨ x = -1) from fun h => h.elim hx1 hne)

theorem mersenne_safe {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1) (p : ℕ) :
    IsPrimitiveRoot ((2^p-1 : ℕ) : ZMod q) (q-1) ↔ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q) := by
  apply safe_test hr hq
  have hq5 := hr.two_le
  have hn : ¬q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have h2 : (2 : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr hn
  rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact fun h => pow_ne_zero p h2 (by linear_combination h)

private theorem finiteCheck : ∀ a : ZMod 7, IsSquare a ↔
    a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by
  change ∀ a : ZMod 7, (∃ y, a = y*y) ↔ _
  decide +kernel

theorem exponent_three_iff {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) : IsPrimitiveRoot ((2^3-1 : ℕ) : ZMod q) (q-1) ↔
      q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [mersenne_safe hr hq]
  change ¬IsSquare ((7 : ℕ) : ZMod q) ↔ _
  have odd := hr.eq_two_or_odd
  have hmod : q % 4 = 3 := by omega
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hmod (by decide : 7%4=3) (by omega),
    not_not]
  rw [finiteCheck, ZMod.val_natCast]
  have no7 : ¬7 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) (Fact.out : q.Prime)).mp h
    omega
  have hmod7 : q % 7 ≠ 0 := fun h => no7 (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem mod_three_nonsquare (q : ℕ) (hq : q%3 = 2) : ¬ IsSquare (q : ZMod 3) := by
  have table : ∀ a : ZMod 3, a.val = 2 → ¬ ∃ y, a = y*y := by decide +kernel
  exact table _ (by simpa [ZMod.val_natCast] using hq)

private theorem prime_not_multiple_three {q : ℕ} (hq : q.Prime) (h : 3 < q) : ¬3 ∣ q := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
  omega

theorem exponent_two_fails_safe {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) : ¬ IsPrimitiveRoot ((2^2-1 : ℕ) : ZMod q) (q-1) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [mersenne_safe hr hq, not_not]
  change IsSquare ((3 : ℕ) : ZMod q)
  have odd := hr.eq_two_or_odd
  have h4 : q%4 = 3 := by omega
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by decide : 3%4=3) (by omega)).mpr
  apply mod_three_nonsquare
  have h₁ := prime_not_multiple_three hr (by omega : 3 < r)
  have h₂ := prime_not_multiple_three (Fact.out : q.Prime) (by omega : 3 < q)
  omega

/-- In the power-of-two case the exponent 2 alone suffices. -/
theorem fermat_witness {q t : ℕ} [Fact q.Prime] (hq : q = 2^t+1) (large : 5 ≤ q) :
    IsPrimitiveRoot ((2^2-1 : ℕ) : ZMod q) (q-1) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hfour : 4 ∣ 2^t := pow_dvd_pow 2 ht
  have h4 : q%4 = 1 := by omega
  have nd := prime_not_multiple_three (Fact.out : q.Prime) (by omega : 3 < q)
  have np : ¬3 ∣ 2^t := fun hd =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have ns : ¬IsSquare ((3 : ℕ) : ZMod q) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2)]
    exact mod_three_nonsquare q (by omega)
  change IsPrimitiveRoot ((3 : ℕ) : ZMod q) (q-1)
  have hn : (3 : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff 3 q).not.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hn)
  intro d hd hdiv
  rw [show q-1 = 2^t by omega] at hdiv
  have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow hdiv)
  subst d
  rw [show (q-1)/2 = q/2 by omega]
  exact mt (ZMod.euler_criterion q hn).mpr ns

private theorem three_nonsquare_seven : ¬ IsSquare (3 : ZMod 7) := by
  change ¬ ∃ y : ZMod 7, 3 = y*y
  decide +kernel

/-- A quadratic nonresidue suffices for the remaining safe primes. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q = 2*r+1 → 7 < q →
    q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

/-- For other primes whose predecessor has an odd prime factor, it suffices to
exclude the subgroups of prime index by modular exponentiation. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → (∀ t : ℕ, q ≠ 2^t+1) → ¬ ((q-1)/2).Prime →
    ∃ p : ℕ, p.Prime ∧ p < q ∧
      let x : ZMod q := ((2^p-1 : ℕ) : ZMod q)
      x ≠ 0 ∧ ∀ d : ℕ, d.Prime → d ∣ q-1 → x^((q-1)/d) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234972.main := by
  intro h₁ h₂ q hq large
  let : Fact q.Prime := ⟨hq⟩
  by_cases hf : ∃ t : ℕ, q = 2^t+1
  · obtain ⟨t, ht⟩ := hf
    exact ⟨2, Nat.prime_two, by omega, fermat_witness ht large⟩
  have odd := hq.eq_two_or_odd
  have shape : q = 2*((q-1)/2)+1 := by omega
  by_cases hr : ((q-1)/2).Prime
  · by_cases hsmall : q ≤ 7
    · have ne5 : q ≠ 5 := fun h => hf ⟨2, by omega⟩
      have eq7 : q = 7 := by omega
      subst q
      refine ⟨2, Nat.prime_two, by decide, (mersenne_safe Nat.prime_three (by decide) 2).mpr ?_⟩
      exact three_nonsquare_seven
    · by_cases good : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4
      · exact ⟨3, Nat.prime_three, by omega, (exponent_three_iff hr shape (by omega)).mpr good⟩
      · obtain ⟨p, hp, hpq, hn⟩ := h₁ q _ hq hr shape (by omega) (by tauto) (by tauto) (by tauto)
        exact ⟨p, hp, hpq, (mersenne_safe hr shape p).mpr hn⟩
  · obtain ⟨p, hp, hpq, hx, hd⟩ := h₂ q hq large (fun t ht => hf ⟨t, ht⟩) hr
    exact ⟨p, hp, hpq, IsPrimitiveRoot.iff_orderOf.mpr
      (orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx) hd)⟩

end OMA.R_oeis_a234972_R1
