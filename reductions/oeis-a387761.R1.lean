import OMAStatements.S_oeis_a387761

/-!
For OEIS A387761, a twin center 64 * 3^k must have exponent coprime to 6:
the lower neighbor otherwise factors as a difference of squares or cubes.
The two remaining twists are 3*x^6 and 243*x^6, where x = 2*3^t.
A table of proper divisors settles the finite prefix. For larger exponents,
five periodic divisor tests leave 324 of the 2640 exponent classes.
The even-exponent observation and the two known pairs are in Ken Clements's
OEIS entry. The certificates below use divisibility for entire progressions.
-/
namespace OMA.R_oeis_a387761_R1

def H1 : Prop :=
  ∀ t : ℕ, let k := 6*t+1
    let x := 2*3^t
    226 < k → k % 5 ≠ 3 → k % 11 ≠ 2 → k % 10 ≠ 9 → k % 22 ≠ 21 → k % 8 ≠ 1 →
    (3*x^6-1).Prime → ¬ (3*x^6+1).Prime

def H2 : Prop :=
  ∀ t : ℕ, let k := 6*t+5
    let x := 2*3^t
    226 < k → k % 5 ≠ 3 → k % 11 ≠ 2 → k % 10 ≠ 9 → k % 22 ≠ 21 → k % 8 ≠ 1 →
    (243*x^6-1).Prime → ¬ (243*x^6+1).Prime


theorem divides_neighbor {z q : ℕ} (hq : 1 < q) (large : q+1 < z)
    (h : z%q=1 ∨ z%q=q-1) : ¬ ((z-1).Prime ∧ (z+1).Prime) := by
  rintro ⟨minus, plus⟩
  rcases h with h | h
  · have dvd : q ∣ z-1 := by
      apply (Nat.modEq_iff_dvd' (by omega)).mp
      change 1%q=z%q
      rw [Nat.mod_eq_of_lt hq,h]
    rcases (Nat.dvd_prime minus).mp dvd with e | e <;> omega
  · have dvd : q ∣ z+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,h,Nat.mod_eq_of_lt hq,Nat.sub_add_cancel (by omega),Nat.mod_self]
    rcases (Nat.dvd_prime plus).mp dvd with e | e <;> omega

private theorem period_exclude {k d r q : ℕ} (hr : k%d=r)
    (period : 3^d ≡ 1 [MOD q]) (res : (64*3^r)%q=1 ∨ (64*3^r)%q=q-1)
    (hq : 1<q) (big : q+1 < 64*3^k) :
    ¬ ((64*3^k-1).Prime ∧ (64*3^k+1).Prime) := by
  have per := ((period.pow (k/d)).mul_right (3^(k%d))).mul_left 64
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul, hr] at per
  change (64*3^k)%q = (64*3^r)%q at per
  apply divides_neighbor hq big
  rwa [per]

private theorem primitive {k : ℕ} (hp : (64*3^k-1).Prime) : k%2≠0 ∧ k%3≠0 := by
  constructor
  · intro he
    let a := 8*3^(k/2)
    have ha : 1 < a-1 := by dsimp [a]; have := Nat.one_le_pow (k/2) 3 (by decide); omega
    have hc : 64*3^k = a^2 := by
      conv_lhs => rw [show k= (k/2)*2 by omega, pow_mul]
      dsimp [a]; ring
    have fac : a^2-1 = (a-1)*(a+1) := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
      rw [hb]; simp only [Nat.succ_sub_one]
      have z : b.succ^2 = b*(b.succ+1)+1 := by simp only [Nat.succ_eq_add_one]; ring
      omega
    rw [hc,fac] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp
  · intro he
    let a := 4*3^(k/3)
    have ha : 1 < a-1 := by dsimp [a]; have := Nat.one_le_pow (k/3) 3 (by decide); omega
    have hc : 64*3^k = a^3 := by
      conv_lhs => rw [show k= (k/3)*3 by omega, pow_mul]
      dsimp [a]; ring
    have fac : a^3-1 = (a-1)*(a^2+a+1) := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
      rw [hb]; simp only [Nat.succ_sub_one]
      have z : b.succ^3 = b*(b.succ^2+b.succ+1)+1 := by simp only [Nat.succ_eq_add_one]; ring
      omega
    rw [hc,fac] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp

private theorem small_cases {k : ℕ} (hk : k ≤ 226) (pr : k%2≠0 ∧ k%3≠0)
    (tw : (64*3^k-1).Prime ∧ (64*3^k+1).Prime) : k=1 ∨ k=7 := by
  let factors : Array ℕ := #[0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0, 839, 0, 11, 0, 0, 0, 83, 0, 61, 0, 0, 0, 11, 0, 193, 0, 0, 0, 61, 0, 167, 0, 0, 0, 23, 0, 59, 0, 0, 0, 193, 0, 11, 0, 0, 0, 1117, 0, 61, 0, 0, 0, 11, 0, 151, 0, 0, 0, 47, 0, 7177, 0, 0, 0, 67, 0, 991, 0, 0, 0, 419, 0, 11, 0, 0, 0, 1321, 0, 23, 0, 0, 0, 11, 0, 727, 0, 0, 0, 61, 0, 245149, 0, 0, 0, 59, 0, 193, 0, 0, 0, 23, 0, 11, 0, 0, 0, 103, 0, 61, 0, 0, 0, 11, 0, 107, 0, 0, 0, 61, 0, 193, 0, 0, 0, 3373, 0, 1451, 0, 0, 0, 67, 0, 11, 0, 0, 0, 193, 0, 61, 0, 0, 0, 11, 0, 23, 0, 0, 0, 61, 0, 47, 0, 0, 0, 151, 0, 131, 0, 0, 0, 193, 0, 11, 0, 0, 0, 23, 0, 61, 0, 0, 0, 11, 0, 67, 0, 0, 0, 61, 0, 83, 0, 0, 0, 193, 0, 1321, 0, 0, 0, 191, 0, 11, 0, 0, 0, 47, 0, 61, 0, 0, 0, 11, 0, 151, 0, 0, 0, 61, 0, 23, 0, 0, 0, 5471, 0, 193, 0, 0, 0, 107, 0, 11, 0, 0, 0]

  have cert : ∀ i : Fin 227, let n := i.val
    let q := factors[n]!
    n%2=0 ∨ n%3=0 ∨ n=1 ∨ n=7 ∨
      (1<q ∧ q+1<64*3^n ∧ ((64*3^n)%q=1 ∨ (64*3^n)%q=q-1)) := by
    decide +kernel
  have hz := cert ⟨k,by omega⟩
  dsimp only at hz
  rcases hz with e|e|e|e|⟨hq,large,factor⟩
  · exact False.elim (pr.1 e)
  · exact False.elim (pr.2 e)
  · exact Or.inl e
  · exact Or.inr e
  · exact False.elim (divides_neighbor hq large factor tw)

private theorem no_eighth {k : ℕ} (a : k%16≠1) (b : k%16≠9) : k%8≠1 := by omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387761.main := by
  intro u v k hk
  change ((64*3^k-1).Prime ∧ (64*3^k+1).Prime) ↔ _
  constructor
  · intro tw
    obtain pr := primitive tw.1
    by_cases small : k ≤ 226
    · exact small_cases small pr tw
    have split : k = 6*(k/6)+1 ∨ k = 6*(k/6)+5 := by omega
    have big : 193+1 < 64*3^k := by
      have := Nat.pow_le_pow_right (n:=3) (by decide) (show 2 ≤ k by omega)
      omega
    have no5_3 : k%5 ≠ 3 := fun eq => period_exclude (q:=11) eq (by decide) (by decide) (by decide) (lt_of_le_of_lt (by decide : 11+1 ≤ 194) big) tw
    have no11_2 : k%11 ≠ 2 := fun eq => period_exclude (q:=23) eq (by decide) (by decide) (by decide) (lt_of_le_of_lt (by decide : 23+1 ≤ 194) big) tw
    have no10_9 : k%10 ≠ 9 := fun eq => period_exclude (q:=61) eq (by decide) (by decide) (by decide) (lt_of_le_of_lt (by decide : 61+1 ≤ 194) big) tw
    have no22_21 : k%22 ≠ 21 := fun eq => period_exclude (q:=67) eq (by decide) (by decide) (by decide) (lt_of_le_of_lt (by decide : 67+1 ≤ 194) big) tw
    have no16_1 : k%16 ≠ 1 := fun eq => period_exclude (q:=193) eq (by decide) (by decide) (by decide) (lt_of_le_of_lt (by decide : 193+1 ≤ 194) big) tw
    have no16_9 : k%16 ≠ 9 := fun eq => period_exclude (q:=193) eq (by decide) (by decide) (by decide) (lt_of_le_of_lt (by decide : 193+1 ≤ 194) big) tw

    have no8 : k%8 ≠ 1 := no_eighth no16_1 no16_9
    rcases split with eq|eq
    · have center : 64*3^k = 3*(2*3^(k/6))^6 := by
        conv_lhs => rw [eq, pow_add, Nat.mul_comm 6, pow_mul]
        ring
      rw [center] at tw
      have imp := u (k/6)
      dsimp only at imp
      rw [← eq] at imp
      exact False.elim (imp (Nat.lt_of_not_ge small) no5_3 no11_2 no10_9 no22_21 no8 tw.1 tw.2)
    · have center : 64*3^k = 243*(2*3^(k/6))^6 := by
        conv_lhs => rw [eq, pow_add, Nat.mul_comm 6, pow_mul]
        ring
      rw [center] at tw
      have imp := v (k/6)
      dsimp only at imp
      rw [← eq] at imp
      exact False.elim (imp (Nat.lt_of_not_ge small) no5_3 no11_2 no10_9 no22_21 no8 tw.1 tw.2)

  · rintro (rfl | rfl) <;> norm_num

end OMA.R_oeis_a387761_R1
