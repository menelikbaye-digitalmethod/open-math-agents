import OMAReductions.R_oeis_a230596_R1

/-! A reduction of the residue class 13 mod 15 in OEIS A230596.
For m = n − 1, completing the square gives a witness with x = 1 from
a second representation of 1 + 2m² by a² + 2b². When this integer is
composite, the lattice and factor arguments below produce that representation.
When it is prime the analogous argument for x = 3 works whenever 1 + 6(n − 3)²
is composite and the resulting summands can be put in the required order. The only troublesome
ordering has the other summand equal to 2, which forces 48(n − 5) + 1 to be square.
-/

namespace OMA.R_oeis_a230596_R1_H3_R1

/-- A short vector in the congruence lattice yields a factor of norm q. -/
private theorem small_norm_factor (S q : ℕ) (hq : q.Prime) (_ho : q % 2 = 1)
    (hdiv : (q : ℤ) ∣ 1 + 2 * (S : ℤ)^2) :
    ∃ u v : ℤ, u^2 + 2*v^2 = q ∧ (q : ℤ) ∣ (S : ℤ)*u-v := by
  let m := q.sqrt
  let _: NeZero q := ⟨hq.ne_zero⟩
  let f : Fin (m+1) × Fin (m+1) → ZMod q := fun z => z.2.val - (S : ZMod q)*z.1.val
  have hc : Fintype.card (ZMod q) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    simpa [m, sq] using Nat.lt_succ_sqrt' q
  obtain ⟨A, B, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let u : ℤ := (A.1.val : ℤ)-B.1.val
  let v : ℤ := (A.2.val : ℤ)-B.2.val
  have hv : (q : ℤ) ∣ (S : ℤ)*u-v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [u,v]
    change ((A.2.val : ZMod q)-S*A.1.val) = ((B.2.val : ZMod q)-S*B.1.val) at heq
    linear_combination -heq
  have hbound : ∀ (i j : Fin (m+1)), -(m : ℤ) ≤ (i.val : ℤ) - j.val ∧
      (i.val : ℤ) - j.val ≤ m := by
    intro i j
    have := i.isLt
    have := j.isLt
    omega
  obtain ⟨hul, huh⟩ := hbound A.1 B.1
  obtain ⟨hvl, hvh⟩ := hbound A.2 B.2
  change -(m : ℤ) ≤ u at hul
  change u ≤ (m : ℤ) at huh
  change -(m : ℤ) ≤ v at hvl
  change v ≤ (m : ℤ) at hvh
  have hm : m^2 < q := by
    have hle : m^2 ≤ q := by simpa [m, sq] using Nat.sqrt_le q
    refine lt_of_le_of_ne hle ?_
    intro h
    exact hq.not_isSquare ⟨m, by simpa [sq] using h.symm⟩
  have hmz : (m : ℤ)^2 < q := by exact_mod_cast hm
  have hupper : u^2 + 2*v^2 < 3*q := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-u by omega) (show 0 ≤ (m : ℤ)+u by omega),
      mul_nonneg (show 0 ≤ (m : ℤ)-v by omega) (show 0 ≤ (m : ℤ)+v by omega)]
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    obtain ⟨h1,h2⟩ := h
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · dsimp [u] at h1
      omega
    · dsimp [v] at h2
      omega
  have hpos : 0 < u^2 + 2*v^2 := by
    rcases hnonzero with hu | hv'
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [sq_pos_of_ne_zero hv', sq_nonneg u]
  obtain ⟨k, hk⟩ := hv
  obtain ⟨l, hl⟩ := hdiv
  have hL : (q : ℤ) ∣ u^2 + 2*v^2 := by
    refine ⟨l*u^2 - 2*k*(v+S*u), ?_⟩
    linear_combination u^2*hl - 2*(v+S*u)*hk
  obtain ⟨j, hj⟩ := hL
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hj1 : 0 < j := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hqpos.le h]
  have hj3 : j < 3 := by
    by_contra! h
    nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr h)]
  obtain hj' | hj' : j = 1 ∨ j = 2 := by omega
  · exact ⟨u,v, by simpa [hj'] using hj, ⟨k,hk⟩⟩
  · have hu2 : Even u := by
      have hh : Even (u^2) := ⟨(q : ℤ)-v^2, by rw [hj'] at hj; linarith⟩
      exact (Int.even_pow.mp hh).1
    obtain ⟨a, ha⟩ := hu2
    refine ⟨v, -a, ?_, ⟨a*l - (S : ℤ)*k, ?_⟩⟩
    · rw [hj', ha] at hj
      nlinarith
    · rw [ha] at hk
      linear_combination a*hl - (S : ℤ)*hk

/-- Conjugate one proper factor to obtain a second representation of the norm. -/
private theorem norm_factor_flip (S q : ℕ) (hq : q.Prime) (_hqodd : q % 2 = 1)
    (hproper : (q : ℤ) < 1 + 2 * (S : ℤ)^2)
    (hdiv : (q : ℤ) ∣ 1 + 2 * (S : ℤ)^2) (u v : ℤ)
    (hnorm : u^2 + 2*v^2 = q) (hroot : (q : ℤ) ∣ (S : ℤ)*u - v) :
    ∃ a b : ℤ, a^2 + 2*b^2 = 1 + 2*(S : ℤ)^2 ∧
      1 < a.natAbs ∧ b % 2 = (S : ℤ) % 2 ∧ a % 2 = 1 := by
  obtain ⟨e, he⟩ := hdiv
  obtain ⟨d, hd⟩ := hroot
  let c := u*e - 2*d*(S : ℤ)
  have hc : u + 2*v*(S : ℤ) = (q : ℤ)*c := by
    dsimp [c]
    linear_combination u*he - 2*(S : ℤ)*hd
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hreal : u*c - 2*v*d = 1 := by
    apply mul_left_cancel₀ hq0
    linear_combination -u*hc + 2*v*hd + hnorm
  have himag : u*d + v*c = (S : ℤ) := by
    apply mul_left_cancel₀ hq0
    linear_combination -u*hd - v*hc + (S : ℤ)*hnorm
  have hv : v ≠ 0 := by
    intro h
    rw [h] at hnorm
    have hpow : u ^ 2 = (q : ℤ) := by simpa using hnorm
    have hnat : u.natAbs ^ 2 = q := by
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hpow
    exact (Nat.Prime.not_prime_pow (x := u.natAbs) (by decide : 2 ≤ 2))
      (hnat ▸ hq)
  have hd0 : d ≠ 0 := by
    intro h
    have hunit : u*c = 1 := by simpa [h] using hreal
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with ⟨hu, hc'⟩ | ⟨hu, hc'⟩ <;>
      simp [h, hu, hc'] at himag <;>
      rw [hu] at hnorm <;> nlinarith
  let a := u*c + 2*v*d
  let b := u*d - v*c
  have ha : a = 1 + 4*(v*d) := by dsimp [a]; linarith only [hreal]
  have hb : b = (S : ℤ) - 2*(v*c) := by dsimp [b]; linarith only [himag]
  refine ⟨a, b, ?_, ?_, by omega, by omega⟩
  · change (u*c + 2*v*d)^2 + 2*(u*d-v*c)^2 = _
    calc
      _ = (u*c - 2*v*d)^2 + 2*(u*d+v*c)^2 := by ring
      _ = _ := by rw [hreal, himag]; ring
  · rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    have hne := mul_ne_zero hv hd0
    rcases le_total 0 a with hpos | hneg
    · rw [abs_of_nonneg hpos]
      omega
    · rw [abs_of_nonpos hneg]
      omega

private theorem norm_triangles (x A B m : ℕ) (hA : 1 < A)
    (hpar : A % 2 = 1 ∧ B % 2 = m % 2)
    (hN : A^2 + 2*x*B^2 = 1 + 2*x*m^2) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=m ∧ 2*(x*y*z) = t*(t+1) := by
  have hBm : B < m := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (2*x) (Nat.pow_le_pow_left h 2)
    nlinarith [Nat.mul_le_mul hA hA]
  let y := (m-B)/2
  let t := A/2
  have hm : m = 2*y+B := by dsimp [y]; omega
  have ha : A = 2*t+1 := by dsimp [t]; omega
  refine ⟨y,y+B,t,by omega,by omega,by omega,?_⟩
  rw [hm, ha] at hN
  nlinarith only [hN]

private theorem norm_six_parity (A B m : ℕ) (h : A^2+6*B^2 = 1+6*m^2) :
    A % 2 = 1 ∧ B % 2 = m % 2 := by
  have congr := congrArg (fun k : ℕ => k % 8) h
  have check : ∀ a b s : Fin 8, (a.val^2+6*b.val^2)%8 = (1+6*s.val^2)%8 →
      a.val%2=1 ∧ b.val%2=s.val%2 := by decide
  have modded : ((A%8)^2+6*(B%8)^2)%8 = (1+6*(m%8)^2)%8 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod A, Nat.pow_mod B, Nat.pow_mod m,
      Nat.mod_mod] using congr
  have hc := check ⟨A%8,by omega⟩ ⟨B%8,by omega⟩ ⟨m%8,by omega⟩ modded
  dsimp at hc
  omega

private theorem nat_abs_mod_two (z : ℤ) : (z.natAbs : ℤ) % 2 = z % 2 := by
  cases z <;> simp <;> omega

private theorem norm_to_nat (S : ℕ) (a b : ℤ)
    (h : a^2+2*b^2=1+2*(S:ℤ)^2) :
    a.natAbs^2+2*b.natAbs^2=1+2*S^2 := by
  have ha := Int.natAbs_pow_two a
  have hb := Int.natAbs_pow_two b
  exact_mod_cast (show (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2 = 1+2*(S:ℤ)^2 by
    simpa only [ha, hb] using h)

private theorem assemble_three {n y z t : ℕ} (hn : 13 ≤ n) (hy : 0 < y)
    (hyz : y ≤ z) (hsum : 3 + y + z = n) (hprod : 2 * (3 * y * z) = t * (t + 1))
    (hns : ¬ IsSquare (48 * (n - 5) + 1)) :
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2 := by
  have htri : 3 * y * z = t * (t + 1) / 2 := by rw [← hprod]; omega
  by_cases h₁ : y = 1
  · subst y
    refine ⟨1, 3, z, 3, t, by decide, by decide, by omega, by omega, ?_, by decide,
      by decide, by decide⟩
    simpa using htri
  by_cases h₂ : y = 2
  · subst y
    exfalso
    apply hns
    refine ⟨2 * t + 1, ?_⟩
    have hz : n - 5 = z := by omega
    rw [hz]
    nlinarith [hprod]
  exact ⟨3, y, z, 5, t, by decide, by omega, hyz, hsum, htri, by decide, by decide, by decide⟩

private theorem composite_witness (m : ℕ) (hm : 0 < m) (hc : ¬ (1+2*m^2).Prime) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=m ∧ 2*(1*y*z) = t*(t+1) := by
  let N := 1+2*m^2
  let q := N.minFac
  have hN : 2 ≤ N := by dsimp [N]; nlinarith [Nat.mul_le_mul hm hm]
  have hp : q.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hlt : q < N := (Nat.not_prime_iff_minFac_lt hN).mp hc
  have hdiv : q ∣ 1+2*m^2 := Nat.minFac_dvd N
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · rw [h] at hdiv
      omega
    · omega
  have hz : (q : ℤ) ∣ 1+2*(m:ℤ)^2 := by exact_mod_cast hdiv
  obtain ⟨u,v,hq,hr⟩ := small_norm_factor m q hp hodd hz
  have hzlt : (q : ℤ) < 1+2*(m:ℤ)^2 := by exact_mod_cast (show q < 1+2*m^2 from hlt)
  obtain ⟨a,b,heq,ha,hb,ha'⟩ := norm_factor_flip m q hp hodd hzlt hz u v hq hr
  have ha2 : a.natAbs % 2 = 1 := by exact_mod_cast (nat_abs_mod_two a).trans ha'
  have hb2 : b.natAbs % 2 = m % 2 := by exact_mod_cast (nat_abs_mod_two b).trans hb
  apply norm_triangles 1 a.natAbs b.natAbs m ha ⟨ha2, hb2⟩
  simpa using norm_to_nat m a b heq

private theorem small_six_norm_factor (S q : ℕ) (hq : q.Prime)
    (hdiv : (q : ℤ) ∣ 1 + 6 * (S : ℤ)^2) :
    ∃ k u v : ℤ, (k = 1 ∨ k = 2 ∨ k = 3) ∧ u^2 + 6*v^2 = k*(q : ℤ) ∧ (q : ℤ) ∣ (S : ℤ)*u-v := by
  let m := (2*q).sqrt
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let f : Fin (m+1) × Fin (m/2+1) → ZMod q := fun z => z.2.val - (S : ZMod q)*z.1.val
  have hmplus := Nat.lt_succ_sqrt' (2*q)
  change 2*q < (m+1)^2 at hmplus
  have hhalf : m+1 ≤ 2*(m/2+1) := by omega
  have hcard : q < (m+1)*(m/2+1) := by
    nlinarith only [hmplus, Nat.mul_le_mul_left (m+1) hhalf]
  have hc : Fintype.card (ZMod q) < Fintype.card (Fin (m+1) × Fin (m/2+1)) := by
    simpa using hcard
  obtain ⟨A, B, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let u : ℤ := (A.1.val : ℤ)-B.1.val
  let v : ℤ := (A.2.val : ℤ)-B.2.val
  have hv : (q : ℤ) ∣ (S : ℤ)*u-v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [u,v]
    change ((A.2.val : ZMod q)-S*A.1.val) = ((B.2.val : ZMod q)-S*B.1.val) at heq
    linear_combination -heq
  have hbound : ∀ (b : ℕ) (i j : Fin (b+1)), -(b : ℤ) ≤ (i.val : ℤ) - j.val ∧
      (i.val : ℤ) - j.val ≤ b := by
    intro b i j
    have := i.isLt
    have := j.isLt
    omega
  obtain ⟨hul, huh⟩ := hbound _ A.1 B.1
  obtain ⟨hvl, hvh⟩ := hbound _ A.2 B.2
  change -(m : ℤ) ≤ u at hul
  change u ≤ (m : ℤ) at huh
  change -((m/2 : ℕ) : ℤ) ≤ v at hvl
  change v ≤ ((m/2 : ℕ) : ℤ) at hvh
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hdiv
    omega
  obtain ⟨o, ho⟩ := hq.odd_of_ne_two hq2
  have hm : (m : ℤ)^2 < 2*(q : ℤ) := by
    have hle : m^2 ≤ 2*q := by simpa [m, sq] using Nat.sqrt_le (2*q)
    have hlez : (m : ℤ)^2 ≤ 2*(q : ℤ) := by exact_mod_cast hle
    refine lt_of_le_of_ne hlez ?_
    intro h
    have heven : Even ((m : ℤ)^2) := ⟨q, by linarith only [h]⟩
    obtain ⟨z, hz⟩ := (Int.even_pow.mp heven).1
    rw [hz] at h
    ring_nf at h
    omega
  have hv2l : -(m : ℤ) ≤ 2*v := by omega
  have hv2h : 2*v ≤ (m : ℤ) := by omega
  have hupper : u^2 + 6*v^2 < 5*(q : ℤ) := by
    nlinarith only [hm, mul_nonneg (show 0 ≤ (m : ℤ)-u by omega) (show 0 ≤ (m : ℤ)+u by omega),
      mul_nonneg (show 0 ≤ (m : ℤ)-2*v by omega) (show 0 ≤ (m : ℤ)+2*v by omega)]
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    obtain ⟨h1,h2⟩ := h
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · dsimp [u] at h1
      omega
    · dsimp [v] at h2
      omega
  have hpos : 0 < u^2 + 6*v^2 := by
    rcases hnonzero with hu | hv'
    · nlinarith only [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith only [sq_pos_of_ne_zero hv', sq_nonneg u]
  obtain ⟨k, hk⟩ := hv
  obtain ⟨l, hl⟩ := hdiv
  have hL : (q : ℤ) ∣ u^2 + 6*v^2 := by
    refine ⟨l*u^2 - 6*k*(v+S*u), ?_⟩
    linear_combination u^2*hl - 6*(v+S*u)*hk
  obtain ⟨j, hj⟩ := hL
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hj1 : 0 < j := by
    by_contra! h
    nlinarith only [hpos, hj, mul_nonpos_of_nonneg_of_nonpos hqpos.le h]
  have hj5 : j < 5 := by
    by_contra! h
    nlinarith only [hupper, hj, mul_nonneg hqpos.le (sub_nonneg.mpr h)]
  by_cases hj4 : j = 4
  · rw [hj4] at hj
    have hue : Even (u^2) := ⟨2*(q : ℤ)-3*v^2, by linarith only [hj]⟩
    obtain ⟨a, ha⟩ := (Int.even_pow.mp hue).1
    rw [ha] at hj hk
    have hve : Even (v^2) := ⟨(q : ℤ)-a^2-v^2, by linarith only [hj]⟩
    obtain ⟨b, hb⟩ := (Int.even_pow.mp hve).1
    rw [hb] at hj hk
    have hke : Even k := by
      have hqke : Even ((q : ℤ)*k) := ⟨S*a-b, by linarith only [hk]⟩
      rcases Int.even_mul.mp hqke with he | he
      · obtain ⟨o', ho'⟩ := he
        omega
      · exact he
    obtain ⟨r, hr⟩ := hke
    refine ⟨1, a, b, Or.inl rfl, ?_, ⟨r, ?_⟩⟩
    · linarith only [hj]
    · rw [hr] at hk
      linarith only [hk]
  · exact ⟨j, u, v, by omega, by simpa [mul_comm] using hj, ⟨k,hk⟩⟩

private theorem six_norm_factor_flip (S q : ℕ) (hq : q.Prime)
    (hproper : (q : ℤ) < 1 + 6*(S : ℤ)^2)
    (hdiv : (q : ℤ) ∣ 1 + 6*(S : ℤ)^2) (k u v : ℤ)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (hnorm : u^2 + 6*v^2 = k*(q : ℤ))
    (hroot : (q : ℤ) ∣ (S : ℤ)*u-v) :
    ∃ a b : ℕ, 1 < a ∧ a^2 + 6*b^2 = 1 + 6*S^2 := by
  obtain ⟨e, he⟩ := hdiv
  obtain ⟨d, hd⟩ := hroot
  have hq5 : 5 ≤ q := by
    by_contra! h
    interval_cases q <;> first | (norm_num at hq; done) | (norm_num at he; omega)
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  obtain ⟨s, hks, hs2⟩ : ∃ s : ℤ, k*s = 6 ∧ 2 ≤ s := by
    rcases hk with rfl | rfl | rfl
    · exact ⟨6, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
  have hkpos : 0 < k := by omega
  have hk0 : k ≠ 0 := by omega
  have huk : k ∣ u := by
    have hpow : k ∣ u^2 := ⟨(q : ℤ)-s*v^2, by linear_combination hnorm + v^2*hks⟩
    rcases hk with rfl | rfl | rfl
    · exact one_dvd _
    · exact (by norm_num : Prime (2 : ℤ)).dvd_of_dvd_pow hpow
    · exact (by norm_num : Prime (3 : ℤ)).dvd_of_dvd_pow hpow
  obtain ⟨U, hu⟩ := huk
  let C := U*e - s*d*(S : ℤ)
  let c := k*C
  have hc : u + 6*v*(S : ℤ) = (q : ℤ)*c := by
    dsimp [c,C]
    linear_combination u*he - 6*(S : ℤ)*hd + (q : ℤ)*e*hu + (q : ℤ)*d*(S : ℤ)*hks
  have hreal : U*c - s*v*d = 1 := by
    apply mul_left_cancel₀ hk0
    apply mul_left_cancel₀ hq0
    linear_combination -u*hc + 6*v*hd + hnorm - (q : ℤ)*c*hu - (q : ℤ)*v*d*hks
  have himag : U*d + v*C = (S : ℤ) := by
    apply mul_left_cancel₀ hk0
    apply mul_left_cancel₀ hq0
    dsimp only [c] at hc
    linear_combination -u*hd - v*hc + (S : ℤ)*hnorm - (q : ℤ)*d*hu
  have hv : v ≠ 0 := by
    intro hzero
    have hpow : u^2 = k*(q : ℤ) := by simpa [hzero] using hnorm
    have hqu : (q : ℤ) ∣ u := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
      (hpow ▸ dvd_mul_left (q : ℤ) k)
    obtain ⟨r, hr⟩ := hqu
    have hdvd : (q : ℤ) ∣ k := by
      refine ⟨r^2, mul_left_cancel₀ hq0 ?_⟩
      rw [hr] at hpow
      linear_combination -hpow
    have := Int.le_of_dvd hkpos hdvd
    omega
  have hd0 : d ≠ 0 := by
    intro hzero
    have hunit : U*c = 1 := by simpa [hzero] using hreal
    have hcunit : c = 1 ∨ c = -1 := Int.eq_one_or_neg_one_of_mul_eq_one
      (by simpa only [mul_comm] using hunit : c*U=1)
    have hvS : v = (S : ℤ)*u := by rw [hzero, mul_zero, sub_eq_zero] at hd; exact hd.symm
    have hN : u*(1+6*(S : ℤ)^2) = (q : ℤ)*c := by
      rw [hvS] at hc
      linear_combination hc
    have huc : u*c = k := by rw [hu]; linear_combination k*hunit
    have heq : k*(1+6*(S : ℤ)^2) = q := by
      rcases hcunit with hc1 | hc1 <;> rw [hc1] at hN huc <;>
        simp at hN huc <;> linarith only [hN, congrArg (· * (1+6*(S : ℤ)^2)) huc]
    have hNpos : 0 < 1+6*(S : ℤ)^2 := by positivity
    nlinarith [mul_nonneg (show 0 ≤ k-1 by omega) hNpos.le]
  let a := U*c + s*v*d
  let b := U*d - v*C
  have ha : a = 1 + (2*s)*(v*d) := by dsimp [a]; linear_combination hreal
  have hne := mul_ne_zero hv hd0
  have hlarge : 1 < a.natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hbound : (2*s)*(v*d) ≤ -4 := by
        nlinarith [mul_nonneg (show 0 ≤ s-2 by omega) (show 0 ≤ -(v*d)-1 by omega)]
      rw [abs_of_nonpos (by omega : a ≤ 0)]
      omega
    · have hbound : 0 < (2*s)*(v*d) := mul_pos (by omega) hpos
      rw [abs_of_nonneg (by omega : 0 ≤ a)]
      omega
  refine ⟨a.natAbs, b.natAbs, hlarge, ?_⟩
  have heq : a^2 + 6*b^2 = 1 + 6*(S : ℤ)^2 := by
    calc
      _ = (U*c-s*v*d)^2 + 6*(U*d+v*C)^2 := by
        dsimp only [a,b,c]
        linear_combination 4*U*C*v*d*hks
      _ = _ := by rw [hreal, himag]; ring
  exact_mod_cast (show (a.natAbs : ℤ)^2 + 6*(b.natAbs : ℤ)^2 = 1+6*(S : ℤ)^2 by
    simpa only [Int.natCast_natAbs, sq_abs] using heq)

private theorem composite_six_witness (m : ℕ) (hm : 0 < m) (hc : ¬ (1+6*m^2).Prime) :
    ∃ a b : ℕ, 1 < a ∧ a^2+6*b^2=1+6*m^2 := by
  let N := 1+6*m^2
  let q := N.minFac
  have hN : 2 ≤ N := by dsimp [N]; nlinarith [Nat.mul_le_mul hm hm]
  have hp : q.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hlt : q < N := (Nat.not_prime_iff_minFac_lt hN).mp hc
  have hdiv : q ∣ 1+6*m^2 := Nat.minFac_dvd N
  have hz : (q : ℤ) ∣ 1+6*(m:ℤ)^2 := by exact_mod_cast hdiv
  have hzlt : (q : ℤ) < 1+6*(m:ℤ)^2 := by exact_mod_cast (show q < 1+6*m^2 from hlt)
  obtain ⟨k,u,v,hk,hnorm,hroot⟩ := small_six_norm_factor m q hp hz
  exact six_norm_factor_flip m q hp hzlt hz k u v hk hnorm hroot

/-- The simultaneous prime values of the two quadratic polynomials. -/
def H1 : Prop := ∀ n : ℕ, n % 15 = 13 →
  (1 + 2*(n-1)^2).Prime → (1 + 6*(n-3)^2).Prime →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
    x*y*z=t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2

/-- The exceptional ordering y = 2 for the x = 3 construction forces
    n = (s² + 239) / 48, where s² = 385 mod 720. -/
def H2 : Prop := ∀ s : ℕ, s^2 % 720 = 385 →
  let n := (s^2+239)/48
  (1 + 2*(n-1)^2).Prime →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
    x*y*z=t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2

theorem main : H1 → H2 → OMA.R_oeis_a230596_R1.H3 := by
  intro prime_pair square_case n hn
  have hlo : 13 ≤ n := by omega
  by_cases hp : (1+2*(n-1)^2).Prime
  · by_cases hsix : (1+6*(n-3)^2).Prime
    · exact prime_pair n hn hp hsix
    · by_cases hsquare : IsSquare (48*(n-5)+1)
      · obtain ⟨s, hs⟩ := hsquare
        have hs' : 48*(n-5)+1 = s^2 := by simpa [sq] using hs
        have hmod : s^2 % 720 = 385 := by omega
        have hval : (s^2+239)/48 = n := by omega
        simpa only [hval] using (square_case s hmod (by simpa only [hval] using hp))
      · obtain ⟨A,B,hA,hnorm⟩ := composite_six_witness (n-3) (by omega) hsix
        obtain ⟨y,z,t,hy,hyz,hs,hprod⟩ :=
          norm_triangles 3 A B (n-3) hA (norm_six_parity A B (n-3) hnorm) (by simpa using hnorm)
        exact assemble_three hlo hy hyz (by omega) hprod hsquare
  · obtain ⟨y,z,t,hy,hyz,hs,hprod⟩ := composite_witness (n-1) (by omega) hp
    refine ⟨1,y,z,3,t,by decide,hy,hyz,by omega,?_,by decide,by decide,by decide⟩
    rw [← hprod]
    omega

end OMA.R_oeis_a230596_R1_H3_R1
