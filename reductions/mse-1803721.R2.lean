import OMAStatements.S_mse_1803721
import Mathlib

/-!
# The least prime factor and nondegenerate Teichmüller triples

Write an odd candidate as k or 3k, where k is coprime to 6, and put p = minFac k.
For m = k/p the exponent r = m mod (p-1) is invertible modulo p-1.
At p² the two p-th powers of 2 and 3 raised to r must lie on a line (H1)
or a Fermat cubic (H2). In both cases the three summands are distinct modulo p,
and the two nonconstant summands cannot be the nontrivial cube roots of unity.
The outstanding question is whether the complementary square m² can divide
the quotient after p² has been removed.

The elementary restrictions at 2 and 3 below come from the merged R1 of
@menelikbaye-digitalmethod. The periodic prime-square test is also used in
R1 and in the nested reduction of @dogaozden. The least-prime order argument
removes the diagonal and cyclotomic cases for unbounded p. For the orbit
classification see Boyd, Martin and Thom, arXiv:1402.5148, Proposition 5.3.
-/

namespace OMA.R_mse_1803721_R2

private theorem odd_of_solution {n : ℕ} (hn : 1 < n)
    (hd : n ^ 2 ∣ 3 ^ n + 2 ^ n + 1) : Odd n := by
  by_contra hodd
  have he : Even n := Nat.not_odd_iff_even.mp hodd
  obtain ⟨k, hk⟩ := he
  have hnk : n = 2 * k := by omega
  have h3 : (3 : ℕ) ^ n ≡ 1 [MOD 4] := by
    rw [hnk, pow_mul]
    simpa using (show (3 : ℕ) ^ 2 ≡ 1 [MOD 4] by decide).pow k
  have h2 : 4 ∣ (2 : ℕ) ^ n := Nat.pow_dvd_pow 2 (show 2 ≤ n by omega)
  have h4 : 4 ∣ n ^ 2 := by
    rw [hnk, mul_pow]
    exact dvd_mul_right _ _
  have hsum : (3 : ℕ) ^ n + 2 ^ n + 1 ≡ 2 [MOD 4] :=
    (h3.add (Nat.modEq_zero_iff_dvd.mpr h2)).add_right 1
  exact (by decide : ¬ (0 : ℕ) ≡ 2 [MOD 4])
    ((Nat.modEq_zero_iff_dvd.mpr (h4.trans hd)).symm.trans hsum)

private theorem not_nine_dvd {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hd : n ^ 2 ∣ 3 ^ n + 2 ^ n + 1) : ¬ 9 ∣ n := by
  intro h9
  have hfin : FiniteMultiplicity (3 : ℕ) n :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, by omega⟩
  let e := multiplicity (3 : ℕ) n
  have he : 2 ≤ e := hfin.pow_dvd_iff_le_multiplicity.mp
    (show (3 : ℕ) ^ 2 ∣ n from h9)
  have hpe : 3 ^ e ∣ n := hfin.pow_dvd_iff_le_multiplicity.mpr (le_refl e)
  have haux (i : ℕ) : i + 3 ≤ (3 : ℕ) ^ (i + 1) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i.succ + 1 = (i + 1) + 1 by omega, pow_succ]
      omega
  have hne : e + 2 ≤ n := by
    have h := haux (e - 1)
    rw [show e - 1 + 1 = e by omega] at h
    exact (by omega : e + 2 ≤ 3 ^ e).trans (Nat.le_of_dvd (by omega) hpe)
  have hsq : 3 ^ (e * 2) ∣ n ^ 2 := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hpe 2
  have hsum : 3 ^ (e + 2) ∣ 3 ^ n + (2 ^ n + 1) := by
    rw [← add_assoc]
    exact (Nat.pow_dvd_pow 3 (by omega : e + 2 ≤ e * 2)).trans (hsq.trans hd)
  have h3n : 3 ^ (e + 2) ∣ 3 ^ n := Nat.pow_dvd_pow 3 hne
  have htwo : 3 ^ (e + 2) ∣ 2 ^ n + 1 := (Nat.dvd_add_iff_right h3n).mpr hsum
  have hp3 : Nat.Prime 3 := by decide
  have hself : emultiplicity (3 : ℕ) (2 + 1) = 1 := hp3.emultiplicity_self
  have hnval : emultiplicity (3 : ℕ) n = (e : ℕ∞) := hfin.emultiplicity_eq_multiplicity
  have hval : emultiplicity (3 : ℕ) (2 ^ n + 1) = ((e + 1 : ℕ) : ℕ∞) := by
    have h := Nat.emultiplicity_pow_add_pow hp3 (by decide) (x := 2) (y := 1)
      (by decide) (by decide) hodd
    simpa only [one_pow, hself, hnval, Nat.cast_add, Nat.cast_one, add_comm] using h
  have hbound := pow_dvd_iff_le_emultiplicity.mp htwo
  rw [hval] at hbound
  have hle : e + 2 ≤ e + 1 := by exact_mod_cast hbound
  omega

private theorem drop_exponent {p e a b : ℕ} [Fact p.Prime]
    (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) (hg : e.gcd (p-1) ∣ 3)
    (h : a^e ≡ b^e [MOD p]) : a^3 ≡ b^3 [MOD p] := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at he
  let z := (a : ZMod p) / (b : ZMod p)
  have hez : z^e = 1 := by
    dsimp [z]
    rw [div_pow, he, div_self (pow_ne_zero _ hb)]
  have hz : z^(p-1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (div_ne_zero ha hb)
  have h3 : z^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hez) (orderOf_dvd_of_pow_eq_one hz)).trans hg)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact (div_eq_one_iff_eq (pow_ne_zero _ hb)).mp (by simpa [z, div_pow] using h3)

private theorem unit_at_prime {p a : ℕ} (ha : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := fun h =>
  Nat.not_dvd_of_pos_of_lt ha hap ((ZMod.natCast_eq_zero_iff _ _).mp h)

private theorem pow_period {R : Type*} [Monoid R] {x : R} {d : ℕ}
    (h : x^d = 1) (t : ℕ) : x^(t%d) = x^t := by
  calc
    x^(t%d) = x^(t%d) * (x^d)^(t/d) := by simp [h]
    _ = x^t := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem special_primes {p n : ℕ} (hp : p.Prime) (hn : Odd n)
    (h : p ∣ 2^n + 3^n + 1) :
    ¬ (p=5 ∨ p=7 ∨ p=13 ∨ p=19 ∨ p=43) := by
  intro hs
  let _ : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by omega
  have hrange : n%(p-1) < 44 := (Nat.mod_lt _ (by omega : 0 < p-1)).trans_le (by omega)
  have hpar : (n%(p-1))%2=1 := by
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    have he : (p-1)%2 = 0 := by omega
    have hj := congrArg (fun a : ℕ => a%2) (Nat.mod_add_div n (p-1))
    simpa [Nat.add_mod, Nat.mul_mod, he, Nat.odd_iff.mp hn] using hj
  have hb : ∀ q : Fin 44, q.val=5 ∨ q.val=7 ∨ q.val=13 ∨ q.val=19 ∨ q.val=43 →
      ∀ s : Fin 44, s.val%2=1 → ¬ q.val ∣ 2^s.val+3^s.val+1 := by decide
  apply hb ⟨p, by omega⟩ hs ⟨_,hrange⟩ hpar
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hzero ⊢
  have hperiod (a : ℕ) (ha : 0<a) (hlt : a<p) :=
    pow_period (ZMod.pow_card_sub_one_eq_one (unit_at_prime ha hlt)) n
  have h2 : (2:ZMod p)^(n%(p-1)) = 2^n := hperiod 2 (by decide) (by omega)
  have h3 : (3:ZMod p)^(n%(p-1)) = 3^n := hperiod 3 (by decide) (by omega)
  change (2:ZMod p)^(n%(p-1)) + 3^(n%(p-1)) + 1 = 0
  rwa [h2,h3]

/-- All four exceptional relations are impossible at a least prime. -/
private theorem nondegenerate {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hg : e.gcd (p-1) ∣ 3) (hsmall : ¬ (p=5 ∨ p=7 ∨ p=13 ∨ p=19 ∨ p=43)) :
    (¬ 2^e ≡ 1 [MOD p]) ∧ (¬ 3^e ≡ 1 [MOD p]) ∧
      (¬ 2^e ≡ 3^e [MOD p]) ∧ (¬ 2^e*3^e ≡ 1 [MOD p]) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have au (a : ℕ) (ha : 0<a) (hlt : a<p) := unit_at_prime ha hlt
  have hu1 := au 1 (by decide) (by omega)
  have hu2 := au 2 (by decide) (by omega)
  have hu3 := au 3 (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    convert mul_ne_zero hu2 hu3 using 1
    norm_num
  have elim (a : ℕ) (ha : (a : ZMod p) ≠ 0) (h : a^e ≡ 1 [MOD p]) :
      p ∣ a^3-1 := by
    have hc := drop_exponent ha hu1 hg (by simpa only [one_pow] using h)
    have ap : 0 < a := Nat.pos_of_ne_zero (fun h0 => ha (by simp [h0]))
    exact (Nat.modEq_iff_dvd' (show 1 ≤ a^3 from pow_pos ap 3)).mp (by simpa using hc.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hh : p ∣ 7 := elim 2 hu2 h
    exact hsmall (by have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hh; tauto)
  · intro h
    have hh : p ∣ 2*13 := elim 3 hu3 h
    rcases hp.dvd_mul.mp hh with h2 | h13
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h13
      exact hsmall (by tauto)
  · intro h
    have hc := drop_exponent hu2 hu3 hg h
    have hh : p ∣ 19 := (Nat.modEq_iff_dvd' (by decide : 2^3 ≤ 3^3)).mp hc
    have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp hh
    exact hsmall (by tauto)
  · intro h
    have hh : p ∣ 5*43 := elim 6 h6 (by simpa only [show (6:ℕ)=2*3 by decide, mul_pow] using h)
    rcases hp.dvd_mul.mp hh with h5 | h43
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
      exact hsmall (by tauto)
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h43
      exact hsmall (by tauto)
private theorem reduce_power {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : a.Coprime p)
    (m : ℕ) : a^(p*(m%(p-1))) ≡ a^(p*m) [MOD p^2] := by
  have hphi : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  have ht := Nat.ModEq.pow_totient (ha.pow_right 2)
  rw [hphi] at ht
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  push_cast at hcast
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [pow_mul, pow_mul]
  exact pow_period (by simpa only [← pow_mul] using hcast) m

private theorem gcd_dvd_three {t d c : ℕ} (ht : t.Coprime d) (hc : c ∣ 3) :
    (t*c).gcd d ∣ 3 := by
  have cop := ht.symm.coprime_dvd_left (Nat.gcd_dvd_right (t*c) d)
  exact (cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (t*c) d)).trans hc

/-- For n = c*k with c dividing 3 and k coprime to 6, minFac k is the
least prime at least 5 dividing n. The power map at that prime has kernel
of size at most three since gcd(n,p-1) divides three. -/
theorem least_prime_factor {k c : ℕ} (hk : 1 < k) (h6 : k.Coprime 6) (hc : c ∣ 3) :
    let p := k.minFac
    p.Prime ∧ 5 ≤ p ∧ p ∣ c*k ∧ (∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ c*k → p ≤ q) ∧
    k.Coprime (p-1) ∧ (c*k).gcd (p-1) ∣ 3 := by
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hp5 : 5 ≤ p := by
    have small : ∀ q : Fin 5, ¬ (q.val.Prime ∧ q.val.Coprime 6) := by decide
    by_contra! h
    exact small ⟨p,h⟩ ⟨hp,h6.coprime_dvd_left hpk⟩
  have cop : k.Coprime (p-1) := Nat.coprime_of_lt_minFac (by omega) (by change p-1 < p; omega)
  refine ⟨hp,hp5,hpk.trans (dvd_mul_left _ _),?_,cop,?_⟩
  · intro q hq hq5 hd
    rcases hq.dvd_mul.mp hd with hqc | hqk
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hqc.trans hc)
      omega
    · exact Nat.minFac_le_of_dvd hq.two_le hqk
  · simpa only [mul_comm k c] using gcd_dvd_three cop hc

/-- Local information at the least prime of the part coprime to six, plus
the square still required after that prime has been divided out once. -/
theorem least_prime_data {k c : ℕ} (hk : 1 < k) (h6 : k.Coprime 6)
    (hc : c ∣ 3) (ho : Odd (c*k)) (hd : (c*k)^2 ∣ 3^(c*k)+2^(c*k)+1) :
    let p := k.minFac
    let m := k / p
    let r := m % (p-1)
    let x := 2^(p*r)
    let y := 3^(p*r)
    r.Coprime (p-1) ∧ p^2 ∣ x^c+y^c+1 ∧
    (¬ x^c ≡ 1 [MOD p]) ∧ (¬ y^c ≡ 1 [MOD p]) ∧
    (¬ x^c ≡ y^c [MOD p]) ∧ (¬ x^c*y^c ≡ 1 [MOD p]) ∧
    m^2 ∣ (3^(c*k)+2^(c*k)+1)/p^2 := by
  let p := k.minFac
  let m := k / p
  let r := m % (p-1)
  obtain ⟨hp, hp5, _, _, hkco, _⟩ := least_prime_factor hk h6 hc
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hm : p*m = k := by rw [mul_comm]; exact Nat.div_mul_cancel hpk
  have hmco := hkco.coprime_dvd_left (Nat.div_dvd_of_dvd hpk)
  have hr : r.Coprime (p-1) := by
    change Nat.gcd (m%(p-1)) (p-1) = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hmco
  have hpco : p.Coprime (p-1) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hpr : (p*r).Coprime (p-1) := Nat.coprime_mul_iff_left.mpr ⟨hpco,hr⟩
  have hg := gcd_dvd_three hpr hc
  have hk2 : k^2 ∣ (c*k)^2 := by rw [mul_pow]; exact dvd_mul_left _ _
  have hkd := hk2.trans hd
  have hp2 := (pow_dvd_pow_of_dvd hpk 2).trans hkd
  have hmod (a : ℕ) (ha : 0<a) (hap : a<p) :
      (a^(p*r))^c ≡ a^(c*k) [MOD p^2] := by
    have ht := (reduce_power hp a (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt ha hap)).symm m).pow c
    change (a^(p*r))^c ≡ (a^(p*m))^c [MOD p^2] at ht
    rw [hm] at ht
    simpa only [← pow_mul, mul_comm k c] using ht
  have hsum := ((hmod 2 (by decide) (by omega)).add (hmod 3 (by decide) (by omega))).add_right 1
  have global : p^2 ∣ 2^(c*k)+3^(c*k)+1 := by simpa only [add_comm (2^(c*k))] using hp2
  have hlocal := Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr global))
  have hsmall := special_primes hp ho ((dvd_pow_self p (by decide : 2 ≠ 0)).trans global)
  have hn := nondegenerate hp hp5 hg hsmall
  rw [pow_mul 2 (p*r) c, pow_mul 3 (p*r) c] at hn
  have hrem : m^2 ∣ (3^(c*k)+2^(c*k)+1)/p^2 :=
    (Nat.dvd_div_iff_mul_dvd hp2).mpr (by simpa only [← mul_pow, hm] using hkd)
  exact ⟨hr, hlocal, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hrem⟩

/-- The line with three distinct coordinates and no cyclotomic pair. -/
def H1 : Prop := ∀ k : ℕ, 1 < k → k.Coprime 6 →
  let p := k.minFac
  let m := k / p
  let r := m % (p-1)
  let x := 2^(p*r)
  let y := 3^(p*r)
  r.Coprime (p-1) → p^2 ∣ x+y+1 →
  (¬ x ≡ 1 [MOD p]) → (¬ y ≡ 1 [MOD p]) →
  (¬ x ≡ y [MOD p]) → (¬ x*y ≡ 1 [MOD p]) →
  ¬ m^2 ∣ (3^k+2^k+1)/p^2

/-- With one factor 3 in the exponent the same two coordinates lie on a cubic. -/
def H2 : Prop := ∀ k : ℕ, 1 < k → k.Coprime 6 →
  let p := k.minFac
  let m := k / p
  let r := m % (p-1)
  let x := 2^(p*r)
  let y := 3^(p*r)
  r.Coprime (p-1) → p^2 ∣ x^3+y^3+1 →
  (¬ x^3 ≡ 1 [MOD p]) → (¬ y^3 ≡ 1 [MOD p]) →
  (¬ x^3 ≡ y^3 [MOD p]) → (¬ x^3*y^3 ≡ 1 [MOD p]) →
  ¬ m^2 ∣ (3^(3*k)+2^(3*k)+1)/p^2

theorem main : H1 → H2 → type_of% @OMA.S_mse_1803721.main := by
  intro h1 h2 n hn hd
  have ho := odd_of_solution hn hd
  have h9 := not_nine_dvd hn ho hd
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    by_cases hk : k=1
    · simp [hk]
    have hk1 : 1<k := by omega
    have hkodd : Odd k := (Nat.odd_mul.mp ho).2
    have hc3 : Nat.Coprime 3 k := Nat.prime_three.coprime_iff_not_dvd.mpr (by
      rintro ⟨j,rfl⟩
      exact h9 ⟨j, by ring⟩)
    have hc6 : k.Coprime 6 := Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_two_left.mpr hkodd).symm,hc3.symm⟩
    obtain ⟨hr, hl, hx, hy, hxy, hcy, hrem⟩ := least_prime_data hk1 hc6 (dvd_refl 3) ho hd
    exact (h2 k hk1 hc6 hr hl hx hy hxy hcy hrem).elim
  · have hc6 : n.Coprime 6 := Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_two_left.mpr ho).symm,(Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm⟩
    have h := least_prime_data (c:=1) hn hc6 (one_dvd 3) (by simpa using ho) (by simpa using hd)
    simp only [one_mul, pow_one] at h
    obtain ⟨hr, hl, hx, hy, hxy, hcy, hrem⟩ := h
    exact (h1 n hn hc6 hr hl hx hy hxy hcy hrem).elim

end OMA.R_mse_1803721_R2
