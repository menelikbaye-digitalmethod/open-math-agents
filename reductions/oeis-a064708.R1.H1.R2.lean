import OMAReductions.R_oeis_a064708_R1

/-!
A nine-term run around N = 2^a 3^b forces primes in both positions
adjacent to N/2 and N/3 and below N/4 whenever the corresponding
exponents are large. At either edge, use the applicable subset.
For an odd exponent n, lifting at 2 and 3 forces the entire smooth
part of x^n - 1 to divide n*(x-1), which is too small if it is the
entire absolute value. For squares the two halves of x-1 and x+1
are consecutive smooth numbers, bounded by the parent reduction.
The edge exponents are prime. The normalized repunits at offsets ±2
on the ternary edge and +3 on the binary edge must be prime powers.
A repeated prime divisor is Wieferich for the corresponding base.
The cofactor approach and square observation appear in team note #444900.
-/
namespace OMA.R_oeis_a064708_R1_H1_R2

private lemma growth (t n : ℕ) (ht : 3 ≤ t) (hn : 3 ≤ n) :
    n * (t + 1) + 1 < t ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [sq_nonneg (t - 3 : ℤ), Nat.mul_le_mul ht ht]
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right t (Nat.succ_le_of_lt ih),
      Nat.mul_le_mul hn ht, Nat.mul_le_mul ht ht]

private lemma smooth_dvd_linear (x : ℤ) {n u v : ℕ} (hn : Odd n)
    (hx : 6 ∣ x - 1) (h : (2 : ℤ)^u * 3^v ∣ x^n - 1) :
    (2 : ℤ)^u * 3^v ∣ (x-1) * n := by
  have h2 : (2 : ℤ)^u ∣ x^n - 1 := dvd_trans (dvd_mul_right _ _) h
  have h3 : (3 : ℤ)^v ∣ x^n - 1 := dvd_trans (dvd_mul_left _ _) h
  have e2 := emultiplicity_pow_sub_pow_of_prime (R := ℤ) Int.prime_two
    (y := (1 : ℤ)) (x := x) (by omega) (by omega) (n := n)
    (by exact_mod_cast (show ¬ 2 ∣ n by obtain ⟨k,hk⟩ := hn; omega))
  have e3 := Int.emultiplicity_pow_sub_pow Nat.prime_three (by decide : Odd 3)
    (y := (1 : ℤ)) (x := x) (by omega) (by omega) n
  simp only [one_pow, Nat.cast_ofNat] at e2 e3
  rw [pow_dvd_iff_le_emultiplicity, e2] at h2
  rw [pow_dvd_iff_le_emultiplicity, e3] at h3
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
  apply hcop.pow.mul_dvd
  · exact dvd_mul_of_dvd_left (pow_dvd_iff_le_emultiplicity.mpr h2) _
  · rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul (show Prime (3 : ℤ) from Nat.prime_iff_prime_int.mp Nat.prime_three)]
    simpa only [← Int.natCast_emultiplicity 3 n, Nat.cast_ofNat] using h3

/-- The neighbors of a multiple of six that is 3-smooth cannot be nontrivial
odd powers. A negative base represents the neighbor on the smaller side. -/
theorem odd_power_obstruction (x : ℤ) {n u v : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (ht : 3 ≤ x.natAbs) (hx : 6 ∣ x - 1) :
    (x^n - 1).natAbs ≠ 2^u * 3^v := by
  intro he
  have hd : (2 : ℤ)^u * 3^v ∣ x^n - 1 := by
    rw [← Int.natAbs_dvd_natAbs, he]
    simp [Int.natAbs_mul]
  have hd' := smooth_dvd_linear x hn hx hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_mul] at hd'
  have hne : x - 1 ≠ 0 := by
    rintro hz
    have : x = 1 := by omega
    simp [this] at ht
  have hpos : 0 < (x - 1).natAbs * n :=
    Nat.mul_pos (Int.natAbs_pos.mpr hne) (by omega)
  have hle := Nat.le_of_dvd hpos hd'
  have hbig := growth _ _ ht hn3
  have hlow := Int.natAbs_add_le (x^n - 1) 1
  have hsmall := Int.natAbs_sub_le x 1
  simp [Int.natAbs_pow] at hlow hle hsmall
  have := Nat.mul_le_mul_right n hsmall
  rw [Nat.mul_comm n] at hbig
  omega

private lemma odd_pow_mod_six (x : ℤ) {n : ℕ} (hn : Odd n) :
    x^n ≡ x [ZMOD 6] := by
  have cube : x^3 ≡ x [ZMOD 6] := by
    change x^3 % 6 = x % 6
    rw [← ((Int.mod_modEq x 6).pow 3 : (x % 6)^3 % 6 = x^3 % 6)]
    have h₁ := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
    generalize x % 6 = r at *
    interval_cases r <;> decide
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
    exact (ih.mul_right _).trans (by simpa [pow_succ, mul_comm, mul_assoc] using cube)

/-- Both signs, stated over natural numbers. -/
theorem not_odd_power_neighbor {u v y n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hy : 3 ≤ y) (hn : Odd n) (hn3 : 3 ≤ n) :
    y^n ≠ 2^u * 3^v + 1 ∧ y^n + 1 ≠ 2^u * 3^v := by
  have h₆ : (6 : ℤ) ∣ 2^u * 3^v := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    exact ⟨2^u * 3^v, by simp only [pow_succ]; ring⟩
  constructor
  · intro e
    have e' : (y : ℤ)^n - 1 = 2^u * 3^v := by
      have : (y : ℤ)^n = 2^u * 3^v + 1 := by exact_mod_cast e
      omega
    have hx := (odd_pow_mod_six (y : ℤ) hn).dvd
    apply odd_power_obstruction (u := u) (v := v) (y : ℤ) hn hn3 (by simpa) (by rw [← e'] at h₆; omega)
    rw [e']; simp [Int.natAbs_mul]
  · intro e
    have e' : (y : ℤ)^n + 1 = 2^u * 3^v := by exact_mod_cast e
    have en : (-(y : ℤ))^n - 1 = -(2^u * 3^v) := by rw [hn.neg_pow]; omega
    have hx := (odd_pow_mod_six (-(y : ℤ)) hn).dvd
    apply odd_power_obstruction (u := u) (v := v) (-(y : ℤ)) hn hn3 (by simpa) (by rw [← e'] at h₆; rw [hn.neg_pow] at hx; omega)
    rw [en]; simp [Int.natAbs_mul]

open OMA.R_oeis_a064708_R1

private lemma square_bound {y u v : ℕ} (hy : Odd y) (e : y^2 = 2^u * 3^v + 1) :
    y ≤ 17 := by
  obtain ⟨t, rfl⟩ := hy
  have h : 4*t*(t+1) = 2^u*3^v := by nlinarith
  obtain ⟨i,j,h₁⟩ := smooth_dvd (a := u) (b := v) (d := t) (by rw [← h]; exact ⟨4*(t+1), by ring⟩)
  obtain ⟨k,l,h₂⟩ := smooth_dvd (a := u) (b := v) (d := t+1) (by rw [← h]; exact dvd_mul_left _ _)
  have hsmall := consec (h₁ ▸ h₂ : 2^i*3^j+1 = 2^k*3^l)
  omega

/-- Beyond the last square exception, a neighbor of a 3-smooth multiple
of six with just one distinct prime factor is itself prime. -/
theorem prime_neighbor {z u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 289 < z)
    (near : z = 2^u*3^v+1 ∨ z+1 = 2^u*3^v) (hc : z.primeFactors.card = 1) :
    z.Prime := by
  let p := z.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpow := pow_of_card_one hp (Nat.minFac_dvd z) (by omega) hc
  let n := z.factorization p
  change z = p^n at hpow
  have htwo : 2 ∣ 2^u * 3^v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
  have hthree : 3 ∣ 2^u * 3^v := dvd_mul_of_dvd_right (dvd_pow_self 3 hv.ne') _
  have hzodd : Odd z := by rw [Nat.odd_iff]; rcases near with h | h <;> omega
  have hn0 : n ≠ 0 := by intro h; simp [h] at hpow; omega
  have hpodd : Odd p := (Nat.odd_pow_iff hn0).mp (hpow ▸ hzodd)
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t, ht⟩ := hpodd; omega
  by_cases hn1 : n = 1
  · simpa [hpow, hn1] using hp
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hn
  · have hsq : z = (p^m)^2 := by rw [hpow, hm, pow_add, sq]
    rcases near with he | he
    · have small := square_bound (hpodd.pow) (hsq.symm.trans he)
      have := Nat.pow_le_pow_left small 2
      omega
    · have hmod : (p^m)^2 % 3 ≠ 2 := by
        rw [Nat.pow_mod]
        have h := Nat.mod_lt (p^m) (by decide : 0 < 3)
        generalize p^m % 3 = r at *
        interval_cases r <;> decide
      omega
  · have obs := not_odd_power_neighbor hu hv hp3 hn (by obtain ⟨t, ht⟩ := hn; omega)
    rcases near with he | he <;> rw [hpow] at he <;> tauto

private lemma prime_of_run_term {c z u v : ℕ}
    (hc : c = 2 ∨ c = 3 ∨ c = 4) (hu : 0 < u) (hv : 0 < v)
    (hz : 289 < z) (near : z = 2^u*3^v + 1 ∨ z+1 = 2^u*3^v)
    (hcard : (c*z).primeFactors.card = 2) : z.Prime := by
  have ht : 2 ∣ 2^u * 3^v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
  have hh : 3 ∣ 2^u * 3^v := dvd_mul_of_dvd_right (dvd_pow_self 3 hv.ne') _
  have h₂ : Nat.Coprime z 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rcases near with h | h <;> omega)).symm
  have h₃ : Nat.Coprime z 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (by rcases near with h | h <;> omega)).symm
  have hcop : Nat.Coprime z c := by
    rcases hc with rfl | rfl | rfl
    · exact h₂
    · exact h₃
    · exact h₂.mul_right h₂
  apply prime_neighbor hu hv hz near
  exact pp_of_coprime_mul (Nat.mul_comm z c) hcop (by omega) (by omega) hcard

/-- Extract the primes at the two positions c below and c above a center N. -/
private lemma window_pair {a b u v c : ℕ} (hc : c = 2 ∨ c = 3)
    (hu : 0 < u) (hv : 0 < v) (hlarge : 290 < 2^u*3^v)
    (heq : 2^a*3^b = c*(2^u*3^v))
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    (2^u*3^v-1).Prime ∧ (2^u*3^v+1).Prime := by
  have hh : c = 2 ∨ c = 3 ∨ c = 4 := by omega
  have hminus := hw (5-c) (by omega)
  have hplus := hw (5+c) (by omega)
  rw [heq] at hminus hplus
  have h₁ : c*(2^u*3^v-1) = c*(2^u*3^v)-5+(5-c) := by
    rcases hc with rfl | rfl <;> omega
  have h₂ : c*(2^u*3^v+1) = c*(2^u*3^v)-5+(5+c) := by
    rcases hc with rfl | rfl <;> omega
  exact ⟨prime_of_run_term hh hu hv (by omega) (Or.inr (by omega)) (h₁ ▸ hminus),
    prime_of_run_term hh hu hv (by omega) (Or.inl rfl) (h₂ ▸ hplus)⟩

private lemma halves {a b : ℕ} (ha : 13 ≤ a) (hb : 0 < b)
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    let N := 2^a*3^b
    (N/2-1).Prime ∧ (N/2+1).Prime ∧ (N/4-1).Prime := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a-2, by omega⟩
  let t := 2^u*3^b
  have ht : 290 < t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ u by omega)
    have h' := Nat.le_mul_of_pos_right (2^u) (pow_pos (by decide : 0 < 3) b)
    change 290 < 2^u*3^b
    omega
  have hN : 2^(u+2)*3^b = 4*t := by dsimp [t]; ring
  have hhalf : 2^(u+1)*3^b = 2*t := by dsimp [t]; ring
  have hpair := window_pair (c := 2) (u := u+1) (v := b) (Or.inl rfl)
    (by omega) hb (by omega) (by rw [hN,hhalf]; omega) hw
  have hcard := hw 1 (by decide)
  rw [hN] at hcard
  have hcard' : (4*(t-1)).primeFactors.card = 2 := by
    rwa [show 4*(t-1) = 4*t-5+1 by omega]
  have hq := prime_of_run_term (c := 4) (u := u) (v := b) (by decide)
    (by omega) hb (z := t-1) (by omega) (Or.inr (by change t-1+1=t; omega)) hcard'
  rw [hhalf] at hpair
  dsimp only
  rw [hN, show 4*t/2=2*t by omega, show 4*t/4=t by omega]
  exact ⟨hpair.1,hpair.2,hq⟩

private lemma thirds {a b : ℕ} (ha : 0 < a) (hb : 13 ≤ b)
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    let N := 2^a*3^b
    (N/3-1).Prime ∧ (N/3+1).Prime := by
  obtain ⟨v, rfl⟩ : ∃ v, b = v+1 := ⟨b-1, by omega⟩
  have hN : 2^a*3^(v+1) = 3*(2^a*3^v) := by ring
  have hlarge : 290 < 2^a*3^v := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ v by omega)
    have h' := Nat.le_mul_of_pos_left (3^v) (pow_pos (by decide : 0 < 2) a)
    omega
  have hh := window_pair (c := 3) (u := a) (v := v) (Or.inr rfl)
    ha (by omega) hlarge hN hw
  simpa [hN] using hh

/-- With b = 1 the term N-3 also forces a Mersenne prime. -/
private lemma mersenne_edge {a : ℕ} (ha : 13 ≤ a) (hr : a % 12 = 1)
    (hw : ∀ i < 9, (2^a*3^1 - 5 + i).primeFactors.card = 2) :
    (2^a-1).Prime := by
  let z := 2^a-1
  have hlow : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
  have he : z + 1 = 2^a := by dsimp [z]; omega
  have h4 : 4 ∣ 2^a := pow_dvd_pow 2 (show 2 ≤ a by omega)
  have hmod : (2:ℕ)^a % 3 = 2 := by
    obtain ⟨k,hk⟩ : Odd a := Nat.odd_iff.mpr (by omega)
    rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^2)]
    norm_num
  have hcop : z.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hw' := hw 2 (by decide)
  rw [pow_one, show 2^a*3-5+2 = z*3 by omega] at hw'
  have hc := pp_of_coprime_mul (rfl : z*3 = _) hcop (by omega) (by decide) hw'
  let p := z.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpw := pow_of_card_one hp (Nat.minFac_dvd z) (by omega) hc
  let n := z.factorization p
  change z = p^n at hpw
  have hn : n ≠ 0 := by intro e; simp [e] at hpw; omega
  have hpodd : Odd p := (Nat.odd_pow_iff hn).mp (hpw ▸ Nat.odd_iff.mpr (by omega))
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | hodd
  · have hs : z = (p^k)^2 := by rw [hpw,hk,pow_add,sq]
    have hm : (p^k)^2 % 4 ≠ 3 := by
      rw [Nat.pow_mod]
      have h := Nat.mod_lt (p^k) (by decide : 0 < 4)
      generalize p^k % 4 = r at *
      interval_cases r <;> decide
    omega
  · have e : (-(p : ℤ))^n - 1 = -(2:ℤ)^a := by
      rw [hodd.neg_pow]
      have : (p : ℤ)^n + 1 = 2^a := by exact_mod_cast hpw ▸ he
      omega
    have htwo := emultiplicity_pow_sub_pow_of_prime Int.prime_two
      (x := -(p:ℤ)) (y := 1) (by obtain ⟨k,hk⟩ := hpodd; omega)
      (by obtain ⟨k,hk⟩ := hpodd; omega) (n := n)
      (by exact_mod_cast (show ¬ 2 ∣ n by obtain ⟨k,hk⟩ := hodd; omega))
    simp only [one_pow,e,emultiplicity_neg] at htwo
    have hd : (2:ℤ)^a ∣ -(p:ℤ)-1 := by
      rw [pow_dvd_iff_le_emultiplicity, ← htwo, ← pow_dvd_iff_le_emultiplicity]
    have hd' : 2^a ∣ p+1 := by
      rw [← Int.natAbs_dvd_natAbs, show -(p:ℤ)-1 = -((p:ℤ)+1) by ring] at hd
      simpa only [Int.natAbs_neg, Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide, Int.natAbs_natCast, ← Nat.cast_one (R := ℤ), ← Nat.cast_add] using hd
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd'
    have hge := Nat.le_of_dvd (show 0 < z by omega) (Nat.minFac_dvd z)
    change p ≤ z at hge
    have : z = p := by omega
    change z.Prime
    exact this ▸ hp


/-- An odd base-three repunit with a composite index cannot be a prime power. -/
theorem prime_index {b p s : ℕ} (hb : 2 ≤ b) (hbodd : Odd b)
    (hp : p.Prime) (hpodd : Odd p) (he : 3^b-1 = 2*p^s) : b.Prime := by
  refine Nat.prime_iff_not_exists_mul_eq.mpr ⟨hb, ?_⟩
  rintro ⟨m,n,hm,hn,rfl⟩
  have hm2 : 2 ≤ m := by by_contra! hh; interval_cases m <;> simp_all
  have hn2 : 2 ≤ n := by by_contra! hh; interval_cases n <;> simp_all
  have hnodd : Odd n := (Nat.odd_mul.mp hbodd).2
  have hn3 : 3 ≤ n := by obtain ⟨k,hk⟩ := hnodd; omega
  let x := 3^m
  have hx : 9 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 3) hm2
  have hxodd : Odd x := (by decide : Odd 3).pow
  have ex : x^n-1 = 2*p^s := by simpa [x, pow_mul] using he
  obtain ⟨t,ht⟩ := hxodd
  have hex : x-1 = 2*t := by omega
  have htd := Nat.sub_one_dvd_pow_sub_one x n
  rw [ex, hex] at htd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) htd)
  have hk0 : k ≠ 0 := by intro e; simp [e] at hk; omega
  have hpx : p ∣ x-1 := by rw [hex,hk]; exact dvd_mul_of_dvd_right (dvd_pow_self p hk0) _
  have hx1 : 1 ≤ x := by omega
  have hpx' : ¬ p ∣ x := by
    intro hd
    have hd' : p ∣ x - (x-1) := Nat.dvd_sub hd hpx
    rw [show x-(x-1)=1 by omega] at hd'
    exact hp.not_dvd_one hd'
  have : Fact p.Prime := ⟨hp⟩
  have heval := padicValNat.pow_sub_pow hpodd (show 1 < x by omega) hpx hpx' (n := n) (by omega)
  simp only [one_pow] at heval
  have hxpos : x-1 ≠ 0 := by omega
  have hnp : n ≠ 0 := by omega
  have hepos : x^n-1 ≠ 0 := by rw [ex]; exact Nat.mul_ne_zero (by decide) (pow_ne_zero _ hp.ne_zero)
  have hd : p^s ∣ x^n-1 := ex ▸ dvd_mul_left _ _
  rw [padicValNat_dvd_iff_le hepos, heval, ← padicValNat.mul hxpos hnp,
    ← padicValNat_dvd_iff_le (Nat.mul_ne_zero hxpos hnp)] at hd
  have hcop : Nat.Coprime 2 (p^s) := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨k,hk⟩ := hpodd; omega : ¬2 ∣ p)).pow_right s
  have hdiv := hcop.mul_dvd_of_dvd_of_dvd (show 2 ∣ (x-1)*n by rw [hex]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdiv
  have hlarge := growth x n (by omega) hn3
  have hcmp := Nat.mul_le_mul_right n (show x-1 ≤ x+1 by omega)
  rw [Nat.mul_comm n] at hlarge
  omega

/-- On the a = 1 edge, the putative run forces the exponent b to be prime. -/
theorem boundary_prime {b : ℕ} (hb : 13 ≤ b) (hr : b % 12 = 1)
    (hw : ∀ i < 9, (2*3^b-5+i).primeFactors.card = 2) : b.Prime := by
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have hmod : 3^b % 4 = 3 := by
    obtain ⟨k,hk⟩ := ho
    rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3^2)]
    norm_num
  have hbig : 27 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ b by omega)
  let t := (3^b-1)/2
  have ht : 3^b - 1 = 2*t := by dsimp [t]; omega
  have hodd : Odd t := Nat.odd_iff.mpr (by omega)
  have hcop : t.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hcard := hw 3 (by decide)
  rw [show 2*3^b-5+3 = t*4 by omega] at hcard
  have hc := OMA.R_oeis_a064708_R1.pp_of_coprime_mul rfl (hcop.mul_right hcop)
    (by omega) (by decide) hcard
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he := OMA.R_oeis_a064708_R1.pow_of_card_one hp (Nat.minFac_dvd t) (by omega) hc
  have hd : p ∣ t := Nat.minFac_dvd _
  have hpo : Odd p := by
    rw [Nat.odd_iff]
    by_contra! hf
    have : 2 ∣ p := by omega
    have := this.trans hd
    obtain ⟨k,hk⟩ := hodd; omega
  exact prime_index (by omega) ho hp hpo (ht.trans (congrArg (2*·) he))


/-- A prime divisor of an odd prime-index repunit has full order unless
it divides the base minus one. A repeated divisor is Wieferich. -/
private lemma order_and_lift {x : ℤ} {b q : ℕ} (hb : b.Prime) (hq : q.Prime)
    (hx : ¬ (q:ℤ) ∣ x-1) (h : (q:ℤ) ∣ x^b-1) :
    b ∣ q-1 ∧ ((q:ℤ)^2 ∣ x^b-1 → (q:ℤ)^2 ∣ x^(q-1)-1) := by
  have : Fact b.Prime := ⟨hb⟩
  have : Fact q.Prime := ⟨hq⟩
  have cast_one (m : ℕ) (y : ℤ) : (y : ZMod m) = 1 ↔ (m:ℤ) ∣ y-1 := by
    rw [← Int.cast_one (R := ZMod m), ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨fun h => (dvd_neg.mp (by simpa only [neg_sub] using h)), fun h => (dvd_neg.mp (by simpa only [neg_sub] using h))⟩
  have hpow : (x : ZMod q)^b = 1 := by simpa using (cast_one q (x^b)).mpr h
  have hord := orderOf_eq_prime hpow (mt (cast_one q x).mp hx)
  have hne : (x : ZMod q) ≠ 0 := by
    intro hz
    simp [hz,zero_pow hb.ne_zero] at hpow
  have hd : b ∣ q-1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne
  refine ⟨hd, fun hh => ?_⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk,pow_mul]
  exact dvd_trans hh (sub_one_dvd_pow_sub_one _ _)

private lemma signed_lift {b q k base : ℕ} (hb : b.Prime) (hb' : Odd b)
    (hq : q.Prime) (evenq : Even (q-1)) (hk : 0 < k) (x : ℤ)
    (hs : ¬ (q:ℤ) ∣ x-1) (hd : (q:ℤ)^k ∣ x^b-1)
    (hsign : x^(q-1) = (base:ℤ)^(q-1)) :
    2*b ∣ q-1 ∧ (k = 1 ∨ base^(q-1) ≡ 1 [MOD q^2]) := by
  have ⟨horder,hwie⟩ := order_and_lift hb hq hs ((dvd_pow_self (q:ℤ) hk.ne').trans hd)
  refine ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hb'.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp evenq) horder, ?_⟩
  by_cases h : k = 1
  · exact Or.inl h
  right
  have hdiv := hwie ((pow_dvd_pow (q:ℤ) (show 2 ≤ k by omega)).trans hd)
  rw [hsign] at hdiv
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_of_dvd
  push_cast
  exact (show (q:ℤ)^2 ∣ 1 - (base:ℤ)^(q-1) by simpa only [neg_sub] using dvd_neg.mpr hdiv)

/-- If either normalized repunit is composite and a prime power, its
unique prime divisor is a base-three Wieferich prime congruent to 1 mod 2b. -/
theorem repunit_alternative {b q k : ℕ} (hb : b.Prime) (hb' : Odd b)
    (hq : q.Prime) (hq' : Odd q) (hk : 0 < k)
    (he : 3^b-1 = 2*q^k ∨ 3^b+1 = 4*q^k) :
    2*b ∣ q-1 ∧ (k = 1 ∨ 3^(q-1) ≡ 1 [MOD q^2]) := by
  have hq2 : q ≠ 2 := by obtain ⟨m,hm⟩ := hq'; omega
  have evenq := hq.even_sub_one hq2
  have hneg : ¬ (q:ℤ) ∣ (-3:ℤ)-1 := by
    intro h
    change (q:ℤ) ∣ -(4:ℤ) at h
    have : (q:ℤ) ∣ 4 := dvd_neg.mp h
    have h4 : q ∣ 2^2 := by exact_mod_cast this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h4))
  have hpos : ¬ (q:ℤ) ∣ (3:ℤ)-1 := by
    intro h
    change (q:ℤ) ∣ (2:ℤ) at h
    have : q ∣ 2 := by exact_mod_cast h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  rcases he with he | he
  · apply signed_lift hb hb' hq evenq hk 3 hpos _ rfl
    have hn : 0 < (3:ℕ)^b := by positivity
    have he' : (3:ℤ)^b - 1 = 2*(q:ℤ)^k := by
      have eqn : (3:ℤ)^b = 2*(q:ℤ)^k+1 := by exact_mod_cast (show 3^b = 2*q^k+1 by omega)
      omega
    rw [he']; exact dvd_mul_left _ _
  · apply signed_lift hb hb' hq evenq hk (-3) hneg _ (evenq.neg_pow _)
    have he' : (3:ℤ)^b+1 = 4*(q:ℤ)^k := by exact_mod_cast he
    rw [hb'.neg_pow]
    exact ⟨-4, by linarith⟩

private lemma odd_prime_power {t d : ℕ} (ht : 1 < t) (ho : Odd t)
    (hd : d = 4 ∨ d = 8) (hc : (t*d).primeFactors.card = 2) :
    ∃ q k : ℕ, q.Prime ∧ Odd q ∧ 0 < k ∧ t = q^k := by
  have h₂ : t.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).symm
  have hcop : t.Coprime d := by
    rcases hd with rfl | rfl
    · exact h₂.pow_right 2
    · exact h₂.pow_right 3
  have hcard := OMA.R_oeis_a064708_R1.pp_of_coprime_mul rfl hcop ht (by omega) hc
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have eqn := OMA.R_oeis_a064708_R1.pow_of_card_one hq (Nat.minFac_dvd t) (by omega) hcard
  have hk : t.factorization q ≠ 0 := by intro h; simp [h] at eqn; omega
  exact ⟨q,_,hq,(Nat.odd_pow_iff hk).mp (eqn ▸ ho),Nat.pos_of_ne_zero hk,eqn⟩

/-- Both base-three repunits forced by the a=1 edge are prime powers.
Any repeated prime factor must be base-three Wieferich. -/
theorem boundary_repunits {b : ℕ} (hb : b.Prime) (hb₁ : 13 ≤ b) (hr : b % 12 = 1)
    (hw : ∀ i < 9, (2*3^b-5+i).primeFactors.card = 2) :
    ∀ t ∈ ({(3^b-1)/2,(3^b+1)/4} : Finset ℕ),
      ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ t = q^k ∧ 2*b ∣ q-1 ∧
        (k = 1 ∨ 3^(q-1) ≡ 1 [MOD q^2]) := by
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have big : 27 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ b by omega)
  have hm : 3^b % 8 = 3 := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (3^2)]
    norm_num
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  have finish {d : ℕ} (hd : d = 4 ∨ d = 8) (hcard : (t*d).primeFactors.card = 2)
      (ht' : 1 < t) (hot : Odd t) (he : 3^b-1=2*t ∨ 3^b+1=4*t) :
      ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ t=q^k ∧ 2*b ∣ q-1 ∧
        (k=1 ∨ 3^(q-1) ≡ 1 [MOD q^2]) := by
    obtain ⟨q,k,hq,hqo,hk,eqn⟩ := odd_prime_power ht' hot hd hcard
    exact ⟨q,k,hq,hk,eqn,repunit_alternative hb ho hq hqo hk (eqn ▸ he)⟩
  rcases ht with rfl | rfl
  · apply finish (Or.inl (rfl : 4=4))
    · simpa only [show 2*3^b-5+3=(3^b-1)/2*4 by omega] using hw 3 (by decide)
    · omega
    · rw [Nat.odd_iff]; omega
    · left; omega
  · apply finish (Or.inr (rfl : 8=8))
    · simpa only [show 2*3^b-5+7=(3^b+1)/4*8 by omega] using hw 7 (by decide)
    · omega
    · rw [Nat.odd_iff]; omega
    · right; omega

/-- The remaining odd cofactor of N+3 on the binary edge is either prime
or a power of a base-two Wieferich prime. -/
theorem binary_edge {a : ℕ} (ha : a.Prime) (ha₁ : 13 ≤ a) (hr : a % 12 = 1)
    (hw : ∀ i < 9, (2^a*3-5+i).primeFactors.card = 2) :
    ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ (2^a+1)/3 = q^k ∧ 2*a ∣ q-1 ∧
      (k=1 ∨ 2^(q-1) ≡ 1 [MOD q^2]) := by
  have ho : Odd a := Nat.odd_iff.mpr (by omega)
  have hm : 2^a % 9 = 2 := by
    rw [show a = 6*(a/6)+1 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^6)]
    norm_num
  have big : 16 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ a by omega)
  have htwo := dvd_pow_self 2 (show a ≠ 0 by omega)
  let t := (2^a+1)/3
  have he : 2^a+1 = 3*t := by dsimp [t]; omega
  have ht : 1 < t := by omega
  have h3 : ¬3 ∣ t := by omega
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hc := hw 8 (by decide)
  rw [show 2^a*3-5+8=t*9 by omega] at hc
  have hc' := OMA.R_oeis_a064708_R1.pp_of_coprime_mul rfl (hcop.pow_right 2) ht (by decide) hc
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ t := Nat.minFac_dvd _
  have hq3 : q ≠ 3 := by rintro h; exact h3 (h ▸ hd)
  have hq2 : q ≠ 2 := by rintro h; have : 2 ∣ t := h ▸ hd; omega
  have eqn := OMA.R_oeis_a064708_R1.pow_of_card_one hq hd (by omega) hc'
  let k := t.factorization q
  change t=q^k at eqn
  have hk : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    simp [hzero] at eqn
    omega
  refine ⟨q,k,hq,hk,eqn,signed_lift ha ho hq (hq.even_sub_one hq2) hk (-2) ?_ ?_ ((hq.even_sub_one hq2).neg_pow _)⟩
  · intro h
    change (q:ℤ) ∣ -(3:ℤ) at h
    have : q ∣ 3 := by exact_mod_cast dvd_neg.mp h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this)
  · rw [ho.neg_pow]
    have ez : (2:ℤ)^a+1 = 3*(q:ℤ)^k := by exact_mod_cast (he.trans (congrArg (3*·) eqn))
    exact ⟨-3, by linarith⟩

/-- On the a = 1 edge, two positions must supply twin primes around N/3. -/
def H1 : Prop := ∀ b : ℕ, 13 ≤ b → b % 12 = 1 → b.Prime →
  let N := 2*3^b
  (N/3-1).Prime → (N/3+1).Prime →
  (∀ t ∈ ({(3^b-1)/2,(3^b+1)/4} : Finset ℕ),
    ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ t=q^k ∧ 2*b ∣ q-1 ∧ (k=1 ∨ 3^(q-1) ≡ 1 [MOD q^2])) →
  ∃ i ∈ ({0,1,4,6} : Finset ℕ), (N-5+i).primeFactors.card ≠ 2

/-- On the b = 1 edge, four positions must supply primes, including a Mersenne prime. -/
def H2 : Prop := ∀ a : ℕ, 13 ≤ a → a % 12 = 1 → a.Prime →
  let N := 2^a*3
  (N/2-1).Prime → (N/2+1).Prime → (N/4-1).Prime → (2^a-1).Prime →
  (∃ q k : ℕ, q.Prime ∧ 0 < k ∧ (2^a+1)/3=q^k ∧ 2*a ∣ q-1 ∧ (k=1 ∨ 2^(q-1) ≡ 1 [MOD q^2])) →
  ∃ i ∈ ({0,4,6} : Finset ℕ), (N-5+i).primeFactors.card ≠ 2

/-- In the interior, five primes are necessary. Only three odd terms remain. -/
def H3 : Prop := ∀ a b : ℕ, 13 ≤ a → 13 ≤ b → a % 12 = 1 → b % 12 = 1 →
  let N := 2^a*3^b
  (N/2-1).Prime → (N/2+1).Prime → (N/4-1).Prime → (N/3-1).Prime → (N/3+1).Prime →
  (N-5).primeFactors.card ≠ 2 ∨ (N-1).primeFactors.card ≠ 2 ∨ (N+1).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064708_R1.H1 := by
  intro leftEdge rightEdge interior a b ha hb hw
  by_cases ha1 : a = 1
  · subst a
    by_cases hb1 : b = 1
    · subst b
      have := hw 0 (by decide)
      norm_num at this
    have hb' : 13 ≤ b := by omega
    obtain ⟨p,q⟩ := thirds (by decide : 0 < 1) hb' hw
    have hp := boundary_prime hb' hb hw
    obtain ⟨i,hi,hbad⟩ := leftEdge b hb' hb hp p q (boundary_repunits hp hb' hb hw)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hbad (hw i (by omega))
  have ha' : 13 ≤ a := by omega
  by_cases hb1 : b = 1
  · subst b
    obtain ⟨p,q,r⟩ := halves ha' (by decide : 0 < 1) hw
    have hm := mersenne_edge ha' ha hw
    have hp := (Nat.prime_of_pow_sub_one_prime (by omega) hm).2
    obtain ⟨i,hi,hbad⟩ := rightEdge a ha' ha hp p q r hm (binary_edge hp ha' ha hw)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hbad (hw i (by omega))
  have hb' : 13 ≤ b := by omega
  obtain ⟨p,q,r⟩ := halves ha' (by omega) hw
  obtain ⟨s,t⟩ := thirds (by omega) hb' hw
  have hN := N_ge (a := a) (b := b) (by omega) (by omega)
  rcases interior a b ha' hb' ha hb p q r s t with h | h | h
  · exact h (hw 0 (by decide))
  · apply h
    simpa only [show 2^a*3^b-5+4 = 2^a*3^b-1 by omega] using hw 4 (by decide)
  · apply h
    simpa only [show 2^a*3^b-5+6 = 2^a*3^b+1 by omega] using hw 6 (by decide)

end OMA.R_oeis_a064708_R1_H1_R2
