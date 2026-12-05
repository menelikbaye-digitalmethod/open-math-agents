import OMAReductions.R_oeis_a190786_R1_H2_R1
import Mathlib

/-!
Split the odd-square branch divisible by 3 by the number of prime factors.
For exactly three primes, the two exponents away from 3 equal two. The larger
prime is forced by the smaller prime and the exponent of 3. Four congruence
classes of that exponent are excluded using square residues.
-/

namespace OMA.R_oeis_a190786_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

private theorem power_as_geometric (p e : ℕ) :
    (p:ℤ)^e = ((p:ℤ)-1) * ((∑ i ∈ range e, (p:ℕ)^i) : ℕ) + 1 := by
  have h := geom_sum_mul_add ((p:ℤ)-1) e
  rw [sub_add_cancel] at h
  push_cast
  rw [mul_comm _ (∑ i ∈ range e, (p:ℤ)^i)]
  exact h.symm

private theorem sigma_as_geometric (p e : ℕ) (hp : p.Prime) :
    ((sigma 1 (p^e) : ℕ) : ℤ) = (p:ℤ) * ((∑ i ∈ range e, (p:ℕ)^i) : ℕ) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ]
  change ((((∑ i ∈ range e, (p:ℕ)^i) : ℕ) + p^e : ℕ) : ℤ) = _
  push_cast
  rw [power_as_geometric p e]
  push_cast
  ring

private theorem geometric_ge (p e i : ℕ) (hi : i < e) :
    p^i ≤ ((∑ i ∈ range e, (p:ℕ)^i) : ℕ) := by
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

private theorem geometric_min (p e : ℕ) (he : 2 ≤ e) :
    p+1 ≤ ((∑ i ∈ range e, (p:ℕ)^i) : ℕ) := by
  calc
    p+1 = ∑ i ∈ range 2, p^i := by simp [sum_range_succ, add_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono he) (fun _ _ _ => Nat.zero_le _)

private theorem geometric_even (p e : ℕ) (he : 2 ≤ e) (hev : Even e) :
    e = 2 ∨ p^3 ≤ ((∑ i ∈ range e, (p:ℕ)^i) : ℕ) := by
  obtain ⟨w, hw⟩ := hev
  by_cases h : e = 2
  · exact Or.inl h
  · exact Or.inr (geometric_ge p e 3 (by omega))

private theorem cofactor_algebra (K p q a b : ℤ)
    (hK : 3 ≤ K) (hp : 5 ≤ p) (hpq : p < q) (hsep : p+2 ≤ K ∨ K < p)
    (ha : p+1 ≤ a) (hb : q+1 ≤ b)
    (hlargeA : a=p+1 ∨ p^3≤a)
    (hlargeB : b=q+1 ∨ q^3≤b)
    (heq : (K-1)*(p*a+1)*(q*b+1) = K*((p-1)*a+1)*((q-1)*b+1)+3) :
    K < p ∧ p < 2*K ∧ a = p+1 ∧ b = q+1 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hab : 0 < a*b := mul_pos ha0 hb0
  have hkp : 0 ≤ K-1 := by omega
  have hpp : 0 ≤ p-1 := by omega
  have hqp : 0 ≤ q-1 := by omega
  have hpa : 0 < (p-1)*a+1 := by positivity
  have hqb : 0 < (q-1)*b+1 := by positivity
  have hKp : K < p := by
    rcases hsep with hsmall | hbig
    · have hstep : (K-1)*a - ((p-1)*a+1) ≥ 1 := by
        have hmul := mul_le_mul_of_nonneg_right (show 2 ≤ K-p by omega) ha0.le
        nlinarith only [hmul, ha, hp]
      have htoo := mul_le_mul_of_nonneg_right hstep hqb.le
      have haux : 3 < (q-1)*b+1 := by
        have hmul := mul_le_mul_of_nonneg_right (show 4 ≤ q-1 by omega) hb0.le
        linarith only [hmul, hb, hp, hpq]
      have hpos : 0 ≤ (K-1)*(((p-1)*a+1)*b+a*b) := by positivity
      nlinarith only [heq, htoo, haux, hpos]
    · exact hbig
  let u := p-K
  let v := q-K
  let δ := K*(p+q-1)-p*q
  have hu : 0 < u := by dsimp [u]; omega
  have hv : u < v := by dsimp [u,v]; omega
  have hv0 : 0 < v := hu.trans hv
  have huva : δ*(a*b) = u*a+v*b+4 := by
    dsimp [δ,u,v]
    nlinarith only [heq]
  have hδ : 0 < δ := by
    have hrhs : 0 < u*a+v*b+4 := by positivity
    exact pos_of_mul_pos_left (huva ▸ hrhs) hab.le
  have hprod : u*v < K*(K-1) := by
    dsimp [δ] at hδ
    dsimp [u,v]
    nlinarith only [hδ]
  have hp2 : p < 2*K := by
    by_contra! hp2
    have huK : K ≤ u := by dsimp [u]; omega
    have hvK : K ≤ v := huK.trans hv.le
    have hbound := mul_le_mul huK hvK (by omega : 0 ≤ K) hu.le
    nlinarith only [hbound, hprod, hK]
  have hq2 : q < p^2 := by
    have h1u : 1 ≤ u := by omega
    have hub := mul_le_mul_of_nonneg_right h1u hv0.le
    have hpK := mul_le_mul (show K ≤ p by omega) (show K ≤ p by omega)
      (by omega : 0 ≤ K) (by omega : 0 ≤ p)
    dsimp [v] at hub
    nlinarith only [hub, hpK, hprod]
  have hδab := mul_le_mul_of_nonneg_right (show 1 ≤ δ by omega) hab.le
  have haeq : a = p+1 := by
    rcases hlargeA with he | hlarge
    · exact he
    exfalso
    have hbu : 2*u ≤ b := by dsimp [u]; omega
    have h2ua := mul_le_mul_of_nonneg_right hbu ha0.le
    have hvp : v+1 ≤ p^2 := by dsimp [v]; omega
    have hpow := mul_le_mul_of_nonneg_right (show 4 ≤ p by omega) (sq_nonneg p)
    have h4v : 4*(v+1) ≤ a := by nlinarith only [hvp, hpow, hlarge]
    have h4vb := mul_le_mul_of_nonneg_right h4v hb0.le
    nlinarith only [h2ua, h4vb, hδab, huva, hab, hb, hpq, hp]
  have hbeq : b = q+1 := by
    rcases hlargeB with he | hlarge
    · exact he
    exfalso
    have hstep : (δ*a-v)*b = u*a+4 := by nlinarith only [huva]
    have hpos : 0 < (δ*a-v)*b := by rw [hstep]; positivity
    have hc : 1 ≤ δ*a-v := by
      have := pos_of_mul_pos_left hpos hb0.le
      omega
    have hbound := mul_le_mul_of_nonneg_right hc hb0.le
    have hup : u ≤ p := by dsimp [u]; omega
    have hpbound := mul_le_mul_of_nonneg_right hup ha0.le
    have hpp1 : p+1 ≤ q := by omega
    have hqq := mul_le_mul hpp1 hpp1 (by omega : 0 ≤ p+1) (by omega : 0 ≤ q)
    have hpow := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (sq_nonneg q)
    rw [haeq] at hstep hpbound hbound
    nlinarith only [hbound, hstep, hpbound, hqq, hpow, hlarge, hp]
  exact ⟨hKp, hp2, haeq, hbeq⟩

private theorem exponent_eq_two (p e : ℕ) (hp : 5 ≤ p) (he : 2 ≤ e)
    (hev : Even e) (hg : ((∑ i ∈ range e, (p:ℕ)^i) : ℕ) = p+1) : e = 2 := by
  rcases geometric_even p e he hev with h | h
  · exact h
  · have h1 := mul_le_mul_of_nonneg_right (show 2 ≤ p by omega) (Nat.zero_le p)
    have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) (Nat.zero_le (p*p))
    rw [hg] at h
    nlinarith only [h, h1, h2, hp]

private theorem cofactor_sigma (e f g p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q)
    (hs : 2*sigma 1 (3^e*p^f*q^g) = 3*(3^e*p^f*q^g+1)) :
    (((3^(e+1):ℕ):ℤ)-1)*((p:ℤ)*((∑ i ∈ range f, (p:ℕ)^i) : ℕ)+1)*((q:ℤ)*((∑ i ∈ range g, (q:ℕ)^i) : ℕ)+1) =
      ((3^(e+1):ℕ):ℤ)*(((p:ℤ)-1)*((∑ i ∈ range f, (p:ℕ)^i) : ℕ)+1)*(((q:ℤ)-1)*((∑ i ∈ range g, (q:ℕ)^i) : ℕ)+1)+3 := by
  have h3 : Nat.Prime 3 := by decide
  have h3p' := Nat.coprime_pow_primes e f h3 hp (by omega)
  have h3q := Nat.coprime_pow_primes e g h3 hq (by omega)
  have hpq' := Nat.coprime_pow_primes f g hp hq (by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime (h3q.mul_left hpq'),
    isMultiplicative_sigma.map_mul_of_coprime h3p'] at hs
  have hsZ := congrArg (Nat.cast : ℕ → ℤ) hs
  push_cast only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hsZ
  rw [sigma_as_geometric 3 e h3, sigma_as_geometric p f hp, sigma_as_geometric q g hq,
    power_as_geometric p f, power_as_geometric q g] at hsZ
  have hpow3 : (3:ℤ)^e = 2*(((∑ i ∈ range e, (3:ℕ)^i) : ℕ):ℤ)+1 := by
    simpa using power_as_geometric 3 e
  have hKz : ((3^(e+1):ℕ):ℤ) = 2*(3:ℤ)*((∑ i ∈ range e, (3:ℕ)^i) : ℕ)+3 := by
    push_cast
    rw [pow_succ, hpow3]
    push_cast
    ring
  have hKs : ((3^(e+1):ℕ):ℤ) = 3*((3^e:ℕ):ℤ) := by
    rw [pow_succ]
    push_cast
    ring
  conv_lhs => rw [hKz]
  conv_rhs => rw [hKs]
  push_cast
  norm_num at hsZ
  nlinarith only [hsZ]

/-- A three-prime odd-square solution divisible by 3 has both other exponents equal to 2. -/
theorem three_prime_exponents (e f g p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q) (hf : 2 ≤ f) (hg : 2 ≤ g)
    (hfe : Even f) (hge : Even g)
    (hs : 2*sigma 1 (3^e*p^f*q^g) = 3*(3^e*p^f*q^g+1)) :
    3^(e+1) < p ∧ p < 2*3^(e+1) ∧ f=2 ∧ g=2 := by
  have h3 : Nat.Prime 3 := by decide
  have hoddP : Odd p := hp.odd_of_ne_two (by omega)
  have hoddK : Odd ((3:ℕ)^(e+1)) := (by decide : Odd (3:ℕ)).pow
  have hneK : p ≠ 3^(e+1) := by
    intro he
    have hd : p ∣ (3:ℕ)^(e+1) := he ▸ dvd_rfl
    have h := (Nat.prime_dvd_prime_iff_eq hp h3).mp (hp.dvd_of_dvd_pow hd)
    omega
  have hsep : p+2 ≤ 3^(e+1) ∨ 3^(e+1) < p := by
    obtain ⟨a, ha⟩ := hoddP
    obtain ⟨b, hb⟩ := hoddK
    omega
  have hp5 : 5 ≤ p := by
    obtain ⟨a, ha⟩ := hoddP
    omega
  have hK : 3 ≤ (3:ℕ)^(e+1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ e+1 by omega)
  have hs' := cofactor_sigma e f g p q hp hq h3p hpq hs
  have hlarge (r t : ℕ) (ht : 2 ≤ t) (hte : Even t) :
      ((((∑ i ∈ range t, (r:ℕ)^i) : ℕ):ℕ):ℤ) = (r:ℤ)+1 ∨ (r:ℤ)^3 ≤ ((∑ i ∈ range t, (r:ℕ)^i) : ℕ) := by
    rcases geometric_even r t ht hte with rfl | ht'
    · left
      simp [sum_range_succ, add_comm]
    · right
      exact_mod_cast ht'
  have hSepZ : (p:ℤ)+2 ≤ ((3^(e+1):ℕ):ℤ) ∨ ((3^(e+1):ℕ):ℤ) < p := by
    rcases hsep with hl | hr
    · left; exact_mod_cast hl
    · right; exact_mod_cast hr
  obtain ⟨hlo, hhi, hpExp, hqExp⟩ := cofactor_algebra ((3^(e+1):ℕ):ℤ) p q
    (((∑ i ∈ range f, (p:ℕ)^i) : ℕ)) (((∑ i ∈ range g, (q:ℕ)^i) : ℕ))
    (by exact_mod_cast hK) (by exact_mod_cast hp5) (by exact_mod_cast hpq) hSepZ
    (by exact_mod_cast geometric_min p f hf) (by exact_mod_cast geometric_min q g hg)
    (hlarge p f hf hfe) (hlarge q g hg hge) hs'
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi,
    exponent_eq_two p f hp5 hf hfe (by exact_mod_cast hpExp),
    exponent_eq_two q g (by omega) hg hge (by exact_mod_cast hqExp)⟩

private theorem quotient_candidate (K p q : ℕ) (hK : 3 ≤ K)
    (hp : K < p) (hq : p < q)
    (hs : (K-1)*(p^2+p+1)*(q^2+q+1)=K*p^2*q^2+3) :
    let a := (K-1)*(p^2+p+1)
    let c := p^2-(K-1)*(p+1)
    0 < c ∧ q=a/c+1 := by
  let a := (K-1)*(p^2+p+1)
  let c := p^2-(K-1)*(p+1)
  change 0<c ∧ q=a/c+1
  have hK1 : 1 ≤ K := by omega
  have hpb : (K-1)*(p+1) < p^2 := by
    have h := Nat.mul_le_mul_right (p+1) (show K-1 ≤ p-2 by omega)
    have h2 : p-2+2 = p := by omega
    nlinarith only [h, h2]
  have hc : 0 < c := Nat.sub_pos_of_lt hpb
  have hcp : c+(K-1)*(p+1)=p^2 := Nat.sub_add_cancel hpb.le
  have ha3 : 3 < a := by
    have hs' : 4 ≤ p^2+p+1 := by
      have : 0 ≤ p^2 := Nat.zero_le _
      omega
    exact lt_of_lt_of_le (by decide : 3 < 8)
      (Nat.mul_le_mul (by omega : 2 ≤ K-1) hs')
  have hsZ : ((K:ℤ)-1)*((p:ℤ)^2+p+1)*((q:ℤ)^2+q+1)=(K:ℤ)*p^2*q^2+3 := by
    simpa [Nat.cast_sub hK1] using congrArg (Nat.cast : ℕ → ℤ) hs
  have haZ : (a:ℤ) = ((K:ℤ)-1)*((p:ℤ)^2+p+1) := by
    unfold a
    push_cast [Nat.cast_sub hK1]
    rfl
  have hcZ : (c:ℤ) = (p:ℤ)^2-((K:ℤ)-1)*((p:ℤ)+1) := by
    have h : (c:ℤ) + ((K:ℤ)-1)*((p:ℤ)+1) = (p:ℤ)^2 := by
      simpa [Nat.cast_sub hK1] using congrArg (Nat.cast : ℕ → ℤ) hcp
    linarith
  have hprod : ((c:ℤ)*q-a)*q=(a:ℤ)-3 := by
    rw [haZ, hcZ]
    nlinarith only [hsZ]
  have ha3Z : (3:ℤ) < a := by exact_mod_cast ha3
  have hq0Z : 0 < (q:ℤ) := by exact_mod_cast (show 0<q by omega)
  have hp1 := pos_of_mul_pos_left (hprod ▸ sub_pos.mpr ha3Z) hq0Z.le
  have hp2 : (c:ℤ)*q-a < c := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right h hq0Z.le
    nlinarith only [h', hprod, hp1]
  have hgt : a < q*c := by
    exact_mod_cast (show (a:ℤ) < (q:ℤ)*c by nlinarith only [hp1])
  have hlt : q*c < a+c := by
    exact_mod_cast (show (q:ℤ)*c < (a:ℤ)+c by nlinarith only [hp2])
  have hdiv1 : a/c < q := (Nat.div_lt_iff_lt_mul hc).2 hgt
  have hcomp : (q-1)*c+c=q*c := by
    calc
      (q-1)*c+c = (q-1+1)*c := by rw [add_mul, one_mul]
      _ = q*c := by rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  have hdiv2 : q-1 ≤ a/c := (Nat.le_div_iff_mul_le hc).2 (by omega)
  exact ⟨hc, by omega⟩

private theorem square_cofactor_polynomial (e p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q)
    (hs : 2*sigma 1 (3^e*p^2*q^2) = 3*(3^e*p^2*q^2+1)) :
    (3^(e+1)-1)*(p^2+p+1)*(q^2+q+1)=3^(e+1)*p^2*q^2+3 := by
  have hK : 3 ≤ (3:ℕ)^(e+1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ e+1 by omega)
  have hz := cofactor_sigma e 2 2 p q hp hq h3p hpq hs
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add,
  Nat.cast_add, Nat.cast_one] at hz
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub (show 1 ≤ 3^(e+1) by omega)]
  push_cast at hz
  nlinarith only [hz]

/-- At a fixed exponent of 3 and smaller remaining prime, the larger prime is forced. -/
theorem three_prime_candidate (e f g p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q) (hf : 2 ≤ f) (hg : 2 ≤ g)
    (hfe : Even f) (hge : Even g)
    (hs : 2*sigma 1 (3^e*p^f*q^g) = 3*(3^e*p^f*q^g+1)) :
    let K := 3^(e+1)
    K < p ∧ p < 2*K ∧ f=2 ∧ g=2 ∧
      q = ((K-1)*(p^2+p+1))/(p^2-(K-1)*(p+1))+1 := by
  obtain ⟨hlo, hhi, rfl, rfl⟩ := three_prime_exponents e f g p q hp hq h3p hpq hf hg hfe hge hs
  refine ⟨hlo, hhi, rfl, rfl, ?_⟩
  have hK : 3 ≤ (3:ℕ)^(e+1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ e+1 by omega)
  exact (quotient_candidate (3^(e+1)) p q hK hlo hpq
    (square_cofactor_polynomial e p q hp hq h3p hpq hs)).2

private theorem three_sigma (e : ℕ) :
    2*sigma 1 (3^e)+1 = 3^(e+1) := by
  have hz := sigma_as_geometric 3 e (by decide)
  have hp := power_as_geometric 3 e
  apply Int.ofNat_inj.mp
  push_cast
  rw [pow_succ]
  push_cast at hz hp
  linarith only [hz, hp]

/-- A modulus where -3 is a nonsquare excludes exponents for which 3^(e+1) is 1. -/
theorem square_cofactor_exponent (b d e r : ℕ) [NeZero b]
    (hperiod : (3:ZMod b)^d = 1) (hnonsquare : ∀ x : ZMod b, x^2+3 ≠ 0)
    (hed : d ∣ e+1) (hc : Nat.Coprime (3^e) (r^2)) :
    2*sigma 1 (3^e*r^2) ≠ 3*(3^e*r^2+1) := by
  obtain ⟨t, ht⟩ := hed
  have hK : (3:ZMod b)^(e+1) = 1 := by rw [ht, pow_mul, hperiod, one_pow]
  intro h
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
  have hmod := congrArg (Nat.cast : ℕ → ZMod b) h
  have hcoeff := congrArg (Nat.cast : ℕ → ZMod b) (three_sigma e)
  push_cast at hmod hcoeff
  rw [hK] at hcoeff
  have hzero : 2*(sigma 1 (3^e):ZMod b)=0 := by
    simpa using congrArg (fun x : ZMod b => x-1) hcoeff
  apply hnonsquare (r:ZMod b)
  calc
    (r:ZMod b)^2+3 = (3:ZMod b)^(e+1)*(r:ZMod b)^2+3 := by rw [hK, one_mul]
    _ = 3*((3:ZMod b)^e*(r:ZMod b)^2+1) := by rw [pow_succ]; ring
    _ = 2*((sigma 1 (3^e):ℕ):ZMod b)*((sigma 1 (r^2):ℕ):ZMod b) := by
      rw [mul_assoc, hmod]
    _ = 0 := by rw [hzero, zero_mul]

theorem square_cofactor_exclusions (e r : ℕ)
    (hc : Nat.Coprime (3^e) (r^2))
    (h : 5 ∣ e+1 ∨ 11 ∣ e+1 ∨ 23 ∣ e+1 ∨ 29 ∣ e+1) :
    2*sigma 1 (3^e*r^2) ≠ 3*(3^e*r^2+1) := by
  rcases h with h | h | h | h
  · exact square_cofactor_exponent 11 5 e r (by decide +kernel) (by decide +kernel) h hc
  · exact square_cofactor_exponent 23 11 e r (by decide +kernel) (by decide +kernel) h hc
  · exact square_cofactor_exponent 47 23 e r (by decide +kernel) (by decide +kernel) h hc
  · exact square_cofactor_exponent 59 29 e r (by decide +kernel) (by decide +kernel) h hc

private theorem three_prime_represent (n : ℕ) (hn : n ≠ 0) (hodd : Odd n)
    (hcard : n.primeFactors.card = 3) (h3 : 3 ∣ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ p < q ∧
      n.primeFactors = {3,p,q} ∧
      n = 3^(n.factorization 3)*p^(n.factorization p)*q^(n.factorization q) := by
  have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn⟩
  let rest := n.primeFactors.erase 3
  have htwo : rest.card = 2 := by
    change (n.primeFactors.erase 3).card = 2
    rw [card_erase_of_mem h3m, hcard]
  obtain ⟨x,y,hxy,hrest⟩ := card_eq_two.mp htwo
  have hx : x ∈ rest := by simp [hrest]
  have hy : y ∈ rest := by simp [hrest]
  have hlt {z : ℕ} (hz : z ∈ rest) : 3 < z := by
    obtain ⟨hz3, hzm⟩ := mem_erase.mp hz
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hzm
    have hzo := Odd.of_dvd_nat hodd hd
    obtain ⟨t, ht⟩ := hzo
    have := hp.two_le
    omega
  have build {p q : ℕ} (hpq : p < q) (hp : p ∈ rest) (hq : q ∈ rest)
      (hordered : rest = {p,q}) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ p < q ∧
         n.primeFactors = {3,p,q} ∧
         n = 3^(n.factorization 3)*p^(n.factorization p)*q^(n.factorization q) := by
    have hp' := Nat.mem_primeFactors.mp (mem_erase.mp hp).2
    have hq' := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
    have hset : n.primeFactors = {3,p,q} := by
      rw [← insert_erase h3m]
      change insert 3 rest = _
      rw [hordered]
    refine ⟨p,q,hp'.1,hq'.1,hlt hp,hpq,hset,?_⟩
    have hprod := (Nat.prod_factorization_pow_eq_self hn).symm
    change n = ∏ r ∈ n.factorization.support, r^(n.factorization r) at hprod
    rw [Nat.support_factorization, hset, prod_insert, prod_insert, prod_singleton] at hprod
    · simpa [mul_assoc] using hprod
    · simp [hpq.ne]
    · have hpp := hlt hp
      have hqq := hlt hq
      simp [show 3 ≠ p by omega, show 3 ≠ q by omega]
  rcases lt_or_gt_of_ne hxy with hl | hr
  · exact build hl hx hy hrest
  · exact build hr hy hx (hrest.trans (pair_comm x y))

/-- Exact normal form for the three-prime branch when all valuation exponents are even. -/
theorem three_prime_solution (n : ℕ) (hn : n ≠ 0) (hodd : Odd n)
    (hev : ∀ p, Even (n.factorization p)) (hcard : n.primeFactors.card = 3)
    (h3 : 3 ∣ n) (hs : 2*sigma 1 n = 3*(n+1)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      let e := n.factorization 3
      let K := 3^(e+1)
      2 ≤ e ∧ Even e ∧ K < p ∧ p < 2*K ∧
      n = 3^e*p^2*q^2 ∧
      q = ((K-1)*(p^2+p+1))/(p^2-(K-1)*(p+1))+1 := by
  obtain ⟨p,q,hp,hq,h3p,hpq,hset,hfact⟩ := three_prime_represent n hn hodd hcard h3
  have hz (r : ℕ) (hr : r ∈ n.primeFactors) : 2 ≤ n.factorization r := by
    have h0 : n.factorization r ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hr
    obtain ⟨t, ht⟩ := hev r
    omega
  have h3e := hz 3 (by simp [hset])
  have hpe := hz p (by simp [hset])
  have hqe := hz q (by simp [hset])
  have hs' := hs
  rw [hfact] at hs'
  obtain ⟨hlo,hhi,hf,hg,hcand⟩ := three_prime_candidate (n.factorization 3)
    (n.factorization p) (n.factorization q) p q hp hq h3p hpq hpe hqe (hev p) (hev q) hs'
  exact ⟨p,q,hp,hq,hpq,h3e,hev 3,hlo,hhi,by simpa [hf,hg] using hfact,hcand⟩

/-- The outstanding three-prime case as a search over e and the smaller prime. -/
def H1 : Prop := ∀ e p q : ℕ, 2 ≤ e → Even e →
  ¬ (5 ∣ e+1 ∨ 11 ∣ e+1 ∨ 23 ∣ e+1 ∨ 29 ∣ e+1) →
  p.Prime → q.Prime → p < q →
  let K := 3^(e+1)
  K < p → p < 2*K →
  q = ((K-1)*(p^2+p+1))/(p^2-(K-1)*(p+1))+1 →
  (K-1)*(p^2+p+1)*(q^2+q+1) ≠ K*p^2*q^2+3

/-- The outstanding branch with at least four distinct prime factors including 3. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Odd m →
  let n := 2*m-1
  (∀ p, Even (n.factorization p)) → 4 ≤ n.primeFactors.card → 3 ∣ n →
  (∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ n → 3^(n.factorization 3+1) ≤ q) →
  sigma 1 n ≠ 3*m

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1_H2_R1.H1 := by
  intro hThree hFour m hm hmo
  let n := 2*m-1
  change (∀ p, Even (n.factorization p)) → 3 ≤ n.primeFactors.card → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ n → 3^(n.factorization 3+1) ≤ q) →
    sigma 1 n ≠ 3*m
  intro he hcard h3 hbound hs
  by_cases hc : n.primeFactors.card = 3
  · have hn : n ≠ 0 := by dsimp [n]; omega
    have hodd : Odd n := ⟨m-1, by dsimp [n]; omega⟩
    have hnAdd : n+1=2*m := by dsimp [n]; omega
    have hEq : 2*sigma 1 n = 3*(n+1) := by rw [hs, hnAdd]; omega
    obtain ⟨p,q,hp,hq,hpq,he2,hee,hlo,hhi,hfact,hcand⟩ :=
      three_prime_solution n hn hodd he hc h3 hEq
    let e := n.factorization 3
    change n = 3^e*p^2*q^2 at hfact
    have hp3 : 3 < p := by
      have hK : 3 ≤ (3:ℕ)^(e+1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ e+1 by omega)
      exact hK.trans_lt hlo
    have hEq' := hEq
    rw [hfact] at hEq'
    by_cases hex : 5 ∣ e+1 ∨ 11 ∣ e+1 ∨ 23 ∣ e+1 ∨ 29 ∣ e+1
    · have h3p := Nat.coprime_pow_primes e 2 Nat.prime_three hp (by omega)
      have h3q := Nat.coprime_pow_primes e 2 Nat.prime_three hq (by omega)
      have hcop : Nat.Coprime (3^e) ((p*q)^2) := by
        rw [mul_pow]
        exact h3p.mul_right h3q
      apply square_cofactor_exclusions e (p*q) hcop hex
      simpa [mul_pow, mul_assoc] using hEq'
    · exact hThree e p q he2 hee hex hp hq hpq hlo hhi hcand
        (square_cofactor_polynomial e p q hp hq hp3 hpq hEq')
  · have hcard' : 4 ≤ n.primeFactors.card := by omega
    exact hFour m hm hmo he hcard' h3 hbound hs

end OMA.R_oeis_a190786_R1_H2_R1_H1_R1
