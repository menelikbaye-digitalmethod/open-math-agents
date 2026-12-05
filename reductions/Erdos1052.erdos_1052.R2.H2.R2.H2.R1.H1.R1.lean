import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-! A fork at a seed prime has distinct seed companions for the large prime divisors of its order quotient. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1

open scoped BigOperators

/-- The two fork children and a prime-order companion cannot all be arbitrarily large. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2^a+1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
      let d := orderOf (2 : ZMod q)/2
      ∀ ell z : ℕ, ell.Prime → max c 2 < ell → ell ∣ a/d →
        z ∈ S → z ≠ q → z ∣ 2^a+1 → ¬z ∣ 1+q → orderOf (-(2^d : ZMod z)) = ell →
        min (min p r) z ≤ B

/-- Bound fork children when the exponent divided by the root's half-order has bounded prime factors. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ M : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2^a+1 →
      (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → min p r ≤ B

/-- A prime in a seed has a unique half-order. The exponent divided by
that half-order is odd. -/
theorem half_order {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hodd : p ≠ 2)
    (hseed : p ∣ 2^a+1) :
    let d := orderOf (2 : ZMod p) / 2
    0 < d ∧ d ∣ a ∧ Odd (a / d) ∧ orderOf (2 : ZMod p) = 2*d ∧ p ∣ 2^d+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := orderOf (2 : ZMod p)
  have hn2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hdiff : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply hn2
    linear_combination -h
  have hz : (2 : ZMod p)^a = -1 := by
    have he := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hseed
    push_cast at he
    linear_combination he
  have hdbl : k ∣ 2*a := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm 2 a, pow_mul, hz]
    norm_num)
  have hn : ¬ k ∣ a := fun h => hdiff (hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hkp : 0 < k := Nat.pos_of_dvd_of_pos hdbl (by omega)
  have heven : Even k := by
    by_contra odd
    have cop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp odd)
    exact hn (cop.dvd_of_dvd_mul_left hdbl)
  let d := k / 2
  have hkd : k = 2*d := by
    obtain ⟨u, hu⟩ := heven
    dsimp [d]
    omega
  have hd : 0 < d := by omega
  have hda : d ∣ a := by
    rw [hkd] at hdbl
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hdbl
  have hac := Nat.mul_div_cancel' hda
  have hquo : Odd (a/d) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨u,hu⟩
    apply hn
    refine ⟨u,?_⟩
    rw [hkd, ← hac, hu]
    ring
  have nohalf : (2 : ZMod p)^d ≠ 1 := by
    intro h
    have hx : k ∣ d := orderOf_dvd_of_pow_eq_one h
    have := Nat.le_of_dvd hd hx
    omega
  have hs : ((2 : ZMod p)^d)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm d 2, ← hkd]
    exact pow_orderOf_eq_one _
  have minus := (sq_eq_one_iff.mp hs).resolve_left nohalf
  have div : p ∣ 2^d+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    linear_combination minus)
  exact ⟨hd,hda,hquo,hkd,div⟩

/-- A prime factor of the cyclotomic quotient has order ell at the negative base. -/
theorem prime_lift_companion {x ell : ℕ} (hx : 2 ≤ x) (prime : ell.Prime) (odd : Odd ell)
    (hsq : ¬ ell^2 ∣ x^ell+1) :
    ∃ z : ℕ, z.Prime ∧ z ∣ x^ell+1 ∧ ¬ z ∣ x+1 ∧ orderOf (-(x : ZMod z)) = ell ∧ ell < z := by
  have hd : x+1 ∣ x^ell+1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q, product⟩ := hd
  have grows : x < x^ell := by
    calc
      x = x^1 := (pow_one _).symm
      _ < x^ell := Nat.pow_lt_pow_right (by omega) prime.one_lt
  have qlarge : 1 < Q := by
    by_contra! h
    have upper := Nat.mul_le_mul_left (x+1) h
    rw [← product, Nat.mul_one] at upper
    omega
  obtain ⟨z, zprime, zQ⟩ := Nat.exists_prime_and_dvd (n := Q) (by omega)
  have whole : z ∣ x^ell+1 := product ▸ dvd_mul_of_dvd_right zQ _
  let : Fact z.Prime := ⟨zprime⟩
  let : Fact ell.Prime := ⟨prime⟩
  have ident : (Q : ℤ) = ∑ i ∈ Finset.range ell, (-(x : ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x : ℤ) ≠ 0 by positivity)
    have sum := geom_sum_mul_neg (-(x : ℤ)) ell
    rw [odd.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at sum
    have prodInt : (x : ℤ)^ell+1 = (x+1)*Q := by exact_mod_cast product
    rw [sum]
    linarith
  have geom : (Q : ZMod z) = ∑ i ∈ Finset.range ell, (-(x : ZMod z))^i := by
    have h := congrArg (fun t : ℤ => (t : ZMod z)) ident
    push_cast at h
    exact h
  have zQzero := (ZMod.natCast_eq_zero_iff Q z).mpr zQ
  have fresh : ¬z ∣ x+1 := by
    intro old
    have oldZero := (ZMod.natCast_eq_zero_iff (x+1) z).mpr old
    push_cast at oldZero
    have negOne : -(x : ZMod z) = 1 := by linear_combination -oldZero
    have ellZero : (ell : ZMod z) = 0 := by
      rw [negOne] at geom
      simpa [zQzero] using geom.symm
    have same := (Nat.prime_dvd_prime_iff_eq zprime prime).mp
      ((ZMod.natCast_eq_zero_iff ell z).mp ellZero)
    subst z
    apply hsq
    rw [product, pow_two]
    exact Nat.mul_dvd_mul old zQ
  have zero := (ZMod.natCast_eq_zero_iff (x^ell+1) z).mpr whole
  push_cast at zero
  have lift : (-(x : ZMod z))^ell = 1 := by rw [odd.neg_pow]; linear_combination -zero
  have neOne : -(x : ZMod z) ≠ 1 := by
    intro h
    apply fresh
    apply (ZMod.natCast_eq_zero_iff (x+1) z).mp
    push_cast
    linear_combination -h
  have ord := orderOf_eq_prime lift neOne
  have neZero : -(x : ZMod z) ≠ 0 := by
    intro h
    rw [h, zero_pow prime.ne_zero] at lift
    exact zero_ne_one lift
  have div := ZMod.orderOf_dvd_card_sub_one neZero
  rw [ord] at div
  have z2 := zprime.two_le
  have lz : ell ≤ z-1 := Nat.le_of_dvd (by omega) div
  exact ⟨z,zprime,whole,fresh,ord,by omega⟩

/-- A prime larger than the fixed core cannot be repeated in a seed. -/
theorem seed_square_large {a c ell : ℕ} {S : Finset ℕ} (hc : 0 < c) (prime : ell.Prime)
    (large : c < ell) (support : ∀ p ∈ S, p.Prime) (balance : 2^a+1 ∣ c * ∏ p ∈ S, p) :
    ¬ ell^2 ∣ 2^a+1 := by
  have cop : Nat.Coprime ell c := prime.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hc h).not_gt large)
  intro sq
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.not_sq_dvd_prod_primes support prime
    ((cop.pow_left 2).dvd_of_dvd_mul_left (sq.trans balance))

/-- Lift any large prime in the order quotient to a different prime in the same seed and support. -/
theorem companion_in_support {a c d ell q : ℕ} {S : Finset ℕ} (hc : 0 < c) (hd : 0 < d)
    (hda : d ∣ a) (hodd : Odd (a/d)) (hq : q ∣ 2^d+1) (prime : ell.Prime)
    (large : max c 2 < ell) (factor : ell ∣ a/d)
    (support : ∀ p ∈ S, p.Prime) (balance : 2^a+1 ∣ c*∏ p ∈ S, p) :
    ∃ z ∈ S, z ≠ q ∧ z ∣ 2^a+1 ∧ orderOf (-(2^d : ZMod z)) = ell ∧ ell < z := by
  obtain ⟨t, ht⟩ := factor
  have todd : Odd t := hodd.of_dvd_nat (ht ▸ dvd_mul_left t ell)
  have exp : a = (d*ell)*t := by
    rw [← Nat.mul_div_cancel' hda, ht, Nat.mul_assoc]
  have sub : (2^d)^ell+1 ∣ 2^a+1 := by
    rw [exp, pow_mul, pow_mul]
    simpa only [one_pow] using todd.nat_add_dvd_pow_add_pow ((2^d)^ell) 1
  have hsq := seed_square_large hc prime ((le_max_left c 2).trans_lt large) support balance
  have xlarge : 2 ≤ 2^d := Nat.le_pow hd
  obtain ⟨z, zp, zfactor, newprime, ord, lz⟩ :=
    prime_lift_companion xlarge prime (Nat.Prime.odd_of_ne_two prime
      (by have := (le_max_right c 2).trans_lt large; omega))
      (fun hs => hsq (hs.trans sub))
  have zseed := zfactor.trans sub
  have zc : c < z := ((le_max_left c 2).trans_lt large).trans lz
  have zprod := (zp.dvd_mul.mp (zseed.trans balance)).resolve_left
    (fun h => (Nat.le_of_dvd hc h).not_gt zc)
  obtain ⟨p,hp,div⟩ := (Prime.dvd_finsetProd_iff zp.prime _).mp zprod
  have eq := (Nat.prime_dvd_prime_iff_eq zp (support p hp)).mp div
  have neq : z ≠ q := fun e => newprime (e ▸ hq)
  exact ⟨z,eq ▸ hp,neq,zseed,by simpa using ord,lz⟩

/-- A seed prime above the core cannot occur again in the shift of any support prime. -/
theorem seed_prime_avoids_shift {a c z q : ℕ} {S : Finset ℕ} (hc : 0 < c) (zp : z.Prime)
    (zc : max c 2 < z) (seed : z ∣ 2^a+1) (hq : q ∈ S) (support : ∀ p ∈ S, p.Prime)
    (balance : (2^a+1)*(∏ p ∈ S, ordCompl[2] (1+p)) ∣ c*∏ p ∈ S, p) : ¬ z ∣ 1+q := by
  intro shift
  have two : 2 < z := (le_max_right ..).trans_lt zc
  have odd : ¬2 ∣ z := fun h => (by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two zp).mp h
    omega)
  have one := Nat.dvd_ordCompl_of_dvd_not_dvd shift odd
  have many := one.trans (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2] (1+p)) hq)
  have sq : z^2 ∣ c*∏ p ∈ S, p := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul seed many).trans balance
  have cop := zp.coprime_iff_not_dvd.mpr
    (show ¬z ∣ c from fun h => (Nat.le_of_dvd hc h).not_gt ((le_max_left ..).trans_lt zc))
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.not_sq_dvd_prod_primes support zp
    ((cop.pow_left 2).dvd_of_dvd_mul_left sq)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H1 := by
  intro pairs smooth c hc powerful
  obtain ⟨B₁,h₁⟩ := pairs c hc powerful
  let M := max (max c 2) B₁
  obtain ⟨B₂,h₂⟩ := smooth c hc powerful M
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha hcard hsub prime heq q hq hseed p r pp rp ps rs distinct pr
  by_cases small : min p r ≤ B₁
  · exact small.trans (le_max_left ..)
  have qne : q ≠ 2 := by
    intro h
    exact (prime q hq).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  let d := orderOf (2 : ZMod q)/2
  obtain ⟨hd,hda,hodd,_,qbase⟩ := half_order (by omega : 0 < a) (prime q hq).1 qne hseed
  have full := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega : 0 < a) hc S heq
  have budget : 2^a+1 ∣ c*∏ p ∈ S, p := (dvd_mul_right ..).trans full
  have cut (ell : ℕ) (ep : ell.Prime) (factor : ell ∣ a/d) : ell ≤ M := by
    by_contra! tooLarge
    have first : max c 2 < ell := (le_max_left ..).trans_lt tooLarge
    obtain ⟨z,zs,neq,zseed,ord,lz⟩ := companion_in_support hc.pos hd hda hodd qbase
      ep first factor (fun p h => (prime p h).1) budget
    have avoids := seed_prime_avoids_shift hc.pos (prime z zs).1 (first.trans lz) zseed hq
      (fun p h => (prime p h).1) full
    have paired := h₁ a S ha hcard hsub prime heq q hq hseed p r pp rp ps rs distinct pr ell z ep first
      factor zs neq zseed avoids ord
    have lbig : B₁ < ell := (le_max_right ..).trans_lt tooLarge
    exact (not_lt_of_ge paired) (lt_min (by omega) (lbig.trans lz))
  exact (h₂ a S ha hcard hsub prime heq q hq hseed cut p r pp rp ps rs distinct pr).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1
