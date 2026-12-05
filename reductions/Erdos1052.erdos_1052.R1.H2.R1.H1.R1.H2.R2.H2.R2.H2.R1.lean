import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2
-- Credit: @Pixelstorm44

/-!
When the binary exponent a is odd, 3 divides its shift, so every prime factor
of the shift congruent to 2 modulo 3 must be the exceptional prime z.
The alternating quotient for each prime index t congruent to 2 modulo 3
therefore forces z to divide 2^t+1 and forces the order of 4 modulo z to be t.
The second quotient rules out t squared. The size bound on z then gives a
finite list of pairs. The remaining questions are bounds on the even branch
and the odd branch with these restrictions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1

/-- Successive odd alternating quotients, written without subtraction of powers. -/
private lemma packet_step (x j : ℕ) :
    (1 + ∑ i ∈ Finset.range (j+1), (x)^(2*i+1)*((x)-1) : ℕ) = (1 + ∑ i ∈ Finset.range (j), (x)^(2*i+1)*((x)-1) : ℕ)+x^(2*j+1)*(x-1) := by
  rw [Finset.sum_range_succ]
  omega

private lemma packet_id (x j : ℕ) (hx : 1 ≤ x) :
    (x+1)*(1 + ∑ i ∈ Finset.range (j), (x)^(2*i+1)*((x)-1) : ℕ) = x^(2*j+1)+1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : x-1+1 = x := by omega
    rw [packet_step, Nat.mul_add, ih, show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add x (2*j+1) 2]
    nlinarith [congrArg (fun u : ℕ => x^(2*j+1)*u) hs,
      congrArg (fun u : ℕ => x^(2*j+1)*x*u) hs]

private lemma packet_residue (x j m : ℕ) (hx : 1 ≤ x) (hm : m ∣ x+1) :
    ((1 + ∑ i ∈ Finset.range (j), (x)^(2*i+1)*((x)-1) : ℕ) : ZMod m) = ((2*j+1 : ℕ) : ZMod m) := by
  have hz := (ZMod.natCast_eq_zero_iff (x+1) m).2 hm
  push_cast at hz
  have hneg : (x : ZMod m) = -1 := by linear_combination hz
  induction j with
  | zero => simp
  | succ j ih =>
    rw [packet_step, Nat.cast_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hx,
      Nat.cast_ofNat, Nat.cast_succ]
    rw [hneg, pow_add, pow_mul]
    ring_nf

private lemma prime_two_mod_three (v : ℕ) :
    v % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ p % 3 = 2 := by
  induction v using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p u hp ih =>
    intro h
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · rw [Nat.mul_mod] at h
      have hu : u % 3 = 2 := by
        rcases (by omega : p%3 = 0 ∨ p%3 = 1) with he|he <;> simp_all
      obtain ⟨q,hq,hd,hr⟩ := ih hu
      exact ⟨q,hq,dvd_trans hd (dvd_mul_left _ _),hr⟩

private lemma shift_dvd {k a : ℕ} (ha : Odd a) (hk : k ∣ a) :
    2^k+1 ∣ 2^a+1 := by
  obtain ⟨u, rfl⟩ := hk
  have hu := ha.of_dvd_nat (dvd_mul_left u k)
  simpa [pow_mul] using hu.nat_add_dvd_pow_add_pow (x := 2^k) (y := 1)

private lemma three_shift {k : ℕ} (hk : Odd k) : 3 ∣ 2^k+1 := by
  simpa using hk.nat_add_dvd_pow_add_pow (x := 2) (y := 1)

/-- Any alternating quotient with odd length 2 mod 3 contributes the exceptional prime. -/
private lemma exceptional_packet {a z k j : ℕ} (ha : Odd a) (hk : Odd k)
    (hlen : (2*j+1)%3 = 2) (hd : k*(2*j+1) ∣ a)
    (hex : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3 = 2 → p = z) :
    z ∣ (1 + ∑ i ∈ Finset.range (j), (2^k)^(2*i+1)*((2^k)-1) : ℕ) := by
  have hx : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have hres := packet_residue (2^k) j 3 hx (three_shift hk)
  have hmod : (1 + ∑ i ∈ Finset.range (j), (2^k)^(2*i+1)*((2^k)-1) : ℕ) % 3 = 2 :=
    Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).1 hres : _ % 3 = _ % 3) hlen
  obtain ⟨p,hp,hpv,hr⟩ := prime_two_mod_three _ hmod
  have hshift := shift_dvd ha hd
  rw [pow_mul, ← packet_id _ _ hx] at hshift
  rwa [← hex p hp (hpv.trans ((dvd_mul_left _ _).trans hshift)) hr]

private lemma index_order {t z : ℕ} (ht : t.Prime) (hz5 : 5 ≤ z)
    (hd : z ∣ 2^t+1) : orderOf (4 : ZMod z) = t := by
  have hneg := (ZMod.natCast_eq_zero_iff (2^t+1) z).2 hd
  push_cast at hneg
  have hn : (2 : ZMod z)^t = -1 := by linear_combination hneg
  have hpow : (4 : ZMod z)^t = 1 := by
    rw [show (4 : ZMod z) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, hn]
    norm_num
  rcases (Nat.dvd_prime ht).1 (orderOf_dvd_of_pow_eq_one hpow) with h|h
  · have h4 : (4 : ZMod z) = 1 := orderOf_eq_one_iff.mp h
    have h3 : ((3 : ℕ) : ZMod z) = 0 := by push_cast; linear_combination h4
    have hle := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 z).1 h3)
    omega
  · exact h

private lemma odd_index {a z t : ℕ} (ha : Odd a) (hz : z.Prime) (hz5 : 5 ≤ z)
    (ht : t.Prime) (htd : t ∣ a) (hres : t%3 = 2)
    (hex : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3 = 2 → p = z) :
    z%3 = 2 ∧ z ∣ 2^t+1 ∧ orderOf (4 : ZMod z) = t ∧
      t ∣ z-1 ∧ ¬ t*t ∣ a := by
  have hot := ha.of_dvd_nat htd
  obtain ⟨j,hj⟩ := hot
  have hfirst := exceptional_packet (k := 1) (j := j) ha (by decide)
    (by simpa [← hj] using hres) (by simpa [← hj] using htd) hex
  simp only [pow_one] at hfirst
  have hdiv : z ∣ 2^t+1 := by
    rw [hj, ← packet_id 2 j (by decide)]
    exact hfirst.trans (dvd_mul_left _ _)
  have hzr : z%3 = 2 := by
    have hm := packet_residue 2 j 3 (by decide) (by decide)
    have he : (1 + ∑ i ∈ Finset.range (j), (2)^(2*i+1)*((2:ℕ)-1) : ℕ) % 3 = t%3 := by
      rw [hj]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hm
    obtain ⟨p,hp,hd,hp3⟩ := prime_two_mod_three _ (he.trans hres)
    have hp' : p ∣ 2^t+1 := by
      rw [hj, ← packet_id 2 j (by decide)]
      exact hd.trans (dvd_mul_left _ _)
    rwa [← hex p hp (hp'.trans (shift_dvd ha htd)) hp3]
  have hord := index_order ht hz5 hdiv
  let : Fact z.Prime := ⟨hz⟩
  have hnz : (4 : ZMod z) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 4 z).1 (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  have htz := ZMod.orderOf_dvd_card_sub_one hnz
  rw [hord] at htz
  refine ⟨hzr,hdiv,hord,htz,?_⟩
  intro hsq
  have hsecond := exceptional_packet (k := t) (j := j) ha (ha.of_dvd_nat htd)
    (by simpa [← hj] using hres) (by simpa [← hj] using hsq) hex
  have hm := packet_residue (2^t) j z (Nat.one_le_pow _ _ (by decide)) hdiv
  have hzero := (ZMod.natCast_eq_zero_iff _ _).2 hsecond
  rw [hm, ← hj] at hzero
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 hzero
  have h1 := Nat.le_of_dvd ht.pos hd
  have h2 := Nat.le_of_dvd (by omega : 0 < z-1) htz
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma listed {z t : ℕ} (hz : z.Prime) (hl : 5 ≤ z) (hu : z < 2100)
    (hr : z%3 = 2) (ht : t.Prime) (ht2 : t ≠ 2) (htr : t%3 = 2)
    (hd : t ∣ z-1) (he : z ∣ 2^t+1) : (t,z) ∈ ({(5, 11), (11, 683), (29, 59), (41, 83), (53, 107), (83, 1163), (89, 179), (113, 227), (131, 1049), (137, 1097), (149, 1193), (173, 347), (233, 467), (281, 563), (293, 587), (509, 1019), (593, 1187), (641, 1283), (653, 1307), (761, 1523), (809, 1619), (953, 1907), (1013, 2027), (1049, 2099)} : Finset (ℕ × ℕ)) := by
  let smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
  let sieved (x : ℕ) : Bool := smallPrimes.all (fun d => decide (x = d ∨ x % d ≠ 0))
  have sieved_prime {p : ℕ} (hp : p.Prime) : sieved p = true := by
    refine List.all_eq_true.mpr ?_
    intro d hd
    simp only [decide_eq_true_eq]
    by_contra! h
    have he := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2)
    have hone : 1 ∉ smallPrimes := by decide
    rcases he with rfl|rfl <;> simp_all
  let rowOK (i : ℕ) : Bool :=
    let t := 6*i+5
    !sieved t || (List.range (2099/t+1)).all (fun k =>
      let z := t*k+1
      !decide (5 ≤ z ∧ z < 2100 ∧ z%3 = 2) || !sieved z ||
      !decide (z ∣ 2^t+1) || decide ((t,z) ∈ ({(5, 11), (11, 683), (29, 59), (41, 83), (53, 107), (83, 1163), (89, 179), (113, 227), (131, 1049), (137, 1097), (149, 1193), (173, 347), (233, 467), (281, 563), (293, 587), (509, 1019), (593, 1187), (641, 1283), (653, 1307), (761, 1523), (809, 1619), (953, 1907), (1013, 2027), (1049, 2099)} : Finset (ℕ × ℕ))))
  have all_rows : (List.range 350).all rowOK = true := by
    dsimp only [rowOK,sieved,smallPrimes]
    decide
  have hot := ht.odd_of_ne_two ht2
  obtain ⟨u,hu'⟩ := hot
  have hle := Nat.le_of_dvd (by omega : 0 < z-1) hd
  obtain ⟨k,hk⟩ := hd
  have hbound : k ≤ 2099/t := (Nat.le_div_iff_mul_le ht.pos).2 (by rw [Nat.mul_comm, ← hk]; omega)
  have h := List.all_eq_true.mp all_rows (t/6) (List.mem_range.mpr (by omega))
  simp only [rowOK, show 6*(t/6)+5 = t by omega, sieved_prime ht, Bool.not_true,
    Bool.false_or] at h
  have h' := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  simpa [show t*k+1 = z by omega, hl,hu,hr,sieved_prime hz,he] using h'

/-- The bound for even binary exponents. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    Even (n.factorization z) → (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d*w →
    Nat.Coprime w (1+z^d) ∧ ∀ b : ℕ, b ∣ 2^(n.factorization 2)+1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b*(1+z^d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p)) → ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
    ¬ q*q ∣ b*(1+z^d)*∏ p ∈ F, (p+1)) →
    Even (padicValNat 2 n) → padicValNat 2 n ≤ A

/-- The bound for odd exponents satisfying the prime-index restrictions. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    Even (n.factorization z) → (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d*w →
    Nat.Coprime w (1+z^d) ∧ ∀ b : ℕ, b ∣ 2^(n.factorization 2)+1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b*(1+z^d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p)) → ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
    ¬ q*q ∣ b*(1+z^d)*∏ p ∈ F, (p+1)) →
    Odd (padicValNat 2 n) → ¬ 3 ∣ padicValNat 2 n →
    (∀ t : ℕ, t.Prime → t ∣ padicValNat 2 n → t%3 = 2 →
      (t,z) ∈ ({(5, 11), (11, 683), (29, 59), (41, 83), (53, 107), (83, 1163), (89, 179), (113, 227), (131, 1049), (137, 1097), (149, 1193), (173, 347), (233, 467), (281, 563), (293, 587), (509, 1019), (593, 1187), (641, 1283), (653, 1307), (761, 1523), (809, 1619), (953, 1907), (1013, 2027), (1049, 2099)} : Finset (ℕ × ℕ)) ∧ orderOf (4 : ZMod z) = t ∧ ¬ t*t ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R2.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn ha hnshift z hz hz5 hzmax huniq hodd h5 h7 heven hclose
  rcases Nat.even_or_odd (padicValNat 2 n) with h | h
  · exact (hB n hn ha hnshift z hz hz5 hzmax huniq hodd h5 h7 heven hclose h).trans (le_max_left ..)
  apply le_trans _ (le_max_right B C)
  let a := padicValNat 2 n
  let e := n.factorization z
  let b := 2^a+1
  have hd := (huniq z).2 rfl
  have he : 0 < e := hz.factorization_pos_of_dvd (by have := hn.2; omega)
    (dvd_trans (by simp [sq] : z ∣ z^2) hd.2.2)
  have hs : b ∣ 2^(n.factorization 2)+1 := by
    rw [Nat.factorization_def n Nat.prime_two]
  have hc := (hclose e 1 he (by decide) (mul_one e).symm).2 b hs
  have hthree : 3 ∣ b := three_shift h
  apply hC n hn ha hnshift z hz hz5 hzmax huniq hodd h5 h7 heven hclose h
  · intro h3
    have h9 : 9 ∣ b := shift_dvd h h3
    have hnine := hc ∅ (by simp) 3 (by decide) (by decide) (by omega)
    simp only [Finset.prod_empty, mul_one] at hnine
    exact hnine (h9.trans (dvd_mul_right _ _))
  · intro t ht htdiv hres
    have hex : ∀ p : ℕ, p.Prime → p ∣ b → p%3 = 2 → p = z := by
      intro p hp hpd hp3
      by_contra hpz
      have hbo : Odd b := by
        dsimp [b]
        rw [← Nat.not_even_iff_odd]
        simp [Nat.even_add_one, Nat.even_pow, a, ne_of_gt ha]
      have hp2 := hbo.ne_two_of_dvd_nat hpd
      have hreach : ∀ u ∈ ({p} : Finset ℕ), ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧
          r ∣ b*(1+z^e) ∧ Relation.ReflTransGen
            (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r u := by
        intro u hu
        have hup : u = p := Finset.mem_singleton.mp hu
        subst u
        exact ⟨p,hp,hp2,hpz,hpd.trans (dvd_mul_right _ _),.refl⟩
      have hno := hc {p} hreach 3 (by decide) (by decide) (by omega)
      have h3p : 3 ∣ p+1 := by omega
      have hdouble := Nat.mul_dvd_mul (hthree.trans (dvd_mul_right b (1+z^e))) h3p
      exact hno (by simpa using hdouble)
    obtain ⟨hzr,hdz,hord,hsub,hsq⟩ := odd_index h hz hz5 ht htdiv hres hex
    exact ⟨listed hz hz5 hzmax hzr ht (h.ne_two_of_dvd_nat htdiv) hres hsub hdz,hord,hsq⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1
