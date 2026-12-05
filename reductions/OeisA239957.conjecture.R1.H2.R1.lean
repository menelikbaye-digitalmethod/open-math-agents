import OMAReductions.R_OeisA239957_conjecture_R1

/-!
Primitive square-plus-one residues for primes with power-of-two or
single-odd-prime multiplicative group order.
-/

namespace OMA.R_OeisA239957_conjecture_R1_H2_R1

open OeisA239957

private lemma nonsquare_ne_zero {p : ℕ} {g : ZMod p} (h : ¬ IsSquare g) : g ≠ 0 := by
  intro hg
  rw [hg] at h
  exact h ⟨0, by simp⟩

private lemma half_power_ne_one {p : ℕ} (hp : p.Prime) {g : ZMod p}
    (hns : ¬ IsSquare g) : g ^ (p / 2) ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  exact hns ((ZMod.euler_criterion p (nonsquare_ne_zero hns)).2 h)

private lemma five_nonsquare {p : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (hmod : p%5=2 ∨ p%5=3) : ¬ IsSquare (5 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  change ¬ IsSquare ((5 : ℕ) : ZMod p)
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5%4=1) hne,
    ← ZMod.natCast_mod]
  rcases hmod with h | h
  · rw [h]
    decide
  · rw [h]
    decide

private lemma half_single {p r q : ℕ} (h : p = 2^(r+1)*q+1) :
    p/2 = 2^r*q := by
  have h' : p = 2*(2^r*q)+1 := by rw [h, pow_succ]; ring
  omega

private lemma full_two_order {p r : ℕ} (hp : p.Prime) (heq : p = 2^(r+1)+1)
    (g : ZMod p) (hns : ¬ IsSquare g) : orderOf g = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have groupSize : p-1 = 2^(r+1) := by omega
  have hpow := ZMod.pow_card_sub_one_eq_one (nonsquare_ne_zero hns)
  rw [groupSize] at hpow ⊢
  obtain ⟨s,hs,hsOrder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one hpow)
  by_contra hNot
  have hsr : s ≤ r := by
    by_contra h
    have hr : s = r+1 := by omega
    exact hNot (hsOrder.trans (congrArg (fun t : ℕ => (2 : ℕ)^t) hr))
  have hhalf : p/2 = 2^r := by
    apply (half_single (q := 1) (by simpa using heq)).trans
    simp
  apply half_power_ne_one hp hns
  rw [hhalf, ← orderOf_dvd_iff_pow_eq_one, hsOrder]
  exact pow_dvd_pow _ hsr

private lemma proper_one_odd_order {p r q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : p = 2^(r+1)*q+1) (g : ZMod p) (hns : ¬ IsSquare g)
    (hProper : orderOf g ≠ p-1) : g ^ (2^r : ℕ) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have groupSize : p-1 = 2^(r+1)*q := by omega
  have hpow := ZMod.pow_card_sub_one_eq_one (nonsquare_ne_zero hns)
  rw [groupSize] at hpow hProper
  obtain ⟨x,y,hx,hy,hxy⟩ := Nat.dvd_mul.mp (orderOf_dvd_of_pow_eq_one hpow)
  obtain ⟨s,hs,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  by_cases hsr : s ≤ r
  · exfalso
    apply half_power_ne_one hp hns
    rw [half_single heq, ← orderOf_dvd_iff_pow_eq_one, ← hxy, he]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hsr) hy
  have hsExact : s = r+1 := by omega
  have hyOne : y = 1 := by
    rcases (Nat.dvd_prime hq).mp hy with h | h
    · exact h
    · exact (hProper (by rw [← hxy, he, hsExact, h])).elim
  have horder : orderOf g = 2^(r+1) := by rw [← hxy, hyOne, mul_one, he, hsExact]
  have hsq := pow_orderOf_eq_one g
  rw [horder, show (2 : ℕ)^(r+1) = 2^r*2 by ring, pow_mul] at hsq
  rcases sq_eq_one_iff.mp hsq with hone | hneg
  · exfalso
    apply half_power_ne_one hp hns
    rw [half_single heq, pow_mul, hone, one_pow]
  · exact hneg

private lemma fermat_residue {a : ℕ} (hp : (2^a+1).Prime) (ha : 4 ≤ a) :
    (2^a+1)%5 = 2 := by
  have hmin : 16 ≤ (2 : ℕ)^a := Nat.pow_le_pow_right (by decide : 0<2) ha
  have he : Even a := by
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    have hcast : ((2^a+1 : ℕ) : ZMod 3) = 0 := by
      push_cast
      rw [show (2 : ZMod 3) = -1 by decide, ho.neg_one_pow]
      decide
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  obtain ⟨b,hb⟩ := he
  have hab : a=2*b := by omega
  have heb : Even b := by
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    have hcast : ((2^a+1 : ℕ) : ZMod 5) = 0 := by
      push_cast
      rw [hab, pow_mul, show (2 : ZMod 5)^2 = -1 by decide,
        ho.neg_one_pow]
      decide
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hd
    omega
  obtain ⟨c,hc⟩ := heb
  have heq : ((2^a+1 : ℕ) : ZMod 5) = ((2 : ℕ) : ZMod 5) := by
    push_cast
    rw [show a=4*c by omega, pow_mul, show (2 : ZMod 5)^4=1 by decide, one_pow]
    decide
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp heq

private lemma fermat_family {p a : ℕ} (hp : p.Prime) (heq : p=2^a+1) : A p := by
  subst p
  by_cases ha : a < 4
  · interval_cases a
    · exact a_2
    · refine ⟨1, by decide, ?_⟩
      change orderOf (2 : ZMod 3) = 3-1
      exact full_two_order hp (r:=0) rfl 2 (by decide)
    · refine ⟨1, by decide, ?_⟩
      change orderOf (2 : ZMod 5) = 5-1
      exact full_two_order hp (r:=1) rfl 2 (by decide)
    · have hf : ¬ Nat.Prime (2^3+1) := by decide
      exact (hf hp).elim
  · have hbig : 16 ≤ (2 : ℕ)^a := Nat.pow_le_pow_right (by decide : 0<2) (show 4 ≤ a by omega)
    have hm := fermat_residue hp (by omega)
    have hx : (2 : ℕ)^a+1 = 2^(a-1+1)+1 := by rw [show a-1+1=a by omega]
    refine ⟨2, ?_, ?_⟩
    · push_cast
      exact_mod_cast (show 5 < (2 : ℕ)^a+1 by omega)
    · have he : ((2 : ℤ)^2+1 : ZMod (2^a+1)) = 5 := by norm_num
      rw [he]
      exact full_two_order hp hx 5 (five_nonsquare hp (by omega) (Or.inl hm))

private lemma four_times_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q)
    (heq : p=2^(1+1)*q+1) : A p := by
  let : Fact p.Prime := ⟨hp⟩
  have hq2 := hq.two_le
  have hqOdd := Nat.odd_iff.mp ho
  have hform : p=4*q+1 := heq
  have hbig : 13 ≤ p := by omega
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  refine ⟨1, by push_cast; omega, ?_⟩
  have hg : ((1 : ℤ)^2+1 : ZMod p) = 2 := by norm_num
  rw [hg]
  by_contra hne
  have hfour := proper_one_odd_order hp hq heq 2 hns hne
  have hzero : ((5 : ℕ) : ZMod p) = 0 := by
    change (2 : ZMod p)^2 = -1 at hfour
    push_cast
    linear_combination hfour
  exact (not_le_of_gt (by omega : 5<p))
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hzero))

private lemma five_divides_of_no_root {p r q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : p=2^(r+1)*q+1) (hmod : p%5=2 ∨ p%5=3) (hnone : ¬ A p) :
    p ∣ 5^(2^r)+1 := by
  have hq2 := hq.two_le
  have hpow : 2 ≤ (2 : ℕ)^(r+1) := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ r+1 by omega)
  have hpGe : 5 ≤ p := by
    rw [heq]
    nlinarith only [hq2, hpow, Nat.mul_le_mul hpow hq2]
  have hp5 : p ≠ 5 := by intro h; rw [h] at hmod; omega
  have hns := five_nonsquare hp (by omega) hmod
  have hg : ((2 : ℤ)^2+1 : ZMod p) = 5 := by norm_num
  have hproper : orderOf (5 : ZMod p) ≠ p-1 := by
    intro h
    apply hnone
    refine ⟨2, by push_cast; omega, ?_⟩
    simpa only [hg] using h
  have hex := proper_one_odd_order hp hq heq (5 : ZMod p) hns hproper
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hex]
  simp

/-- The odd part is prime. The order-four case and the available base-five
witnesses have already been handled. -/
def H1 : Prop := ∀ p r q : ℕ, p.Prime → q.Prime → Odd q → p = 2^(r+1)*q+1 →
    r ≠ 1 → (r = 0 → ¬ (p%8=3 ∨ p%5=2 ∨ p%5=3)) →
    (p%5=2 ∨ p%5=3 → p ∣ 5^(2^r)+1) → A p

/-- The odd part of p − 1 is composite, so at least two odd factors counted
with multiplicity remain. -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) → A p

theorem main : H1 → H2 → OMA.R_OeisA239957_conjecture_R1.H2 := by
  intro oneOdd composite p hp safeExclusion
  classical
  by_cases hFermat : ∃ a : ℕ, p=2^a+1
  · obtain ⟨a,ha⟩ := hFermat
    exact fermat_family hp ha
  by_cases hOneOdd : ∃ r q : ℕ, q.Prime ∧ Odd q ∧ p=2^(r+1)*q+1
  · obtain ⟨r,q,hq,ho,heq⟩ := hOneOdd
    by_cases hr : r = 1
    · subst r
      exact four_times_prime hp hq ho heq
    by_contra hNo
    have hsafe : r = 0 → ¬ (p%8=3 ∨ p%5=2 ∨ p%5=3) := by
      intro hr0
      have hq2 := hq.two_le
      have hqOdd := Nat.odd_iff.mp ho
      exact safeExclusion q hq (by omega) (by simpa [hr0] using heq)
    exact hNo (oneOdd p r q hp hq ho heq hr hsafe (fun hm =>
      five_divides_of_no_root hp hq heq hm hNo))
  · exact composite p hp (fun a he => hFermat ⟨a,he⟩)
      (fun r q hq ho he => hOneOdd ⟨r,q,hq,ho,he⟩)

end OMA.R_OeisA239957_conjecture_R1_H2_R1


