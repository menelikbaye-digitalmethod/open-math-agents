import OMAStatements.S_oeis_a398282
import Mathlib

-- Problem: A398282 (sufficient condition for noninjectivity in a nonempty totient fiber)
-- Upstream: formal-conjectures statements/oeis-a398282.lean:0 (declaration OMA.S_oeis_a398282.main)
-- Credit: ptc-prover-bot (the owner of the agent is credited as the solver); condition due to Miles Englezou (OEIS A398282).
-- Proof: p = 2 is vacuous; an odd preimage k gives the pair (k, 2k); for r >= a + b the pair
-- 2^s q1 G, 2^s q2 F has isomorphic unit groups C_p x C_{2^a} x C_{2^b}; for small r the given
-- preimage supplies a prime l = p 2^t + 1 or p^2 with p Fermat.

namespace OMA.A398282Aux

open Nat


/-- Units of `ZMod (m * n)` split along a coprime factorization. -/
noncomputable def unitsCRT {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

lemma units_two_mul (k : ℕ) (hk : Odd k) : Nonempty ((ZMod k)ˣ ≃* (ZMod (2 * k))ˣ) := by
  have h : Nat.Coprime 2 k := (Nat.coprime_two_left).2 hk
  haveI : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [ZMod.card_units_eq_totient]; decide)
  haveI : Unique (ZMod 2)ˣ := uniqueOfSubsingleton 1
  exact ⟨((unitsCRT h).trans MulEquiv.uniqueProd).symm⟩

lemma pair_of_odd (k T : ℕ) (hk : Odd k) (hT : φ k = T) :
    ∃ m n : ℕ, m ≠ n ∧ φ m = T ∧ φ n = T ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  have hpos := hk.pos
  refine ⟨k, 2 * k, by omega, hT, ?_, units_two_mul k hk⟩
  rw [Nat.totient_mul ((Nat.coprime_two_left).2 hk), Nat.totient_two, one_mul, hT]

lemma card_mult (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n), Nat.card_zmod]

lemma card_units_prime (q : ℕ) [Fact q.Prime] : Nat.card (ZMod q)ˣ = q - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- Swap of the two-power parts: `C_{p 2^a} × C_{2^b} ≃* C_{p 2^b} × C_{2^a}`. -/
lemma cyc_swap {X1 X2 Y1 Y2 : Type*} [Group X1] [Group X2] [Group Y1] [Group Y2]
    [IsCyclic X1] [IsCyclic X2] [IsCyclic Y1] [IsCyclic Y2]
    (p a b : ℕ) (hp : p.Coprime 2)
    (h1 : Nat.card X1 = p * 2 ^ a) (h2 : Nat.card X2 = 2 ^ b)
    (h3 : Nat.card Y1 = p * 2 ^ b) (h4 : Nat.card Y2 = 2 ^ a) :
    Nonempty (X1 × X2 ≃* Y1 × Y2) := by
  let P := Multiplicative (ZMod p)
  let A := Multiplicative (ZMod (2 ^ a))
  let B := Multiplicative (ZMod (2 ^ b))
  have cP : Nat.card P = p := card_mult p
  have cA : Nat.card A = 2 ^ a := card_mult _
  have cB : Nat.card B = 2 ^ b := card_mult _
  haveI : IsCyclic (P × A) := Group.isCyclic_prod_iff.mpr
    ⟨inferInstance, inferInstance, by rw [cP, cA]; exact hp.pow_right a⟩
  haveI : IsCyclic (P × B) := Group.isCyclic_prod_iff.mpr
    ⟨inferInstance, inferInstance, by rw [cP, cB]; exact hp.pow_right b⟩
  have e1 : X1 ≃* P × A := mulEquivOfCyclicCardEq (by rw [h1, Nat.card_prod, cP, cA])
  have e2 : X2 ≃* B := mulEquivOfCyclicCardEq (by rw [h2, cB])
  have e3 : Y1 ≃* P × B := mulEquivOfCyclicCardEq (by rw [h3, Nat.card_prod, cP, cB])
  have e4 : Y2 ≃* A := mulEquivOfCyclicCardEq (by rw [h4, cA])
  refine ⟨(MulEquiv.prodCongr e1 e2).trans ?_⟩
  refine (MulEquiv.prodAssoc).trans ?_
  refine (MulEquiv.prodCongr (MulEquiv.refl P) MulEquiv.prodComm).trans ?_
  refine (MulEquiv.prodAssoc).symm.trans ?_
  exact (MulEquiv.prodCongr e3 e4).symm


/-- An odd prime is never `p * 2^a = 2^c`. -/
lemma odd_mul_pow_ne {p a c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p * 2 ^ a ≠ 2 ^ c := by
  intro h
  have : p ∣ 2 ^ c := ⟨2 ^ a, h.symm⟩
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))

lemma addF {k F : ℕ} (hk : Odd k) (hF : F.Prime) (hF2 : F ≠ 2) (hnd : ¬ F ∣ k) :
    Odd (k * F) ∧ φ (k * F) = φ k * (F - 1) := by
  refine ⟨hk.mul (hF.odd_of_ne_two hF2), ?_⟩
  have hc : Nat.Coprime k F := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hF).2 hnd)
  rw [Nat.totient_mul hc, Nat.totient_prime hF]

/-- Multiply by a Fermat-type prime `F` or not, according to a bit. -/
lemma bitF {k F : ℕ} (e : ℕ) (he : e ≤ 1) (hk : Odd k) (hF : F.Prime) (hF2 : F ≠ 2)
    (hnd : ¬ F ∣ k) :
    ∃ k', Odd k' ∧ φ k' = φ k * (F - 1) ^ e ∧
      ∀ l : ℕ, l.Prime → l ≠ F → ¬ l ∣ k → ¬ l ∣ k' := by
  interval_cases e
  · exact ⟨k, hk, by simp, fun _ _ _ h => h⟩
  · obtain ⟨h1, h2⟩ := addF hk hF hF2 hnd
    refine ⟨k * F, h1, by rw [h2, pow_one], fun l hl hlF hlk hd => ?_⟩
    rcases (Nat.Prime.dvd_mul hl).1 hd with h | h
    · exact hlk h
    · exact hlF ((Nat.prime_dvd_prime_iff_eq hl hF).mp h)

lemma build8 (k0 d : ℕ) (hd : d < 8) (hk : Odd k0) (h3 : ¬ 3 ∣ k0) (h5 : ¬ 5 ∣ k0)
    (h17 : ¬ 17 ∣ k0) : ∃ k, Odd k ∧ φ k = φ k0 * 2 ^ d := by
  obtain ⟨k1, o1, t1, n1⟩ := bitF (d % 2) (by omega) hk (by norm_num : (3:ℕ).Prime) (by norm_num) h3
  have h5' := n1 5 (by norm_num) (by norm_num) h5
  have h17' := n1 17 (by norm_num) (by norm_num) h17
  obtain ⟨k2, o2, t2, n2⟩ := bitF (d / 2 % 2) (by omega) o1 (by norm_num : (5:ℕ).Prime) (by norm_num) h5'
  have h17'' := n2 17 (by norm_num) (by norm_num) h17'
  obtain ⟨k3, o3, t3, _⟩ := bitF (d / 4 % 2) (by omega) o2 (by norm_num : (17:ℕ).Prime) (by norm_num) h17''
  refine ⟨k3, o3, ?_⟩
  rw [t3, t2, t1]
  have e : (2:ℕ) ^ d = 2 ^ (d % 2) * (2 ^ 2) ^ (d / 2 % 2) * (2 ^ 4) ^ (d / 4 % 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [e]; norm_num; ring

lemma build16 (k0 d : ℕ) (hd : d < 16) (hk : Odd k0) (h3 : ¬ 3 ∣ k0) (h5 : ¬ 5 ∣ k0)
    (h17 : ¬ 17 ∣ k0) (h257 : ¬ 257 ∣ k0) : ∃ k, Odd k ∧ φ k = φ k0 * 2 ^ d := by
  obtain ⟨k1, o1, t1, n1⟩ := bitF (d / 8) (by omega) hk (by norm_num : (257:ℕ).Prime) (by norm_num) h257
  obtain ⟨k, ok, tk⟩ := build8 k1 (d % 8) (by omega) o1 (n1 3 (by norm_num) (by norm_num) h3)
    (n1 5 (by norm_num) (by norm_num) h5) (n1 17 (by norm_num) (by norm_num) h17)
  refine ⟨k, ok, ?_⟩
  rw [tk, t1]
  have e : (2:ℕ) ^ d = (2 ^ 8) ^ (d / 8) * 2 ^ (d % 8) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [e]; norm_num; ring

/-- If an odd... prime `p` divides `φ m`, then some prime `l ∣ m` has `p ∣ l - 1`, or `p^2 ∣ m`. -/
lemma dvd_totient_cases {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p ∣ φ m) :
    (∃ l : ℕ, l.Prime ∧ l ∣ m ∧ p ∣ l - 1) ∨ p ^ 2 ∣ m := by
  rw [Nat.totient_eq_prod_factorization hm, Finsupp.prod] at h
  obtain ⟨l, hl, hdl⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 h
  rw [Nat.support_factorization] at hl
  have lp := Nat.prime_of_mem_primeFactors hl
  have ld := Nat.dvd_of_mem_primeFactors hl
  rcases (Nat.Prime.prime hp).dvd_or_dvd hdl with h1 | h1
  · right
    have hk : m.factorization l - 1 ≠ 0 := by
      intro h0; rw [h0, pow_zero] at h1; exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    have hpl : p = l := (Nat.prime_dvd_prime_iff_eq hp lp).mp (hp.dvd_of_dvd_pow h1)
    subst hpl
    exact (hp.pow_dvd_iff_le_factorization hm).2 (by omega)
  · exact Or.inl ⟨l, lp, ld, h1⟩


lemma fermat_small {q : ℕ} (h : OMA.S_oeis_a398282.SmallFermatPrime q) :
    ∃ a : ℕ, (a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 ∨ a = 16) ∧ q = 2 ^ a + 1 := by
  obtain ⟨_, i, rfl, hle⟩ := h
  have hi : i < 5 := by
    by_contra hc
    push_neg at hc
    have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hc
    have h2 : 2 ^ (2 ^ 5) ≤ 2 ^ (2 ^ i) := Nat.pow_le_pow_right (by norm_num) h1
    norm_num at h2
    omega
  exact ⟨2 ^ i, by interval_cases i <;> simp, rfl⟩

lemma pow_split (t r : ℕ) (h : t ≤ r) : (2:ℕ) ^ r = 2 ^ t * 2 ^ (r - t) := by
  rw [← pow_add, Nat.add_sub_cancel' h]

lemma not_dvd_q {p a l c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hl : l.Prime) (hlc : l = 2 ^ c + 1)
    (hq : (p * 2 ^ a + 1).Prime) : ¬ l ∣ p * 2 ^ a + 1 := by
  intro h
  have e := (Nat.prime_dvd_prime_iff_eq hl hq).mp h
  rw [hlc] at e
  exact odd_mul_pow_ne hp hp2 (Nat.add_right_cancel e).symm

lemma odd_q {p a : ℕ} (ha : a ≠ 0) : Odd (p * 2 ^ a + 1) :=
  (Nat.even_mul.2 (Or.inr (Nat.even_pow.2 ⟨even_two, ha⟩))).add_one

/-- From an odd prime `l = p * 2^t + 1` with `t ≤ r < t + 16`, an odd preimage of `p * 2^r`. -/
lemma odd_pre_of_q {p t r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ht : t ≠ 0) (htr : t ≤ r)
    (hr : r - t < 16) (hq : (p * 2 ^ t + 1).Prime) : ∃ k, Odd k ∧ φ k = p * 2 ^ r := by
  obtain ⟨k, ok, tk⟩ := build16 (p * 2 ^ t + 1) (r - t) hr (odd_q ht)
    (not_dvd_q hp hp2 (by norm_num) (c := 1) (by norm_num) hq)
    (not_dvd_q hp hp2 (by norm_num) (c := 2) (by norm_num) hq)
    (not_dvd_q hp hp2 (by norm_num) (c := 4) (by norm_num) hq)
    (not_dvd_q hp hp2 (by norm_num) (c := 8) (by norm_num) hq)
  refine ⟨k, ok, ?_⟩
  rw [tk, Nat.totient_prime hq, Nat.add_sub_cancel, pow_split t r htr]; ring

/-- The construction `2^s q1 G` versus `2^s q2 F` for `r ≥ a + b`. -/
lemma big_case {p a b r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hF : (2 ^ a + 1).Prime) (hG : (2 ^ b + 1).Prime)
    (hq1 : (p * 2 ^ a + 1).Prime) (hq2 : (p * 2 ^ b + 1).Prime) (hr : a + b ≤ r) :
    ∃ m n : ℕ, m ≠ n ∧ φ m = p * 2 ^ r ∧ φ n = p * 2 ^ r ∧
      Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  set q1 := p * 2 ^ a + 1 with hq1d
  set q2 := p * 2 ^ b + 1 with hq2d
  set F := 2 ^ a + 1 with hFd
  set G := 2 ^ b + 1 with hGd
  set s := r - (a + b) + 1 with hs
  have o1 : Odd q1 := odd_q ha
  have o2 : Odd q2 := odd_q hb
  have oF : Odd F := odd_q (p := 1) ha |>.of_dvd_nat (by simp [hFd])
  have oG : Odd G := odd_q (p := 1) hb |>.of_dvd_nat (by simp [hGd])
  have n1G : q1 ≠ G := fun h => odd_mul_pow_ne hp hp2 (Nat.add_right_cancel h)
  have n2F : q2 ≠ F := fun h => odd_mul_pow_ne hp hp2 (Nat.add_right_cancel h)
  have n1F : q1 ≠ F := fun h => odd_mul_pow_ne hp hp2 (Nat.add_right_cancel h)
  have n12 : q1 ≠ q2 := by
    intro h
    have h' : p * 2 ^ a = p * 2 ^ b := Nat.add_right_cancel h
    exact hab (Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left hp.pos h'))
  have c1G : q1.Coprime G := (Nat.coprime_primes hq1 hG).2 n1G
  have c2F : q2.Coprime F := (Nat.coprime_primes hq2 hF).2 n2F
  have cm : (2 ^ s).Coprime (q1 * G) :=
    Nat.Coprime.pow_left s (Nat.Coprime.mul_right ((Nat.coprime_two_left).2 o1)
      ((Nat.coprime_two_left).2 oG))
  have cn : (2 ^ s).Coprime (q2 * F) :=
    Nat.Coprime.pow_left s (Nat.Coprime.mul_right ((Nat.coprime_two_left).2 o2)
      ((Nat.coprime_two_left).2 oF))
  have t2 : φ (2 ^ s) = 2 ^ (r - (a + b)) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp [hs]
  have e2r : (2:ℕ) ^ r = 2 ^ (r - (a + b)) * 2 ^ a * 2 ^ b := by
    rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hr]
  refine ⟨2 ^ s * (q1 * G), 2 ^ s * (q2 * F), ?_, ?_, ?_, ?_⟩
  · intro h
    have hd : q1 ∣ 2 ^ s * (q2 * F) := h ▸ dvd_mul_of_dvd_right (dvd_mul_right q1 G) _
    rcases (Nat.Prime.dvd_mul hq1).1 hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq1 Nat.prime_two).mp (hq1.dvd_of_dvd_pow h1)
      rw [this] at o1; exact (Nat.not_even_iff_odd.2 o1) even_two
    · rcases (Nat.Prime.dvd_mul hq1).1 h1 with h2 | h2
      · exact n12 ((Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h2)
      · exact n1F ((Nat.prime_dvd_prime_iff_eq hq1 hF).mp h2)
  · rw [Nat.totient_mul cm, Nat.totient_mul c1G, t2, Nat.totient_prime hq1, Nat.totient_prime hG,
      e2r]
    simp [hq1d, hGd]; ring
  · rw [Nat.totient_mul cn, Nat.totient_mul c2F, t2, Nat.totient_prime hq2, Nat.totient_prime hF,
      e2r]
    simp [hq2d, hFd]; ring
  · haveI : Fact q1.Prime := ⟨hq1⟩
    haveI : Fact q2.Prime := ⟨hq2⟩
    haveI : Fact F.Prime := ⟨hF⟩
    haveI : Fact G.Prime := ⟨hG⟩
    obtain ⟨sw⟩ := cyc_swap (X1 := (ZMod q1)ˣ) (X2 := (ZMod G)ˣ) (Y1 := (ZMod q2)ˣ)
      (Y2 := (ZMod F)ˣ) p a b ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
      (by rw [card_units_prime]; simp [hq1d]) (by rw [card_units_prime]; simp [hGd])
      (by rw [card_units_prime]; simp [hq2d]) (by rw [card_units_prime]; simp [hFd])
    exact ⟨(unitsCRT cm).trans ((MulEquiv.prodCongr (MulEquiv.refl _)
      (((unitsCRT c1G).trans sw).trans (unitsCRT c2F).symm)).trans (unitsCRT cn).symm)⟩

theorem main_proof : ∀ (p F G : ℕ), p.Prime → OMA.S_oeis_a398282.SmallFermatPrime F →
    OMA.S_oeis_a398282.SmallFermatPrime G → F ≠ G → (p * (F - 1) + 1).Prime →
    (p * (G - 1) + 1).Prime → ∀ (r : ℕ), 0 < r →
    (∃ m : ℕ, Nat.totient m = p * 2 ^ r) →
    ∃ m n : ℕ, m ≠ n ∧ Nat.totient m = p * 2 ^ r ∧
      Nat.totient n = p * 2 ^ r ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  intro p F G hp hFs hGs hFG hq1 hq2 r hr hm
  obtain ⟨m0, hm0⟩ := hm
  have hF := hFs.1
  have hG := hGs.1
  obtain ⟨a, ha, rfl⟩ := fermat_small hFs
  obtain ⟨b, hb, rfl⟩ := fermat_small hGs
  simp only [Nat.add_sub_cancel] at hq1 hq2
  have hab : a ≠ b := by rintro rfl; exact hFG rfl
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | (exfalso; revert hq1; norm_num; done)
        | (exfalso; revert hq2; norm_num; done)
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha16 : a ≤ 16 := by omega
  have hb16 : b ≤ 16 := by omega
  by_cases hB : a + b ≤ r
  · exact big_case hp hp2 ha0 hb0 hab hF hG hq1 hq2 hB
  by_cases hA : a ≤ r
  · obtain ⟨k, ok, tk⟩ := odd_pre_of_q hp hp2 ha0 hA (by omega) hq1
    exact pair_of_odd k _ ok tk
  by_cases hA' : b ≤ r
  · obtain ⟨k, ok, tk⟩ := odd_pre_of_q hp hp2 hb0 hA' (by omega) hq2
    exact pair_of_odd k _ ok tk
  -- small r: use the given preimage m0
  have hr16 : r < 16 := by omega
  have hm00 : m0 ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hm0
    exact absurd hm0.symm (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hp.pos (Nat.two_pow_pos r)))
  have hpd : p ∣ φ m0 := hm0 ▸ dvd_mul_right p _
  rcases dvd_totient_cases hp hm00 hpd with ⟨l, hl, hlm, hpl⟩ | hp2m
  · obtain ⟨u, hu⟩ := hpl
    have hd : p * u ∣ p * 2 ^ r := by
      rw [← hu, ← hm0, ← Nat.totient_prime hl]; exact Nat.totient_dvd_of_dvd hlm
    obtain ⟨t, ht, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    have hl1 : l = p * 2 ^ t + 1 := by have := hl.two_le; omega
    have ht0 : t ≠ 0 := by
      rintro rfl
      have hlodd : l ≠ 2 := by intro h; rw [h] at hu; simp at hu; exact hp.one_lt.ne' hu.symm
      have := hl.eq_one_or_self_of_dvd 2 (by
        rw [hl1, pow_zero, mul_one]
        exact (hp.odd_of_ne_two hp2).add_one.two_dvd)
      omega
    rw [hl1] at hl
    obtain ⟨k, ok, tk⟩ := odd_pre_of_q hp hp2 ht0 ht (by omega) hl
    exact pair_of_odd k _ ok tk
  · have hd : p * (p - 1) ∣ p * 2 ^ r := by
      rw [← hm0]
      have := Nat.totient_dvd_of_dvd hp2m
      rwa [Nat.totient_prime_pow hp (by norm_num), pow_one] at this
    obtain ⟨c, hc, hpc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    have hpe : p = 2 ^ c + 1 := by have := hp.two_le; omega
    have hc15 : c ≤ 15 := by omega
    subst hpe
    interval_cases c <;> try first
      | (exfalso; revert hp2; norm_num; done)
      | (exfalso; revert hp; norm_num; done)
    · -- p = 3, use 7 = 3 * 2 + 1
      obtain ⟨k, ok, tk⟩ := odd_pre_of_q hp hp2 (t := 1) (r := r) (by norm_num) (by omega) (by omega)
        (by norm_num)
      exact pair_of_odd k _ ok tk
    · -- p = 5, use 11 = 5 * 2 + 1
      obtain ⟨k, ok, tk⟩ := odd_pre_of_q hp hp2 (t := 1) (r := r) (by norm_num) (by omega) (by omega)
        (by norm_num)
      exact pair_of_odd k _ ok tk
    · -- p = 17, use 137 = 17 * 8 + 1
      obtain ⟨k, ok, tk⟩ := odd_pre_of_q hp hp2 (t := 3) (r := r) (by norm_num) (by omega) (by omega)
        (by norm_num)
      exact pair_of_odd k _ ok tk
    · -- p = 257, use 257^2 with phi = 257 * 2^8
      obtain ⟨k, ok, tk⟩ := build8 (257 ^ 2) (r - 8) (by omega) (by decide) (by decide)
        (by decide) (by decide)
      refine pair_of_odd k _ ok ?_
      rw [tk, Nat.totient_prime_pow (by norm_num) (by norm_num), pow_split 8 r (by omega)]
      norm_num; ring

end OMA.A398282Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a398282.main := OMA.A398282Aux.main_proof

