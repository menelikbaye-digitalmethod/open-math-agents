import OMAStatements.S_oeis_a320632
import Mathlib

namespace OMA.P_a320632
open ArithmeticFunction

def IsFact (k : ℕ) (F : Multiset ℕ) : Prop := (∀ x ∈ F, 2 ≤ x) ∧ F.prod = k
def S : Set ℕ := {k | ∃ F G : Multiset ℕ, IsFact k F ∧ IsFact k G ∧ F ≠ G ∧
    ∀ x ∈ F, ∀ y ∈ G, ¬ x ∣ y ∧ ¬ y ∣ x}

lemma peel {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime) (hpk : p ∣ k) : ∃ a m, 1 ≤ a ∧ ¬ p ∣ m ∧ 0 < m ∧
    k = p ^ a * m ∧ Nat.Coprime (p ^ a) m ∧ cardDistinctFactors k = cardDistinctFactors m + 1 ∧
    cardFactors k = cardFactors m + a ∧ (Nat.divisors k).card = (a + 1) * (Nat.divisors m).card := by
  obtain ⟨a, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.one_lt.ne'
  have hm : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
  have ha : a ≠ 0 := by rintro rfl; simp at hpk; exact hpm hpk
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  refine ⟨a, m, by omega, hpm, Nat.pos_of_ne_zero hm, rfl, hcop, ?_, ?_, ?_⟩
  · rw [cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime_pow hp ha]; ring
  · rw [cardFactors_mul (pow_ne_zero _ hp.ne_zero) hm, cardFactors_apply_prime_pow hp]; ring
  · rw [Nat.Coprime.card_divisors_mul hcop, ← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

lemma bounds : ∀ k : ℕ, 0 < k → cardDistinctFactors k ≤ cardFactors k ∧
    2 ^ (cardDistinctFactors k) * (2 + cardFactors k) ≤
      2 * (Nat.divisors k).card + 2 ^ (cardDistinctFactors k) * cardDistinctFactors k ∧
    (Nat.divisors k).card ≤ 2 ^ (cardFactors k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases eq_or_ne k 1 with rfl | hk1
  · simp
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨a, m, ha, -, hm, hkm, -, hw, hO, hd⟩ := peel hk.ne' hp hpk
  have hmk : m < k := by
    have : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    rw [hkm]; nlinarith
  obtain ⟨h1, h2, h3⟩ := ih m hmk hm
  rw [hw, hO, hd]
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h1
  set w := cardDistinctFactors m
  set D := (Nat.divisors m).card
  refine ⟨by omega, ?_, ?_⟩
  · rw [hy] at h2 ⊢
    rw [pow_succ]
    have hP := Nat.mul_le_mul_left (a' + 1 + 1) h2
    nlinarith [Nat.zero_le (a' * 2 ^ w * y)]
  · rw [pow_add, mul_comm]
    exact Nat.mul_le_mul h3 (by have := Nat.lt_two_pow_self (n := a' + 1); omega)

lemma mem_S_of {k : ℕ} {F G : Multiset ℕ} (hF : IsFact k F) (hG : IsFact k G) (hF0 : F ≠ 0)
    (h : ∀ x ∈ F, ∀ y ∈ G, ¬ x ∣ y ∧ ¬ y ∣ x) : k ∈ S := by
  refine ⟨F, G, hF, hG, ?_, h⟩
  rintro rfl
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hF0
  exact (h x hx x hx).1 dvd_rfl

lemma nd {u X Y : ℕ} (hu : 2 ≤ u) (huX : u ∣ X) (h : Nat.Coprime u Y) : ¬ X ∣ Y := by
  intro hXY
  have := Nat.Coprime.eq_one_of_dvd h (huX.trans hXY)
  omega

lemma ndl {u v Y : ℕ} (hu : 2 ≤ u) (h : Nat.Coprime u Y) : ¬ u * v ∣ Y :=
  nd hu (dvd_mul_right u v) h

lemma ndr {u v Y : ℕ} (hv : 2 ≤ v) (h : Nat.Coprime v Y) : ¬ u * v ∣ Y :=
  nd hv (dvd_mul_left v u) h

lemma isFact_pair {k x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (h : x * y = k) : IsFact k {x, y} := by
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · simp [h]

lemma pair_ne {x y : ℕ} : ({x, y} : Multiset ℕ) ≠ 0 := by simp

lemma con4 {A B C D : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C) (hD : 2 ≤ D)
    (h1 : Nat.Coprime A (B * (C * D))) (h2 : Nat.Coprime B (C * D)) (h3 : Nat.Coprime C D) :
    A * (B * (C * D)) ∈ S := by
  simp only [Nat.coprime_mul_iff_right] at h1 h2
  obtain ⟨hAB, hAC, hAD⟩ := h1
  obtain ⟨hBC, hBD⟩ := h2
  have hBA := hAB.symm; have hCA := hAC.symm; have hDA := hAD.symm
  have hCB := hBC.symm; have hDB := hBD.symm; have hDC := h3.symm
  refine mem_S_of (F := {A * B, C * D}) (G := {A * C, B * D})
    (isFact_pair (by nlinarith) (by nlinarith) (by ring))
    (isFact_pair (by nlinarith) (by nlinarith) (by ring)) pair_ne ?_
  intro x hx y hy
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
    first
    | exact ndl (by assumption) (by simp only [Nat.coprime_mul_iff_right]; exact ⟨by assumption, by assumption⟩)
    | exact ndr (by assumption) (by simp only [Nat.coprime_mul_iff_right]; exact ⟨by assumption, by assumption⟩)

lemma con3 {p e Q R : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hQ : 2 ≤ Q) (hR : 2 ≤ R)
    (h1 : Nat.Coprime (p ^ (e + 1)) Q) (h2 : Nat.Coprime (p ^ (e + 1)) R) (h3 : Nat.Coprime Q R) :
    p ^ (e + 1) * (Q * R) ∈ S := by
  have hp2 := hp.two_le
  have hpQ : Nat.Coprime p Q := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) h1
  have hpR : Nat.Coprime p R := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) h2
  have hpe : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hpe1 : 2 ≤ p ^ (e + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
  refine mem_S_of (F := {p ^ (e + 1), Q * R}) (G := {p ^ e * Q, p * R})
    (isFact_pair hpe1 (by nlinarith) rfl)
    (isFact_pair (by nlinarith) (by nlinarith) (by ring)) pair_ne ?_
  intro x hx y hy
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> refine ⟨?_, ?_⟩
  · rw [pow_succ]; intro h
    have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h
    exact nd hp2 this hpQ dvd_rfl
  · exact ndr hQ (Nat.Coprime.pow_right _ hpQ.symm)
  · rw [pow_succ']; intro h
    have := Nat.dvd_of_mul_dvd_mul_left hp.pos h
    exact nd hp2 (dvd_pow_self p (by omega)) hpR this
  · exact ndr hR (Nat.Coprime.pow_right _ hpR.symm)
  · exact ndr hR (by simp only [Nat.coprime_mul_iff_right]; exact ⟨Nat.Coprime.pow_right _ hpR.symm, h3.symm⟩)
  · exact nd hp2 (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) Q)
      (by simp only [Nat.coprime_mul_iff_right]; exact ⟨hpQ, hpR⟩)
  · exact ndl hQ (by simp only [Nat.coprime_mul_iff_right]; exact ⟨hpQ.symm, h3⟩)
  · exact ndl hp2 (by simp only [Nat.coprime_mul_iff_right]; exact ⟨hpQ, hpR⟩)

lemma con2 {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (he : 1 ≤ e) (hf : 1 ≤ f) :
    p ^ (e + 1) * q ^ (f + 1) ∈ S := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpe : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hpe1 : 2 ≤ p ^ (e + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hqf : 2 ≤ q ^ f := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hqf1 : 2 ≤ q ^ (f + 1) := le_trans hq2 (Nat.le_self_pow (by omega) q)
  refine mem_S_of (F := {p ^ (e + 1), q ^ (f + 1)}) (G := {p * q, p ^ e * q ^ f})
    (isFact_pair hpe1 hqf1 rfl)
    (isFact_pair (by nlinarith) (by nlinarith) (by ring)) pair_ne ?_
  intro x hx y hy
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> refine ⟨?_, ?_⟩
  · rw [pow_succ']; intro h
    have := Nat.dvd_of_mul_dvd_mul_left hp.pos h
    exact nd hp2 (dvd_pow_self p (by omega)) hc this
  · exact ndr hq2 (Nat.Coprime.pow_right _ hc.symm)
  · rw [pow_succ]; intro h
    have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h
    exact nd hp2 this (Nat.Coprime.pow_right _ hc) dvd_rfl
  · exact nd hq2 (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
      (Nat.Coprime.pow_right _ hc.symm)
  · rw [pow_succ]; intro h
    have := Nat.dvd_of_mul_dvd_mul_right hq.pos h
    exact nd hq2 (dvd_pow_self q (by omega)) hc.symm this
  · exact ndl hp2 (Nat.Coprime.pow_right _ hc)
  · rw [pow_succ]; intro h
    have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos f) (h.trans (by rw [mul_comm]))
    exact nd hq2 this (Nat.Coprime.pow_right _ hc.symm) dvd_rfl
  · exact nd hp2 (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
      (Nat.Coprime.pow_right _ hc)

lemma two_le_cardFactors {x : ℕ} (hx : 2 ≤ x) (hnp : ¬ x.Prime) : 2 ≤ cardFactors x := by
  by_contra hc
  interval_cases h : cardFactors x
  · rcases cardFactors_eq_zero_iff_eq_zero_or_one.1 h with h | h <;> omega
  · exact hnp (cardFactors_eq_one_iff_prime.1 h)

lemma notS_cf3 {k : ℕ} (hk : 1 ≤ k) (hO : cardFactors k ≤ 3) : k ∉ S := by
  rintro ⟨F, G, ⟨hF2, hFp⟩, ⟨hG2, hGp⟩, hne, h⟩
  by_cases hPF : ∃ x ∈ F, x.Prime
  · obtain ⟨x, hx, hxp⟩ := hPF
    have : x ∣ G.prod := hGp ▸ hFp ▸ Multiset.dvd_prod hx
    obtain ⟨y, hy, hxy⟩ := hxp.prime.exists_mem_multiset_dvd this
    exact (h x hx y hy).1 hxy
  by_cases hPG : ∃ y ∈ G, y.Prime
  · obtain ⟨y, hy, hyp⟩ := hPG
    have : y ∣ F.prod := hFp ▸ hGp ▸ Multiset.dvd_prod hy
    obtain ⟨x, hx, hyx⟩ := hyp.prime.exists_mem_multiset_dvd this
    exact (h x hx y hy).2 hyx
  push Not at hPF hPG
  have key : ∀ H : Multiset ℕ, (∀ x ∈ H, 2 ≤ x) → (∀ x ∈ H, ¬ x.Prime) → H.prod = k →
      H = 0 ∨ H = {k} := by
    intro H h2 hnp hp
    rcases Multiset.empty_or_exists_mem H with h0 | ⟨x, hx⟩
    · exact Or.inl h0
    obtain ⟨H1, rfl⟩ := Multiset.exists_cons_of_mem hx
    rcases Multiset.empty_or_exists_mem H1 with h1 | ⟨y, hy⟩
    · right; subst h1; simp at hp ⊢; exact hp
    exfalso
    obtain ⟨H2, rfl⟩ := Multiset.exists_cons_of_mem hy
    have hx2 := h2 x (by simp)
    have hy2 := h2 y (by simp)
    have hxO := two_le_cardFactors hx2 (hnp x (by simp))
    have hyO := two_le_cardFactors hy2 (hnp y (by simp))
    simp only [Multiset.prod_cons] at hp
    have h0 : H2.prod ≠ 0 := by rintro h0; rw [h0] at hp; simp at hp; omega
    rw [← hp, cardFactors_mul (by omega) (by positivity), cardFactors_mul (by omega) h0] at hO
    omega
  rcases key F hF2 hPF hFp with rfl | rfl <;> rcases key G hG2 hPG hGp with h' | h'
  · exact hne h'.symm
  · simp at hFp; have := hG2 k (by simp [h']); omega
  · rw [h'] at hGp; simp at hGp; have := hF2 k (by simp); omega
  · exact hne h'.symm

lemma notS_pp {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c) : p ^ c ∉ S := by
  rintro ⟨F, G, ⟨hF2, hFp⟩, ⟨hG2, hGp⟩, hne, h⟩
  have h1 : 1 < p ^ c := Nat.one_lt_pow (by omega) hp.one_lt
  have hF0 : F ≠ 0 := by rintro rfl; simp at hFp; omega
  have hG0 : G ≠ 0 := by rintro rfl; simp at hGp; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hF0
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hG0
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (hFp ▸ Multiset.dvd_prod hx)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (hGp ▸ Multiset.dvd_prod hy)
  rcases le_total i j with hij | hij
  · exact (h _ hx _ hy).1 (pow_dvd_pow p hij)
  · exact (h _ hx _ hy).2 (pow_dvd_pow p hij)

lemma notS_qpp {q r c : ℕ} (hq : q.Prime) (hr : r.Prime) : q * r ^ c ∉ S := by
  rintro ⟨F, G, ⟨hF2, hFp⟩, ⟨hG2, hGp⟩, hne, h⟩
  have hqk : q ∣ q * r ^ c := dvd_mul_right q _
  obtain ⟨x, hx, hqx⟩ := hq.prime.exists_mem_multiset_dvd (hFp ▸ hqk)
  obtain ⟨y, hy, hqy⟩ := hq.prime.exists_mem_multiset_dvd (hGp ▸ hqk)
  have hxk : x ∣ q * r ^ c := hFp ▸ Multiset.dvd_prod hx
  have hyk : y ∣ q * r ^ c := hGp ▸ Multiset.dvd_prod hy
  obtain ⟨x', rfl⟩ := hqx
  obtain ⟨y', rfl⟩ := hqy
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hr).1 (Nat.dvd_of_mul_dvd_mul_left hq.pos hxk)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hr).1 (Nat.dvd_of_mul_dvd_mul_left hq.pos hyk)
  rcases le_total i j with hij | hij
  · exact (h _ hx _ hy).1 (mul_dvd_mul_left q (pow_dvd_pow r hij))
  · exact (h _ hx _ hy).2 (mul_dvd_mul_left q (pow_dvd_pow r hij))

lemma powf : ∀ w : ℕ, 4 ≤ w → 2 * w ≤ 2 ^ w ∧ w * w + 3 ≤ 2 ^ w + w := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; constructor <;> nlinarith

lemma two_le_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) : 2 ≤ p ^ a :=
  le_trans hp.two_le (Nat.le_self_pow (by omega) p)

lemma cop_pp {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : Nat.Coprime (p ^ a) (q ^ b) :=
  Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 h)

lemma arith4 {D O w P : ℤ} (hL : P * (2 + O) ≤ 2 * D + P * w) (h1 : 2 * w ≤ P)
    (h2 : w * w + 3 ≤ P + w) (h3 : w ≤ O) (_h4 : 4 ≤ w) : D - 2 > (O - 1) * w := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]

theorem final (k : ℕ) (hk : 1 ≤ k) :
    (k ∈ S ↔ ((Nat.divisors k).card : ℤ) - 2 >
      ((cardFactors k : ℤ) - 1) * (cardDistinctFactors k : ℤ)) := by
  obtain ⟨hwO, hL, hU⟩ := bounds k hk
  rcases eq_or_ne k 1 with rfl | hk1
  · constructor
    · intro h; exact absurd h (notS_cf3 le_rfl (by simp))
    · intro h; norm_num at h
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨a, m1, ha, hpm1, hm1, hk_eq, hc1, hw1, hO1, hd1⟩ := peel (by omega) hp hpk
  rcases eq_or_ne m1 1 with rfl | hm1'
  · simp only [cardDistinctFactors_one, cardFactors_one, Nat.divisors_one, Finset.card_singleton]
      at hw1 hO1 hd1
    rw [hw1, hO1, hd1]
    subst hk_eq
    rw [mul_one]
    constructor
    · intro h; exact absurd h (notS_pp hp ha)
    · intro h; push_cast at h; linarith
  obtain ⟨q, hq, hqm1⟩ := Nat.exists_prime_and_dvd hm1'
  obtain ⟨b, m2, hb, hqm2, hm2, hm1_eq, hc2, hw2, hO2, hd2⟩ := peel (by omega) hq hqm1
  have hpq : p ≠ q := by rintro rfl; exact hpm1 hqm1
  rcases eq_or_ne m2 1 with rfl | hm2'
  · simp only [cardDistinctFactors_one, cardFactors_one, Nat.divisors_one, Finset.card_singleton]
      at hw2 hO2 hd2
    rw [hw1, hO1, hd1, hw2, hO2, hd2]
    subst hk_eq; subst hm1_eq
    rw [mul_one]
    push_cast
    by_cases hab : 2 ≤ a ∧ 2 ≤ b
    · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
      obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
      have h1 : (1 : ℤ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
      have h2 : (1 : ℤ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
      constructor
      · intro; push_cast; nlinarith
      · intro; exact con2 hp hq hpq (by omega) (by omega)
    · have : a = 1 ∨ b = 1 := by omega
      constructor
      · intro hS
        rcases this with rfl | rfl
        · rw [pow_one] at hS; exact absurd hS (notS_qpp hp hq)
        · rw [pow_one, mul_comm] at hS; exact absurd hS (notS_qpp hq hp)
      · intro h
        rcases this with rfl | rfl <;> push_cast at h <;> nlinarith
  obtain ⟨r, hr, hrm2⟩ := Nat.exists_prime_and_dvd hm2'
  obtain ⟨c, m3, hc, hrm3, hm3, hm2_eq, hc3, hw3, hO3, hd3⟩ := peel (by omega) hr hrm2
  have hpr : p ≠ r := by
    rintro rfl; exact hpm1 (hm1_eq ▸ dvd_mul_of_dvd_right hrm2 _)
  have hqr : q ≠ r := by rintro rfl; exact hqm2 hrm2
  rcases eq_or_ne m3 1 with rfl | hm3'
  · have hw : cardDistinctFactors k = 3 := by rw [hw1, hw2, hw3]; simp
    have hO : cardFactors k = a + b + c := by rw [hO1, hO2, hO3]; simp; ring
    rw [hw] at hL hwO ⊢
    by_cases h4 : 4 ≤ cardFactors k
    · constructor
      · intro
        have : (4 : ℤ) ≤ cardFactors k := by exact_mod_cast h4
        have hL' : (2 : ℤ) ^ 3 * (2 + cardFactors k) ≤ 2 * (Nat.divisors k).card + 2 ^ 3 * 3 := by
          exact_mod_cast hL
        push_cast; nlinarith
      · intro
        subst hk_eq; subst hm1_eq; subst hm2_eq
        rw [hO] at h4
        have hP := two_le_pow hp ha
        have hQ := two_le_pow hq hb
        have hR := two_le_pow hr hc
        rcases (show 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c by omega) with h | h | h
        · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
          rw [mul_one]
          exact con3 hp (by omega) hQ hR (cop_pp hp hq hpq) (cop_pp hp hr hpr) (cop_pp hq hr hqr)
        · obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
          rw [show p ^ a * (q ^ (e + 1) * (r ^ c * 1)) = q ^ (e + 1) * (p ^ a * r ^ c) by ring]
          exact con3 hq (by omega) hP hR (cop_pp hq hp hpq.symm) (cop_pp hq hr hqr)
            (cop_pp hp hr hpr)
        · obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
          rw [show p ^ a * (q ^ b * (r ^ (e + 1) * 1)) = r ^ (e + 1) * (p ^ a * q ^ b) by ring]
          exact con3 hr (by omega) hP hQ (cop_pp hr hp hpr.symm) (cop_pp hr hq hqr.symm)
            (cop_pp hp hq hpq)
    · have h3 : cardFactors k = 3 := by omega
      rw [h3] at hU ⊢
      constructor
      · intro hS; exact absurd hS (notS_cf3 hk (by omega))
      · intro h
        have : ((Nat.divisors k).card : ℤ) ≤ 8 := by exact_mod_cast hU
        push_cast at h; linarith
  · have hm3p := cardDistinctFactors_pos.2 (show 1 < m3 by omega)
    have hw : 4 ≤ cardDistinctFactors k := by rw [hw1, hw2, hw3]; omega
    constructor
    · intro
      obtain ⟨hP1, hP2⟩ := powf _ hw
      have hL' := hL
      zify at hL' hP1 hP2 hwO hw
      exact arith4 hL' hP1 hP2 hwO hw
    · intro
      subst hk_eq; subst hm1_eq; subst hm2_eq
      exact con4 (two_le_pow hp ha) (two_le_pow hq hb) (two_le_pow hr hc) (by omega) hc1 hc2 hc3

end OMA.P_a320632

theorem OMA.solution : type_of% @OMA.S_oeis_a320632.main := by
  intro k hk
  have h := OMA.P_a320632.final k hk
  have e : OMA.S_oeis_a320632.InSeq k ↔ k ∈ OMA.P_a320632.S := Iff.rfl
  rw [e]
  exact h
