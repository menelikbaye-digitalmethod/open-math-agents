import OMAStatements.S_oeis_a001013
import Mathlib

/-! Reduction to the completeness of the 33 prime-complete products of
consecutive composite integers listed in A392163 among products whose prime
valuations are nonincreasing, together with the finite Jordan–Polya filter on
that list. The block-representation and valuation-monotonicity steps are proved
below. The OEIS finiteness comment itself is not assumed as a theorem. -/
namespace OMA.R_oeis_a001013_R3

open OMA.S_oeis_a001013

def H1 : Prop :=
  ∀ k g : ℕ, 2 ≤ g → g ≤ k - 2 →
    (∀ p : ℕ, k - g < p → p ≤ k → ¬p.Prime) →
    (∃ A : ℕ, ∀ p : ℕ, p.Prime → (p ∣ k.descFactorial g ↔ p ≤ A)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
      padicValNat q (k.descFactorial g) ≤ padicValNat p (k.descFactorial g)) →
    k.descFactorial g ∈
      ([72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
        50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
        2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
        85765680, 96049800, 153153000, 15178363200, 37822664880,
        401392571580] : List ℕ)

def H2 : Prop :=
  ∀ n : ℕ,
    n ∈ ([72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
      50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
      2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
      85765680, 96049800, 153153000, 15178363200, 37822664880,
      401392571580] : List ℕ) →
    IsJordanPolya n → n = 72 ∨ n = 240 ∨ n = 720

lemma factorial_valuation_le {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    padicValNat q n.factorial ≤ padicValNat p n.factorial := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  rw [padicValNat_factorial (p := q) (b := n + 1)
      (Nat.lt_succ_of_le (Nat.log_le_self q n)),
    padicValNat_factorial (p := p) (b := n + 1)
      (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.div_le_div_left (Nat.pow_le_pow_left hpq i) (Nat.pow_pos hp.pos)

lemma factorial_product_valuation_le (s : Multiset ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    padicValNat q (s.map Nat.factorial).prod ≤
      padicValNat p (s.map Nat.factorial).prod := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (by simp [Nat.factorial_ne_zero]),
      padicValNat.mul (Nat.factorial_ne_zero _) (by simp [Nat.factorial_ne_zero])]
    exact Nat.add_le_add (factorial_valuation_le hp hq hpq) ih

lemma block_endpoints (k g : ℕ) (hg : 2 ≤ g) (hgk : g ≤ k - 2)
    (h : k.descFactorial g = 72 ∨ k.descFactorial g = 240 ∨
      k.descFactorial g = 720) :
    k = 9 ∨ k = 16 ∨ k = 10 := by
  have hk : k = (k - 1) + 1 := by omega
  have hg' : g = (g - 1) + 1 := by omega
  have hkdvd : k ∣ k.descFactorial g := by
    rw [hk, hg', Nat.succ_descFactorial_succ]
    exact Nat.dvd_mul_right _ _
  have hTpos : 0 < k.descFactorial g := by omega
  have hkT : k ≤ k.descFactorial g := Nat.le_of_dvd hTpos hkdvd
  have hk4 : 4 ≤ k := by omega
  have hsplit := Nat.descFactorial_mul_descFactorial (n := k) hg
  have hdvd2 : k.descFactorial 2 ∣ k.descFactorial g := by
    refine ⟨(k - 2).descFactorial (g - 2), ?_⟩
    exact hsplit.symm.trans (mul_comm _ _)
  have htwo : k.descFactorial 2 ≤ k.descFactorial g := Nat.le_of_dvd hTpos hdvd2
  have hT720 : k.descFactorial g ≤ 720 := by omega
  have hk27 : k ≤ 27 := by
    norm_num [Nat.descFactorial] at htwo
    nlinarith
  have hbase : 3 ≤ k + 1 - g := by omega
  have hpow : 3 ^ g ≤ k.descFactorial g := by
    exact (Nat.pow_le_pow_left hbase g).trans (Nat.pow_sub_le_descFactorial k g)
  have hg9 : g ≤ 9 := by
    by_contra! hbad
    have h10 : 10 ≤ g := by omega
    have : 3 ^ 10 ≤ 3 ^ g := Nat.pow_le_pow_right (by decide) h10
    norm_num at this
    omega
  interval_cases g <;> interval_cases k <;> norm_num [Nat.descFactorial] at *

lemma sup_mem {s : Multiset ℕ} (hs : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | @cons a s ih =>
      by_cases hs0 : s = 0
      · subst s
        simp
      · rw [Multiset.sup_cons]
        rcases le_total a s.sup with hle | hle
        · rw [sup_eq_right.mpr hle]
          exact Multiset.mem_cons_of_mem (ih hs0)
        · rw [sup_eq_left.mpr hle]
          exact Multiset.mem_cons_self a s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001013.main := by
  intro h1 h2 k hk hkex
  have hk2 : k ≠ 2 := fun h => hkex (Or.inl h)
  have hk9 : k ≠ 9 := fun h => hkex (Or.inr (Or.inl h))
  have hk10 : k ≠ 10 := fun h => hkex (Or.inr (Or.inr h))
  by_cases hk1 : k = 1
  · subst k
    constructor
    · intro _
      exact ⟨0, by simp, by simp⟩
    · intro _
      exact ⟨0, by simp, by simp⟩
  have hk3 : 3 ≤ k := by omega
  constructor
  · rintro ⟨s, hs, hprod⟩
    refine ⟨(k - 1) ::ₘ s, ?_, ?_⟩
    · intro j hj
      rw [Multiset.mem_cons] at hj
      rcases hj with rfl | hj
      · exact ⟨by omega, by omega⟩
      · refine ⟨hs j hj, ?_⟩
        have hjdiv : j.factorial ∣ k := by
          rw [← hprod]
          exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨j, hj, rfl⟩)
        have hjle : j ≤ k :=
          (Nat.self_le_factorial j).trans (Nat.le_of_dvd (by omega) hjdiv)
        by_contra hjk
        have hjeq : j = k := le_antisymm hjle (by omega)
        subst j
        exact (Nat.not_le_of_gt (Nat.lt_factorial_self hk3)) (Nat.le_of_dvd (by omega) hjdiv)
    · simp only [Multiset.map_cons, Multiset.prod_cons, hprod]
      rw [mul_comm, Nat.mul_factorial_pred (by omega)]
  · rintro ⟨s, hs, hprod⟩
    by_cases hlast : k - 1 ∈ s
    · let r := s.erase (k - 1)
      have hsplit : (k - 1).factorial * (r.map Nat.factorial).prod = k.factorial := by
        simpa [r, hprod] using
          (Multiset.prod_map_erase (f := Nat.factorial) hlast)
      refine ⟨r, ?_, ?_⟩
      · intro j hj
        exact (hs j (Multiset.mem_of_mem_erase hj)).1
      · apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k - 1))
        calc
          (k - 1).factorial * (r.map Nat.factorial).prod = k.factorial := hsplit
          _ = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
          _ = (k - 1).factorial * k := Nat.mul_comm _ _
    · have hs0 : s ≠ 0 := by
        intro hs0
        subst s
        simp only [Multiset.map_zero, Multiset.prod_zero] at hprod
        have : k ≤ 1 := Nat.factorial_eq_one.mp hprod.symm
        omega
      let a := s.sup
      have ha : a ∈ s := sup_mem hs0
      have ha_bounds := hs a ha
      have ha_le : a ≤ k - 2 := by
        have hne : a ≠ k - 1 := by
          intro h
          exact hlast (h ▸ ha)
        omega
      let g := k - a
      have hg2 : 2 ≤ g := by dsimp [g]; omega
      have hgle : g ≤ k - 2 := by dsimp [g]; omega
      let r := s.erase a
      have hsplit : a.factorial * (r.map Nat.factorial).prod = k.factorial := by
        simpa [r, hprod] using (Multiset.prod_map_erase (f := Nat.factorial) ha)
      have hka : k - g = a := by dsimp [g]; omega
      have hdesc : (r.map Nat.factorial).prod = k.descFactorial g := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a)
        calc
          a.factorial * (r.map Nat.factorial).prod = k.factorial := hsplit
          _ = (k - g).factorial * k.descFactorial g :=
            (Nat.factorial_mul_descFactorial (show g ≤ k by omega)).symm
          _ = a.factorial * k.descFactorial g := by rw [hka]
      have hr0 : r ≠ 0 := by
        intro hr
        have heq : a.factorial = k.factorial := by
          rw [← hsplit, hr]
          simp
        have hlt : a.factorial < k.factorial :=
          Nat.factorial_lt_of_lt (by omega) (by omega)
        exact heq.not_lt hlt
      have hnoprime : ∀ p : ℕ, k - g < p → p ≤ k → ¬p.Prime := by
        intro p hpg hpk hp
        rw [hka] at hpg
        have hpdvd : p ∣ a.factorial * (r.map Nat.factorial).prod := by
          rw [hsplit]
          exact hp.dvd_factorial.mpr hpk
        rcases hp.dvd_mul.mp hpdvd with hpa | hpr
        · have := hp.dvd_factorial.mp hpa
          omega
        · obtain ⟨j, hj, hpj⟩ := hp.prime.exists_mem_multiset_map_dvd hpr
          have hpjle : p ≤ j := hp.dvd_factorial.mp hpj
          have hja : j ≤ a := Multiset.le_sup (Multiset.mem_of_mem_erase hj)
          omega
      have hsupport : ∃ A : ℕ, ∀ p : ℕ, p.Prime →
          (p ∣ k.descFactorial g ↔ p ≤ A) := by
        refine ⟨r.sup, ?_⟩
        intro p hp
        rw [← hdesc]
        constructor
        · intro hpr
          obtain ⟨j, hj, hpj⟩ := hp.prime.exists_mem_multiset_map_dvd hpr
          exact (hp.dvd_factorial.mp hpj).trans (Multiset.le_sup hj)
        · intro hpA
          exact (Nat.dvd_factorial hp.pos hpA).trans
            (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨r.sup, sup_mem hr0, rfl⟩))
      have hmono : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
          padicValNat q (k.descFactorial g) ≤ padicValNat p (k.descFactorial g) := by
        intro p q hp hq hpq
        rw [← hdesc]
        exact factorial_product_valuation_le r hp hq hpq
      have hL := h1 k g hg2 hgle hnoprime hsupport hmono
      have hjp : IsJordanPolya (k.descFactorial g) := by
        rw [← hdesc]
        refine ⟨r, ?_, rfl⟩
        intro j hj
        exact (hs j (Multiset.mem_of_mem_erase hj)).1
      have hvalues := h2 (k.descFactorial g) hL hjp
      have hkvals := block_endpoints k g hg2 hgle hvalues
      have hk16 : k = 16 := by
        rcases hkvals with h | h | h
        · exact (hk9 h).elim
        · exact h
        · exact (hk10 h).elim
      subst k
      exact ⟨{2, 2, 2, 2}, by simp, by norm_num⟩

end OMA.R_oeis_a001013_R3
