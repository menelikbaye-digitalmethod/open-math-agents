import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41

/-! A product estimate for prime powers congruent to one modulo six. -/

namespace OMA.FreiEstimate

open Finset

/-- Product of the first `m` terms of the progression starting at `b` with step six. -/
def progressionProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, b => b * progressionProduct m (b + 6)

lemma progressionProduct_mono (m : ℕ) {b c : ℕ} (h : b ≤ c) :
    progressionProduct m b ≤ progressionProduct m c := by
  induction m generalizing b c with
  | zero => rfl
  | succ m ih => exact Nat.mul_le_mul h (ih (by omega))

/-- Among at most `m` distinct integers congruent to one modulo six and at least `b`,
the first `m` eligible integers maximize the product of the factors `(1 + q) / q`. -/
lemma odd_product_bound (m : ℕ) (S : Finset ℕ) (b : ℕ) (hb : b % 6 = 1)
    (hc : S.card ≤ m) (hs : ∀ q ∈ S, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ S, (1 + q)) * progressionProduct m b ≤
      (∏ q ∈ S, q) * progressionProduct m (b + 1) := by
  induction m generalizing S b with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by omega)
    simp [h, progressionProduct]
  | succ m ih =>
    by_cases hne : S.Nonempty
    · let q := S.min' hne
      have hq : q ∈ S := S.min'_mem hne
      have hlow := (hs q hq).1
      have hrest := ih (S.erase q) (b + 6) (by omega)
        (by rw [card_erase_of_mem hq]; omega) (by
          intro t ht
          have htq : q < t := S.min'_lt_of_mem_erase_min' hne ht
          obtain ⟨_, hmod⟩ := hs t (mem_of_mem_erase ht)
          exact ⟨by omega, hmod⟩)
      have hfirst : (1 + q) * b ≤ q * (b + 1) := by nlinarith
      rw [← mul_prod_erase S (fun t => 1 + t) hq, ← mul_prod_erase S (fun t => t) hq]
      change (1 + q) * (∏ t ∈ S.erase q, (1 + t)) * (b * progressionProduct m (b + 6)) ≤
        q * (∏ t ∈ S.erase q, t) * ((b + 1) * progressionProduct m (b + 1 + 6))
      calc
        _ = ((1 + q) * b) * ((∏ t ∈ S.erase q, (1 + t)) * progressionProduct m (b + 6)) := by ring
        _ ≤ (q * (b + 1)) * ((∏ t ∈ S.erase q, t) * progressionProduct m (b + 6 + 1)) :=
          Nat.mul_le_mul hfirst hrest
        _ = _ := by ring
    · have hempty := not_nonempty_iff_eq_empty.mp hne
      simpa [hempty] using (progressionProduct_mono (m + 1) (Nat.le_succ b))

/-- For exponents two through forty-nine, even the maximal product falls short of two. -/
lemma small_exponent_bound : ∀ a : Fin 50, 2 ≤ a.val →
    (1 + 2 ^ a.val) * progressionProduct (a.val + 1) 8 <
      2 * 2 ^ a.val * progressionProduct (a.val + 1) 7 := by
  decide +kernel

end OMA.FreiEstimate

open Finset OMA.FreiEstimate
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41.H1 := by
  intro n hn hthree
  let a := padicValNat 2 n
  let Q (p : ℕ) := p ^ n.factorization p
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hQtwo : Q 2 = 2 ^ a := congrArg (2 ^ ·) ha
  have hmod (p : ℕ) (hp : p ∈ n.primeFactors) : Q p % 3 = 1 := by
    have hfactor : 1 + Q p ∣ 2 * n := by
      rw [← prod_eq_two_mul hn]
      exact dvd_prod_of_mem (fun r => 1 + Q r) hp
    have hzero : ¬ 3 ∣ Q p := fun h => hthree (h.trans (Nat.ordProj_dvd n p))
    have hsucc : ¬ 3 ∣ 1 + Q p := by
      intro h
      have := h.trans hfactor
      omega
    omega
  have heven : Even a := by
    apply Nat.even_iff.mpr
    by_contra ho
    have hd := three_dvd_two_pow_add_one (m := a) (by omega)
    have hm := hmod 2 htwo
    rw [hQtwo] at hm
    omega
  refine ⟨heven, ?_, fun p hp _ => hmod p hp⟩
  change 50 ≤ a
  by_contra hsmall
  have hamin : 2 ≤ a := by
    have := hexp 2 htwo
    have := Nat.even_iff.mp heven
    omega
  let P := n.primeFactors.erase 2
  let S := P.image Q
  have hcard : S.card ≤ a + 1 := by
    have hP : P = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [P, and_comm]
    exact card_image_le.trans (hP ▸ card_odd_primeFactors_le hn)
  have hs (q : ℕ) (hq : q ∈ S) : 7 ≤ q ∧ q % 6 = 1 := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hp2, hpn⟩ := mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have ho : Odd (Q p) := (hprime.odd_of_ne_two hp2).pow
    have htwo' : 1 < Q p := one_lt_pow₀ hprime.one_lt (hexp p hpn).ne'
    have hm := hmod p hpn
    have := Nat.odd_iff.mp ho
    constructor <;> omega
  have hinj : Set.InjOn Q (↑P : Set ℕ) := by
    intro p hp r hr heq
    have hp' := mem_of_mem_erase hp
    have hr' := mem_of_mem_erase hr
    have heq' := congrArg Nat.primeFactors heq
    change (p ^ n.factorization p).primeFactors = (r ^ n.factorization r).primeFactors at heq'
    rwa [Nat.primeFactors_prime_pow (hexp p hp').ne' (Nat.prime_of_mem_primeFactors hp'),
      Nat.primeFactors_prime_pow (hexp r hr').ne' (Nat.prime_of_mem_primeFactors hr'),
      singleton_inj] at heq'
  have hbalance : (1 + 2 ^ a) * (∏ q ∈ S, (1 + q)) = 2 * 2 ^ a * (∏ q ∈ S, q) := by
    have hN := prod_primeFactors_pow_self hn.2.ne'
    have hsum := prod_eq_two_mul hn
    change (∏ p ∈ n.primeFactors, Q p) = n at hN
    change (∏ p ∈ n.primeFactors, (1 + Q p)) = 2 * n at hsum
    rw [← mul_prod_erase _ _ htwo, hQtwo] at hN hsum
    dsimp only [S]
    rw [prod_image hinj, prod_image hinj, mul_assoc]
    exact hsum.trans (congrArg (2 * ·) hN.symm)
  have hpack := odd_product_bound (a + 1) S 7 (by decide) hcard hs
  have hnum := small_exponent_bound ⟨a, by omega⟩ hamin
  change (1 + 2 ^ a) * progressionProduct (a + 1) 8 <
    2 * 2 ^ a * progressionProduct (a + 1) 7 at hnum
  have hpos : 0 < ∏ q ∈ S, q :=
    prod_pos fun q hq => lt_of_lt_of_le (by decide : 0 < 7) (hs q hq).1
  let D := ∏ q ∈ S, q
  let U := ∏ q ∈ S, (1 + q)
  change (1 + 2 ^ a) * U = 2 * 2 ^ a * D at hbalance
  change U * progressionProduct (a + 1) 7 ≤ D * progressionProduct (a + 1) 8 at hpack
  apply lt_irrefl (2 * 2 ^ a * D * progressionProduct (a + 1) 7)
  calc
    _ = (1 + 2 ^ a) * (U * progressionProduct (a + 1) 7) := by rw [← hbalance, mul_assoc]
    _ ≤ (1 + 2 ^ a) * (D * progressionProduct (a + 1) 8) := Nat.mul_le_mul_left _ hpack
    _ = ((1 + 2 ^ a) * progressionProduct (a + 1) 8) * D := by ring
    _ < (2 * 2 ^ a * progressionProduct (a + 1) 7) * D := Nat.mul_lt_mul_of_pos_right hnum hpos
    _ = _ := by ring
