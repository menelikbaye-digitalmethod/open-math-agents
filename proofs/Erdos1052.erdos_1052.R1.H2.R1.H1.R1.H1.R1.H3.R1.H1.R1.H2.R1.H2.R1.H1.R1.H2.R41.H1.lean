import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R41

/-! A product estimate for the odd exact prime powers of a unitary perfect number prime to three. -/

namespace FreiEstimate

def strideProd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => b * strideProd k (b + 6)

lemma stride_mono (k : ℕ) {b c : ℕ} (h : b ≤ c) :
    strideProd k b ≤ strideProd k c := by
  induction k generalizing b c with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul h (ih (by omega))

lemma bound (k b : ℕ) (S : Finset ℕ) (hc : S.card ≤ k)
    (hs : ∀ x ∈ S, b ≤ x ∧ x % 6 = b % 6) :
    (∏ x ∈ S, (1 + x)) * strideProd k b ≤
      (∏ x ∈ S, x) * strideProd k (b + 1) := by
  induction k generalizing S b with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hS, strideProd]
  | succ k ih =>
    by_cases hS : S.Nonempty
    · let q := S.min' hS
      have hq : q ∈ S := S.min'_mem hS
      obtain ⟨hqge, hqmod⟩ := hs q hq
      have hrest := ih (b + 6) (S.erase q)
        (by rw [Finset.card_erase_of_mem hq]; omega) (by
          intro x hx
          obtain ⟨hxq, hxS⟩ := Finset.mem_erase.mp hx
          have hmin : q ≤ x := S.min'_le x hxS
          obtain ⟨_, hxmod⟩ := hs x hxS
          constructor <;> omega)
      have hfirst : (1 + q) * b ≤ q * (b + 1) := by nlinarith
      rw [← Finset.mul_prod_erase S (fun x => 1 + x) hq,
        ← Finset.mul_prod_erase S (fun x => x) hq]
      dsimp only [strideProd]
      convert Nat.mul_le_mul hfirst hrest using 1 <;> ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa only [Finset.prod_empty, one_mul] using
        (stride_mono (k + 1) (Nat.le_succ b))

lemma small (a : ℕ) (ha : 0 < a) (hlt : a < 50) (he : Even a) :
    (1 + 2 ^ a) * strideProd (a + 1) 8 <
      (2 * 2 ^ a) * strideProd (a + 1) 7 := by
  obtain ⟨d, rfl⟩ := he
  have check : ∀ i : Fin 25, i.val ≠ 0 →
      (1 + 2 ^ (i.val + i.val)) * strideProd (i.val + i.val + 1) 8 <
        (2 * 2 ^ (i.val + i.val)) * strideProd (i.val + i.val + 1) 7 := by
    decide +kernel
  exact check ⟨d, by omega⟩ (by change d ≠ 0; omega)

end FreiEstimate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R41.H1 := by
  intro n hn hn3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  let f := fun p : ℕ => p ^ n.factorization p
  let P := n.primeFactors.erase 2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hd2 := two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hn0⟩
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp hp
  have hprod := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn0
  have h3prod : ¬ 3 ∣ 2 * n := fun h =>
    hn3 ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have hsucc (p : ℕ) (hp : p ∈ n.primeFactors) : ¬ 3 ∣ 1 + f p := by
    intro h
    apply h3prod
    rw [← hprod]
    exact h.trans (Finset.dvd_prod_of_mem (fun r => 1 + f r) hp)
  have hmod (p : ℕ) (hp : p ∈ n.primeFactors) : f p % 3 = 1 := by
    have hpow : f p ∣ n :=
      ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn0).mpr le_rfl
    have hzero : ¬ 3 ∣ f p := fun h => hn3 (h.trans hpow)
    have hneg := hsucc p hp
    omega
  have he : Even a := by
    apply Nat.even_iff.mpr
    by_contra h
    have hd := three_dvd_two_pow_add_one (by omega : a % 2 = 1)
    exact hsucc 2 h2 (by simpa only [add_comm] using hd)
  refine ⟨he, ?_, fun p hp _ => hmod p hp⟩
  change 50 ≤ a
  by_contra hlt
  have ha : 0 < a := Nat.pos_of_ne_zero (hexp 2 h2)
  have hsmall := FreiEstimate.small a ha (by omega) he
  have hodd (p : ℕ) (hp : p ∈ P) : Odd (f p) :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
      (Finset.ne_of_mem_erase hp)).pow
  have hd : 2 ^ P.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset P n.primeFactors
      (fun p => 1 + f p) (Finset.erase_subset 2 _))
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      even_iff_two_dvd.mp (by simpa only [add_comm] using (hodd p hp).add_one)
  have hc := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (by decide : 2 ≠ 0) hn0)).mp hd
  have hcard : P.card ≤ a + 1 := by
    simpa [Nat.factorization_mul (by decide : 2 ≠ 0) hn0, Nat.prime_two.factorization_self,
      a, add_comm] using hc
  have hinj : Set.InjOn f P := by
    intro p hp r hr eq
    have hp' := Finset.mem_of_mem_erase hp
    have hr' := Finset.mem_of_mem_erase hr
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hr')
      (hexp p hp') (hexp r hr') eq).1
  have hb := FreiEstimate.bound (a + 1) 7 (P.image f) (Finset.card_image_le.trans hcard) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp' := Finset.mem_of_mem_erase hp
    have hodd' := Nat.odd_iff.mp (hodd p hp)
    have hmod' := hmod p hp'
    have hlarge : 1 < f p := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp').one_lt (hexp p hp')
    constructor <;> omega)
  rw [Finset.prod_image hinj, Finset.prod_image hinj] at hb
  rw [← Finset.mul_prod_erase _ _ h2] at hprod hself
  change (1 + 2 ^ a) * (∏ p ∈ P, (1 + f p)) = 2 * n at hprod
  change 2 ^ a * (∏ p ∈ P, f p) = n at hself
  let t := ∏ p ∈ P, f p
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hn0 (hself.symm.trans (show 2 ^ a * t = 0 by rw [hz, mul_zero]))
  have hbalance : (1 + 2 ^ a) * (∏ p ∈ P, (1 + f p)) = (2 * 2 ^ a) * t := by
    rw [hprod, ← hself, mul_assoc]
  apply lt_irrefl ((2 * 2 ^ a) * t * FreiEstimate.strideProd (a + 1) 7)
  calc
    _ = (1 + 2 ^ a) * ((∏ p ∈ P, (1 + f p)) * FreiEstimate.strideProd (a + 1) 7) := by
      rw [← hbalance, mul_assoc]
    _ ≤ (1 + 2 ^ a) * (t * FreiEstimate.strideProd (a + 1) 8) := Nat.mul_le_mul_left _ hb
    _ = ((1 + 2 ^ a) * FreiEstimate.strideProd (a + 1) 8) * t := by ac_rfl
    _ < ((2 * 2 ^ a) * FreiEstimate.strideProd (a + 1) 7) * t :=
      Nat.mul_lt_mul_of_pos_right hsmall ht
    _ = _ := by ac_rfl
