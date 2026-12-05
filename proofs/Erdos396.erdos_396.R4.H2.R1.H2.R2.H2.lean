import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R2
import Mathlib

-- The square-sieve count below follows the merged proof of Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R3.H2.

open Finset
open scoped Classical

namespace OMASqSieveR4

theorem step (T m : ℕ) (hm : 1 ≤ m) : T / (m+1)^2 + T / (m+1) ≤ T / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hb : T / (m+1) * (m+1) ≤ T := Nat.div_mul_le_self T (m+1)
  have ha : T / (m+1)^2 * (m+1) ≤ T / (m+1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ (m+1)
  generalize T / (m+1)^2 = a at *
  generalize T / (m+1) = b at *
  have e1 : a * (m+1) = a*m + a := by ring
  have e2 : b * (m+1) = b*m + b := by ring
  have e3 : (a + b) * m = a*m + b*m := by ring
  omega

theorem tele (T B : ℕ) (hB : 1 ≤ B) :
    ∀ M, B ≤ M → (∑ m ∈ Ioc B M, T / m^2) + T / M ≤ T / B := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hBM ih =>
    rw [Finset.sum_Ioc_succ_top hBM]
    have := step T M (le_trans hB hBM)
    omega

theorem key (A p i u d : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p^2) A) (hA : i + 1 ≤ A)
    (hu : p^2 ∣ A*(u+1)-1-i) (hv : p^2 ∣ A*(u+d+1)-1-i) (h : u/p^2 = (u+d)/p^2) : d = 0 := by
  have hq : 0 < p^2 := pow_pos hp.pos 2
  have e1 : A*(u+d+1) = A*(u+1) + A*d := by ring
  have h1 : A ≤ A*(u+1) := Nat.le_mul_of_pos_right A (by omega)
  have e : A*(u+d+1)-1-i - (A*(u+1)-1-i) = A*d := by omega
  have hd : p^2 ∣ A*d := e ▸ Nat.dvd_sub hv hu
  have hd2 : p^2 ∣ d := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨e', rfl⟩ := hd2
  rw [Nat.add_mul_div_left _ _ hq] at h
  have : e' = 0 := by omega
  simp [this]

theorem card_res (T A p i : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p^2) A) (hA : i + 1 ≤ A) :
    ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card ≤ T / p^2 + 1 := by
  have hq : 0 < p^2 := pow_pos hp.pos 2
  calc ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card
      ≤ (range (T / p^2 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun u => u / p^2)
        · intro u hu
          simp only [coe_filter, Set.mem_setOf_eq, mem_range, coe_range, Set.mem_Iio] at hu ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hu.1.le)
        · intro u hu v hv huv
          simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hu hv
          simp only at huv
          rcases le_total u v with huv' | huv'
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := key A p i u d hp hcop hA hu.2 (by simpa [Nat.add_assoc] using hv.2) huv
            simp [this]
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := key A p i v d hp hcop hA hv.2 (by simpa [Nat.add_assoc] using hu.2) huv.symm
            simp [this]
    _ = T / p^2 + 1 := card_range _

theorem count (k B A T : ℕ) (hBA : B ≤ A) (hBk : k + 2 ≤ B)
    (hcop : ∀ p, p.Prime → B < p → Nat.Coprime p A) :
    ((range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (A*(t+1)-1)-i)).card
      ≤ (k+1) * (T / B + Nat.sqrt (A*T) + 1) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (A*T) := ⟨_, rfl⟩
  rw [← hs]
  have hsub : (range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (A*(t+1)-1)-i) ⊆
      (range (k+1)).biUnion (fun i => ((Ioc B s).filter Nat.Prime).biUnion
        (fun p => (range T).filter (fun u => p^2 ∣ A*(u+1)-1-i))) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu
    obtain ⟨huT, p, hp, hBp, i, hik, hdvd⟩ := hu
    simp only [mem_biUnion, mem_filter, mem_range, mem_Ioc]
    refine ⟨i, by omega, p, ⟨⟨hBp, ?_⟩, hp⟩, huT, hdvd⟩
    have h1 : A ≤ A*(u+1) := Nat.le_mul_of_pos_right A (by omega)
    have hm : 1 ≤ A*(u+1)-1-i := by omega
    have hle : p^2 ≤ A*(u+1)-1-i := Nat.le_of_dvd (by omega) hdvd
    have hle2 : A*(u+1) ≤ A*T := Nat.mul_le_mul_left _ huT
    have hsq : p^2 = p*p := sq p
    rw [hs, Nat.le_sqrt]
    omega
  have hsum : ∑ p ∈ Ioc B s, (T / p^2) + (s - B) ≤ T / B + s := by
    by_cases hBs : B ≤ s
    · have h1 := tele T B (by omega) s hBs
      have h2 : s - B ≤ s := Nat.sub_le s B
      generalize (∑ p ∈ Ioc B s, (T / p^2)) = X at *
      generalize s - B = Y at *
      generalize T / s = Z at *
      generalize T / B = W at *
      omega
    · rw [Finset.Ioc_eq_empty_of_le (by omega)]
      simp only [sum_empty]
      have h3 : s - B = 0 := by omega
      rw [h3]
      exact Nat.zero_le _
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ (Ioc B s).filter Nat.Prime,
          ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card :=
        card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
    _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ Ioc B s, (T / p^2 + 1) := by
        apply sum_le_sum
        intro i hi
        rw [mem_range] at hi
        refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
        intro p hp
        rw [mem_filter, mem_Ioc] at hp
        exact card_res T A p i hp.2 (Nat.Coprime.pow_left 2 (hcop p hp.2 hp.1.1)) (by omega)
    _ = (k+1) * (∑ p ∈ Ioc B s, (T / p^2) + (s - B)) := by
        rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, Nat.card_Ioc,
          smul_eq_mul, mul_one]
    _ ≤ (k+1) * (T / B + s) := Nat.mul_le_mul_left _ hsum
    _ ≤ (k+1) * (T / B + s + 1) := Nat.mul_le_mul_left _ (by omega)

theorem bound (B D X s : ℕ) (hD : 1 ≤ D) (hs : s * s ≤ D * X) (hX : 4 * (B ^ 2 * D) + 1 ≤ X) :
    B * (s + 1) ≤ X := by
  have a1 : (s + 1) ^ 2 ≤ 3 * (s * s) + 1 := by nlinarith [Nat.le_mul_self s]
  have a2 : (B * (s + 1)) ^ 2 ≤ B ^ 2 * (3 * (D * X) + 1) := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (by omega)
  have a4 : B ^ 2 ≤ B ^ 2 * D * X := by
    calc B ^ 2 = B ^ 2 * 1 * 1 := by ring
      _ ≤ B ^ 2 * D * X := Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) (by omega)
  have a5 : 4 * (B ^ 2 * D) * X ≤ X * X := Nat.mul_le_mul_right X (by omega)
  have a3 : B ^ 2 * (3 * (D * X) + 1) ≤ X ^ 2 := by nlinarith
  by_contra h
  push_neg at h
  have := Nat.pow_lt_pow_left h (two_ne_zero)
  omega

end OMASqSieveR4

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R2.H2 := by
  classical
  intro k B hk hB D
  have hDdef : D = B.factorial ^ (k + 1) := rfl
  have hD : 1 ≤ D := Nat.pow_pos (Nat.factorial_pos B)
  have hBA : B ≤ D :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  have hcop : ∀ p, p.Prime → B < p → Nat.Coprime p D := by
    intro p hp hBp
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  refine ⟨4 * (B ^ 2 * D) + 1, fun X hX => ?_⟩
  have hc := OMASqSieveR4.count k B D X hBA (by omega) hcop
  refine ⟨((range X).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k,
    p ^ 2 ∣ (D * (t + 1) - 1) - i)).image (fun t => t + 1), ?_, ?_⟩
  · have h1 : B * (X / B) ≤ X := Nat.mul_div_le X B
    have h2 := OMASqSieveR4.bound B D X (Nat.sqrt (D * X)) hD (Nat.sqrt_le _) hX
    calc _ ≤ B * ((k + 1) * (X / B + Nat.sqrt (D * X) + 1)) :=
          Nat.mul_le_mul_left _ (card_image_le.trans hc)
      _ = (k + 1) * (B * (X / B) + B * (Nat.sqrt (D * X) + 1)) := by ring
      _ ≤ (k + 1) * (X + X) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (k + 1) * X := by ring
  · intro t ht i hi p hp hBp hd
    rw [mem_Icc] at ht
    refine mem_image.mpr ⟨t - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), p, hp, hBp, i, hi, ?_⟩, by omega⟩
    rw [Nat.sub_add_cancel ht.1, Nat.sub_sub, Nat.add_comm 1 i]
    exact hd
