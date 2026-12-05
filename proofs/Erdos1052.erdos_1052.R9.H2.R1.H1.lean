import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R1
import Mathlib

open Finset

private noncomputable def F9 (c : ℕ) : ℝ := ∏ i ∈ range c, (1 + 1 / (6 * (i : ℝ) + 7))

private lemma prod_le_F9 (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℝ)) ≤ F9 S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [F9]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, 7 ≤ p ∧ p % 6 = 1 := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨ha7, ha6⟩ := hS a (mem_insert_self a s)
    have hcard : s.card ≤ (a - 7) / 6 := by
      simpa using card_le_card_of_injOn (fun p => (p - 7) / 6) (t := range ((a - 7) / 6))
        (fun p hp => by obtain ⟨_, _⟩ := hs p hp; have := hlt p hp; simp; omega)
        (fun p hp q hq h => by obtain ⟨_, _⟩ := hs p hp; obtain ⟨_, _⟩ := hs q hq; dsimp at h; omega)
    rw [prod_insert ha, card_insert_of_notMem ha, F9, prod_range_succ, mul_comm]
    refine mul_le_mul (ih hs) ?_ (by positivity) (by positivity)
    gcongr
    exact_mod_cast (by omega : 6 * s.card + 7 ≤ a)

private lemma F9_mono : Monotone F9 := monotone_nat_of_le_succ fun c => by
  rw [F9, F9, prod_range_succ]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
    (by linarith [show (0 : ℝ) ≤ 1 / (6 * (c : ℝ) + 7) by positivity])

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R1.H1 := fun n hn _ h6 hev hq => by
  by_contra hlt
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R9.prod_one_add_inv_eq_two hn
  rw [← mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hprod
  set a := padicValNat 2 n
  have hinj : Set.InjOn (fun q => q ^ n.factorization q) (n.primeFactors.erase 2 : Set ℕ) := fun q hq' q' hq'' h => by
    have h1 := mem_of_mem_erase hq'; have h2 := mem_of_mem_erase hq''
    have hp := Nat.prime_of_mem_primeFactors h1; have hp' := Nat.prime_of_mem_primeFactors h2
    have he := (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h1)).ne'
    exact (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow (by dsimp at h; rw [← h]; exact dvd_pow_self q he))
  have hcard : ((n.primeFactors.erase 2).image (fun q => q ^ n.factorization q)).card ≤ a + 1 := by
    rw [card_image_of_injOn hinj, card_erase_of_mem h2mem]
    have := OMA.R_Erdos1052_erdos_1052_R9.card_primeFactors_le hn; omega
  have hbound : ∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℝ)⁻¹) ≤ F9 (a + 1) := by
    simpa only [prod_image hinj, one_div] using
      (prod_le_F9 _ fun m hm => by obtain ⟨q, hq', rfl⟩ := mem_image.mp hm; exact hq q hq').trans (F9_mono hcard)
  have key : 2 ≤ (1 + ((2 ^ a : ℕ) : ℝ)⁻¹) * F9 (a + 1) := by
    rw [← hprod]; exact mul_le_mul_of_nonneg_left hbound (by positivity)
  obtain ⟨k, hk⟩ := hev
  rcases (show a = 6 ∨ a = 8 ∨ 10 ≤ a by omega) with h | h | h
  · rw [h] at key; norm_num [F9, prod_range_succ] at key
  · rw [h] at key; norm_num [F9, prod_range_succ] at key
  · have h49 : F9 (a + 1) ≤ F9 49 := F9_mono (by omega)
    have hF49 : F9 49 < 19925 / 10000 := by norm_num [F9, prod_range_succ]
    have h1024 : ((2 ^ a : ℕ) : ℝ)⁻¹ ≤ 1 / 1024 := by
      have h2 : (2 ^ 10 : ℕ) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h2)
    have hFpos : 0 ≤ F9 (a + 1) := by unfold F9; positivity
    nlinarith
