import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R1

/-!
Derives infinitude of 3-term arithmetic progressions of consecutive primes from the existence
of arbitrarily large starting primes `p > 3` and steps `6 * k` (`k > 0`) whose consecutive prime
triples `{p, p + 6 * k, p + 12 * k}` have unbounded `sInf`.
-/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R1

private lemma count_prime_eq_add_one {x y : ℕ} (hx : Nat.Prime x) (hxy : x < y)
    (hgap : ∀ m : ℕ, x < m → m < y → ¬ Nat.Prime m) :
    Nat.count Nat.Prime y = Nat.count Nat.Prime x + 1 := by
  have hstep : ∀ t : ℕ, x + 1 ≤ t → t ≤ y →
      Nat.count Nat.Prime t = Nat.count Nat.Prime (x + 1) := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ n ih =>
      by_cases hxn : n = x
      · subst hxn; rfl
      · rw [Nat.count_succ, if_neg (hgap n (by omega) (by omega)), add_zero]
        exact ih (by omega) (by omega)
  rw [hstep y (by omega) le_rfl, Nat.count_succ, if_pos hx]

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R1

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_three_R1.H1 := by
  intro h2 hfin
  obtain ⟨M, hM⟩ := (hfin.image (sInf : Set ℕ → ℕ)).bddAbove
  obtain ⟨p, k, hpM, _hp3, hk0, hp0, hp1, hp2, hgap1, hgap2⟩ := h2 (M + 1)
  set d : ℕ := 6 * k with hd_def
  have hd : 0 < d := by omega
  have h12 : p + 12 * k = p + 2 * d := by omega
  rw [h12] at hp2 hgap2
  set a : ℕ := Nat.count Nat.Prime p with ha_def
  have hc1 : Nat.count Nat.Prime (p + d) = a + 1 :=
    OMA.R_Erdos141_erdos_141_variants_infinite_three_R1.count_prime_eq_add_one
      hp0 (by omega) hgap1
  have hc2 : Nat.count Nat.Prime (p + 2 * d) = a + 2 := by
    rw [OMA.R_Erdos141_erdos_141_variants_infinite_three_R1.count_prime_eq_add_one
      hp1 (by omega) hgap2, hc1]
  have hnth : ∀ i < 3, Nat.nth Nat.Prime (a + i) = p + i * d := by
    intro i hi
    interval_cases i
    · simpa [ha_def] using Nat.nth_count hp0
    · simpa [hc1] using Nat.nth_count hp1
    · simpa [hc2] using Nat.nth_count hp2
  let f : Fin 3 → ℕ := fun i => p + i.val * d
  have hfinj : Function.Injective f := by
    intro i j hij
    have hmul : i.val * d = j.val * d := by
      dsimp only [f] at hij
      omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
  let s : Set ℕ := {x | ∃ i : ℕ, i < 3 ∧ p + i * d = x}
  have hs_range : s = Set.range f := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Set.mem_range, f]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  have hcard : ENat.card s = 3 := by
    rw [hs_range, ENat.card_congr (Equiv.ofInjective f hfinj).symm]
    simp
  have hs_mem : s ∈ Erdos141.consecutivePrimeArithmeticProgressions 3 := by
    refine ⟨⟨p, d, hcard, ?_⟩, ⟨a, hcard, ?_⟩⟩
    · ext x
      simp only [s, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
    · ext x
      simp only [s, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, hnth i hi⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' : i < 3 := by exact_mod_cast hi
        exact ⟨i, hi', (hnth i hi').symm⟩
  have hp_in_s : p ∈ s := ⟨0, by omega, by simp⟩
  have hsInf : sInf s = p := by
    refine le_antisymm (Nat.sInf_le hp_in_s) (le_csInf ⟨p, hp_in_s⟩ ?_)
    rintro x ⟨i, -, rfl⟩
    omega
  have hp_le_M : p ≤ M := hsInf ▸ hM ⟨s, hs_mem, rfl⟩
  omega
