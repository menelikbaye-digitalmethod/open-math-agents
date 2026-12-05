import OMAReductions.R_Erdos141_erdos_141_variants_infinite_general_case_R1

/-!
For every `k ≥ 3`, proves positivity of the `k`-primorial step `m * ∏_{q ≤ k prime} q`, identifies
all `k` terms `p + i * d` with consecutive primes `(Nat.count Nat.Prime p + i).nth Nat.Prime`,
and derives infinitude of `Erdos141.consecutivePrimeArithmeticProgressions k` via unbounded `sInf`.
-/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1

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

end OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1.H1 := by
  intro h2 k hk hfin
  obtain ⟨M, hM⟩ := (hfin.image (sInf : Set ℕ → ℕ)).bddAbove
  obtain ⟨p, m, hpM, _hpk, hm0, hprime, hgap⟩ := h2 k hk (M + 1)
  set P : ℕ := ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q with hP_def
  have hP_pos : 0 < P :=
    Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  set d : ℕ := m * P with hd_def
  have hd : 0 < d := Nat.mul_pos hm0 hP_pos
  set a : ℕ := Nat.count Nat.Prime p with ha_def
  have hcount : ∀ i < k, Nat.count Nat.Prime (p + i * d) = a + i := by
    intro i hi
    induction i with
    | zero => simp [ha_def]
    | succ j ih =>
      have h1 : Nat.Prime (p + j * d) := hprime j (by omega)
      have hlt : p + j * d < p + (j + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hgapj : ∀ r : ℕ, p + j * d < r → r < p + (j + 1) * d → ¬ Nat.Prime r :=
        hgap j (by omega)
      rw [OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1.count_prime_eq_add_one
        h1 hlt hgapj, ih (by omega)]
      omega
  have hnth : ∀ i < k, Nat.nth Nat.Prime (a + i) = p + i * d := by
    intro i hi
    rw [← hcount i hi]
    exact Nat.nth_count (hprime i hi)
  let f : Fin k → ℕ := fun i => p + i.val * d
  have hfinj : Function.Injective f := by
    intro i j hij
    have hmul : i.val * d = j.val * d := by
      dsimp only [f] at hij
      omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
  let s : Set ℕ := {x | ∃ i : ℕ, i < k ∧ p + i * d = x}
  have hs_range : s = Set.range f := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Set.mem_range, f]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  have hcard : ENat.card s = k := by
    rw [hs_range, ENat.card_congr (Equiv.ofInjective f hfinj).symm]
    simp
  have hs_mem : s ∈ Erdos141.consecutivePrimeArithmeticProgressions k := by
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
        have hi' : i < k := by exact_mod_cast hi
        exact ⟨i, hi', (hnth i hi').symm⟩
  have hp_in_s : p ∈ s := ⟨0, by omega, by simp⟩
  have hsInf : sInf s = p := by
    refine le_antisymm (Nat.sInf_le hp_in_s) (le_csInf ⟨p, hp_in_s⟩ ?_)
    rintro x ⟨i, -, rfl⟩
    omega
  have hp_le_M : p ≤ M := hsInf ▸ hM ⟨s, hs_mem, rfl⟩
  omega
