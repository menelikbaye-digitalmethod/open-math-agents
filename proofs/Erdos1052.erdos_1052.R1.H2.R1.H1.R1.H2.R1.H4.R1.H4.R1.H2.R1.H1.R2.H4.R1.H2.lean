import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1

/-!
Since both 3 and 7 divide 41 + 1, uniqueness forces every simple prime
supplying either factor to be 41. This gives the path weights
(4/3)(42/40) = 7/5 and (8/7)(42/40) = 6/5, respectively.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R1
-- Credit: @asieke
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →     n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →     41 ∣ n → 7 ∣ n → padicValNat 2 n ≤ A

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen mersenne_bound one_add_le_B prime_dvd_prime_pow
   two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kk_le table_close)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2 (zleaves_17)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 7 / 5 else if p = 7 then 6 / 5 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private lemma weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight]
  simpa [weight, h3, h7] using one_add_le_B hp.two_le

private lemma bound_of_forty_one {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∈ P) (he : 2 ≤ e) (hm : 20 ≤ m) : False := by
  classical
  have hK := prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 17)
  obtain ⟨_, _, unique, _⟩ := facts hP hK E
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen hP hK (by positivity) E weight
    (fun p hp => weight_bounds (hP p hp).1) (by
      intro p hp c _ hd _ hw
      have hc : c = 3 ∨ c = 7 := by
        by_contra! h
        exact hw (by simp [weight, h.1, h.2])
      rcases hc with rfl | rfl
      · obtain rfl := unique 3 (by decide) (by decide) (by decide) p hp 41 h41 hd (by decide)
        norm_num [weight]
      · obtain rfl := unique 7 (by decide) (by decide) (by decide) p hp 41 h41 hd (by decide)
        norm_num [weight])
  have hpos (p) (hp : p ∈ L) : 0 < weight p :=
    lt_of_lt_of_le (by positivity) (weight_bounds (hP p (hLP hp)).1).1
  have hleaf17 (p) (hp : p ∈ L) (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2)
      (hd : c ∣ p + 1) : c = 17 := mem_singleton.mp (hleaf p hp c hc hc2 hd)
  let M := L.filter (fun p => ¬ 17 ∣ p + 1)
  let Z := L.filter (fun p => 17 ∣ p + 1)
  have hM := mersenne_bound weight M
    (fun p hp => (hP p (hLP (mem_filter.mp hp).1)).1)
    (fun p hp => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
      (mem_filter.mp hp).2 (hleaf17 p (mem_filter.mp hp).1 c hc hc2 hd ▸ hd)))
    (fun p hp => ⟨hpos p (mem_filter.mp hp).1,
      (weight_bounds (hP p (hLP (mem_filter.mp hp).1)).1).2⟩) (by norm_num [weight])
  have hZ := (Finset.prod_le_prod (s := Z)
    (fun p hp => (hpos p (mem_filter.mp hp).1).le)
    (fun p hp => (weight_bounds (hP p (hLP (mem_filter.mp hp).1)).1).2)).trans
    (zleaves_17 (fun p hp => hP p (hLP hp)) hleaf17)
  have hZ0 : 0 ≤ ∏ p ∈ Z, weight p :=
    Finset.prod_nonneg fun p hp => (hpos p (mem_filter.mp hp).1).le
  have hsplit : (∏ p ∈ L, weight p) = (∏ p ∈ M, weight p) * ∏ p ∈ Z, weight p := by
    rw [mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not L (fun p => 17 ∣ p + 1) weight).symm
  rw [hsplit] at hmain
  have hcap := hmain.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hM hZ hZ0 (by norm_num [weight])) (by positivity))
  exact table_close hm hcap (by positivity) (kk_le (by decide) (le_refl 17) he)
    (by norm_num [weight]) (by norm_num) (le_refl _) (by norm_num [weight])

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1.H2 := by
  classical
  refine ⟨19, ?_⟩
  intro n hn hrep _ _ h41 _
  by_contra! hlarge
  have hz : Nat.Prime 17 := by decide
  obtain ⟨h17, hs⟩ := simple_of_unique_repeated hn.2.ne' hrep
  have h17mem := Nat.mem_primeFactors.mpr ⟨hz, h17, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  apply bound_of_forty_one hP E _ ((hz.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((hrep 17).mpr rfl).2.2) (by omega)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h41, hn.2.ne'⟩⟩, by decide⟩

