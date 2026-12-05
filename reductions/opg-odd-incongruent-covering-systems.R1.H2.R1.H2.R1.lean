import OMAReductions.R_opg_odd_incongruent_covering_systems_R1_H2_R1
import Mathlib

/-! Split the remaining case of `opg-odd-incongruent-covering-systems.R1.H2.R1` by squarefreeness
and record the unconditional lower bound `4 ≤ k` from the covering reciprocal-sum inequality. -/
namespace OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1

private lemma covers_sum_inv_ge_one {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hcov : OMA.S_opg_odd_incongruent_covering_systems.Covers a n) :
    (1 : ℚ) ≤ ∑ i : Fin k, (1 : ℚ) / (n i) := by
  let M : ℕ := ∏ i : Fin k, n i
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => hn i
  have hcov_range : Finset.range M ⊆
      Finset.univ.biUnion fun i =>
        (Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)] := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov (x : ℤ)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hcard_le : M ≤ ∑ i : Fin k,
      ((Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card := by
    calc M = (Finset.range M).card := (Finset.card_range M).symm
      _ ≤ (Finset.univ.biUnion fun i =>
            (Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card :=
          Finset.card_le_card hcov_range
      _ ≤ ∑ i : Fin k,
            ((Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card :=
          Finset.card_biUnion_le
  have hfilter_card : ∀ i : Fin k,
      ((Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card = M / n i := by
    intro i
    have hni : 0 < n i := hn i
    have hdvd : n i ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hM_eq : M = M / n i * n i := (Nat.div_mul_cancel hdvd).symm
    let s : ℕ := (a i % (n i : ℤ)).toNat
    have hs_coe : (s : ℤ) = a i % (n i : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hni.ne'))
    have hs_lt : s < n i := by
      have h := Int.emod_lt_of_pos (a i) (by omega : (0 : ℤ) < (n i : ℤ))
      omega
    have hset : (Finset.range M).filter (fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]) =
        (Finset.range (M / n i)).image (fun r => r * n i + s) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      simp only [Int.ModEq, Finset.mem_range]
      constructor
      · rintro ⟨hx, hmod⟩
        have hx_coe : (x : ℤ) % (n i : ℤ) = ((x % n i : ℕ) : ℤ) := (Int.natCast_emod x (n i)).symm
        have hxmod : x % n i = s := by omega
        refine ⟨x / n i, ?_, ?_⟩
        · rw [hM_eq] at hx
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
        · have hdiv := Nat.div_add_mod x (n i)
          rw [Nat.mul_comm] at hdiv
          omega
      · rintro ⟨r, hr, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hM_eq]
          nlinarith
        · have hmod : (r * n i + s) % n i = s := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs_lt]
          rw [← Int.natCast_emod, hmod, hs_coe]
    rw [hset, Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have : r₁ * n i = r₂ * n i := by omega
      exact Nat.eq_of_mul_eq_mul_right hni this), Finset.card_range]
  have hsum_nat : M ≤ ∑ i : Fin k, M / n i := by
    simpa [hfilter_card] using hcard_le
  have hM_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
  have hsum_q : (M : ℚ) ≤ ∑ i : Fin k, (M : ℚ) / (n i : ℚ) := by
    have h1 : (M : ℚ) ≤ ∑ i : Fin k, ((M / n i : ℕ) : ℚ) := by
      exact_mod_cast hsum_nat
    refine h1.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : n i ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (hn i).ne')]
  have hmul : (M : ℚ) * 1 ≤ (M : ℚ) * ∑ i : Fin k, (1 : ℚ) / (n i : ℚ) := by
    rw [mul_one, Finset.mul_sum]
    refine hsum_q.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  exact le_of_mul_le_mul_left hmul hM_q

private lemma covering_card_ge_four {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hodd : ∀ i, Odd (n i) ∧ 1 < n i) (hinj : Function.Injective n)
    (hcov : OMA.S_opg_odd_incongruent_covering_systems.Covers a n) :
    4 ≤ k := by
  by_contra hk
  have hk3 : k ≤ 3 := by omega
  have hn_pos : ∀ i, 0 < n i := fun i => by linarith [(hodd i).2]
  have hsum1 : (1 : ℚ) ≤ ∑ i : Fin k, (1 : ℚ) / (n i) :=
    covers_sum_inv_ge_one a n hn_pos hcov
  let S : Finset ℕ := Finset.univ.image n
  have hScard : S.card ≤ 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact hk3
  have hS_sum : ∑ i : Fin k, (1 : ℚ) / (n i) = ∑ m ∈ S, (1 : ℚ) / m := by
    symm
    exact Finset.sum_image fun i _ j _ hij => hinj hij
  have hS_odd : ∀ m ∈ S, Odd m ∧ 1 < m := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact hodd i
  rw [hS_sum] at hsum1
  have hlt : ∑ m ∈ S, (1 : ℚ) / m < 1 := by
    by_cases h3 : 3 ∈ S
    · have hS3 : S = insert 3 (S.erase 3) := (Finset.insert_erase h3).symm
      by_cases h5 : 5 ∈ S
      · have h5' : 5 ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by omega, h5⟩
        have hS35 : S = insert 3 (insert 5 ((S.erase 3).erase 5)) := by
          nth_rw 1 [hS3, ← Finset.insert_erase h5']
        have hcard_rest : ((S.erase 3).erase 5).card ≤ 1 := by
          have := Finset.card_erase_of_mem h3
          have := Finset.card_erase_of_mem h5'
          omega
        have hbound_rest : ∑ m ∈ (S.erase 3).erase 5, (1 : ℚ) / m ≤ 1 / 7 := by
          calc ∑ m ∈ (S.erase 3).erase 5, (1 : ℚ) / m
              ≤ ∑ _m ∈ (S.erase 3).erase 5, (1 : ℚ) / 7 := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hmS : m ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
                have hm3 : m ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
                have hm5 : m ≠ 5 := (Finset.mem_erase.mp hm).1
                obtain ⟨⟨r, rfl⟩, hm1⟩ := hS_odd m hmS
                have h7 : (7 : ℚ) ≤ ((2 * r + 1 : ℕ) : ℚ) := by
                  exact_mod_cast (by omega : 7 ≤ 2 * r + 1)
                exact one_div_le_one_div_of_le (by norm_num) h7
            _ = (((S.erase 3).erase 5).card : ℚ) * (1 / 7) := by simp
            _ ≤ 1 * (1 / 7) := by gcongr; exact_mod_cast hcard_rest
            _ = 1 / 7 := one_mul _
        rw [hS35, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        norm_num at *
        linarith
      · have hcard_rest : (S.erase 3).card ≤ 2 := by
          have := Finset.card_erase_of_mem h3
          omega
        have hbound_rest : ∑ m ∈ S.erase 3, (1 : ℚ) / m ≤ 2 * (1 / 7) := by
          calc ∑ m ∈ S.erase 3, (1 : ℚ) / m
              ≤ ∑ _m ∈ S.erase 3, (1 : ℚ) / 7 := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hmS : m ∈ S := Finset.mem_of_mem_erase hm
                have hm3 : m ≠ 3 := (Finset.mem_erase.mp hm).1
                have hm5 : m ≠ 5 := fun h => h5 (h ▸ hmS)
                obtain ⟨⟨r, rfl⟩, hm1⟩ := hS_odd m hmS
                have h7 : (7 : ℚ) ≤ ((2 * r + 1 : ℕ) : ℚ) := by
                  exact_mod_cast (by omega : 7 ≤ 2 * r + 1)
                exact one_div_le_one_div_of_le (by norm_num) h7
            _ = ((S.erase 3).card : ℚ) * (1 / 7) := by simp
            _ ≤ 2 * (1 / 7) := by gcongr; exact_mod_cast hcard_rest
        rw [hS3, Finset.sum_insert (by simp)]
        norm_num at *
        linarith
    · calc ∑ m ∈ S, (1 : ℚ) / m
          ≤ ∑ _m ∈ S, (1 : ℚ) / 5 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm3 : m ≠ 3 := fun h => h3 (h ▸ hm)
            obtain ⟨⟨r, rfl⟩, hm1⟩ := hS_odd m hm
            have h5 : (5 : ℚ) ≤ ((2 * r + 1 : ℕ) : ℚ) := by
              exact_mod_cast (by omega : 5 ≤ 2 * r + 1)
            exact one_div_le_one_div_of_le (by norm_num) h5
        _ = (S.card : ℚ) * (1 / 5) := by simp
        _ ≤ 3 * (1 / 5) := by gcongr; exact_mod_cast hScard
        _ < 1 := by norm_num
  linarith

/-- Non-squarefree case: at least one modulus is not squarefree, at least five primes appear
globally, and there are at least four moduli. -/
def H1 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
    4 ≤ k ∧
    (∀ i, Odd (n i) ∧ 1 < n i) ∧ Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n ∧
    (∃ i, ¬ Squarefree (n i)) ∧
    5 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card

/-- Squarefree large-support case: all moduli are squarefree, at least eleven primes appear
globally, and there are at least four moduli. -/
def H2 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
    4 ≤ k ∧
    (∀ i, Odd (n i) ∧ 1 < n i ∧ Squarefree (n i)) ∧ Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n ∧
    11 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card

theorem main : H1 → H2 → OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1.H2 := by
  intro h1 h2 ⟨k, a, n, hodd, hinj, hcov, hdisj, h5⟩
  have hk4 : 4 ≤ k := covering_card_ge_four a n hodd hinj hcov
  by_cases hsq : ∀ i, Squarefree (n i)
  · rcases hdisj with ⟨i, hi⟩ | h11
    · exact hi (hsq i)
    · exact h2 ⟨k, a, n, hk4, fun i => ⟨(hodd i).1, (hodd i).2, hsq i⟩, hinj, hcov, h11⟩
  · push Not at hsq
    exact h1 ⟨k, a, n, hk4, hodd, hinj, hcov, hsq, h5⟩

end OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1
