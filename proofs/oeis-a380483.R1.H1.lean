import OMAReductions.R_oeis_a380483_R1

namespace A380483H1
open OMA.S_oeis_a380483

lemma pf_iff {j m : ℕ} (hj : j ≠ 0) (hm : m ≠ 0) :
    j.primeFactors ⊆ m.primeFactors ↔ j ∣ m ^ j := by
  constructor
  · intro h
    rw [← Nat.factorization_le_iff_dvd hj (pow_ne_zero _ hm)]
    intro q
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ j.primeFactors
    · have h1 : 1 ≤ m.factorization q := by
        have := h hq
        rw [Nat.mem_primeFactors] at this
        exact Nat.Prime.factorization_pos_of_dvd this.1 hm this.2.1
      have h2 : j.factorization q ≤ j := (Nat.factorization_lt q hj).le
      nlinarith
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
      rw [hq]
      exact Nat.zero_le _
  · intro h
    calc j.primeFactors ⊆ (m ^ j).primeFactors := Nat.primeFactors_mono h (pow_ne_zero _ hm)
      _ = m.primeFactors := Nat.primeFactors_pow _ hj

lemma A_eq (m : ℕ) (hm : m ≠ 0) :
    A010846 m = ((Finset.Icc 1 m).filter (fun j => j ∣ m ^ j)).card := by
  unfold A010846
  congr 1
  apply Finset.filter_congr
  intro j hj
  simp only [Finset.mem_Icc] at hj
  exact pf_iff (by omega) hm

lemma small : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
    ((Finset.Icc 1 (6 * p)).filter (fun j => j ∣ (6 * p) ^ j)).card ≠ 30 := by
  decide +kernel

def S26 : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96,
  108, 128, 144, 162, 192, 216}

lemma S26_card : S26.card = 26 := by decide

lemma S26_prop : ∀ s ∈ S26, 1 ≤ s ∧ s ≤ 216 ∧ s ∣ 6 ^ 8 ∧ s ∣ 6 ^ s := by decide

lemma large (p : ℕ) (hp : p.Prime) (h37 : 37 ≤ p) :
    ((Finset.Icc 1 (6 * p)).filter (fun j => j ∣ (6 * p) ^ j)).card ≠ 30 := by
  set T : Finset ℕ := ({1, 2, 3, 4, 6} : Finset ℕ).image (fun c => p * c) with hT
  have hTc : T.card = 5 := by
    rw [hT, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)]
    rfl
  have hdisj : Disjoint S26 T := by
    rw [Finset.disjoint_left]
    intro s hs hsT
    rw [hT, Finset.mem_image] at hsT
    obtain ⟨c, -, rfl⟩ := hsT
    have h1 := (S26_prop _ hs).2.2.1
    have h2 : p ∣ 6 ^ 8 := dvd_trans (dvd_mul_right p c) h1
    have h3 : p ∣ 6 := hp.dvd_of_dvd_pow h2
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have hsub : S26 ∪ T ⊆ (Finset.Icc 1 (6 * p)).filter (fun j => j ∣ (6 * p) ^ j) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases hx with hx | hx
    · obtain ⟨h1, h2, -, h4⟩ := S26_prop x hx
      refine ⟨⟨h1, by omega⟩, ?_⟩
      exact dvd_trans h4 (pow_dvd_pow_of_dvd (dvd_mul_right 6 p) x)
    · rw [hT, Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hc' : c ∣ 36 ∧ 1 ≤ c ∧ c ≤ 6 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hp1 := hp.one_lt
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      have hd : p * c ∣ (6 * p) ^ 2 := by
        have : (6 * p) ^ 2 = p * (36 * p) := by ring
        rw [this]; exact Nat.mul_dvd_mul_left p (dvd_mul_of_dvd_left hc'.1 p)
      exact dvd_trans hd (pow_dvd_pow _ (by nlinarith))
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, S26_card, hTc] at this
  omega

theorem core (p : ℕ) (hp : p.Prime) : A010846 (6 * p) ≠ 30 := by
  rw [A_eq _ (by have := hp.pos; omega)]
  by_cases h : p ≤ 31
  · apply small
    interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  · apply large p hp
    by_contra hlt
    interval_cases p <;> norm_num at hp

end A380483H1

theorem OMA.solution : OMA.R_oeis_a380483_R1.H1 := by
  unfold OMA.R_oeis_a380483_R1.H1 OMA.S_oeis_a380483.a
  rw [dif_neg]
  rintro ⟨k, -, hk30⟩
  exact A380483H1.core _ (Nat.prime_nth_prime _) hk30
