import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1

-- Reduction Erdős 396 R11.H2.R1.H2.R1 of the strict upper-digit progression.
-- Credit: @parton69, Codex (GPT-6.2 Astra). Parent reduction by @zzzfu411.

/-!
The first two positive window indices have explicit witnesses on the stipulated
factorial-power progression. The remaining search uses the stripped cofactor,
with only its first digit tested above the cube-root threshold.
-/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R1

private theorem prod_nonzero (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) : ps.prod ≠ 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact mul_ne_zero (hp p (by simp)).ne_zero (ih fun q hq => hp q (by simp [hq]))

private theorem prod_factorization (ps : List ℕ) (hp : ∀ q ∈ ps, q.Prime) (p : ℕ) :
    ps.prod.factorization p = ps.count p := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    have hq : q.Prime := hp q (by simp)
    have hs : ∀ r ∈ ps, r.Prime := fun r hr => hp r (by simp [hr])
    rw [List.prod_cons, Nat.factorization_mul hq.ne_zero (prod_nonzero ps hs), Finsupp.add_apply,
      hq.factorization, ih hs]
    by_cases h : q = p
    · subst q
      simp [Nat.add_comm]
    · simp [h, Ne.symm h]

private theorem certificate {n m B : ℕ} (ps : List ℕ)
    (hprod : ps.prod = m) (hp : ∀ p ∈ ps, p.Prime)
    (htests : ∀ p ∈ ps, p ≤ Nat.sqrt (2 * n) ∧ (B < p → ps.count p ≤ ((Nat.digits p n).filter fun d => p / 2 < d).length)) :
    ∀ p : ℕ, p.Prime → p ∣ m →
      p ≤ Nat.sqrt (2 * n) ∧ (B < p → m.factorization p ≤ ((Nat.digits p n).filter fun d => p / 2 < d).length) := by
  intro p hprime hdvd
  have hm : m ≠ 0 := hprod ▸ prod_nonzero ps hp
  have hf : m.factorization p = ps.count p := hprod ▸ prod_factorization ps hp p
  have hmem : p ∈ ps := List.count_pos_iff.mp (hf ▸ hprime.factorization_pos_of_dvd hm hdvd)
  simpa only [hf] using htests p hmem

private theorem small_one (i : ℕ) (hi : i ≤ 1) :
    ∀ p : ℕ, p.Prime → p ∣ 1599 - i →
      p ≤ Nat.sqrt (2 * 1599) ∧ (2 < p → (1599 - i).factorization p ≤ ((Nat.digits p 1599).filter fun d => p / 2 < d).length) := by
  interval_cases i
  · apply certificate [3, 13, 41] (by decide)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨Nat.le_sqrt.mpr (by decide), by decide⟩
  · apply certificate [2, 17, 47] (by decide)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨Nat.le_sqrt.mpr (by decide), by decide⟩

private theorem small_two (i : ℕ) (hi : i ≤ 2) :
    ∀ p : ℕ, p.Prime → p ∣ 129448569470975 - i →
      p ≤ Nat.sqrt (2 * 129448569470975) ∧
        (4 < p → (129448569470975 - i).factorization p ≤ ((Nat.digits p 129448569470975).filter fun d => p / 2 < d).length) := by
  interval_cases i
  · apply certificate [5, 5, 53, 6883, 14193961] (by decide)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨Nat.le_sqrt.mpr (by decide), by decide⟩
  · apply certificate [2, 13, 37, 107, 251, 1297, 3863] (by decide)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨Nat.le_sqrt.mpr (by decide), by decide⟩
  · apply certificate [3, 23, 281, 1289, 5179513] (by decide)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨Nat.le_sqrt.mpr (by decide), by decide⟩

/-- Stripping the trailing valuation preserves the count, and above the cube-root
threshold the required count is equivalent to one cofactor digit. -/
def H1 : Prop :=
  ∀ p n e q i : ℕ, 2 ≤ p → 0 < e → 0 < q → i ≤ p / 2 → n = p ^ e * q + i →
    let count := fun m => ((Nat.digits p m).filter fun d => p / 2 < d).length
    count n = count q ∧
      (2 * n < p ^ 3 → (e ≤ count q ↔ e = 1 ∧ p / 2 < q % p))

/-- The unresolved progressions begin at (k=3). For prime bases in the upper band
only one residue of the stripped cofactor is required. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, k + 1 < n ∧
    ((2 * k).factorial) ^ ((k + 1) ^ 2) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i ≤ k, p ∣ n - i →
      let e := (n - i).factorization p
      let q := (n - i) / p ^ e
      (p ^ 3 ≤ 2 * n → e ≤ ((Nat.digits p q).filter fun d => p / 2 < d).length) ∧
        (2 * n < p ^ 3 → e = 1 ∧ p / 2 < q % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11_H2_R1.H2 := by
  intro hdigits hlarge k hk
  by_cases hsmall : k ≤ 2
  · interval_cases k
    · exact ⟨1599, by decide, by decide, fun i hi p hp hd => (small_one i hi p hp hd).1,
        fun p hp hB _ i hi hd => (small_one i hi p hp hd).2 hB⟩
    · exact ⟨129448569470975, by decide, by decide,
        fun i hi p hp hd => (small_two i hi p hp hd).1,
        fun p hp hB _ i hi hd => (small_two i hi p hp hd).2 hB⟩
  · obtain ⟨n, hn, hcongr, htest⟩ := hlarge k (by omega)
    have hsmallp : 2 * k ≤ Nat.sqrt (2 * n) :=
      (R_Erdos396_erdos_396_R11_H2_R1.two_mul_sq_lt_of_factorial_pow_dvd hn
        (R_Erdos396_erdos_396_R11_H2_R1.factorial_pow_dvd_of_two_mul hk hcongr)).2
    have tests (p i : ℕ) (hp : p.Prime) (hB : 2 * k < p) (hi : i ≤ k)
        (hdiv : p ∣ n - i) :
        p ≤ Nat.sqrt (2 * n) ∧ (n - i).factorization p ≤ ((Nat.digits p n).filter fun d => p / 2 < d).length := by
      let e := (n - i).factorization p
      let q := (n - i) / p ^ e
      have hnsub : 0 < n - i := by omega
      have he : 0 < e := hp.factorization_pos_of_dvd hnsub.ne' hdiv
      have hem : p ^ e ∣ n - i := (hp.pow_dvd_iff_le_factorization hnsub.ne').mpr le_rfl
      have heq : p ^ e * q = n - i := Nat.mul_div_cancel' hem
      have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hnsub hem) (pow_pos hp.pos _)
      have hnq : n = p ^ e * q + i := by omega
      obtain ⟨hdigits_eq, hupper⟩ := hdigits p n e q i hp.two_le he hq (by omega) hnq
      dsimp only at hdigits_eq hupper
      have hrow := htest p hp hB i hi hdiv
      change (p ^ 3 ≤ 2 * n → e ≤ ((Nat.digits p q).filter fun d => p / 2 < d).length) ∧
        (2 * n < p ^ 3 → e = 1 ∧ p / 2 < q % p) at hrow
      obtain ⟨hbelow, habove⟩ := hrow
      by_cases hcube : 2 * n < p ^ 3
      · have htop := habove hcube
        have hple : p ≤ 2 * q :=
          calc p ≤ 2 * (q % p) := by omega
            _ ≤ 2 * q := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
        have hpn : p * q ≤ n := by
          have hprod : p ^ e * q ≤ n := by omega
          rwa [htop.1, pow_one] at hprod
        refine ⟨Nat.le_sqrt.mpr ?_, ?_⟩
        · calc p * p ≤ p * (2 * q) := Nat.mul_le_mul_left _ hple
            _ = 2 * (p * q) := by ring
            _ ≤ 2 * n := Nat.mul_le_mul_left _ hpn
        · rw [hdigits_eq]
          exact (hupper hcube).mpr htop
      · have hpow : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by decide)
        refine ⟨Nat.le_sqrt.mpr ?_, ?_⟩
        · rw [← pow_two]
          exact hpow.trans (by omega)
        · rw [hdigits_eq]
          exact hbelow (by omega)
    refine ⟨n, hn, hcongr, ?_, ?_⟩
    · intro i hi p hp hd
      by_cases hB : 2 * k < p
      · exact (tests p i hp hB hi hd).1
      · omega
    · intro p hp hB _ i hi hd
      exact (tests p i hp hB hi hd).2

end OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R1
