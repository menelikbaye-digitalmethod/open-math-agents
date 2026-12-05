import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1

-- Reduction OeisA34693.exists_k.R1.H2.R1.H2.R1 of step OeisA34693.exists_k.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1

/-- The sieve up to `n / 2` leaves at least one candidate. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n * k + 1).Coprime (n / 2).factorial

/-- For each surviving semiprime, some candidate survives the sieve up to its smaller factor. -/
def H2 : Prop :=
  ∀ n p q : ℕ, 5000 < n → n / 2 < p → p ≤ q → p.Prime → q.Prime →
    p * q < n * n → n ∣ p * q - 1 →
    ∃ j : ℕ, 0 < j ∧ j < n ∧ (n * j + 1).Coprime p.factorial

private theorem large_minFac_composite {n a : ℕ}
    (hn : 8 ≤ n) (ha : 1 < a) (hbound : a < n * n)
    (hlarge : n / 2 < a.minFac) (hcomp : ¬a.Prime) :
    ∃ q : ℕ, a.minFac ≤ q ∧ q.Prime ∧ a.minFac * q = a := by
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hfac⟩ := Nat.minFac_dvd a
  change a = p * q at hfac
  have hsquare := Nat.minFac_sq_le_self (by omega : 0 < a) hcomp
  change p ^ 2 ≤ a at hsquare
  have hpq : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    simpa only [pow_two, ← hfac] using hsquare
  refine ⟨q, hpq, ?_, hfac.symm⟩
  by_contra hq
  have hqone : q ≠ 1 := by have := hp.two_le; omega
  have hqpos : 0 < q := hp.pos.trans_le hpq
  have hqdvd : q ∣ a := ⟨p, by rw [hfac, Nat.mul_comm]⟩
  have hmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hqone).two_le ((Nat.minFac_dvd q).trans hqdvd)
  have hpSquare : p * p ≤ q :=
    (Nat.mul_le_mul hmin hmin).trans (by
      simpa only [pow_two] using Nat.minFac_sq_le_self hqpos hq)
  have hcube : p * (p * p) ≤ a := by
    rw [hfac]
    exact Nat.mul_le_mul_left p hpSquare
  change n / 2 < p at hlarge
  have hnp : n ≤ 2 * p := by omega
  have hp4 : 4 ≤ p := by omega
  have hnSquare : n * n ≤ p * (p * p) := calc
    n * n ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hnp hnp
    _ = (p * p) * 4 := by ring
    _ ≤ (p * p) * p := Nat.mul_le_mul_left (p * p) hp4
    _ = p * (p * p) := by rw [Nat.mul_comm]
  exact (not_le_of_gt hbound) (hnSquare.trans hcube)

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R1.H2 := by
  intro h₁ h₂ n _ hn
  obtain ⟨i, hi₀, hiₙ, hi⟩ := h₁ n hn
  have candidate_gt_one (j : ℕ) (hj : 0 < j) : 1 < n * j + 1 :=
    Nat.succ_lt_succ (Nat.mul_pos (by omega) hj)
  let candidates := Finset.Ioo 0 n
  have hi_mem : i ∈ candidates := Finset.mem_Ioo.mpr ⟨hi₀, hiₙ⟩
  obtain ⟨k, hk, hmax⟩ := candidates.exists_max_image
    (fun j => (n * j + 1).minFac) ⟨i, hi_mem⟩
  obtain ⟨hk₀, hkₙ⟩ := Finset.mem_Ioo.mp hk
  have hlarge : n / 2 < (n * k + 1).minFac :=
    ((Nat.coprime_factorial_iff (ne_of_gt (candidate_gt_one i hi₀))).mp hi).trans_le
      (hmax i hi_mem)
  refine ⟨k, hkₙ, ?_⟩
  by_contra hcomp
  have hbound : n * k + 1 < n * n := by
    have hmul := Nat.mul_le_mul_left n (show k + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  obtain ⟨q, hpq, hq, hfac⟩ :=
    large_minFac_composite (by omega) (candidate_gt_one k hk₀) hbound hlarge hcomp
  have hp : (n * k + 1).minFac.Prime :=
    Nat.minFac_prime (ne_of_gt (candidate_gt_one k hk₀))
  have hdvd : n ∣ (n * k + 1).minFac * q - 1 := by
    rw [hfac, Nat.add_sub_cancel]
    exact ⟨k, rfl⟩
  obtain ⟨j, hj₀, hjₙ, hj⟩ :=
    h₂ n (n * k + 1).minFac q hn hlarge hpq hp hq (by rwa [hfac]) hdvd
  have hjlarge := (Nat.coprime_factorial_iff (ne_of_gt (candidate_gt_one j hj₀))).mp hj
  exact (not_lt_of_ge (hmax j (Finset.mem_Ioo.mpr ⟨hj₀, hjₙ⟩))) hjlarge

end OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1
