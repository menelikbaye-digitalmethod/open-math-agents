import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3

/-! Sieve repeated prime factors out of a block of shifted values on a factorial
progression. For a simple prime factor one carry in the cofactor suffices. The
finite sieve pays one boundary term per prime in the actual interval. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2

open Finset

/-- Parameters hit by a large prime square, counted uniformly for all rows.
The cardinal summand counts the primes strictly above `B` and at most `√(M*T)`. -/
def H1 : Prop :=
  ∀ L B M T : ℕ, L < M → 0 < B → (∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M) →
    let P := (range (Nat.sqrt (M*T) - B)).filter (fun j => (B+j+1).Prime)
    ∃ bad : Finset ℕ, bad.card ≤ L * (T/B + P.card) ∧
      ∀ t < T, ∀ d : ℕ, 0 < d → d ≤ L → ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-d → t ∈ bad

/-- Find enough parameters whose shifted entries satisfy one carry per large
prime divisor. The cofactor is divided by the prime only once. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    let L := k+2
    ∃ B : ℕ, L ≤ B ∧
      let M := B.factorial^2
      ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
        L * (T/B + ((range (Nat.sqrt (M*T) - B)).filter (fun j => (B+j+1).Prime)).card) < G.card ∧
        ∀ t ∈ G, ∀ d : ℕ, 0 < d → d ≤ L → ∀ p : ℕ, p.Prime → B < p →
          p ∣ M*(t+1)-d →
          ∃ r : ℕ, 0 < r ∧ p^r ≤ 2*((((M*(t+1)-d)/p) % p^r))

private lemma shift_carry {x p r : ℕ} (hpx : p ∣ x) (hc : p^r ≤ 2*((x/p)%p^r)) :
    p^(r+1) ≤ 2*(x % p^(r+1)) := by
  have hx := Nat.mul_div_cancel' hpx
  calc
    p^(r+1) = p*p^r := pow_succ' _ _
    _ ≤ p*(2*((x/p)%p^r)) := Nat.mul_le_mul_left p hc
    _ = 2*((p*(x/p)) % (p*p^r)) := by rw [Nat.mul_mod_mul_left]; ring
    _ = 2*(x % p^(r+1)) := by rw [hx,pow_succ']

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3.H2 := by
  classical
  intro sieve findRows k hk witness
  obtain ⟨B, hB, T, G, hGT, hmany, carries⟩ := findRows k hk witness
  let L := k+2
  let M := B.factorial^2
  have hLB : L ≤ B := hB
  have hLM : L < M := by
    have hb := Nat.self_le_factorial B
    dsimp only [M]
    dsimp only [L] at hLB ⊢
    nlinarith
  have smooth : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M := by
    intro p hp hpB hdiv
    have hf : p ∣ B.factorial := hp.dvd_of_dvd_pow hdiv
    exact (not_lt_of_ge (hp.dvd_factorial.mp hf)) hpB
  obtain ⟨bad, hbad, covered⟩ := sieve L B M T hLM (by dsimp [L] at hLB; omega) smooth
  obtain ⟨t, htG, htGood⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hmany)
  have htT := mem_range.mp (hGT htG)
  let X := M*(t+1)
  have hMX : M ≤ X := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (show 1 ≤ t+1 by omega)
  let a := X-(L+1)
  have ha : a+L+1 = X := by dsimp only [a]; omega
  refine ⟨a, ?_, ?_⟩
  · change L.factorial^2 ∣ a+L+1
    rw [ha]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hLB) 2) _
  intro j hj hjL p hp hLp
  change j ≤ L at hjL
  change L < p at hLp
  let d := L+1-j
  have hd : 0 < d := by dsimp [d]; omega
  have hdL : d ≤ L := by dsimp [d]; omega
  have hentry : a+j = X-d := by dsimp [a,d]; omega
  rw [hentry]
  by_cases hpx : p ∣ X-d
  · have hpB : B < p := by
      by_contra! hle
      have hpf := Nat.dvd_factorial hp.pos hle
      have hpM : p ∣ M := dvd_trans hpf (dvd_pow_self _ (by decide : 2 ≠ 0))
      have hpX : p ∣ X := dvd_mul_of_dvd_left hpM _
      have hpd : p ∣ d := (Nat.dvd_sub_iff_right (by omega : d ≤ X) hpX).mp hpx
      have := Nat.le_of_dvd hd hpd
      omega
    have hsq : ¬ p^2 ∣ X-d := fun sq => htGood (covered t htT d hd hdL p hp hpB sq)
    have hsmall : (X-d).factorization p ≤ 1 := by
      by_contra! hbig
      exact hsq ((hp.pow_dvd_iff_le_factorization (by omega : X-d ≠ 0)).mpr hbig)
    obtain ⟨r, hr, hc⟩ := carries t htG d hd hdL p hp hpB hpx
    have hcarry := shift_carry hpx hc
    have hindex : r+1 ≤ 2*(X-d) := calc
      r+1 ≤ 2^(r+1) := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ p^(r+1) := Nat.pow_le_pow_left hp.two_le _
      _ ≤ _ := hcarry.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _))
    apply hsmall.trans
    exact card_pos.mpr ⟨r+1, mem_filter.mpr ⟨mem_Ico.mpr (by omega), hcarry⟩⟩
  · simp only [Nat.factorization_eq_zero_of_not_dvd hpx, Nat.zero_le]

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2
