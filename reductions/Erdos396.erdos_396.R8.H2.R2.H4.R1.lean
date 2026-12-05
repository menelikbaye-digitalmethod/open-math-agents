import OMAReductions.R_Erdos396_erdos_396_R8_H2_R2

/-! Split the progression sieve at a power of the interval length. -/

namespace OMA.R_Erdos396_erdos_396_R8_H2_R2_H4_R1

open Finset

private theorem square_le_of_carry {k n p : ℕ} (hkn : k ≤ n) (hp : p.Prime)
    (hp' : 2 * k < p) (hdvd : p ∣ n.descFactorial (k + 1))
    (h : ∃ j ∈ Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j)) :
    p ^ 2 ≤ 2 * n := by
  obtain ⟨j, hj, hcarry⟩ := h
  have hpos := (mem_Icc.mp hj).1
  have hpow := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  by_contra! hsq
  have hj1 : j = 1 := by
    by_contra hj1
    have hle := Nat.pow_le_pow_right hp.pos (show 2 ≤ j by omega)
    omega
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, q, hq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  have hik : i ≤ k := by simpa using mem_range.mp hi
  have hn : n = i + p * q := by omega
  have hmod : n % p = i := by
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hj1, pow_one, hmod] at hcarry
  omega

/-- Below a sufficiently small power of the progression length, carry failures
cost an arbitrarily small fraction of the progression. -/
def H1 : Prop :=
  ∀ k B M C : ℕ, 2 ≤ B → 2 * k ≤ B → k + 1 ≤ M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → 0 < C →
    ∃ m : ℕ, 2 ≤ m ∧ ∀ T : ℕ, 0 < T →
      ∃ bad : Finset ℕ, C * bad.card < T ∧
        ∀ t < T, t ∉ bad → ∀ p : ℕ, p.Prime → B < p → p ^ m ≤ T →
          let n := M * (t + 1) - 1
          p ∣ n.descFactorial (k + 1) →
            ∃ j ∈ Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j)

/-- For primes above the cutoff, find more candidates than the square sieve
needs, with a positive density margin to allow the small-prime losses. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B C : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ 0 < C ∧
    let M := (k + 1).factorial * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
    ∀ m : ℕ, 2 ≤ m → ∃ T : ℕ, 0 < T ∧ ∃ G : Finset ℕ, G ⊆ range T ∧
      C * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T ≤ C * G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → T < p ^ m →
        let n := M * (t + 1) - 1
        p ∣ n.descFactorial (k + 1) →
          ∃ j ∈ Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R8_H2_R2.H4 := by
  intro hsmall hlarge k
  obtain ⟨B, C, hB2, hkB, hC, hlarge⟩ := hlarge k
  let primes := (range (B + 1)).filter Nat.Prime
  let M := (k + 1).factorial * (∏ q ∈ primes, q)
  have hM : k + 1 ≤ M := by
    have hprod : 0 < ∏ q ∈ primes, q :=
      prod_pos fun q hq => (mem_filter.mp hq).2.pos
    exact (Nat.self_le_factorial _).trans (Nat.le_mul_of_pos_right _ hprod)
  have hMsmooth (p : ℕ) (hp : p.Prime) (hd : p ∣ M) : p ≤ B := by
    rcases hp.dvd_mul.mp hd with hfac | hprod
    · have h := hp.dvd_factorial.mp hfac
      have := hp.two_le
      omega
    · obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprod
      have eq := ((mem_filter.mp hq).2.dvd_iff_eq hp.ne_one).mp hdiv
      have hlt := mem_range.mp (mem_filter.mp hq).1
      omega
  obtain ⟨m, hm, hsmall⟩ := hsmall k B M C hB2 hkB hM hMsmooth hC
  obtain ⟨T, hT, G, hG, hsize, hlarge⟩ := hlarge m hm
  obtain ⟨bad, hbad, hsmall⟩ := hsmall T hT
  let N := (k + 1) * (T / B + Nat.sqrt (M * T) + 1)
  change C * N + T ≤ C * G.card at hsize
  have hcut : N < (G \ bad).card := by
    have hdiff := Finset.card_sdiff_add_card_inter G bad
    have hinter : (G ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
    have hsplit : G.card ≤ (G \ bad).card + bad.card := by omega
    have h := Nat.mul_le_mul_left C hsplit
    rw [Nat.mul_add] at h
    by_contra! hle
    have := Nat.mul_le_mul_left C hle
    omega
  refine ⟨B, hB2, hkB, T, G \ bad, fun t ht => hG (mem_sdiff.mp ht).1, hcut, ?_⟩
  intro t ht
  obtain ⟨htG, htbad⟩ := mem_sdiff.mp ht
  have htT := mem_range.mp (hG htG)
  let n := M * (t + 1) - 1
  have hkn : k ≤ n := by
    have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    dsimp [n]
    omega
  have carry (p : ℕ) (hp : p.Prime) (hBp : B < p)
      (hdvd : p ∣ n.descFactorial (k + 1)) :
      ∃ j ∈ Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j) :=
    (le_or_gt (p ^ m) T).elim
      (fun h => hsmall t htT htbad p hp hBp h hdvd)
      (fun h => hlarge t htG p hp hBp h hdvd)
  exact ⟨fun p hp hBp hsq hd => (not_le.mpr hsq)
      (square_le_of_carry hkn hp (hkB.trans_lt hBp) hd (carry p hp hBp hd)),
    fun p hp hBp _ hd => carry p hp hBp hd⟩

end OMA.R_Erdos396_erdos_396_R8_H2_R2_H4_R1
