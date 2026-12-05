import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1

-- Reduction Erdos317.erdos_317.variants.claim2.R1.H2.R1.H2.R1 of step Erdos317.erdos_317.variants.claim2.R1.H2.R1.H2
-- Credit: @GodGMN
-- uses note #112181

namespace OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1

open Filter Finset

/-- Prime supply in a dyadic interval (a weak consequence of the PNT). -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  n / (4 * Nat.log 2 n) < ((Nat.primesLE n).filter fun q => n < 2 * q).card

/-- Bound the exceptional primes at proper prime-power predecessors. -/
def H2 : Prop := ∀ᶠ u : ℕ in atTop, ∀ p e : ℕ, p.Prime → 2 ≤ e → p ^ e = u →
  let n := u - 1
  let upper := (Nat.primesLE n).filter fun q => n < 2 * q
  (upper.filter fun q =>
    let w : ℤ := (Nat.lcmUpto n / q : ℕ)
    (q : ℤ) ∣ 1 - w ∨ (q : ℤ) ∣ 1 + w).card ≤ n / (4 * Nat.log 2 n)

private lemma exists_outside {s t : Finset ℕ} (h : s.card < t.card) :
    ∃ q ∈ t, q ∉ s :=
  Finset.not_subset.mp fun hsub => (Nat.not_le_of_lt h) (Finset.card_le_card hsub)

theorem main : H1 → H2 → OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1.H2 := by
  intro ha hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  filter_upwards [hb, eventually_ge_atTop (N + 1), eventually_ge_atTop 10] with u hu huN hu10
  intro p e hp he hpow
  let n := u - 1
  have hn : N ≤ n := by dsimp [n]; omega
  have hcard := lt_of_le_of_lt (hu p e hp he hpow) (hN n hn)
  obtain ⟨q, hq, hgood⟩ := exists_outside hcard
  obtain ⟨hqmem, hbig⟩ := mem_filter.mp hq
  have hprime := (Nat.mem_primesLE.mp hqmem).2
  have hle := (Nat.mem_primesLE.mp hqmem).1
  have hq2 := hprime.two_le
  have hp2 := hp.two_le
  have hpSq : p ^ 2 ≤ u := hpow ▸ Nat.pow_le_pow_right hp.pos he
  refine ⟨q, hqmem, ?_, ?_⟩
  · intro hqp
    rw [← hqp] at hpSq
    by_cases h : q = 2
    · dsimp [n] at hbig; omega
    · have h3 : 3 ≤ q := by omega
      dsimp [n] at hbig
      nlinarith [Nat.sub_add_cancel (show 1 ≤ u by omega), Nat.mul_le_mul_right q h3]
  · rintro ⟨δ, hδ, hs, hd⟩
    have hlog : Nat.log q n = 1 := Nat.log_eq_one_iff'.2
      ⟨hle, lt_of_lt_of_le hbig (Nat.mul_le_mul_right q hq2)⟩
    let j : Fin n := ⟨q - 1, by omega⟩
    have hj : j.val + 1 = q := by dsimp [j]; omega
    have hsum : (∑ i : Fin n, δ i * ((Nat.lcmUpto n / (i.val + 1) : ℕ) : ℤ)) =
        δ j * ((Nat.lcmUpto n / q : ℕ) : ℤ) := by
      rw [Finset.sum_eq_single j, hj]
      · intro i _ hij
        have hnd : ¬ q ∣ i.val + 1 := by
          intro h
          obtain ⟨k, hk⟩ := h
          have hik := i.isLt
          have hk1 : k = 1 := by
            by_contra hne
            rcases k with _ | k
            · simp at hk
            · have hk2 : 2 ≤ k + 1 := by omega
              nlinarith [Nat.mul_le_mul_left q hk2]
          exact hij (Fin.ext (by rw [hk1, mul_one] at hk; omega))
        rw [hs i (by change ¬ q ^ Nat.log q n ∣ i.val + 1; simpa [hlog] using hnd), zero_mul]
      · simp
    rw [hsum] at hd
    apply hgood
    apply mem_filter.mpr
    refine ⟨hq, ?_⟩
    rcases hδ j with hj' | hj' | hj'
    · right; simpa [hj'] using hd
    · have hd1 : (q : ℤ) ∣ 1 := by simpa [hj'] using hd
      exact False.elim (hprime.not_dvd_one (by exact_mod_cast hd1))
    · left; simpa [hj'] using hd

end OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1
