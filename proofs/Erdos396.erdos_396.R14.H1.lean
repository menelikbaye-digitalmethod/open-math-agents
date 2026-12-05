import OMAReductions.R_Erdos396_erdos_396_R14

/-!
Erdős Problem 396, step `R14.H1`.  Both halves read Kummer's carry count, here in the shape given by
`Nat.factorization_choose'` for the central coefficient:

    (centralBinom m).factorization p = #{ i ∈ Ico 1 (log p (2m) + 1) | p ^ i ≤ 2 * (m % p ^ i) }

*Shifting a progression (`partA`).*  Write `n = p * q + i` with `2 * i < p`.  The units digit of `n`
in base `p` is `i`, so the test at index `1` reads `p ≤ 2 * i` and fails: index `1` carries nothing.
For `j ≥ 2` one has `n % p ^ j = p * (q % p ^ (j-1)) + i`, and because `2 * i < p` the test
`p ^ j ≤ 2 * (n % p ^ j)` holds exactly when `p ^ (j-1) ≤ 2 * (q % p ^ (j-1))` holds.  Together with
`log p (2n) = log p (2q) + 1` the two carry sets are equal up to the shift `k ↦ k + 1`.

*A progression clears the valuation (`partB`).*  If `p ^ a ∣ n + 1`, then for every `1 ≤ i ≤ a` the
residue of `n` modulo `p ^ i` is `p ^ i - 1`, so `p ^ i ≤ 2 * (p ^ i - 1)` and each of the first `a`
indices carries: `a ≤ (centralBinom n).factorization p`.
-/

namespace OMA.R_Erdos396_erdos_396_R14

open Finset Nat

/-- Kummer's carry count for a central binomial coefficient. -/
private theorem fac_card {p m : ℕ} (hp : p.Prime) :
    (Nat.centralBinom m).factorization p =
      (Finset.filter (fun i => p ^ i ≤ m % p ^ i + m % p ^ i)
        (Finset.Ico 1 (Nat.log p (2 * m) + 1))).card := by
  have h := Nat.factorization_choose' (p := p) (n := m) (k := m)
    (b := Nat.log p (m + m) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose]
  convert h using 1 <;> rw [two_mul]

private lemma one_lt_prime_pow {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) : 1 < p ^ i :=
  one_lt_pow (by omega : i ≠ 0) hp.one_lt

/-- `p ^ a ∣ n + 1` fixes the residue of `n` modulo every smaller power of `p`. -/
private lemma mod_eq_pred {p a n i : ℕ} (hp : p.Prime) (h : p ^ a ∣ n + 1) (hi : 1 ≤ i)
    (hia : i ≤ a) : n % p ^ i = p ^ i - 1 := by
  obtain ⟨t, ht⟩ := (pow_dvd_pow p hia).trans h
  set A := p ^ i
  have hA1 : 1 < A := one_lt_prime_pow hp hi
  have hzero : (n + 1) % A = 0 := by rw [ht, Nat.mul_mod_right]
  have hadd : (n % A + 1) % A = 0 := by
    have h := Nat.add_mod n 1 A
    rw [Nat.mod_eq_of_lt hA1] at h
    rw [← h, hzero]
  have hdiv : A ∣ n % A + 1 := Nat.dvd_of_mod_eq_zero hadd
  have hA0 : 0 < A := Nat.zero_lt_one.trans hA1
  have hlt : n % A < A := Nat.mod_lt n hA0
  have hge : A ≤ n % A + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  omega

private lemma card_Ico_one (a : ℕ) : (Finset.Ico 1 (a + 1)).card = a := by
  have hset : Finset.Ico 1 (a + 1) = (Finset.range a).image (fun k => k + 1) := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]

private theorem partB : ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 →
    a ≤ (Nat.centralBinom n).factorization p := by
  intro p a n hp hdvd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha]
      omega
    · have hle : p ^ a ≤ 1 := Nat.le_of_dvd (by omega) hdvd
      have hge : p ≤ p ^ a := Nat.le_self_pow (by omega : a ≠ 0) p
      have hcontra : p ≤ 1 := hge.trans hle
      have hp1 : 1 < p := hp.one_lt
      omega
  · have hp1 : 1 < p := hp.one_lt
    have hpos : 2 * n ≠ 0 := by omega
    rw [fac_card hp]
    have hsub : (Finset.Ico 1 (a + 1)) ⊆
        (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hmem : i ≤ Nat.log p (2 * n) := by
        have hpi : p ^ i ∣ n + 1 := (pow_dvd_pow p (by omega : i ≤ a)).trans hdvd
        have hle : p ^ i ≤ 2 * n := by
          have := Nat.le_of_dvd (by omega) hpi
          omega
        exact Nat.le_log_iff_pow_le hp1 hpos |>.mpr hle
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      rw [mod_eq_pred hp hdvd hi.1 (by omega)]
      have hA : 1 < p ^ i := one_lt_prime_pow hp hi.1
      omega
    calc a = (Finset.Ico 1 (a + 1)).card := (card_Ico_one a).symm
      _ ≤ ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card := Finset.card_le_card hsub

/- ### Shifting a progression -/

private lemma mod_lt_prime {p q i : ℕ} (_hp : p.Prime) (hi : 2 * i < p) : (p * q + i) % p = i := by
  rw [Nat.add_comm (p * q) i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i < p)]

private lemma pow_pred_mul {p j : ℕ} (hj : 2 ≤ j) : p ^ j = p * p ^ (j - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j)]
  rw [pow_succ']

/-- `n = p * q + i` reduced modulo `p ^ j`, `j ≥ 2`: `q`'s residue shifts up one power. -/
private lemma mod_shift {p q i j : ℕ} (hp : p.Prime) (hi : 2 * i < p) (hj : 2 ≤ j) :
    (p * q + i) % p ^ j = p * (q % p ^ (j - 1)) + i := by
  have hipe : i < p := by omega
  have hpos : 0 < p ^ (j - 1) := pow_pos hp.pos _
  have hpowj : p ^ j = p * p ^ (j - 1) := pow_pred_mul hj
  have hB : p * (q % p ^ (j - 1)) + i < p ^ j := by
    have hq : q % p ^ (j - 1) + 1 ≤ p ^ (j - 1) := Nat.succ_le_iff.mpr (Nat.mod_lt _ hpos)
    calc p * (q % p ^ (j - 1)) + i < p * (q % p ^ (j - 1)) + p := by omega
      _ = p * (q % p ^ (j - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ p * p ^ (j - 1) := Nat.mul_le_mul_left _ hq
      _ = p ^ j := hpowj.symm
  have hA : p * q + i = p ^ j * (q / p ^ (j - 1)) + (p * (q % p ^ (j - 1)) + i) := by
    have hd := Nat.div_add_mod q (p ^ (j - 1))
    conv_lhs => rw [← hd]
    rw [hpowj]
    ring
  have hmod : (p ^ j * (q / p ^ (j - 1)) + (p * (q % p ^ (j - 1)) + i)) % p ^ j
      = p * (q % p ^ (j - 1)) + i := by
    rw [Nat.add_comm (p ^ j * (q / p ^ (j - 1))) (p * (q % p ^ (j - 1)) + i),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  rw [hA, hmod]

/-- The carry test is invariant under the shift `j ↦ j - 1`, because `2 * i < p`. -/
private lemma cond_shift {p q i j : ℕ} (hp : p.Prime) (hi : 2 * i < p) (hj : 2 ≤ j) :
    ((p ^ j ≤ (p * q + i) % p ^ j + (p * q + i) % p ^ j) ↔
      (p ^ (j - 1) ≤ q % p ^ (j - 1) + q % p ^ (j - 1))) := by
  set r := q % p ^ (j - 1) with hr
  have hpowj : p ^ j = p * p ^ (j - 1) := pow_pred_mul hj
  rw [mod_shift hp hi hj, hpowj]
  constructor
  · intro h
    by_contra hcon
    have h2 : p * (r + r) = p * r + p * r := Nat.mul_add p r r
    have h1 : p * (r + r + 1) ≤ p * p ^ (j - 1) :=
      Nat.mul_le_mul_left _ (by omega : r + r + 1 ≤ p ^ (j - 1))
    have h3 : p * (r + r + 1) = p * r + p * r + p := by ring
    nlinarith [h, h1, h2, h3, hi]
  · intro h
    calc p * p ^ (j - 1) ≤ p * (r + r) := Nat.mul_le_mul_left _ h
      _ = p * r + p * r := Nat.mul_add p r r
      _ ≤ (p * r + i) + (p * r + i) := by omega

/-- `log p (2 * (p * q + i)) = log p (2 * q) + 1` when `2 * i < p` and `q ≠ 0`. -/
private lemma log_shift {p q i : ℕ} (hp : p.Prime) (hi : 2 * i < p) (hq : q ≠ 0) :
    Nat.log p (2 * (p * q + i)) = Nat.log p (2 * q) + 1 := by
  have hp1 : 1 < p := hp.one_lt
  have hq0 : 2 * q ≠ 0 := by omega
  have hn0 : 2 * (p * q + i) ≠ 0 := by
    have h1 : 0 < q := Nat.pos_of_ne_zero hq
    have h2 : 0 < p * q := Nat.mul_pos hp.pos h1
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  refine (Nat.log_eq_iff (Or.inr ⟨hp1, hn0⟩)).mpr ⟨?_, ?_⟩
  · have he : p ^ (Nat.log p (2 * q) + 1) = p * p ^ (Nat.log p (2 * q)) := by rw [pow_succ']
    rw [he]
    calc p * p ^ (Nat.log p (2 * q)) ≤ p * (2 * q) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_of_le_log hq0 (le_refl _))
      _ ≤ 2 * (p * q + i) := by rw [two_mul, two_mul, Nat.mul_add]; omega
  · have hlt : 2 * q < p ^ (Nat.log p (2 * q) + 1) :=
      (Nat.log_lt_iff_lt_pow hp1 hq0).mp (Nat.lt_succ_self _)
    have h1 : 2 * (p * q + i) = p * (2 * q) + 2 * i := by rw [two_mul, two_mul, Nat.mul_add]; omega
    rw [h1]
    calc p * (2 * q) + 2 * i < p * (2 * q) + p := by omega
      _ = p * (2 * q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ p * p ^ (Nat.log p (2 * q) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = p ^ (Nat.log p (2 * q) + 1 + 1) := (pow_succ' p _).symm

private theorem partA : ∀ p q i : ℕ, p.Prime → 2 * i < p →
    (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p := by
  intro p q i hp hi
  rw [fac_card hp, fac_card hp]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- `2 * i < p` keeps every index out of range on both sides
    simp only [Nat.mul_zero, Nat.zero_add, Nat.log_of_lt hi, Nat.log_zero_right, Nat.zero_add]
    rw [Finset.Ico_eq_empty_of_le (le_refl 1), Finset.filter_empty, Finset.card_empty,
      Finset.filter_empty, Finset.card_empty]
  · set L := Nat.log p (2 * q)
    have hlog : Nat.log p (2 * (p * q + i)) = L + 1 := log_shift hp hi hq.ne'
    have hshift : ∀ x, 2 ≤ x →
        ((p ^ x ≤ (p * q + i) % p ^ x + (p * q + i) % p ^ x) ↔
          (p ^ (x - 1) ≤ q % p ^ (x - 1) + q % p ^ (x - 1))) :=
      fun x hx => cond_shift hp hi hx
    have hset : (Finset.Ico 1 (L + 2)).filter
        (fun x => p ^ x ≤ (p * q + i) % p ^ x + (p * q + i) % p ^ x)
        = ((Finset.Ico 1 (L + 1)).filter (fun k => p ^ k ≤ q % p ^ k + q % p ^ k)).image
            (fun k => k + 1) := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨⟨hx1, hx2⟩, hcond⟩ := h
        have hx2' : 2 ≤ x := by
          by_cases hle : 2 ≤ x
          · exact hle
          · have hx : x = 1 := by omega
            rw [hx, Nat.pow_one] at hcond
            rw [mod_lt_prime hp hi] at hcond
            omega
        refine ⟨x - 1, ⟨⟨by omega, by omega⟩, (hshift x hx2').mp hcond⟩, ?_⟩
        omega
      · intro h
        obtain ⟨k, ⟨⟨hk1, hk2⟩, hcond⟩, hkeq⟩ := h
        have hb : k + 1 = x := by simpa using hkeq
        have hc := (hshift (k + 1) (by omega : 2 ≤ k + 1)).mpr hcond
        rw [hb] at hc
        exact ⟨⟨by omega, by omega⟩, hc⟩
    rw [hlog]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]

end OMA.R_Erdos396_erdos_396_R14

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R14.H1 :=
  ⟨OMA.R_Erdos396_erdos_396_R14.partA, OMA.R_Erdos396_erdos_396_R14.partB⟩
