import OMAReductions.R_mo_499750_R1
import Mathlib

/-!
# Pure-integer prime-pigeonhole and local Giuga reduction for `mo-499750.R1.H2`

-- Credit: @KimChi-1226

This reduction splits `OMA.R_mo_499750_R1.H2` into two smaller, decoupled steps:

* `H1`: bounded residual verification for `78 < k < 662 ^ 2 = 438244`, already restricted to those
  `k` whose odd prime divisors `p ∣ k + 1` all satisfy `(k + 1) / p % p = 1` (so `k + 1` is a power
  of `2`, an odd prime, or a weak Giuga number).
* `H2`: a pure prime-counting statement above `m = 662`: every `m ≥ 662` admits `d ≥ 1` with at
  least `4 + (d - 1) ^ 2 / (m + d)` primes in `(m + 1, m + d]`.

Inside `main`, we prove both:
1. Any failing `k` (whether `k + 1` is even or odd) forces `(k + 1) / p % p = 1` for every odd
   prime `p ∣ k + 1`, discharging all non-Giuga even `k + 1` cases.
2. For every `k ≥ 662 ^ 2`, letting `m = Nat.sqrt k` and taking `d` from `H2`, every bad odd prime
   `p ∈ (m + 1, m + d]` maps strictly monotonically (hence injectively) via `p ↦ p + k / p` into
   `[2 * m, 2 * m + 2 + (d - 1) ^ 2 / (m + d)]`, using purely natural-number arithmetic. Counting
   yields a contradiction, so at least one odd prime in `(m + 1, m + d]` satisfies the digit test.
-/

namespace OMA.R_mo_499750_R1_H2_R1

/-- Bounded residual range (`78 < k < 438244 = 662 ^ 2`) after ruling out every `k` for which some
odd prime divisor `p ∣ k + 1` fails the local Giuga congruence `(k + 1) / p % p = 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 78 < k → k < 438244 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k + 1 → (k + 1) / p % p = 1) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p

/-- Short-interval prime supply above `m = 662`: for every `m ≥ 662`, there exists `d ≥ 1` such
that the interval `(m + 1, m + d]` contains at least `4 + (d - 1) ^ 2 / (m + d)` primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 662 ≤ m →
    ∃ d : ℕ, 1 ≤ d ∧
      4 + (d - 1) ^ 2 / (m + d) ≤ Nat.primeCounting (m + d) - Nat.primeCounting (m + 1)

lemma odd_prime_dvd_cofactor {k p : ℕ}
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ k + 1) : (k + 1) / p % p = 1 := by
  have hlt : k % p + k / p % p < p := by
    by_contra! h
    exact hno ⟨p, hp, hp2, h⟩
  obtain ⟨m, hm⟩ := hd
  rcases m with _ | m
  · omega
  have hp1 : 1 < p := hp.one_lt
  have hk : k = (p - 1) + p * m := by
    have h' : k + 1 = p * m + p := by rw [hm]; ring
    omega
  have hmod : k % p = p - 1 := by
    rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : k / p = m := by
    rw [hk, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hnp : (k + 1) / p = m + 1 := by
    rw [hm, Nat.mul_div_cancel_left _ hp.pos]
  rw [hmod, hdiv] at hlt
  have hm0 : m % p = 0 := by omega
  rw [hnp, Nat.add_mod, hm0, zero_add, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp1]

lemma bad_mul_bound {k p : ℕ} (hp : 1 < p) (hk : k < p * p)
    (hb : ¬ p ≤ k % p + k / p % p) : k ≤ (p - 1) * (k / p + 1) := by
  have hq : k / p < p := (Nat.div_lt_iff_lt_mul (by omega)).2 hk
  rw [Nat.mod_eq_of_lt hq] at hb
  have h1 : k % p + p * (k / p) = k := Nat.mod_add_div k p
  have hsum : k % p + k / p + 1 ≤ p := by omega
  have h2 : (p - 1) * (k / p + 1) + (k / p + 1) = p * (k / p) + p := by
    obtain ⟨q, hq'⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq', Nat.add_sub_cancel]
    ring
  omega

lemma bad_sum_strict {k m p v : ℕ}
    (hk : k < (m + 1) * (m + 1)) (hpm : m + 2 ≤ p) (hpv : p + 2 ≤ v)
    (hbv : ¬ v ≤ k % v + k / v % v) : p + k / p < v + k / v := by
  have hv1 : 1 < v := by omega
  have hkv : k < v * v := by
    calc k < (m + 1) * (m + 1) := hk
      _ ≤ v * v := Nat.mul_le_mul (by omega) (by omega)
  have hhi : k ≤ (v - 1) * (k / v + 1) := bad_mul_bound hv1 hkv hbv
  have hlo : p * (k / p) ≤ k := by rw [mul_comm]; exact Nat.div_mul_le_self k p
  have hvlo : v * (k / v) ≤ k := by rw [mul_comm]; exact Nat.div_mul_le_self k v
  by_contra! hle
  have ht : 1 ≤ v - p - 1 := by omega
  have hv1_eq : v - 1 = p + (v - p - 1) := by omega
  have hqr : k / v + 1 + (v - p - 1) ≤ k / p := by omega
  have h1 : p * (k / v + 1 + (v - p - 1)) ≤ p * (k / p) := Nat.mul_le_mul_left p hqr
  have hmul_le : p * (v - p - 1) ≤ (k / v + 1) * (v - p - 1) := by
    have h1' : p * (k / v + 1) + p * (v - p - 1) ≤ k := by
      calc p * (k / v + 1) + p * (v - p - 1)
          = p * (k / v + 1 + (v - p - 1)) := (mul_add _ _ _).symm
        _ ≤ p * (k / p) := h1
        _ ≤ k := hlo
    have h2' : k ≤ p * (k / v + 1) + (k / v + 1) * (v - p - 1) := by
      calc k ≤ (v - 1) * (k / v + 1) := hhi
        _ = (p + (v - p - 1)) * (k / v + 1) := by rw [hv1_eq]
        _ = p * (k / v + 1) + (k / v + 1) * (v - p - 1) := by ring
    omega
  have hp_le : p ≤ k / v + 1 := Nat.le_of_mul_le_mul_right hmul_le ht
  have hpv_le : p * v ≤ k + v := by
    calc p * v ≤ (k / v + 1) * v := Nat.mul_le_mul_right v hp_le
      _ = v * (k / v) + v := by ring
      _ ≤ k + v := Nat.add_le_add_right hvlo v
  have hbig : (m + 1) * (m + 1) + v ≤ p * v := by
    calc (m + 1) * (m + 1) + v
        ≤ (m + 1) * v + v := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) v
      _ = (m + 2) * v := by ring
      _ ≤ p * v := Nat.mul_le_mul_right v hpm
  omega

lemma bad_sum_lower {k m p : ℕ}
    (hm : m * m ≤ k) (hp : 1 < p) (hk : k < p * p)
    (hb : ¬ p ≤ k % p + k / p % p) : 2 * m ≤ p + k / p := by
  have hhi : k ≤ (p - 1) * (k / p + 1) := bad_mul_bound hp hk hb
  have hsq : 4 * ((p - 1) * (k / p + 1)) ≤ (p + k / p) * (p + k / p) := by
    have hsum : (p - 1) + (k / p + 1) = p + k / p := by omega
    rw [← hsum]
    rcases le_total (p - 1) (k / p + 1) with h | h
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
      rw [hc]
      have : (p - 1 + (p - 1 + c)) * (p - 1 + (p - 1 + c)) =
          4 * ((p - 1) * (p - 1 + c)) + c * c := by ring
      omega
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
      rw [hc]
      have : (k / p + 1 + c + (k / p + 1)) * (k / p + 1 + c + (k / p + 1)) =
          4 * ((k / p + 1 + c) * (k / p + 1)) + c * c := by ring
      omega
  have h2m : (2 * m) * (2 * m) ≤ (p + k / p) * (p + k / p) := by
    calc (2 * m) * (2 * m) = 4 * (m * m) := by ring
      _ ≤ 4 * k := Nat.mul_le_mul_left 4 hm
      _ ≤ 4 * ((p - 1) * (k / p + 1)) := Nat.mul_le_mul_left 4 hhi
      _ ≤ (p + k / p) * (p + k / p) := hsq
  by_contra! hlt
  have := Nat.mul_self_lt_mul_self hlt
  omega

lemma bad_sum_upper {k m d p : ℕ}
    (hk : k < (m + 1) * (m + 1)) (hd : 1 ≤ d)
    (hlo : m + 1 ≤ p) (hhi : p ≤ m + d) :
    p + k / p ≤ 2 * m + 2 + (d - 1) ^ 2 / (m + d) := by
  have hp0 : 0 < p := by omega
  have hy0 : 0 < m + d := by omega
  have hq : p * (k / p) ≤ (m + 1) * (m + 1) := by
    have := Nat.div_mul_le_self k p
    rw [mul_comm] at this
    omega
  have hstep1 : p * (m + d) * (p + k / p) ≤ p * ((m + d) * (m + d) + (m + 1) * (m + 1)) := by
    have h1 : p * (m + d) * (p + k / p) ≤ (m + d) * (p * p + (m + 1) * (m + 1)) := by
      calc p * (m + d) * (p + k / p)
          = (m + d) * (p * p + p * (k / p)) := by ring
        _ ≤ (m + d) * (p * p + (m + 1) * (m + 1)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hq _)
    have h2 : (m + d) * (p * p + (m + 1) * (m + 1)) ≤
        p * ((m + d) * (m + d) + (m + 1) * (m + 1)) := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hhi
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hlo
      rw [hc, ha]
      have hdiff : (m + 1 + a) * ((m + 1 + a + c) * (m + 1 + a + c) + (m + 1) * (m + 1)) =
          (m + 1 + a + c) * ((m + 1 + a) * (m + 1 + a) + (m + 1) * (m + 1)) +
            c * (2 * a * (m + 1) + a * a + c * (m + 1) + a * c) := by ring
      omega
    exact h1.trans h2
  have hstep2 : (m + d) * (p + k / p) ≤ (m + d) * (m + d) + (m + 1) * (m + 1) := by
    apply Nat.le_of_mul_le_mul_left _ hp0
    simpa [mul_assoc] using hstep1
  have hid : (m + d) * (m + d) + (m + 1) * (m + 1) =
      (d - 1) ^ 2 + (m + d) * (2 * m + 2) := by
    obtain ⟨r, hr⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
    subst hr
    simp only [Nat.add_sub_cancel]
    ring
  rw [hid] at hstep2
  have hdiv : p + k / p ≤ ((d - 1) ^ 2 + (m + d) * (2 * m + 2)) / (m + d) := by
    rw [Nat.le_div_iff_mul_le hy0]
    simpa [mul_comm] using hstep2
  rw [Nat.add_mul_div_left _ _ hy0] at hdiv
  omega

lemma pigeonhole_of_supply {k m d : ℕ}
    (hm_le : m * m ≤ k) (hm_lt : k < (m + 1) * (m + 1)) (hm2 : 2 ≤ m) (hd : 1 ≤ d)
    (hsup : 4 + (d - 1) ^ 2 / (m + d) ≤ Nat.primeCounting (m + d) - Nat.primeCounting (m + 1)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p := by
  by_contra hno
  let S := Nat.primesLE (m + d) \ Nat.primesLE (m + 1)
  let I := Finset.Icc (2 * m) (2 * m + 2 + (d - 1) ^ 2 / (m + d))
  have hsub : Nat.primesLE (m + 1) ⊆ Nat.primesLE (m + d) := Nat.primesLE_mono (by omega)
  have hScard : S.card = Nat.primeCounting (m + d) - Nat.primeCounting (m + 1) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  have hmem_S : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ m + 2 ≤ p ∧ p ≤ m + d := by
    intro p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    have hpr : p.Prime := hp.1.2
    have hgt : m + 1 < p := by
      by_contra! hle
      exact hp.2 ⟨hle, hpr⟩
    exact ⟨hpr, by omega, by omega, hp.1.1⟩
  have hmaps : Set.MapsTo (fun p => p + k / p) (S : Set ℕ) (I : Set ℕ) := by
    intro p hp
    obtain ⟨hpr, hp2, hpm, hpd⟩ := hmem_S p (Finset.mem_coe.mp hp)
    have hbp : ¬ p ≤ k % p + k / p % p := fun h => hno ⟨p, hpr, hp2, h⟩
    have hkp : k < p * p := by
      calc k < (m + 1) * (m + 1) := hm_lt
        _ ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    have hlo := bad_sum_lower hm_le hpr.one_lt hkp hbp
    have hhi := bad_sum_upper hm_lt hd (by omega) hpd
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hinj : Set.InjOn (fun p => p + k / p) (S : Set ℕ) := by
    intro p hp v hv heq
    dsimp only at heq
    obtain ⟨hp_pr, hp2, hpm, _⟩ := hmem_S p (Finset.mem_coe.mp hp)
    obtain ⟨hv_pr, hv2, hvm, _⟩ := hmem_S v (Finset.mem_coe.mp hv)
    have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left hp2
    have hv_odd : v % 2 = 1 := hv_pr.eq_two_or_odd.resolve_left hv2
    rcases lt_trichotomy p v with hlt | rfl | hgt
    · have hgap : p + 2 ≤ v := by omega
      have hbv : ¬ v ≤ k % v + k / v % v := fun h => hno ⟨v, hv_pr, hv2, h⟩
      exact absurd heq (ne_of_lt (bad_sum_strict hm_lt hpm hgap hbv))
    · rfl
    · have hgap : v + 2 ≤ p := by omega
      have hbp : ¬ p ≤ k % p + k / p % p := fun h => hno ⟨p, hp_pr, hp2, h⟩
      exact absurd heq.symm (ne_of_lt (bad_sum_strict hm_lt hvm hgap hbp))
  have hcard_le : S.card ≤ I.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hIcard : I.card = 3 + (d - 1) ^ 2 / (m + d) := by
    dsimp [I]
    rw [Nat.card_Icc]
    generalize (d - 1) ^ 2 / (m + d) = q
    omega
  rw [hScard, hIcard] at hcard_le
  omega

theorem main : H1 → H2 → OMA.R_mo_499750_R1.H2 := by
  intro h1 h2 k hk _
  by_cases hsmall : k < 438244
  · by_contra hno
    exact hno (h1 k hk hsmall (fun p hp hp2 hd => odd_prime_dvd_cofactor hno hp hp2 hd))
  · let m := Nat.sqrt k
    have hm662 : 662 ≤ m := Nat.le_sqrt.mpr (by omega)
    obtain ⟨d, hd, hsup⟩ := h2 m hm662
    exact pigeonhole_of_supply (Nat.sqrt_le k) (Nat.lt_succ_sqrt k) (by omega) hd hsup

end OMA.R_mo_499750_R1_H2_R1
