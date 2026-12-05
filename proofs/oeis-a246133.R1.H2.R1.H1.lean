import OMAReductions.R_oeis_a246133_R1_H2_R1

/-!
# The 3-adic form of Jacobsthal's congruence for central binomial coefficients

Step oeis-a246133.R1.H2.R1.H1. Credit: @Pampasgras

For `m = 3^j c`: `C(2·3m, 3m) ≡ C(2m, m) (1 + 9 m^3)` modulo `3 ^ (3 (j + 1))`.
For primes `p ≥ 5` the factor `1 + 9 m^3` is absent (theorem `jacobsthal` of the reduction file);
for `p = 3` the plain congruence is one power of `3` short.

Proof. Put `N = 3m`, `M = 3^(j+1)`, let `S` be the set of `k < N` prime to `3`, `F = ∏_S k` and
`Q = ∏_S (N + k)`. The reduction file gives, for every `p`, the exact identity
`C(2N, N) * F = C(2m, m) * Q` (`cb_mul_prod`) and the reflection `k ↦ N - k` on `S`.

1. In `ZMod (M ^ 3)`, as for `p ≥ 5`: `Q ^ 2 = ∏_S (N + k)(2N - k)`, `F ^ 2 = ∏_S k (N - k)`,
   and `(N + k)(2N - k) = k (N - k) (1 - 2 N^2 k^(φ(M) - 2))` by Euler's theorem. Since
   `(2 N^2)^2 = 0`, `Q ^ 2 = F ^ 2 (1 - 2 N^2 ∑_S k^(φ(M) - 2))`.
2. The power sum modulo `M` (`dvd_sum_pow_filter_three`). It is `c` times the sum over one period,
   which is the sum of `u^(-2)` over the units of `ZMod M`. Inversion permutes the units, so this
   is the sum of the squares of the `k < 3t` prime to `3`, `t = 3^j`, and that sum is
   `t (6 t^2 - 1) ≡ -t` modulo `3t` (`sum_sq_filter`). Hence `∑_S k^(φ(M) - 2) ≡ -m` modulo `M`.
3. So `Q ^ 2 = F ^ 2 (1 + 2 N^2 m) = F ^ 2 (1 + 18 m^3) = (F (1 + 9 m^3)) ^ 2`, the last step
   because `81 m^6 = N^4 m^2 = 0`. As `Q + F (1 + 9 m^3) ≡ 2F` modulo `3` is a unit,
   `Q = F (1 + 9 m^3)`, and `F` is a unit, which gives the congruence.
-/

namespace OMA.ThreeAdicJacobsthal

open Finset OMA.R_oeis_a246133_R1_H2_R1

/-- `∑ {k < 3t, 3 ∤ k} k^2 = t (6 t^2 - 1)`, written without subtraction. -/
theorem sum_sq_filter (t : ℕ) :
    ∑ k ∈ (range (3 * t)).filter (fun k => ¬ 3 ∣ k), k ^ 2 + t = 6 * t ^ 3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_filter] at ih ⊢
    rw [show 3 * (t + 1) = 3 * t + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, if_neg (not_not.2 (dvd_mul_right 3 t)),
      if_pos (by omega : ¬ 3 ∣ 3 * t + 1), if_pos (by omega : ¬ 3 ∣ 3 * t + 1 + 1)]
    zify at ih ⊢
    linear_combination ih

/-- A sum over the `k < M c` prime to `3` of a function of `k` modulo `M` is `c` times the sum over
one period, when `3 ∣ M`. -/
theorem sum_filter_range_mul (M c : ℕ) (h3 : 3 ∣ M) (g : ZMod M → ZMod M) :
    ∑ k ∈ (range (M * c)).filter (fun k => ¬ 3 ∣ k), g ((k : ℕ) : ZMod M) =
      (c : ZMod M) * ∑ k ∈ (range M).filter (fun k => ¬ 3 ∣ k), g ((k : ℕ) : ZMod M) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_filter] at ih ⊢
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have h : ∀ x ∈ range M,
        (if ¬ 3 ∣ M * c + x then g ((M * c + x : ℕ) : ZMod M) else 0) =
          if ¬ 3 ∣ x then g ((x : ℕ) : ZMod M) else 0 := by
      intro x _
      have hc : ((M * c + x : ℕ) : ZMod M) = ((x : ℕ) : ZMod M) := by
        push_cast
        simp
      simp only [Nat.dvd_add_right (h3.mul_right c), hc]
    rw [Finset.sum_congr rfl h, Finset.sum_filter]
    push_cast
    ring

/-- The `k < 3^(j+1)` prime to `3` are the units of `ZMod (3^(j+1))`. -/
theorem sum_units_eq_sum_filter (j : ℕ) [NeZero (3 ^ (j + 1))]
    (g : ZMod (3 ^ (j + 1)) → ZMod (3 ^ (j + 1))) :
    ∑ u : (ZMod (3 ^ (j + 1)))ˣ, g (u : ZMod (3 ^ (j + 1))) =
      ∑ k ∈ (range (3 ^ (j + 1))).filter (fun k => ¬ 3 ∣ k),
        g ((k : ℕ) : ZMod (3 ^ (j + 1))) := by
  refine Finset.sum_nbij (fun u => (u : ZMod (3 ^ (j + 1))).val) ?_ ?_ ?_ ?_
  · intro u _
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    have hc := ZMod.val_coe_unit_coprime u
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero j)) hc).symm
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective _ h)
  · intro k hk
    obtain ⟨hkM, h3k⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
    have hcop : Nat.Coprime k (3 ^ (j + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3k).symm
    refine ⟨ZMod.unitOfCoprime k hcop, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    simp only [ZMod.coe_unitOfCoprime]
    exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hkM)
  · intro u _
    simp only [ZMod.natCast_zmod_val]

theorem totient_three_pow (j : ℕ) :
    Nat.totient (3 ^ (j + 1)) - 2 + 2 = Nat.totient (3 ^ (j + 1)) := by
  rw [Nat.totient_prime_pow_succ Nat.prime_three j]
  have h : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ j = x at h ⊢
  omega

/-- Over the units of `ZMod (3^(j+1))` the sum of `u^(φ - 2) = u^(-2)` is the sum of the squares. -/
theorem sum_units_pow (j : ℕ) [NeZero (3 ^ (j + 1))] :
    ∑ u : (ZMod (3 ^ (j + 1)))ˣ, (u : ZMod (3 ^ (j + 1))) ^ (Nat.totient (3 ^ (j + 1)) - 2) =
      ∑ u : (ZMod (3 ^ (j + 1)))ˣ, (u : ZMod (3 ^ (j + 1))) ^ 2 := by
  have hterm : ∀ u : (ZMod (3 ^ (j + 1)))ˣ,
      (u : ZMod (3 ^ (j + 1))) ^ (Nat.totient (3 ^ (j + 1)) - 2) =
        ((u⁻¹ : (ZMod (3 ^ (j + 1)))ˣ) : ZMod (3 ^ (j + 1))) ^ 2 := by
    intro u
    have h1 : u ^ (Nat.totient (3 ^ (j + 1)) - 2) * u ^ 2 = 1 := by
      rw [← pow_add, totient_three_pow j]
      exact ZMod.pow_totient u
    have h2 : u ^ (Nat.totient (3 ^ (j + 1)) - 2) = u⁻¹ ^ 2 := by
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_left h1
    have h3 := congrArg Units.val h2
    rwa [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h3
  rw [Finset.sum_congr rfl (fun u _ => hterm u)]
  exact Equiv.sum_comp (Equiv.inv (ZMod (3 ^ (j + 1)))ˣ) (fun u => (u : ZMod (3 ^ (j + 1))) ^ 2)

/-- For `p = 3` the power sum is not `0` modulo `3^(j+1)`: it is `-3^j c`. -/
theorem dvd_sum_pow_filter_three (j c : ℕ) :
    3 ^ (j + 1) ∣ ∑ k ∈ (range (3 ^ (j + 1) * c)).filter (fun k => ¬ 3 ∣ k),
      k ^ (Nat.totient (3 ^ (j + 1)) - 2) + 3 ^ j * c := by
  have : NeZero (3 ^ (j + 1)) := ⟨by positivity⟩
  have hM0 : (3 : ZMod (3 ^ (j + 1))) ^ (j + 1) = 0 := by
    have := ZMod.natCast_self (3 ^ (j + 1))
    push_cast at this
    exact this
  have hsq := sum_sq_filter (3 ^ j)
  rw [← pow_succ'] at hsq
  have hsq' := congrArg (Nat.cast : ℕ → ZMod (3 ^ (j + 1))) hsq
  push_cast at hsq'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [sum_filter_range_mul (3 ^ (j + 1)) c (dvd_pow_self 3 (Nat.succ_ne_zero j))
      (fun x => x ^ (Nat.totient (3 ^ (j + 1)) - 2)),
    ← sum_units_eq_sum_filter j (fun x => x ^ (Nat.totient (3 ^ (j + 1)) - 2)),
    sum_units_pow j, sum_units_eq_sum_filter j (fun x => x ^ 2)]
  linear_combination (c : ZMod (3 ^ (j + 1))) * hsq' +
    (2 * (c : ZMod (3 ^ (j + 1))) * ((3 : ZMod (3 ^ (j + 1))) ^ j) ^ 2) * hM0

/-- The shifted product `Q = ∏ (N + k)` equals `F (1 + 9 m^3)`, `F = ∏ k`, modulo `M^3`, over the
`k < N` prime to `3`, where `M = 3^(j+1)`, `N = M c = 3m`. -/
theorem prod_shift_modEq_three (j c M N m : ℕ) (hM : M = 3 ^ (j + 1)) (hN : N = M * c)
    (hm : m = 3 ^ j * c) :
    ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N + k) ≡
      (∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), k) * (1 + 9 * m ^ 3) [MOD M ^ 3] := by
  have h3N : 3 ∣ N := by
    rw [hN, hM]
    exact (dvd_pow_self 3 (Nat.succ_ne_zero j)).mul_right c
  have hN3 : N = 3 * m := by
    rw [hN, hM, hm]
    ring
  have hφ : Nat.totient M - 2 + 2 = Nat.totient M := by
    rw [hM]
    exact totient_three_pow j
  have hM3 : ((M : ℕ) : ZMod (M ^ 3)) ^ 3 = 0 := by
    have := ZMod.natCast_self (M ^ 3)
    push_cast at this
    exact this
  have hNc : ((N : ℕ) : ZMod (M ^ 3)) = (M : ZMod (M ^ 3)) * (c : ZMod (M ^ 3)) := by
    rw [hN]
    push_cast
    rfl
  have hNm : ((N : ℕ) : ZMod (M ^ 3)) = 3 * (m : ZMod (M ^ 3)) := by
    rw [hN3]
    push_cast
    rfl
  have hεN : 2 * (N : ZMod (M ^ 3)) ^ 2 * (N : ZMod (M ^ 3)) = 0 := by
    rw [hNc]
    linear_combination (2 * (c : ZMod (M ^ 3)) ^ 3) * hM3
  have hεM : 2 * (N : ZMod (M ^ 3)) ^ 2 * (M : ZMod (M ^ 3)) = 0 := by
    rw [hNc]
    linear_combination (2 * (c : ZMod (M ^ 3)) ^ 2) * hM3
  have hεε : 2 * (N : ZMod (M ^ 3)) ^ 2 * (2 * (N : ZMod (M ^ 3)) ^ 2) = 0 := by
    rw [hNc]
    linear_combination (4 * (M : ZMod (M ^ 3)) * (c : ZMod (M ^ 3)) ^ 4) * hM3
  have hN4 : (N : ZMod (M ^ 3)) ^ 4 = 0 := by
    rw [hNc]
    linear_combination ((M : ZMod (M ^ 3)) * (c : ZMod (M ^ 3)) ^ 4) * hM3
  have hterm : ∀ k ∈ (range N).filter (fun k => ¬ 3 ∣ k),
      ((N + k : ℕ) : ZMod (M ^ 3)) * ((N + (N - k) : ℕ) : ZMod (M ^ 3)) =
      ((k : ℕ) : ZMod (M ^ 3)) * ((N - k : ℕ) : ZMod (M ^ 3)) *
        (1 - 2 * (N : ZMod (M ^ 3)) ^ 2 *
          ((k : ℕ) : ZMod (M ^ 3)) ^ (Nat.totient M - 2)) := by
    intro k hk
    obtain ⟨hkN, hpk⟩ := Finset.mem_filter.1 hk
    have hkN' := (Finset.mem_range.1 hkN).le
    have hcop : Nat.Coprime k M := by
      rw [hM]
      exact Nat.Coprime.pow_right _
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hpk).symm
    have h1 : k ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hpk (dvd_zero 3))
    have hle : 1 ≤ k ^ Nat.totient M := Nat.one_le_pow _ _ hk0
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).1 h1.symm
    have h3 : k ^ (Nat.totient M - 2 + 2) = 1 + M * t := by
      rw [hφ]
      omega
    have h4 : (k : ZMod (M ^ 3)) ^ (Nat.totient M - 2 + 2) =
        1 + (M : ZMod (M ^ 3)) * (t : ZMod (M ^ 3)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (M ^ 3)) h3
      push_cast at this
      exact this
    push_cast [Nat.cast_sub hkN']
    linear_combination (-(2 * (N : ZMod (M ^ 3)) ^ 2)) * h4 - (t : ZMod (M ^ 3)) * hεM +
      (k : ZMod (M ^ 3)) ^ (Nat.totient M - 2 + 1) * hεN
  obtain ⟨t, ht⟩ : M ∣ ∑ k ∈ (range N).filter (fun k => ¬ 3 ∣ k),
      k ^ (Nat.totient M - 2) + m := by
    rw [hN, hM, hm]
    exact dvd_sum_pow_filter_three j c
  have e2 : ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k),
      (1 - 2 * (N : ZMod (M ^ 3)) ^ 2 * ((k : ℕ) : ZMod (M ^ 3)) ^ (Nat.totient M - 2)) =
      1 + 2 * (N : ZMod (M ^ 3)) ^ 2 * (m : ZMod (M ^ 3)) := by
    rw [prod_one_sub_of_sq_zero (2 * (N : ZMod (M ^ 3)) ^ 2) hεε]
    have hs : (∑ k ∈ (range N).filter (fun k => ¬ 3 ∣ k),
        ((k : ℕ) : ZMod (M ^ 3)) ^ (Nat.totient M - 2)) + (m : ZMod (M ^ 3)) =
        (M : ZMod (M ^ 3)) * (t : ZMod (M ^ 3)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (M ^ 3)) ht
      push_cast at this
      exact this
    linear_combination (-(2 * (N : ZMod (M ^ 3)) ^ 2)) * hs - (t : ZMod (M ^ 3)) * hεM
  have hQ' : ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N + (N - k)) =
      ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N + k) :=
    prod_filter_reflect 3 N h3N (fun k => N + k)
  have hF' : ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N - k) =
      ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), k :=
    prod_filter_reflect 3 N h3N (fun k => k)
  have hsq : ((∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N + k) : ℕ) : ZMod (M ^ 3)) ^ 2 =
      (((∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), k : ℕ) : ZMod (M ^ 3)) *
        (1 + 9 * (m : ZMod (M ^ 3)) ^ 3)) ^ 2 := by
    have e1 : ((∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N + k) : ℕ) : ZMod (M ^ 3)) ^ 2 =
        ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k),
          (((N + k : ℕ) : ZMod (M ^ 3)) * ((N + (N - k) : ℕ) : ZMod (M ^ 3))) := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hQ', sq]
    rw [e1, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Nat.cast_prod, ← Nat.cast_prod, hF', e2]
    generalize ((∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), k : ℕ) : ZMod (M ^ 3)) = F
    linear_combination
      (F ^ 2 * (2 * (m : ZMod (M ^ 3)) * ((N : ZMod (M ^ 3)) + 3 * (m : ZMod (M ^ 3))) +
        (m : ZMod (M ^ 3)) ^ 2 * ((N : ZMod (M ^ 3)) + 3 * (m : ZMod (M ^ 3))) *
          ((N : ZMod (M ^ 3)) ^ 2 + 9 * (m : ZMod (M ^ 3)) ^ 2))) * hNm -
      (F ^ 2 * (m : ZMod (M ^ 3)) ^ 2) * hN4
  have hFnd := not_dvd_prod_filter 3 Nat.prime_three N
  have hQF : ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N + k) ≡
      ∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), k [MOD 3] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hN0 : ((N : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff N 3).2 h3N
    push_cast
    simp [hN0]
  generalize (∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), (N + k)) = Q at *
  generalize (∏ k ∈ (range N).filter (fun k => ¬ 3 ∣ k), k) = F at *
  have hXF : F * (1 + 9 * m ^ 3) ≡ F [MOD 3] := by
    rw [Nat.ModEq, show F * (1 + 9 * m ^ 3) = F + 3 * (3 * F * m ^ 3) by ring,
      Nat.add_mul_mod_self_left]
  have hnd : ¬ 3 ∣ Q + F * (1 + 9 * m ^ 3) := by
    intro h
    have h2F : 3 ∣ F + F :=
      Nat.modEq_zero_iff_dvd.1 ((hQF.add hXF).symm.trans (Nat.modEq_zero_iff_dvd.2 h))
    rw [← two_mul] at h2F
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h2F with h | h
    · omega
    · exact hFnd h
  have hunit : IsUnit ((Q + F * (1 + 9 * m ^ 3) : ℕ) : ZMod (M ^ 3)) := by
    rw [ZMod.isUnit_iff_coprime, hM]
    exact Nat.Coprime.pow_right 3 (Nat.Coprime.pow_right (j + 1)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hnd).symm)
  have hz : (Q : ZMod (M ^ 3)) - (F : ZMod (M ^ 3)) * (1 + 9 * (m : ZMod (M ^ 3)) ^ 3) = 0 := by
    have h : ((Q + F * (1 + 9 * m ^ 3) : ℕ) : ZMod (M ^ 3)) *
        ((Q : ZMod (M ^ 3)) - (F : ZMod (M ^ 3)) * (1 + 9 * (m : ZMod (M ^ 3)) ^ 3)) =
        ((Q + F * (1 + 9 * m ^ 3) : ℕ) : ZMod (M ^ 3)) * 0 := by
      push_cast
      linear_combination hsq
    exact hunit.mul_left_cancel h
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact sub_eq_zero.1 hz

end OMA.ThreeAdicJacobsthal

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1.H1 := by
  intro j c
  have hsh := OMA.ThreeAdicJacobsthal.prod_shift_modEq_three j c (3 ^ (j + 1))
    (3 ^ (j + 1) * c) (3 ^ j * c) rfl rfl rfl
  have hFnd := OMA.R_oeis_a246133_R1_H2_R1.not_dvd_prod_filter 3 Nat.prime_three
    (3 ^ (j + 1) * c)
  have hid : Nat.centralBinom (3 ^ (j + 1) * c) *
      ∏ k ∈ (Finset.range (3 ^ (j + 1) * c)).filter (fun k => ¬ 3 ∣ k), k =
      Nat.centralBinom (3 ^ j * c) *
        ∏ k ∈ (Finset.range (3 ^ (j + 1) * c)).filter (fun k => ¬ 3 ∣ k),
          (3 ^ (j + 1) * c + k) := by
    have h := OMA.R_oeis_a246133_R1_H2_R1.cb_mul_prod 2 (3 ^ j * c)
    rw [show (2 + 1) * (3 ^ j * c) = 3 ^ (j + 1) * c by ring] at h
    exact h
  have hcop : Nat.gcd ((3 ^ (j + 1)) ^ 3)
      (∏ k ∈ (Finset.range (3 ^ (j + 1) * c)).filter (fun k => ¬ 3 ∣ k), k) = 1 :=
    Nat.Coprime.pow_left 3 (Nat.Coprime.pow_left (j + 1)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hFnd))
  refine Nat.ModEq.cancel_right_of_coprime hcop ?_
  rw [hid]
  generalize (∏ k ∈ (Finset.range (3 ^ (j + 1) * c)).filter (fun k => ¬ 3 ∣ k), k) = F at *
  generalize (∏ k ∈ (Finset.range (3 ^ (j + 1) * c)).filter (fun k => ¬ 3 ∣ k),
    (3 ^ (j + 1) * c + k)) = Q at *
  calc Nat.centralBinom (3 ^ j * c) * Q
      ≡ Nat.centralBinom (3 ^ j * c) * (F * (1 + 9 * (3 ^ j * c) ^ 3)) [MOD (3 ^ (j + 1)) ^ 3] :=
        Nat.ModEq.mul_left _ hsh
    _ = Nat.centralBinom (3 ^ j * c) * (1 + 9 * (3 ^ j * c) ^ 3) * F := by ring
