import OMAStatements.S_arxiv_2008_01368
import Mathlib

/-!
Proof. Lemma 2 of the paper: 𝐏(x) ≤ x/2 for x ≥ 2 (Bertrand's postulate gives a prime in
(⌊x/2⌋, x]), and 𝐏(x) ≥ 1 for x ≥ 1. So the orbit reaches 1 and 2^(T(x)−1) ≤ x; on powers of
two 𝐏(2ᵏ) = 2ᵏ⁻¹, which gives the equality case. For Theorem 8, the numbers (m!)² + k with
2 ≤ k ≤ m are not prime powers (k² divides (m!)²), so every x ≥ 1 that is neither 1 nor a prime
power has a preimage y = q((m!)² + 1) + x (m = x + 1) that is again neither, and the settling
time grows by one along such a chain.
-/

namespace OMA.Proof_arxiv_2008_01368

open OMA.S_arxiv_2008_01368 Classical

theorem good_one : Good 1 := Or.inl rfl

theorem q_le (x : ℕ) : q x ≤ x := Nat.findGreatest_le x

theorem q_good {x : ℕ} (hx : 1 ≤ x) : Good (q x) := Nat.findGreatest_spec hx good_one

theorem q_max {x y : ℕ} (h1 : q x < y) (h2 : y ≤ x) : ¬ Good y :=
  Nat.findGreatest_is_greatest h1 h2

theorem P_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ P x := by
  unfold P
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos x)
  · have hq : q x ≠ x := fun h => by
      have := q_good hx
      rw [h] at this
      rcases this with h' | h'
      · exact h1 h'
      · exact h2 h'
    have := q_le x
    omega

/-- Lemma 2: `𝐏(x) ≤ x / 2` for `x ≥ 2`. -/
theorem P_le_half {x : ℕ} (hx : 2 ≤ x) : P x ≤ x / 2 := by
  unfold P
  split_ifs with h1 h2
  · omega
  · exact Nat.div_le_div_left (Nat.Prime.two_le (Nat.minFac_prime (by omega))) (by norm_num)
  · obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
    have hpx : p ≤ x := by omega
    have hgood : Good p := Or.inr hp.isPrimePow
    have : p ≤ q x := by
      by_contra hcon
      exact q_max (by omega) hpx hgood
    omega

theorem P_lt {x : ℕ} (hx : 2 ≤ x) : P x < x := by
  have := P_le_half hx
  omega

theorem reaches_one : ∀ x : ℕ, 1 ≤ x → ∃ m, P^[m] x = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases h1 : x = 1
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨m, hm⟩ := ih (P x) (P_lt (by omega)) (P_pos hx)
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

theorem iter_pos {x : ℕ} (hx : 1 ≤ x) : ∀ m, 1 ≤ P^[m] x := by
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact P_pos ih

/-- `2 ^ m * P^[m] x ≤ x` as long as the orbit has not reached 1 before step `m`. -/
theorem pow_mul_iter_le {x : ℕ} (hx : 1 ≤ x) :
    ∀ m, (∀ j < m, P^[j] x ≠ 1) → 2 ^ m * P^[m] x ≤ x := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have hne := h m (by omega)
    have hge := iter_pos hx m
    have hhalf := P_le_half (x := P^[m] x) (by omega)
    rw [Function.iterate_succ_apply', pow_succ]
    calc 2 ^ m * 2 * P (P^[m] x) ≤ 2 ^ m * (2 * (P^[m] x / 2)) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hhalf)
      _ ≤ 2 ^ m * P^[m] x := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ x := h1

theorem T_bound {x : ℕ} (hx : 1 ≤ x) : 2 ^ (T x - 1) ≤ x := by
  have hne : ({m | P^[m] x = 1} : Set ℕ).Nonempty := reaches_one x hx
  have hmem : P^[sInf {m | P^[m] x = 1}] x = 1 := Nat.sInf_mem hne
  have hmin : ∀ j < sInf {m | P^[m] x = 1}, P^[j] x ≠ 1 := fun j hj h =>
    Nat.notMem_of_lt_sInf hj h
  have := pow_mul_iter_le hx _ hmin
  rw [hmem, mul_one] at this
  simpa [T] using this

theorem P_two_pow (k : ℕ) : P (2 ^ (k + 1)) = 2 ^ k := by
  unfold P
  have h1 : 2 ^ (k + 1) ≠ 1 := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : IsPrimePow (2 ^ (k + 1)) := (Nat.prime_two.isPrimePow).pow (by omega)
  rw [if_neg h1, if_pos h2]
  have hmf : (2 ^ (k + 1)).minFac = 2 := by
    rw [Nat.minFac_eq_two_iff]; exact dvd_pow_self 2 (by omega)
  rw [hmf, pow_succ, Nat.mul_div_cancel _ (by norm_num)]

theorem iter_two_pow (m : ℕ) : ∀ j ≤ m, P^[j] (2 ^ m) = 2 ^ (m - j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have : m - j = (m - (j + 1)) + 1 := by omega
    rw [this, P_two_pow]

theorem T_two_pow (m : ℕ) : T (2 ^ m) = m + 1 := by
  have hx : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hb := T_bound hx
  have hle : T (2 ^ m) - 1 ≤ m := (Nat.pow_le_pow_iff_right (by norm_num)).1 hb
  have hm : P^[m] (2 ^ m) = 1 := by rw [iter_two_pow m m le_rfl]; simp
  have hs : sInf {j | P^[j] (2 ^ m) = 1} ≤ m := Nat.sInf_le hm
  have hne : ({j | P^[j] (2 ^ m) = 1} : Set ℕ).Nonempty := ⟨m, hm⟩
  have hmem : P^[sInf {j | P^[j] (2 ^ m) = 1}] (2 ^ m) = 1 := Nat.sInf_mem hne
  rw [iter_two_pow m _ hs] at hmem
  have : m - sInf {j | P^[j] (2 ^ m) = 1} = 0 := by
    by_contra hc
    have : 2 ≤ 2 ^ (m - sInf {j | P^[j] (2 ^ m) = 1}) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold T
  omega

theorem part1 (x : ℕ) (hx : 1 ≤ x) : (T x : ℝ) ≤ Real.logb 2 x + 1 ∧
    ((T x : ℝ) = Real.logb 2 x + 1 ↔ ∃ m : ℕ, x = 2 ^ m) := by
  have hb := T_bound hx
  have hT1 : 1 ≤ T x := by unfold T; omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hlog : ((T x - 1 : ℕ) : ℝ) ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hxpos, Real.rpow_natCast]
    exact_mod_cast hb
  have hcast : ((T x - 1 : ℕ) : ℝ) = (T x : ℝ) - 1 := by
    rw [Nat.cast_sub hT1]; simp
  refine ⟨by linarith, ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨T x - 1, ?_⟩
    have hl : Real.logb 2 x = ((T x - 1 : ℕ) : ℝ) := by linarith
    have : (x : ℝ) = 2 ^ ((T x - 1 : ℕ) : ℝ) := by
      rw [← hl, Real.rpow_logb (by norm_num) (by norm_num) hxpos]
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    rw [T_two_pow]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring

/-- `(m!)² + k` is not a prime power for `2 ≤ k ≤ m`. -/
theorem gap (m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) : ¬ IsPrimePow ((m.factorial) ^ 2 + k) := by
  rintro ⟨p, a, hp, ha, hpa⟩
  rw [← Nat.prime_iff] at hp
  have hkf : k ∣ m.factorial := Nat.dvd_factorial (by omega) hkm
  obtain ⟨c, hc⟩ : k ^ 2 ∣ m.factorial ^ 2 := pow_dvd_pow_of_dvd hkf 2
  have hfpos : 0 < m.factorial := Nat.factorial_pos m
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc
      have : 0 < m.factorial ^ 2 := by positivity
      omega
    · exact h
  have hsum : m.factorial ^ 2 + k = k * (k * c + 1) := by rw [hc]; ring
  have hkdvd : k ∣ p ^ a := by rw [hpa, hsum]; exact dvd_mul_right _ _
  obtain ⟨b, hba, hkb⟩ := (Nat.dvd_prime_pow hp).1 hkdvd
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, pow_zero] at hkb; omega
    · exact h
  have hpb : 0 < p ^ b := pow_pos hp.pos b
  have heq : p ^ b * (p ^ b * c + 1) = p ^ b * p ^ (a - b) := by
    rw [← pow_add, Nat.add_sub_cancel' hba, ← hkb, ← hsum, ← hpa]
  have heq' : p ^ b * c + 1 = p ^ (a - b) := Nat.eq_of_mul_eq_mul_left hpb heq
  rcases Nat.eq_zero_or_pos (a - b) with h | h
  · rw [h, pow_zero] at heq'
    have : 0 < p ^ b * c := Nat.mul_pos hpb hcpos
    omega
  · have h1 : p ∣ p ^ (a - b) := dvd_pow_self p (by omega)
    have h2 : p ∣ p ^ b * c := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) c
    rw [← heq'] at h1
    have := (Nat.dvd_add_right h2).1 h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- Every `x ≥ 1` has a preimage under `𝐏` outside `{1} ∪ {prime powers}`. -/
theorem preimage (x : ℕ) (hx : 1 ≤ x) : ∃ y, ¬ Good y ∧ P y = x := by
  set M := (x + 1).factorial ^ 2 with hM
  have hMpos : 0 < M := by positivity
  set q1 := q (M + 1) with hq1
  have hq1good : Good q1 := q_good (by omega)
  have hq1le : q1 ≤ M + 1 := q_le _
  have hq1pos : 1 ≤ q1 := by
    rcases hq1good with h | h
    · omega
    · exact h.one_lt.le
  -- no element of {1} ∪ {prime powers} in (q1, M + x + 1]
  have hfree : ∀ z, q1 < z → z ≤ M + 1 + x → ¬ Good z := by
    intro z hz1 hz2
    by_cases hz : z ≤ M + 1
    · exact q_max hz1 hz
    · rintro (h | h)
      · omega
      · obtain ⟨k, hk⟩ : ∃ k, z = M + k := ⟨z - M, by omega⟩
        rw [hk] at h
        exact gap (x + 1) k (by omega) (by omega) h
  refine ⟨q1 + x, hfree _ (by omega) (by omega), ?_⟩
  have hng := hfree (q1 + x) (by omega) (by omega)
  have hqy : q (q1 + x) = q1 := by
    unfold q
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, fun _ => hq1good, fun z hz1 hz2 => hfree z hz1 (by omega)⟩
  unfold P
  have h1 : q1 + x ≠ 1 := by omega
  have h2 : ¬ IsPrimePow (q1 + x) := fun h => hng (Or.inr h)
  rw [if_neg h1, if_neg h2, hqy]
  omega

theorem S_ge {x : ℕ} (hx : 1 ≤ x) (k : ℕ) (h : ∀ m < k, ¬ Good (P^[m] x)) : k + 1 ≤ S x := by
  have hne : ({m | Good (P^[m] x)} : Set ℕ).Nonempty := by
    obtain ⟨m, hm⟩ := reaches_one x hx
    exact ⟨m, Or.inl hm⟩
  have : k ≤ sInf {m | Good (P^[m] x)} :=
    le_csInf hne (fun m hm => by
      by_contra hc
      exact h m (by omega) hm)
  unfold S
  omega

theorem chain : ∀ k : ℕ, ∃ x, 1 ≤ x ∧ ∀ m < k, ¬ Good (P^[m] x) := by
  intro k
  induction k with
  | zero => exact ⟨1, le_rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨x, hx, hk⟩ := ih
    obtain ⟨y, hy, hPy⟩ := preimage x hx
    have hy1 : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · exfalso
        rw [h] at hPy
        unfold P q at hPy
        simp at hPy
        omega
      · exact h
    refine ⟨y, hy1, fun m hm => ?_⟩
    rcases m with _ | m
    · simpa using hy
    · rw [Function.iterate_succ_apply, hPy]
      exact hk m (by omega)

theorem main_proof :
    (∀ x : ℕ, 1 ≤ x → (T x : ℝ) ≤ Real.logb 2 x + 1 ∧
      ((T x : ℝ) = Real.logb 2 x + 1 ↔ ∃ m : ℕ, x = 2 ^ m)) ∧
    ∀ B : ℕ, ∃ x : ℕ, B ≤ S x := by
  refine ⟨part1, fun B => ?_⟩
  obtain ⟨x, hx, hk⟩ := chain B
  exact ⟨x, by have := S_ge hx B hk; omega⟩

end OMA.Proof_arxiv_2008_01368

open OMA.Proof_arxiv_2008_01368 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01368.main := main_proof
