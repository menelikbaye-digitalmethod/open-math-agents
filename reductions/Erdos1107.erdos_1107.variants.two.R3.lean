import FormalConjectures.ErdosProblems.«1107»

-- Reduction Erdos1107.erdos_1107.variants.two.R3 of Erdős Problem 1107 — two
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is Legendre's three-square theorem (sufficiency direction).
-- H2 is the ternary local-global step (Blomer 2004, Heath-Brown 1988) for the single family of forms
-- q^3 x^2 + y^2 + z^2, with q one of the first log_2 n + 1 primes that are 7 mod 8, and only n = 7 mod 8.
-- For such q and n the form is primitively soluble mod 8 and mod every odd prime when q does not divide n,
-- so H2 is an instance of the uniform ternary theorem. Proved here: the choice of q (Dirichlet in Mathlib
-- plus a counting argument over prime factors), and every n not 7 mod 8 (via Legendre, as in R2;
-- n = 4^a (8b+7) with a >= 1 is (2x)^2 + (2y)^2 + 2^3 z^2).

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R3

open Filter

-- Legendre's three-square theorem (sufficiency direction).
def H1 : Prop :=
  ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n

-- Uniform ternary local-global step: for large n = 7 mod 8 and q the k-th prime that is 7 mod 8,
-- with k at most log_2 n and q not dividing n, n is represented by q^3 x^2 + y^2 + z^2.
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 8 = 7 → ∀ k : ℕ, k ≤ Nat.log 2 n →
    ¬ Nat.nth (fun p => p.Prime ∧ p % 8 = 7) k ∣ n →
    ∃ x y z : ℕ, (Nat.nth (fun p => p.Prime ∧ p % 8 = 7) k) ^ 3 * x ^ 2 + y ^ 2 + z ^ 2 = n

lemma full_sq (x : ℕ) : Nat.Full 2 (x ^ 2) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow h.2.1) 2

lemma full_mul {a b : ℕ} (ha : Nat.Full 2 a) (hb : Nat.Full 2 b) : Nat.Full 2 (a * b) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  rcases a.eq_zero_or_pos with rfl | ha0
  · simp
  rcases b.eq_zero_or_pos with rfl | hb0
  · simp
  rcases h.1.dvd_mul.mp h.2.1 with hd | hd
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨h.1, hd, ha0.ne'⟩)) _
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨h.1, hd, hb0.ne'⟩)) _

lemma full_cube_mul_sq (q x : ℕ) : Nat.Full 2 (q ^ 3 * x ^ 2) := by
  have hq : Nat.Full 2 (q ^ 3) := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact (pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow h.2.1) 2).trans (pow_dvd_pow q (by norm_num))
  exact full_mul hq (full_sq x)

lemma of_three {a b c n : ℕ} (ha : Nat.Full 2 a) (hb : Nat.Full 2 b) (hc : Nat.Full 2 c)
    (h : a + b + c = n) : Erdos1107.SumOfRPowerful 2 n := by
  refine ⟨[a, b, c], by simp, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · simp [← h, add_assoc]

-- 2 * 4^k * m (m odd) is never of the form 4^c (8d+7): odd versus even 2-adic valuation.
lemma not_exc (k m : ℕ) (hm : m % 2 = 1) : ∀ c d : ℕ, 2 * 4 ^ k * m ≠ 4 ^ c * (8 * d + 7) := by
  induction k with
  | zero =>
    intro c d h
    rcases c with _ | c
    · simp only [pow_zero, mul_one, one_mul] at h; omega
    · have h' : 2 * m = 4 * (4 ^ c * (8 * d + 7)) := by rw [pow_succ] at h; linarith
      omega
  | succ k ih =>
    intro c d h
    rcases c with _ | c
    · have h' : 2 * (4 * (4 ^ k * m)) = 8 * d + 7 := by rw [pow_succ] at h; linarith
      omega
    · apply ih c d
      have h' : 4 * (2 * 4 ^ k * m) = 4 * (4 ^ c * (8 * d + 7)) := by
        rw [pow_succ, pow_succ] at h; linarith
      omega

lemma inf7 : (Set.ofPred fun p : ℕ => p.Prime ∧ p % 8 = 7).Infinite := by
  have h := Nat.infinite_setOfPred_prime_and_eq_mod (q := 8) (a := 7) (by decide)
  refine h.mono ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  refine ⟨h1, ?_⟩
  have h3 : ((p % 8 : ℕ) : ZMod 8) = 7 := by rw [ZMod.natCast_mod]; exact h2
  have hlt : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : p % 8 <;> first | rfl | (exact absurd h3 (by decide))

lemma exists_nondvd (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, k ≤ Nat.log 2 n ∧
    ¬ Nat.nth (fun p => p.Prime ∧ p % 8 = 7) k ∣ n := by
  by_contra! h
  set P : ℕ → Prop := fun p => p.Prime ∧ p % 8 = 7
  set S : Finset ℕ := (Finset.range (Nat.log 2 n + 1)).image (Nat.nth P)
  have hcard : S.card = Nat.log 2 n + 1 := by
    rw [Finset.card_image_of_injective _ (Nat.nth_injective inf7), Finset.card_range]
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.nth_mem_of_infinite inf7 k).1,
      h k (by simpa [Nat.lt_succ_iff] using hk), hn.ne'⟩
  have hprod : (∏ p ∈ S, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans n.prod_primeFactors_dvd
  have hge : 2 ^ S.card ≤ ∏ p ∈ S, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (hsub hp)).two_le
  have hle := Nat.le_of_dvd hn hprod
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [hcard] at hge
  omega

theorem main : H1 → H2 → type_of% @Erdos1107.erdos_1107.variants.two := by
  intro legendre hb
  filter_upwards [hb] with n hn
  by_cases hexc : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)
  · obtain ⟨x, y, z, h⟩ := legendre n hexc
    exact of_three (full_sq x) (full_sq y) (full_sq z) h
  push Not at hexc
  obtain ⟨a, b, rfl⟩ := hexc
  rcases a with _ | a
  · obtain ⟨k, hk, hnd⟩ := exists_nondvd (4 ^ 0 * (8 * b + 7)) (by norm_num)
    obtain ⟨x, y, z, h⟩ := hn (by simp only [pow_zero, one_mul]; omega) k hk hnd
    exact of_three (full_cube_mul_sq _ x) (full_sq y) (full_sq z) h
  · obtain ⟨x, y, z, h⟩ := legendre (2 * 4 ^ a * (8 * b + 7)) (not_exc a _ (by omega))
    -- two of x, y, z have the same parity
    have key : ∃ u v w : ℕ, u ^ 2 + v ^ 2 + 2 * w ^ 2 = 4 ^ a * (8 * b + 7) := by
      have hpar : ∀ s t r : ℕ, s ^ 2 + t ^ 2 + r ^ 2 = 2 * 4 ^ a * (8 * b + 7) → s % 2 = t % 2 →
          ∃ u v w : ℕ, u ^ 2 + v ^ 2 + 2 * w ^ 2 = 4 ^ a * (8 * b + 7) := by
        intro s t r hst hp
        wlog hle : t ≤ s generalizing s t
        · exact this t s (by linarith) hp.symm (by omega)
        obtain ⟨e, he⟩ : ∃ e, s + t = 2 * e := ⟨(s + t) / 2, by omega⟩
        obtain ⟨f, hf⟩ : ∃ f, s - t = 2 * f := ⟨(s - t) / 2, by omega⟩
        have hs : s = e + f := by omega
        have ht : t = e - f := by omega
        have hfe : f ≤ e := by omega
        obtain ⟨g, rfl⟩ : ∃ g, e = f + g := ⟨e - f, by omega⟩
        subst hs; rw [ht] at hst
        simp only [Nat.add_sub_cancel_left] at hst
        -- (2f+g)^2 + g^2 + r^2 = 2N, so r is even
        have hr : r % 2 = 0 := by
          have h2 : (r ^ 2) % 2 = 0 := by
            have : (f + g + f) ^ 2 + g ^ 2 + r ^ 2 = 2 * ((f + g) ^ 2 + f ^ 2) + r ^ 2 := by ring
            have hh : 2 * ((f + g) ^ 2 + f ^ 2) + r ^ 2 = 2 * (4 ^ a * (8 * b + 7)) := by
              rw [← this, ← mul_assoc]; convert hst using 2
            omega
          rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
          · omega
          · subst hk; ring_nf at h2; omega
        obtain ⟨r', rfl⟩ : ∃ r', r = 2 * r' := ⟨r / 2, by omega⟩
        refine ⟨f + g, f, r', ?_⟩
        have : 2 * ((f + g) ^ 2 + f ^ 2 + 2 * r' ^ 2) = 2 * (4 ^ a * (8 * b + 7)) := by
          rw [← mul_assoc, ← hst]; ring
        omega
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
      all_goals first
        | exact hpar x y z h (by omega)
        | exact hpar x z y (by linarith) (by omega)
        | exact hpar y z x (by linarith) (by omega)
    obtain ⟨u, v, w, hk⟩ := key
    refine of_three (full_cube_mul_sq 2 w) (full_sq (2 * u)) (full_sq (2 * v)) ?_
    rw [pow_succ 4 a, mul_right_comm, ← hk]; ring

end OMA.R_Erdos1107_erdos_1107_variants_two_R3
