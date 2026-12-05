import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @Raimo33
--
-- Un-peels all three kernels (p in {5, 11, 17}) into the unified balance
--   (2^(w2(Q)+7) + 1) * prod(x+1) = 2^w2(Q) * 243 * prod(x)
-- with w3(Q) = 4 and a = w2(Q) + 7 >= 9 odd.
-- A single Graham weight contraction with beta tuned on
--   5 -> 19 -> 37 -> 73, 7 -> 13, 11 -> 43, 17 -> 67, 31 -> 61, 127
-- together with a 2^11 Mersenne telescoping tail (512/511) and uniform 3-terminal bound
-- beta(t) <= (71/70)^v3(t+1) outside {5, 11, 17, 47} proves unconditionally:
--   (1) 5 in Q,  (2) 7 in Q,  (3) 11 in Q or 17 in Q.
-- Peeling these forced primes splits H3 into three sharper subgoals:
--   H1: 5, 7, 11, 17 peeled (no factors of 3 left in R, C = 19635, shift 14);
--   H2: 5, 7, 11 peeled, 17 notin R (w3(R) = 2, C = 10395, shift 13);
--   H3: 5, 7, 17 peeled, 11 notin R (w3(R) = 1, C = 5355, shift 12).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- H1: 5, 7, 11, 17 all peeled out; no element of R has 3 | x + 1.
def H1 : Prop :=
  ∃ B : ℕ, ∀ R : Finset ℕ,
    (∀ x ∈ R, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ)) →
    Odd ((∑ x ∈ R, (x + 1).factorization 2) + 14) →
    ((∑ x ∈ R, (x + 1).factorization 2) + 14).factorization 3 = 0 →
    (∀ x ∈ R, ¬ 3 ∣ x + 1) →
    (2 ^ ((∑ x ∈ R, (x + 1).factorization 2) + 14) + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (∑ x ∈ R, (x + 1).factorization 2) * 19635 * (∏ x ∈ R, x) →
    (∑ x ∈ R, (x + 1).factorization 2) + 14 ≤ B

-- H2: 5, 7, 11 peeled out, 17 not in R, remaining 3-weight is 2.
def H2 : Prop :=
  ∃ B : ℕ, ∀ R : Finset ℕ,
    (∀ x ∈ R, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ)) →
    Odd ((∑ x ∈ R, (x + 1).factorization 2) + 13) →
    ((∑ x ∈ R, (x + 1).factorization 2) + 13).factorization 3 = 0 →
    (∑ x ∈ R, (x + 1).factorization 3) = 2 →
    (2 ^ ((∑ x ∈ R, (x + 1).factorization 2) + 13) + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (∑ x ∈ R, (x + 1).factorization 2) * 10395 * (∏ x ∈ R, x) →
    (∑ x ∈ R, (x + 1).factorization 2) + 13 ≤ B

-- H3: 5, 7, 17 peeled out, 11 not in R, remaining 3-weight is 1.
def H3 : Prop :=
  ∃ B : ℕ, ∀ R : Finset ℕ,
    (∀ x ∈ R, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ)) →
    Odd ((∑ x ∈ R, (x + 1).factorization 2) + 12) →
    ((∑ x ∈ R, (x + 1).factorization 2) + 12).factorization 3 = 0 →
    (∑ x ∈ R, (x + 1).factorization 3) = 1 →
    (2 ^ ((∑ x ∈ R, (x + 1).factorization 2) + 12) + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (∑ x ∈ R, (x + 1).factorization 2) * 5355 * (∏ x ∈ R, x) →
    (∑ x ∈ R, (x + 1).factorization 2) + 12 ≤ B

-- Section 1. Elementary arithmetic, parent bounds, and Graham weight contraction.

lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : n = a * b) : ¬ n.Prime :=
  h ▸ Nat.not_prime_mul (by omega) (by omega)

private lemma val_eq {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hlo : p ^ k ∣ n) (hhi : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have lo := (hp.pow_dvd_iff_le_factorization hn).mp hlo
  have hi : ¬ k + 1 ≤ n.factorization p := fun h => hhi ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private lemma v2_6 : (5 + 1 : ℕ).factorization 2 = 1 :=
  val_eq (by decide) Nat.prime_two (by decide) (by decide)
private lemma v3_6 : (5 + 1 : ℕ).factorization 3 = 1 :=
  val_eq (by decide) Nat.prime_three (by decide) (by decide)
private lemma v2_8 : (7 + 1 : ℕ).factorization 2 = 3 :=
  val_eq (by decide) Nat.prime_two (by decide) (by decide)
private lemma v3_8 : (7 + 1 : ℕ).factorization 3 = 0 :=
  val_eq (by decide) Nat.prime_three (by decide) (by decide)
private lemma v2_12 : (11 + 1 : ℕ).factorization 2 = 2 :=
  val_eq (by decide) Nat.prime_two (by decide) (by decide)
private lemma v3_12 : (11 + 1 : ℕ).factorization 3 = 1 :=
  val_eq (by decide) Nat.prime_three (by decide) (by decide)
private lemma v2_18 : (17 + 1 : ℕ).factorization 2 = 1 :=
  val_eq (by decide) Nat.prime_two (by decide) (by decide)
private lemma v3_18 : (17 + 1 : ℕ).factorization 3 = 2 :=
  val_eq (by decide) Nat.prime_three (by decide) (by decide)
private lemma v3_48 : (47 + 1 : ℕ).factorization 3 = 1 :=
  val_eq (by decide) Nat.prime_three (by decide) (by decide)

private lemma two_dvd_succ_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

private lemma two_mul_dvd_succ {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) : 2 * c ∣ p + 1 := by
  have h2 := two_dvd_succ_prime hp hp2
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd

private lemma B_anti_real {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℝ) + 1) / ((b : ℝ) - 1) ≤ ((a : ℝ) + 1) / ((a : ℝ) - 1) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma ratio_mul_B_le_B {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) (h2rp : 2 * r ≤ p + 1) :
    (((r : ℝ) + 1) / (r : ℝ)) * (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      ((r : ℝ) + 1) / ((r : ℝ) - 1) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h2rp' : 2 * (r : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h2rp
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

private lemma ratio_le_B_real {x : ℕ} (hx : 3 ≤ x) :
    ((x : ℝ) + 1) / (x : ℝ) ≤ ((x : ℝ) + 1) / ((x : ℝ) - 1) := by
  have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma unique_parent {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x))
    {r p₁ p₂ : ℕ} (hr : r ∈ Q) (hp₁ : p₁ ∈ Q) (hp₂ : p₂ ∈ Q)
    (hd₁ : r ∣ p₁ + 1) (hd₂ : r ∣ p₂ + 1) : p₁ = p₂ := by
  by_contra hne
  have hrp : r.Prime := (hQ r hr).1
  have hr2 : r ≠ 2 := fun h => (hQ r hr).2 (by simp [h])
  have hr3 : r ≠ 3 := fun h => (hQ r hr).2 (by simp [h])
  have hp₂e : p₂ ∈ Q.erase p₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂⟩
  have hprod_succ : (p₁ + 1) * (p₂ + 1) ∣ ∏ x ∈ Q, (x + 1) := by
    rw [← Finset.mul_prod_erase Q (fun x => x + 1) hp₁,
        ← Finset.mul_prod_erase (Q.erase p₁) (fun x => x + 1) hp₂e]
    exact ⟨∏ x ∈ (Q.erase p₁).erase p₂, (x + 1), by ring⟩
  have hrr_lhs : r * r ∣ (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) :=
    ((mul_dvd_mul hd₁ hd₂).trans hprod_succ).mul_left _
  rw [hE, ← Finset.mul_prod_erase Q (fun x => x) hr] at hrr_lhs
  have hrr_rhs : r * r ∣ r * (2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * ∏ x ∈ Q.erase r, x) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hrr_lhs
  have hr_dvd : r ∣ 2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * ∏ x ∈ Q.erase r, x :=
    Nat.dvd_of_mul_dvd_mul_left hrp.pos hrr_rhs
  rcases hrp.dvd_mul.mp hr_dvd with h23 | hrem
  · rcases hrp.dvd_mul.mp h23 with h2 | h243
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow h2))
    · have h35 : r ∣ 3 ^ 5 := by norm_num; exact h243
      exact hr3 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (hrp.dvd_of_dvd_pow h35))
  · obtain ⟨x, hx, hrx⟩ := (Prime.dvd_finsetProd_iff hrp.prime (g := fun x => x)).mp hrem
    have hxp : x.Prime := (hQ x (Finset.mem_of_mem_erase hx)).1
    exact Finset.ne_of_mem_erase hx ((Nat.prime_dvd_prime_iff_eq hrp hxp).mp hrx).symm

-- Weighted shift-chain contraction for any valid weight function β.
private lemma weight_contraction {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x))
    (β : ℕ → ℝ)
    (hβ_range : ∀ x ∈ Q, ((x : ℝ) + 1) / (x : ℝ) ≤ β x ∧ β x ≤ ((x : ℝ) + 1) / ((x : ℝ) - 1))
    (hβ_step : ∀ r ∈ Q, ∀ p ∈ Q, r ∣ p + 1 → (((r : ℝ) + 1) / (r : ℝ)) * β p ≤ β r) :
    ∏ x ∈ Q, (((x : ℝ) + 1) / (x : ℝ)) ≤
      ∏ t ∈ Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1), β t := by
  let T : Finset ℕ := Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)
  let N : Finset ℕ := Q.filter (fun p => ¬ ∀ r ∈ Q, ¬ r ∣ p + 1)
  let R : ℕ → ℝ := fun x => ((x : ℝ) + 1) / (x : ℝ)
  have hge3 : ∀ x ∈ Q, 3 ≤ x := fun x hx => by
    have hp := (hQ x hx).1
    have h2 : x ≠ 2 := fun h => (hQ x hx).2 (by simp [h])
    have := hp.two_le; omega
  have hR_pos : ∀ x ∈ Q, 0 < R x := fun x hx => by
    have h3 : (3 : ℝ) ≤ x := by exact_mod_cast hge3 x hx
    exact div_pos (by linarith) (by linarith)
  have hβ_pos : ∀ x ∈ Q, 0 < β x := fun x hx => lt_of_lt_of_le (hR_pos x hx) (hβ_range x hx).1
  let c : ℕ → ℕ := fun p => if h : ∃ r ∈ Q, r ∣ p + 1 then h.choose else 0
  have hc_mem : ∀ p ∈ N, c p ∈ Q ∧ c p ∣ p + 1 := fun p hp => by
    have hex : ∃ r ∈ Q, r ∣ p + 1 := by
      have hnot := (Finset.mem_filter.mp hp).2
      push_neg at hnot; exact hnot
    simpa [c, hex] using hex.choose_spec
  have hc_inj : ∀ p₁ ∈ N, ∀ p₂ ∈ N, c p₁ = c p₂ → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq => by
    have h1 := hc_mem p₁ hp₁
    have h2 := hc_mem p₂ hp₂
    rw [← heq] at h2
    exact unique_parent hQ hE h1.1 (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 h1.2 h2.2
  let S : Finset ℕ := N.image c
  have hSQ : S ⊆ Q := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact (hc_mem p hp).1
  have hS_bound : (∏ r ∈ S, R r) * (∏ p ∈ N, β p) ≤ ∏ r ∈ S, β r := by
    rw [Finset.prod_image hc_inj, Finset.prod_image hc_inj, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => mul_nonneg (hR_pos (c p) (hc_mem p hp).1).le
      (hβ_pos p (Finset.mem_filter.mp hp).1).le) (fun p hp => ?_)
    exact hβ_step (c p) (hc_mem p hp).1 p (Finset.mem_filter.mp hp).1 (hc_mem p hp).2
  have hD_bound : ∏ x ∈ Q \ S, R x ≤ ∏ x ∈ Q \ S, β x :=
    Finset.prod_le_prod (fun x hx => (hR_pos x (Finset.mem_sdiff.mp hx).1).le)
      (fun x hx => (hβ_range x (Finset.mem_sdiff.mp hx).1).1)
  have hQ_mul : (∏ x ∈ Q, R x) * (∏ p ∈ N, β p) ≤ ∏ x ∈ Q, β x := by
    rw [← Finset.prod_sdiff hSQ (f := R), ← Finset.prod_sdiff hSQ (f := β), mul_assoc]
    exact mul_le_mul hD_bound hS_bound
      (mul_nonneg (Finset.prod_nonneg fun r hr => (hR_pos r (hSQ hr)).le)
        (Finset.prod_nonneg fun p hp => (hβ_pos p (Finset.mem_filter.mp hp).1).le))
      (Finset.prod_nonneg fun x hx => (hβ_pos x (Finset.mem_sdiff.mp hx).1).le)
  have hsplit : (∏ t ∈ T, β t) * (∏ p ∈ N, β p) = ∏ x ∈ Q, β x :=
    Finset.prod_filter_mul_prod_filter_not Q (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1) β
  have hN_pos : 0 < ∏ p ∈ N, β p :=
    Finset.prod_pos fun p hp => hβ_pos p (Finset.mem_filter.mp hp).1
  exact le_of_mul_le_mul_right (hQ_mul.trans_eq hsplit.symm) hN_pos

-- Exact lower bound on prod_{x in Q} (x+1)/x when w2(Q) + 7 >= 9.
private lemma prod_lower_bound {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (ha9 : 9 ≤ (∑ x ∈ Q, (x + 1).factorization 2) + 7)
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x)) :
    (36 / 19 : ℝ) ≤ ∏ x ∈ Q, (((x : ℝ) + 1) / (x : ℝ)) := by
  set w := ∑ x ∈ Q, (x + 1).factorization 2
  have hP_pos : (0 : ℝ) < ((∏ x ∈ Q, x : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun x hx => (hQ x hx).1.pos
  have hE_real : (((2 : ℝ) ^ (w + 7) + 1) * ((∏ x ∈ Q, (x + 1) : ℕ) : ℝ)) =
      (2 : ℝ) ^ w * 243 * ((∏ x ∈ Q, x : ℕ) : ℝ) := by
    exact_mod_cast hE
  have hprod_eq : ∏ x ∈ Q, (((x : ℝ) + 1) / (x : ℝ)) =
      ((∏ x ∈ Q, (x + 1) : ℕ) : ℝ) / ((∏ x ∈ Q, x : ℕ) : ℝ) := by
    simp only [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [hprod_eq, le_div_iff₀ hP_pos]
  have h2pow : (2 : ℝ) ^ (w + 7) = (2 : ℝ) ^ w * 128 := by rw [pow_add]; norm_num
  have h2w_ge : (4 : ℝ) ≤ (2 : ℝ) ^ w := by
    have : 2 ≤ w := by omega
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
    norm_num at h; exact h
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (w + 7) + 1 := by positivity
  -- Need 36 * (∏ x) <= 19 * (∏ (x+1)), equivalently 36 * (2^(w+7)+1) * (∏ x) <= 19 * 2^w * 243 * (∏ x).
  have hcoef : 36 * ((2 : ℝ) ^ (w + 7) + 1) ≤ 19 * ((2 : ℝ) ^ w * 243) := by
    rw [h2pow]; linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hP_pos.le
  nlinarith

-- Section 2. Concrete parent lower bounds for the 13 tuned primes.

private lemma par_5 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 5 ∣ p + 1) : p = 19 ∨ 29 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk3 : k < 3 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 9 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 3) (by omega) (by omega) (by norm_num))
  · omega

private lemma par_19 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 19 ∣ p + 1) : p = 37 ∨ 113 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk3 : k < 3 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · omega
  · exact absurd ((show p = 75 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 25) (by omega) (by omega) (by norm_num))

private lemma par_37 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 37 ∣ p + 1) : p = 73 ∨ 443 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk6 : k < 6 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · omega
  · exact absurd ((show p = 147 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 49) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 221 by omega) ▸ hp) (not_prime_of_mul (a := 13) (b := 17) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 295 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 59) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 369 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 123) (by omega) (by omega) (by norm_num))

private lemma par_73 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 73 ∣ p + 1) : 1021 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk7 : k < 7 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 145 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 29) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 291 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 97) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 437 by omega) ▸ hp) (not_prime_of_mul (a := 19) (b := 23) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 583 by omega) ▸ hp) (not_prime_of_mul (a := 11) (b := 53) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 729 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 243) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 875 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 175) (by omega) (by omega) (by norm_num))

private lemma par_7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 7 ∣ p + 1) : p = 13 ∨ 41 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk3 : k < 3 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · omega
  · exact absurd ((show p = 27 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 9) (by omega) (by omega) (by norm_num))

private lemma par_13 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk4 : k < 4 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 25 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 5) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 51 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 17) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 77 by omega) ▸ hp) (not_prime_of_mul (a := 7) (b := 11) (by omega) (by omega) (by norm_num))

private lemma par_11 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 11 ∣ p + 1) : p = 43 ∨ 109 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk5 : k < 5 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 21 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 7) (by omega) (by omega) (by norm_num))
  · omega
  · exact absurd ((show p = 65 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 13) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 87 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 29) (by omega) (by omega) (by norm_num))

private lemma par_43 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 43 ∣ p + 1) : 257 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk3 : k < 3 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 85 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 17) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 171 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 57) (by omega) (by omega) (by norm_num))

private lemma par_17 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 17 ∣ p + 1) : p = 67 ∨ 101 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk3 : k < 3 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 33 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 11) (by omega) (by omega) (by norm_num))
  · omega

private lemma par_67 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 67 ∣ p + 1) : 401 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk3 : k < 3 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 133 by omega) ▸ hp) (not_prime_of_mul (a := 7) (b := 19) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 267 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 89) (by omega) (by omega) (by norm_num))

private lemma par_31 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 31 ∣ p + 1) : p = 61 ∨ 433 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk7 : k < 7 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · omega
  · exact absurd ((show p = 123 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 41) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 185 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 37) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 247 by omega) ▸ hp) (not_prime_of_mul (a := 13) (b := 19) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 309 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 103) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 371 by omega) ▸ hp) (not_prime_of_mul (a := 7) (b := 53) (by omega) (by omega) (by norm_num))

private lemma par_61 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk4 : k < 4 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 121 by omega) ▸ hp) (not_prime_of_mul (a := 11) (b := 11) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 243 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 81) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 365 by omega) ▸ hp) (not_prime_of_mul (a := 5) (b := 73) (by omega) (by omega) (by norm_num))

private lemma par_127 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 127 ∣ p + 1) : 761 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_succ hp hp2 (by norm_num) (by norm_num) hd
  by_contra h; push_neg at h
  have hk3 : k < 3 := by omega
  have hk0 : 0 < k := by omega
  interval_cases k
  · exact absurd ((show p = 253 by omega) ▸ hp) (not_prime_of_mul (a := 11) (b := 23) (by omega) (by omega) (by norm_num))
  · exact absurd ((show p = 507 by omega) ▸ hp) (not_prime_of_mul (a := 3) (b := 169) (by omega) (by omega) (by norm_num))

-- Section 3. The tuned weight β and terminal structure (Mersenne + 3-terminals).

private noncomputable def β : ℕ → ℝ := fun q =>
  if q = 73 then (74 / 73 : ℝ) * (1022 / 1020)
  else if q = 37 then (38 / 37 : ℝ) * ((74 / 73 : ℝ) * (1022 / 1020))
  else if q = 19 then (20 / 19 : ℝ) * ((38 / 37 : ℝ) * ((74 / 73 : ℝ) * (1022 / 1020)))
  else if q = 5 then (6 / 5 : ℝ) * ((20 / 19 : ℝ) * ((38 / 37 : ℝ) * ((74 / 73 : ℝ) * (1022 / 1020))))
  else if q = 13 then (14 / 13 : ℝ) * (104 / 102)
  else if q = 7 then (8 / 7 : ℝ) * ((14 / 13 : ℝ) * (104 / 102))
  else if q = 43 then (44 / 43 : ℝ) * (258 / 256)
  else if q = 11 then (12 / 11 : ℝ) * ((44 / 43 : ℝ) * (258 / 256))
  else if q = 67 then (68 / 67 : ℝ) * (402 / 400)
  else if q = 17 then (18 / 17 : ℝ) * ((68 / 67 : ℝ) * (402 / 400))
  else if q = 61 then (62 / 61 : ℝ) * (488 / 486)
  else if q = 31 then (32 / 31 : ℝ) * ((62 / 61 : ℝ) * (488 / 486))
  else if q = 127 then (128 / 127 : ℝ) * (762 / 760)
  else ((q : ℝ) + 1) / ((q : ℝ) - 1)

private lemma β_73 : β 73 = (74 / 73 : ℝ) * (1022 / 1020) := by simp [β]
private lemma β_37 : β 37 = (38 / 37 : ℝ) * ((74 / 73 : ℝ) * (1022 / 1020)) := by simp [β]
private lemma β_19 : β 19 = (20 / 19 : ℝ) * ((38 / 37 : ℝ) * ((74 / 73 : ℝ) * (1022 / 1020))) := by simp [β]
private lemma β_5 : β 5 = (6 / 5 : ℝ) * ((20 / 19 : ℝ) * ((38 / 37 : ℝ) * ((74 / 73 : ℝ) * (1022 / 1020)))) := by simp [β]
private lemma β_13 : β 13 = (14 / 13 : ℝ) * (104 / 102) := by simp [β]
private lemma β_7 : β 7 = (8 / 7 : ℝ) * ((14 / 13 : ℝ) * (104 / 102)) := by simp [β]
private lemma β_43 : β 43 = (44 / 43 : ℝ) * (258 / 256) := by simp [β]
private lemma β_11 : β 11 = (12 / 11 : ℝ) * ((44 / 43 : ℝ) * (258 / 256)) := by simp [β]
private lemma β_67 : β 67 = (68 / 67 : ℝ) * (402 / 400) := by simp [β]
private lemma β_17 : β 17 = (18 / 17 : ℝ) * ((68 / 67 : ℝ) * (402 / 400)) := by simp [β]
private lemma β_61 : β 61 = (62 / 61 : ℝ) * (488 / 486) := by simp [β]
private lemma β_31 : β 31 = (32 / 31 : ℝ) * ((62 / 61 : ℝ) * (488 / 486)) := by simp [β]
private lemma β_127 : β 127 = (128 / 127 : ℝ) * (762 / 760) := by simp [β]
private lemma β_47 : β 47 = 24 / 23 := by simp [β]; norm_num

private lemma β_other {q : ℕ}
    (hq : q ∉ ({73, 37, 19, 5, 13, 7, 43, 11, 67, 17, 61, 31, 127} : Finset ℕ)) :
    β q = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  simp [β, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private lemma β_range {x : ℕ} (hx : 3 ≤ x) :
    ((x : ℝ) + 1) / (x : ℝ) ≤ β x ∧ β x ≤ ((x : ℝ) + 1) / ((x : ℝ) - 1) := by
  by_cases h : x ∈ ({73, 37, 19, 5, 13, 7, 43, 11, 67, 17, 61, 31, 127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [β_73]; norm_num
    · rw [β_37]; norm_num
    · rw [β_19]; norm_num
    · rw [β_5]; norm_num
    · rw [β_13]; norm_num
    · rw [β_7]; norm_num
    · rw [β_43]; norm_num
    · rw [β_11]; norm_num
    · rw [β_67]; norm_num
    · rw [β_17]; norm_num
    · rw [β_61]; norm_num
    · rw [β_31]; norm_num
    · rw [β_127]; norm_num
  · rw [β_other h]; exact ⟨ratio_le_B_real hx, le_refl _⟩

private lemma β_step_check {r p : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : r ∣ p + 1) : (((r : ℝ) + 1) / (r : ℝ)) * β p ≤ β r := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hβp_le : β p ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) := (β_range hp3).2
  have hstep_ge : ∀ (t : ℕ), 2 ≤ t → t ≤ p →
      (((r : ℝ) + 1) / (r : ℝ)) * (((t : ℝ) + 1) / ((t : ℝ) - 1)) ≤ β r →
      (((r : ℝ) + 1) / (r : ℝ)) * β p ≤ β r := fun t ht htp hnum => by
    refine (mul_le_mul_of_nonneg_left (hβp_le.trans (B_anti_real ht htp)) (by positivity)).trans hnum
  by_cases h : r ∈ ({73, 37, 19, 5, 13, 7, 43, 11, 67, 17, 61, 31, 127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstep_ge 1021 (by norm_num) (par_73 hp hp2 hd) (by rw [β_73]; norm_num)
    · rcases par_37 hp hp2 hd with rfl | hge
      · rw [β_37, β_73]; norm_num
      · exact hstep_ge 443 (by norm_num) hge (by rw [β_37]; norm_num)
    · rcases par_19 hp hp2 hd with rfl | hge
      · rw [β_19, β_37]; norm_num
      · exact hstep_ge 113 (by norm_num) hge (by rw [β_19]; norm_num)
    · rcases par_5 hp hp2 hd with rfl | hge
      · rw [β_5, β_19]; norm_num
      · exact hstep_ge 29 (by norm_num) hge (by rw [β_5]; norm_num)
    · exact hstep_ge 103 (by norm_num) (par_13 hp hp2 hd) (by rw [β_13]; norm_num)
    · rcases par_7 hp hp2 hd with rfl | hge
      · rw [β_7, β_13]; norm_num
      · exact hstep_ge 41 (by norm_num) hge (by rw [β_7]; norm_num)
    · exact hstep_ge 257 (by norm_num) (par_43 hp hp2 hd) (by rw [β_43]; norm_num)
    · rcases par_11 hp hp2 hd with rfl | hge
      · rw [β_11, β_43]; norm_num
      · exact hstep_ge 109 (by norm_num) hge (by rw [β_11]; norm_num)
    · exact hstep_ge 401 (by norm_num) (par_67 hp hp2 hd) (by rw [β_67]; norm_num)
    · rcases par_17 hp hp2 hd with rfl | hge
      · rw [β_17, β_67]; norm_num
      · exact hstep_ge 101 (by norm_num) hge (by rw [β_17]; norm_num)
    · exact hstep_ge 487 (by norm_num) (par_61 hp hp2 hd) (by rw [β_61]; norm_num)
    · rcases par_31 hp hp2 hd with rfl | hge
      · rw [β_31, β_61]; norm_num
      · exact hstep_ge 433 (by norm_num) hge (by rw [β_31]; norm_num)
    · exact hstep_ge 761 (by norm_num) (par_127 hp hp2 hd) (by rw [β_127]; norm_num)
  · rw [β_other h]
    have h2r : 2 * r ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) (two_mul_dvd_succ hp hp2 hr hr2 hd)
    exact (mul_le_mul_of_nonneg_left hβp_le (by positivity)).trans (ratio_mul_B_le_B hr3 hp3 h2r)

-- Every terminal t in Q has t + 1 = 2^k * 3^j with k >= 1.
private lemma terminal_form {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x))
    {t : ℕ} (htQ : t ∈ Q) (hterm : ∀ r ∈ Q, ¬ r ∣ t + 1) :
    t + 1 = 2 ^ ((t + 1).factorization 2) * 3 ^ ((t + 1).factorization 3) ∧
    1 ≤ (t + 1).factorization 2 := by
  have htp : t.Prime := (hQ t htQ).1
  have ht2 : t ≠ 2 := fun h => (hQ t htQ).2 (by simp [h])
  have h2d : 2 ∣ t + 1 := two_dvd_succ_prime htp ht2
  have hk1 : 1 ≤ (t + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mp (by simpa using h2d)
  have hpf : ∀ q ∈ (t + 1).primeFactors, q = 2 ∨ q = 3 := by
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hq_lhs : q ∣ (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) :=
      (hqd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) htQ)).mul_left _
    rw [hE] at hq_lhs
    rcases hqp.dvd_mul.mp hq_lhs with h23 | hrem
    · rcases hqp.dvd_mul.mp h23 with h2 | h243
      · left; exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
      · right
        have h35 : q ∣ 3 ^ 5 := by norm_num; exact h243
        exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp (hqp.dvd_of_dvd_pow h35)
    · exfalso
      obtain ⟨r, hrQ, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime (g := fun x => x)).mp hrem
      have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hqp (hQ r hrQ).1).mp hqr
      exact hterm r hrQ (hqeq ▸ hqd)
  have hsub : (t + 1).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hpf q hq
  have hfac := Nat.factorization_prod_pow_eq_self (Nat.succ_ne_zero t)
  rw [Finsupp.prod] at hfac
  have hsupp : (t + 1).factorization.support = (t + 1).primeFactors := Nat.support_factorization (t + 1)
  rw [hsupp] at hfac
  have hprod_eq : ∏ q ∈ (t + 1).primeFactors, q ^ (t + 1).factorization q =
      ∏ q ∈ ({2, 3} : Finset ℕ), q ^ (t + 1).factorization q := by
    refine Finset.prod_subset hsub (fun q _ hqnot => ?_)
    have h0 : (t + 1).factorization q = 0 := by
      rw [← hsupp] at hqnot
      exact Finsupp.notMem_support_iff.mp hqnot
    rw [h0, pow_zero]
  rw [hprod_eq, Finset.prod_insert (by decide), Finset.prod_singleton] at hfac
  exact ⟨hfac.symm, hk1⟩

-- Telescoping bound for Mersenne tail k >= 11: prod <= 512 / 511.
private lemma prod_ico_div_telescope (f : ℕ → ℝ) (hf : ∀ k, 11 ≤ k → f k ≠ 0) :
    ∀ n : ℕ, 11 ≤ n → ∏ k ∈ Finset.Ico 11 n, (f k / f (k + 1)) = f 11 / f n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h11 : 11 ≤ m
    · rw [Finset.prod_Ico_succ_top h11, ih h11]
      have hfm : f m ≠ 0 := hf m h11
      field_simp
    · have hm : m = 10 := by omega
      subst hm
      simp [hf 11 (le_refl 11)]

private lemma mersenne_tail_bound (M : Finset ℕ)
    (hM : ∀ t ∈ M, t.Prime ∧ 2047 ≤ t ∧ t + 1 = 2 ^ ((t + 1).factorization 2)) :
    ∏ t ∈ M, β t ≤ 512 / 511 := by
  let kof : ℕ → ℕ := fun t => (t + 1).factorization 2
  have hk_ge : ∀ t ∈ M, 11 ≤ kof t := fun t ht => by
    have hge := (hM t ht).2.1
    have heq := (hM t ht).2.2
    by_contra hlt
    have hk10 : (t + 1).factorization 2 ≤ 10 := by dsimp only [kof] at hlt; omega
    have hpow : 2 ^ ((t + 1).factorization 2) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk10
    norm_num at hpow; omega
  have hkinj : ∀ t₁ ∈ M, ∀ t₂ ∈ M, kof t₁ = kof t₂ → t₁ = t₂ := fun t₁ h1 t₂ h2 heq => by
    have e1 := (hM t₁ h1).2.2
    have e2 := (hM t₂ h2).2.2
    dsimp only [kof] at heq
    rw [heq] at e1
    omega
  let a : ℕ → ℝ := fun k => (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 4)
  have ha_ge1 : ∀ k, 11 ≤ k → 1 ≤ a k := fun k hk => by
    have h2k : (2048 : ℝ) ≤ (2 : ℝ) ^ k := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk; norm_num at this; exact this
    dsimp only [a]; rw [le_div_iff₀ (by linarith)]; linarith
  have ha_ne0 : ∀ k, 11 ≤ k → a k ≠ 0 := fun k hk => by linarith [ha_ge1 k hk]
  have hstep : ∀ k, 11 ≤ k → (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 2) ≤ a k / a (k + 1) := fun k hk => by
    have h2k : (2048 : ℝ) ≤ (2 : ℝ) ^ k := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk; norm_num at this; exact this
    dsimp only [a]
    rw [pow_succ]
    have d1 : (0 : ℝ) < (2 : ℝ) ^ k - 2 := by linarith
    have d2 : (0 : ℝ) < (2 : ℝ) ^ k - 4 := by linarith
    have d3 : (0 : ℝ) < (2 : ℝ) ^ k * 2 - 4 := by linarith
    have hdiv : ((2 : ℝ) ^ k / ((2 : ℝ) ^ k - 4)) / ((2 : ℝ) ^ k * 2 / ((2 : ℝ) ^ k * 2 - 4)) =
        ((2 : ℝ) ^ k - 2) / ((2 : ℝ) ^ k - 4) := by
      have h2ne : (2 : ℝ) ^ k ≠ 0 := by linarith
      have d2ne : (2 : ℝ) ^ k - 4 ≠ 0 := by linarith
      have d3ne : (2 : ℝ) ^ k * 2 - 4 ≠ 0 := by linarith
      field_simp
      ring
    rw [hdiv, div_le_div_iff₀ d1 d2]
    nlinarith
  have hβ_le : ∏ t ∈ M, β t ≤ ∏ t ∈ M, (a (kof t) / a (kof t + 1)) := by
    refine Finset.prod_le_prod (fun t ht => ?_) (fun t ht => ?_)
    · have h3 : 3 ≤ t := by have := (hM t ht).2.1; omega
      have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
      exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1
    · have h3 : 3 ≤ t := by have := (hM t ht).2.1; omega
      have hle := (β_range h3).2
      have ht_eq : ((t : ℝ) + 1) / ((t : ℝ) - 1) = (2 : ℝ) ^ (kof t) / ((2 : ℝ) ^ (kof t) - 2) := by
        have hnat : (t : ℝ) + 1 = (2 : ℝ) ^ (kof t) := by exact_mod_cast (hM t ht).2.2
        have hsub : (t : ℝ) - 1 = (2 : ℝ) ^ (kof t) - 2 := by linarith
        rw [hnat, hsub]
      rw [ht_eq] at hle
      exact hle.trans (hstep (kof t) (hk_ge t ht))
  let K : Finset ℕ := M.image kof
  let N : ℕ := K.sup id + 12
  have h11N : 11 ≤ N := by omega
  have hKsub : K ⊆ Finset.Ico 11 N := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    have hle : kof t ≤ K.sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem kof ht)
    exact Finset.mem_Ico.mpr ⟨hk_ge t ht, by omega⟩
  have hK_eq : ∏ t ∈ M, (a (kof t) / a (kof t + 1)) = ∏ k ∈ K, (a k / a (k + 1)) :=
    (Finset.prod_image (f := fun k => a k / a (k + 1)) hkinj).symm
  have hIco : ∏ k ∈ K, (a k / a (k + 1)) ≤ ∏ k ∈ Finset.Ico 11 N, (a k / a (k + 1)) := by
    refine Finset.prod_le_prod_of_subset_of_one_le hKsub (fun k hk => ?_) (fun k hk _ => ?_)
    · have h11 : 11 ≤ k := (Finset.mem_Ico.mp (hKsub hk)).1
      exact div_nonneg (by linarith [ha_ge1 k h11]) (by linarith [ha_ge1 (k + 1) (by omega)])
    · have h11 : 11 ≤ k := (Finset.mem_Ico.mp hk).1
      have h2k : (2048 : ℝ) ≤ (2 : ℝ) ^ k := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h11; norm_num at this; exact this
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 2) := by rw [le_div_iff₀ (by linarith)]; linarith
      exact h1.trans (hstep k h11)
  have htel := prod_ico_div_telescope a ha_ne0 N h11N
  have haN : 1 ≤ a N := ha_ge1 N h11N
  have hfin : a 11 / a N ≤ 512 / 511 := by
    have ha11 : a 11 = 512 / 511 := by dsimp only [a]; norm_num
    rw [ha11, div_le_iff₀ (by linarith)]
    linarith
  exact (hβ_le.trans_eq hK_eq).trans (hIco.trans (htel ▸ hfin))

private lemma mersenne_small_subset {t : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (ht3 : t ≠ 3)
    (hlt : t < 2047) (heq : t + 1 = 2 ^ ((t + 1).factorization 2)) :
    t ∈ ({7, 31, 127} : Finset ℕ) := by
  set k := (t + 1).factorization 2
  have hk11 : k < 11 := by
    by_contra hcon
    have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  have ht' : t = 2 ^ k - 1 := by omega
  have ht_ge2 := ht.two_le
  interval_cases k
  · norm_num at ht'; omega
  · norm_num at ht'; omega
  · norm_num at ht'; omega
  · norm_num at ht'; subst ht'; decide
  · norm_num at ht'; subst ht'; exact absurd ht (not_prime_of_mul (a := 3) (b := 5) (by omega) (by omega) (by norm_num))
  · norm_num at ht'; subst ht'; decide
  · norm_num at ht'; subst ht'; exact absurd ht (not_prime_of_mul (a := 7) (b := 9) (by omega) (by omega) (by norm_num))
  · norm_num at ht'; subst ht'; decide
  · norm_num at ht'; subst ht'; exact absurd ht (not_prime_of_mul (a := 3) (b := 85) (by omega) (by omega) (by norm_num))
  · norm_num at ht'; subst ht'; exact absurd ht (not_prime_of_mul (a := 7) (b := 73) (by omega) (by omega) (by norm_num))
  · norm_num at ht'; subst ht'; exact absurd ht (not_prime_of_mul (a := 3) (b := 341) (by omega) (by omega) (by norm_num))

private lemma mersenne_all_bound {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x)) :
    ∏ t ∈ (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => ¬ 3 ∣ t + 1), β t ≤
      β 7 * β 31 * β 127 * (512 / 511) := by
  set M := (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => ¬ 3 ∣ t + 1)
  have hM_form : ∀ t ∈ M, t.Prime ∧ t ≠ 2 ∧ t ≠ 3 ∧ t + 1 = 2 ^ ((t + 1).factorization 2) := by
    intro t ht
    obtain ⟨htT, h3⟩ := Finset.mem_filter.mp ht
    obtain ⟨htQ, hterm⟩ := Finset.mem_filter.mp htT
    obtain ⟨hform, _⟩ := terminal_form hQ hE htQ hterm
    have hv3 : (t + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
    rw [hv3, pow_zero, mul_one] at hform
    exact ⟨(hQ t htQ).1, fun h => (hQ t htQ).2 (by simp [h]), fun h => (hQ t htQ).2 (by simp [h]), hform⟩
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun t => t < 2047) β]
  have hsmall : ∏ t ∈ M.filter (fun t => t < 2047), β t ≤ β 7 * β 31 * β 127 := by
    have hsub : M.filter (fun t => t < 2047) ⊆ ({7, 31, 127} : Finset ℕ) := by
      intro t ht
      obtain ⟨htM, hlt⟩ := Finset.mem_filter.mp ht
      obtain ⟨hp, h2, h3, hform⟩ := hM_form t htM
      exact mersenne_small_subset hp h2 h3 hlt hform
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun t ht => by
        have h3 : 3 ≤ t := by have := (hM_form t (Finset.mem_filter.mp ht).1); have := this.1.two_le; omega
        have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
        exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1)
      (fun t ht _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · rw [β_7]; norm_num
        · rw [β_31]; norm_num
        · rw [β_127]; norm_num)
    have hprod : ∏ t ∈ ({7, 31, 127} : Finset ℕ), β t = β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; ring
    exact hle.trans_eq hprod
  have htail : ∏ t ∈ M.filter (fun t => ¬ t < 2047), β t ≤ 512 / 511 :=
    mersenne_tail_bound _ (fun t ht => by
      obtain ⟨htM, hge⟩ := Finset.mem_filter.mp ht
      obtain ⟨hp, _, _, hform⟩ := hM_form t htM
      exact ⟨hp, by omega, hform⟩)
  exact mul_le_mul hsmall htail (Finset.prod_nonneg fun t ht => by
    have h3 : 3 ≤ t := by have := (hM_form t (Finset.mem_filter.mp ht).1); have := this.1.two_le; omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1)
    (by rw [β_7, β_31, β_127]; norm_num)

private lemma mersenne_no7_bound {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x))
    (h7 : 7 ∉ Q) :
    ∏ t ∈ (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => ¬ 3 ∣ t + 1), β t ≤
      β 31 * β 127 * (512 / 511) := by
  set M := (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => ¬ 3 ∣ t + 1)
  have hM_form : ∀ t ∈ M, t.Prime ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 7 ∧ t + 1 = 2 ^ ((t + 1).factorization 2) := by
    intro t ht
    obtain ⟨htT, h3⟩ := Finset.mem_filter.mp ht
    obtain ⟨htQ, hterm⟩ := Finset.mem_filter.mp htT
    obtain ⟨hform, _⟩ := terminal_form hQ hE htQ hterm
    have hv3 : (t + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
    rw [hv3, pow_zero, mul_one] at hform
    exact ⟨(hQ t htQ).1, fun h => (hQ t htQ).2 (by simp [h]), fun h => (hQ t htQ).2 (by simp [h]),
      fun h => h7 (h ▸ htQ), hform⟩
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun t => t < 2047) β]
  have hsmall : ∏ t ∈ M.filter (fun t => t < 2047), β t ≤ β 31 * β 127 := by
    have hsub : M.filter (fun t => t < 2047) ⊆ ({31, 127} : Finset ℕ) := by
      intro t ht
      obtain ⟨htM, hlt⟩ := Finset.mem_filter.mp ht
      obtain ⟨hp, h2, h3, hne7, hform⟩ := hM_form t htM
      have hmem := mersenne_small_subset hp h2 h3 hlt hform
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | hrest
      · exact absurd rfl hne7
      · exact hrest
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun t ht => by
        have h3 : 3 ≤ t := by have := (hM_form t (Finset.mem_filter.mp ht).1); have := this.1.two_le; omega
        have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
        exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1)
      (fun t ht _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [β_31]; norm_num
        · rw [β_127]; norm_num)
    have hprod : ∏ t ∈ ({31, 127} : Finset ℕ), β t = β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    exact hle.trans_eq hprod
  have htail : ∏ t ∈ M.filter (fun t => ¬ t < 2047), β t ≤ 512 / 511 :=
    mersenne_tail_bound _ (fun t ht => by
      obtain ⟨htM, hge⟩ := Finset.mem_filter.mp ht
      obtain ⟨hp, _, _, _, hform⟩ := hM_form t htM
      exact ⟨hp, by omega, hform⟩)
  exact mul_le_mul hsmall htail (Finset.prod_nonneg fun t ht => by
    have h3 : 3 ≤ t := by have := (hM_form t (Finset.mem_filter.mp ht).1); have := this.1.two_le; omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1)
    (by rw [β_31, β_127]; norm_num)

-- Uniform bound on 3-terminals outside {5, 11, 17, 47}: β t <= (71/70)^((t+1).factorization 3).
private lemma three_term_other_bound {t : ℕ} (ht : t.Prime)
    (ht_ex : t ∉ ({2, 3, 5, 11, 17, 23, 47} : Finset ℕ))
    (hform : t + 1 = 2 ^ ((t + 1).factorization 2) * 3 ^ ((t + 1).factorization 3))
    (hk1 : 1 ≤ (t + 1).factorization 2) (hj1 : 1 ≤ (t + 1).factorization 3) :
    β t ≤ (71 / 70 : ℝ) ^ ((t + 1).factorization 3) := by
  set k := (t + 1).factorization 2
  set j := (t + 1).factorization 3
  have h3 : 3 ≤ t := by
    have h2 : t ≠ 2 := fun h => ht_ex (by simp [h])
    have := ht.two_le; omega
  have hβle : β t ≤ ((t : ℝ) + 1) / ((t : ℝ) - 1) := (β_range h3).2
  by_cases hj_1 : j = 1
  · have h191 : 191 ≤ t := by
      by_contra hlt
      rw [hj_1, pow_one] at hform
      have hk6 : k < 6 := by
        by_contra hc
        have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; omega
      have ht' : t = 2 ^ k * 3 - 1 := by omega
      interval_cases k
      · norm_num at ht'; exact ht_ex (by simp [ht'])
      · norm_num at ht'; exact ht_ex (by simp [ht'])
      · norm_num at ht'; exact ht_ex (by simp [ht'])
      · norm_num at ht'; exact ht_ex (by simp [ht'])
      · norm_num at ht'; subst ht'; exact absurd ht (not_prime_of_mul (a := 5) (b := 19) (by omega) (by omega) (by norm_num))
    rw [hj_1, pow_one]
    exact hβle.trans ((B_anti_real (by norm_num) h191).trans (by norm_num))
  by_cases hj_2 : j = 2
  · have h71 : 71 ≤ t := by
      by_contra hlt
      rw [hj_2] at hform
      have hk3 : k < 3 := by
        by_contra hc
        have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; omega
      have ht' : t = 2 ^ k * 9 - 1 := by omega
      interval_cases k
      · norm_num at ht'; exact ht_ex (by simp [ht'])
      · norm_num at ht'; subst ht'; exact absurd ht (not_prime_of_mul (a := 5) (b := 7) (by omega) (by omega) (by norm_num))
    rw [hj_2]
    exact hβle.trans ((B_anti_real (by norm_num) h71).trans (by norm_num))
  · have hj3 : 3 ≤ j := by omega
    have h2p : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk1; simpa using this
    have h3p : 27 ≤ 3 ^ j := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 3) hj3; norm_num at this; exact this
    have h53 : 53 ≤ t := by
      have := Nat.mul_le_mul h2p h3p; omega
    have hpow : (71 / 70 : ℝ) ^ 3 ≤ (71 / 70 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj3
    exact hβle.trans ((B_anti_real (by norm_num) h53).trans ((by norm_num : ((53 : ℝ) + 1) / ((53 : ℝ) - 1) ≤ (71 / 70 : ℝ) ^ 3).trans hpow))

-- General bound on any subset S of 3-terminals (with 5 notin S, sum v3 <= e_max, S ∩ {11, 17, 47} ⊆ F).
private lemma three_term_subset_bound {Q S F : Finset ℕ} {e_max : ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x))
    (hS_sub : S ⊆ (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => 3 ∣ t + 1))
    (h5S : 5 ∉ S)
    (hSF : ∀ t ∈ S, t ∈ ({11, 17, 47} : Finset ℕ) → t ∈ F)
    (hF_sub : F ⊆ ({11, 17, 47} : Finset ℕ))
    (hsum : ∑ t ∈ S, (t + 1).factorization 3 ≤ e_max) :
    ∏ t ∈ S, β t ≤
      (∏ t ∈ F, (β t / (71 / 70 : ℝ) ^ ((t + 1).factorization 3))) * (71 / 70 : ℝ) ^ e_max := by
  let g : ℕ → ℝ := fun t => β t / (71 / 70 : ℝ) ^ ((t + 1).factorization 3)
  have hβ_eq : ∀ t ∈ S, β t = g t * (71 / 70 : ℝ) ^ ((t + 1).factorization 3) := fun t _ => by
    dsimp only [g]
    have hne : (71 / 70 : ℝ) ^ ((t + 1).factorization 3) ≠ 0 := by positivity
    field_simp
  have hg_nonneg : ∀ t ∈ S, 0 ≤ g t := fun t ht => by
    have htQ : t ∈ Q := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS_sub ht)).1).1
    have h3 : 3 ≤ t := by have := (hQ t htQ).1.two_le; have h2 : t ≠ 2 := fun h => (hQ t htQ).2 (by simp [h]); omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact div_nonneg (le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1) (by positivity)
  have hg_le1 : ∀ t ∈ S, t ∉ F → g t ≤ 1 := fun t ht htF => by
    obtain ⟨htT, h3d⟩ := Finset.mem_filter.mp (hS_sub ht)
    obtain ⟨htQ, hterm⟩ := Finset.mem_filter.mp htT
    obtain ⟨hform, hk1⟩ := terminal_form hQ hE htQ hterm
    have hj1 : 1 ≤ (t + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mp (by simpa using h3d)
    have ht_ex : t ∉ ({2, 3, 5, 11, 17, 23, 47} : Finset ℕ) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hQ 2 htQ).2 (by decide)
      · exact (hQ 3 htQ).2 (by decide)
      · exact h5S ht
      · exact htF (hSF 11 ht (by decide))
      · exact htF (hSF 17 ht (by decide))
      · exact (hQ 23 htQ).2 (by decide)
      · exact htF (hSF 47 ht (by decide))
    dsimp only [g]
    rw [div_le_one (by positivity)]
    exact three_term_other_bound (hQ t htQ).1 ht_ex hform hk1 hj1
  have hF_ge1 : ∀ t ∈ F, 1 ≤ g t := fun t ht => by
    have hmem := hF_sub ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · dsimp only [g]; rw [β_11, v3_12]; norm_num
    · dsimp only [g]; rw [β_17, v3_18]; norm_num
    · dsimp only [g]; rw [β_47, v3_48]; norm_num
  have hprod_S : ∏ t ∈ S, β t = (∏ t ∈ S, g t) * (71 / 70 : ℝ) ^ (∑ t ∈ S, (t + 1).factorization 3) := by
    rw [Finset.prod_congr rfl hβ_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hg_prod : ∏ t ∈ S, g t ≤ ∏ t ∈ F, g t := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun t => t ∈ F) g]
    have h1 : ∏ t ∈ S.filter (fun t => t ∈ F), g t ≤ ∏ t ∈ F, g t :=
      Finset.prod_le_prod_of_subset_of_one_le (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun t ht => hg_nonneg t (Finset.mem_filter.mp ht).1) (fun t ht _ => hF_ge1 t ht)
    have h2 : ∏ t ∈ S.filter (fun t => ¬ t ∈ F), g t ≤ 1 :=
      Finset.prod_le_one (fun t ht => hg_nonneg t (Finset.mem_filter.mp ht).1)
        (fun t ht => hg_le1 t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
    have hF0 : 0 ≤ ∏ t ∈ F, g t := Finset.prod_nonneg fun t ht => by linarith [hF_ge1 t ht]
    calc (∏ t ∈ S.filter (fun t => t ∈ F), g t) * (∏ t ∈ S.filter (fun t => ¬ t ∈ F), g t)
        ≤ (∏ t ∈ F, g t) * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun t ht => hg_nonneg t (Finset.mem_filter.mp ht).1) hF0
      _ = ∏ t ∈ F, g t := mul_one _
  have hpow_le : (71 / 70 : ℝ) ^ (∑ t ∈ S, (t + 1).factorization 3) ≤ (71 / 70 : ℝ) ^ e_max :=
    pow_le_pow_right₀ (by norm_num) hsum
  rw [hprod_S]
  exact mul_le_mul hg_prod hpow_le (by positivity) (Finset.prod_nonneg fun t ht => by linarith [hF_ge1 t ht])

-- Section 4. Proving 5 in Q, 7 in Q, and (11 in Q or 17 in Q).

private lemma unified_contraction {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (ha9 : 9 ≤ (∑ x ∈ Q, (x + 1).factorization 2) + 7)
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x)) :
    (36 / 19 : ℝ) ≤
      (∏ t ∈ (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => ¬ 3 ∣ t + 1), β t) *
      (∏ t ∈ (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => 3 ∣ t + 1), β t) := by
  have hlo := prod_lower_bound hQ ha9 hE
  have hcon := weight_contraction hQ hE β
    (fun x hx => β_range (by have := (hQ x hx).1.two_le; have h2 : x ≠ 2 := fun h => (hQ x hx).2 (by simp [h]); omega))
    (fun r hr p hp hd => β_step_check (hQ r hr).1 (fun h => (hQ r hr).2 (by simp [h]))
      (hQ p hp).1 (fun h => (hQ p hp).2 (by simp [h])) hd)
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1))
    (fun t => 3 ∣ t + 1) β
  rw [mul_comm] at hsplit
  exact (hlo.trans hcon).trans_eq hsplit.symm

private lemma five_mem_Q {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (ha9 : 9 ≤ (∑ x ∈ Q, (x + 1).factorization 2) + 7)
    (hw3 : ∑ x ∈ Q, (x + 1).factorization 3 = 4)
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x)) : 5 ∈ Q := by
  by_contra h5
  have hmain := unified_contraction hQ ha9 hE
  have hM := mersenne_all_bound hQ hE
  set T3 := (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => 3 ∣ t + 1)
  have hT3_subQ : T3 ⊆ Q := fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hT3 := three_term_subset_bound (S := T3) (F := ({11, 17, 47} : Finset ℕ)) (e_max := 4)
    hQ hE (subset_refl _) (fun h => h5 (hT3_subQ h)) (fun _ _ h => h) (subset_refl _)
    ((Finset.sum_le_sum_of_subset hT3_subQ).trans_eq hw3)
  have hT3_nonneg : 0 ≤ ∏ t ∈ T3, β t := Finset.prod_nonneg fun t ht => by
    have h3 : 3 ≤ t := by have := (hQ t (hT3_subQ ht)).1.two_le; have h2 : t ≠ 2 := fun h => (hQ t (hT3_subQ ht)).2 (by simp [h]); omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1
  have hle := hmain.trans (mul_le_mul hM hT3 hT3_nonneg (by rw [β_7, β_31, β_127]; norm_num))
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      β_7, β_31, β_127, β_11, β_17, β_47, v3_12, v3_18, v3_48] at hle
  norm_num at hle

private lemma erase_five_prod_le {T3 : Finset ℕ} (hpos : ∀ t ∈ T3.erase 5, 0 ≤ β t) :
    ∏ t ∈ T3, β t ≤ β 5 * ∏ t ∈ T3.erase 5, β t := by
  by_cases h5 : 5 ∈ T3
  · rw [Finset.mul_prod_erase T3 β h5]
  · rw [Finset.erase_eq_of_notMem h5]
    have hβ5 : 1 ≤ β 5 := by rw [β_5]; norm_num
    have hp0 : 0 ≤ ∏ t ∈ T3, β t := Finset.prod_nonneg fun t ht => hpos t (by rwa [Finset.erase_eq_of_notMem h5])
    nlinarith

private lemma seven_mem_Q {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (ha9 : 9 ≤ (∑ x ∈ Q, (x + 1).factorization 2) + 7)
    (hw3 : ∑ x ∈ Q, (x + 1).factorization 3 = 4)
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x))
    (h5 : 5 ∈ Q) : 7 ∈ Q := by
  by_contra h7
  have hmain := unified_contraction hQ ha9 hE
  have hM := mersenne_no7_bound hQ hE h7
  set T3 := (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => 3 ∣ t + 1)
  have hT3_subQ : T3 ⊆ Q := fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hsum5 : ∑ x ∈ Q.erase 5, (x + 1).factorization 3 = 3 := by
    have hadd := Finset.add_sum_erase Q (fun x => (x + 1).factorization 3) h5
    have hv5 : (5 + 1 : ℕ).factorization 3 = 1 := v3_6
    omega
  have hsub_e5 : T3.erase 5 ⊆ Q.erase 5 := Finset.erase_subset_erase 5 hT3_subQ
  have hT3e := three_term_subset_bound (S := T3.erase 5) (F := ({11, 17, 47} : Finset ℕ)) (e_max := 3)
    hQ hE (Finset.erase_subset 5 T3) (Finset.notMem_erase 5 T3) (fun _ _ h => h) (subset_refl _)
    ((Finset.sum_le_sum_of_subset hsub_e5).trans_eq hsum5)
  have hβ_nn : ∀ t ∈ T3.erase 5, 0 ≤ β t := fun t ht => by
    have htQ := hT3_subQ (Finset.mem_of_mem_erase ht)
    have h3 : 3 ≤ t := by have := (hQ t htQ).1.two_le; have h2 : t ≠ 2 := fun h => (hQ t htQ).2 (by simp [h]); omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1
  have hT3 : ∏ t ∈ T3, β t ≤ β 5 *
      ((∏ t ∈ ({11, 17, 47} : Finset ℕ), (β t / (71 / 70 : ℝ) ^ ((t + 1).factorization 3))) * (71 / 70 : ℝ) ^ 3) :=
    (erase_five_prod_le hβ_nn).trans (mul_le_mul_of_nonneg_left hT3e (by rw [β_5]; norm_num))
  have hT3_nonneg : 0 ≤ ∏ t ∈ T3, β t := Finset.prod_nonneg fun t ht => by
    have h3 : 3 ≤ t := by have := (hQ t (hT3_subQ ht)).1.two_le; have h2 : t ≠ 2 := fun h => (hQ t (hT3_subQ ht)).2 (by simp [h]); omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1
  have hle := hmain.trans (mul_le_mul hM hT3 hT3_nonneg (by rw [β_31, β_127]; norm_num))
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      β_5, β_31, β_127, β_11, β_17, β_47, v3_12, v3_18, v3_48] at hle
  norm_num at hle

private lemma eleven_or_seventeen_mem_Q {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (ha9 : 9 ≤ (∑ x ∈ Q, (x + 1).factorization 2) + 7)
    (hw3 : ∑ x ∈ Q, (x + 1).factorization 3 = 4)
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x))
    (h5 : 5 ∈ Q) : 11 ∈ Q ∨ 17 ∈ Q := by
  by_contra hboth
  push_neg at hboth
  obtain ⟨h11, h17⟩ := hboth
  have hmain := unified_contraction hQ ha9 hE
  have hM := mersenne_all_bound hQ hE
  set T3 := (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).filter (fun t => 3 ∣ t + 1)
  have hT3_subQ : T3 ⊆ Q := fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hsum5 : ∑ x ∈ Q.erase 5, (x + 1).factorization 3 = 3 := by
    have hadd := Finset.add_sum_erase Q (fun x => (x + 1).factorization 3) h5
    have hv5 : (5 + 1 : ℕ).factorization 3 = 1 := v3_6
    omega
  have hsub_e5 : T3.erase 5 ⊆ Q.erase 5 := Finset.erase_subset_erase 5 hT3_subQ
  have hT3e := three_term_subset_bound (S := T3.erase 5) (F := ({47} : Finset ℕ)) (e_max := 3)
    hQ hE (Finset.erase_subset 5 T3) (Finset.notMem_erase 5 T3)
    (fun t ht hmem => by
      have htQ := hT3_subQ (Finset.mem_of_mem_erase ht)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd htQ h11
      · exact absurd htQ h17
      · exact Finset.mem_singleton_self 47)
    (by decide) ((Finset.sum_le_sum_of_subset hsub_e5).trans_eq hsum5)
  have hβ_nn : ∀ t ∈ T3.erase 5, 0 ≤ β t := fun t ht => by
    have htQ := hT3_subQ (Finset.mem_of_mem_erase ht)
    have h3 : 3 ≤ t := by have := (hQ t htQ).1.two_le; have h2 : t ≠ 2 := fun h => (hQ t htQ).2 (by simp [h]); omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1
  have hT3 : ∏ t ∈ T3, β t ≤ β 5 *
      ((∏ t ∈ ({47} : Finset ℕ), (β t / (71 / 70 : ℝ) ^ ((t + 1).factorization 3))) * (71 / 70 : ℝ) ^ 3) :=
    (erase_five_prod_le hβ_nn).trans (mul_le_mul_of_nonneg_left hT3e (by rw [β_5]; norm_num))
  have hT3_nonneg : 0 ≤ ∏ t ∈ T3, β t := Finset.prod_nonneg fun t ht => by
    have h3 : 3 ≤ t := by have := (hQ t (hT3_subQ ht)).1.two_le; have h2 : t ≠ 2 := fun h => (hQ t (hT3_subQ ht)).2 (by simp [h]); omega
    have h3r : (3 : ℝ) ≤ t := by exact_mod_cast h3
    exact le_trans (div_nonneg (by linarith) (by linarith)) (β_range h3).1
  have hle := hmain.trans (mul_le_mul hM hT3 hT3_nonneg (by rw [β_7, β_31, β_127]; norm_num))
  rw [Finset.prod_singleton, β_5, β_7, β_31, β_127, β_47, v3_48] at hle
  norm_num at hle

-- Section 5. Peeling helpers and main reduction theorem.

private lemma peel_step {Q : Finset ℕ} {p k e C₁ C₂ : ℕ} (hp : p ∈ Q)
    (hk2 : (p + 1).factorization 2 = k) (hk3 : (p + 1).factorization 3 = e)
    (hC : 2 ^ k * C₁ * p = (p + 1) * C₂)
    {s : ℕ}
    (hE : (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + s) + 1) * (∏ x ∈ Q, (x + 1)) =
      2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * C₁ * (∏ x ∈ Q, x)) :
    (∑ x ∈ Q, (x + 1).factorization 2) = (∑ x ∈ Q.erase p, (x + 1).factorization 2) + k ∧
    (∑ x ∈ Q, (x + 1).factorization 3) = (∑ x ∈ Q.erase p, (x + 1).factorization 3) + e ∧
    (2 ^ ((∑ x ∈ Q.erase p, (x + 1).factorization 2) + (k + s)) + 1) * (∏ x ∈ Q.erase p, (x + 1)) =
      2 ^ (∑ x ∈ Q.erase p, (x + 1).factorization 2) * C₂ * (∏ x ∈ Q.erase p, x) := by
  have hw2 : (∑ x ∈ Q, (x + 1).factorization 2) = (∑ x ∈ Q.erase p, (x + 1).factorization 2) + k := by
    have := Finset.add_sum_erase Q (fun x => (x + 1).factorization 2) hp
    omega
  have hw3 : (∑ x ∈ Q, (x + 1).factorization 3) = (∑ x ∈ Q.erase p, (x + 1).factorization 3) + e := by
    have := Finset.add_sum_erase Q (fun x => (x + 1).factorization 3) hp
    omega
  refine ⟨hw2, hw3, ?_⟩
  have hps : ∏ x ∈ Q, (x + 1) = (p + 1) * ∏ x ∈ Q.erase p, (x + 1) :=
    (Finset.mul_prod_erase Q (fun x => x + 1) hp).symm
  have hpx : ∏ x ∈ Q, x = p * ∏ x ∈ Q.erase p, x :=
    (Finset.mul_prod_erase Q (fun x => x) hp).symm
  rw [hw2, hps, hpx] at hE
  have hpow : 2 ^ ((∑ x ∈ Q.erase p, (x + 1).factorization 2) + k) =
      2 ^ (∑ x ∈ Q.erase p, (x + 1).factorization 2) * 2 ^ k := pow_add _ _ _
  rw [hpow] at hE
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p)
  have hexp : (∑ x ∈ Q.erase p, (x + 1).factorization 2) + (k + s) =
      (∑ x ∈ Q.erase p, (x + 1).factorization 2) + k + s := by omega
  rw [hexp]
  calc (p + 1) * ((2 ^ ((∑ x ∈ Q.erase p, (x + 1).factorization 2) + k + s) + 1) * ∏ x ∈ Q.erase p, (x + 1))
      = (2 ^ ((∑ x ∈ Q.erase p, (x + 1).factorization 2) + k + s) + 1) * ((p + 1) * ∏ x ∈ Q.erase p, (x + 1)) := by ring
    _ = 2 ^ (∑ x ∈ Q.erase p, (x + 1).factorization 2) * 2 ^ k * C₁ * (p * ∏ x ∈ Q.erase p, x) := hE
    _ = 2 ^ (∑ x ∈ Q.erase p, (x + 1).factorization 2) * (2 ^ k * C₁ * p) * ∏ x ∈ Q.erase p, x := by ring
    _ = (p + 1) * (2 ^ (∑ x ∈ Q.erase p, (x + 1).factorization 2) * C₂ * ∏ x ∈ Q.erase p, x) := by rw [hC]; ring

private lemma unpeel_kernel {T : Finset ℕ} {p k e C : ℕ}
    (hpT : p ∉ T) (hk2 : (p + 1).factorization 2 = k) (hk3 : (p + 1).factorization 3 + e = 4)
    (hC : 2 ^ k * 243 * p = (p + 1) * C)
    (hw3 : ∑ x ∈ T, (x + 1).factorization 3 = e)
    (hE : (2 ^ ((∑ x ∈ T, (x + 1).factorization 2) + k + 7) + 1) * (∏ x ∈ T, (x + 1)) =
      2 ^ (∑ x ∈ T, (x + 1).factorization 2) * C * (∏ x ∈ T, x)) :
    (∑ x ∈ insert p T, (x + 1).factorization 2) = (∑ x ∈ T, (x + 1).factorization 2) + k ∧
    (∑ x ∈ insert p T, (x + 1).factorization 3) = 4 ∧
    (2 ^ ((∑ x ∈ insert p T, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ insert p T, (x + 1)) =
      2 ^ (∑ x ∈ insert p T, (x + 1).factorization 2) * 243 * (∏ x ∈ insert p T, x) := by
  have hw2 : (∑ x ∈ insert p T, (x + 1).factorization 2) = (∑ x ∈ T, (x + 1).factorization 2) + k := by
    rw [Finset.sum_insert hpT, hk2]; omega
  have hw3' : (∑ x ∈ insert p T, (x + 1).factorization 3) = 4 := by
    rw [Finset.sum_insert hpT, hw3]; exact hk3
  refine ⟨hw2, hw3', ?_⟩
  rw [hw2, Finset.prod_insert hpT, Finset.prod_insert hpT]
  calc (2 ^ ((∑ x ∈ T, (x + 1).factorization 2) + k + 7) + 1) * ((p + 1) * ∏ x ∈ T, (x + 1))
      = (p + 1) * ((2 ^ ((∑ x ∈ T, (x + 1).factorization 2) + k + 7) + 1) * ∏ x ∈ T, (x + 1)) := by ring
    _ = (p + 1) * (2 ^ (∑ x ∈ T, (x + 1).factorization 2) * C * ∏ x ∈ T, x) := by rw [hE]
    _ = 2 ^ (∑ x ∈ T, (x + 1).factorization 2) * ((p + 1) * C) * ∏ x ∈ T, x := by ring
    _ = 2 ^ (∑ x ∈ T, (x + 1).factorization 2) * (2 ^ k * 243 * p) * ∏ x ∈ T, x := by rw [← hC]
    _ = 2 ^ ((∑ x ∈ T, (x + 1).factorization 2) + k) * 243 * (p * ∏ x ∈ T, x) := by rw [pow_add]; ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨max B1 (max B2 B3), fun p k e C hkern T hT hpT hodd hv3 hw3 hE => ?_⟩
  set Q := insert p T
  have hQ_info : (∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) ∧
      (∑ x ∈ Q, (x + 1).factorization 2) = (∑ x ∈ T, (x + 1).factorization 2) + k ∧
      (∑ x ∈ Q, (x + 1).factorization 3) = 4 ∧
      (2 ^ ((∑ x ∈ Q, (x + 1).factorization 2) + 7) + 1) * (∏ x ∈ Q, (x + 1)) =
        2 ^ (∑ x ∈ Q, (x + 1).factorization 2) * 243 * (∏ x ∈ Q, x) ∧
      1 ≤ k := by
    rcases hkern with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := unpeel_kernel hpT v2_6 (by rw [v3_6]) (by norm_num) hw3 hE
      refine ⟨fun x hx => ?_, h1, h2, h3, by omega⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact ⟨by norm_num, by decide⟩
      · exact hT x hxT
    · obtain ⟨h1, h2, h3⟩ := unpeel_kernel hpT v2_12 (by rw [v3_12]) (by norm_num) hw3 hE
      refine ⟨fun x hx => ?_, h1, h2, h3, by omega⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact ⟨by norm_num, by decide⟩
      · exact hT x hxT
    · obtain ⟨h1, h2, h3⟩ := unpeel_kernel hpT v2_18 (by rw [v3_18]) (by norm_num) hw3 hE
      refine ⟨fun x hx => ?_, h1, h2, h3, by omega⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact ⟨by norm_num, by decide⟩
      · exact hT x hxT
  obtain ⟨hQ, hw2Q, hw3Q, hEQ, hk1⟩ := hQ_info
  rw [← hw2Q] at hodd hv3 ⊢
  have ha9 : 9 ≤ (∑ x ∈ Q, (x + 1).factorization 2) + 7 := by
    rcases hodd with ⟨m, hm⟩
    omega
  have h5Q : 5 ∈ Q := five_mem_Q hQ ha9 hw3Q hEQ
  have h7Q : 7 ∈ Q := seven_mem_Q hQ ha9 hw3Q hEQ h5Q
  have h11_17 : 11 ∈ Q ∨ 17 ∈ Q := eleven_or_seventeen_mem_Q hQ ha9 hw3Q hEQ h5Q
  -- Peel 5 and 7 first: Q5 = Q.erase 5, Q57 = Q5.erase 7.
  obtain ⟨hw2_5, hw3_5, hE5⟩ := peel_step (k := 1) (e := 1) (s := 7) (C₁ := 243) (C₂ := 405) h5Q v2_6 v3_6 (by norm_num) hEQ
  have h7Q5 : 7 ∈ Q.erase 5 := Finset.mem_erase.mpr ⟨by decide, h7Q⟩
  obtain ⟨hw2_7, hw3_7, hE57⟩ := peel_step (k := 3) (e := 0) (s := 8) (C₁ := 405) (C₂ := 2835) h7Q5 v2_8 v3_8 (by norm_num) hE5
  set Q57 := (Q.erase 5).erase 7
  have hw2_57 : (∑ x ∈ Q, (x + 1).factorization 2) = (∑ x ∈ Q57, (x + 1).factorization 2) + 4 := by omega
  have hw3_57 : (∑ x ∈ Q57, (x + 1).factorization 3) = 3 := by omega
  have hQ57_sub : Q57 ⊆ Q := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  by_cases h11Q : 11 ∈ Q
  · have h11_57 : 11 ∈ Q57 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h11Q⟩⟩
    obtain ⟨hw2_11, hw3_11, hE11⟩ := peel_step (k := 2) (e := 1) (s := 11) (C₁ := 2835) (C₂ := 10395) h11_57 v2_12 v3_12 (by norm_num) hE57
    set Q11 := Q57.erase 11
    by_cases h17Q : 17 ∈ Q
    · -- Case H1: 5, 7, 11, 17 all in Q!
      have h17_11 : 17 ∈ Q11 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17Q⟩⟩⟩
      obtain ⟨hw2_17, hw3_17, hE17⟩ := peel_step (k := 1) (e := 2) (s := 13) (C₁ := 10395) (C₂ := 19635) h17_11 v2_18 v3_18 (by norm_num) hE11
      set R := Q11.erase 17
      have hw2_R : (∑ x ∈ Q, (x + 1).factorization 2) + 7 = (∑ x ∈ R, (x + 1).factorization 2) + 14 := by omega
      have hw3_R : (∑ x ∈ R, (x + 1).factorization 3) = 0 := by omega
      have hR_good : ∀ x ∈ R, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ) := by
        intro x hx
        have hx17 : x ≠ 17 := Finset.ne_of_mem_erase hx
        have hx11 : x ≠ 11 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hx7 : x ≠ 7 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        have hx5 : x ≠ 5 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        have hxQ : x ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        refine ⟨(hQ x hxQ).1, fun hmem => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hQ 2 hxQ).2 (by decide)
        · exact (hQ 3 hxQ).2 (by decide)
        · exact hx5 rfl
        · exact hx7 rfl
        · exact hx11 rfl
        · exact hx17 rfl
        · exact (hQ 23 hxQ).2 (by decide)
        · exact (hQ 137 hxQ).2 (by decide)
        · exact (hQ 547 hxQ).2 (by decide)
      have hno3 : ∀ x ∈ R, ¬ 3 ∣ x + 1 := fun x hx h3d => by
        have hpos : 1 ≤ (x + 1).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x)).mp (by simpa using h3d)
        have h0 : (x + 1).factorization 3 = 0 := (Finset.sum_eq_zero_iff.mp hw3_R) x hx
        omega
      rw [hw2_R] at hodd hv3 ⊢
      exact (hB1 R hR_good hodd hv3 hno3 hE17).trans (le_max_left _ _)
    · -- Case H2: 5, 7, 11 in Q, 17 notin Q!
      have hw2_R : (∑ x ∈ Q, (x + 1).factorization 2) + 7 = (∑ x ∈ Q11, (x + 1).factorization 2) + 13 := by omega
      have hw3_R : (∑ x ∈ Q11, (x + 1).factorization 3) = 2 := by omega
      have hR_good : ∀ x ∈ Q11, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ) := by
        intro x hx
        have hx11 : x ≠ 11 := Finset.ne_of_mem_erase hx
        have hx7 : x ≠ 7 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hx5 : x ≠ 5 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        have hxQ : x ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        refine ⟨(hQ x hxQ).1, fun hmem => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hQ 2 hxQ).2 (by decide)
        · exact (hQ 3 hxQ).2 (by decide)
        · exact hx5 rfl
        · exact hx7 rfl
        · exact hx11 rfl
        · exact h17Q hxQ
        · exact (hQ 23 hxQ).2 (by decide)
        · exact (hQ 137 hxQ).2 (by decide)
        · exact (hQ 547 hxQ).2 (by decide)
      rw [hw2_R] at hodd hv3 ⊢
      exact (hB2 Q11 hR_good hodd hv3 hw3_R hE11).trans ((le_max_left _ _).trans (le_max_right _ _))
  · -- Case H3: 5, 7, 17 in Q, 11 notin Q!
    have h17Q : 17 ∈ Q := h11_17.resolve_left h11Q
    have h17_57 : 17 ∈ Q57 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17Q⟩⟩
    obtain ⟨hw2_17, hw3_17, hE17⟩ := peel_step (k := 1) (e := 2) (s := 11) (C₁ := 2835) (C₂ := 5355) h17_57 v2_18 v3_18 (by norm_num) hE57
    set Q17 := Q57.erase 17
    have hw2_R : (∑ x ∈ Q, (x + 1).factorization 2) + 7 = (∑ x ∈ Q17, (x + 1).factorization 2) + 12 := by omega
    have hw3_R : (∑ x ∈ Q17, (x + 1).factorization 3) = 1 := by omega
    have hR_good : ∀ x ∈ Q17, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ) := by
      intro x hx
      have hx17 : x ≠ 17 := Finset.ne_of_mem_erase hx
      have hx7 : x ≠ 7 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hx5 : x ≠ 5 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hxQ : x ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      refine ⟨(hQ x hxQ).1, fun hmem => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hQ 2 hxQ).2 (by decide)
      · exact (hQ 3 hxQ).2 (by decide)
      · exact hx5 rfl
      · exact hx7 rfl
      · exact h11Q hxQ
      · exact hx17 rfl
      · exact (hQ 23 hxQ).2 (by decide)
      · exact (hQ 137 hxQ).2 (by decide)
      · exact (hQ 547 hxQ).2 (by decide)
    rw [hw2_R] at hodd hv3 ⊢
    exact (hB3 Q17 hR_good hodd hv3 hw3_R hE17).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
