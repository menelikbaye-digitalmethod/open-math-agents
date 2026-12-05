import OMAStatements.S_oeis_a365026
import Mathlib

/-!
# Proof of Peter Bala's Supercongruence for Half-Integer Factorial Ratio (OEIS A365026)

-- Credit: Daniel Whorlow (@draonbioetl)

We prove that for every prime `p >= 5` and integers `n >= 0`, `r >= 1`,
`a (n * p ^ r) - a (n * p ^ (r - 1)) = p ^ (3 * r) * z` for some integer `z`, where
`a(n) = (5n)! * Gamma(9n/2 + 1) * Gamma(n/2 + 1) / ((2n)!^2 * Gamma(5n/2 + 1)^2 * n!)`.
-/

open scoped BigOperators
open Finset Polynomial

namespace OMA_A365026

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨t, rfl⟩
  exact ⟨(t : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : (p : ℤ) ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨t, rfl⟩
  exact ⟨t, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hcop, hq⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hcop, ?_⟩
  rw [hq]
  have hp : (p : ℚ) ^ k₂ = (p : ℚ) ^ (k₂ - k₁) * (p : ℚ) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hp]
  push_cast
  ring

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hcop, hq⟩
  exact ⟨-a, b, hcop, by rw [hq]; push_cast; ring⟩

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  rw [hq₁, hq₂]
  push_cast
  field_simp [hb₁0, hb₂0]

private lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hp h₂.neg

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  rw [hq₁, hq₂, pow_add]
  push_cast
  ring

private lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) (m : ℕ) :
    PDiv p (k * m) (q ^ m) := by
  induction m with
  | zero => simpa using PDiv.natCast p 1
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul h

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.zero p k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / d) := by
  rcases h with ⟨a, b, hb, hq⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  rw [hq]; push_cast; ring

private lemma PDiv.div_nat {p k d : ℕ} {q : ℚ} (hp : p.Prime) (h : PDiv p k q)
    (hd : 0 < d) (hv : padicValNat p d ≤ k) :
    PDiv p (k - padicValNat p d) (q / d) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hdv : p ^ v ∣ d := pow_padicValNat_dvd
  rcases hdv with ⟨u, hu⟩
  have hcop : Nat.Coprime u p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpu
    have hdv1 : p ^ (v + 1) ∣ d := by
      rcases hpu with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [hu, hw, pow_succ]; ring
    have hle := (padicValNat_dvd_iff_le hd.ne').mp hdv1
    omega
  rcases h with ⟨a, b, hb, hq⟩
  refine ⟨a, b * u, hb.mul_left hcop, ?_⟩
  rw [hq, hu]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpk : (p : ℚ) ^ k = (p : ℚ) ^ (k - v) * (p : ℚ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  rw [hpk]
  push_cast
  field_simp [hp0]

private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    (p : ℤ) ^ k ∣ n := by
  rcases h with ⟨a, b, hb, hq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have heq_q : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [hq]; field_simp [hb0]
  have heq_z : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast heq_q
  have hdvd : (p : ℤ) ^ k ∣ n * (b : ℤ) := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma PDiv.one_add_ne_zero {p : ℕ} {x : ℚ} (hp : p.Prime) (hx : PDiv p 1 x) :
    1 + x ≠ 0 := by
  intro h0
  have hneg : PDiv p 1 (-1 : ℤ) := by
    have : ((-1 : ℤ) : ℚ) = x := by push_cast; linarith
    rw [this]; exact hx
  have hdvd := PDiv.int_dvd_of_pdiv hp hneg
  simp only [pow_one, dvd_neg] at hdvd
  have h1 : p ∣ 1 := by exact_mod_cast hdvd
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma padicValNat_le_pred {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    padicValNat p d ≤ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hle : p ^ v ≤ d := Nat.le_of_dvd hd pow_padicValNat_dvd
  have h2 : v < 2 ^ v := Nat.lt_two_pow_self
  have h2p : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
  omega

private lemma four_mul_padicValNat_le {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : 0 < d) :
    4 * padicValNat p d ≤ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hle : p ^ v ≤ d := Nat.le_of_dvd hd pow_padicValNat_dvd
  have h5v : 4 * v + 1 ≤ 5 ^ v := by
    induction v with
    | zero => simp
    | succ v ih =>
      have : 5 ^ (v + 1) = 5 * 5 ^ v := by ring
      omega
  have h5p : 5 ^ v ≤ p ^ v := Nat.pow_le_pow_left h5 v
  omega

private lemma factorial_split_nat (p : ℕ) (hp : 1 ≤ p) (q r : ℕ) :
    (q * p + r).factorial =
      p ^ q * q.factorial *
        (∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) *
        (∏ j ∈ Finset.Icc 1 r, (q * p + j)) := by
  induction r with
  | zero =>
    simp only [add_zero, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, mul_one]
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : ((q + 1) * p).factorial =
          ((q + 1) * p) * (∏ j ∈ Finset.Icc 1 (p - 1), (q * p + j)) * (q * p).factorial := by
        have hrec : ∀ s : ℕ, (q * p + s).factorial =
            (∏ j ∈ Finset.Icc 1 s, (q * p + j)) * (q * p).factorial := by
          intro s
          induction s with
          | zero => simp
          | succ s ihs =>
            rw [show q * p + (s + 1) = (q * p + s) + 1 by omega, Nat.factorial_succ, ihs,
              show Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) by
                ext x; simp [Finset.mem_Icc]; omega,
              Finset.prod_insert (by simp)]
            ring
        have h1 := hrec (p - 1)
        have h2 : (q + 1) * p = (q * p + (p - 1)) + 1 := by rw [Nat.add_mul, one_mul]; omega
        rw [h2, Nat.factorial_succ, h1, ← h2]
        ring
      rw [hstep, ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
      ring
  | succ r ih =>
    rw [show q * p + (r + 1) = (q * p + r) + 1 by omega, Nat.factorial_succ, ih,
      show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
        ext x; simp [Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp)]
    ring

private lemma four_mul_padicValNat_factorial_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < p
    · have hnd : ¬ p ∣ n.factorial := by
        intro hd; have := hp.dvd_factorial.mp hd; omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, mul_zero]; exact Nat.zero_le _
    · set q := n / p
      set r := n % p
      have hqr : q * p + r = n := by simpa [mul_comm] using Nat.div_add_mod n p
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp.one_lt
      have hr_lt : r < p := Nat.mod_lt n hp.pos
      have hsplit := factorial_split_nat p (by omega) q r
      rw [hqr] at hsplit
      have hcop1 : Nat.Coprime (∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) p := by
        refine Nat.Coprime.prod_left fun u _ => Nat.Coprime.prod_left fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p u)).mp hd
        have := Nat.le_of_dvd (by omega) this; omega
      have hcop2 : Nat.Coprime (∏ j ∈ Finset.Icc 1 r, (q * p + j)) p := by
        refine Nat.Coprime.prod_left fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p q)).mp hd
        have := Nat.le_of_dvd (by omega) this; omega
      have hcop : Nat.Coprime
          ((∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) *
           (∏ j ∈ Finset.Icc 1 r, (q * p + j))) p := hcop1.mul_left hcop2
      have hval_cop : padicValNat p
          ((∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) *
           (∏ j ∈ Finset.Icc 1 r, (q * p + j))) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
      have hval : padicValNat p n.factorial = q + padicValNat p q.factorial := by
        rw [hsplit, mul_assoc (p ^ q * q.factorial),
          padicValNat.mul (mul_ne_zero (pow_ne_zero q hp.ne_zero) (Nat.factorial_ne_zero q))
            (by intro h0; rw [h0] at hcop; exact hp.ne_one (by simpa using hcop)),
          hval_cop, add_zero,
          padicValNat.mul (pow_ne_zero q hp.ne_zero) (Nat.factorial_ne_zero q),
          padicValNat.prime_pow]
      rw [hval, mul_add]
      have hih := ih q hq_lt
      have hmul : (p - 1) * q + q = q * p := by
        have : p = (p - 1) + 1 := by omega
        calc (p - 1) * q + q = ((p - 1) + 1) * q := by ring
          _ = p * q := by rw [← this]
          _ = q * p := mul_comm p q
      omega

-- Step 1: Truncated logarithm logM and its additivity + inversion lemmas
private def logM (M : ℕ) (x : ℚ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 M, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * x ^ m

private noncomputable def logM_poly (M : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.Icc 1 M, Polynomial.C ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * Polynomial.X ^ m

private lemma eval_logM_poly (M : ℕ) (x : ℚ) : (logM_poly M).eval x = logM M x := by
  simp [logM_poly, logM, Polynomial.eval_finsetSum]

private lemma natDegree_logM_poly_le (M : ℕ) : (logM_poly M).natDegree ≤ M := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  calc (Polynomial.C ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * Polynomial.X ^ m).natDegree
      ≤ (Polynomial.C ((-1 : ℚ) ^ (m - 1) / (m : ℚ))).natDegree + (Polynomial.X ^ m).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + m := Nat.add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le m)
    _ ≤ M := by omega

private lemma deriv_logM_poly (M : ℕ) :
    (1 + Polynomial.X) * Polynomial.derivative (logM_poly M) = 1 - (-Polynomial.X) ^ M := by
  have hd : Polynomial.derivative (logM_poly M) = ∑ k ∈ Finset.range M, (-Polynomial.X) ^ k := by
    simp only [logM_poly, map_sum, Polynomial.derivative_C_mul_X_pow]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (-Polynomial.X : Polynomial ℚ) ^ (m - 1) =
        Polynomial.C ((-1 : ℚ) ^ (m - 1)) * Polynomial.X ^ (m - 1) by
          rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
            mul_pow, map_pow]]
      congr 2
      field_simp [hm0]
  rw [hd]
  clear hd
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring


-- Step 2: Odd polynomial identity for S_m(n) = ∑_{u=0}^{n-1} (u*(u+1))^m
private def Sm (m n : ℕ) : ℚ :=
  ∑ u ∈ Finset.range n, ((u * (u + 1) : ℕ) : ℚ) ^ m

private noncomputable def descPoly (k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ))

private lemma descPoly_natDegree (k : ℕ) : (descPoly k).natDegree = k := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly, Finset.prod_range_succ]
    change (descPoly k * (Polynomial.X - Polynomial.C (k : ℤ))).natDegree = k + 1
    have hmon : (Polynomial.X - Polynomial.C (k : ℤ)).Monic := Polynomial.monic_X_sub_C _
    have hdeg1 : (Polynomial.X - Polynomial.C (k : ℤ)).natDegree = 1 := Polynomial.natDegree_X_sub_C _
    have hne : descPoly k ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval (k : ℤ)) h0
      simp only [descPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_zero, Finset.prod_eq_zero_iff] at this
      rcases this with ⟨i, hi, hiz⟩
      rw [Finset.mem_range] at hi; omega
    rw [mul_comm, hmon.natDegree_mul' hne, ih, hdeg1]; omega

private lemma descPoly_monic (k : ℕ) : (descPoly k).Monic := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly, Finset.prod_range_succ]
    exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma descPoly_diff (k : ℕ) :
    (descPoly (k + 1)).comp (Polynomial.X + 1) - descPoly (k + 1) =
      Polynomial.C ((k + 1 : ℕ) : ℤ) * descPoly k := by
  have h1 : (descPoly (k + 1)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * descPoly k := by
    simp only [descPoly, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    rw [Finset.prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, map_zero, sub_zero]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have h2 : descPoly (k + 1) = descPoly k * (Polynomial.X - Polynomial.C (k : ℤ)) := by
    simp only [descPoly, Finset.prod_range_succ]
  rw [h1, h2, Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

private lemma exists_descPoly_combo : ∀ (d : ℕ) (g : Polynomial ℤ), g.natDegree ≤ d →
    ∃ c : ℕ → ℤ, g = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * descPoly k := by
  intro d
  induction d with
  | zero =>
    intro g hg
    refine ⟨fun _ => g.coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    simp only [descPoly, Finset.range_zero, Finset.prod_empty, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hg)
  | succ d ih =>
    intro g hg
    set a := g.coeff (d + 1)
    set g' := g - Polynomial.C a * descPoly (d + 1)
    have hg'_deg : g'.natDegree ≤ d := by
      by_cases h0 : g' = 0
      · simp [h0]
      have hle : g'.natDegree ≤ d + 1 := by
        calc g'.natDegree ≤ max g.natDegree (Polynomial.C a * descPoly (d + 1)).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ max (d + 1) (0 + (d + 1)) := by
              gcongr
              calc (Polynomial.C a * descPoly (d + 1)).natDegree
                  ≤ (Polynomial.C a).natDegree + (descPoly (d + 1)).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + (d + 1) := by rw [descPoly_natDegree]; exact Nat.add_le_add_right (Polynomial.natDegree_C _).le _
          _ = d + 1 := by omega
      have hc0 : g'.coeff (d + 1) = 0 := by
        simp only [g', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hlc : (descPoly (d + 1)).coeff (d + 1) = 1 := by
          have h := (descPoly_monic (d + 1)).leadingCoeff
          rwa [Polynomial.leadingCoeff, descPoly_natDegree] at h
        rw [hlc, mul_one, sub_self]
      have hne : g'.natDegree ≠ d + 1 := by
        intro heq
        have := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, heq] at this
        exact this hc0
      omega
    obtain ⟨c, hc⟩ := ih g' hg'_deg
    refine ⟨fun k => if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ k ∈ Finset.range (d + 1), Polynomial.C (if k = d + 1 then a else c k) * descPoly k =
        ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * descPoly k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    rw [hsum, ← hc]
    simp [g']


private lemma sum_inv_sq_zmod_p {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ j ∈ Finset.Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfull : ∑ j ∈ Finset.Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [inv_zero, zero_pow two_ne_zero, add_zero]
    refine Finset.sum_bij (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff j p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have h1 := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
      exact h1
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine ⟨x.val, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ZMod.natCast_zmod_val x⟩
      · by_contra hlt; have : x.val = 0 := by omega
        exact hx0 (by rw [← ZMod.natCast_zmod_val x, this, Nat.cast_zero])
      · have := x.val_lt; omega
    · intro _ _; rfl
  rw [hfull]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h4ne : (4 : ZMod p) ≠ 1 := by
    intro h1
    have h3 : (3 : ZMod p) = 0 := by linear_combination h1
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hbij : ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2ne) _ _ fun x => rfl
  have hmul : (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    calc (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2
        = (4 : ZMod p) * ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 := by rw [hbij]
      _ = ∑ x : ZMod p, (4 : ZMod p) * ((2 * x)⁻¹) ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_inv, mul_pow, ← mul_assoc]
            have : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
              rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
            rw [this, one_mul]
  have h3s : ((4 : ZMod p) - 1) * ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp h3s).resolve_left (sub_ne_zero.mpr h4ne)

private lemma pdiv_sum_pair_inv {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    PDiv p 1 (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  set S : ℚ := ∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ)
  set F : ℕ := (p - 1).factorial
  have hF_cop : Nat.Coprime F p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; have := hp.dvd_factorial.mp hd; omega
  have h2S : 2 * S = ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) := by
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsym : ∑ j ∈ Finset.Icc (h + 1) (p - 1), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) = S := by
      refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        rw [show p - (p - j) = j by omega, mul_comm]
    rw [hsym]; ring
  set N : ℕ := ∑ j ∈ Finset.Icc 1 (p - 1), (F / j) * (F / (p - j))
  have hN_eq : (2 : ℚ) * S = (N : ℚ) / ((F * F : ℕ) : ℚ) := by
    rw [h2S]
    have hF0 : (F : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p - 1)
    have hterm : ∀ j ∈ Finset.Icc 1 (p - 1),
        (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) =
        (((F / j) * (F / (p - j)) : ℕ) : ℚ) / ((F * F : ℕ) : ℚ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : j ∣ F := Nat.dvd_factorial hj.1 hj.2
      have hj2 : (p - j) ∣ F := Nat.dvd_factorial (by omega) (by omega)
      have h1 : ((F / j : ℕ) : ℚ) * (j : ℚ) = (F : ℚ) := by exact_mod_cast Nat.div_mul_cancel hj1
      have h2 : ((F / (p - j) : ℕ) : ℚ) * ((p - j : ℕ) : ℚ) = (F : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hj2
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjp0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hFj0 : ((F / j : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hj1) (by omega)).ne'
      have hFpj0 : ((F / (p - j) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hj2) (by omega)).ne'
      push_cast
      rw [show (F : ℚ) * (F : ℚ) = (((F / j : ℕ) : ℚ) * (j : ℚ)) * (((F / (p - j) : ℕ) : ℚ) * ((p - j : ℕ) : ℚ)) by
        rw [h1, h2]]
      field_simp [hj0, hjp0, hFj0, hFpj0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
  have hN_dvd : p ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [N, Nat.cast_sum, Nat.cast_mul]
    have hterm_z : ∀ j ∈ Finset.Icc 1 (p - 1),
        ((F / j : ℕ) : ZMod p) * ((F / (p - j) : ℕ) : ZMod p) =
        -((F : ZMod p) ^ 2) * ((j : ZMod p)⁻¹) ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hjne : (j : ZMod p) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff j p).mp h0); omega
      have hjpne : ((p - j : ℕ) : ZMod p) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (p - j) p).mp h0); omega
      have h1 : ((F / j : ℕ) : ZMod p) = (F : ZMod p) * (j : ZMod p)⁻¹ := by
        have hdiv1 : j ∣ F := Nat.dvd_factorial hj.1 hj.2
        have hm : ((F / j : ℕ) : ZMod p) * (j : ZMod p) = (F : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv1]
        calc ((F / j : ℕ) : ZMod p) = ((F / j : ℕ) : ZMod p) * ((j : ZMod p) * (j : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hjne, mul_one]
          _ = (((F / j : ℕ) : ZMod p) * (j : ZMod p)) * (j : ZMod p)⁻¹ := by ring
          _ = (F : ZMod p) * (j : ZMod p)⁻¹ := by rw [hm]
      have h2 : ((F / (p - j) : ℕ) : ZMod p) = (F : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹ := by
        have hdiv2 : p - j ∣ F := Nat.dvd_factorial (by omega) (by omega)
        have hm : ((F / (p - j) : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p) = (F : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv2]
        calc ((F / (p - j) : ℕ) : ZMod p) =
              ((F / (p - j) : ℕ) : ZMod p) * (((p - j : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hjpne, mul_one]
          _ = (((F / (p - j) : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p)) * ((p - j : ℕ) : ZMod p)⁻¹ := by ring
          _ = (F : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹ := by rw [hm]
      have hpj : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [h1, h2, hpj, inv_neg]; ring
    rw [Finset.sum_congr rfl hterm_z, ← Finset.mul_sum, sum_inv_sq_zmod_p hp h5, mul_zero]
  have h2S_pdiv : PDiv p 1 ((2 : ℚ) * S) := by
    rw [hN_eq]
    exact (PDiv.natCast_pow_dvd (k := 1) (by simpa using hN_dvd)).div_nat_coprime (hF_cop.mul_left hF_cop)
  have h2cop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hSeq : S = ((2 : ℚ) * S) / (2 : ℕ) := by push_cast; ring
  rw [hSeq]
  exact h2S_pdiv.div_nat_coprime h2cop


-- ============================================================
-- Generalized logM_mul1, logM_prod1, PDiv_of_logM1 (for PDiv p 1 with truncation 2*K)
-- ============================================================

private lemma logM_mul1 {p K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {x y : ℚ}
    (hx : PDiv p 1 x) (hy : PDiv p 1 y) :
    PDiv p K (logM (2 * K) (x + y + x * y) - logM (2 * K) x - logM (2 * K) y) := by
  by_cases hK : K = 0
  · subst hK; simp [logM]; exact PDiv.zero p 0
  set M := 2 * K
  set u : Polynomial ℚ := Polynomial.C x + Polynomial.C (1 + x) * Polynomial.X
  set P : Polynomial ℚ := (logM_poly M).comp u - Polynomial.C (logM M x) - logM_poly M
  have hP0 : P.eval 0 = 0 := by
    have hlog0 : logM M 0 = 0 := by
      simp only [logM]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm; rw [zero_pow (by omega), mul_zero]
    simp only [P, u, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
      eval_logM_poly, hlog0, sub_self]
  have hPy : P.eval y = logM M (x + y + x * y) - logM M x - logM M y := by
    simp only [P, u, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_logM_poly]
    congr 2; ring
  have hPdeg : P.natDegree ≤ M := by
    have hudeg : u.natDegree ≤ 1 := by
      calc u.natDegree ≤ max (Polynomial.C x).natDegree (Polynomial.C (1 + x) * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 (0 + 1) := by
            gcongr
            · exact (Polynomial.natDegree_C _).le
            · calc (Polynomial.C (1 + x) * Polynomial.X).natDegree
                  ≤ (Polynomial.C (1 + x)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + 1 := Nat.add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le
        _ = 1 := rfl
    have hcomp : ((logM_poly M).comp u).natDegree ≤ M := by
      calc ((logM_poly M).comp u).natDegree ≤ (logM_poly M).natDegree * u.natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ M * 1 := Nat.mul_le_mul (natDegree_logM_poly_le M) hudeg
        _ = M := mul_one M
    calc P.natDegree ≤ max ((logM_poly M).comp u - Polynomial.C (logM M x)).natDegree (logM_poly M).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max (max ((logM_poly M).comp u).natDegree (Polynomial.C (logM M x)).natDegree) (logM_poly M).natDegree := by
          gcongr; exact Polynomial.natDegree_sub_le _ _
      _ ≤ M := by
          have := natDegree_logM_poly_le M
          have := (Polynomial.natDegree_C (logM M x)).le
          omega
  have h1x_ne : (1 + x : ℚ) ≠ 0 := PDiv.one_add_ne_zero hp hx
  set R : Polynomial ℚ := (-Polynomial.X) ^ M - (-u) ^ M
  have hode : (1 + Polynomial.X) * Polynomial.derivative P = R := by
    have hdu : Polynomial.derivative u = Polynomial.C (1 + x) := by
      simp [u, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X]
    have h1u : 1 + u = Polynomial.C (1 + x) * (1 + Polynomial.X) := by
      simp only [u, map_add, map_one]; ring
    have hdP : Polynomial.derivative P =
        (Polynomial.derivative (logM_poly M)).comp u * Polynomial.C (1 + x) -
        Polynomial.derivative (logM_poly M) := by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_comp, hdu,
        Polynomial.derivative_C, sub_zero]
      ring
    have hcomp_id := congrArg (fun q => Polynomial.comp q u) (deriv_logM_poly M)
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.neg_comp] at hcomp_id
    have hmul : Polynomial.C (1 + x) * ((1 + Polynomial.X) * Polynomial.derivative P) =
        Polynomial.C (1 + x) * R := by
      calc Polynomial.C (1 + x) * ((1 + Polynomial.X) * Polynomial.derivative P)
          = Polynomial.C (1 + x) * ((1 + u) * (Polynomial.derivative (logM_poly M)).comp u) -
            Polynomial.C (1 + x) * ((1 + Polynomial.X) * Polynomial.derivative (logM_poly M)) := by
              rw [hdP, h1u]; ring
        _ = Polynomial.C (1 + x) * (1 - (-u) ^ M) - Polynomial.C (1 + x) * (1 - (-Polynomial.X) ^ M) := by
              rw [hcomp_id, deriv_logM_poly]
        _ = Polynomial.C (1 + x) * R := by simp only [R]; ring
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h1x_ne) hmul
  have hR_coeff : ∀ j ≤ M, PDiv p (M - j) (R.coeff j) := by
    intro j hj
    have hu_neg : -u = Polynomial.C (-x) + Polynomial.C (-(1 + x)) * Polynomial.X := by
      simp only [u, map_neg]; ring
    have huM : ((-u) ^ M).coeff j =
        (Nat.choose M j : ℚ) * (-x) ^ (M - j) * (-(1 + x)) ^ j := by
      rw [hu_neg, add_pow, Polynomial.finsetSum_coeff]
      have hterm : ∀ i ∈ Finset.range (M + 1),
          ((Polynomial.C (-x)) ^ i * (Polynomial.C (-(1 + x)) * Polynomial.X) ^ (M - i) *
            (Nat.choose M i : Polynomial ℚ)).coeff j =
          if M - i = j then (Nat.choose M i : ℚ) * (-x) ^ i * (-(1 + x)) ^ (M - i) else 0 := by
        intro i _
        rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast]
        have hrew : Polynomial.C ((-x) ^ i) * (Polynomial.C ((-(1 + x)) ^ (M - i)) * Polynomial.X ^ (M - i)) *
              Polynomial.C (Nat.choose M i : ℚ) =
            Polynomial.C ((Nat.choose M i : ℚ) * (-x) ^ i * (-(1 + x)) ^ (M - i)) * Polynomial.X ^ (M - i) := by
          simp only [map_mul]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
        by_cases h : j = M - i
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_eq_single (M - j)]
      · rw [if_pos (by omega), show M - (M - j) = j by omega, Nat.choose_symm hj]
      · intro i hi hne; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    have hXM : ((-Polynomial.X : Polynomial ℚ) ^ M).coeff j =
        if j = M then (-1 : ℚ) ^ M else 0 := by
      rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow]
    rw [show R.coeff j = ((-Polynomial.X : Polynomial ℚ) ^ M).coeff j - ((-u) ^ M).coeff j from
      Polynomial.coeff_sub _ _ j, hXM, huM]
    have h1 : PDiv p (M - j) (if j = M then (-1 : ℚ) ^ M else 0) := by
      split_ifs with h
      · rw [h]; simp only [Nat.sub_self]
        exact ⟨(-1 : ℤ) ^ M, 1, Nat.coprime_one_left p, by push_cast; ring⟩
      · exact PDiv.zero p _
    have h2 : PDiv p (M - j) ((Nat.choose M j : ℚ) * (-x) ^ (M - j) * (-(1 + x)) ^ j) := by
      have hc : PDiv p 0 (Nat.choose M j : ℚ) := PDiv.natCast p _
      have hx' : PDiv p (M - j) ((-x) ^ (M - j)) := by simpa using hx.neg.pow (M - j)
      have h1x : PDiv p 0 (-(1 + x)) := ((PDiv.natCast p 1).add hp (hx.mono (Nat.zero_le 1))).neg
      have h1xj : PDiv p 0 ((-(1 + x)) ^ j) := by simpa using h1x.pow j
      simpa using (hc.mul hx').mul h1xj
    exact h1.sub hp h2
  have hdP_coeff : ∀ k < M, PDiv p (M - k) ((Polynomial.derivative P).coeff k) := by
    intro k hk
    induction k with
    | zero =>
      have h0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) hode
      simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_one_zero,
        Polynomial.coeff_X_zero, add_zero, one_mul] at h0
      rw [h0]
      exact hR_coeff 0 (Nat.zero_le M)
    | succ k ih =>
      have hk1 := congrArg (fun q : Polynomial ℚ => q.coeff (k + 1)) hode
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul] at hk1
      have heq : (Polynomial.derivative P).coeff (k + 1) =
          R.coeff (k + 1) - (Polynomial.derivative P).coeff k := by linarith
      rw [heq]
      exact (hR_coeff (k + 1) (by omega)).sub hp ((ih (by omega)).mono (by omega))
  have hP_eval : P.eval y =
      ∑ k ∈ Finset.range M, ((Polynomial.derivative P).coeff k / ((k + 1 : ℕ) : ℚ)) * y ^ (k + 1) := by
    rw [Polynomial.eval_eq_sum_range' (n := M + 1) (by omega), Finset.sum_range_succ']
    have hcoeff0 : P.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hP0
    rw [hcoeff0, pow_zero, mul_one, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Polynomial.coeff_derivative]
    push_cast
    field_simp [hk1]
  rw [← hPy, hP_eval]
  refine PDiv.sum hp (Finset.range M) _ fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hv4 := four_mul_padicValNat_le hp h5 (by omega : 0 < k + 1)
  have h1 := (hdP_coeff k hk).mul (hy.pow (k + 1))
  have hrew : (Polynomial.derivative P).coeff k / ((k + 1 : ℕ) : ℚ) * y ^ (k + 1) =
      ((Polynomial.derivative P).coeff k * y ^ (k + 1)) / ((k + 1 : ℕ) : ℚ) := by ring
  rw [hrew]
  have hdiv := h1.div_nat (d := k + 1) hp (by omega) (by omega)
  exact hdiv.mono (by omega)

private lemma logM_prod1 {ι : Type*} {p K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDiv p 1 (f i)) :
    PDiv p 1 ((∏ i ∈ s, (1 + f i)) - 1) ∧
    PDiv p K (logM (2 * K) ((∏ i ∈ s, (1 + f i)) - 1) - ∑ i ∈ s, logM (2 * K) (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, sub_zero]
    refine ⟨PDiv.zero p 1, ?_⟩
    have h0 : logM (2 * K) 0 = 0 := by
      simp only [logM]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm; rw [zero_pow (by omega), mul_zero]
    rw [h0]; exact PDiv.zero p K
  | @insert a s ha ih =>
    obtain ⟨hprod1, hlog_s⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    set x := f a
    set y := (∏ i ∈ s, (1 + f i)) - 1
    have hprod_eq : (∏ i ∈ insert a s, (1 + f i)) - 1 = x + y + x * y := by
      rw [Finset.prod_insert ha]; simp only [x, y]; ring
    rw [hprod_eq, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · exact (hfa.add hp hprod1).add hp ((hfa.mul hprod1).mono (by decide))
    · have hstep := logM_mul1 (K := K) hp h5 hfa hprod1
      have hrew : logM (2 * K) (x + y + x * y) - (logM (2 * K) x + ∑ i ∈ s, logM (2 * K) (f i)) =
          (logM (2 * K) (x + y + x * y) - logM (2 * K) x - logM (2 * K) y) +
          (logM (2 * K) y - ∑ i ∈ s, logM (2 * K) (f i)) := by ring
      rw [hrew]
      exact hstep.add hp hlog_s

private lemma PDiv_of_logM1 {p K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {q : ℚ}
    (hq1 : PDiv p 1 q) (hlog : PDiv p K (logM (2 * K) q)) : PDiv p K q := by
  by_cases hK : K ≤ 1
  · exact hq1.mono hK
  suffices h : ∀ k ≤ K, 1 ≤ k → PDiv p k q from h K le_rfl (by omega)
  intro k hk hk1
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact hq1
    · have hqk : PDiv p k q := ih (by omega) (by omega)
      have hsplit : logM (2 * K) q =
          q + ∑ m ∈ Finset.Icc 2 (2 * K), ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m := by
        simp only [logM]
        rw [show Finset.Icc 1 (2 * K) = insert 1 (Finset.Icc 2 (2 * K)) by
              ext x; simp [Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp)]
        simp
      have hrest : PDiv p (k + 1) (∑ m ∈ Finset.Icc 2 (2 * K), ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m) := by
        refine PDiv.sum hp _ _ fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hqm : PDiv p (k * m) (q ^ m) := hqk.pow m
        have h1 : PDiv p (k * m) ((-1 : ℚ) ^ (m - 1) * q ^ m) := by
          have hs : PDiv p 0 ((-1 : ℚ) ^ (m - 1)) :=
            ⟨(-1 : ℤ) ^ (m - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
          simpa using hs.mul hqm
        have hv_bound : k + 1 + padicValNat p m ≤ k * m := by
          by_cases hm2 : m = 2
          · subst hm2
            have hv2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (by
              intro hd; have := Nat.le_of_dvd (by decide) hd; omega)
            omega
          · have hv4 := four_mul_padicValNat_le hp h5 (by omega : 0 < m)
            have hk1' : 1 ≤ k := by omega
            have hm3 : 3 ≤ m := by omega
            have hkm : m - 1 ≤ k * (m - 1) := Nat.le_mul_of_pos_left (m - 1) hk1'
            rw [Nat.mul_sub_left_distrib, mul_one] at hkm
            omega
        have hdiv := h1.div_nat (d := m) hp (by omega) (by omega)
        have hrew : ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m = ((-1 : ℚ) ^ (m - 1) * q ^ m) / (m : ℚ) := by ring
        rw [hrew]
        exact hdiv.mono (by omega)
      have hq_eq : q = logM (2 * K) q - ∑ m ∈ Finset.Icc 2 (2 * K), ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m := by
        linarith
      rw [hq_eq]
      exact (hlog.mono hk).sub hp hrest

-- ============================================================
-- Step 2: Odd integer polynomials for Sm and Tm + half inverse-square sum
-- ============================================================

private lemma coeff_comp_neg_X (Q : Polynomial ℤ) (k : ℕ) :
    (Q.comp (-Polynomial.X)).coeff k = (-1 : ℤ) ^ k * Q.coeff k := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp,
      show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]; ring
    · ring

private lemma Sm_poly_odd (m : ℕ) :
    ∃ P : Polynomial ℤ, (∀ k : ℕ, Even k → P.coeff k = 0) ∧
      ∀ n : ℕ, ((P.eval (n : ℤ) : ℤ) : ℚ) = ((2 * m + 1).factorial : ℚ) * Sm m n := by
  set g : Polynomial ℤ := (Polynomial.X * (Polynomial.X + 1)) ^ m
  have hg_deg : g.natDegree ≤ 2 * m := by
    have h2 : (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree ≤ 2 := by
      calc (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree
          ≤ Polynomial.X.natDegree + (Polynomial.X + 1 : Polynomial ℤ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := by
            gcongr
            · exact Polynomial.natDegree_X_le
            · calc (Polynomial.X + 1 : Polynomial ℤ).natDegree
                  ≤ max Polynomial.X.natDegree (1 : Polynomial ℤ).natDegree := Polynomial.natDegree_add_le _ _
                _ ≤ 1 := by simp
        _ = 2 := rfl
    calc g.natDegree ≤ m * (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ m * 2 := Nat.mul_le_mul_left m h2
      _ = 2 * m := mul_comm m 2
  obtain ⟨d, hd⟩ := exists_descPoly_combo (2 * m) g hg_deg
  set F : ℕ := (2 * m + 1).factorial
  set P : Polynomial ℤ := ∑ k ∈ Finset.range (2 * m + 1),
    Polynomial.C (d k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1)
  have hP0 : P.eval 0 = 0 := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hdesc0 : (descPoly (k + 1)).eval 0 = 0 := by
      simp only [descPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
    rw [hdesc0, mul_zero]
  have hP_diff : P.comp (Polynomial.X + 1) - P = Polynomial.C (F : ℤ) * g := by
    simp only [P, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (2 * m + 1),
        Polynomial.C (d k * ((F / (k + 1) : ℕ) : ℤ)) * (descPoly (k + 1)).comp (Polynomial.X + 1) -
        Polynomial.C (d k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1) =
        Polynomial.C (F : ℤ) * (Polynomial.C (d k) * descPoly k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← mul_sub, descPoly_diff]
      have hdvd : (k + 1) ∣ F := Nat.dvd_factorial (Nat.succ_pos k) (by omega)
      have hF : ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) = (F : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← mul_assoc, ← map_mul, show d k * ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) =
        (F : ℤ) * d k by linear_combination d k * hF, map_mul, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hd]
  have hP_eval : ∀ n : ℕ, ((P.eval (n : ℤ) : ℤ) : ℚ) = (F : ℚ) * Sm m n := by
    intro n
    induction n with
    | zero => simp [Sm, hP0]
    | succ n ih =>
      have h1 := congrArg (Polynomial.eval (n : ℤ)) hP_diff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C] at h1
      have hgn : g.eval (n : ℤ) = ((n * (n + 1) : ℕ) : ℤ) ^ m := by simp [g]
      have hnext : P.eval ((n + 1 : ℕ) : ℤ) = P.eval (n : ℤ) + (F : ℤ) * ((n * (n + 1) : ℕ) : ℤ) ^ m := by
        rw [hgn] at h1; push_cast at h1 ⊢; linarith
      rw [hnext, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast, ih]
      simp only [Sm, Finset.sum_range_succ, mul_add]
  have hP_odd : P.comp (-Polynomial.X) + P = 0 := by
    set H : Polynomial ℤ := P.comp (-Polynomial.X) + P
    have hH0 : H.eval 0 = 0 := by simp [H, hP0]
    have hHstep : H.comp (Polynomial.X + 1) - H = 0 := by
      have h1 : (P.comp (-Polynomial.X)).comp (Polynomial.X + 1) - P.comp (-Polynomial.X) =
          -(P.comp (Polynomial.X + 1) - P).comp (-Polynomial.X - 1) := by
        simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.neg_comp,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
        have hrew1 : -(Polynomial.X + 1 : Polynomial ℤ) = -Polynomial.X - 1 := by ring
        have hrew2 : (-Polynomial.X - 1 : Polynomial ℤ) + 1 = -Polynomial.X := by ring
        rw [hrew1, hrew2]; ring
      have hgsym : g.comp (-Polynomial.X - 1) = g := by
        simp only [g, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.one_comp]
        congr 1; ring
      have hHdiff : H.comp (Polynomial.X + 1) - H =
          ((P.comp (-Polynomial.X)).comp (Polynomial.X + 1) - P.comp (-Polynomial.X)) +
          (P.comp (Polynomial.X + 1) - P) := by
        simp only [H, Polynomial.add_comp]; ring
      rw [hHdiff, h1, hP_diff, Polynomial.mul_comp, Polynomial.C_comp, hgsym, neg_add_cancel]
    have hHn : ∀ n : ℕ, H.eval (n : ℤ) = 0 := by
      intro n
      induction n with
      | zero => simpa using hH0
      | succ n ih =>
        have := congrArg (Polynomial.eval (n : ℤ)) hHstep
        simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at this
        push_cast; linarith
    by_contra hne
    have hinf : Set.Infinite {x : ℤ | H.IsRoot x} := by
      refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℤ))) ?_
        (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨n, rfl⟩; exact hHn n
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  refine ⟨P, fun k hk => ?_, hP_eval⟩
  have h0 := congrArg (fun q : Polynomial ℤ => q.coeff k) hP_odd
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at h0
  rw [coeff_comp_neg_X, hk.neg_one_pow, one_mul] at h0
  omega

private def Tm (d k : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (k : ℚ) ^ (2 * d) + ∑ v ∈ Finset.range ((k - 1) / 2), ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d)

private lemma Tm_poly_odd (d : ℕ) :
    ∃ P : Polynomial ℤ, (∀ j : ℕ, Even j → P.coeff j = 0) ∧
      ∀ s : ℕ, ((P.eval ((2 * s + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
        ((2 ^ (2 * d + 1) * (2 * d + 1).factorial : ℕ) : ℚ) * Tm d (2 * s + 1) := by
  set g : Polynomial ℤ := (Polynomial.C 2 * Polynomial.X + 1) ^ (2 * d)
  have hg_deg : g.natDegree ≤ 2 * d := by
    have h1 : (Polynomial.C 2 * Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 := by
      calc (Polynomial.C 2 * Polynomial.X + 1 : Polynomial ℤ).natDegree
          ≤ max (Polynomial.C 2 * Polynomial.X : Polynomial ℤ).natDegree (1 : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max (0 + 1) 0 := by
            gcongr
            · calc (Polynomial.C 2 * Polynomial.X : Polynomial ℤ).natDegree
                  ≤ (Polynomial.C (2 : ℤ)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + 1 := Nat.add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le
            · simp
        _ = 1 := rfl
    calc g.natDegree ≤ (2 * d) * (Polynomial.C 2 * Polynomial.X + 1 : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ (2 * d) * 1 := Nat.mul_le_mul_left _ h1
      _ = 2 * d := mul_one _
  obtain ⟨c, hc⟩ := exists_descPoly_combo (2 * d) g hg_deg
  set F : ℕ := (2 * d + 1).factorial
  set Q : Polynomial ℤ := ∑ k ∈ Finset.range (2 * d + 1),
    Polynomial.C (c k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1)
  have hQdeg : Q.natDegree ≤ 2 * d + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    calc (Polynomial.C (c k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1)).natDegree
        ≤ (Polynomial.C (c k * ((F / (k + 1) : ℕ) : ℤ))).natDegree + (descPoly (k + 1)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (k + 1) := by rw [descPoly_natDegree]; exact Nat.add_le_add_right (Polynomial.natDegree_C _).le _
      _ ≤ 2 * d + 1 := by omega
  have hQ0 : Q.eval 0 = 0 := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hdesc0 : (descPoly (k + 1)).eval 0 = 0 := by
      simp only [descPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
    rw [hdesc0, mul_zero]
  have hQ_diff : Q.comp (Polynomial.X + 1) - Q = Polynomial.C (F : ℤ) * g := by
    simp only [Q, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (2 * d + 1),
        Polynomial.C (c k * ((F / (k + 1) : ℕ) : ℤ)) * (descPoly (k + 1)).comp (Polynomial.X + 1) -
        Polynomial.C (c k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1) =
        Polynomial.C (F : ℤ) * (Polynomial.C (c k) * descPoly k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← mul_sub, descPoly_diff]
      have hdvd : (k + 1) ∣ F := Nat.dvd_factorial (Nat.succ_pos k) (by omega)
      have hF : ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) = (F : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← mul_assoc, ← map_mul, show c k * ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) =
        (F : ℤ) * c k by linear_combination c k * hF, map_mul, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hc]
  have hQ_eval : ∀ s : ℕ, Q.eval (s : ℤ) = (F : ℤ) * ∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℤ) ^ (2 * d) := by
    intro s
    induction s with
    | zero => simp [hQ0]
    | succ s ih =>
      have h1 := congrArg (Polynomial.eval (s : ℤ)) hQ_diff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C] at h1
      have hgs : g.eval (s : ℤ) = ((2 * s + 1 : ℕ) : ℤ) ^ (2 * d) := by simp [g]
      rw [hgs] at h1
      rw [Finset.sum_range_succ, mul_add, ← ih]
      push_cast at h1 ⊢; linarith
  set P : Polynomial ℤ :=
    Polynomial.C ((2 : ℤ) ^ (2 * d) * (F : ℤ)) * Polynomial.X ^ (2 * d) +
    ∑ i ∈ Finset.range (2 * d + 2),
      Polynomial.C (Q.coeff i * (2 : ℤ) ^ (2 * d + 1 - i)) * (Polynomial.X - 1) ^ i
  have hP_eval_int : ∀ s : ℕ, P.eval ((2 * s + 1 : ℕ) : ℤ) =
      (2 : ℤ) ^ (2 * d) * (F : ℤ) * ((2 * s + 1 : ℕ) : ℤ) ^ (2 * d) +
      (2 : ℤ) ^ (2 * d + 1) * (F : ℤ) * ∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℤ) ^ (2 * d) := by
    intro s
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_one]
    congr 1
    have hsum : ∑ i ∈ Finset.range (2 * d + 2),
          Q.coeff i * (2 : ℤ) ^ (2 * d + 1 - i) * (((2 * s + 1 : ℕ) : ℤ) - 1) ^ i =
        (2 : ℤ) ^ (2 * d + 1) * Q.eval (s : ℤ) := by
      rw [Polynomial.eval_eq_sum_range' (n := 2 * d + 2) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hsub : (((2 * s + 1 : ℕ) : ℤ) - 1) = 2 * (s : ℤ) := by push_cast; ring
      rw [hsub, mul_pow]
      calc Q.coeff i * (2 : ℤ) ^ (2 * d + 1 - i) * ((2 : ℤ) ^ i * (s : ℤ) ^ i)
          = ((2 : ℤ) ^ (2 * d + 1 - i) * (2 : ℤ) ^ i) * (Q.coeff i * (s : ℤ) ^ i) := by ring
        _ = (2 : ℤ) ^ (2 * d + 1) * (Q.coeff i * (s : ℤ) ^ i) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsum, hQ_eval s]; ring
  have hP_eval : ∀ s : ℕ, ((P.eval ((2 * s + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
      ((2 ^ (2 * d + 1) * F : ℕ) : ℚ) * Tm d (2 * s + 1) := by
    intro s
    rw [hP_eval_int s]
    simp only [Tm, show (2 * s + 1 - 1) / 2 = s by omega]
    push_cast
    rw [pow_succ]
    ring
  have hP_diff : P.comp (Polynomial.X + Polynomial.C 2) - P =
      Polynomial.C ((2 : ℤ) ^ (2 * d) * (F : ℤ)) *
        ((Polynomial.X + Polynomial.C 2) ^ (2 * d) + Polynomial.X ^ (2 * d)) := by
    set D : Polynomial ℤ := P.comp (Polynomial.X + Polynomial.C 2) - P -
      Polynomial.C ((2 : ℤ) ^ (2 * d) * (F : ℤ)) *
        ((Polynomial.X + Polynomial.C 2) ^ (2 * d) + Polynomial.X ^ (2 * d))
    suffices hD0 : D = 0 by exact sub_eq_zero.mp hD0
    by_contra hne
    have hinf : Set.Infinite {x : ℤ | D.IsRoot x} := by
      refine Set.Infinite.mono (s := Set.range (fun s : ℕ => ((2 * s + 1 : ℕ) : ℤ))) ?_
        (Set.infinite_range_of_injective (fun a b hab => by
          have : 2 * a + 1 = 2 * b + 1 := by exact_mod_cast hab
          omega))
      rintro _ ⟨s, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, D, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow]
      have hev1 : ((2 * s + 1 : ℕ) : ℤ) + 2 = ((2 * (s + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hev1, hP_eval_int (s + 1), hP_eval_int s, Finset.sum_range_succ, mul_add]
      rw [pow_succ (2 : ℤ) (2 * d)]
      ring
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  have hP_odd : P.comp (-Polynomial.X) + P = 0 := by
    set H : Polynomial ℤ := P.comp (-Polynomial.X) + P
    have hHstep : H.comp (Polynomial.X + Polynomial.C 2) - H = 0 := by
      have h1 : (P.comp (-Polynomial.X)).comp (Polynomial.X + Polynomial.C 2) - P.comp (-Polynomial.X) =
          -(P.comp (Polynomial.X + Polynomial.C 2) - P).comp (-Polynomial.X - Polynomial.C 2) := by
        simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.neg_comp,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
        have hrew1 : -(Polynomial.X + Polynomial.C 2 : Polynomial ℤ) = -Polynomial.X - Polynomial.C 2 := by ring
        have hrew2 : (-Polynomial.X - Polynomial.C 2 : Polynomial ℤ) + Polynomial.C 2 = -Polynomial.X := by ring
        rw [hrew1, hrew2]; ring
      have hsym : ((Polynomial.X + Polynomial.C 2 : Polynomial ℤ) ^ (2 * d) + Polynomial.X ^ (2 * d)).comp
            (-Polynomial.X - Polynomial.C 2) =
          (Polynomial.X + Polynomial.C 2 : Polynomial ℤ) ^ (2 * d) + Polynomial.X ^ (2 * d) := by
        simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp]
        have hrew1 : (-Polynomial.X - Polynomial.C 2 : Polynomial ℤ) + Polynomial.C 2 = -Polynomial.X := by ring
        have hrew2 : (-Polynomial.X - Polynomial.C 2 : Polynomial ℤ) = -(Polynomial.X + Polynomial.C 2) := by ring
        rw [hrew1, hrew2, Even.neg_pow ⟨d, by omega⟩, Even.neg_pow ⟨d, by omega⟩, add_comm]
      have hHdiff : H.comp (Polynomial.X + Polynomial.C 2) - H =
          ((P.comp (-Polynomial.X)).comp (Polynomial.X + Polynomial.C 2) - P.comp (-Polynomial.X)) +
          (P.comp (Polynomial.X + Polynomial.C 2) - P) := by
        simp only [H, Polynomial.add_comp]; ring
      rw [hHdiff, h1, hP_diff, Polynomial.mul_comp, Polynomial.C_comp, hsym, neg_add_cancel]
    have hH1 : H.eval 1 = 0 := by
      have h1 := congrArg (Polynomial.eval (-1 : ℤ)) hP_diff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow] at h1
      have hP1 : P.eval 1 = (2 : ℤ) ^ (2 * d) * (F : ℤ) := by
        simpa using hP_eval_int 0
      have hneg1 : (-1 : ℤ) ^ (2 * d) = 1 := Even.neg_one_pow ⟨d, by omega⟩
      simp only [H, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      rw [show (-1 : ℤ) + 2 = 1 by ring, one_pow, hneg1, hP1] at h1
      linarith
    have hHs : ∀ s : ℕ, H.eval ((2 * s + 1 : ℕ) : ℤ) = 0 := by
      intro s
      induction s with
      | zero => simpa using hH1
      | succ s ih =>
        have h1 := congrArg (Polynomial.eval ((2 * s + 1 : ℕ) : ℤ)) hHstep
        simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h1
        rw [show ((2 * s + 1 : ℕ) : ℤ) + 2 = ((2 * (s + 1) + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        linarith
    by_contra hne
    have hinf : Set.Infinite {x : ℤ | H.IsRoot x} := by
      refine Set.Infinite.mono (s := Set.range (fun s : ℕ => ((2 * s + 1 : ℕ) : ℤ))) ?_
        (Set.infinite_range_of_injective (fun a b hab => by
          have : 2 * a + 1 = 2 * b + 1 := by exact_mod_cast hab
          omega))
      rintro _ ⟨s, rfl⟩; exact hHs s
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  refine ⟨P, fun j hj => ?_, hP_eval⟩
  have h0 := congrArg (fun q : Polynomial ℤ => q.coeff j) hP_odd
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at h0
  rw [coeff_comp_neg_X, hj.neg_one_pow, one_mul] at h0
  omega

private lemma pdiv_sum_inv_sq_even_half {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    PDiv p 1 (∑ i ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  set F := (p - 1).factorial
  have hF_cop : Nat.Coprime F p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hle := hp.dvd_factorial.mp hd
    omega
  set N : ℕ := ∑ i ∈ Finset.Icc 1 h, (F / i) ^ 2
  have hS_eq : (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2) =
      (N : ℚ) / ((4 * F * F : ℕ) : ℚ) := by
    have hterm : ∀ i ∈ Finset.Icc 1 h,
        (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2 = (((F / i) ^ 2 : ℕ) : ℚ) / ((4 * F * F : ℕ) : ℚ) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hidvd : i ∣ F := Nat.dvd_factorial hi.1 (by omega)
      have hFi : ((F / i : ℕ) : ℚ) * (i : ℚ) = (F : ℚ) := by exact_mod_cast Nat.div_mul_cancel hidvd
      have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hFi0 : ((F / i : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hidvd) (by omega)).ne'
      push_cast
      have hF2 : (4 : ℚ) * (F : ℚ) * (F : ℚ) = 4 * ((F / i : ℕ) : ℚ) ^ 2 * (i : ℚ) ^ 2 := by
        rw [← hFi]; ring
      rw [hF2]
      field_simp [hi0, hFi0]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
  have hN_dvd : p ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
    apply mul_left_cancel₀ h2ne
    rw [mul_zero]
    have hterm_z : ∀ i ∈ Finset.Icc 1 h,
        ((F / i : ℕ) : ZMod p) ^ 2 = (F : ZMod p) ^ 2 * ((i : ZMod p)⁻¹) ^ 2 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hidvd : i ∣ F := Nat.dvd_factorial hi.1 (by omega)
      have h1 : ((F / i : ℕ) : ZMod p) * (i : ZMod p) = (F : ZMod p) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hidvd]
      have hi0 : (i : ZMod p) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff i p).mp h0); omega
      have h2 : ((F / i : ℕ) : ZMod p) = (F : ZMod p) * (i : ZMod p)⁻¹ := by
        calc ((F / i : ℕ) : ZMod p) = ((F / i : ℕ) : ZMod p) * (i : ZMod p) * (i : ZMod p)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hi0, mul_one]
          _ = (F : ZMod p) * (i : ZMod p)⁻¹ := by rw [h1]
      rw [h2, mul_pow]
    simp only [N, Nat.cast_sum, Nat.cast_pow]
    rw [Finset.sum_congr rfl hterm_z, ← Finset.mul_sum]
    have hhalf : (2 : ZMod p) * ∑ i ∈ Finset.Icc 1 h, ((i : ZMod p)⁻¹) ^ 2 =
        ∑ j ∈ Finset.Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 := by
      have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
        ext x; simp [Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hsym : ∑ j ∈ Finset.Icc (h + 1) (p - 1), ((j : ZMod p)⁻¹) ^ 2 =
          ∑ i ∈ Finset.Icc 1 h, ((i : ZMod p)⁻¹) ^ 2 := by
        refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨p - i, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hpj : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
          rw [hpj, inv_neg, neg_sq]
      rw [hsym]; ring
    calc (2 : ZMod p) * ((F : ZMod p) ^ 2 * ∑ i ∈ Finset.Icc 1 h, ((i : ZMod p)⁻¹) ^ 2)
        = (F : ZMod p) ^ 2 * ((2 : ZMod p) * ∑ i ∈ Finset.Icc 1 h, ((i : ZMod p)⁻¹) ^ 2) := by ring
      _ = (F : ZMod p) ^ 2 * ∑ j ∈ Finset.Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 := by rw [hhalf]
      _ = 0 := by rw [sum_inv_sq_zmod_p hp h5, mul_zero]
  rw [hS_eq]
  have h4cop : Nat.Coprime 4 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have hden_cop : Nat.Coprime (4 * F * F) p := (h4cop.mul_left hF_cop).mul_left hF_cop
  exact (PDiv.natCast_pow_dvd (k := 1) (by simpa using hN_dvd)).div_nat_coprime hden_cop

private lemma odd_poly_balanced_dvd {p e : ℕ} (P : Polynomial ℤ)
    (hodd : ∀ k : ℕ, Even k → P.coeff k = 0)
    (xs : List (ℤ × ℕ))
    (hbal : (xs.map fun c => c.1 * (c.2 : ℤ)).sum = 0)
    (hdvd : ∀ c ∈ xs, p ^ e ∣ c.2) :
    ((p : ℤ) ^ (3 * e)) ∣ (xs.map fun c => c.1 * P.eval (c.2 : ℤ)).sum := by
  have hterm_eq : (xs.map fun c => c.1 * P.eval (c.2 : ℤ)).sum =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (xs.map fun c => c.1 * (c.2 : ℤ) ^ k).sum := by
    clear hbal hdvd
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
  rw [hterm_eq]
  refine Finset.dvd_sum fun k _ => ?_
  rcases Nat.even_or_odd k with hev | ⟨j, rfl⟩
  · rw [hodd k hev, zero_mul]; exact dvd_zero _
  · by_cases hj : j = 0
    · subst hj
      simp only [mul_zero, zero_add, pow_one, hbal, mul_zero]
      exact dvd_zero _
    · refine dvd_mul_of_dvd_right ?_ _
      have hge3 : 3 * e ≤ e * (2 * j + 1) := by
        have : 3 ≤ 2 * j + 1 := by omega
        calc 3 * e = e * 3 := mul_comm 3 e
          _ ≤ e * (2 * j + 1) := Nat.mul_le_mul_left e this
      have hlist : ∀ l : List (ℤ × ℕ), (∀ c ∈ l, p ^ e ∣ c.2) →
          ((p : ℤ) ^ (3 * e)) ∣ (l.map fun c => c.1 * (c.2 : ℤ) ^ (2 * j + 1)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.sum_cons]
          refine dvd_add ?_ (iht fun c hc => hl c (List.mem_cons_of_mem a hc))
          refine dvd_mul_of_dvd_right ?_ _
          have ha : (p : ℤ) ^ e ∣ (a.2 : ℤ) := by exact_mod_cast hl a (List.mem_cons_self ..)
          have hap := pow_dvd_pow_of_dvd ha (2 * j + 1)
          rw [← pow_mul] at hap
          exact dvd_trans (pow_dvd_pow (p : ℤ) hge3) hap
      exact hlist xs hdvd

-- ============================================================
-- Step 3: Q_nat and R_odd factorial/double-factorial ratios
-- ============================================================

private def Q_nat (p n : ℕ) : ℚ :=
  ∏ u ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
    (1 + ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)

private lemma Q_nat_factorial_eq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    ((n * p).factorial : ℚ) =
      (p : ℚ) ^ n * (n.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ n * Q_nat p n := by
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  have hblock : ∀ u : ℕ, (∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) =
      ((p - 1).factorial : ℚ) *
      ∏ j ∈ Finset.Icc 1 h, (1 + ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) := by
    intro u
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    have hfac : ((p - 1).factorial : ℚ) = ∏ j ∈ Finset.Icc 1 h, ((j * (p - j) : ℕ) : ℚ) := by
      have h1 : (p - 1).factorial = ∏ j ∈ Finset.Icc 1 (p - 1), j := by
        have hrec : ∀ k : ℕ, k.factorial = ∏ j ∈ Finset.Icc 1 k, j := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.factorial_succ, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                  ext x; simp [Finset.mem_Icc]; omega,
                Finset.prod_insert (by simp)]
        exact hrec (p - 1)
      rw [h1, hsplit, Finset.prod_union hdisj, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
      have hsym : (∏ j ∈ Finset.Icc (h + 1) (p - 1), (j : ℚ)) = ∏ j ∈ Finset.Icc 1 h, ((p - j : ℕ) : ℚ) := by
        refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [show p - (p - j) = j by omega]
      rw [hsym, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by push_cast; rfl
    rw [hsplit, Finset.prod_union hdisj, hfac, ← Finset.prod_mul_distrib]
    have hsym : (∏ j ∈ Finset.Icc (h + 1) (p - 1), ((u * p + j : ℕ) : ℚ)) =
        ∏ j ∈ Finset.Icc 1 h, ((u * p + (p - j) : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [show p - (p - j) = j by omega]
    rw [hsym, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    have hj2 : (p : ℚ) - (j : ℚ) ≠ 0 := by rw [← hsub]; exact Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [hsub]
    field_simp [hj1, hj2]
    ring
  have hnat := factorial_split_nat p hp.one_le n 0
  simp only [add_zero, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, mul_one] at hnat
  have hq : ((n * p).factorial : ℚ) = (p : ℚ) ^ n * (n.factorial : ℚ) *
      ∏ u ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ) := by
    exact_mod_cast hnat
  rw [hq, Finset.prod_congr rfl fun u _ => hblock u, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  simp only [Q_nat]; ring

private def LQ (p K n : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 (2 * K),
    ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
    (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
    (p : ℚ) ^ (2 * m) * Sm m n

private lemma Q_nat_log {p K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    PDiv p 1 (Q_nat p n - 1) ∧ PDiv p K (logM (2 * K) (Q_nat p n - 1) - LQ p K n) := by
  set h := (p - 1) / 2
  set f : ℕ → ℚ := fun u => ∏ j ∈ Finset.Icc 1 h,
    (1 + ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)
  have hinner : ∀ u : ℕ, PDiv p 1 (f u - 1) ∧
      PDiv p K (logM (2 * K) (f u - 1) -
        ∑ j ∈ Finset.Icc 1 h, logM (2 * K) (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)) := by
    intro u
    refine logM_prod1 (K := K) hp h5 (Finset.Icc 1 h) _ fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hcop_j : Nat.Coprime j p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hcop_pj : Nat.Coprime (p - j) p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hcop : Nat.Coprime (j * (p - j)) p := hcop_j.mul_left hcop_pj
    have h2 : PDiv p 2 (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) :=
      ⟨((u * (u + 1) : ℕ) : ℤ), j * (p - j), hcop, by push_cast; ring⟩
    exact h2.mono (by decide)
  have houter := logM_prod1 (K := K) hp h5 (Finset.range n) (fun u => f u - 1) (fun u _ => (hinner u).1)
  have hQ_eq : (∏ u ∈ Finset.range n, (1 + (f u - 1))) = Q_nat p n := by
    simp only [Q_nat, f, h, add_sub_cancel]
  rw [hQ_eq] at houter
  refine ⟨houter.1, ?_⟩
  have hsum_eq : ∑ u ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h,
        logM (2 * K) (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) = LQ p K n := by
    simp only [logM, LQ, Sm]
    calc ∑ u ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h, ∑ m ∈ Finset.Icc 1 (2 * K),
            ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
            (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m
        = ∑ u ∈ Finset.range n, ∑ m ∈ Finset.Icc 1 (2 * K), ∑ j ∈ Finset.Icc 1 h,
            ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
            (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc 1 (2 * K), ∑ u ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h,
            ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
            (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, div_pow, ← pow_mul]; ring
  have hcomb : logM (2 * K) (Q_nat p n - 1) - LQ p K n =
      (logM (2 * K) (Q_nat p n - 1) - ∑ u ∈ Finset.range n, logM (2 * K) (f u - 1)) +
      ∑ u ∈ Finset.range n, (logM (2 * K) (f u - 1) -
        ∑ j ∈ Finset.Icc 1 h,
          logM (2 * K) (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)) := by
    rw [Finset.sum_sub_distrib, hsum_eq]; ring
  rw [hcomb]
  exact houter.2.add hp (PDiv.sum hp _ _ fun u _ => (hinner u).2)

private lemma LQ_balanced_pdiv {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    (xs : List (ℤ × ℕ))
    (hbal : (xs.map fun c => c.1 * (c.2 : ℤ)).sum = 0)
    (hdvd : ∀ c ∈ xs, p ^ (r - 1) ∣ c.2) :
    PDiv p (3 * r) (xs.map fun c => (c.1 : ℚ) * LQ p (3 * r) c.2).sum := by
  set K := 3 * r
  set h := (p - 1) / 2
  have hrew : (xs.map fun c => (c.1 : ℚ) * LQ p K c.2).sum =
      ∑ m ∈ Finset.Icc 1 (2 * K),
        ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
        (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
        (p : ℚ) ^ (2 * m) * (xs.map fun c => (c.1 : ℚ) * Sm m c.2).sum := by
    clear hbal hdvd
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [LQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew]
  refine PDiv.sum hp _ _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  obtain ⟨P, hPodd, hPeval⟩ := Sm_poly_odd m
  have hPdvd := odd_poly_balanced_dvd (p := p) (e := r - 1) P hPodd xs hbal hdvd
  rcases hPdvd with ⟨z, hz⟩
  have hF0 : ((2 * m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hSm_sum : (xs.map fun c => (c.1 : ℚ) * Sm m c.2).sum =
      ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ)) / ((2 * m + 1).factorial : ℚ) := by
    have hmul : ((2 * m + 1).factorial : ℚ) * (xs.map fun c => (c.1 : ℚ) * Sm m c.2).sum =
        (((xs.map fun c => c.1 * P.eval (c.2 : ℤ)).sum : ℤ) : ℚ) := by
      clear hz hbal hdvd hrew
      induction xs with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, mul_add, ih]
        rw [hPeval a.2]; ring
    rw [hz] at hmul
    push_cast at hmul
    field_simp [hF0]
    linarith
  rw [hSm_sum]
  have hJ : PDiv p 0 (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) := by
    refine PDiv.sum hp _ _ fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hcop_j : Nat.Coprime j p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hcop_pj : Nat.Coprime (p - j) p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hcop_m : Nat.Coprime ((j * (p - j)) ^ m) p := (hcop_j.mul_left hcop_pj).pow_left m
    simpa [Nat.cast_pow] using (PDiv.natCast p 1).div_nat_coprime hcop_m
  have hpz : PDiv p (3 * (r - 1)) ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ)) :=
    ⟨z, 1, Nat.coprime_one_left p, by push_cast; ring⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hJ1 : PDiv p 1 (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) := by
      simpa only [pow_one] using pdiv_sum_pair_inv hp h5
    have h6cop : Nat.Coprime 6 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by simpa using hd) with h2 | h3
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
    have hp2 : PDiv p 2 ((p : ℚ) ^ (2 * 1)) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hrew1 : ((-1 : ℚ) ^ (1 - 1) / ((1 : ℕ) : ℚ)) *
          (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) * (p : ℚ) ^ (2 * 1) *
          ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ) / ((2 * 1 + 1).factorial : ℚ)) =
        ((∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) *
          (p : ℚ) ^ (2 * 1) * ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ))) / (6 : ℕ) := by
      norm_num; ring
    rw [hrew1]
    have hprod := ((hJ1.mul hp2).mul hpz).div_nat_coprime h6cop
    exact hprod.mono (by omega)
  · have hm2 : 2 ≤ m := by omega
    have hpm : PDiv p (2 * m) ((p : ℚ) ^ (2 * m)) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hsgn : PDiv p 0 ((-1 : ℚ) ^ (m - 1)) :=
      ⟨(-1 : ℤ) ^ (m - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
    have hnum_all : PDiv p (2 * m + 3 * (r - 1))
        ((-1 : ℚ) ^ (m - 1) *
          (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
          (p : ℚ) ^ (2 * m) * ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ))) := by
      simpa using ((hsgn.mul hJ).mul hpm).mul hpz
    have hrew2 : ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
          (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) * (p : ℚ) ^ (2 * m) *
          ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ) / ((2 * m + 1).factorial : ℚ)) =
        ((-1 : ℚ) ^ (m - 1) *
          (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
          (p : ℚ) ^ (2 * m) * ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ))) /
        ((m * (2 * m + 1).factorial : ℕ) : ℚ) := by push_cast; ring
    rw [hrew2]
    have : Fact p.Prime := ⟨hp⟩
    have hv_m := four_mul_padicValNat_le hp h5 (by omega : 0 < m)
    have hv_f := four_mul_padicValNat_factorial_le hp h5 (2 * m + 1)
    have hv_f4 : 4 * padicValNat p (2 * m + 1).factorial ≤ 2 * m + 1 := by
      have : 4 ≤ p - 1 := by omega
      nlinarith
    have hv_prod : padicValNat p (m * (2 * m + 1).factorial) =
        padicValNat p m + padicValNat p (2 * m + 1).factorial :=
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)
    have hdiv := hnum_all.div_nat (d := m * (2 * m + 1).factorial) hp
      (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (by omega)
    exact hdiv.mono (by omega)

private def R_odd (p k : ℕ) : ℚ :=
  (∏ i ∈ Finset.Icc 1 ((p - 1) / 2), (1 - (k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ))) *
  (∏ v ∈ Finset.range ((k - 1) / 2), ∏ i ∈ Finset.Icc 1 ((p - 1) / 2),
    (1 - (((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))

private lemma doubleFactorial_odd_eq_prod (s : ℕ) :
    (2 * s + 1).doubleFactorial = ∏ t ∈ Finset.range (s + 1), (2 * t + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, ← ih, show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega,
      Nat.doubleFactorial_add_two, mul_comm]

private lemma doubleFactorial_even_eq_prod (h : ℕ) :
    (2 * h).doubleFactorial = ∏ i ∈ Finset.Icc 1 h, (2 * i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 2 by omega, Nat.doubleFactorial_add_two, ih,
      show Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) by
        ext x; simp [Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp)]
    ring

private lemma R_odd_doubleFactorial_eq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s : ℕ) :
    (((2 * s + 1) * p).doubleFactorial : ℚ) =
      (p : ℚ) ^ (s + 1) * ((2 * s + 1).doubleFactorial : ℚ) *
      (-1 : ℚ) ^ (((p - 1) / 2) * (s + 1)) *
      (((2 * ((p - 1) / 2)).doubleFactorial : ℚ) ^ (2 * s + 1)) *
      R_odd p (2 * s + 1) := by
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  have hprod_step : ∀ m : ℕ,
      (((2 * m + 1) * p).doubleFactorial : ℚ) =
        (p : ℚ) ^ (m + 1) * ((2 * m + 1).doubleFactorial : ℚ) *
        (∏ i ∈ Finset.Icc 1 h, (((2 * m + 1) * p : ℚ) - (2 * i : ℕ))) *
        (∏ v ∈ Finset.range m, ∏ i ∈ Finset.Icc 1 h,
          (((2 * v + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 2 - ((2 * i : ℕ) : ℚ) ^ 2)) := by
    intro m
    induction m with
    | zero =>
      simp only [mul_zero, zero_add, one_mul, pow_one, show (1 : ℕ).doubleFactorial = 1 from rfl,
        Nat.cast_one, Finset.range_zero, Finset.prod_empty, mul_one]
      have h1 : p.doubleFactorial = p * ∏ i ∈ Finset.Icc 1 h, (p - 2 * i) := by
        rw [show p = 2 * h + 1 by omega, doubleFactorial_odd_eq_prod, Finset.prod_range_succ, mul_comm]
        congr 1
        refine Finset.prod_bij (fun t _ => h - t) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨h - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro t ht; rw [Finset.mem_range] at ht; omega
      rw [h1, Nat.cast_mul, Nat.cast_prod]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    | succ m ih =>
      set a := (2 * m + 1) * p
      set b := (2 * (m + 1) + 1) * p
      have hab : b = a + 2 * p := by simp only [a, b]; ring
      have ha_odd : a = 2 * ((a - 1) / 2) + 1 := by
        have : Odd a := Odd.mul ⟨m, rfl⟩ (hp.odd_of_ne_two (by omega))
        rcases this with ⟨t, ht⟩; omega
      have hb_odd : b = 2 * ((a - 1) / 2 + p) + 1 := by omega
      have hstep_nat : b.doubleFactorial =
          a.doubleFactorial * b *
          (∏ i ∈ Finset.Icc 1 h, (a + 2 * i)) *
          (∏ i ∈ Finset.Icc 1 h, (b - 2 * i)) := by
        conv_lhs => rw [hb_odd, doubleFactorial_odd_eq_prod]
        have ha_idx : (a - 1) / 2 + p + 1 = ((a - 1) / 2 + 1) + (2 * h + 1) := by omega
        rw [ha_idx, Finset.prod_range_add, ← doubleFactorial_odd_eq_prod, ← ha_odd]
        rw [Finset.prod_range_succ, show 2 * ((a - 1) / 2 + 1 + 2 * h) + 1 = b by omega]
        rw [show 2 * h = h + h by omega, Finset.prod_range_add]
        have hp1 : ∏ x ∈ Finset.range h, (2 * ((a - 1) / 2 + 1 + x) + 1) =
            ∏ i ∈ Finset.Icc 1 h, (a + 2 * i) := by
          refine Finset.prod_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
          · intro x _ y _ hxy; omega
          · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro x _; omega
        have hp2 : ∏ x ∈ Finset.range h, (2 * ((a - 1) / 2 + 1 + (h + x)) + 1) =
            ∏ i ∈ Finset.Icc 1 h, (b - 2 * i) := by
          refine Finset.prod_bij (fun x _ => h - x) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
          · intro x hx y hy hxy; rw [Finset.mem_range] at hx hy; omega
          · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨h - i, Finset.mem_range.mpr (by omega), by omega⟩
          · intro x hx; rw [Finset.mem_range] at hx; omega
        rw [hp1, hp2]; ring
      have hstep_q : (b.doubleFactorial : ℚ) =
          (a.doubleFactorial : ℚ) * (b : ℚ) *
          (∏ i ∈ Finset.Icc 1 h, ((a : ℚ) + (2 * i : ℕ))) *
          (∏ i ∈ Finset.Icc 1 h, ((b : ℚ) - (2 * i : ℕ))) := by
        rw [hstep_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun i _ => by push_cast; ring
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          have hle : 2 * i ≤ b := by
            have : 1 * p ≤ b := Nat.mul_le_mul_right p (by omega); omega
          rw [Nat.cast_sub hle]
      rw [hstep_q, ih]
      rw [Finset.prod_range_succ, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        Nat.doubleFactorial_add_two, pow_succ]
      have hpair : (∏ i ∈ Finset.Icc 1 h, (((2 * m + 1) * p : ℚ) - (2 * i : ℕ))) *
            (∏ i ∈ Finset.Icc 1 h, ((a : ℚ) + (2 * i : ℕ))) =
          ∏ i ∈ Finset.Icc 1 h, (((2 * m + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 2 - ((2 * i : ℕ) : ℚ) ^ 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by simp only [a]; push_cast; ring
      have hsub_cast : (∏ i ∈ Finset.Icc 1 h, ((b : ℚ) - (2 * i : ℕ))) =
          ∏ i ∈ Finset.Icc 1 h, ((2 * ((m + 1 : ℕ) : ℚ) + 1) * (p : ℚ) - ((2 * i : ℕ) : ℚ)) := by
        refine Finset.prod_congr rfl fun i _ => by simp only [b]; push_cast; ring
      have hb_cast : (b : ℚ) = (((2 * m + 1) + 2 : ℕ) : ℚ) * (p : ℚ) := by
        simp only [b]; push_cast; ring
      have hp_pow : (p : ℚ) ^ (m + 1 + 1) = (p : ℚ) ^ m * (p : ℚ) * (p : ℚ) := by
        rw [pow_succ, pow_succ]
      have hfac_cast : ((((2 * m + 1) + 2) * (2 * m + 1).doubleFactorial : ℕ) : ℚ) =
          (((2 * m + 1) + 2 : ℕ) : ℚ) * ((2 * m + 1).doubleFactorial : ℚ) := Nat.cast_mul _ _
      rw [hsub_cast, hb_cast, hp_pow, hfac_cast]
      linear_combination
        ((p : ℚ) ^ m * (p : ℚ) * ((2 * m + 1).doubleFactorial : ℚ) *
         ((((2 * m + 1) + 2 : ℕ) : ℚ) * (p : ℚ)) *
         (∏ i ∈ Finset.Icc 1 h, ((2 * ((m + 1 : ℕ) : ℚ) + 1) * (p : ℚ) - ((2 * i : ℕ) : ℚ))) *
         (∏ v ∈ Finset.range m, ∏ i ∈ Finset.Icc 1 h,
           (((2 * v + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 2 - ((2 * i : ℕ) : ℚ) ^ 2))) * hpair
  rw [hprod_step s]
  set E : ℚ := ((2 * h).doubleFactorial : ℚ)
  have hE : E = ∏ i ∈ Finset.Icc 1 h, ((2 * i : ℕ) : ℚ) := by
    simp only [E, doubleFactorial_even_eq_prod, Nat.cast_prod]
  have hf1 : (∏ i ∈ Finset.Icc 1 h, (((2 * s + 1) * p : ℚ) - (2 * i : ℕ))) =
      (-1 : ℚ) ^ h * E * ∏ i ∈ Finset.Icc 1 h, (1 - ((2 * s + 1 : ℕ) : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ)) := by
    have hconst : (-1 : ℚ) ^ h = ∏ _i ∈ Finset.Icc 1 h, (-1 : ℚ) := by
      rw [Finset.prod_const, Nat.card_Icc]; congr 1
    rw [hconst, hE, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hi0]; ring
  have hf2 : (∏ v ∈ Finset.range s, ∏ i ∈ Finset.Icc 1 h,
        (((2 * v + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 2 - ((2 * i : ℕ) : ℚ) ^ 2)) =
      ((-1 : ℚ) ^ h * E ^ 2) ^ s *
      ∏ v ∈ Finset.range s, ∏ i ∈ Finset.Icc 1 h,
        (1 - (((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) := by
    have hinner : ∀ v : ℕ, (∏ i ∈ Finset.Icc 1 h,
          (((2 * v + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 2 - ((2 * i : ℕ) : ℚ) ^ 2)) =
        ((-1 : ℚ) ^ h * E ^ 2) *
        ∏ i ∈ Finset.Icc 1 h, (1 - (((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) := by
      intro v
      have hconst : (-1 : ℚ) ^ h = ∏ _i ∈ Finset.Icc 1 h, (-1 : ℚ) := by
        rw [Finset.prod_const, Nat.card_Icc]; congr 1
      have hE2 : E ^ 2 = ∏ i ∈ Finset.Icc 1 h, ((2 * i : ℕ) : ℚ) ^ 2 := by
        rw [hE, Finset.prod_pow]
      rw [hconst, hE2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      have hi0 : ((2 * i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hi0]; ring
    rw [Finset.prod_congr rfl fun v _ => hinner v, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hf1, hf2]
  simp only [R_odd, show (2 * s + 1 - 1) / 2 = s by omega]
  rw [mul_pow, ← pow_mul, ← pow_mul, show h * (s + 1) = h + h * s by ring,
    pow_add, show 2 * s + 1 = 1 + 2 * s by ring, pow_add, pow_one]
  ring

private def LR_main (p K k : ℕ) : ℚ :=
  -(∑ i ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((2 * i : ℕ) : ℚ)) * (p : ℚ) * (k : ℚ) -
  ∑ d ∈ Finset.Icc 1 K,
    (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
    (p : ℚ) ^ (2 * d) * Tm d k

private lemma R_odd_log {p r s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    (hdvd : p ^ (r - 1) ∣ 2 * s + 1) :
    PDiv p 1 (R_odd p (2 * s + 1) - 1) ∧
    PDiv p (3 * r) (logM (2 * (3 * r)) (R_odd p (2 * s + 1) - 1) - LR_main p (3 * r) (2 * s + 1)) := by
  set K := 3 * r
  set k := 2 * s + 1
  set h := (p - 1) / 2
  have hcop_2i : ∀ i ∈ Finset.Icc 1 h, Nat.Coprime (2 * i) p := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h2 : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    have hi' : Nat.Coprime i p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    exact h2.mul_left hi'
  set A := ∏ i ∈ Finset.Icc 1 h, (1 + (-(k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ)))
  set B := ∏ v ∈ Finset.range s, ∏ i ∈ Finset.Icc 1 h,
    (1 + (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))
  have hR_eq : R_odd p k = A * B := by
    simp only [R_odd, A, B, show (k - 1) / 2 = s by simp only [k]; omega]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by ring
    · refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => by ring
  have hA := logM_prod1 (K := K) hp h5 (Finset.Icc 1 h)
    (fun i => -(k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ)) fun i hi => by
      exact ⟨-(k : ℤ), 2 * i, hcop_2i i hi, by push_cast; ring⟩
  have hB_inner : ∀ v : ℕ, PDiv p 1 ((∏ i ∈ Finset.Icc 1 h,
        (1 + (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))) - 1) ∧
      PDiv p K (logM (2 * K) ((∏ i ∈ Finset.Icc 1 h,
        (1 + (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))) - 1) -
        ∑ i ∈ Finset.Icc 1 h, logM (2 * K) (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2)) := by
    intro v
    refine logM_prod1 (K := K) hp h5 (Finset.Icc 1 h) _ fun i hi => ?_
    have hcop2 : Nat.Coprime ((2 * i) ^ 2) p := (hcop_2i i hi).pow_left 2
    have h2 : PDiv p 2 (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) :=
      ⟨-((2 * v + 1 : ℤ) ^ 2), (2 * i) ^ 2, hcop2, by push_cast; ring⟩
    exact h2.mono (by decide)
  have hB_outer := logM_prod1 (K := K) hp h5 (Finset.range s)
    (fun v => (∏ i ∈ Finset.Icc 1 h,
      (1 + (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))) - 1)
    (fun v _ => (hB_inner v).1)
  have hB_eq : (∏ v ∈ Finset.range s, (1 + ((∏ i ∈ Finset.Icc 1 h,
      (1 + (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))) - 1))) = B := by
    simp only [B, add_sub_cancel]
  rw [hB_eq] at hB_outer
  have hAB_mul := logM_mul1 (K := K) hp h5 hA.1 hB_outer.1
  have hR_sub : R_odd p k - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by rw [hR_eq]; ring
  refine ⟨by rw [hR_sub]; exact (hA.1.add hp hB_outer.1).add hp ((hA.1.mul hB_outer.1).mono (by decide)), ?_⟩
  rw [hR_sub]
  have hlog_neg : ∀ x : ℚ, logM (2 * K) (-x) = - ∑ m ∈ Finset.Icc 1 (2 * K), (1 / (m : ℚ)) * x ^ m := by
    intro x
    simp only [logM, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [neg_eq_neg_one_mul x, mul_pow, show (-1 : ℚ) ^ m = (-1 : ℚ) * (-1 : ℚ) ^ (m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hm.1]]
    have hsq : (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ (m - 1) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (x ^ m / (m : ℚ)) * (-hsq)
  set SA := ∑ i ∈ Finset.Icc 1 h, logM (2 * K) (-(k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ))
  set SB := ∑ v ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 h,
    logM (2 * K) (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2)
  have hSA_eq : SA = - ∑ m ∈ Finset.Icc 1 (2 * K),
      (1 / (m : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ m) * (p : ℚ) ^ m * (k : ℚ) ^ m := by
    simp only [SA]
    have h1 : ∀ i ∈ Finset.Icc 1 h,
        logM (2 * K) (-(k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ)) =
        - ∑ m ∈ Finset.Icc 1 (2 * K), (1 / (m : ℚ)) * ((k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ)) ^ m := by
      intro i _; rw [show -(k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ) = -((k : ℚ) * (p : ℚ) / ((2 * i : ℕ) : ℚ)) by ring]
      exact hlog_neg _
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [div_pow, mul_pow]; ring
  have hSB_eq : SB = - ∑ d ∈ Finset.Icc 1 (2 * K),
      (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
      (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d)) := by
    simp only [SB]
    have h1 : ∀ v ∈ Finset.range s, ∀ i ∈ Finset.Icc 1 h,
        logM (2 * K) (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) =
        - ∑ d ∈ Finset.Icc 1 (2 * K),
            (1 / (d : ℚ)) * ((((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) ^ d := by
      intro v _ i _
      rw [show -(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2 =
          -((((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) by ring]
      exact hlog_neg _
    rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun i hi => h1 v hv i hi]
    simp only [Finset.sum_neg_distrib]
    congr 1
    calc ∑ v ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 h, ∑ d ∈ Finset.Icc 1 (2 * K),
            (1 / (d : ℚ)) * ((((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) ^ d
        = ∑ v ∈ Finset.range s, ∑ d ∈ Finset.Icc 1 (2 * K), ∑ i ∈ Finset.Icc 1 h,
            (1 / (d : ℚ)) * ((((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) ^ d :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 (2 * K), ∑ v ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 h,
            (1 / (d : ℚ)) * ((((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2) ^ d := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, ← pow_mul, div_pow, ← pow_mul]; ring
  have hSA_split : SA =
      -(∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ)) * (p : ℚ) * (k : ℚ) -
      (∑ d ∈ Finset.Icc 1 K,
        (1 / (2 * (d : ℚ))) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
        (p : ℚ) ^ (2 * d) * (k : ℚ) ^ (2 * d)) -
      (∑ d ∈ Finset.Icc 1 (K - 1),
        (1 / ((2 * d + 1 : ℕ) : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d + 1)) *
        (p : ℚ) ^ (2 * d + 1) * (k : ℚ) ^ (2 * d + 1)) := by
    rw [hSA_eq]
    set G : ℕ → ℚ := fun m =>
      (1 / (m : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ m) * (p : ℚ) ^ m * (k : ℚ) ^ m
    have hpart : ∑ m ∈ Finset.Icc 1 (2 * K), G m =
        G 1 + (∑ d ∈ Finset.Icc 1 K, G (2 * d)) + ∑ d ∈ Finset.Icc 1 (K - 1), G (2 * d + 1) := by
      have h1 : Finset.Icc 1 (2 * K) =
          (Finset.Icc 1 (2 * K)).filter Even ∪ (Finset.Icc 1 (2 * K)).filter (fun m => ¬ Even m) := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.Icc 1 (2 * K)).filter Even)
          ((Finset.Icc 1 (2 * K)).filter (fun m => ¬ Even m)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [h1, Finset.sum_union hdisj]
      have hev : ∑ m ∈ (Finset.Icc 1 (2 * K)).filter Even, G m = ∑ d ∈ Finset.Icc 1 K, G (2 * d) := by
        refine Finset.sum_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm; rcases hm.2 with ⟨d, rfl⟩
          rw [Finset.mem_Icc]; omega
        · intro a ha b hb hab; rw [Finset.mem_filter] at ha hb
          rcases ha.2 with ⟨da, rfl⟩; rcases hb.2 with ⟨db, rfl⟩; omega
        · intro d hd; rw [Finset.mem_Icc] at hd
          exact ⟨2 * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), ⟨d, by omega⟩⟩, by omega⟩
        · intro m hm; rw [Finset.mem_filter] at hm; rcases hm.2 with ⟨d, rfl⟩
          congr 1; omega
      have hodd : ∑ m ∈ (Finset.Icc 1 (2 * K)).filter (fun m => ¬ Even m), G m =
          G 1 + ∑ d ∈ Finset.Icc 1 (K - 1), G (2 * d + 1) := by
        have hmem1 : 1 ∈ (Finset.Icc 1 (2 * K)).filter (fun m => ¬ Even m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by decide⟩
        rw [← Finset.add_sum_erase _ _ hmem1]
        congr 1
        refine Finset.sum_bij (fun m _ => (m - 1) / 2) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hm
          rcases Nat.not_even_iff_odd.mp hm.2.2 with ⟨d, rfl⟩
          rw [Finset.mem_Icc]; omega
        · intro a ha b hb hab; rw [Finset.mem_erase, Finset.mem_filter] at ha hb
          rcases Nat.not_even_iff_odd.mp ha.2.2 with ⟨da, rfl⟩
          rcases Nat.not_even_iff_odd.mp hb.2.2 with ⟨db, rfl⟩; omega
        · intro d hd; rw [Finset.mem_Icc] at hd
          exact ⟨2 * d + 1, Finset.mem_erase.mpr ⟨by omega,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), Nat.not_even_iff_odd.mpr ⟨d, rfl⟩⟩⟩, by omega⟩
        · intro m hm; rw [Finset.mem_erase, Finset.mem_filter] at hm
          rcases Nat.not_even_iff_odd.mp hm.2.2 with ⟨d, rfl⟩
          congr 1; omega
      rw [hev, hodd]; ring
    rw [hpart]
    simp only [G, pow_one, Nat.cast_one, div_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hSB_split : SB =
      -(∑ d ∈ Finset.Icc 1 K,
        (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
        (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d))) -
      (∑ d ∈ Finset.Icc (K + 1) (2 * K),
        (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
        (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d))) := by
    rw [hSB_eq]
    have hsp : Finset.Icc 1 (2 * K) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (2 * K) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (2 * K)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsp, Finset.sum_union hdisj]; ring
  have hSASB_diff : SA + SB - LR_main p K k =
      -(∑ d ∈ Finset.Icc 1 (K - 1),
        (1 / ((2 * d + 1 : ℕ) : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d + 1)) *
        (p : ℚ) ^ (2 * d + 1) * (k : ℚ) ^ (2 * d + 1)) -
      (∑ d ∈ Finset.Icc (K + 1) (2 * K),
        (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
        (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d))) := by
    rw [hSA_split, hSB_split]
    simp only [LR_main, Tm, show (k - 1) / 2 = s by simp only [k]; omega]
    have hmerge : (∑ d ∈ Finset.Icc 1 K,
          (1 / (2 * (d : ℚ))) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
          (p : ℚ) ^ (2 * d) * (k : ℚ) ^ (2 * d)) +
        (∑ d ∈ Finset.Icc 1 K,
          (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
          (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d))) =
        ∑ d ∈ Finset.Icc 1 K,
          (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
          (p : ℚ) ^ (2 * d) * ((1 / 2 : ℚ) * (k : ℚ) ^ (2 * d) +
            ∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    linarith
  have hodd_tail : PDiv p K (∑ d ∈ Finset.Icc 1 (K - 1),
      (1 / ((2 * d + 1 : ℕ) : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d + 1)) *
      (p : ℚ) ^ (2 * d + 1) * (k : ℚ) ^ (2 * d + 1)) := by
    refine PDiv.sum hp _ _ fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hI : PDiv p 0 (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d + 1)) := by
      refine PDiv.sum hp _ _ fun i hi => ?_
      simpa [Nat.cast_pow] using (PDiv.natCast p 1).div_nat_coprime ((hcop_2i i hi).pow_left (2 * d + 1))
    have hp_pow : PDiv p (2 * d + 1) ((p : ℚ) ^ (2 * d + 1)) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hk_pow : PDiv p ((2 * d + 1) * (r - 1)) ((k : ℚ) ^ (2 * d + 1)) := by
      have hk1 : PDiv p (r - 1) (k : ℚ) := PDiv.natCast_pow_dvd hdvd
      simpa [Nat.mul_comm] using hk1.pow (2 * d + 1)
    have hnum := (hI.mul hp_pow).mul hk_pow
    have hrew : (1 / ((2 * d + 1 : ℕ) : ℚ)) *
          (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d + 1)) *
          (p : ℚ) ^ (2 * d + 1) * (k : ℚ) ^ (2 * d + 1) =
        ((∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d + 1)) *
          (p : ℚ) ^ (2 * d + 1) * (k : ℚ) ^ (2 * d + 1)) / ((2 * d + 1 : ℕ) : ℚ) := by ring
    rw [hrew]
    have hv4 := four_mul_padicValNat_le hp h5 (by omega : 0 < 2 * d + 1)
    have hge3 : 3 * (r - 1) ≤ (2 * d + 1) * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
    have hdiv := hnum.div_nat (d := 2 * d + 1) hp (by omega) (by omega)
    exact hdiv.mono (by omega)
  have hhigh_tail : PDiv p K (∑ d ∈ Finset.Icc (K + 1) (2 * K),
      (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
      (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d))) := by
    refine PDiv.sum hp _ _ fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hI : PDiv p 0 (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) := by
      refine PDiv.sum hp _ _ fun i hi => ?_
      simpa [Nat.cast_pow] using (PDiv.natCast p 1).div_nat_coprime ((hcop_2i i hi).pow_left (2 * d))
    have hS : PDiv p 0 (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d)) :=
      PDiv.sum hp _ _ fun v _ => by simpa [Nat.cast_pow] using PDiv.natCast p ((2 * v + 1) ^ (2 * d))
    have hp_pow : PDiv p (2 * d) ((p : ℚ) ^ (2 * d)) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hnum := (hI.mul hp_pow).mul hS
    have hrew : (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
          (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d)) =
        ((∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
          (p : ℚ) ^ (2 * d) * (∑ v ∈ Finset.range s, ((2 * v + 1 : ℕ) : ℚ) ^ (2 * d))) / (d : ℚ) := by ring
    rw [hrew]
    have hv4 := four_mul_padicValNat_le hp h5 (by omega : 0 < d)
    have hdiv := hnum.div_nat (d := d) hp (by omega) (by omega)
    exact hdiv.mono (by omega)
  have hB_log : PDiv p K (logM (2 * K) (B - 1) - SB) := by
    have hcomb : logM (2 * K) (B - 1) - SB =
        (logM (2 * K) (B - 1) - ∑ v ∈ Finset.range s, logM (2 * K) ((∏ i ∈ Finset.Icc 1 h,
          (1 + (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))) - 1)) +
        ∑ v ∈ Finset.range s, (logM (2 * K) ((∏ i ∈ Finset.Icc 1 h,
          (1 + (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2))) - 1) -
          ∑ i ∈ Finset.Icc 1 h, logM (2 * K) (-(((2 * v + 1 : ℕ) : ℚ) / ((2 * i : ℕ) : ℚ)) ^ 2 * (p : ℚ) ^ 2)) := by
      rw [Finset.sum_sub_distrib]; simp only [SB]; ring
    rw [hcomb]
    exact hB_outer.2.add hp (PDiv.sum hp _ _ fun v _ => (hB_inner v).2)
  have htot : logM (2 * K) ((A - 1) + (B - 1) + (A - 1) * (B - 1)) - LR_main p K k =
      (logM (2 * K) ((A - 1) + (B - 1) + (A - 1) * (B - 1)) - logM (2 * K) (A - 1) - logM (2 * K) (B - 1)) +
      (logM (2 * K) (A - 1) - SA) + (logM (2 * K) (B - 1) - SB) + (SA + SB - LR_main p K k) := by ring
  rw [htot]
  exact ((hAB_mul.add hp hA.2).add hp hB_log).add hp (by rw [hSASB_diff]; exact hodd_tail.neg.sub hp hhigh_tail)

private lemma LR_balanced_pdiv {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    (xs : List (ℤ × ℕ))
    (hodd_k : ∀ c ∈ xs, Odd c.2)
    (hbal : (xs.map fun c => c.1 * (c.2 : ℤ)).sum = 0)
    (hdvd : ∀ c ∈ xs, p ^ (r - 1) ∣ c.2) :
    PDiv p (3 * r) (xs.map fun c => (c.1 : ℚ) * LR_main p (3 * r) c.2).sum := by
  set K := 3 * r
  set h := (p - 1) / 2
  have hrew : (xs.map fun c => (c.1 : ℚ) * LR_main p K c.2).sum =
      -(∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ)) * (p : ℚ) *
        (xs.map fun c => (c.1 : ℚ) * (c.2 : ℚ)).sum -
      ∑ d ∈ Finset.Icc 1 K,
        (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
        (p : ℚ) ^ (2 * d) * (xs.map fun c => (c.1 : ℚ) * Tm d c.2).sum := by
    clear hodd_k hbal hdvd
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
      have h1 : (a.1 : ℚ) * LR_main p K a.2 =
          -(∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ)) * (p : ℚ) * ((a.1 : ℚ) * (a.2 : ℚ)) -
          ∑ d ∈ Finset.Icc 1 K,
            (1 / (d : ℚ)) * (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
            (p : ℚ) ^ (2 * d) * ((a.1 : ℚ) * Tm d a.2) := by
        simp only [LR_main, mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun d _ => by ring
      rw [h1]; ring
  have hbal_q : (xs.map fun c => (c.1 : ℚ) * (c.2 : ℚ)).sum = 0 := by
    have hq : (xs.map fun c => (c.1 : ℚ) * (c.2 : ℚ)).sum =
        (((xs.map fun c => c.1 * (c.2 : ℤ)).sum : ℤ) : ℚ) := by
      clear hodd_k hbal hrew hdvd
      induction xs with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]
    rw [hq, hbal, Int.cast_zero]
  rw [hrew, hbal_q, mul_zero, zero_sub]
  refine PDiv.neg ?_
  refine PDiv.sum hp _ _ fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  obtain ⟨P, hPodd, hPeval⟩ := Tm_poly_odd d
  have hPdvd := odd_poly_balanced_dvd (p := p) (e := r - 1) P hPodd xs hbal hdvd
  rcases hPdvd with ⟨z, hz⟩
  set D := 2 ^ (2 * d + 1) * (2 * d + 1).factorial
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.factorial_ne_zero _))
  have hTm_sum : (xs.map fun c => (c.1 : ℚ) * Tm d c.2).sum =
      ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ)) / (D : ℚ) := by
    have hmul : (D : ℚ) * (xs.map fun c => (c.1 : ℚ) * Tm d c.2).sum =
        (((xs.map fun c => c.1 * P.eval (c.2 : ℤ)).sum : ℤ) : ℚ) := by
      clear hz hbal hbal_q hrew hdvd
      induction xs with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, mul_add,
          ih (fun c hc => hodd_k c (List.mem_cons_of_mem a hc))]
        rcases hodd_k a (List.mem_cons_self ..) with ⟨s, hs⟩
        rw [hs, hPeval s]; ring
    rw [hz] at hmul
    push_cast at hmul
    field_simp [hD0]
    linarith
  rw [hTm_sum]
  have hcop_2i : ∀ i ∈ Finset.Icc 1 h, Nat.Coprime (2 * i) p := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm).mul_left
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm)
  have hJ : PDiv p 0 (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) := by
    refine PDiv.sum hp _ _ fun i hi => ?_
    simpa [Nat.cast_pow] using (PDiv.natCast p 1).div_nat_coprime ((hcop_2i i hi).pow_left (2 * d))
  have hpz : PDiv p (3 * (r - 1)) ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ)) :=
    ⟨z, 1, Nat.coprime_one_left p, by push_cast; ring⟩
  have h2cop : Nat.Coprime (2 ^ (2 * d + 1)) p :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm).pow_left _
  by_cases hd1 : d = 1
  · subst hd1
    have hJ1 : PDiv p 1 (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * 1)) :=
      pdiv_sum_inv_sq_even_half hp h5
    have h6cop : Nat.Coprime 6 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdiv
      rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by simpa using hdiv) with h2 | h3
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
    have hDcop : Nat.Coprime D p := h2cop.mul_left (by simpa [Nat.factorial] using h6cop)
    have hp2 : PDiv p 2 ((p : ℚ) ^ (2 * 1)) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hrew1 : (1 / ((1 : ℕ) : ℚ)) *
          (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * 1)) * (p : ℚ) ^ (2 * 1) *
          ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ) / (D : ℚ)) =
        ((∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * 1)) *
          (p : ℚ) ^ (2 * 1) * ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ))) / (D : ℕ) := by
      norm_num; ring
    rw [hrew1]
    exact (((hJ1.mul hp2).mul hpz).div_nat_coprime hDcop).mono (by omega)
  · have hd2 : 2 ≤ d := by omega
    have hpd : PDiv p (2 * d) ((p : ℚ) ^ (2 * d)) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hnum_all : PDiv p (2 * d + 3 * (r - 1))
        ((∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
          (p : ℚ) ^ (2 * d) * ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ))) := by
      simpa using (hJ.mul hpd).mul hpz
    have hrew2 : (1 / (d : ℚ)) *
          (∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) * (p : ℚ) ^ (2 * d) *
          ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ) / (D : ℚ)) =
        (((∑ i ∈ Finset.Icc 1 h, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ (2 * d)) *
          (p : ℚ) ^ (2 * d) * ((p : ℚ) ^ (3 * (r - 1)) * (z : ℚ))) /
          ((d * (2 * d + 1).factorial : ℕ) : ℚ)) / ((2 ^ (2 * d + 1) : ℕ) : ℚ) := by
      simp only [D]; push_cast; ring
    rw [hrew2]
    have : Fact p.Prime := ⟨hp⟩
    have hv_d := four_mul_padicValNat_le hp h5 (by omega : 0 < d)
    have hv_f := four_mul_padicValNat_factorial_le hp h5 (2 * d + 1)
    have hv_f4 : 4 * padicValNat p (2 * d + 1).factorial ≤ 2 * d + 1 := by
      have : 4 ≤ p - 1 := by omega
      nlinarith
    have hv_prod : padicValNat p (d * (2 * d + 1).factorial) =
        padicValNat p d + padicValNat p (2 * d + 1).factorial :=
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)
    have hdiv := hnum_all.div_nat (d := d * (2 * d + 1).factorial) hp
      (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (by omega)
    exact (hdiv.div_nat_coprime h2cop).mono (by omega)

private lemma pdiv_div_sub_one {p : ℕ} (hp : p.Prime) {A B : ℚ}
    (hA : PDiv p 1 (A - 1)) (hB : PDiv p 1 (B - 1)) :
    PDiv p 1 (A / B - 1) := by
  have hBne : B ≠ 0 := fun h0 => PDiv.one_add_ne_zero hp hB (by linarith)
  rcases hB with ⟨a, b, hcop, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hcop)
  set num : ℤ := (b : ℤ) + a * (p : ℤ)
  have hB_eq : B = (num : ℚ) / (b : ℚ) := by
    have h1 : B = 1 + (a : ℚ) * (p : ℚ) ^ 1 / (b : ℚ) := by linarith
    rw [h1]; simp only [num, pow_one]; push_cast; field_simp [hb0]
  have hnum_ne : (num : ℚ) ≠ 0 := by
    intro h0; apply hBne; rw [hB_eq, h0, zero_div]
  have hnum_cop : Nat.Coprime num.natAbs p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hdz : (p : ℤ) ∣ num := Int.natCast_dvd.mpr hd
    have hdb : (p : ℤ) ∣ (b : ℤ) := by
      have : (b : ℤ) = num - a * (p : ℤ) := by simp [num]
      rw [this]; exact dvd_sub hdz (dvd_mul_left _ _)
    have hdbn : p ∣ b := by exact_mod_cast hdb
    exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdbn dvd_rfl))
  have hdiff : PDiv p 1 (A - B) := by
    have : A - B = (A - 1) - ((a : ℚ) * (p : ℚ) ^ 1 / (b : ℚ)) := by linarith
    rw [this]; exact hA.sub hp ⟨a, b, hcop, rfl⟩
  have hrew : A / B - 1 = (A - B) * (b : ℚ) / (num : ℚ) := by
    rw [hB_eq]; field_simp [hnum_ne, hb0]
  rw [hrew]
  rcases (hdiff.mul (PDiv.natCast p b)) with ⟨u, v, hcop_v, huv⟩
  rcases Int.natAbs_eq num with hpos | hneg
  · refine ⟨u, v * num.natAbs, hcop_v.mul_left hnum_cop, ?_⟩
    have hnum_q : (num : ℚ) = (num.natAbs : ℚ) := by rw [← Int.cast_natCast, ← hpos]
    rw [huv, hnum_q]; push_cast; ring
  · refine ⟨-u, v * num.natAbs, hcop_v.mul_left hnum_cop, ?_⟩
    have hnum_q : (num : ℚ) = -(num.natAbs : ℚ) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
    rw [huv, hnum_q]; push_cast; ring

private lemma pdiv_ratio_of_log {p K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℚ}
    (hA : PDiv p 1 (A - 1)) (hB : PDiv p 1 (B - 1))
    (hlog : PDiv p K (logM (2 * K) (A - 1) - logM (2 * K) (B - 1))) :
    PDiv p K (A / B - 1) := by
  have hBne : B ≠ 0 := fun h0 => PDiv.one_add_ne_zero hp hB (by linarith)
  have hq1 : PDiv p 1 (A / B - 1) := pdiv_div_sub_one hp hA hB
  have hmul_id : A - 1 = (A / B - 1) + (B - 1) + (A / B - 1) * (B - 1) := by
    field_simp [hBne]; ring
  have hadd := logM_mul1 (K := K) hp h5 hq1 hB
  rw [← hmul_id] at hadd
  have hlog_q : PDiv p K (logM (2 * K) (A / B - 1)) := by
    have hrew : logM (2 * K) (A / B - 1) =
        (logM (2 * K) (A - 1) - logM (2 * K) (B - 1)) -
        (logM (2 * K) (A - 1) - logM (2 * K) (A / B - 1) - logM (2 * K) (B - 1)) := by ring
    rw [hrew]
    exact hlog.sub hp hadd
  exact PDiv_of_logM1 hp h5 hq1 hlog_q

private lemma pdiv_mul_sub_one {p : ℕ} (hp : p.Prime) {A B : ℚ}
    (hA : PDiv p 1 (A - 1)) (hB : PDiv p 1 (B - 1)) :
    PDiv p 1 (A * B - 1) := by
  have : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by ring
  rw [this]
  exact (hA.add hp hB).add hp ((hA.mul hB).mono (by decide))

private lemma logM_mul_sub_one {p K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℚ}
    (hA : PDiv p 1 (A - 1)) (hB : PDiv p 1 (B - 1)) :
    PDiv p K (logM (2 * K) (A * B - 1) - logM (2 * K) (A - 1) - logM (2 * K) (B - 1)) := by
  have : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by ring
  rw [this]; exact logM_mul1 hp h5 hA hB

-- ============================================================
-- Step 4: Real.Gamma evaluation & Landau integrality of a(n)
-- ============================================================

private lemma gamma_odd_half (m : ℕ) :
    Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2 + 1) =
      (((2 * m + 1).doubleFactorial : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) * Real.Gamma (1 / 2 : ℝ) := by
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, Nat.cast_one, show (1 : ℕ).doubleFactorial = 1 from rfl, pow_one]
    exact Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  | succ m ih =>
    have hrew : (((2 * (m + 1) + 1 : ℕ) : ℝ) / 2 + 1) = (((2 * m + 1 : ℕ) : ℝ) / 2 + 1) + 1 := by
      push_cast; ring
    rw [hrew, Real.Gamma_add_one (by positivity), ih, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      Nat.doubleFactorial_add_two, pow_succ]
    push_cast; ring

private lemma a_even_eq (m : ℕ) :
    OMA.S_oeis_a365026.a (2 * m) =
      (((10 * m).factorial * (9 * m).factorial * m.factorial : ℕ) : ℝ) /
      (((4 * m).factorial ^ 2 * (5 * m).factorial ^ 2 * (2 * m).factorial : ℕ) : ℝ) := by
  simp only [OMA.S_oeis_a365026.a]
  have h1 : (((9 * (2 * m) : ℕ) : ℝ) / 2 + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : (((2 * m : ℕ) : ℝ) / 2 + 1) = (m : ℝ) + 1 := by push_cast; ring
  have h3 : (((5 * (2 * m) : ℕ) : ℝ) / 2 + 1) = ((5 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h3, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show 5 * (2 * m) = 10 * m by omega, show 2 * (2 * m) = 4 * m by omega]
  push_cast; ring

private lemma a_odd_df_eq (u : ℕ) :
    OMA.S_oeis_a365026.a (2 * u + 1) =
      (((5 * (2 * u + 1)).factorial * (9 * (2 * u + 1)).doubleFactorial *
        (2 * u + 1).doubleFactorial : ℕ) : ℝ) /
      (((2 * (2 * u + 1)).factorial ^ 2 * (5 * (2 * u + 1)).doubleFactorial ^ 2 *
        (2 * u + 1).factorial : ℕ) : ℝ) := by
  simp only [OMA.S_oeis_a365026.a]
  have h9 : 9 * (2 * u + 1) = 2 * (9 * u + 4) + 1 := by omega
  have h5 : 5 * (2 * u + 1) = 2 * (5 * u + 2) + 1 := by omega
  rw [h9, h5, gamma_odd_half (9 * u + 4), gamma_odd_half u, gamma_odd_half (5 * u + 2)]
  have hGne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpow : (2 : ℝ) ^ (9 * u + 4 + 1) * (2 : ℝ) ^ (u + 1) = ((2 : ℝ) ^ (5 * u + 2 + 1)) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have h2ne : (2 : ℝ) ^ (5 * u + 2 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2ne1 : (2 : ℝ) ^ (9 * u + 4 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2ne2 : (2 : ℝ) ^ (u + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [hGne, h2ne, h2ne1, h2ne2]
  linear_combination
    (((2 * (5 * u + 2) + 1).factorial : ℝ) * (((2 * (9 * u + 4) + 1).doubleFactorial : ℕ) : ℝ) *
      (((2 * u + 1).doubleFactorial : ℕ) : ℝ) * Real.Gamma (1 / 2 : ℝ) ^ 2) * hpow.symm

private lemma doubleFactorial_odd_mul_even (s : ℕ) :
    (2 * s + 1).doubleFactorial * (2 ^ s * s.factorial) = (2 * s + 1).factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    calc ((2 * s + 1) + 2) * (2 * s + 1).doubleFactorial * (2 ^ s * 2 * ((s + 1) * s.factorial))
        = ((2 * s + 1) + 2) * ((2 * s + 1) + 1) * ((2 * s + 1).doubleFactorial * (2 ^ s * s.factorial)) := by ring
      _ = ((2 * s + 1) + 2) * ((2 * s + 1) + 1) * (2 * s + 1).factorial := by rw [ih]
      _ = (2 * s + 2 + 1) * ((2 * s + 1 + 1) * (2 * s + 1).factorial) := by ring

private lemma a_odd_fac_eq (u : ℕ) :
    OMA.S_oeis_a365026.a (2 * u + 1) =
      (((18 * u + 9).factorial * (5 * u + 2).factorial ^ 2 : ℕ) : ℝ) /
      (((4 * u + 2).factorial ^ 2 * (10 * u + 5).factorial * (9 * u + 4).factorial * u.factorial : ℕ) : ℝ) := by
  rw [a_odd_df_eq u]
  have h9 := doubleFactorial_odd_mul_even (9 * u + 4)
  have h5 := doubleFactorial_odd_mul_even (5 * u + 2)
  have h1 := doubleFactorial_odd_mul_even u
  rw [show 2 * (9 * u + 4) + 1 = 18 * u + 9 by omega] at h9
  rw [show 2 * (5 * u + 2) + 1 = 10 * u + 5 by omega] at h5
  rw [show 9 * (2 * u + 1) = 18 * u + 9 by omega, show 5 * (2 * u + 1) = 10 * u + 5 by omega,
    show 2 * (2 * u + 1) = 4 * u + 2 by omega]
  have h9r : ((18 * u + 9).doubleFactorial : ℝ) * ((2 : ℝ) ^ (9 * u + 4) * ((9 * u + 4).factorial : ℝ)) =
      ((18 * u + 9).factorial : ℝ) := by exact_mod_cast h9
  have h5r : ((10 * u + 5).doubleFactorial : ℝ) * ((2 : ℝ) ^ (5 * u + 2) * ((5 * u + 2).factorial : ℝ)) =
      ((10 * u + 5).factorial : ℝ) := by exact_mod_cast h5
  have h1r : ((2 * u + 1).doubleFactorial : ℝ) * ((2 : ℝ) ^ u * (u.factorial : ℝ)) =
      ((2 * u + 1).factorial : ℝ) := by exact_mod_cast h1
  have hpow : (2 : ℝ) ^ (9 * u + 4) * (2 : ℝ) ^ u = ((2 : ℝ) ^ (5 * u + 2)) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hd1 : (((4 * u + 2).factorial ^ 2 * (10 * u + 5).doubleFactorial ^ 2 * (2 * u + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    have hdf : 0 < (10 * u + 5).doubleFactorial := by
      have := Nat.factorial_pos (10 * u + 5)
      rw [← h5] at this; exact Nat.pos_of_mul_pos_right this
    positivity
  have hd2 : (((4 * u + 2).factorial ^ 2 * (10 * u + 5).factorial * (9 * u + 4).factorial * u.factorial : ℕ) : ℝ) ≠ 0 := by
    positivity
  rw [div_eq_div_iff hd1 hd2]
  push_cast
  have hA : ((10 * u + 5).factorial : ℝ) * ((18 * u + 9).doubleFactorial : ℝ) * ((2 * u + 1).doubleFactorial : ℝ) *
        (((4 * u + 2).factorial : ℝ) ^ 2 * ((10 * u + 5).factorial : ℝ) * ((9 * u + 4).factorial : ℝ) * (u.factorial : ℝ)) *
        ((2 : ℝ) ^ (5 * u + 2)) ^ 2 =
      ((18 * u + 9).factorial : ℝ) * ((5 * u + 2).factorial : ℝ) ^ 2 *
        (((4 * u + 2).factorial : ℝ) ^ 2 * ((10 * u + 5).doubleFactorial : ℝ) ^ 2 * ((2 * u + 1).factorial : ℝ)) *
        ((2 : ℝ) ^ (5 * u + 2)) ^ 2 := by
    calc ((10 * u + 5).factorial : ℝ) * ((18 * u + 9).doubleFactorial : ℝ) * ((2 * u + 1).doubleFactorial : ℝ) *
          (((4 * u + 2).factorial : ℝ) ^ 2 * ((10 * u + 5).factorial : ℝ) * ((9 * u + 4).factorial : ℝ) * (u.factorial : ℝ)) *
          ((2 : ℝ) ^ (5 * u + 2)) ^ 2
        = ((10 * u + 5).factorial : ℝ) ^ 2 * ((4 * u + 2).factorial : ℝ) ^ 2 *
          (((18 * u + 9).doubleFactorial : ℝ) * ((2 : ℝ) ^ (9 * u + 4) * ((9 * u + 4).factorial : ℝ))) *
          (((2 * u + 1).doubleFactorial : ℝ) * ((2 : ℝ) ^ u * (u.factorial : ℝ))) := by
            rw [← hpow]; ring
      _ = (((10 * u + 5).doubleFactorial : ℝ) * ((2 : ℝ) ^ (5 * u + 2) * ((5 * u + 2).factorial : ℝ))) ^ 2 *
          ((4 * u + 2).factorial : ℝ) ^ 2 * ((18 * u + 9).factorial : ℝ) * ((2 * u + 1).factorial : ℝ) := by
            rw [h9r, h1r, h5r]
      _ = _ := by ring
  exact mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ (by norm_num))) hA

private lemma div_odd_sub_one {y M : ℕ} (hy : Odd y) (hM : 0 < M) :
    (y - 1) / (2 * M) = (y / M) / 2 := by
  set q := y / M
  have h1 : q * M ≤ y := by simpa [q, mul_comm] using Nat.div_mul_le_self y M
  have h2 : y < (q + 1) * M := by
    have hdm : q * M + y % M = y := by simpa [q, mul_comm] using Nat.div_add_mod y M
    have := Nat.mod_lt y hM; rw [Nat.add_mul, one_mul]; omega
  have hlo : (q / 2) * (2 * M) ≤ y - 1 := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk] at h1 ⊢
      have hqk : (k + k) / 2 = k := by omega
      rw [hqk]
      have hne : y ≠ (k + k) * M := by
        intro heq; rcases hy with ⟨t, ht⟩
        have : (k + k) * M = 2 * (k * M) := by ring
        omega
      have : k * (2 * M) = (k + k) * M := by ring
      omega
    · rw [hk] at h1 ⊢
      have hqk : (2 * k + 1) / 2 = k := by omega
      rw [hqk]
      have : (2 * k + 1) * M = k * (2 * M) + M := by ring
      omega
  have hhi : y - 1 < (q / 2 + 1) * (2 * M) := by
    have hqle : q + 1 ≤ 2 * (q / 2 + 1) := by omega
    have : (q + 1) * M ≤ (q / 2 + 1) * (2 * M) := by
      calc (q + 1) * M ≤ 2 * (q / 2 + 1) * M := Nat.mul_le_mul_right M hqle
        _ = (q / 2 + 1) * (2 * M) := by ring
    omega
  have hpos : 0 < 2 * M := by omega
  have hge : q / 2 ≤ (y - 1) / (2 * M) := (Nat.le_div_iff_mul_le hpos).mpr hlo
  have hlt : (y - 1) / (2 * M) < q / 2 + 1 := Nat.div_lt_of_lt_mul (by linarith)
  omega

private lemma landau_even (m M : ℕ) (hM : 0 < M) :
    2 * (4 * m / M) + 2 * (5 * m / M) + 2 * m / M ≤ 10 * m / M + 9 * m / M + m / M := by
  set q := m / M
  set r := m % M
  have hmr : m = q * M + r := by simpa [mul_comm] using (Nat.div_add_mod m M).symm
  have hr : r < M := Nat.mod_lt m hM
  have hdiv : ∀ c : ℕ, c * m / M = c * q + c * r / M := fun c => by
    rw [hmr, mul_add, show c * (q * M) = M * (c * q) by ring, Nat.mul_add_div hM]
  rw [hdiv 4, hdiv 5, hdiv 2, hdiv 10, hdiv 9]
  set t := 20 * r / M
  have ht_lt : t < 20 := Nat.div_lt_of_lt_mul (by nlinarith)
  have ht_mul : t * M ≤ 20 * r := by simpa [t, mul_comm] using Nat.div_mul_le_self (20 * r) M
  have hdiv_t : ∀ a b : ℕ, a * b = 20 → 0 < b → a * r / M = t / b := fun a b hab hb => by
    have h1 : a * r / M = (a * r * b) / (M * b) := (Nat.mul_div_mul_right (a * r) M hb).symm
    rw [h1, show a * r * b = 20 * r by rw [mul_right_comm, hab], ← Nat.div_div_eq_div_mul]
  have h2 : 2 * r / M = t / 10 := hdiv_t 2 10 rfl (by decide)
  have h4 : 4 * r / M = t / 5 := hdiv_t 4 5 rfl (by decide)
  have h5 : 5 * r / M = t / 4 := hdiv_t 5 4 rfl (by decide)
  have h10 : 10 * r / M = t / 2 := hdiv_t 10 2 rfl (by decide)
  have h9 : (9 * t) / 20 ≤ 9 * r / M := by
    rw [Nat.le_div_iff_mul_le hM]
    have h1 : (9 * t) / 20 * 20 ≤ 9 * t := by simpa [mul_comm] using Nat.div_mul_le_self (9 * t) 20
    have h2 : (9 * t) / 20 * M * 20 ≤ 9 * r * 20 := by
      calc (9 * t) / 20 * M * 20 = ((9 * t) / 20 * 20) * M := by ring
        _ ≤ 9 * t * M := Nat.mul_le_mul_right M h1
        _ = 9 * (t * M) := by ring
        _ ≤ 9 * (20 * r) := Nat.mul_le_mul_left 9 ht_mul
        _ = 9 * r * 20 := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by decide : 0 < 20)
  have hfin : ∀ k < 20, 2 * (k / 5) + 2 * (k / 4) + k / 10 ≤ k / 2 + 9 * k / 20 := by decide
  have hft := hfin t ht_lt
  rw [h2, h4, h5, h10]
  change 2 * (4 * q + t / 5) + 2 * (5 * q + t / 4) + (2 * q + t / 10) ≤
    10 * q + t / 2 + (9 * q + 9 * r / M) + q
  omega

private lemma landau_odd (u M : ℕ) (hM : 0 < M) :
    2 * ((4 * u + 2) / M) + (10 * u + 5) / M + (9 * u + 4) / M + u / M ≤
      (18 * u + 9) / M + 2 * ((5 * u + 2) / M) := by
  set q := u / M
  set r := u % M
  have hur : u = q * M + r := by simpa [mul_comm] using (Nat.div_add_mod u M).symm
  have hr : r < M := Nat.mod_lt u hM
  have hdiv : ∀ a b : ℕ, (a * u + b) / M = a * q + (a * r + b) / M := fun a b => by
    rw [hur, mul_add, add_assoc, show a * (q * M) = M * (a * q) by ring, Nat.mul_add_div hM]
  rw [hdiv 4 2, hdiv 10 5, hdiv 9 4, hdiv 18 9, hdiv 5 2]
  set x := 2 * r + 1
  have hx_odd : Odd x := ⟨r, rfl⟩
  have hx_lt : x < 2 * M := by omega
  have h5odd : Odd (5 * x) := Odd.mul ⟨2, rfl⟩ hx_odd
  have h9odd : Odd (9 * x) := Odd.mul ⟨4, rfl⟩ hx_odd
  have h5r : (5 * r + 2) / M = (5 * x - 1) / (2 * M) := by
    have h1 := (Nat.mul_div_mul_left (5 * r + 2) M (by decide : 0 < 2)).symm
    rw [show 2 * (5 * r + 2) = 5 * x - 1 by omega] at h1; exact h1
  have h9r : (9 * r + 4) / M = (9 * x - 1) / (2 * M) := by
    have h1 := (Nat.mul_div_mul_left (9 * r + 4) M (by decide : 0 < 2)).symm
    rw [show 2 * (9 * r + 4) = 9 * x - 1 by omega] at h1; exact h1
  rw [h5r, h9r, div_odd_sub_one h5odd hM, div_odd_sub_one h9odd hM,
    show 4 * r + 2 = 2 * x by omega, show 10 * r + 5 = 5 * x by omega, show 18 * r + 9 = 9 * x by omega]
  set t := 10 * x / M
  have ht_lt : t < 20 := Nat.div_lt_of_lt_mul (by nlinarith)
  have ht_mul : t * M ≤ 10 * x := by simpa [t, mul_comm] using Nat.div_mul_le_self (10 * x) M
  have hdiv_t : ∀ a b : ℕ, a * b = 10 → 0 < b → a * x / M = t / b := fun a b hab hb => by
    have h1 : a * x / M = (a * x * b) / (M * b) := (Nat.mul_div_mul_right (a * x) M hb).symm
    rw [h1, show a * x * b = 10 * x by rw [mul_right_comm, hab], ← Nat.div_div_eq_div_mul]
  have h2x : 2 * x / M = t / 5 := hdiv_t 2 5 rfl (by decide)
  have h5x : 5 * x / M = t / 2 := hdiv_t 5 2 rfl (by decide)
  have h9x : (9 * t) / 10 ≤ 9 * x / M := by
    rw [Nat.le_div_iff_mul_le hM]
    have h1 : (9 * t) / 10 * 10 ≤ 9 * t := by simpa [mul_comm] using Nat.div_mul_le_self (9 * t) 10
    have h2 : (9 * t) / 10 * M * 10 ≤ 9 * x * 10 := by
      calc (9 * t) / 10 * M * 10 = ((9 * t) / 10 * 10) * M := by ring
        _ ≤ 9 * t * M := Nat.mul_le_mul_right M h1
        _ = 9 * (t * M) := by ring
        _ ≤ 9 * (10 * x) := Nat.mul_le_mul_left 9 ht_mul
        _ = 9 * x * 10 := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by decide : 0 < 10)
  have hfin : ∀ k < 20, 2 * (k / 5) + k / 2 + (9 * k / 10) / 2 ≤ 9 * k / 10 + 2 * (k / 2 / 2) := by decide
  have hft := hfin t ht_lt
  rw [h2x, h5x]
  change 2 * (4 * q + t / 5) + (10 * q + t / 2) + (9 * q + (9 * x / M) / 2) + q ≤
    18 * q + 9 * x / M + 2 * (5 * q + (t / 2) / 2)
  omega

private lemma dvd_of_padicValNat_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p a ≤ padicValNat p b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma a_even_dvd (m : ℕ) :
    (4 * m).factorial ^ 2 * (5 * m).factorial ^ 2 * (2 * m).factorial ∣
      (10 * m).factorial * (9 * m).factorial * m.factorial := by
  refine dvd_of_padicValNat_le (by positivity) (by positivity) fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  set B := 10 * m + 1
  have hlog : ∀ k ≤ 10 * m, padicValNat p k.factorial = ∑ i ∈ Finset.Ico 1 B, k / p ^ i := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · refine padicValNat_factorial (Nat.log_lt_of_lt_pow hk0 ?_)
      calc k ≤ 10 * m := hk
        _ < B := by omega
        _ < 2 ^ B := Nat.lt_two_pow_self
        _ ≤ p ^ B := Nat.pow_le_pow_left hp.two_le B
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    sq, sq, padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    ← two_mul, ← two_mul,
    hlog (4 * m) (by omega), hlog (5 * m) (by omega), hlog (2 * m) (by omega),
    hlog (10 * m) (by omega), hlog (9 * m) (by omega), hlog m (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => landau_even m (p ^ i) (pow_pos hp.pos i)

private lemma a_odd_dvd (u : ℕ) :
    (4 * u + 2).factorial ^ 2 * (10 * u + 5).factorial * (9 * u + 4).factorial * u.factorial ∣
      (18 * u + 9).factorial * (5 * u + 2).factorial ^ 2 := by
  refine dvd_of_padicValNat_le (by positivity) (by positivity) fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  set B := 18 * u + 10
  have hlog : ∀ k ≤ 18 * u + 9, padicValNat p k.factorial = ∑ i ∈ Finset.Ico 1 B, k / p ^ i := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · refine padicValNat_factorial (Nat.log_lt_of_lt_pow hk0 ?_)
      calc k ≤ 18 * u + 9 := hk
        _ < B := by omega
        _ < 2 ^ B := Nat.lt_two_pow_self
        _ ≤ p ^ B := Nat.pow_le_pow_left hp.two_le B
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    sq, sq, padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    ← two_mul, ← two_mul,
    hlog (4 * u + 2) (by omega), hlog (10 * u + 5) (by omega), hlog (9 * u + 4) (by omega),
    hlog u (by omega), hlog (18 * u + 9) (by omega), hlog (5 * u + 2) (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => landau_odd u (p ^ i) (pow_pos hp.pos i)

private lemma a_is_nat (n : ℕ) : ∃ A : ℕ, 0 < A ∧ OMA.S_oeis_a365026.a n = (A : ℝ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨u, rfl⟩
  · rw [show m + m = 2 * m by omega, a_even_eq]
    rcases a_even_dvd m with ⟨A, hA⟩
    refine ⟨A, ?_, ?_⟩
    · by_contra h0; have : A = 0 := (by omega); subst this
      simp only [mul_zero] at hA; exact (by positivity : 0 < (10 * m).factorial * (9 * m).factorial * m.factorial).ne' hA
    · have hd : (((4 * m).factorial ^ 2 * (5 * m).factorial ^ 2 * (2 * m).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hA, Nat.cast_mul, mul_div_cancel_left₀ _ hd]
  · rw [a_odd_fac_eq]
    rcases a_odd_dvd u with ⟨A, hA⟩
    refine ⟨A, ?_, ?_⟩
    · by_contra h0; have : A = 0 := (by omega); subst this
      simp only [mul_zero] at hA; exact (by positivity : 0 < (18 * u + 9).factorial * (5 * u + 2).factorial ^ 2).ne' hA
    · have hd : (((4 * u + 2).factorial ^ 2 * (10 * u + 5).factorial * (9 * u + 4).factorial * u.factorial : ℕ) : ℝ) ≠ 0 := by
        positivity
      rw [hA, Nat.cast_mul, mul_div_cancel_left₀ _ hd]

-- ============================================================
-- Step 5: Main supercongruence for even N and odd N!
-- ============================================================

private lemma supercong_even {p r m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    (hm_dvd : p ^ (r - 1) ∣ m) :
    ∃ z : ℤ, OMA.S_oeis_a365026.a (2 * m * p) - OMA.S_oeis_a365026.a (2 * m) = (p : ℝ) ^ (3 * r) * z := by
  obtain ⟨A0, hA0_pos, hA0⟩ := a_is_nat (2 * m)
  obtain ⟨A1, hA1_pos, hA1⟩ := a_is_nat (2 * m * p)
  set K := 3 * r
  set numQ : ℚ := Q_nat p (10 * m) * Q_nat p (9 * m) * Q_nat p m
  set denQ : ℚ := Q_nat p (4 * m) ^ 2 * Q_nat p (5 * m) ^ 2 * Q_nat p (2 * m)
  have hratio : (A1 : ℚ) / (A0 : ℚ) = numQ / denQ := by
    have hA0_r := a_even_eq m
    have hA1_r : OMA.S_oeis_a365026.a (2 * m * p) =
        (((10 * m * p).factorial * (9 * m * p).factorial * (m * p).factorial : ℕ) : ℝ) /
        (((4 * m * p).factorial ^ 2 * (5 * m * p).factorial ^ 2 * (2 * m * p).factorial : ℕ) : ℝ) := by
      have := a_even_eq (m * p)
      rw [show 2 * (m * p) = 2 * m * p by ring, show 10 * (m * p) = 10 * m * p by ring,
        show 9 * (m * p) = 9 * m * p by ring, show 4 * (m * p) = 4 * m * p by ring,
        show 5 * (m * p) = 5 * m * p by ring] at this
      exact this
    have hA0_q : (A0 : ℚ) = (((10 * m).factorial * (9 * m).factorial * m.factorial : ℕ) : ℚ) /
        (((4 * m).factorial ^ 2 * (5 * m).factorial ^ 2 * (2 * m).factorial : ℕ) : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
      exact hA0.symm.trans hA0_r
    have hA1_q : (A1 : ℚ) = (((10 * m * p).factorial * (9 * m * p).factorial * (m * p).factorial : ℕ) : ℚ) /
        (((4 * m * p).factorial ^ 2 * (5 * m * p).factorial ^ 2 * (2 * m * p).factorial : ℕ) : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
      exact hA1.symm.trans hA1_r
    rw [hA0_q, hA1_q]
    push_cast
    rw [Q_nat_factorial_eq hp h5 (10 * m), Q_nat_factorial_eq hp h5 (9 * m), Q_nat_factorial_eq hp h5 m,
      Q_nat_factorial_eq hp h5 (4 * m), Q_nat_factorial_eq hp h5 (5 * m), Q_nat_factorial_eq hp h5 (2 * m)]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hf0 : ∀ k : ℕ, (k.factorial : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpow_p : (p : ℚ) ^ (10 * m) * (p : ℚ) ^ (9 * m) * (p : ℚ) ^ m =
        ((p : ℚ) ^ (4 * m)) ^ 2 * ((p : ℚ) ^ (5 * m)) ^ 2 * (p : ℚ) ^ (2 * m) := by
      simp only [← pow_mul, ← pow_add]; congr 1; omega
    have hpow_f : ((p - 1).factorial : ℚ) ^ (10 * m) * ((p - 1).factorial : ℚ) ^ (9 * m) * ((p - 1).factorial : ℚ) ^ m =
        (((p - 1).factorial : ℚ) ^ (4 * m)) ^ 2 * (((p - 1).factorial : ℚ) ^ (5 * m)) ^ 2 *
        ((p - 1).factorial : ℚ) ^ (2 * m) := by
      simp only [← pow_mul, ← pow_add]; congr 1; omega
    have hQpos : ∀ k : ℕ, Q_nat p k ≠ 0 := fun k => by
      refine Finset.prod_ne_zero_iff.mpr fun u _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      positivity
    simp only [numQ, denQ]
    field_simp [hp0, hf0, hQpos]
    calc (p : ℚ) ^ (10 * m) * ((p - 1).factorial : ℚ) ^ (10 * m) * (p : ℚ) ^ (9 * m) *
          ((p - 1).factorial : ℚ) ^ (9 * m) * (p : ℚ) ^ m * ((p - 1).factorial : ℚ) ^ m
        = ((p : ℚ) ^ (10 * m) * (p : ℚ) ^ (9 * m) * (p : ℚ) ^ m) *
          (((p - 1).factorial : ℚ) ^ (10 * m) * ((p - 1).factorial : ℚ) ^ (9 * m) *
            ((p - 1).factorial : ℚ) ^ m) := by ring
      _ = (((p : ℚ) ^ (4 * m)) ^ 2 * ((p : ℚ) ^ (5 * m)) ^ 2 * (p : ℚ) ^ (2 * m)) *
          ((((p - 1).factorial : ℚ) ^ (4 * m)) ^ 2 * (((p - 1).factorial : ℚ) ^ (5 * m)) ^ 2 *
            ((p - 1).factorial : ℚ) ^ (2 * m)) := by rw [hpow_p, hpow_f]
      _ = _ := by ring
  -- Compute logM (2*K) of numQ and denQ!
  have hQ10 := Q_nat_log (K := K) hp h5 (10 * m)
  have hQ9 := Q_nat_log (K := K) hp h5 (9 * m)
  have hQ1 := Q_nat_log (K := K) hp h5 m
  have hQ4 := Q_nat_log (K := K) hp h5 (4 * m)
  have hQ5 := Q_nat_log (K := K) hp h5 (5 * m)
  have hQ2 := Q_nat_log (K := K) hp h5 (2 * m)
  have hnum1 : PDiv p 1 (numQ - 1) := pdiv_mul_sub_one hp (pdiv_mul_sub_one hp hQ10.1 hQ9.1) hQ1.1
  have h4sq1 : PDiv p 1 (Q_nat p (4 * m) ^ 2 - 1) := by rw [sq]; exact pdiv_mul_sub_one hp hQ4.1 hQ4.1
  have h5sq1 : PDiv p 1 (Q_nat p (5 * m) ^ 2 - 1) := by rw [sq]; exact pdiv_mul_sub_one hp hQ5.1 hQ5.1
  have hden1 : PDiv p 1 (denQ - 1) := pdiv_mul_sub_one hp (pdiv_mul_sub_one hp h4sq1 h5sq1) hQ2.1
  have hnum_log : PDiv p K (logM (2 * K) (numQ - 1) - (LQ p K (10 * m) + LQ p K (9 * m) + LQ p K m)) := by
    have hm1 := logM_mul_sub_one (K := K) hp h5 (pdiv_mul_sub_one hp hQ10.1 hQ9.1) hQ1.1
    have hm2 := logM_mul_sub_one (K := K) hp h5 hQ10.1 hQ9.1
    have hrew : logM (2 * K) (numQ - 1) - (LQ p K (10 * m) + LQ p K (9 * m) + LQ p K m) =
        (logM (2 * K) (Q_nat p (10 * m) * Q_nat p (9 * m) * Q_nat p m - 1) -
          logM (2 * K) (Q_nat p (10 * m) * Q_nat p (9 * m) - 1) - logM (2 * K) (Q_nat p m - 1)) +
        (logM (2 * K) (Q_nat p (10 * m) * Q_nat p (9 * m) - 1) -
          logM (2 * K) (Q_nat p (10 * m) - 1) - logM (2 * K) (Q_nat p (9 * m) - 1)) +
        (logM (2 * K) (Q_nat p (10 * m) - 1) - LQ p K (10 * m)) +
        (logM (2 * K) (Q_nat p (9 * m) - 1) - LQ p K (9 * m)) +
        (logM (2 * K) (Q_nat p m - 1) - LQ p K m) := by simp only [numQ]; ring
    rw [hrew]
    exact (((hm1.add hp hm2).add hp hQ10.2).add hp hQ9.2).add hp hQ1.2
  have hden_log : PDiv p K (logM (2 * K) (denQ - 1) - (2 * LQ p K (4 * m) + 2 * LQ p K (5 * m) + LQ p K (2 * m))) := by
    have hm1 := logM_mul_sub_one (K := K) hp h5 (pdiv_mul_sub_one hp h4sq1 h5sq1) hQ2.1
    have hm2 := logM_mul_sub_one (K := K) hp h5 h4sq1 h5sq1
    have hm4 := logM_mul_sub_one (K := K) hp h5 hQ4.1 hQ4.1
    have hm5 := logM_mul_sub_one (K := K) hp h5 hQ5.1 hQ5.1
    rw [← sq] at hm4 hm5
    have hrew : logM (2 * K) (denQ - 1) - (2 * LQ p K (4 * m) + 2 * LQ p K (5 * m) + LQ p K (2 * m)) =
        (logM (2 * K) (Q_nat p (4 * m) ^ 2 * Q_nat p (5 * m) ^ 2 * Q_nat p (2 * m) - 1) -
          logM (2 * K) (Q_nat p (4 * m) ^ 2 * Q_nat p (5 * m) ^ 2 - 1) - logM (2 * K) (Q_nat p (2 * m) - 1)) +
        (logM (2 * K) (Q_nat p (4 * m) ^ 2 * Q_nat p (5 * m) ^ 2 - 1) -
          logM (2 * K) (Q_nat p (4 * m) ^ 2 - 1) - logM (2 * K) (Q_nat p (5 * m) ^ 2 - 1)) +
        (logM (2 * K) (Q_nat p (4 * m) ^ 2 - 1) - logM (2 * K) (Q_nat p (4 * m) - 1) - logM (2 * K) (Q_nat p (4 * m) - 1)) +
        (logM (2 * K) (Q_nat p (5 * m) ^ 2 - 1) - logM (2 * K) (Q_nat p (5 * m) - 1) - logM (2 * K) (Q_nat p (5 * m) - 1)) +
        2 * (logM (2 * K) (Q_nat p (4 * m) - 1) - LQ p K (4 * m)) +
        2 * (logM (2 * K) (Q_nat p (5 * m) - 1) - LQ p K (5 * m)) +
        (logM (2 * K) (Q_nat p (2 * m) - 1) - LQ p K (2 * m)) := by simp only [denQ]; ring
    rw [hrew]
    have h2_4 : PDiv p K (2 * (logM (2 * K) (Q_nat p (4 * m) - 1) - LQ p K (4 * m))) := by
      simpa using (PDiv.natCast p 2).mul hQ4.2
    have h2_5 : PDiv p K (2 * (logM (2 * K) (Q_nat p (5 * m) - 1) - LQ p K (5 * m))) := by
      simpa using (PDiv.natCast p 2).mul hQ5.2
    exact (((((hm1.add hp hm2).add hp hm4).add hp hm5).add hp h2_4).add hp h2_5).add hp hQ2.2
  have hLQ_bal : PDiv p K ((LQ p K (10 * m) + LQ p K (9 * m) + LQ p K m) -
      (2 * LQ p K (4 * m) + 2 * LQ p K (5 * m) + LQ p K (2 * m))) := by
    set xs : List (ℤ × ℕ) := [(1, 10 * m), (1, 9 * m), (1, m), (-2, 4 * m), (-2, 5 * m), (-1, 2 * m)]
    have hbal : (xs.map fun c => c.1 * (c.2 : ℤ)).sum = 0 := by simp [xs]; ring
    have hdvd : ∀ c ∈ xs, p ^ (r - 1) ∣ c.2 := by
      intro c hc
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hm_dvd | exact dvd_mul_of_dvd_right hm_dvd _
    have h := LQ_balanced_pdiv hp h5 hr xs hbal hdvd
    have hsum : (xs.map fun c => (c.1 : ℚ) * LQ p K c.2).sum =
        (LQ p K (10 * m) + LQ p K (9 * m) + LQ p K m) -
        (2 * LQ p K (4 * m) + 2 * LQ p K (5 * m) + LQ p K (2 * m)) := by
      simp [xs]; ring
    rwa [hsum] at h
  have hlog_diff : PDiv p K (logM (2 * K) (numQ - 1) - logM (2 * K) (denQ - 1)) := by
    have hrew : logM (2 * K) (numQ - 1) - logM (2 * K) (denQ - 1) =
        (logM (2 * K) (numQ - 1) - (LQ p K (10 * m) + LQ p K (9 * m) + LQ p K m)) -
        (logM (2 * K) (denQ - 1) - (2 * LQ p K (4 * m) + 2 * LQ p K (5 * m) + LQ p K (2 * m))) +
        ((LQ p K (10 * m) + LQ p K (9 * m) + LQ p K m) -
         (2 * LQ p K (4 * m) + 2 * LQ p K (5 * m) + LQ p K (2 * m))) := by ring
    rw [hrew]
    exact (hnum_log.sub hp hden_log).add hp hLQ_bal
  have hrat_pdiv : PDiv p K (numQ / denQ - 1) := pdiv_ratio_of_log hp h5 hnum1 hden1 hlog_diff
  have hdiff_pdiv : PDiv p K (((A1 : ℤ) - (A0 : ℤ) : ℤ) : ℚ) := by
    have hA0ne : (A0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA0_pos.ne'
    have hrew : (((A1 : ℤ) - (A0 : ℤ) : ℤ) : ℚ) = (A0 : ℚ) * (numQ / denQ - 1) := by
      rw [← hratio]; push_cast; field_simp [hA0ne]
    rw [hrew]
    simpa using (PDiv.natCast p A0).mul hrat_pdiv
  obtain ⟨z, hz⟩ := PDiv.int_dvd_of_pdiv hp hdiff_pdiv
  refine ⟨z, ?_⟩
  rw [hA1, hA0]
  have hz_r : ((A1 : ℤ) - (A0 : ℤ) : ℝ) = ((p : ℤ) ^ (3 * r) * z : ℝ) := by exact_mod_cast hz
  push_cast at hz_r ⊢
  exact hz_r

private lemma supercong_odd {p r u : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    (hu_dvd : p ^ (r - 1) ∣ 2 * u + 1) :
    ∃ z : ℤ, OMA.S_oeis_a365026.a ((2 * u + 1) * p) - OMA.S_oeis_a365026.a (2 * u + 1) =
      (p : ℝ) ^ (3 * r) * z := by
  set N := 2 * u + 1
  obtain ⟨A0, hA0_pos, hA0⟩ := a_is_nat N
  obtain ⟨A1, hA1_pos, hA1⟩ := a_is_nat (N * p)
  set K := 3 * r
  set Qrat : ℚ := Q_nat p (5 * N) / (Q_nat p (2 * N) ^ 2 * Q_nat p N)
  set Rrat : ℚ := (R_odd p (9 * N) * R_odd p N) / R_odd p (5 * N) ^ 2
  have hNp_odd : Odd (N * p) := Odd.mul ⟨u, rfl⟩ (hp.odd_of_ne_two (by omega))
  rcases hNp_odd with ⟨u1, hu1⟩
  have hratio : (A1 : ℚ) / (A0 : ℚ) = Qrat * Rrat := by
    have hA0_r := a_odd_df_eq u
    have hA1_r : OMA.S_oeis_a365026.a (N * p) =
        (((5 * N * p).factorial * (9 * N * p).doubleFactorial * (N * p).doubleFactorial : ℕ) : ℝ) /
        (((2 * N * p).factorial ^ 2 * (5 * N * p).doubleFactorial ^ 2 * (N * p).factorial : ℕ) : ℝ) := by
      have := a_odd_df_eq u1
      rw [← hu1, show 5 * (N * p) = 5 * N * p by ring, show 9 * (N * p) = 9 * N * p by ring,
        show 2 * (N * p) = 2 * N * p by ring] at this
      exact this
    have hA0_q : (A0 : ℚ) =
        (((5 * N).factorial * (9 * N).doubleFactorial * N.doubleFactorial : ℕ) : ℚ) /
        (((2 * N).factorial ^ 2 * (5 * N).doubleFactorial ^ 2 * N.factorial : ℕ) : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
      exact hA0.symm.trans hA0_r
    have hA1_q : (A1 : ℚ) =
        (((5 * N * p).factorial * (9 * N * p).doubleFactorial * (N * p).doubleFactorial : ℕ) : ℚ) /
        (((2 * N * p).factorial ^ 2 * (5 * N * p).doubleFactorial ^ 2 * (N * p).factorial : ℕ) : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
      exact hA1.symm.trans hA1_r
    rw [hA0_q, hA1_q]
    push_cast
    rw [Q_nat_factorial_eq hp h5 (5 * N), Q_nat_factorial_eq hp h5 (2 * N), Q_nat_factorial_eq hp h5 N]
    have hR9 := R_odd_doubleFactorial_eq hp h5 (9 * u + 4)
    have hR5 := R_odd_doubleFactorial_eq hp h5 (5 * u + 2)
    have hR1 := R_odd_doubleFactorial_eq hp h5 u
    rw [show 2 * (9 * u + 4) + 1 = 9 * N by simp only [N]; omega] at hR9
    rw [show 2 * (5 * u + 2) + 1 = 5 * N by simp only [N]; omega] at hR5
    rw [show 2 * u + 1 = N from rfl] at hR1
    rw [hR9, hR5, hR1]
    set h := (p - 1) / 2
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hf0 : ∀ k : ℕ, (k.factorial : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hdf0 : ∀ k : ℕ, (k.doubleFactorial : ℚ) ≠ 0 := fun k => by
      have : 0 < k.doubleFactorial := by
        induction k using Nat.strongRecOn with
        | ind k ih =>
          rcases k with _ | _ | k
          · simp
          · simp
          · rw [Nat.doubleFactorial_add_two]; exact Nat.mul_pos (by omega) (ih k (by omega))
      exact Nat.cast_ne_zero.mpr this.ne'
    have hQne : ∀ k : ℕ, Q_nat p k ≠ 0 := fun k => by
      refine Finset.prod_ne_zero_iff.mpr fun v _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      positivity
    have hRne : R_odd p (5 * N) ≠ 0 := by
      have h1 := (R_odd_log (r := r) (s := 5 * u + 2) hp h5 hr
        (by rw [show 2 * (5 * u + 2) + 1 = 5 * N by simp only [N]; omega]; exact dvd_mul_of_dvd_right hu_dvd 5)).1
      rw [show 2 * (5 * u + 2) + 1 = 5 * N by simp only [N]; omega] at h1
      exact fun h0 => PDiv.one_add_ne_zero hp h1 (by linarith)
    have hpow_p1 : (p : ℚ) ^ (5 * N) = ((p : ℚ) ^ (2 * N)) ^ 2 * (p : ℚ) ^ N := by
      simp only [← pow_mul, ← pow_add]; congr 1; omega
    have hpow_p2 : (p : ℚ) ^ (9 * u + 4 + 1) * (p : ℚ) ^ (u + 1) = ((p : ℚ) ^ (5 * u + 2 + 1)) ^ 2 := by
      simp only [← pow_mul, ← pow_add]; congr 1; omega
    have hpow_f : ((p - 1).factorial : ℚ) ^ (5 * N) =
        (((p - 1).factorial : ℚ) ^ (2 * N)) ^ 2 * ((p - 1).factorial : ℚ) ^ N := by
      simp only [← pow_mul, ← pow_add]; congr 1; omega
    have hpow_s : (-1 : ℚ) ^ (h * (9 * u + 4 + 1)) * (-1 : ℚ) ^ (h * (u + 1)) =
        ((-1 : ℚ) ^ (h * (5 * u + 2 + 1))) ^ 2 := by
      simp only [← pow_mul, ← pow_add]; congr 1; ring
    have hpow_E : (((2 * h).doubleFactorial : ℚ) ^ (9 * N)) * (((2 * h).doubleFactorial : ℚ) ^ N) =
        ((((2 * h).doubleFactorial : ℚ) ^ (5 * N))) ^ 2 := by
      simp only [← pow_mul, ← pow_add]; congr 1; omega
    simp only [Qrat, Rrat]
    field_simp [hp0, hf0, hdf0, hQne, hRne]
    simp only [← pow_mul]
    have e1 : 5 * N + (9 * u + 4 + 1) + (u + 1) = 2 * N * 2 + (5 * u + 2 + 1) * 2 + N := by
      simp only [N]; omega
    have e2 : h * (9 * u + 4 + 1) + h * (u + 1) = h * (5 * u + 2 + 1) * 2 := by ring
    have e3 : 9 * N + N = 5 * N * 2 := by omega
    have e4 : 5 * N = 2 * N * 2 + N := by omega
    have h1 : (p : ℚ) ^ (5 * N) * (p : ℚ) ^ (9 * u + 4 + 1) * (p : ℚ) ^ (u + 1) =
        (p : ℚ) ^ (2 * N * 2) * (p : ℚ) ^ ((5 * u + 2 + 1) * 2) * (p : ℚ) ^ N := by
      simp only [← pow_add, e1]
    have h2 : (-1 : ℚ) ^ (h * (9 * u + 4 + 1)) * (-1 : ℚ) ^ (h * (u + 1)) =
        (-1 : ℚ) ^ (h * (5 * u + 2 + 1) * 2) := by
      rw [← pow_add, e2]
    have h3 : (((2 * h).doubleFactorial : ℚ) ^ (9 * N)) * (((2 * h).doubleFactorial : ℚ) ^ N) =
        (((2 * h).doubleFactorial : ℚ) ^ (5 * N * 2)) := by
      rw [← pow_add, e3]
    have h4 : ((p - 1).factorial : ℚ) ^ (5 * N) =
        ((p - 1).factorial : ℚ) ^ (2 * N * 2) * ((p - 1).factorial : ℚ) ^ N := by
      rw [← pow_add, e4]
    calc (p : ℚ) ^ (5 * N) * ((p - 1).factorial : ℚ) ^ (5 * N) * (p : ℚ) ^ (9 * u + 4 + 1) *
          (-1 : ℚ) ^ (h * (9 * u + 4 + 1)) * ((2 * h).doubleFactorial : ℚ) ^ (9 * N) *
          R_odd p (9 * N) * (p : ℚ) ^ (u + 1) * (-1 : ℚ) ^ (h * (u + 1)) *
          ((2 * h).doubleFactorial : ℚ) ^ N * R_odd p N
        = ((p : ℚ) ^ (5 * N) * (p : ℚ) ^ (9 * u + 4 + 1) * (p : ℚ) ^ (u + 1)) *
          (((p - 1).factorial : ℚ) ^ (5 * N)) *
          ((-1 : ℚ) ^ (h * (9 * u + 4 + 1)) * (-1 : ℚ) ^ (h * (u + 1))) *
          (((2 * h).doubleFactorial : ℚ) ^ (9 * N) * ((2 * h).doubleFactorial : ℚ) ^ N) *
          (R_odd p (9 * N) * R_odd p N) := by ring
      _ = ((p : ℚ) ^ (2 * N * 2) * (p : ℚ) ^ ((5 * u + 2 + 1) * 2) * (p : ℚ) ^ N) *
          (((p - 1).factorial : ℚ) ^ (2 * N * 2) * ((p - 1).factorial : ℚ) ^ N) *
          ((-1 : ℚ) ^ (h * (5 * u + 2 + 1) * 2)) *
          (((2 * h).doubleFactorial : ℚ) ^ (5 * N * 2)) *
          (R_odd p (9 * N) * R_odd p N) := by rw [h1, h2, h3, h4]
      _ = _ := by ring
  -- Part A: PDiv p K (Qrat - 1)
  have hQrat : PDiv p K (Qrat - 1) := by
    have hQ5 := Q_nat_log (K := K) hp h5 (5 * N)
    have hQ2 := Q_nat_log (K := K) hp h5 (2 * N)
    have hQ1 := Q_nat_log (K := K) hp h5 N
    have h2sq1 : PDiv p 1 (Q_nat p (2 * N) ^ 2 - 1) := by rw [sq]; exact pdiv_mul_sub_one hp hQ2.1 hQ2.1
    have hden1 : PDiv p 1 (Q_nat p (2 * N) ^ 2 * Q_nat p N - 1) := pdiv_mul_sub_one hp h2sq1 hQ1.1
    have hden_log : PDiv p K (logM (2 * K) (Q_nat p (2 * N) ^ 2 * Q_nat p N - 1) -
        (2 * LQ p K (2 * N) + LQ p K N)) := by
      have hm1 := logM_mul_sub_one (K := K) hp h5 h2sq1 hQ1.1
      have hm2 := logM_mul_sub_one (K := K) hp h5 hQ2.1 hQ2.1
      rw [← sq] at hm2
      have hrew : logM (2 * K) (Q_nat p (2 * N) ^ 2 * Q_nat p N - 1) - (2 * LQ p K (2 * N) + LQ p K N) =
          (logM (2 * K) (Q_nat p (2 * N) ^ 2 * Q_nat p N - 1) -
            logM (2 * K) (Q_nat p (2 * N) ^ 2 - 1) - logM (2 * K) (Q_nat p N - 1)) +
          (logM (2 * K) (Q_nat p (2 * N) ^ 2 - 1) - logM (2 * K) (Q_nat p (2 * N) - 1) -
            logM (2 * K) (Q_nat p (2 * N) - 1)) +
          2 * (logM (2 * K) (Q_nat p (2 * N) - 1) - LQ p K (2 * N)) +
          (logM (2 * K) (Q_nat p N - 1) - LQ p K N) := by ring
      rw [hrew]
      have h2_2 : PDiv p K (2 * (logM (2 * K) (Q_nat p (2 * N) - 1) - LQ p K (2 * N))) := by
        simpa using (PDiv.natCast p 2).mul hQ2.2
      exact ((hm1.add hp hm2).add hp h2_2).add hp hQ1.2
    have hLQ_bal : PDiv p K (LQ p K (5 * N) - (2 * LQ p K (2 * N) + LQ p K N)) := by
      set xs : List (ℤ × ℕ) := [(1, 5 * N), (-2, 2 * N), (-1, N)]
      have hbal : (xs.map fun c => c.1 * (c.2 : ℤ)).sum = 0 := by simp [xs]; ring
      have hdvd : ∀ c ∈ xs, p ^ (r - 1) ∣ c.2 := by
        intro c hc
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;>
          first | exact hu_dvd | exact dvd_mul_of_dvd_right hu_dvd _
      have h := LQ_balanced_pdiv hp h5 hr xs hbal hdvd
      have hsum : (xs.map fun c => (c.1 : ℚ) * LQ p K c.2).sum =
          LQ p K (5 * N) - (2 * LQ p K (2 * N) + LQ p K N) := by simp [xs]; ring
      rwa [hsum] at h
    have hlog_diff : PDiv p K (logM (2 * K) (Q_nat p (5 * N) - 1) -
        logM (2 * K) (Q_nat p (2 * N) ^ 2 * Q_nat p N - 1)) := by
      have hrew : logM (2 * K) (Q_nat p (5 * N) - 1) - logM (2 * K) (Q_nat p (2 * N) ^ 2 * Q_nat p N - 1) =
          (logM (2 * K) (Q_nat p (5 * N) - 1) - LQ p K (5 * N)) -
          (logM (2 * K) (Q_nat p (2 * N) ^ 2 * Q_nat p N - 1) - (2 * LQ p K (2 * N) + LQ p K N)) +
          (LQ p K (5 * N) - (2 * LQ p K (2 * N) + LQ p K N)) := by ring
      rw [hrew]
      exact (hQ5.2.sub hp hden_log).add hp hLQ_bal
    exact pdiv_ratio_of_log hp h5 hQ5.1 hden1 hlog_diff
  -- Part B: PDiv p K (Rrat - 1)
  have hRrat : PDiv p K (Rrat - 1) := by
    have hR9 := R_odd_log (r := r) (s := 9 * u + 4) hp h5 hr
      (by rw [show 2 * (9 * u + 4) + 1 = 9 * N by simp only [N]; omega]; exact dvd_mul_of_dvd_right hu_dvd 9)
    have hR5 := R_odd_log (r := r) (s := 5 * u + 2) hp h5 hr
      (by rw [show 2 * (5 * u + 2) + 1 = 5 * N by simp only [N]; omega]; exact dvd_mul_of_dvd_right hu_dvd 5)
    have hR1 := R_odd_log (r := r) (s := u) hp h5 hr hu_dvd
    rw [show 2 * (9 * u + 4) + 1 = 9 * N by simp only [N]; omega] at hR9
    rw [show 2 * (5 * u + 2) + 1 = 5 * N by simp only [N]; omega] at hR5
    have hnum1 : PDiv p 1 (R_odd p (9 * N) * R_odd p N - 1) := pdiv_mul_sub_one hp hR9.1 hR1.1
    have hden1 : PDiv p 1 (R_odd p (5 * N) ^ 2 - 1) := by rw [sq]; exact pdiv_mul_sub_one hp hR5.1 hR5.1
    have hnum_log : PDiv p K (logM (2 * K) (R_odd p (9 * N) * R_odd p N - 1) -
        (LR_main p K (9 * N) + LR_main p K N)) := by
      have hm := logM_mul_sub_one (K := K) hp h5 hR9.1 hR1.1
      have hrew : logM (2 * K) (R_odd p (9 * N) * R_odd p N - 1) - (LR_main p K (9 * N) + LR_main p K N) =
          (logM (2 * K) (R_odd p (9 * N) * R_odd p N - 1) -
            logM (2 * K) (R_odd p (9 * N) - 1) - logM (2 * K) (R_odd p N - 1)) +
          (logM (2 * K) (R_odd p (9 * N) - 1) - LR_main p K (9 * N)) +
          (logM (2 * K) (R_odd p N - 1) - LR_main p K N) := by ring
      rw [hrew]
      exact (hm.add hp hR9.2).add hp hR1.2
    have hden_log : PDiv p K (logM (2 * K) (R_odd p (5 * N) ^ 2 - 1) - 2 * LR_main p K (5 * N)) := by
      have hm := logM_mul_sub_one (K := K) hp h5 hR5.1 hR5.1
      rw [← sq] at hm
      have hrew : logM (2 * K) (R_odd p (5 * N) ^ 2 - 1) - 2 * LR_main p K (5 * N) =
          (logM (2 * K) (R_odd p (5 * N) ^ 2 - 1) - logM (2 * K) (R_odd p (5 * N) - 1) -
            logM (2 * K) (R_odd p (5 * N) - 1)) +
          2 * (logM (2 * K) (R_odd p (5 * N) - 1) - LR_main p K (5 * N)) := by ring
      rw [hrew]
      have h2_5 : PDiv p K (2 * (logM (2 * K) (R_odd p (5 * N) - 1) - LR_main p K (5 * N))) := by
        simpa using (PDiv.natCast p 2).mul hR5.2
      exact hm.add hp h2_5
    have hLR_bal : PDiv p K ((LR_main p K (9 * N) + LR_main p K N) - 2 * LR_main p K (5 * N)) := by
      set xs : List (ℤ × ℕ) := [(1, 9 * N), (1, N), (-2, 5 * N)]
      have hodd_k : ∀ c ∈ xs, Odd c.2 := by
        intro c hc
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨9 * u + 4, by simp only [N]; omega⟩
        · exact ⟨u, rfl⟩
        · exact ⟨5 * u + 2, by simp only [N]; omega⟩
      have hbal : (xs.map fun c => c.1 * (c.2 : ℤ)).sum = 0 := by simp [xs]; ring
      have hdvd : ∀ c ∈ xs, p ^ (r - 1) ∣ c.2 := by
        intro c hc
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;>
          first | exact hu_dvd | exact dvd_mul_of_dvd_right hu_dvd _
      have h := LR_balanced_pdiv hp h5 hr xs hodd_k hbal hdvd
      have hsum : (xs.map fun c => (c.1 : ℚ) * LR_main p K c.2).sum =
          (LR_main p K (9 * N) + LR_main p K N) - 2 * LR_main p K (5 * N) := by simp [xs]; ring
      rwa [hsum] at h
    have hlog_diff : PDiv p K (logM (2 * K) (R_odd p (9 * N) * R_odd p N - 1) -
        logM (2 * K) (R_odd p (5 * N) ^ 2 - 1)) := by
      have hrew : logM (2 * K) (R_odd p (9 * N) * R_odd p N - 1) - logM (2 * K) (R_odd p (5 * N) ^ 2 - 1) =
          (logM (2 * K) (R_odd p (9 * N) * R_odd p N - 1) - (LR_main p K (9 * N) + LR_main p K N)) -
          (logM (2 * K) (R_odd p (5 * N) ^ 2 - 1) - 2 * LR_main p K (5 * N)) +
          ((LR_main p K (9 * N) + LR_main p K N) - 2 * LR_main p K (5 * N)) := by ring
      rw [hrew]
      exact (hnum_log.sub hp hden_log).add hp hLR_bal
    exact pdiv_ratio_of_log hp h5 hnum1 hden1 hlog_diff
  have hprod_pdiv : PDiv p K (Qrat * Rrat - 1) := by
    have : Qrat * Rrat - 1 = (Qrat - 1) + (Rrat - 1) + (Qrat - 1) * (Rrat - 1) := by ring
    rw [this]
    exact (hQrat.add hp hRrat).add hp ((hQrat.mul hRrat).mono (by omega))
  have hdiff_pdiv : PDiv p K (((A1 : ℤ) - (A0 : ℤ) : ℤ) : ℚ) := by
    have hA0ne : (A0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA0_pos.ne'
    have hrew : (((A1 : ℤ) - (A0 : ℤ) : ℤ) : ℚ) = (A0 : ℚ) * (Qrat * Rrat - 1) := by
      rw [← hratio]; push_cast; field_simp [hA0ne]
    rw [hrew]
    simpa using (PDiv.natCast p A0).mul hprod_pdiv
  obtain ⟨z, hz⟩ := PDiv.int_dvd_of_pdiv hp hdiff_pdiv
  refine ⟨z, ?_⟩
  rw [hA1, hA0]
  have hz_r : ((A1 : ℤ) - (A0 : ℤ) : ℝ) = ((p : ℤ) ^ (3 * r) * z : ℝ) := by exact_mod_cast hz
  push_cast at hz_r ⊢
  exact hz_r

end OMA_A365026

theorem OMA.solution : type_of% @OMA.S_oeis_a365026.main := by
  intro p hp h5 n r hr
  have hNp : n * p ^ r = (n * p ^ (r - 1)) * p := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  rw [hNp]
  set N := n * p ^ (r - 1)
  have hNdvd : p ^ (r - 1) ∣ N := dvd_mul_left _ n
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨u, hu⟩
  · have hN2 : N = 2 * m := by omega
    have hm_dvd : p ^ (r - 1) ∣ m := by
      have hcop : Nat.Coprime (p ^ (r - 1)) 2 :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).pow_left _
      rw [hN2] at hNdvd
      exact hcop.dvd_of_dvd_mul_left hNdvd
    rw [hN2]
    exact OMA_A365026.supercong_even hp h5 hr hm_dvd
  · rw [hu] at hNdvd ⊢
    exact OMA_A365026.supercong_odd hp h5 hr hNdvd
