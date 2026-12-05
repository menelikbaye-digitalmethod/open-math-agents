import OMAStatements.S_mo_264281

/-!
Two embeddings over the base field that differ on the given integer turn the translates into
integral units with a fixed nonzero difference. For the unit equation, Dirichlet's theorem lets
us restrict to fixed cosets of large powers. Padé approximation at the embeddings that account
for most of the height then gives an integral linear form with absolute norm strictly between
zero and one.
-/

-- The Padé polynomials and their identities below are from ABC.abc.R1.H1.
namespace OMA.P_mo_264281

open Polynomial

/-- The coefficient of `X^k` in `F ν m`:
`(-1)^k * binom(m + ν, k) * binom(2m - k, m)`, the generalized binomial coefficient written as
`(∏_{j<k} (m + ν - j)) / k!`. Only `k ≤ m` is ever used (for `k > m` and `m = 0` the natural
subtraction `2 * m - k` makes the value meaningless). -/
noncomputable def cf (ν : ℚ) (m k : ℕ) : ℚ :=
  (-1) ^ k * (∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ))) / (k.factorial : ℚ)
    * (((2 * m - k).choose m : ℕ) : ℚ)

/-- `F ν m = ∑_{k ≤ m} cf ν m k * X^k`, that is `binom(2m, m) * ₂F₁(-m, -m - ν; -2m; X)`.
`F (1/n) m` and `F (-1/n) m` are the numerator and the denominator of the diagonal Pade
approximant of `(1 - X)^(1/n)`. -/
noncomputable def F (ν : ℚ) (m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (cf ν m k) * X ^ k

/-- The identities and coefficient bounds for the integer Padé approximants. -/
structure PadeSys (n K : ℕ) (P Q : ℕ → ℤ[X]) : Prop where
  one_le : 1 ≤ K
  degP : ∀ m, (P m).natDegree ≤ m
  degQ : ∀ m, (Q m).natDegree ≤ m
  coeff_zero_eq : ∀ m, (P m).coeff 0 = (Q m).coeff 0
  coeff_zero_ne : ∀ m, (P m).coeff 0 ≠ 0
  pade : ∀ m, (X : ℤ[X]) ^ (2 * m + 1) ∣ (P m) ^ n - (1 - X) * (Q m) ^ n
  det : ∀ m, ∃ d : ℤ, d ≠ 0 ∧ P m * Q (m + 1) - P (m + 1) * Q m = C d * X ^ (2 * m + 1)
  sizeP : ∀ m, ∑ k ∈ Finset.range (m + 1), |(P m).coeff k| ≤ (K : ℤ) ^ m
  sizeQ : ∀ m, ∑ k ∈ Finset.range (m + 1), |(Q m).coeff k| ≤ (K : ℤ) ^ m

-- Padé approximants to the binomial function

-- ode
section OD

lemma OD_coeff (ν : ℚ) (m k : ℕ) :
    (F ν m).coeff k = if k ≤ m then cf ν m k else 0 := by
  simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma OD_cf_rec (ν : ℚ) (m k : ℕ) (hk : k < m) :
    ((k : ℚ) + 1) * ((k : ℚ) - 2 * m) * cf ν m (k + 1)
      = ((k : ℚ) - m) * ((k : ℚ) - m - ν) * cf ν m k := by
  have hch : ((2 * m - (k + 1)).choose m * (2 * m - k) : ℕ)
      = (2 * m - k).choose m * (m - k) := by
    have h := Nat.choose_mul_succ_eq (2 * m - (k + 1)) m
    have e1 : 2 * m - (k + 1) + 1 = 2 * m - k := by omega
    have e2 : 2 * m - k - m = m - k := by omega
    rw [e1, e2] at h
    exact h
  have hch' : (((2 * m - (k + 1)).choose m : ℕ) : ℚ) * (2 * (m : ℚ) - k)
      = (((2 * m - k).choose m : ℕ) : ℚ) * ((m : ℚ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) hch
    simp only [Nat.cast_mul] at this
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith [this]
  unfold cf
  rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  have hf : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  generalize (∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ))) = P
  generalize ((-1 : ℚ) ^ k) = s
  generalize ((k.factorial : ℕ) : ℚ) = f at hf ⊢
  generalize (((2 * m - (k + 1)).choose m : ℕ) : ℚ) = c1 at hch' ⊢
  generalize (((2 * m - k).choose m : ℕ) : ℚ) = c0 at hch' ⊢
  field_simp
  linear_combination (s * P * ((m : ℚ) + ν - k)) * hch'

lemma OD_rec (ν : ℚ) (m k : ℕ) :
    ((k : ℚ) + 1) * ((k : ℚ) - 2 * m) * (F ν m).coeff (k + 1)
      = ((k : ℚ) - m) * ((k : ℚ) - m - ν) * (F ν m).coeff k := by
  rw [OD_coeff, OD_coeff]
  rcases lt_trichotomy k m with h | h | h
  · rw [if_pos (by omega), if_pos h.le]
    exact OD_cf_rec ν m k h
  · subst h
    simp
  · rw [if_neg (by omega), if_neg (by omega)]
    simp

lemma ode (ν : ℚ) (m : ℕ) :
    X * (1 - X) * derivative (derivative (F ν m))
      + (C (-(2 * (m : ℚ))) + C (2 * (m : ℚ) + ν - 1) * X) * derivative (F ν m)
      - C ((m : ℚ) * ((m : ℚ) + ν)) * F ν m = 0 := by
  have e : X * (1 - X) * derivative (derivative (F ν m))
      + (C (-(2 * (m : ℚ))) + C (2 * (m : ℚ) + ν - 1) * X) * derivative (F ν m)
      - C ((m : ℚ) * ((m : ℚ) + ν)) * F ν m
      = X * derivative (derivative (F ν m)) - X * (X * derivative (derivative (F ν m)))
        + C (-(2 * (m : ℚ))) * derivative (F ν m)
        + C (2 * (m : ℚ) + ν - 1) * (X * derivative (F ν m))
        - C ((m : ℚ) * ((m : ℚ) + ν)) * F ν m := by ring
  rw [e]
  ext n
  rcases n with _ | n
  · have h0 := OD_rec ν m 0
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_derivative,
      coeff_zero]
    push_cast at h0 ⊢
    linear_combination h0
  · have h1 := OD_rec ν m (n + 1)
    rcases n with _ | n
    · simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
        coeff_derivative, coeff_zero]
      push_cast at h1 ⊢
      linear_combination h1
    · simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
        coeff_zero]
      push_cast at h1 ⊢
      linear_combination h1

end OD

-- pade
section PD

/-- The constant coefficient of `F ν m` is `binom(2m, m)`. -/
lemma PD_coeff_zero (ν : ℚ) (m : ℕ) : (F ν m).coeff 0 = ((2 * m).choose m : ℚ) := by
  unfold F
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · simp [cf]
  · intro k _ hk
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hk), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos m)) h

/-- The Wronskian-type combination `W = n (1 - X) (A' B - A B') + A B` satisfies the Euler
equation `X W' = 2m W` when `n ν = 1`. -/
lemma PD_wronskian (n : ℕ) (ν : ℚ) (hν : (n : ℚ) * ν = 1) (m : ℕ) :
    X * derivative (C (n : ℚ) * (1 - X)
        * (derivative (F ν m) * F (-ν) m - F ν m * derivative (F (-ν) m))
        + F ν m * F (-ν) m)
      = C (2 * (m : ℚ)) * (C (n : ℚ) * (1 - X)
        * (derivative (F ν m) * F (-ν) m - F ν m * derivative (F (-ν) m))
        + F ν m * F (-ν) m) := by
  have hA := ode ν m
  have hB := ode (-ν) m
  have hcn : C (n : ℚ) * C ν = 1 := by rw [← C_mul, hν, C_1]
  have h2 : (C (2 : ℚ) : ℚ[X]) = 2 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, C_add, C_1]; norm_num
  simp only [derivative_mul, derivative_C, derivative_X,
    derivative_one, map_add, map_sub, map_mul, map_neg, map_one, h2] at hA hB ⊢
  generalize derivative (derivative (F ν m)) = A2 at *
  generalize derivative (derivative (F (-ν) m)) = B2 at *
  generalize derivative (F ν m) = A1 at *
  generalize derivative (F (-ν) m) = B1 at *
  generalize F ν m = A at *
  generalize F (-ν) m = B at *
  generalize C (n : ℚ) = cn at *
  generalize C ν = cv at *
  generalize C (m : ℚ) = cm at *
  linear_combination cn * B * hA - cn * A * hB
    + (-(X * (A1 * B + A * B1) - 2 * cm * A * B)) * hcn

/-- A solution of the Euler equation `X W' = 2m W` is divisible by `X^(2m)`. -/
lemma PD_dvd_of_euler (W : ℚ[X]) (m : ℕ)
    (h : X * derivative W = C (2 * (m : ℚ)) * W) : (X : ℚ[X]) ^ (2 * m) ∣ W := by
  rw [X_pow_dvd_iff]
  intro k hk
  have hc := congrArg (fun p : ℚ[X] => p.coeff k) h
  simp only [coeff_C_mul] at hc
  cases k with
  | zero =>
    rw [coeff_X_mul_zero] at hc
    have hm : (0 : ℚ) < 2 * (m : ℚ) := by exact_mod_cast hk
    rcases mul_eq_zero.1 hc.symm with h0 | h0
    · exact absurd h0 hm.ne'
    · exact h0
  | succ k =>
    rw [coeff_X_mul, coeff_derivative] at hc
    have hlt : ((k : ℚ) + 1) < 2 * (m : ℚ) := by exact_mod_cast hk
    have hz : W.coeff (k + 1) * (((k : ℚ) + 1) - 2 * (m : ℚ)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.1 hz with h0 | h0
    · exact h0
    · exfalso; linarith

/-- The first-order equation satisfied by `Φ = A^n - (1 - X) B^n`. -/
lemma PD_phi (A B : ℚ[X]) (n' : ℕ) :
    (1 - X) * B * derivative (A ^ (n' + 1) - (1 - X) * B ^ (n' + 1))
      - (C ((n' : ℚ) + 1) * (1 - X) * derivative B - B)
        * (A ^ (n' + 1) - (1 - X) * B ^ (n' + 1))
      = A ^ n' * (C ((n' : ℚ) + 1) * (1 - X) * (derivative A * B - A * derivative B)
        + A * B) := by
  simp only [derivative_sub, derivative_mul, derivative_pow_succ, derivative_one, derivative_X]
  ring

/-- If `(1 - X) B Φ' - Q Φ` is divisible by `X^N`, `B(0) ≠ 0` and `Φ(0) = 0`, then `Φ` is
divisible by `X^(N+1)`. -/
lemma PD_step (B Φ Q R : ℚ[X]) (N : ℕ) (hB : B.coeff 0 ≠ 0) (h0 : Φ.coeff 0 = 0)
    (hid : (1 - X) * B * derivative Φ - Q * Φ = X ^ N * R) : (X : ℚ[X]) ^ (N + 1) ∣ Φ := by
  have key : ∀ j : ℕ, j ≤ N + 1 → (X : ℚ[X]) ^ j ∣ Φ := by
    intro j
    induction j with
    | zero => intro _; exact one_dvd _
    | succ j ih =>
      intro hj
      obtain ⟨G, hG⟩ := ih (by omega)
      cases j with
      | zero => simpa using X_dvd_iff.2 h0
      | succ i =>
        obtain ⟨d, rfl⟩ : ∃ d, N = i + 1 + d := Nat.exists_eq_add_of_le (by omega)
        have hder : derivative Φ
            = C ((i : ℚ) + 1) * X ^ i * G + X ^ (i + 1) * derivative G := by
          rw [hG, derivative_mul, derivative_X_pow]
          simp
        rw [hder, hG] at hid
        have hfac : (X : ℚ[X]) ^ i * ((1 - X) * B * (C ((i : ℚ) + 1) * G)
            - X * (X ^ d * R + Q * G - (1 - X) * B * derivative G)) = 0 := by
          linear_combination hid
        have hG0 : (1 - X) * B * (C ((i : ℚ) + 1) * G)
            - X * (X ^ d * R + Q * G - (1 - X) * B * derivative G) = 0 := by
          rcases mul_eq_zero.1 hfac with h | h
          · exact absurd h (pow_ne_zero _ X_ne_zero)
          · exact h
        have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hG0
        simp only [coeff_sub, mul_coeff_zero, coeff_X_zero, coeff_one_zero, coeff_C_zero,
          zero_mul, sub_zero, coeff_zero, one_mul] at hc
        have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
        have hGc : G.coeff 0 = 0 := by
          rcases mul_eq_zero.1 hc with h | h
          · exact absurd h hB
          · rcases mul_eq_zero.1 h with h' | h'
            · exact absurd h' hi
            · exact h'
        obtain ⟨G', hG'⟩ := X_dvd_iff.2 hGc
        exact ⟨G', by rw [hG, hG']; ring⟩
  exact key (N + 1) le_rfl

lemma pade (n m : ℕ) (hn : 0 < n) :
    (X : ℚ[X]) ^ (2 * m + 1) ∣
      F (1 / (n : ℚ)) m ^ n - (1 - X) * F (-(1 / (n : ℚ))) m ^ n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hν : ((n' + 1 : ℕ) : ℚ) * (1 / ((n' + 1 : ℕ) : ℚ)) = 1 := by
    have : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  obtain ⟨W0, hW0⟩ := PD_dvd_of_euler _ m (PD_wronskian (n' + 1) _ hν m)
  have hch : (((2 * m).choose m : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
  refine PD_step (F (-(1 / ((n' + 1 : ℕ) : ℚ))) m) _
    (C ((n' : ℚ) + 1) * (1 - X) * derivative (F (-(1 / ((n' + 1 : ℕ) : ℚ))) m)
      - F (-(1 / ((n' + 1 : ℕ) : ℚ))) m)
    (F (1 / ((n' + 1 : ℕ) : ℚ)) m ^ n' * W0) (2 * m) ?_ ?_ ?_
  · rw [PD_coeff_zero]; exact hch
  · have e : ∀ ν : ℚ, eval 0 (F ν m) = (((2 * m).choose m : ℕ) : ℚ) := fun ν => by
      rw [← coeff_zero_eq_eval_zero, PD_coeff_zero]
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_pow, eval_pow, e, e]
    simp
  · rw [PD_phi]
    have hcast : (C ((n' : ℚ) + 1) : ℚ[X]) = C (((n' + 1 : ℕ) : ℚ)) := by
      congr 1; push_cast; ring
    rw [hcast, hW0]
    ring

end PD

-- det
section DT

lemma DT_coeff (ν : ℚ) (m k : ℕ) (hk : k ≤ m) : (F ν m).coeff k = cf ν m k := by
  unfold F
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

lemma DT_natDegree (ν : ℚ) (m : ℕ) : (F ν m).natDegree ≤ m := by
  unfold F
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact le_trans (natDegree_C_mul_X_pow_le _ _)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

lemma DT_coeff_zero (ν : ℚ) (m : ℕ) :
    (F ν m).coeff 0 = (((2 * m).choose m : ℕ) : ℚ) := by
  rw [DT_coeff ν m 0 (Nat.zero_le _)]
  simp [cf]

lemma DT_top_succ (ν : ℚ) (m : ℕ) :
    cf ν (m + 1) (m + 1) = -(((m : ℚ) + 1 + ν) / ((m : ℚ) + 1)) * cf ν m m := by
  unfold cf
  have h1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have h2 : 2 * m - m = m := by omega
  rw [h1, h2, Nat.choose_self, Nat.choose_self, Finset.prod_range_succ', Nat.factorial_succ]
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hprod : ∏ j ∈ Finset.range m, (((m + 1 : ℕ) : ℚ) + ν - ((j + 1 : ℕ) : ℚ))
      = ∏ j ∈ Finset.range m, ((m : ℚ) + ν - (j : ℚ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hprod]
  push_cast
  field_simp
  ring

lemma DT_top_ne (ν : ℚ) (hν : |ν| < 1) (m : ℕ) : cf ν m m ≠ 0 := by
  unfold cf
  have h2 : 2 * m - m = m := by omega
  rw [h2, Nat.choose_self]
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hp : ∏ j ∈ Finset.range m, ((m : ℚ) + ν - (j : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj' : j + 1 ≤ m := Finset.mem_range.mp hj
    have hj'' : (j : ℚ) + 1 ≤ m := by exact_mod_cast hj'
    have := (abs_lt.mp hν).1
    linarith
  simp only [Nat.cast_one, mul_one]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp) hf

lemma DT_dvd (n m : ℕ) (hn : 2 ≤ n) :
    (X : ℚ[X]) ^ (2 * m + 1) ∣
      F (1 / (n : ℚ)) m * F (-(1 / (n : ℚ))) (m + 1)
        - F (1 / (n : ℚ)) (m + 1) * F (-(1 / (n : ℚ))) m := by
  set A := F (1 / (n : ℚ)) m
  set B := F (-(1 / (n : ℚ))) m
  set A' := F (1 / (n : ℚ)) (m + 1)
  set B' := F (-(1 / (n : ℚ))) (m + 1)
  have hn0 : 0 < n := by omega
  have h1 : (X : ℚ[X]) ^ (2 * m + 1) ∣ A ^ n - (1 - X) * B ^ n := pade n m hn0
  have h2 : (X : ℚ[X]) ^ (2 * m + 1) ∣ A' ^ n - (1 - X) * B' ^ n :=
    dvd_trans (pow_dvd_pow X (by omega)) (pade n (m + 1) hn0)
  set U := A * B'
  set V := A' * B
  have h3 : (X : ℚ[X]) ^ (2 * m + 1) ∣ U ^ n - V ^ n := by
    have e : U ^ n - V ^ n
        = B' ^ n * (A ^ n - (1 - X) * B ^ n) - B ^ n * (A' ^ n - (1 - X) * B' ^ n) := by
      simp only [U, V]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  rw [← geom_sum₂_mul] at h3
  refine (prime_X.pow_dvd_of_dvd_mul_left (2 * m + 1) ?_ h3)
  rw [X_dvd_iff]
  have hU : U.coeff 0 = (((2 * m).choose m : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) := by
    simp only [U, mul_coeff_zero, A, B', DT_coeff_zero]
  have hV : V.coeff 0 = (((2 * m).choose m : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) := by
    simp only [V, mul_coeff_zero, A', B, DT_coeff_zero]; ring
  set c := (((2 * m).choose m : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ)
  have hc : c ≠ 0 := by
    simp only [c]
    apply mul_ne_zero <;> exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hcoeff : (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)).coeff 0
      = ∑ i ∈ Finset.range n, c ^ i * c ^ (n - 1 - i) := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_coeff_zero, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow, eval_pow,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hU, hV]
  rw [hcoeff, geom_sum₂_self]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  exact mul_ne_zero hn' (pow_ne_zero _ hc)

lemma det (n m : ℕ) (hn : 2 ≤ n) :
    ∃ d : ℚ, d ≠ 0 ∧
      F (1 / (n : ℚ)) m * F (-(1 / (n : ℚ))) (m + 1)
        - F (1 / (n : ℚ)) (m + 1) * F (-(1 / (n : ℚ))) m = C d * X ^ (2 * m + 1) := by
  set ν : ℚ := 1 / (n : ℚ) with hνdef
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hνpos : 0 < ν := by rw [hνdef]; positivity
  have hνlt : ν < 1 := by
    rw [hνdef, div_lt_one (by linarith)]; linarith
  have habs1 : |ν| < 1 := by rw [abs_lt]; constructor <;> linarith
  have habs2 : |-ν| < 1 := by rw [abs_neg]; exact habs1
  set D := F ν m * F (-ν) (m + 1) - F ν (m + 1) * F (-ν) m with hD
  have hdvd : (X : ℚ[X]) ^ (2 * m + 1) ∣ D := DT_dvd n m hn
  have hdeg : D.natDegree ≤ 2 * m + 1 := by
    have e1 : 2 * m + 1 = m + (m + 1) := by ring
    have e2 : 2 * m + 1 = (m + 1) + m := by ring
    have k1 : (F ν m * F (-ν) (m + 1)).natDegree ≤ 2 * m + 1 := by
      rw [e1]; exact natDegree_mul_le_of_le (DT_natDegree _ _) (DT_natDegree _ _)
    have k2 : (F ν (m + 1) * F (-ν) m).natDegree ≤ 2 * m + 1 := by
      rw [e2]; exact natDegree_mul_le_of_le (DT_natDegree _ _) (DT_natDegree _ _)
    exact (natDegree_sub_le_of_le k1 k2).trans (max_self _).le
  have htop : D.coeff (2 * m + 1)
      = cf ν m m * cf (-ν) (m + 1) (m + 1) - cf ν (m + 1) (m + 1) * cf (-ν) m m := by
    have e1 : 2 * m + 1 = m + (m + 1) := by ring
    rw [hD, coeff_sub]
    congr 1
    · rw [e1, coeff_mul_add_eq_of_natDegree_le (DT_natDegree _ _) (DT_natDegree _ _),
        DT_coeff _ _ _ le_rfl, DT_coeff _ _ _ le_rfl]
    · rw [show 2 * m + 1 = (m + 1) + m by ring,
        coeff_mul_add_eq_of_natDegree_le (DT_natDegree _ _) (DT_natDegree _ _),
        DT_coeff _ _ _ le_rfl, DT_coeff _ _ _ le_rfl]
  refine ⟨D.coeff (2 * m + 1), ?_, ?_⟩
  · rw [htop, DT_top_succ ν m, DT_top_succ (-ν) m]
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    have ha := DT_top_ne ν habs1 m
    have hb := DT_top_ne (-ν) habs2 m
    have e : cf ν m m * (-(((m : ℚ) + 1 + -ν) / ((m : ℚ) + 1)) * cf (-ν) m m)
        - -(((m : ℚ) + 1 + ν) / ((m : ℚ) + 1)) * cf ν m m * cf (-ν) m m
        = (2 * ν / ((m : ℚ) + 1)) * (cf ν m m * cf (-ν) m m) := by
      field_simp; ring
    rw [e]
    exact mul_ne_zero (div_ne_zero (by positivity) hm) (mul_ne_zero ha hb)
  · ext k
    rw [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [hk]
    · rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
      · exact (X_pow_dvd_iff.mp hdvd) k hlt
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)

end DT

-- size
section SZ

lemma SZ_abs_cf_le (ν : ℚ) (hν : |ν| ≤ 1) (m k : ℕ) (hk : k ≤ m) :
    |cf ν m k| ≤ ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m := by
  have hprod : ∏ j ∈ Finset.range k, |(m : ℚ) + ν - (j : ℚ)|
      ≤ (((m + 1).descFactorial k : ℕ) : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro j hj
    have hjm : j + 1 ≤ m := by
      have := Finset.mem_range.mp hj
      omega
    rw [Nat.cast_sub (by omega)]
    have h1 : (j : ℚ) + 1 ≤ m := by exact_mod_cast hjm
    have h2 := abs_le.mp hν
    rw [abs_of_nonneg (by linarith)]
    push_cast
    linarith
  have hdf : (((m + 1).descFactorial k : ℕ) : ℚ)
      = (k.factorial : ℚ) * ((m + 1).choose k : ℚ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hch : (((2 * m - k).choose m : ℕ) : ℚ) ≤ 4 ^ m := by
    have : (2 * m - k).choose m ≤ 4 ^ m :=
      (Nat.choose_le_choose m (Nat.sub_le _ _)).trans
        ((Nat.choose_le_centralBinom m m).trans (Nat.centralBinom_le_four_pow m))
    exact_mod_cast this
  have hkf : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold cf
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Finset.abs_prod, Nat.abs_cast, Nat.abs_cast]
  calc (∏ j ∈ Finset.range k, |(m : ℚ) + ν - (j : ℚ)|) / (k.factorial : ℚ)
        * (((2 * m - k).choose m : ℕ) : ℚ)
      ≤ ((k.factorial : ℚ) * ((m + 1).choose k : ℚ)) / (k.factorial : ℚ) * 4 ^ m := by
        rw [← hdf]
        gcongr
    _ = ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m := by
        field_simp

lemma size (ν : ℚ) (hν : |ν| ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), |cf ν m k| ≤ (16 : ℚ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cf]
  calc ∑ k ∈ Finset.range (m + 1), |cf ν m k|
      ≤ ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m :=
        Finset.sum_le_sum (fun k hk =>
          SZ_abs_cf_le ν hν m k (by have := Finset.mem_range.mp hk; omega))
    _ ≤ ∑ k ∈ Finset.range (m + 1 + 1), ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => by positivity)
    _ = (2 : ℚ) ^ (m + 1) * (4 : ℚ) ^ m := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose (m + 1)
    _ ≤ (16 : ℚ) ^ m := by
        have h2 : (2 : ℚ) ≤ 2 ^ m := by
          calc (2 : ℚ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
        have h16 : (16 : ℚ) ^ m = 2 ^ m * (2 ^ m * 4 ^ m) := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [h16, pow_succ]
        have : (0 : ℚ) ≤ 2 ^ m * 4 ^ m := by positivity
        nlinarith

end SZ

-- gb
section GB

/-- A product of `k` consecutive integers is divisible by `k!`. -/
lemma GB_fact_dvd_prod (t : ℤ) (k : ℕ) :
    ((k.factorial : ℕ) : ℤ) ∣ ∏ j ∈ Finset.range k, (t - (j : ℤ)) := by
  rw [← descPochhammer_eval_eq_prod_range, eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  exact Dvd.intro _ rfl

lemma gb (n : ℕ) (hn : n.Prime) (a : ℤ) (k : ℕ) :
    ((k.factorial : ℕ) : ℤ) ∣ (n : ℤ) ^ k * ∏ j ∈ Finset.range k, (a - (j : ℤ) * (n : ℤ)) := by
  obtain ⟨s, r, hnr, hk⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero k) n hn.one_lt.ne'
  have hs : s ≤ k := by
    have : Fact n.Prime := ⟨hn⟩
    have h1 : n ^ s ∣ k.factorial := hk ▸ Dvd.intro r rfl
    exact ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp h1).trans
      (padicValNat_factorial_le (p := n) k)
  have hcop : Nat.Coprime n r := (Nat.Prime.coprime_iff_not_dvd hn).mpr hnr
  have hrk : (r : ℤ) ∣ ((k.factorial : ℕ) : ℤ) := by
    rw [hk]; exact Int.natCast_dvd_natCast.mpr (Dvd.intro_left _ rfl)
  have hr : (r : ℤ) ∣ ∏ j ∈ Finset.range k, (a - (j : ℤ) * (n : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective
      ((((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod r)ˣ) : ZMod r) * (a : ZMod r))
    have ha : (a : ZMod r) = (n : ZMod r) * (t : ZMod r) := by
      rw [ht, ← mul_assoc, ← ZMod.coe_unitOfCoprime n hcop, Units.mul_inv, one_mul]
    have h0 : ((∏ j ∈ Finset.range k, (t - (j : ℤ)) : ℤ) : ZMod r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hrk.trans (GB_fact_dvd_prod t k))
    push_cast at h0 ⊢
    rw [ha]
    have : ∀ j ∈ Finset.range k, (n : ZMod r) * (t : ZMod r) - (j : ZMod r) * (n : ZMod r)
        = (n : ZMod r) * ((t : ZMod r) - (j : ZMod r)) := fun j _ => by ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, h0, mul_zero]
  have hcopz : IsCoprime ((n : ℤ) ^ s) (r : ℤ) := by
    have := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left s hcop)
    simpa using this
  rw [hk]
  push_cast
  exact hcopz.mul_dvd (dvd_mul_of_dvd_left (pow_dvd_pow _ hs) _) (dvd_mul_of_dvd_right hr _)

end GB

-- pkg
section PK

/-- `n^(2m) * cf ν m k` is an integer when `n ν` is an integer, `n` prime, `k ≤ m`. -/
lemma PK_int (n : ℕ) (hn : n.Prime) (ν : ℚ) (s : ℤ) (hs : (n : ℚ) * ν = s) (m k : ℕ)
    (hk : k ≤ m) : ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf ν m k := by
  obtain ⟨t, ht⟩ := gb n hn ((m : ℤ) * n + s) k
  refine ⟨(-1) ^ k * (n : ℤ) ^ (2 * m - 2 * k) * t * (((2 * m - k).choose m : ℕ) : ℤ), ?_⟩
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have ht' : (n : ℚ) ^ k * ∏ j ∈ Finset.range k, (((m : ℚ) * n + s) - (j : ℚ) * n)
      = (k.factorial : ℚ) * t := by
    have := congrArg (fun z : ℤ => (z : ℚ)) ht
    push_cast at this
    exact this
  have hprod : ∏ j ∈ Finset.range k, (((m : ℚ) * n + s) - (j : ℚ) * n)
      = (n : ℚ) ^ k * ∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ)) := by
    rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hs]; ring
  have htq : (t : ℚ) = (n : ℚ) ^ k * (n : ℚ) ^ k
      * (∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ))) / (k.factorial : ℚ) := by
    rw [eq_div_iff hf, mul_assoc, ← hprod, ht']; ring
  have hpow : (n : ℚ) ^ (2 * m) = (n : ℚ) ^ (2 * m - 2 * k) * (n : ℚ) ^ k * (n : ℚ) ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [cf, hpow]
  push_cast
  rw [htq]
  ring

/-- The integer polynomial `∑_{k ≤ m} n^(2m) cf ν m k X^k` (via `Int.floor`). -/
noncomputable def PK_poly (n : ℕ) (ν : ℚ) (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (m + 1), C ⌊(n : ℚ) ^ (2 * m) * cf ν m k⌋ * X ^ k

lemma PK_coeff (n : ℕ) (ν : ℚ) (m k : ℕ) :
    (PK_poly n ν m).coeff k = if k ∈ Finset.range (m + 1) then ⌊(n : ℚ) ^ (2 * m) * cf ν m k⌋
      else 0 := by
  simp only [PK_poly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

lemma PK_deg (n : ℕ) (ν : ℚ) (m : ℕ) : (PK_poly n ν m).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun _k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

lemma PK_map (n : ℕ) (ν : ℚ) (m : ℕ)
    (hint : ∀ k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf ν m k) :
    (PK_poly n ν m).map (Int.castRingHom ℚ) = C ((n : ℚ) ^ (2 * m)) * F ν m := by
  simp only [PK_poly, F, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
    map_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨z, hz⟩ := hint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [← mul_assoc, ← C_mul, ← hz, Int.floor_intCast, eq_intCast]

lemma PK_dvd (p : ℤ[X]) (M : ℕ) (h : (X : ℚ[X]) ^ M ∣ p.map (Int.castRingHom ℚ)) :
    (X : ℤ[X]) ^ M ∣ p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  have := h d hd
  rw [coeff_map, eq_intCast] at this
  exact_mod_cast this

lemma PK_coeff_zero (n : ℕ) (ν : ℚ) (m : ℕ) :
    (PK_poly n ν m).coeff 0 = ((n ^ (2 * m) * (2 * m).choose m : ℕ) : ℤ) := by
  rw [PK_coeff, if_pos (Finset.mem_range.mpr (Nat.succ_pos m))]
  have : (n : ℚ) ^ (2 * m) * cf ν m 0 = (((n ^ (2 * m) * (2 * m).choose m : ℕ) : ℤ) : ℚ) := by
    simp [cf]
  rw [this, Int.floor_intCast]

lemma PK_size (n : ℕ) (ν : ℚ) (hν : |ν| ≤ 1) (m : ℕ)
    (hint : ∀ k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf ν m k) :
    ∑ k ∈ Finset.range (m + 1), |(PK_poly n ν m).coeff k| ≤ ((16 * n ^ 2 : ℕ) : ℤ) ^ m := by
  have hsum : ((∑ k ∈ Finset.range (m + 1), |(PK_poly n ν m).coeff k| : ℤ) : ℚ)
      = (n : ℚ) ^ (2 * m) * ∑ k ∈ Finset.range (m + 1), |cf ν m k| := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [PK_coeff, if_pos hk]
    obtain ⟨z, hz⟩ := hint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [← hz, Int.floor_intCast, hz, abs_mul, abs_of_nonneg (by positivity)]
  suffices h : ((∑ k ∈ Finset.range (m + 1), |(PK_poly n ν m).coeff k| : ℤ) : ℚ)
      ≤ (((16 * n ^ 2 : ℕ) : ℤ) ^ m : ℤ) by exact_mod_cast h
  rw [hsum]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm ((16 : ℚ) ^ m), mul_comm 2 m]
  exact mul_le_mul_of_nonneg_left (size ν hν m) (by positivity)

lemma pkg (n : ℕ) (hn : n.Prime) : ∃ (K : ℕ) (P Q : ℕ → ℤ[X]), PadeSys n K P Q := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne_zero
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn.one_lt.le
  have hsP : (n : ℚ) * (1 / (n : ℚ)) = ((1 : ℤ) : ℚ) := by field_simp; simp
  have hsQ : (n : ℚ) * (-(1 / (n : ℚ))) = ((-1 : ℤ) : ℚ) := by field_simp; simp
  have hνP : |1 / (n : ℚ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by positivity)).mpr hn1
  have hνQ : |-(1 / (n : ℚ))| ≤ 1 := by rw [abs_neg]; exact hνP
  have intP : ∀ m k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf (1 / (n : ℚ)) m k :=
    fun m k hk => PK_int n hn _ _ hsP m k hk
  have intQ : ∀ m k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf (-(1 / (n : ℚ))) m k :=
    fun m k hk => PK_int n hn _ _ hsQ m k hk
  have mapP := fun m => PK_map n _ m (intP m)
  have mapQ := fun m => PK_map n _ m (intQ m)
  refine ⟨16 * n ^ 2, PK_poly n (1 / (n : ℚ)), PK_poly n (-(1 / (n : ℚ))), ?_⟩
  refine
    { one_le := ?_
      degP := fun m => PK_deg n _ m
      degQ := fun m => PK_deg n _ m
      coeff_zero_eq := fun m => by rw [PK_coeff_zero, PK_coeff_zero]
      coeff_zero_ne := fun m => ?_
      pade := fun m => ?_
      det := fun m => ?_
      sizeP := fun m => PK_size n _ hνP m (intP m)
      sizeQ := fun m => PK_size n _ hνQ m (intQ m) }
  · have := hn.one_lt
    nlinarith
  · rw [PK_coeff_zero]
    exact_mod_cast mul_ne_zero (pow_ne_zero _ hn.ne_zero) (Nat.choose_pos (by omega)).ne'
  · apply PK_dvd
    have e : ((PK_poly n (1 / (n : ℚ)) m) ^ n - (1 - X) * (PK_poly n (-(1 / (n : ℚ))) m) ^ n).map
        (Int.castRingHom ℚ) = C ((n : ℚ) ^ (2 * m)) ^ n *
          (F (1 / (n : ℚ)) m ^ n - (1 - X) * F (-(1 / (n : ℚ))) m ^ n) := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
        map_X, mapP, mapQ]
      ring
    rw [e]
    exact Dvd.dvd.mul_left (pade n m hn.pos) _
  · obtain ⟨d, hd, hdq⟩ := det n m hn.two_le
    set a : ℚ := (n : ℚ) ^ (2 * m)
    set b : ℚ := (n : ℚ) ^ (2 * (m + 1))
    have hD : (PK_poly n (1 / (n : ℚ)) m * PK_poly n (-(1 / (n : ℚ))) (m + 1)
        - PK_poly n (1 / (n : ℚ)) (m + 1) * PK_poly n (-(1 / (n : ℚ))) m).map
          (Int.castRingHom ℚ) = C (a * b * d) * X ^ (2 * m + 1) := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, mapP, mapQ]
      rw [C_mul, C_mul]
      linear_combination (C a * C b) * hdq
    have hab : a * b * d ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn0) (pow_ne_zero _ hn0)) hd
    set D := PK_poly n (1 / (n : ℚ)) m * PK_poly n (-(1 / (n : ℚ))) (m + 1)
        - PK_poly n (1 / (n : ℚ)) (m + 1) * PK_poly n (-(1 / (n : ℚ))) m with hDdef
    have hc : ((D.coeff (2 * m + 1) : ℤ) : ℚ) = a * b * d := by
      have := congrArg (fun p : ℚ[X] => p.coeff (2 * m + 1)) hD
      simp only [coeff_map, eq_intCast, coeff_C_mul_X_pow] at this
      exact this
    refine ⟨D.coeff (2 * m + 1), ?_, ?_⟩
    · intro h0
      rw [h0, Int.cast_zero] at hc
      exact hab hc.symm
    · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [hD, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eq_intCast, hc]

end PK

open Filter Asymptotics Metric Set
open scoped Topology NumberField

private noncomputable def evaluate (P : ℤ[X]) (z : ℂ) : ℂ :=
  P.eval₂ (Int.castRingHom ℂ) z

private lemma norm_evaluate_le {P : ℤ[X]} {m : ℕ} (hm : P.natDegree ≤ m)
    {K : ℝ} (hK : (↑(∑ k ∈ Finset.range (m + 1), |P.coeff k|) : ℝ) ≤ K) (z : ℂ) :
    ‖evaluate P z‖ ≤ K * max 1 ‖z‖ ^ m := by
  rw [evaluate, eval₂_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), (Int.castRingHom ℂ) (P.coeff i) * z ^ i =
      ∑ i ∈ Finset.range (m + 1), (Int.castRingHom ℂ) (P.coeff i) * z ^ i := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i hi hin
    have := show ¬ i < P.natDegree + 1 from fun h => hin (Finset.mem_range.mpr h)
    simp [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), ‖(Int.castRingHom ℂ) (P.coeff i) * z ^ i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (|(P.coeff i : ℝ)|) * max 1 ‖z‖ ^ m := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      change ‖(P.coeff i : ℂ)‖ * ‖z‖ ^ i ≤ _
      rw [Complex.norm_intCast]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans ?_
      exact pow_le_pow_right₀ (le_max_left 1 _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      push_cast at hK ⊢
      gcongr

private noncomputable def nearRoot (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (1 - z) / (n : ℂ))

@[simp] private lemma nearRoot_zero (n : ℕ) : nearRoot n 0 = 1 := by simp [nearRoot]

private lemma one_sub_mem_slit {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    1 - z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.abs_re_le_norm z, le_abs_self z.re]

private lemma nearRoot_diff (n : ℕ) :
    DifferentiableOn ℂ (nearRoot n) (ball 0 (1 / 2)) := by
  intro z hz
  have hh := Complex.differentiableAt_log (one_sub_mem_slit (mem_ball_zero_iff.mp hz))
  have hsub : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
  exact (Complex.differentiable_exp.differentiableAt.comp z
    ((hh.comp z hsub).div_const _)).differentiableWithinAt

private lemma nearRoot_pow {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    nearRoot n z ^ n = 1 - z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [nearRoot, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn', Complex.exp_log]
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  norm_num [he] at hz

private lemma nearRoot_norm {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖nearRoot n z‖ ≤ 2 := by
  by_contra! h
  have hp : (2 : ℝ) ≤ (2 : ℝ) ^ n := le_self_pow₀ (by norm_num) hn.ne'
  have ht := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 2) hn.ne'
  rw [← norm_pow, nearRoot_pow hn hz] at ht
  have := norm_sub_le (1 : ℂ) z
  simp at this
  linarith

private lemma nearRoot_sub_one {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖nearRoot n z - 1‖ ≤ 6 * ‖z‖ := by
  have hmap : MapsTo (nearRoot n) (ball 0 (1 / 2)) (closedBall (nearRoot n 0) 3) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, nearRoot_zero]
    have := norm_sub_le (nearRoot n w) (1 : ℂ)
    simp only [norm_one] at this
    linarith [nearRoot_norm hn (mem_ball_zero_iff.mp hw)]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (nearRoot_diff n) hmap
    (mem_ball_zero_iff.mpr hz)
  norm_num [dist_eq_norm] at h
  exact h

private lemma pade_complex {n K : ℕ} {P Q : ℕ → ℤ[X]} (hn : 0 < n)
    (hs : PadeSys n K P Q) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖evaluate (P m) z - nearRoot n z * evaluate (Q m) z‖ ≤
      3 * (K : ℝ) ^ m * (2 * ‖z‖) ^ (2 * m + 1) := by
  let a := evaluate (P m)
  let b := evaluate (Q m)
  let b' : ℂ → ℂ := fun w => nearRoot n w * b w
  let f : ℂ → ℂ := fun w => a w - b' w
  have heval (R : ℤ[X]) : Differentiable ℂ (evaluate R) := by
    rw [show evaluate R = (R.map (Int.castRingHom ℂ)).eval by ext x; simp [evaluate, eval_map]]
    exact (R.map (Int.castRingHom ℂ)).differentiable
  have hd : DifferentiableOn ℂ f (ball 0 (1 / 2)) :=
    (heval _).differentiableOn.sub ((nearRoot_diff n).mul (heval _).differentiableOn)
  have heq : a 0 = b 0 := by
    change evaluate (P m) 0 = evaluate (Q m) 0
    simp only [evaluate, eval₂_at_zero, hs.coeff_zero_eq]
  have ha0 : a 0 ≠ 0 := by
    change evaluate (P m) 0 ≠ 0
    simpa [evaluate, eval₂_at_zero] using hs.coeff_zero_ne m
  have hb' : b' 0 = a 0 := by simp [b', heq]
  have hf0 : f 0 = 0 := by simp [f, hb']
  have hmap : MapsTo f (ball 0 (1 / 2)) (closedBall (f 0) (3 * (K : ℝ) ^ m)) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall, hf0, dist_zero_right]
    have hP := norm_evaluate_le (K := (K : ℝ) ^ m) (hs.degP m) (by exact_mod_cast hs.sizeP m) w
    have hQ := norm_evaluate_le (K := (K : ℝ) ^ m) (hs.degQ m) (by exact_mod_cast hs.sizeQ m) w
    rw [max_eq_left (by linarith)] at hP hQ
    simp only [one_pow, mul_one] at hP hQ
    have hB : ‖b' w‖ ≤ 2 * (K : ℝ) ^ m := by
      change ‖nearRoot n w * b w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (nearRoot_norm hn hw) hQ (norm_nonneg _) (by norm_num)
    calc
      ‖f w‖ ≤ ‖a w‖ + ‖b' w‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  obtain ⟨R, hR⟩ := hs.pade m
  let G : ℂ → ℂ := fun w => ∑ i ∈ Finset.range n, a w ^ i * b' w ^ (n - 1 - i)
  have hG0 : G 0 ≠ 0 := by
    have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
        a 0 ^ i * b' 0 ^ (n - 1 - i) = a 0 ^ (n - 1) := by
      rw [hb', ← pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    simp only [G, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ ha0)
  have hGc : ContinuousAt G 0 := by
    have hb'c : ContinuousAt b' 0 :=
      ((nearRoot_diff n).continuousOn.continuousAt (ball_mem_nhds _ (by norm_num))).mul
        ((heval _).continuous.continuousAt)
    change ContinuousAt (fun w => ∑ i ∈ Finset.range n, a w ^ i * b' w ^ (n - 1 - i)) 0
    generalize Finset.range n = s
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const (y := (0 : ℂ))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((((heval _).continuous.continuousAt).pow i).mul (hb'c.pow _)).add ih
  have hGc' : ContinuousAt (fun w => evaluate R w / G w) 0 :=
    (heval _).continuous.continuousAt.div hGc hG0
  have hsmall : f =o[𝓝 0] (fun w : ℂ => w ^ (2 * m)) := by
    refine ((isLittleO_pow_pow (by omega : 2 * m < 2 * m + 1)).mul_isBigO
      (hGc'.isBigO (F := ℂ))).congr' ?_ (Eventually.of_forall (fun _ => mul_one _))
    filter_upwards [hGc.eventually_ne hG0, ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)]
      with w hwG hw
    rw [← mul_div_assoc]
    symm
    apply (eq_div_iff hwG).mpr
    change (a w - b' w) * G w = _
    rw [mul_comm _ (G w)]
    change (∑ i ∈ Finset.range n, a w ^ i * b' w ^ (n - 1 - i)) * (a w - b' w) = _
    rw [geom_sum₂_mul]
    change a w ^ n - (nearRoot n w * b w) ^ n = _
    rw [mul_pow, nearRoot_pow hn (mem_ball_zero_iff.mp hw)]
    have hh := congrArg (fun S : ℤ[X] => evaluate S w) hR
    simpa [evaluate, a, b, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X] using hh
  have hsmall' : (fun w => f w - f 0) =o[𝓝 0] (fun w : ℂ => ‖w - 0‖ ^ (2 * m)) := by
    simpa only [hf0, sub_zero, ← norm_pow] using hsmall.norm_right
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmap hsmall'
    (mem_ball_zero_iff.mpr hz)
  rw [dist_eq_norm, hf0, sub_zero, dist_zero_right, div_eq_mul_inv] at h
  norm_num at h
  simpa only [f, a, b, b', mul_comm (‖z‖) 2] using h

private noncomputable def radius (z : ℂ) : ℝ := max 1 ‖z‖

private lemma radius_ge_one (z : ℂ) : 1 ≤ radius z := le_max_left _ _

private lemma radius_pos (z : ℂ) : 0 < radius z := zero_lt_one.trans_le (radius_ge_one z)

private noncomputable def scale (K C : ℝ) : ℝ := 12 * K * (2 * C) ^ 2

private lemma scale_bound {K C : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (m : ℕ) :
    12 * K ^ m * (2 * C) ^ (2 * (m + 1)) ≤ scale K C ^ (m + 1) := by
  rw [show (2 * C) ^ (2 * (m + 1)) = ((2 * C) ^ 2) ^ (m + 1) by rw [pow_mul]]
  unfold scale
  rw [mul_pow (12 * K), mul_pow (12 : ℝ)]
  have h12 : (12 : ℝ) ≤ (12 : ℝ) ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  have hKr : K ^ m ≤ K ^ (m + 1) := pow_le_pow_right₀ hK (Nat.le_succ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul h12 hKr (by positivity) (by positivity)) (by positivity)

private noncomputable def form (P Q : ℤ[X]) (m : ℕ) (c x u v : ℂ) : ℂ :=
  x ^ m * (evaluate P (c / x) * u - evaluate Q (c / x) * v)

private lemma form_bound {n K : ℕ} {P Q : ℕ → ℤ[X]} (hs : PadeSys n K P Q)
    {C : ℝ} (hC : 1 ≤ C) {c x u v : ℂ} (hc : ‖c‖ ≤ C) (hx : x ≠ 0)
    (m : ℕ) {U : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ U) :
    ‖form (P m) (Q m) m c x u v‖ ≤
      scale K C ^ (m + 1) * radius x ^ m * U := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hs.one_le
  have hKr : 0 ≤ (K : ℝ) ^ m := by positivity
  have hU := (norm_nonneg u).trans hu
  have hP := norm_evaluate_le (K := (K : ℝ) ^ m) (hs.degP m)
    (by exact_mod_cast hs.sizeP m) (c / x)
  have hQ := norm_evaluate_le (K := (K : ℝ) ^ m) (hs.degQ m)
    (by exact_mod_cast hs.sizeQ m) (c / x)
  have hr : ‖x‖ * max 1 ‖c / x‖ ≤ radius x * C := by
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_div, mul_max_of_nonneg _ _ (norm_nonneg _), mul_one,
      mul_div_cancel₀ _ (ne_of_gt hxp)]
    apply max_le
    · exact (le_max_right 1 _).trans (le_mul_of_one_le_right (radius_pos x).le hC)
    · exact hc.trans (le_mul_of_one_le_left (by positivity) (radius_ge_one x))
  have hrm : 0 ≤ radius x ^ m := pow_nonneg (radius_pos x).le _
  have hpow : C ^ m ≤ (2 * C) ^ (2 * (m + 1)) := by
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ C) (by linarith : C ≤ 2 * C) _).trans ?_
    apply pow_le_pow_right₀ (by linarith)
    omega
  calc
    ‖form (P m) (Q m) m c x u v‖
        ≤ ‖x‖ ^ m * (‖evaluate (P m) (c / x)‖ * ‖u‖ +
          ‖evaluate (Q m) (c / x)‖ * ‖v‖) := by
          simp only [form, norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [norm_mul] using
              norm_sub_le (evaluate (P m) (c / x) * u) (evaluate (Q m) (c / x) * v))
            (by positivity)
    _ ≤ 2 * (K : ℝ) ^ m * (‖x‖ * max 1 ‖c / x‖) ^ m * U := by
      rw [mul_pow]
      calc
        _ ≤ ‖x‖ ^ m * (((K : ℝ) ^ m * max 1 ‖c / x‖ ^ m) * U +
            ((K : ℝ) ^ m * max 1 ‖c / x‖ ^ m) * U) := by gcongr
        _ = _ := by ring
    _ ≤ (12 * (K : ℝ) ^ m * (2 * C) ^ (2 * (m + 1))) * radius x ^ m * U := by
      calc
        _ ≤ 2 * (K : ℝ) ^ m * (radius x * C) ^ m * U := by gcongr
        _ = (2 * (K : ℝ) ^ m * C ^ m) * radius x ^ m * U := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr; norm_num
    _ ≤ _ := by gcongr; exact scale_bound hK hC m

private lemma form_bound_good {n K : ℕ} {P Q : ℕ → ℤ[X]} (hs : PadeSys n K P Q)
    (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C) {c x y u v : ℂ} (hc : ‖c‖ ≤ C)
    (hx : 2 * C < ‖x‖) (hy : 2 * C < ‖y‖)
    (hp : u * nearRoot n (c / x) = v * nearRoot n (c / y))
    (m : ℕ) (hxy : ‖x‖ ^ (2 * m + 1) ≤ ‖y‖)
    {U : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ U) :
    ‖form (P m) (Q m) m c x u v‖ * radius x ^ (2 * m + 1) ≤
      scale K C ^ (m + 1) * radius x ^ m * U := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hs.one_le
  have hKn : 0 ≤ (K : ℝ) ^ m := by positivity
  have hU := (norm_nonneg u).trans hu
  have hxp : 0 < ‖x‖ := by linarith
  have hyp : 0 < ‖y‖ := by linarith
  have hzx : ‖c / x‖ < 1 / 2 := by rw [norm_div, div_lt_iff₀ hxp]; linarith
  have hzy : ‖c / y‖ < 1 / 2 := by rw [norm_div, div_lt_iff₀ hyp]; linarith
  have hrx : radius x = ‖x‖ := max_eq_right (by linarith)
  have hQ := norm_evaluate_le (K := (K : ℝ) ^ m) (hs.degQ m)
    (by exact_mod_cast hs.sizeQ m) (c / x)
  rw [max_eq_left (by linarith), one_pow, mul_one] at hQ
  let Pz := evaluate (P m) (c / x)
  let Qz := evaluate (Q m) (c / x)
  let f := nearRoot n (c / x)
  let g := nearRoot n (c / y)
  have he : Pz * u - Qz * v = (Pz - f * Qz) * u + Qz * (g - 1) * v := by
    change u * f = v * g at hp
    linear_combination Qz * hp
  have hpad := pade_complex hn hs m hzx
  have hroot := nearRoot_sub_one hn hzy
  have hb₁ : ‖Pz - f * Qz‖ * ‖u‖ * ‖x‖ ^ (2 * m + 1) ≤
      3 * (K : ℝ) ^ m * (2 * C) ^ (2 * m + 1) * U := by
    calc
      _ ≤ (3 * (K : ℝ) ^ m * (2 * ‖c / x‖) ^ (2 * m + 1)) * U *
          ‖x‖ ^ (2 * m + 1) := by gcongr
      _ = 3 * (K : ℝ) ^ m * (2 * ‖c‖) ^ (2 * m + 1) * U := by
        rw [norm_div, ← mul_div_assoc, div_pow]
        field_simp
      _ ≤ _ := by gcongr
  have hb₂ : ‖Qz‖ * ‖g - 1‖ * ‖v‖ * ‖x‖ ^ (2 * m + 1) ≤
      6 * (K : ℝ) ^ m * C * U := by
    calc
      _ ≤ (K : ℝ) ^ m * (6 * ‖c / y‖) * U * ‖y‖ := by gcongr
      _ = 6 * (K : ℝ) ^ m * ‖c‖ * U := by rw [norm_div]; field_simp
      _ ≤ _ := by gcongr
  have hbig : 1 ≤ 2 * C := by linarith
  have h₁ : (2 * C) ^ (2 * m + 1) ≤ (2 * C) ^ (2 * (m + 1)) :=
    pow_le_pow_right₀ hbig (by omega)
  have h₂ : C ≤ (2 * C) ^ (2 * (m + 1)) :=
    (by linarith : C ≤ 2 * C).trans (le_self_pow₀ hbig (by omega))
  have hsum : (3 * (K : ℝ) ^ m * (2 * C) ^ (2 * m + 1) * U +
      6 * (K : ℝ) ^ m * C * U) ≤ scale K C ^ (m + 1) * U := by
    calc
      _ ≤ 3 * (K : ℝ) ^ m * (2 * C) ^ (2 * (m + 1)) * U +
          6 * (K : ℝ) ^ m * (2 * C) ^ (2 * (m + 1)) * U := by gcongr
      _ ≤ (12 * (K : ℝ) ^ m * (2 * C) ^ (2 * (m + 1))) * U := by
        nlinarith [show 0 ≤ (K : ℝ) ^ m * (2 * C) ^ (2 * (m + 1)) * U by positivity]
      _ ≤ _ := by gcongr; exact scale_bound hK hC m
  rw [form, norm_mul, norm_pow, hrx]
  change ‖x‖ ^ m * ‖Pz * u - Qz * v‖ * ‖x‖ ^ (2 * m + 1) ≤ _
  rw [he]
  calc
    _ ≤ ‖x‖ ^ m * (‖Pz - f * Qz‖ * ‖u‖ + ‖Qz‖ * ‖g - 1‖ * ‖v‖) *
        ‖x‖ ^ (2 * m + 1) := by
        gcongr
        simpa only [norm_mul] using norm_add_le ((Pz - f * Qz) * u) (Qz * (g - 1) * v)
    _ = ‖x‖ ^ m * (‖Pz - f * Qz‖ * ‖u‖ * ‖x‖ ^ (2 * m + 1) +
        ‖Qz‖ * ‖g - 1‖ * ‖v‖ * ‖x‖ ^ (2 * m + 1)) := by ring
    _ ≤ _ := by
      rw [mul_comm (scale K C ^ (m + 1)), mul_assoc (‖x‖ ^ m)]
      exact mul_le_mul_of_nonneg_left ((add_le_add hb₁ hb₂).trans hsum)
        (pow_nonneg (norm_nonneg x) m)

open NumberField

section NumberField

variable {F : Type} [Field F]

private noncomputable def atEmbedding (e : F →+* ℂ) : 𝓞 F →+* ℂ :=
  e.comp (algebraMap (𝓞 F) F)

private noncomputable def atUnit (e : F →+* ℂ) : (𝓞 F)ˣ →* ℂ :=
  (atEmbedding e).toMonoidHom.comp (Units.coeHom (𝓞 F))

private lemma atUnit_eq (e : F →+* ℂ) (u : (𝓞 F)ˣ) :
    atUnit e u = atEmbedding e (u : 𝓞 F) := rfl

private lemma atUnit_ne (e : F →+* ℂ) (u : (𝓞 F)ˣ) : atUnit e u ≠ 0 :=
  (u.isUnit.map (atEmbedding e)).ne_zero

private lemma atUnit_inv (e : F →+* ℂ) (u : (𝓞 F)ˣ) :
    atUnit e u⁻¹ = (atUnit e u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, inv_mul_cancel, map_one]

private noncomputable def logSize (e : F →+* ℂ) (x : (𝓞 F)ˣ) :=
  Real.log (radius (atUnit e x))

private lemma logSize_nonneg (e : F →+* ℂ) (x : (𝓞 F)ˣ) :
    0 ≤ logSize e x := Real.log_nonneg (radius_ge_one _)

section Heights

variable [NumberField F]

private noncomputable def logHeight (x : (𝓞 F)ˣ) : ℝ :=
  ∑ e : F →+* ℂ, logSize e x

private lemma logSize_le_height (e : F →+* ℂ) (x : (𝓞 F)ˣ) :
    logSize e x ≤ logHeight x :=
  Finset.single_le_sum (fun f _ => logSize_nonneg f x) (Finset.mem_univ e)

private lemma height_slice_finite (B : ℝ) : {x : (𝓞 F)ˣ | logHeight x ≤ B}.Finite := by
  let f : (𝓞 F)ˣ → F := fun x => ((x : 𝓞 F) : F)
  apply Set.Finite.of_finite_image _ (RingOfIntegers.coe_injective.comp Units.val_injective).injOn
  apply (NumberField.Embeddings.finite_of_norm_le F ℂ (Real.exp B)).subset
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨RingOfIntegers.isIntegral_coe _, fun e => ?_⟩
  change ‖atUnit e x‖ ≤ _
  refine (le_max_right 1 _).trans ?_
  change radius (atUnit e x) ≤ _
  rw [← Real.exp_log (radius_pos (atUnit e x))]
  exact Real.exp_le_exp.mpr ((logSize_le_height e x).trans hx)

private lemma norm_log_nonneg {z : 𝓞 F} (hz : z ≠ 0) :
    0 ≤ ∑ e : F →+* ℂ, Real.log ‖atEmbedding e z‖ := by
  have hn : (Algebra.norm ℤ z : ℤ) ≠ 0 := Algebra.norm_eq_zero_iff.not.mpr hz
  have he (e : F →+* ℂ) : ‖atEmbedding e z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (fun h => hz ((e.injective.comp RingOfIntegers.coe_injective) (h.trans (map_zero _).symm)))
  have hp : ∏ e : F →+* ℂ, ‖atEmbedding e z‖ = ‖(Algebra.norm ℤ z : ℂ)‖ := by
    have hh := congrArg (fun q : ℂ => ‖q‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ (z : F))
    rw [norm_prod, ← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast] at hh
    rw [hh]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ (fun _ => rfl)
  rw [← Real.log_prod (fun e _ => he e), hp, Complex.norm_intCast]
  exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs hn)

end Heights

private noncomputable def integerForm (P Q : ℤ[X]) (m : ℕ) (c : 𝓞 F)
    (x u v : (𝓞 F)ˣ) : 𝓞 F :=
  (x : 𝓞 F) ^ m *
    (P.eval₂ (Int.castRingHom _) (c * (↑x⁻¹ : 𝓞 F)) * (u : 𝓞 F) -
     Q.eval₂ (Int.castRingHom _) (c * (↑x⁻¹ : 𝓞 F)) * (v : 𝓞 F))

private lemma embedding_integerForm (P Q : ℤ[X]) (m : ℕ) (c : 𝓞 F)
    (x u v : (𝓞 F)ˣ) (e : F →+* ℂ) :
    atEmbedding e (integerForm P Q m c x u v) =
      form P Q m (atEmbedding e c) (atUnit e x) (atUnit e u) (atUnit e v) := by
  have hcomp : (atEmbedding e).comp (Int.castRingHom (𝓞 F)) = Int.castRingHom ℂ := by ext; simp
  simp only [integerForm, map_mul, map_pow, map_sub, hom_eval₂, hcomp, ← atUnit_eq,
    atUnit_inv, form, evaluate, div_eq_mul_inv]

private lemma nonzero_form {n K : ℕ} {P Q : ℕ → ℤ[X]} (hs : PadeSys n K P Q)
    (m : ℕ) {c x u v : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0) :
    form (P m) (Q m) m c x u v ≠ 0 ∨
    form (P (m + 1)) (Q (m + 1)) (m + 1) c x u v ≠ 0 := by
  by_contra! h
  have h₁ := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero _ hx)
  have h₂ := (mul_eq_zero.mp h.2).resolve_left (pow_ne_zero _ hx)
  obtain ⟨d, hd, he⟩ := hs.det m
  have hdet := congrArg (fun R : ℤ[X] => evaluate R (c / x)) he
  simp only [evaluate, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X_pow] at hdet
  have hzero : (d : ℂ) * (c / x) ^ (2 * m + 1) * u = 0 := by
    change (Int.castRingHom ℂ) d * (c / x) ^ (2 * m + 1) * u = 0
    rw [← hdet]
    unfold evaluate at h₁ h₂
    linear_combination ((Q (m + 1)).eval₂ (Int.castRingHom ℂ) (c / x)) * h₁ -
      ((Q m).eval₂ (Int.castRingHom ℂ) (c / x)) * h₂
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ (div_ne_zero hc hx))) hu hzero

private lemma log_bound_of_power {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    {n : ℕ} (hn : 0 < n) (h : a ^ n ≤ C * b) :
    Real.log a ≤ (Real.log C + Real.log b) / n := by
  have hh := Real.log_le_log (pow_pos ha n) h
  rw [Real.log_pow, Real.log_mul hC.ne' hb.ne'] at hh
  exact (le_div_iff₀ (by exact_mod_cast hn)).mpr (by simpa [mul_comm] using hh)

private lemma roots_norm_bound (e : F →+* ℂ) {c : 𝓞 F}
    {a b u v x y : (𝓞 F)ˣ} {n : ℕ}
    (hx : x = a * u ^ n) (hy : y = b * v ^ n) (heq : (x : 𝓞 F) - (y : 𝓞 F) = c)
    {C : ℝ} (ha : ‖atUnit e a‖⁻¹ ≤ C) (hb : (1 + ‖atEmbedding e c‖) / ‖atUnit e b‖ ≤ C) :
    (max ‖atUnit e u‖ ‖atUnit e v‖) ^ n ≤ C * radius (atUnit e x) := by
  have hA := norm_pos_iff.mpr (atUnit_ne e a)
  have hB := norm_pos_iff.mpr (atUnit_ne e b)
  have hxu : ‖atUnit e x‖ = ‖atUnit e a‖ * ‖atUnit e u‖ ^ n := by
    rw [hx, map_mul, map_pow, norm_mul, norm_pow]
  have hyv : ‖atUnit e y‖ = ‖atUnit e b‖ * ‖atUnit e v‖ ^ n := by
    rw [hy, map_mul, map_pow, norm_mul, norm_pow]
  have he : atUnit e y = atUnit e x - atEmbedding e c := by
    have h := congrArg (atEmbedding e) heq
    simp only [map_sub, ← atUnit_eq] at h
    linear_combination -h
  have hc : ‖atUnit e y‖ ≤ (1 + ‖atEmbedding e c‖) * radius (atUnit e x) := by
    rw [he]
    calc
      _ ≤ ‖atUnit e x‖ + ‖atEmbedding e c‖ := norm_sub_le _ _
      _ ≤ radius (atUnit e x) + ‖atEmbedding e c‖ * radius (atUnit e x) :=
        add_le_add (le_max_right _ _) (le_mul_of_one_le_right (norm_nonneg _) (radius_ge_one _))
      _ = _ := by ring
  have hu : ‖atUnit e u‖ ^ n ≤ C * radius (atUnit e x) := by
    have h := mul_le_mul_of_nonneg_right ha (radius_pos (atUnit e x)).le
    rw [← div_eq_inv_mul] at h
    exact ((le_div_iff₀ hA).mpr (by rw [mul_comm, ← hxu]; exact le_max_right _ _)).trans h
  have hv : ‖atUnit e v‖ ^ n ≤ C * radius (atUnit e x) := by
    have h := mul_le_mul_of_nonneg_right hb (radius_pos (atUnit e x)).le
    rw [div_mul_eq_mul_div] at h
    exact ((le_div_iff₀ hB).mpr (by rwa [mul_comm, ← hyv])).trans h
  rcases le_total ‖atUnit e u‖ ‖atUnit e v‖ with h | h
  · simpa only [max_eq_right h] using hv
  · simpa only [max_eq_left h] using hu

end NumberField

section UnitEquation

variable {F : Type} [Field F]

private structure PowerSolution (c : 𝓞 F) (a b : (𝓞 F)ˣ) (n : ℕ) where
  x : (𝓞 F)ˣ
  y : (𝓞 F)ˣ
  u : (𝓞 F)ˣ
  v : (𝓞 F)ˣ
  x_eq : x = a * u ^ n
  y_eq : y = b * v ^ n
  difference : (x : 𝓞 F) - (y : 𝓞 F) = c

private noncomputable def phase {c : 𝓞 F} {a b : (𝓞 F)ˣ} {n : ℕ}
    (e : F →+* ℂ) (s : PowerSolution c a b n) : ℂ :=
  atUnit e s.v / (atUnit e s.u * nearRoot n (atEmbedding e c / atUnit e s.x))

private lemma nearRoot_ne_zero (n : ℕ) (z : ℂ) : nearRoot n z ≠ 0 :=
  Complex.exp_ne_zero _

private lemma phase_pow {c : 𝓞 F} {a b : (𝓞 F)ˣ} {n : ℕ} (hn : 0 < n)
    (e : F →+* ℂ) (s : PowerSolution c a b n) (hz : ‖atEmbedding e c / atUnit e s.x‖ < 1 / 2) :
    phase e s ^ n = atUnit e a / atUnit e b := by
  have hx : atUnit e s.x = atUnit e a * atUnit e s.u ^ n := by
    rw [s.x_eq, map_mul, map_pow]
  have hy : atUnit e s.y = atUnit e b * atUnit e s.v ^ n := by
    rw [s.y_eq, map_mul, map_pow]
  have h := congrArg (atEmbedding e) s.difference
  simp only [map_sub, ← atUnit_eq] at h
  have hsub : 1 - atEmbedding e c / atUnit e s.x = atUnit e s.y / atUnit e s.x := by
    rw [← h]
    field_simp [atUnit_ne]
    ring
  rw [phase, div_pow, mul_pow, nearRoot_pow hn hz, hsub, hx, hy]
  field_simp [atUnit_ne]

private noncomputable def logConstant (K C : ℝ) : ℝ :=
  Real.log (scale K C) + 2 * Real.log C + 1

private lemma logConstant_nonneg {K C : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) :
    0 ≤ logConstant K C := by
  have hD : 1 ≤ scale K C := by
    unfold scale
    have hc : 1 ≤ 2 * C := by linarith
    have hp : 1 ≤ (2 * C) ^ 2 := one_le_pow₀ hc
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 12 * K by positivity)]
  unfold logConstant
  linarith [Real.log_nonneg hD, Real.log_nonneg hC]

variable [NumberField F]

/-- At embeddings where both solutions are large and have the same root branch, the Padé
error supplies a saving of order (2j+1) for the integral linear form of order (j). -/
private lemma pair_impossible {n K : ℕ} {P Q : ℕ → ℤ[X]} (hs : PadeSys n K P Q)
    (hn : 256 ≤ n) {c : 𝓞 F} (hc : c ≠ 0) {a b : (𝓞 F)ˣ}
    (s t : PowerSolution c a b n) {C : ℝ} (hC : 1 ≤ C)
    (hconst : ∀ e : F →+* ℂ, ‖atEmbedding e c‖ ≤ C ∧ ‖atUnit e a‖⁻¹ ≤ C ∧
      (1 + ‖atEmbedding e c‖) / ‖atUnit e b‖ ≤ C)
    (G : Finset (F →+* ℂ)) (m : ℕ) (hm : 1 ≤ m)
    (hheight : 16 * (Fintype.card (F →+* ℂ) : ℝ) * logConstant K C < logHeight s.x)
    (hl₂ : logHeight t.x ≤ 32 * (m : ℝ) * logHeight s.x)
    (hmass : 3 / 4 * logHeight s.x ≤ ∑ e ∈ G, logSize e s.x)
    (hgood : ∀ e ∈ G, 2 * C < ‖atUnit e s.x‖ ∧ 2 * C < ‖atUnit e t.x‖ ∧
        phase e s = phase e t ∧ (↑(2 * (m + 1) + 1) : ℝ) * logSize e s.x ≤ logSize e t.x) :
    False := by
  classical
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hs.one_le
  have hD : 0 < scale K C := by unfold scale; positivity
  have hC₀ : 0 < C := by positivity
  let W := fun j => integerForm (P j) (Q j) j c s.x (s.u * t.v) (t.u * s.v)
  have hW : W m ≠ 0 ∨ W (m + 1) ≠ 0 := by
    obtain ⟨e⟩ : Nonempty (F →+* ℂ) := inferInstance
    have hce : atEmbedding e c ≠ 0 :=
      fun h => hc ((e.injective.comp RingOfIntegers.coe_injective) (h.trans (map_zero _).symm))
    rcases nonzero_form hs m hce (atUnit_ne e s.x) (atUnit_ne e (s.u * t.v)) with h | h
    · left
      intro hz
      exact h (by rw [← embedding_integerForm]; change atEmbedding e (W m) = _; simp [hz])
    · right
      intro hz
      exact h (by rw [← embedding_integerForm]; change atEmbedding e (W (m + 1)) = _; simp [hz])
  obtain ⟨j, hjm, hjm', hj⟩ : ∃ j, m ≤ j ∧ j ≤ m + 1 ∧ W j ≠ 0 := by
    rcases hW with h | h
    · exact ⟨m, le_rfl, Nat.le_succ _, h⟩
    · exact ⟨m + 1, Nat.le_succ _, le_rfl, h⟩
  let D := logConstant K C
  let L₁ := logHeight s.x
  let L₂ := logHeight t.x
  let d : ℝ := Fintype.card (F →+* ℂ)
  have hD₀ : 0 ≤ D := logConstant_nonneg hK hC
  have hL₁ : 0 < L₁ := (by positivity : 0 ≤ 16 * d * D).trans_lt hheight
  let saving := fun e => if e ∈ G then (↑(2 * j + 1) : ℝ) * logSize e s.x else 0
  have hlocal (e : F →+* ℂ) :
      Real.log ‖atEmbedding e (W j)‖ ≤
        (j + 1 : ℝ) * D + (j : ℝ) * logSize e s.x +
          (logSize e s.x + logSize e t.x) / n - saving e := by
    let x := atUnit e s.x
    let y := atUnit e t.x
    let U := max ‖atUnit e s.u‖ ‖atUnit e s.v‖
    let V := max ‖atUnit e t.u‖ ‖atUnit e t.v‖
    have hU : 0 < U := (norm_pos_iff.mpr (atUnit_ne e s.u)).trans_le (le_max_left _ _)
    have hV : 0 < V := (norm_pos_iff.mpr (atUnit_ne e t.u)).trans_le (le_max_left _ _)
    have hu : ‖atUnit e (s.u * t.v)‖ ≤ U * V := by
      rw [map_mul, norm_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hU.le
    have hv : ‖atUnit e (t.u * s.v)‖ ≤ U * V := by
      rw [map_mul, norm_mul, mul_comm]
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hU.le
    let k := if e ∈ G then 2 * j + 1 else 0
    have hraw : ‖atEmbedding e (W j)‖ * radius x ^ k ≤
        scale K C ^ (j + 1) * radius x ^ j * (U * V) := by
      change ‖atEmbedding e (integerForm _ _ _ _ _ _ _)‖ * _ ≤ _
      rw [embedding_integerForm]
      by_cases he : e ∈ G
      · obtain ⟨hx, hy, hp, hlog⟩ := hgood e he
        have hxy : ‖x‖ ^ (2 * j + 1) ≤ ‖y‖ := by
          have hrx : radius x = ‖x‖ := max_eq_right (by change 2 * C < ‖x‖ at hx; linarith)
          have hry : radius y = ‖y‖ := max_eq_right (by change 2 * C < ‖y‖ at hy; linarith)
          have hh : (↑(2 * j + 1) : ℝ) * logSize e s.x ≤ logSize e t.x :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * j + 1 ≤ _ by omega))
              (logSize_nonneg _ _)).trans hlog
          change (↑(2 * j + 1) : ℝ) * Real.log (radius x) ≤ Real.log (radius y) at hh
          rw [hrx, hry, ← Real.log_pow] at hh
          have he := Real.exp_le_exp.mpr hh
          rw [Real.exp_log (pow_pos (norm_pos_iff.mpr (atUnit_ne e s.x)) _),
            Real.exp_log (norm_pos_iff.mpr (atUnit_ne e t.x))] at he
          exact he
        have hp' : atUnit e (s.u * t.v) * nearRoot n (atEmbedding e c / x) =
            atUnit e (t.u * s.v) * nearRoot n (atEmbedding e c / y) := by
          have h := (div_eq_div_iff
            (mul_ne_zero (atUnit_ne e s.u) (nearRoot_ne_zero _ _))
            (mul_ne_zero (atUnit_ne e t.u) (nearRoot_ne_zero _ _))).mp hp
          rw [map_mul, map_mul]
          linear_combination -h
        simpa [k, he] using form_bound_good hs hn₀ hC (hconst e).1 hx hy hp' j hxy hu hv
      · simpa [k, he] using form_bound hs hC (hconst e).1 (atUnit_ne e s.x) j hu hv
    have hW₀ : 0 < ‖atEmbedding e (W j)‖ :=
      norm_pos_iff.mpr (fun h => hj ((e.injective.comp RingOfIntegers.coe_injective)
        (h.trans (map_zero _).symm)))
    have hh := Real.log_le_log (mul_pos hW₀ (pow_pos (radius_pos x) k)) hraw
    rw [Real.log_mul hW₀.ne' (pow_ne_zero _ (radius_pos x).ne'), Real.log_pow,
      Real.log_mul (mul_ne_zero (pow_ne_zero _ hD.ne') (pow_ne_zero _ (radius_pos x).ne'))
        (mul_ne_zero hU.ne' hV.ne'),
      Real.log_mul (pow_ne_zero _ hD.ne') (pow_ne_zero _ (radius_pos x).ne'),
      Real.log_mul hU.ne' hV.ne', Real.log_pow, Real.log_pow] at hh
    have hsave : (k : ℝ) * Real.log (radius x) = saving e := by
      by_cases he : e ∈ G <;> simp [k, saving, he, logSize, x]
    rw [hsave] at hh
    change Real.log ‖atEmbedding e (W j)‖ + saving e ≤
      (↑(j + 1) : ℝ) * Real.log (scale K C) + (j : ℝ) * logSize e s.x +
        (Real.log U + Real.log V) at hh
    have hu' := log_bound_of_power hU (radius_pos x) hC₀ hn₀
      (roots_norm_bound e s.x_eq s.y_eq s.difference (hconst e).2.1 (hconst e).2.2)
    have hv' := log_bound_of_power hV (radius_pos y) hC₀ hn₀
      (roots_norm_bound e t.x_eq t.y_eq t.difference (hconst e).2.1 (hconst e).2.2)
    change Real.log U ≤ (Real.log C + logSize e s.x) / n at hu'
    change Real.log V ≤ (Real.log C + logSize e t.x) / n at hv'
    have hC' : 0 ≤ Real.log C := Real.log_nonneg hC
    have hextra : 2 * Real.log C / n ≤ ((j : ℝ) + 1) * (2 * Real.log C + 1) := by
      refine (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n by omega))).trans ?_
      calc
        _ ≤ 2 * Real.log C + 1 := by linarith
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
    push_cast at hh
    dsimp only [D, logConstant]
    rw [add_div] at hu' hv' ⊢
    rw [mul_div_assoc] at hextra
    linarith only [hh, hu', hv', hextra]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hlocal e)
  have hsave : ∑ e : F →+* ℂ, saving e = (↑(2 * j + 1) : ℝ) * ∑ e ∈ G, logSize e s.x := by
    have hh : Finset.univ.filter (· ∈ G) = G := by ext e; simp
    simp only [saving, ← Finset.sum_filter, hh, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsave] at hsum
  change _ ≤ (j + 1 : ℝ) * (d * D) + (j : ℝ) * L₁ + (L₁ + L₂) / n -
      (↑(2 * j + 1) : ℝ) * ∑ e ∈ G, logSize e s.x at hsum
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hm.trans hjm
  have hconstant : (j + 1 : ℝ) * (d * D) ≤ (j : ℝ) * L₁ / 8 := by
    have hh : d * D ≤ L₁ / 16 := by linarith only [hheight]
    calc
      _ ≤ (2 * (j : ℝ)) * (L₁ / 16) := by
        exact mul_le_mul (by linarith) hh (by positivity) (by positivity)
      _ = _ := by ring
  have hheight₂ : (L₁ + L₂) / n ≤ (j : ℝ) * L₁ / 4 := by
    apply (div_le_iff₀ hnR).mpr
    have hjmR : (m : ℝ) ≤ j := by exact_mod_cast hjm
    have hn' : (132 : ℝ) ≤ n := by exact_mod_cast (show 132 ≤ n by omega)
    calc
      _ ≤ 33 * (j : ℝ) * L₁ := by
        nlinarith only [hl₂, mul_le_mul_of_nonneg_right hjmR (show 0 ≤ 32 * L₁ by positivity),
          mul_le_mul_of_nonneg_right hj₁ hL₁.le]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hn' (show 0 ≤ (j : ℝ) * L₁ by positivity)]
  have hsaving : (3 / 2 : ℝ) * j * L₁ ≤
      (↑(2 * j + 1) : ℝ) * ∑ e ∈ G, logSize e s.x := by
    calc
      _ = (2 * (j : ℝ)) * (3 / 4 * L₁) := by ring
      _ ≤ _ := by
        apply mul_le_mul _ hmass (by positivity) (by positivity)
        push_cast
        linarith
  have hnonneg := norm_log_nonneg hj
  nlinarith only [hnonneg, hsum, hconstant, hheight₂, hsaving, mul_pos (zero_lt_one.trans_le hj₁) hL₁]

end UnitEquation

private lemma unbounded_fiber {ι β : Type} [Finite β] (f : ι → β) (h : ι → ℝ)
    (hu : ∀ B, ∃ i, B < h i) :
    ∃ b, ∀ B, ∃ i, f i = b ∧ B < h i := by
  classical
  by_contra! hnone
  choose B hB using hnone
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  obtain ⟨i, hi⟩ := hu M
  exact not_lt_of_ge ((hB (f i) i rfl).trans (hM (Set.mem_range_self (f i)))) hi

private lemma compare_floor_boxes {D p q H J : ℝ} {k : ℕ} (hD : 0 < D)
    (hH : 0 < H) (hJ : 0 < J) (hk : 0 < k)
    (hp : D * p / H < (k : ℝ) + 1) (hq : (k : ℝ) ≤ D * q / J) :
    p * J ≤ 2 * q * H := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : D * p / H ≤ 2 * (D * q / J) := by linarith
  have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hH).mp h) hJ.le
  apply (mul_le_mul_iff_left₀ hD).mp
  calc
    p * J * D = D * p * J := by ring
    _ ≤ 2 * (D * q / J) * H * J := h'
    _ = (2 * q * H) * D := by field_simp

private lemma select_pade_order {H J : ℝ} (hH : 0 < H) (hJ : 16 * H < J) :
    ∃ m : ℕ, 1 ≤ m ∧ 16 * (m : ℝ) * H ≤ J ∧ J ≤ 32 * (m : ℝ) * H := by
  have h16 : 0 < 16 * H := by positivity
  have hJ₀ : 0 < J := h16.trans hJ
  let m := ⌊J / (16 * H)⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact (le_div_iff₀ h16).mpr (by linarith))
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := (le_div_iff₀ h16).mp (Nat.floor_le (by positivity : 0 ≤ J / (16 * H)))
  have h₂ := (div_lt_iff₀ h16).mp (Nat.lt_floor_add_one (J / (16 * H)))
  change (m : ℝ) * (16 * H) ≤ J at h₁
  change J < ((m : ℝ) + 1) * (16 * H) at h₂
  refine ⟨m, hm, by linarith only [h₁], ?_⟩
  nlinarith only [h₂, mul_le_mul_of_nonneg_right hmR (show 0 ≤ 16 * H by positivity)]

section Selection

variable {F : Type} [Field F] [NumberField F]

private lemma no_unbounded_family {ι : Type} {n K : ℕ} {P Q : ℕ → ℤ[X]} (hs : PadeSys n K P Q)
    (hn : 256 ≤ n) {c : 𝓞 F} (hc : c ≠ 0) {a b : (𝓞 F)ˣ}
    (s : ι → PowerSolution c a b n) (hu : ∀ B, ∃ i, B < logHeight (s i).x) :
    False := by
  classical
  have hn₀ : 0 < n := by omega
  let E := F →+* ℂ
  let bound : E → ℝ := fun e => max ‖atEmbedding e c‖
    (max ‖atUnit e a‖⁻¹ ((1 + ‖atEmbedding e c‖) / ‖atUnit e b‖))
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range bound).bddAbove
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hconst (e : E) : ‖atEmbedding e c‖ ≤ C ∧ ‖atUnit e a‖⁻¹ ≤ C ∧
      (1 + ‖atEmbedding e c‖) / ‖atUnit e b‖ ≤ C := by
    have hh : bound e ≤ C := (hC₀ (Set.mem_range_self e)).trans (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans hh, (le_max_left _ _).trans ((le_max_right _ _).trans hh),
      (le_max_right _ _).trans ((le_max_right _ _).trans hh)⟩
  let d := Fintype.card E
  let D : ℝ := 4 * (d : ℝ)
  have hd : 0 < d := Fintype.card_pos
  have hD : 0 < D := by dsimp [D]; positivity
  let cutoff := max 1 (max (D * Real.log (2 * C)) (16 * (d : ℝ) * logConstant K C))
  let I₀ := {i : ι // cutoff < logHeight (s i).x}
  have hU₀ : ∀ B, ∃ i : I₀, B < logHeight (s i.1).x := by
    intro B
    obtain ⟨i, hi⟩ := hu (max B cutoff)
    exact ⟨⟨i, (le_max_right _ _).trans_lt hi⟩, (le_max_left _ _).trans_lt hi⟩
  have hH (i : I₀) : 0 < logHeight (s i.1).x :=
    zero_lt_one.trans ((le_max_left _ _).trans_lt i.2)
  let share := fun (i : I₀) (e : E) => D * logSize e (s i.1).x / logHeight (s i.1).x
  have hshare₀ (i : I₀) (e : E) : 0 ≤ share i e :=
    div_nonneg (mul_nonneg hD.le (logSize_nonneg _ _)) (hH i).le
  have hshare₁ (i : I₀) (e : E) : share i e ≤ D := by
    refine (div_le_iff₀ (hH i)).mpr ?_
    exact mul_le_mul_of_nonneg_left (logSize_le_height _ _) hD.le
  let color : I₀ → (E → Fin (4 * d + 1)) := fun i e =>
    ⟨⌊share i e⌋₊, (Nat.floor_lt (hshare₀ i e)).mpr
      ((hshare₁ i e).trans_lt (by push_cast; dsimp [D]; linarith))⟩
  obtain ⟨box, hboxinf⟩ := unbounded_fiber color (fun i => logHeight (s i.1).x) hU₀
  let I := {i : I₀ // color i = box}
  let T := fun (i : I) => s i.1.1
  have hI : ∀ B, ∃ i : I, B < logHeight (T i).x := by
    intro B
    obtain ⟨i, hieq, hi⟩ := hboxinf B
    exact ⟨⟨i, hieq⟩, hi⟩
  have hbox (i : I) (e : E) :
      ((box e : ℕ) : ℝ) ≤ share i.1 e ∧ share i.1 e < ((box e : ℕ) : ℝ) + 1 := by
    have he : (↑(box e) : ℕ) = ⌊share i.1 e⌋₊ :=
      (congrArg (fun (r : Fin (4 * d + 1)) => r.val) (congrFun i.2 e)).symm
    rw [he]
    exact ⟨Nat.floor_le (hshare₀ _ _), Nat.lt_floor_add_one _⟩
  let G : Finset E := Finset.univ.filter (fun e => 0 < (box e : ℕ))
  have hgoodNorm (i : I) (e : E) (he : e ∈ G) : 2 * C < ‖atUnit e (T i).x‖ := by
    have hk : (1 : ℝ) ≤ ((box e : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp he).2
    have h : 1 ≤ D * logSize e (T i).x / logHeight (T i).x := hk.trans (hbox i e).1
    have h := (le_div_iff₀ (hH i.1)).mp h
    have hLog : Real.log (2 * C) < logSize e (T i).x := by
      apply (mul_lt_mul_iff_right₀ hD).mp
      have hh := ((le_max_left (D * Real.log (2 * C)) _).trans (le_max_right 1 _)).trans_lt i.1.2
      change 1 * logHeight (T i).x ≤ D * logSize e (T i).x at h
      simpa only [one_mul, mul_comm _ D] using hh.trans_le (by simpa only [one_mul] using h)
    change Real.log (2 * C) < Real.log (radius (atUnit e (T i).x)) at hLog
    have hh := Real.exp_lt_exp.mpr hLog
    rw [Real.exp_log (by positivity : 0 < 2 * C), Real.exp_log (radius_pos _), radius,
      lt_max_iff] at hh
    exact hh.resolve_left (by linarith)
  have hsmall (i : I) (e : E) (he : e ∈ G) :
      ‖atEmbedding e c / atUnit e (T i).x‖ < 1 / 2 := by
    have hh := hgoodNorm i e he
    rw [norm_div, div_lt_iff₀ (by linarith : 0 < ‖atUnit e (T i).x‖)]
    linarith [(hconst e).1]
  -- The branch is one of finitely many roots of a fixed polynomial at each embedding.
  let R := fun e : E => (X : ℂ[X]) ^ n - Polynomial.C (atUnit e a / atUnit e b)
  let Root := fun e : E => {z : ℂ // z ∈ {0} ∪ {w | (R e).IsRoot w}}
  have hR (e : E) : R e ≠ 0 := by
    intro hh
    have hh' := congrArg (fun P : ℂ[X] => P.coeff n) hh
    simp [R, coeff_X_pow, coeff_C, hn₀.ne'] at hh'
  let (e : E) : Finite (Root e) :=
    ((Set.finite_singleton (0 : ℂ)).union (Polynomial.finite_setOfPred_isRoot (hR e))).to_subtype
  let branch : I → ((e : E) → Root e) := fun i e =>
    if he : e ∈ G then ⟨phase e (T i), Or.inr (by
      simp [R, IsRoot.def, phase_pow hn₀ e (T i) (hsmall i e he)])⟩
    else ⟨0, Or.inl rfl⟩
  obtain ⟨ρ, hρ⟩ := unbounded_fiber branch (fun i => logHeight (T i).x) hI
  obtain ⟨i, hiρ, _⟩ := hρ 0
  let L₁ := logHeight (T i).x
  have hL₁ : 0 < L₁ := hH i.1
  obtain ⟨j, hjρ, hjlarge⟩ := hρ (16 * L₁)
  let L₂ := logHeight (T j).x
  have hL₂ : 0 < L₂ := hH j.1
  obtain ⟨m, hm, hmL, hML⟩ := select_pade_order hL₁ hjlarge
  have hmass : 3 / 4 * L₁ ≤ ∑ e ∈ G, logSize e (T i).x := by
    have hBad : ∑ e ∈ (Finset.univ : Finset E).filter (· ∉ G), logSize e (T i).x ≤ L₁ / 4 := by
      have hB (e : E) (he : e ∉ G) : logSize e (T i).x ≤ L₁ / D := by
        have hcolor : (box e : ℕ) = 0 := by
          have : ¬ 0 < (box e : ℕ) := by simpa [G] using he
          omega
        have hh := (hbox i e).2
        rw [hcolor, Nat.cast_zero, zero_add] at hh
        have hh' := (div_lt_iff₀ hL₁).mp hh
        exact (le_div_iff₀ hD).mpr (by linarith only [hh'])
      calc
        _ ≤ ∑ _e ∈ (Finset.univ : Finset E).filter (· ∉ G), L₁ / D :=
          Finset.sum_le_sum (fun e he => hB e (Finset.mem_filter.mp he).2)
        _ ≤ (d : ℝ) * (L₁ / D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
            (div_nonneg hL₁.le hD.le)
        _ = _ := by
          have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
          unfold D
          field_simp
    have hfilter : (Finset.univ : Finset E).filter (· ∈ G) = G := by ext e; simp
    have hh := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E)
      (· ∈ G) (fun e => logSize e (T i).x)
    rw [hfilter] at hh
    change _ = L₁ at hh
    linarith only [hBad, hh]
  have hgood (e : E) (he : e ∈ G) :
      2 * C < ‖atUnit e (T i).x‖ ∧ 2 * C < ‖atUnit e (T j).x‖ ∧
      phase e (T i) = phase e (T j) ∧
        (↑(2 * (m + 1) + 1) : ℝ) * logSize e (T i).x ≤ logSize e (T j).x := by
    refine ⟨hgoodNorm i e he, hgoodNorm j e he, ?_, ?_⟩
    · have h := congrArg Subtype.val (congrFun (hiρ.trans hjρ.symm) e)
      simpa only [branch, dif_pos he] using h
    · have hk : 0 < (box e : ℕ) := (Finset.mem_filter.mp he).2
      have hh := compare_floor_boxes hD hL₁ hL₂ hk (hbox i e).2 (hbox j e).1
      have hl := logSize_nonneg e (T i).x
      have haux : 8 * (m : ℝ) * logSize e (T i).x ≤ logSize e (T j).x := by
        apply (mul_le_mul_iff_left₀ hL₁).mp
        nlinarith only [hh, mul_le_mul_of_nonneg_right hmL hl]
      refine (mul_le_mul_of_nonneg_right ?_ hl).trans haux
      exact_mod_cast (show 2 * (m + 1) + 1 ≤ 8 * m by omega)
  have hgt : 16 * (d : ℝ) * logConstant K C < L₁ :=
    ((le_max_right (D * Real.log (2 * C)) _).trans (le_max_right 1 _)).trans_lt i.1.2
  exact pair_impossible hs hn hc (T i) (T j) hC hconst G m hm hgt hML hmass hgood

end Selection

section Difference

variable {F : Type} [Field F] [NumberField F]

/-- Finiteness of pairs of integral units with a fixed nonzero difference. -/
private theorem finite_two_units (c : 𝓞 F) (hc : c ≠ 0) :
    {x : 𝓞 F | IsUnit x ∧ IsUnit (x - c)}.Finite := by
  classical
  let I := {x : (𝓞 F)ˣ // IsUnit ((x : 𝓞 F) - c)}
  suffices hf : (Set.univ : Set I).Finite by
    refine (hf.image (fun i => (i.1 : 𝓞 F))).subset ?_
    intro z hz
    obtain ⟨u, hu⟩ := hz.1
    exact ⟨⟨u, by simpa [hu] using hz.2⟩, Set.mem_univ _, hu⟩
  by_contra hf
  let x : I → (𝓞 F)ˣ := Subtype.val
  let y (i : I) : (𝓞 F)ˣ := i.2.unit
  have heq (i : I) : (x i : 𝓞 F) - (y i : 𝓞 F) = c := by
    change (i.1 : 𝓞 F) - (i.2.unit : 𝓞 F) = c
    rw [IsUnit.unit_spec]
    abel
  have hUnbounded : ∀ B, ∃ i : I, B < logHeight (x i) := by
    intro B
    by_contra! h
    apply hf
    exact (height_slice_finite B).preimage Subtype.val_injective.injOn |>.subset (fun i _ => h i)
  obtain ⟨n, hn, hnprime⟩ := Nat.exists_infinite_primes 256
  obtain ⟨K, P, Q, hsys⟩ := pkg n hnprime
  let J := (powMonoidHom (α := (𝓞 F)ˣ) n).range
  let : Group.FG (𝓞 F)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  let : J.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hnprime.ne_zero
  let q : (𝓞 F)ˣ → ((𝓞 F)ˣ ⧸ J) := QuotientGroup.mk
  let color (i : I) := (q (x i), q (y i))
  obtain ⟨ab, hAB⟩ := unbounded_fiber color (fun i => logHeight (x i)) hUnbounded
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := J) ab.1
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (s := J) ab.2
  let T := { i : I // color i = ab }
  have hrep {w d : (𝓞 F)ˣ} (hw : q w = q d) : ∃ t, w = d * t ^ n := by
    obtain ⟨t, ht⟩ := QuotientGroup.eq_iff_div_mem.mp hw
    change t ^ n = w / d at ht
    refine ⟨t, ?_⟩
    rw [ht, mul_comm, div_mul_cancel]
  have hx (i : T) : ∃ u, x i.1 = a * u ^ n :=
    hrep ((congrArg Prod.fst i.2).trans ha.symm)
  have hy (i : T) : ∃ v, y i.1 = b * v ^ n :=
    hrep ((congrArg Prod.snd i.2).trans hb.symm)
  choose u hu using hx
  choose v hv using hy
  let s (i : T) : PowerSolution c a b n := ⟨x i, y i, u i, v i, hu i, hv i, heq i⟩
  apply no_unbounded_family hsys hn hc s
  intro B
  obtain ⟨i, hi, hBi⟩ := hAB B
  exact ⟨⟨i, hi⟩, hBi⟩

end Difference

private lemma conjugate_embeddings {L : Type} [Field L] [NumberField L] (K : Subfield L)
    {α : L} (hα : α ∉ K) :
    ∃ f g : L →ₐ[K] (IntermediateField.normalClosure K L (AlgebraicClosure K)), f α ≠ g α := by
  classical
  let A := AlgebraicClosure K
  let p := minpoly K α
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hdeg₀ : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hdeg : 1 < p.natDegree := by
    have hn : p.natDegree ≠ 1 := by
      intro he
      obtain ⟨k, hk⟩ := minpoly.natDegree_eq_one_iff.mp he
      exact hα (hk ▸ k.2)
    omega
  have hp : p.Separable := Algebra.IsSeparable.isSeparable K α
  have hcard : Fintype.card (p.rootSet A) = p.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hp (IsAlgClosed.splits _)
  let : Nontrivial (p.rootSet A) := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ hdeg)
  obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne (p.rootSet A)
  have range_roots : Set.range (fun f : L →ₐ[K] A => f α) = p.rootSet A :=
    (Algebra.IsAlgebraic.of_finite K L).range_eval_eq_rootSet_minpoly A α
  obtain ⟨f, hf⟩ := range_roots.symm.subset r₁.2
  obtain ⟨g, hg⟩ := range_roots.symm.subset r₂.2
  let e := normalClosure.algHomEquiv K L A
  refine ⟨e.symm f, e.symm g, ?_⟩
  intro he
  apply hr
  apply Subtype.ext
  rw [← hf, ← hg]
  have hf' := e.apply_symm_apply f
  have hg' := e.apply_symm_apply g
  rw [← hf', ← hg']
  exact congrArg Subtype.val he

end OMA.P_mo_264281

open NumberField
open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_264281.main := by
  intro L _ _ K α hα
  classical
  let M := (IntermediateField.normalClosure K L (AlgebraicClosure K))
  let : NumberField M := NumberField.of_module_finite K M
  obtain ⟨f, g, hfg⟩ := OMA.P_mo_264281.conjugate_embeddings K hα
  let φ : 𝓞 L →+* 𝓞 M := RingOfIntegers.mapRingHom f.toRingHom
  let ψ : 𝓞 L →+* 𝓞 M := RingOfIntegers.mapRingHom g.toRingHom
  let c := φ α - ψ α
  have hc : c ≠ 0 := sub_ne_zero.mpr (fun h => hfg (congrArg (fun z : 𝓞 M => (z : M)) h))
  let q : 𝓞 L → 𝓞 M := fun t => φ (α + t)
  have hφ : Function.Injective φ := fun _ _ h =>
    RingOfIntegers.ext (f.injective (congrArg (fun z : 𝓞 M => (z : M)) h))
  apply Set.Finite.of_finite_image (f := q) _
    ((hφ.comp (add_right_injective α)).injOn)
  apply (OMA.P_mo_264281.finite_two_units c hc).subset
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨ht.2.map φ, ?_⟩
  have he : φ t = ψ t := by
    apply RingOfIntegers.ext
    let k : K := ⟨(t : L), ht.1⟩
    exact (f.commutes k).trans (g.commutes k).symm
  have hy : q t - c = ψ (α + t) := by
    simp only [q, c, map_add, he]
    abel
  rw [hy]
  exact ht.2.map ψ
