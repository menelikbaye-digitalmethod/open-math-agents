import OMAStatements.S_mo_510730

namespace OMA.S_mo_510730_Proof

open Finset Polynomial

/-! ### Part 1: Finite difference operators on `ℕ → ℤ` -/

private def delta (f : ℕ → ℤ) : ℕ → ℤ := fun j => f (j + 1) - f j

private def deltaPow : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | n + 1, f => delta (deltaPow n f)

private def bigD (p : ℕ) (f : ℕ → ℤ) : ℕ → ℤ := fun j => f (j + p) - f j

private def bigDPow (p : ℕ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | r + 1, f => bigD p (bigDPow p r f)

private lemma deltaPow_add (m n : ℕ) (f : ℕ → ℤ) :
    deltaPow (m + n) f = deltaPow m (deltaPow n f) := by
  induction m with
  | zero => simp [deltaPow]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [deltaPow, ih]

private lemma deltaPow_add_fun (n : ℕ) (f g : ℕ → ℤ) (j : ℕ) :
    deltaPow n (fun x => f x + g x) j = deltaPow n f j + deltaPow n g j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [deltaPow, delta, ih]
    ring

private lemma deltaPow_sub_fun (n : ℕ) (f g : ℕ → ℤ) (j : ℕ) :
    deltaPow n (fun x => f x - g x) j = deltaPow n f j - deltaPow n g j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [deltaPow, delta, ih]
    ring

private lemma deltaPow_const_mul (n : ℕ) (c : ℤ) (f : ℕ → ℤ) (j : ℕ) :
    deltaPow n (fun x => c * f x) j = c * deltaPow n f j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [deltaPow, delta, ih]
    ring

private lemma deltaPow_zero_fun (n j : ℕ) : deltaPow n (fun _ => (0 : ℤ)) j = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [deltaPow, delta, ih]

private lemma deltaPow_finset_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → ℕ → ℤ) (j : ℕ) :
    deltaPow n (fun x => ∑ i ∈ s, f i x) j = ∑ i ∈ s, deltaPow n (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deltaPow_zero_fun]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [deltaPow_add_fun, ih]

private lemma deltaPow_dvd (n : ℕ) (d : ℤ) (f : ℕ → ℤ) (hf : ∀ j, d ∣ f j) :
    ∀ j, d ∣ deltaPow n f j := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro j
    exact dvd_sub (ih (j + 1)) (ih j)

private lemma deltaPow_eq_sum (n : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    deltaPow n f j =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f (j + k) := by
  induction n generalizing j with
  | zero => simp [deltaPow]
  | succ n ih =>
    simp only [deltaPow, delta, ih]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h1 :
        ∑ k ∈ Finset.range n,
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f (j + 1 + k) =
        ∑ k ∈ Finset.range n,
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f (j + (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show j + 1 + k = j + (k + 1) by omega]
    rw [h1]
    have h2 :
        ∑ k ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ (n + 1 - k) * ((n + 1).choose k : ℤ) * f (j + k) =
        (-1 : ℤ) ^ (n + 1) * f j +
          (∑ k ∈ Finset.range n,
            (-1 : ℤ) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℤ) * f (j + (k + 1))) +
          f (j + (n + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [Nat.choose_self]
      ring
    rw [h2]
    have hmid :
        (∑ k ∈ Finset.range n,
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f (j + (k + 1))) -
        (∑ k ∈ Finset.range n,
          (-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ) * f (j + (k + 1))) =
        ∑ k ∈ Finset.range n,
          (-1 : ℤ) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℤ) * f (j + (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub2, Nat.choose_succ_succ, Nat.cast_add, hsub, pow_succ]
      ring
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.choose_self, Nat.cast_one,
      Nat.sub_zero, Nat.choose_zero_right, Nat.add_zero]
    have hjn : j + 1 + n = j + (n + 1) := by omega
    rw [hjn]
    have hpow : (-1 : ℤ) ^ (n + 1) * f j = -((-1 : ℤ) ^ n * f j) := by rw [pow_succ]; ring
    linarith [hmid, hpow]

private lemma shift_eq_sum_deltaPow (k : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    f (j + k) = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℤ) * deltaPow i f j := by
  induction k generalizing j with
  | zero => simp [deltaPow]
  | succ k ih =>
    have hstep : f (j + (k + 1)) = f ((j + 1) + k) := by ring_nf
    rw [hstep, ih (j + 1)]
    have hsplit : ∀ i, deltaPow i f (j + 1) = deltaPow i f j + deltaPow (i + 1) f j := by
      intro i
      simp only [deltaPow, delta]
      ring
    simp_rw [hsplit, mul_add]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => (k.choose i : ℤ) * deltaPow i f j) k]
    rw [Finset.sum_range_succ (fun i => (k.choose i : ℤ) * deltaPow (i + 1) f j) k]
    have hrhs :
        ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℤ) * deltaPow i f j =
        deltaPow 0 f j +
          (∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℤ) * deltaPow (i + 1) f j) +
          deltaPow (k + 1) f j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [Nat.choose_self]
      ring
    rw [hrhs]
    have hmid :
        (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℤ) * deltaPow (i + 1) f j) +
        (∑ i ∈ Finset.range k, (k.choose i : ℤ) * deltaPow (i + 1) f j) =
        ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℤ) * deltaPow (i + 1) f j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self]
    linarith [hmid]

private lemma deltaPow_p_eq (p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℤ) (j : ℕ) :
    deltaPow p f j =
      bigD p f j - ∑ i ∈ Finset.Ico 1 p, (p.choose i : ℤ) * deltaPow i f j := by
  have h := shift_eq_sum_deltaPow p f j
  rw [Finset.sum_range_succ] at h
  have h0 : ∑ i ∈ Finset.range p, (p.choose i : ℤ) * deltaPow i f j =
      f j + ∑ i ∈ Finset.Ico 1 p, (p.choose i : ℤ) * deltaPow i f j := by
    have hr : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_insert (by simp)]
    simp [deltaPow]
  rw [h0] at h
  simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
  unfold bigD
  linarith

private lemma deltaPow_mul (n : ℕ) (f g : ℕ → ℤ) (j : ℕ) :
    deltaPow n (fun x => f x * g x) j =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * deltaPow i f j * deltaPow (n - i) g (j + i) := by
  induction n generalizing j with
  | zero => simp [deltaPow]
  | succ n ih =>
    simp only [deltaPow, delta, ih]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * deltaPow i f (j + 1) * deltaPow (n - i) g (j + 1 + i) -
        (n.choose i : ℤ) * deltaPow i f j * deltaPow (n - i) g (j + i) =
        (n.choose i : ℤ) * deltaPow i f j * deltaPow (n - i + 1) g (j + i) +
        (n.choose i : ℤ) * deltaPow (i + 1) f j * deltaPow (n - i) g (j + (i + 1)) := by
      intro i _
      have hj : j + 1 + i = j + i + 1 := by omega
      have hj2 : j + (i + 1) = j + i + 1 := by omega
      rw [hj, hj2]
      simp only [deltaPow, delta]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ'
      (fun i => (n.choose i : ℤ) * deltaPow i f j * deltaPow (n - i + 1) g (j + i)) n]
    rw [Finset.sum_range_succ
      (fun i => (n.choose i : ℤ) * deltaPow (i + 1) f j * deltaPow (n - i) g (j + (i + 1))) n]
    have hrhs :
        ∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℤ) * deltaPow i f j * deltaPow (n + 1 - i) g (j + i) =
        deltaPow 0 f j * deltaPow (n + 1) g j +
          (∑ i ∈ Finset.range n,
            ((n + 1).choose (i + 1) : ℤ) * deltaPow (i + 1) f j *
              deltaPow (n - i) g (j + (i + 1))) +
          deltaPow (n + 1) f j * deltaPow 0 g (j + (n + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [Nat.choose_self]
      ring
    rw [hrhs]
    have hmid :
        (∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℤ) * deltaPow (i + 1) f j *
            deltaPow (n - (i + 1) + 1) g (j + (i + 1))) +
        (∑ i ∈ Finset.range n,
          (n.choose i : ℤ) * deltaPow (i + 1) f j *
            deltaPow (n - i) g (j + (i + 1))) =
        ∑ i ∈ Finset.range n,
          ((n + 1).choose (i + 1) : ℤ) * deltaPow (i + 1) f j *
            deltaPow (n - i) g (j + (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hsub : n - (i + 1) + 1 = n - i := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.add_zero, Nat.choose_self, Nat.sub_self]
    linarith [hmid]

private lemma deltaPow_const_eq_zero (n : ℕ) (hn : 1 ≤ n) (c : ℤ) (j : ℕ) :
    deltaPow n (fun _ => c) j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : deltaPow (m + 1) (fun _ => c) = deltaPow m (delta (fun _ => c)) := by
    rw [deltaPow_add]
    rfl
  rw [h1]
  have h2 : delta (fun _ => c) = fun _ => (0 : ℤ) := by
    ext x; simp [delta]
  rw [h2, deltaPow_zero_fun]

private lemma deltaPow_pow_eq_zero : ∀ (d n : ℕ), d < n → ∀ k : ℕ,
    deltaPow n (fun x : ℕ => (x : ℤ) ^ d) k = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      intro n hn k
      simpa using deltaPow_const_eq_zero n hn 1 k
    | succ d' =>
      intro n hn k
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have h1 : deltaPow (m + 1) (fun x : ℕ => (x : ℤ) ^ (d' + 1)) =
          deltaPow m (delta (fun x : ℕ => (x : ℤ) ^ (d' + 1))) := by
        rw [deltaPow_add]; rfl
      rw [h1]
      have hdel : delta (fun x : ℕ => (x : ℤ) ^ (d' + 1)) =
          fun x : ℕ => ∑ r ∈ Finset.range (d' + 1), ((d' + 1).choose r : ℤ) * (x : ℤ) ^ r := by
        ext x
        simp only [delta, Nat.cast_add, Nat.cast_one]
        rw [add_pow, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
        ring
      rw [hdel, deltaPow_finset_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [deltaPow_const_mul, ih r (by omega) m (by omega) k, mul_zero]

private lemma bigDPow_eq_deltaPow_subseq (p r : ℕ) (f : ℕ → ℤ) (j k : ℕ) :
    bigDPow p r f (j + k * p) = deltaPow r (fun t => f (j + t * p)) k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [bigDPow, bigD, deltaPow, delta]
    rw [← ih k]
    have hk : j + k * p + p = j + (k + 1) * p := by ring
    rw [hk, ih (k + 1)]

/-! ### Part 2: Product formula for the factorial quotient -/

private def q (p n : ℕ) : ℕ := (p * n).factorial / (p ^ n * n.factorial)

private lemma factorial_add_eq (a m : ℕ) :
    (a + m).factorial = a.factorial * ∏ r ∈ Finset.Icc 1 m, (a + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    ring

private lemma q_dvd_and_succ (p : ℕ) (hp : 0 < p) :
    ∀ n : ℕ, p ^ n * n.factorial ∣ (p * n).factorial ∧
      q p (n + 1) = q p n * ∏ r ∈ Finset.Ico 1 p, (p * n + r) := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp
    · unfold q
      have hfac := factorial_add_eq 0 p
      simp only [zero_add, Nat.factorial_zero, one_mul, mul_one, pow_one, Nat.factorial_one,
        mul_zero, pow_zero, Nat.div_one] at hfac ⊢
      have hIcc : Finset.Icc 1 p = insert p (Finset.Ico 1 p) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hfac, hIcc, Finset.prod_insert (by simp), Nat.mul_div_cancel_left _ hp]
  | succ n ih =>
    rcases ih with ⟨hdvd, _⟩
    have hdvd_succ : p ^ (n + 1) * (n + 1).factorial ∣ (p * (n + 1)).factorial := by
      rw [Nat.mul_add, mul_one, factorial_add_eq (p * n) p]
      have hIcc : Finset.Icc 1 p = insert p (Finset.Ico 1 p) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hden : p ^ (n + 1) * (n + 1).factorial = (p ^ n * n.factorial) * (p * n + p) := by
        rw [pow_succ, Nat.factorial_succ]; ring
      rw [hden]
      calc (p ^ n * n.factorial) * (p * n + p)
          ∣ (p * n).factorial * (p * n + p) := Nat.mul_dvd_mul_right hdvd _
        _ ∣ (p * n).factorial * ((p * n + p) * ∏ r ∈ Finset.Ico 1 p, (p * n + r)) := by
            rw [← mul_assoc]; exact dvd_mul_right _ _
    refine ⟨hdvd_succ, ?_⟩
    unfold q
    rw [Nat.mul_add p (n + 1) 1, mul_one, factorial_add_eq (p * (n + 1)) p]
    have hIcc : Finset.Icc 1 p = insert p (Finset.Ico 1 p) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have hden : p ^ (n + 2) * (n + 2).factorial =
        (p ^ (n + 1) * (n + 1).factorial) * (p * (n + 1) + p) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    rw [hden]
    have hpos : 0 < p * (n + 1) + p := by positivity
    rw [show (p * (n + 1)).factorial * ((p * (n + 1) + p) * ∏ r ∈ Finset.Ico 1 p, (p * (n + 1) + r)) =
        ((p * (n + 1)).factorial * ∏ r ∈ Finset.Ico 1 p, (p * (n + 1) + r)) * (p * (n + 1) + p) by ring]
    rw [Nat.mul_div_mul_right _ _ hpos]
    rcases hdvd_succ with ⟨k, hk⟩
    have hpos2 : 0 < p ^ (n + 1) * (n + 1).factorial := by positivity
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hpos2, Nat.mul_div_cancel_left _ hpos2]

private lemma q_add_mul (p n m : ℕ) (hp : 0 < p) :
    q p (n + m) = q p n * ∏ s ∈ Finset.range m, ∏ r ∈ Finset.Ico 1 p, (p * (n + s) + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, (q_dvd_and_succ p hp (n + m)).2, ih, Finset.prod_range_succ]
    ring

private def h (p j : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((j + 1) / p) * (q p (j + 1) : ℤ)

private lemma h_add_p (p j : ℕ) (hp : 0 < p) :
    h p (j + p) =
      (- ∏ x ∈ Finset.range p ×ˢ Finset.Ico 1 p, ((p * x.1 + x.2 + p * (j + 1) : ℕ) : ℤ)) *
        h p j := by
  unfold h
  have hdiv : (j + p + 1) / p = (j + 1) / p + 1 := by
    rw [show j + p + 1 = (j + 1) + p by omega, Nat.add_div_right _ hp]
  rw [hdiv, pow_succ]
  have hq : q p (j + p + 1) =
      q p (j + 1) * ∏ s ∈ Finset.range p, ∏ r ∈ Finset.Ico 1 p, (p * (j + 1 + s) + r) := by
    rw [show j + p + 1 = (j + 1) + p by omega]
    exact q_add_mul p (j + 1) p hp
  rw [hq, Nat.cast_mul, Nat.cast_prod]
  simp_rw [Nat.cast_prod]
  rw [Finset.prod_product]
  have hcong :
      ∏ s ∈ Finset.range p, ∏ r ∈ Finset.Ico 1 p, ((p * (j + 1 + s) + r : ℕ) : ℤ) =
      ∏ s ∈ Finset.range p, ∏ r ∈ Finset.Ico 1 p, ((p * s + r + p * (j + 1) : ℕ) : ℤ) := by
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun r _ => ?_
    congr 1; ring
  rw [hcong]
  ring

/-! ### Part 3: Coefficient congruences for the step polynomial -/

private lemma coeff_comp_C_mul_X (P : ℤ[X]) (c : ℤ) (d : ℕ) :
    (P.comp (Polynomial.C c * Polynomial.X)).coeff d = P.coeff d * c ^ d := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma prod_C_add_X_coeff_zero {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (∏ x ∈ s, (Polynomial.C (a x) + Polynomial.X)).coeff 0 = ∏ x ∈ s, a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Polynomial.mul_coeff_zero, ih]
    simp

private lemma prod_C_add_X_coeff_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) :
    (∏ x ∈ s, (Polynomial.C (a x) + Polynomial.X)).coeff 1 =
      ∑ x ∈ s, ∏ y ∈ s.erase x, a y := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X,
      Nat.zero_ne_one, ↓reduceIte, add_zero, zero_add, one_ne_zero, one_mul]
    rw [ih, prod_C_add_X_coeff_zero, Finset.erase_insert hx, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    rw [Finset.erase_insert_of_ne hxy, Finset.prod_insert (by simp [hx])]

private lemma zmod_sq_units_sq_eq_one {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    [NeZero (p ^ 2)] (u : (ZMod (p ^ 2))ˣ) (hu : u * u = 1) : u = 1 ∨ u = -1 := by
  have hcast : (u : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)) = 1 := by
    rw [← Units.val_mul, hu, Units.val_one]
  set n : ℤ := ((u : ZMod (p ^ 2)).val : ℤ)
  have hmod : ((n - 1) * (n + 1) : ZMod (p ^ 2)) = 0 := by
    have hn : (n : ZMod (p ^ 2)) = (u : ZMod (p ^ 2)) := by
      simp [n]
    calc ((n - 1) * (n + 1) : ZMod (p ^ 2))
        = (n : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) - 1 := by push_cast; ring
      _ = 0 := by rw [hn, hcast, sub_self]
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ (n - 1) * (n + 1) := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_sub, Int.cast_add,
      Int.cast_one]
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnotboth : ¬ ((p : ℤ) ∣ n - 1 ∧ (p : ℤ) ∣ n + 1) := by
    rintro ⟨h1, h2⟩
    have h2dvd : (p : ℤ) ∣ 2 := by
      have := dvd_sub h2 h1
      rwa [show (n + 1) - (n - 1) = 2 by ring] at this
    have : p ∣ 2 := Int.ofNat_dvd.mp h2dvd
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hp_dvd : (p : ℤ) ∣ (n - 1) * (n + 1) :=
    dvd_trans (by exact ⟨(p : ℤ), by push_cast; ring⟩) hdvd
  rcases hp_prime_int.dvd_or_dvd hp_dvd with h1 | h2
  · left
    have hcop : IsCoprime ((p : ℤ) ^ 2) (n + 1) := by
      refine IsCoprime.pow_left ?_
      rw [hp_prime_int.irreducible.coprime_iff_not_dvd]
      exact fun h2 => hnotboth ⟨h1, h2⟩
    have hdvd1 : (p : ℤ) ^ 2 ∣ n - 1 := by
      rw [Nat.cast_pow] at hdvd
      exact hcop.dvd_of_dvd_mul_right hdvd
    ext
    have hz : ((n - 1 : ℤ) : ZMod (p ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]; exact hdvd1
    simp only [Int.cast_sub, Int.cast_one, sub_eq_zero] at hz
    simpa [n] using hz
  · right
    have hcop : IsCoprime ((p : ℤ) ^ 2) (n - 1) := by
      refine IsCoprime.pow_left ?_
      rw [hp_prime_int.irreducible.coprime_iff_not_dvd]
      exact fun h1 => hnotboth ⟨h1, h2⟩
    have hdvd2 : (p : ℤ) ^ 2 ∣ n + 1 := by
      rw [Nat.cast_pow] at hdvd
      exact hcop.dvd_of_dvd_mul_left hdvd
    ext
    have hz : ((n + 1 : ℤ) : ZMod (p ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]; exact hdvd2
    simp only [Int.cast_add, Int.cast_one, add_eq_zero_iff_eq_neg] at hz
    simpa [n] using hz

private lemma zmod_sq_prod_units {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    [NeZero (p ^ 2)] :
    (∏ u : (ZMod (p ^ 2))ˣ, (u : ZMod (p ^ 2))) = -1 := by
  have h1ne : (1 : (ZMod (p ^ 2))ˣ) ≠ -1 := by
    intro h
    have hv : (1 : ZMod (p ^ 2)) = -1 := congrArg Units.val h
    have h2 : ((2 : ℕ) : ZMod (p ^ 2)) = 0 := by
      calc ((2 : ℕ) : ZMod (p ^ 2)) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by nth_rw 2 [hv]
        _ = 0 := by ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hle := Nat.le_of_dvd (by norm_num) h2
    nlinarith
  have hprod : ∏ u : (ZMod (p ^ 2))ˣ, u = -1 := by
    let S : Finset (ZMod (p ^ 2))ˣ := {1, -1}
    have hrest : ∏ u ∈ (Finset.univ \ S), u = 1 := by
      refine Finset.prod_involution (fun u _ => u⁻¹) ?_ ?_ ?_ ?_
      · intro u _; exact mul_inv_cancel u
      · intro u hu _ hinv
        have hsq : u * u = 1 := by
          calc u * u = u * u⁻¹ := by rw [hinv]
            _ = 1 := mul_inv_cancel u
        have hmem : u ∈ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          exact zmod_sq_units_sq_eq_one hp hp2 u hsq
        exact (Finset.mem_sdiff.mp hu).2 hmem
      · intro u hu
        rw [Finset.mem_sdiff] at hu ⊢
        refine ⟨Finset.mem_univ _, fun hmem => hu.2 ?_⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with h1 | h2
        · left; simpa using congrArg Inv.inv h1
        · right; simpa using congrArg Inv.inv h2
      · intro u _; exact inv_inv u
    have hsub : S ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hsub, hrest, one_mul]
    simp [S, h1ne]
  calc (∏ u : (ZMod (p ^ 2))ˣ, (u : ZMod (p ^ 2)))
      = ((∏ u : (ZMod (p ^ 2))ˣ, u : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) :=
          (map_prod (Units.coeHom (ZMod (p ^ 2))) (fun u => u) Finset.univ).symm
    _ = -1 := by rw [hprod]; simp

private lemma zmod_sq_sum_units {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    [NeZero (p ^ 2)] :
    (∑ u : (ZMod (p ^ 2))ˣ, (u : ZMod (p ^ 2))) = 0 := by
  set S : ZMod (p ^ 2) := ∑ u : (ZMod (p ^ 2))ˣ, (u : ZMod (p ^ 2))
  have hneg : S = -S := by
    have hbij : ∑ u : (ZMod (p ^ 2))ˣ, ((-u : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = S := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod (p ^ 2))ˣ) _ _ (fun _ => rfl)
    calc S = ∑ u : (ZMod (p ^ 2))ˣ, ((-u : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) := hbij.symm
      _ = ∑ u : (ZMod (p ^ 2))ˣ, -(u : ZMod (p ^ 2)) := by simp
      _ = -S := by rw [Finset.sum_neg_distrib]
  have h2S : (2 : ZMod (p ^ 2)) * S = 0 := by
    calc (2 : ZMod (p ^ 2)) * S = S + S := by ring
      _ = S + (-S) := by nth_rw 2 [hneg]
      _ = 0 := by ring
  have hcop : Nat.Coprime 2 (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd (by norm_num) hdvd; omega).symm
  have hunit : IsUnit (2 : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr hcop
  exact hunit.mul_right_eq_zero.mp h2S

private lemma index_bij_units {p : ℕ} (hp : p.Prime) (j : ℕ) [NeZero (p ^ 2)] :
    ∃ (f : ℕ × ℕ → (ZMod (p ^ 2))ˣ),
      (∀ x ∈ Finset.range p ×ˢ Finset.Ico 1 p,
        ((f x : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) =
          ((p * x.1 + x.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2))) ∧
      Set.InjOn f ((Finset.range p ×ˢ Finset.Ico 1 p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
      Set.MapsTo f ((Finset.range p ×ˢ Finset.Ico 1 p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
        ((Finset.univ : Finset (ZMod (p ^ 2))ˣ) : Set (ZMod (p ^ 2))ˣ) := by
  have hcop : ∀ x ∈ Finset.range p ×ˢ Finset.Ico 1 p,
      Nat.Coprime (p * x.1 + x.2 + p * (j + 1)) (p ^ 2) := by
    intro ⟨s, r⟩ hx
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hx
    refine Nat.Coprime.pow_right 2 ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : p ∣ p * s + p * (j + 1) := dvd_add (dvd_mul_right p s) (dvd_mul_right p (j + 1))
    have h2 : p ∣ r := by
      have := (Nat.dvd_add_iff_right h1).mpr (by
        rwa [show p * s + p * (j + 1) + r = p * s + r + p * (j + 1) by ring])
      exact this
    have := Nat.le_of_dvd (by omega) h2
    omega
  let f : ℕ × ℕ → (ZMod (p ^ 2))ˣ := fun x =>
    if hx : x ∈ Finset.range p ×ˢ Finset.Ico 1 p then
      ZMod.unitOfCoprime _ (hcop x hx)
    else 1
  refine ⟨f, ?_, ?_, fun _ _ => Finset.mem_univ _⟩
  · intro x hx
    simp only [f, dif_pos hx, ZMod.coe_unitOfCoprime]
  · intro ⟨s₁, r₁⟩ hx₁ ⟨s₂, r₂⟩ hx₂ hEq
    have hx₁' : (s₁, r₁) ∈ Finset.range p ×ˢ Finset.Ico 1 p := hx₁
    have hx₂' : (s₂, r₂) ∈ Finset.range p ×ˢ Finset.Ico 1 p := hx₂
    have hv := congrArg Units.val hEq
    simp only [f, dif_pos hx₁', dif_pos hx₂', ZMod.coe_unitOfCoprime] at hv
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hx₁' hx₂'
    have hsub : ((p * s₁ + r₁ : ℕ) : ZMod (p ^ 2)) = ((p * s₂ + r₂ : ℕ) : ZMod (p ^ 2)) := by
      have hv' : ((p * s₁ + r₁ : ℕ) : ZMod (p ^ 2)) + ((p * (j + 1) : ℕ) : ZMod (p ^ 2)) =
          ((p * s₂ + r₂ : ℕ) : ZMod (p ^ 2)) + ((p * (j + 1) : ℕ) : ZMod (p ^ 2)) := by
        simpa [Nat.cast_add] using hv
      exact add_right_cancel hv'
    have hlt1 : p * s₁ + r₁ < p ^ 2 := by nlinarith
    have hlt2 : p * s₂ + r₂ < p ^ 2 := by nlinarith
    have hval := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have hr : r₁ = r₂ := by
      have := congrArg (· % p) hval
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx₁'.2.2, Nat.mod_eq_of_lt hx₂'.2.2] at this
      exact this
    have hs : s₁ = s₂ := by nlinarith
    exact Prod.ext hs hr

private noncomputable def stepPolyG (p j : ℕ) : ℤ[X] :=
  - ∏ x ∈ Finset.range p ×ˢ Finset.Ico 1 p,
      (Polynomial.C ((p * x.1 + x.2 + p * (j + 1) : ℕ) : ℤ) + Polynomial.X)

private noncomputable def stepPolyF (p j : ℕ) : ℤ[X] :=
  (stepPolyG p j).comp (Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)

private lemma stepPolyF_eval (p j k : ℕ) :
    (stepPolyF p j).eval (k : ℤ) =
      - ∏ x ∈ Finset.range p ×ˢ Finset.Ico 1 p,
          ((p * x.1 + x.2 + p * (j + k * p + 1) : ℕ) : ℤ) := by
  unfold stepPolyF stepPolyG
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  push_cast
  ring

private lemma stepPolyG_coeff_zero_sub_one_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    ((p : ℤ) ^ 2) ∣ ((stepPolyG p j).coeff 0 - 1) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold stepPolyG
  rw [Polynomial.coeff_neg, prod_C_add_X_coeff_zero]
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_prod, Int.cast_natCast, Int.cast_one]
  obtain ⟨f, hfval, hfinj, hfmaps⟩ := index_bij_units hp j
  have hcard : (Finset.range p ×ˢ Finset.Ico 1 p).card =
      (Finset.univ : Finset (ZMod (p ^ 2))ˣ).card := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Ico, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by norm_num)]
    simp
  have hsurj : Set.SurjOn f ((Finset.range p ×ˢ Finset.Ico 1 p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      ((Finset.univ : Finset (ZMod (p ^ 2))ˣ) : Set (ZMod (p ^ 2))ˣ) :=
    Finset.surjOn_of_injOn_of_card_le f hfmaps hfinj (le_of_eq hcard.symm)
  have hprod :
      ∏ x ∈ Finset.range p ×ˢ Finset.Ico 1 p,
        ((p * x.1 + x.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2)) =
      ∏ u : (ZMod (p ^ 2))ˣ, (u : ZMod (p ^ 2)) := by
    refine Finset.prod_nbij f (fun x hx => hfmaps hx) hfinj hsurj ?_
    intro x hx
    exact (hfval x hx).symm
  rw [hprod, zmod_sq_prod_units hp hp2]
  ring

private lemma stepPolyG_coeff_one_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    ((p : ℤ) ^ 2) ∣ (stepPolyG p j).coeff 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold stepPolyG
  rw [Polynomial.coeff_neg, prod_C_add_X_coeff_one]
  simp only [Int.cast_neg, Int.cast_sum, Int.cast_prod, Int.cast_natCast]
  obtain ⟨f, hfval, hfinj, hfmaps⟩ := index_bij_units hp j
  have hcard : (Finset.range p ×ˢ Finset.Ico 1 p).card =
      (Finset.univ : Finset (ZMod (p ^ 2))ˣ).card := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Ico, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by norm_num)]
    simp
  have hsurj : Set.SurjOn f ((Finset.range p ×ˢ Finset.Ico 1 p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      ((Finset.univ : Finset (ZMod (p ^ 2))ˣ) : Set (ZMod (p ^ 2))ˣ) :=
    Finset.surjOn_of_injOn_of_card_le f hfmaps hfinj (le_of_eq hcard.symm)
  set I := Finset.range p ×ˢ Finset.Ico 1 p
  have hprod_all :
      ∏ y ∈ I, ((p * y.1 + y.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2)) = -1 := by
    rw [Finset.prod_nbij f (fun x hx => hfmaps hx) hfinj hsurj (fun x hx => (hfval x hx).symm)]
    exact zmod_sq_prod_units hp hp2
  have hterm : ∀ x ∈ I,
      ∏ y ∈ I.erase x, ((p * y.1 + y.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2)) =
        - (((f x)⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) := by
    intro x hx
    have hmul : ((f x : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
        ∏ y ∈ I.erase x, ((p * y.1 + y.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2)) = -1 := by
      rw [hfval x hx,
        Finset.mul_prod_erase I (fun y => ((p * y.1 + y.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2))) hx,
        hprod_all]
    calc ∏ y ∈ I.erase x, ((p * y.1 + y.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2))
        = (((f x)⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
            (((f x : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
              ∏ y ∈ I.erase x, ((p * y.1 + y.2 + p * (j + 1) : ℕ) : ZMod (p ^ 2))) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = (((f x)⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (-1) := by rw [hmul]
      _ = - (((f x)⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_neg]
  have hsum :
      ∑ x ∈ I, (((f x)⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) =
      ∑ u : (ZMod (p ^ 2))ˣ, ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) :=
    Finset.sum_nbij f hfmaps hfinj hsurj (fun _ _ => rfl)
  have hinv :
      ∑ u : (ZMod (p ^ 2))ˣ, ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) =
      ∑ u : (ZMod (p ^ 2))ˣ, (u : ZMod (p ^ 2)) :=
    Fintype.sum_equiv (Equiv.inv (ZMod (p ^ 2))ˣ) _ _ (fun _ => rfl)
  rw [hsum, hinv, zmod_sq_sum_units hp hp2]

private lemma stepPolyG_coeff_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    (p : ℤ) ∣ (stepPolyG p j).coeff 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmap : ((stepPolyG p j).coeff 2 : ZMod p) =
      ((stepPolyG p j).map (Int.castRingHom (ZMod p))).coeff 2 := by
    rw [Polynomial.coeff_map]; rfl
  rw [hmap]
  have hGmap : (stepPolyG p j).map (Int.castRingHom (ZMod p)) =
      - (∏ r ∈ Finset.Ico 1 p, (Polynomial.C (r : ZMod p) + Polynomial.X)) ^ p := by
    unfold stepPolyG
    rw [Polynomial.map_neg, Polynomial.map_prod, Finset.prod_product]
    congr 1
    have hinner : ∀ s ∈ Finset.range p,
        ∏ r ∈ Finset.Ico 1 p,
          Polynomial.map (Int.castRingHom (ZMod p))
            (Polynomial.C ((p * s + r + p * (j + 1) : ℕ) : ℤ) + Polynomial.X) =
        ∏ r ∈ Finset.Ico 1 p, (Polynomial.C (r : ZMod p) + Polynomial.X) := by
      intro s _
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
      congr 1
      congr 1
      simp [ZMod.natCast_self]
    rw [Finset.prod_congr rfl hinner, Finset.prod_const, Finset.card_range]
  rw [hGmap, Polynomial.coeff_neg]
  have hpow_coeff_two : ∀ Q : (ZMod p)[X], (Q ^ p).coeff 2 = 0 := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [add_pow_char, Polynomial.coeff_add, ih₁, ih₂, add_zero]
    | monomial n a =>
      rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
      split_ifs with hnp
      · exfalso
        have h2 : p ∣ 2 := ⟨n, by linarith⟩
        have := Nat.le_of_dvd (by norm_num) h2
        omega
      · rfl
  rw [hpow_coeff_two, neg_zero]

private lemma stepPolyF_coeff_dvd (p j d : ℕ) :
    (p : ℤ) ^ (2 * d) ∣ (stepPolyF p j).coeff d := by
  unfold stepPolyF
  rw [coeff_comp_C_mul_X, ← pow_mul]
  exact dvd_mul_left _ _

private lemma stepPolyF_coeff_zero_sub_one_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    (p : ℤ) ^ 2 ∣ ((stepPolyF p j).coeff 0 - 1) := by
  unfold stepPolyF
  rw [coeff_comp_C_mul_X, pow_zero, mul_one]
  exact stepPolyG_coeff_zero_sub_one_dvd hp hp2 j

private lemma stepPolyF_coeff_one_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    (p : ℤ) ^ 4 ∣ (stepPolyF p j).coeff 1 := by
  unfold stepPolyF
  rw [coeff_comp_C_mul_X, pow_one]
  have h1 := stepPolyG_coeff_one_dvd hp hp2 j
  have h4 : (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
  rw [h4]
  exact mul_dvd_mul h1 dvd_rfl

private lemma stepPolyF_coeff_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    (p : ℤ) ^ 5 ∣ (stepPolyF p j).coeff 2 := by
  unfold stepPolyF
  rw [coeff_comp_C_mul_X]
  have h2 := stepPolyG_coeff_two_dvd hp hp2 j
  have h5 : (p : ℤ) ^ 5 = (p : ℤ) * ((p : ℤ) ^ 2) ^ 2 := by ring
  rw [h5]
  exact mul_dvd_mul h2 dvd_rfl

/-! ### Part 4: Valuation of `deltaPow i (F - 1)` -/

private def wBound : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | i => 2 * i

private lemma deltaPow_stepPolyF_sub_one_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (j i k : ℕ) :
    (p : ℤ) ^ wBound i ∣ deltaPow i (fun t : ℕ => (stepPolyF p j).eval (t : ℤ) - 1) k := by
  set P : ℤ[X] := stepPolyF p j - 1
  have heval : (fun t : ℕ => (stepPolyF p j).eval (t : ℤ) - 1) =
      fun t : ℕ => ∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * (t : ℤ) ^ d := by
    ext t
    have h1 : (stepPolyF p j).eval (t : ℤ) - 1 = P.eval (t : ℤ) := by
      simp [P]
    rw [h1, Polynomial.eval_eq_sum_range]
  rw [heval, deltaPow_finset_sum]
  refine Finset.dvd_sum fun d _ => ?_
  rw [deltaPow_const_mul]
  by_cases hlt : d < i
  · rw [deltaPow_pow_eq_zero d i hlt k, mul_zero]
    exact dvd_zero _
  · have hge : i ≤ d := Nat.le_of_not_lt hlt
    refine dvd_mul_of_dvd_left ?_ _
    have hPd : ∀ m, P.coeff m = if m = 0 then (stepPolyF p j).coeff 0 - 1
        else (stepPolyF p j).coeff m := by
      intro m
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_one]
      split_ifs with hm <;> simp [hm]
    rw [hPd d]
    split_ifs with hd0
    · subst hd0
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [wBound] using stepPolyF_coeff_zero_sub_one_dvd hp hp2 j
    · have hwle : wBound i ≤ 2 * d ∨ (d = 1 ∧ i = 1) ∨ (d = 2 ∧ i = 2) := by
        cases i with
        | zero => left; simp [wBound]; omega
        | succ i' =>
          cases i' with
          | zero =>
            by_cases hd1 : d = 1
            · right; left; exact ⟨hd1, rfl⟩
            · left; simp [wBound]; omega
          | succ i'' =>
            cases i'' with
            | zero =>
              by_cases hd2 : d = 2
              · right; right; exact ⟨hd2, rfl⟩
              · left; simp [wBound]; omega
            | succ i''' =>
              left; simp [wBound]; omega
      rcases hwle with hle | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact dvd_trans (pow_dvd_pow (p : ℤ) hle) (stepPolyF_coeff_dvd p j d)
      · simpa [wBound] using stepPolyF_coeff_one_dvd hp hp2 j
      · simpa [wBound] using stepPolyF_coeff_two_dvd hp hp2 j

/-! ### Part 5: Valuation of `bigDPow p r (h p)` -/

private def phi (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => r + 2 + r / (p - 1)

private lemma wBound_add_phi_ge {p : ℕ} (hp2 : 2 < p) (r i : ℕ) (hi : i < r) :
    phi p r ≤ wBound i + phi p (r - 1 - i) := by
  have hp1 : 2 ≤ p - 1 := by omega
  cases r with
  | zero => omega
  | succ r' =>
    have hsub : r' + 1 - 1 - i = r' - i := by omega
    rw [hsub]
    simp only [phi]
    cases i with
    | zero =>
      simp only [wBound, Nat.sub_zero]
      cases r' with
      | zero => simp [phi]
      | succ r'' =>
        simp only [phi]
        have hdiv : (r'' + 1) / (p - 1) ≤ r'' / (p - 1) + 1 := by
          have := Nat.div_le_div_right (c := p - 1) (show r'' + 1 ≤ r'' + (p - 1) by omega)
          rwa [Nat.add_div_right _ (by omega)] at this
        omega
    | succ i' =>
      cases i' with
      | zero =>
        simp only [wBound]
        by_cases hr1 : r' = 1
        · subst hr1
          have h1 : 1 / (p - 1) = 0 := Nat.div_eq_of_lt (by omega)
          simp [phi, h1]
        · have hr2 : 2 ≤ r' := by omega
          obtain ⟨t, rfl⟩ : ∃ t, r' = t + 2 := ⟨r' - 2, by omega⟩
          have hts : t + 2 - 1 = t + 1 := by omega
          rw [hts]
          simp only [phi]
          have hdiv : (t + 2) / (p - 1) ≤ t / (p - 1) + 1 := by
            have := Nat.div_le_div_right (c := p - 1) (show t + 2 ≤ t + (p - 1) by omega)
            rwa [Nat.add_div_right _ (by omega)] at this
          omega
      | succ i'' =>
        cases i'' with
        | zero =>
          simp only [wBound]
          by_cases hr2 : r' = 2
          · subst hr2
            have h2 : 2 / (p - 1) ≤ 1 := by
              have := Nat.div_le_div_right (c := p - 1) (show 2 ≤ p - 1 by omega)
              rwa [Nat.div_self (by omega)] at this
            simp [phi]
            omega
          · have hr3 : 3 ≤ r' := by omega
            obtain ⟨t, rfl⟩ : ∃ t, r' = t + 3 := ⟨r' - 3, by omega⟩
            have hts : t + 3 - 2 = t + 1 := by omega
            rw [hts]
            simp only [phi]
            have hdiv : (t + 3) / (p - 1) ≤ t / (p - 1) + 2 := by
              have := Nat.div_le_div_right (c := p - 1)
                (show t + 3 ≤ t + 2 * (p - 1) by omega)
              rwa [Nat.add_mul_div_right _ _ (by omega)] at this
            omega
        | succ i''' =>
          set m := i''' + 3
          have hm : 3 ≤ m := by omega
          have hwm : wBound m = 2 * m := rfl
          rw [hwm]
          by_cases hrm : r' = m
          · subst hrm
            simp only [Nat.sub_self, add_zero, phi]
            have hdiv : m / (p - 1) ≤ m / 2 := Nat.div_le_div_left hp1 (by norm_num)
            omega
          · have hgt : m + 1 ≤ r' := by omega
            obtain ⟨t, rfl⟩ : ∃ t, r' = t + m + 1 := ⟨r' - m - 1, by omega⟩
            have hts : t + m + 1 - m = t + 1 := by omega
            rw [hts]
            simp only [phi]
            have hdiv : (t + m + 1) / (p - 1) ≤ t / (p - 1) + (m - 1) := by
              have hle : t + m + 1 ≤ t + (m - 1) * (p - 1) := by
                have hmul : (m - 1) * 2 ≤ (m - 1) * (p - 1) := Nat.mul_le_mul_left _ hp1
                omega
              have := Nat.div_le_div_right (c := p - 1) hle
              rwa [Nat.add_mul_div_right _ _ (by omega)] at this
            omega

private lemma bigDPow_h_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    ∀ r k : ℕ, (p : ℤ) ^ phi p r ∣ deltaPow r (fun t => h p (j + t * p)) k := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k
    cases r with
    | zero => simp [phi]
    | succ r' =>
      set u : ℕ → ℤ := fun t => h p (j + t * p)
      have hdel_u : delta u = fun t : ℕ => ((stepPolyF p j).eval (t : ℤ) - 1) * u t := by
        ext t
        simp only [delta, u]
        have hstep : j + (t + 1) * p = (j + t * p) + p := by ring
        rw [hstep, h_add_p p (j + t * p) hp.pos, stepPolyF_eval]
        ring
      have hrewrite : deltaPow (r' + 1) u k =
          deltaPow r' (fun t : ℕ => ((stepPolyF p j).eval (t : ℤ) - 1) * u t) k := by
        rw [deltaPow_add, ← hdel_u]
        rfl
      rw [hrewrite, deltaPow_mul]
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      have h1 := deltaPow_stepPolyF_sub_one_dvd hp hp2 j i k
      have h2 := ih (r' - i) (by omega) (k + i)
      have hmul : (p : ℤ) ^ (wBound i + phi p (r' - i)) ∣
          deltaPow i (fun t : ℕ => (stepPolyF p j).eval (t : ℤ) - 1) k *
            deltaPow (r' - i) u (k + i) := by
        rw [pow_add]
        exact mul_dvd_mul h1 h2
      have hle : phi p (r' + 1) ≤ wBound i + phi p (r' - i) := by
        have := wBound_add_phi_ge hp2 (r' + 1) i hi
        simpa using this
      have hterm : (p : ℤ) ^ phi p (r' + 1) ∣
          deltaPow i (fun t : ℕ => (stepPolyF p j).eval (t : ℤ) - 1) k *
            deltaPow (r' - i) u (k + i) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hle) hmul
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hterm _

private lemma bigDPow_h_dvd_all {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (r j : ℕ) :
    (p : ℤ) ^ phi p r ∣ bigDPow p r (h p) j := by
  have := bigDPow_h_dvd hp hp2 j r 0
  rwa [← bigDPow_eq_deltaPow_subseq p r (h p) j 0, zero_mul, add_zero] at this

/-! ### Part 6: Main induction on `(n, r)` for `deltaPow n (bigDPow p r (h p))` -/

private def psi (p n r : ℕ) : ℕ := (n + p * r - 1) / (p - 1)

private lemma deltaPow_bigDPow_h_dvd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∀ n r j : ℕ, (p : ℤ) ^ psi p n r ∣ deltaPow n (bigDPow p r (h p)) j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r j
    by_cases hlt : n < p
    · cases r with
      | zero =>
        have hpsi : psi p n 0 = 0 := by
          unfold psi
          exact Nat.div_eq_of_lt (by omega)
        rw [hpsi, pow_zero]
        exact one_dvd _
      | succ r' =>
        have hle : psi p n (r' + 1) ≤ phi p (r' + 1) := by
          simp only [psi, phi]
          have hnum : n + p * (r' + 1) - 1 ≤ r' + (r' + 2) * (p - 1) := by
            have h1 : p * (r' + 1) = (r' + 1) * (p - 1) + (r' + 1) := by
              zify [show 1 ≤ p by omega]; ring
            have h2 : (r' + 2) * (p - 1) = (r' + 1) * (p - 1) + (p - 1) := by ring
            omega
          have hdiv := Nat.div_le_div_right (c := p - 1) hnum
          rw [Nat.add_mul_div_right _ _ (by omega)] at hdiv
          omega
        have hdvd := deltaPow_dvd n ((p : ℤ) ^ phi p (r' + 1)) (bigDPow p (r' + 1) (h p))
          (bigDPow_h_dvd_all hp hp2 (r' + 1)) j
        exact dvd_trans (pow_dvd_pow (p : ℤ) hle) hdvd
    · have hge : p ≤ n := Nat.le_of_not_lt hlt
      have hdecomp : deltaPow n (bigDPow p r (h p)) j =
          deltaPow (n - p) (deltaPow p (bigDPow p r (h p))) j := by
        rw [← deltaPow_add, Nat.sub_add_cancel hge]
      rw [hdecomp]
      have hinner : deltaPow p (bigDPow p r (h p)) =
          fun x => bigDPow p (r + 1) (h p) x -
            ∑ i ∈ Finset.Ico 1 p, (p.choose i : ℤ) * deltaPow i (bigDPow p r (h p)) x := by
        ext x
        exact deltaPow_p_eq p (by omega) (bigDPow p r (h p)) x
      rw [hinner, deltaPow_sub_fun, deltaPow_finset_sum]
      refine dvd_sub ?_ ?_
      · have h1 := ih (n - p) (by omega) (r + 1) j
        have hpsi_eq : psi p (n - p) (r + 1) = psi p n r := by
          unfold psi
          congr 1
          rw [Nat.mul_add, mul_one]
          omega
        rwa [hpsi_eq] at h1
      · refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [deltaPow_const_mul, ← deltaPow_add]
        have hch : (p : ℤ) ∣ (p.choose i : ℤ) :=
          Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) hi.2)
        have h2 := ih (n - p + i) (by omega) r j
        have hmul : (p : ℤ) ^ (1 + psi p (n - p + i) r) ∣
            (p.choose i : ℤ) * deltaPow (n - p + i) (bigDPow p r (h p)) j := by
          rw [pow_add, pow_one]
          exact mul_dvd_mul hch h2
        have hle : psi p n r ≤ 1 + psi p (n - p + i) r := by
          unfold psi
          have hnum : n + p * r - 1 ≤ (n - p + i + p * r - 1) + (p - 1) := by omega
          have := Nat.div_le_div_right (c := p - 1) hnum
          rw [Nat.add_div_right _ (by omega)] at this
          omega
        exact dvd_trans (pow_dvd_pow (p : ℤ) hle) hmul

end OMA.S_mo_510730_Proof

theorem OMA.solution : type_of% @OMA.S_mo_510730.main := by
  intro p m hp hp2 hm
  have hrel : OMA.S_mo_510730.a p m =
      - OMA.S_mo_510730_Proof.deltaPow (m - 1) (OMA.S_mo_510730_Proof.h p) 0 := by
    rw [OMA.S_mo_510730_Proof.deltaPow_eq_sum]
    unfold OMA.S_mo_510730.a
    rw [← Finset.sum_neg_distrib]
    have hrange : m - 1 + 1 = m := by omega
    rw [hrange]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [OMA.S_mo_510730_Proof.h, OMA.S_mo_510730_Proof.q, zero_add]
    have hsign : (-1 : ℤ) ^ (m + (j + 1) / p + j) =
        - ((-1 : ℤ) ^ (m - 1 - j) * (-1 : ℤ) ^ ((j + 1) / p)) := by
      have hexp : m + (j + 1) / p + j = (m - 1 - j) + (j + 1) / p + 1 + 2 * j := by omega
      rw [hexp, pow_add, pow_add, pow_add, pow_one, pow_mul]
      norm_num
    rw [hsign]
    ring
  rw [hrel, dvd_neg]
  have hdvd := OMA.S_mo_510730_Proof.deltaPow_bigDPow_h_dvd hp hp2 (m - 1) 0 0
  have hpsi : OMA.S_mo_510730_Proof.psi p (m - 1) 0 = (m - 2) / (p - 1) := by
    unfold OMA.S_mo_510730_Proof.psi
    congr 1
  simpa [OMA.S_mo_510730_Proof.bigDPow, hpsi] using hdvd
