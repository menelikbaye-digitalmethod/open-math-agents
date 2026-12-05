import OMAStatements.S_oeis_a352700

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Polynomial PowerSeries

namespace OMA_A352700

noncomputable section

open OMA.S_oeis_a352700

/-! ### Part 1: Forward finite differences and unified binomial identity -/

private def delta {R : Type*} [AddCommGroup R] : ℕ → (ℕ → R) → ℕ → R
  | 0, f, m => f m
  | k + 1, f, m => delta k f (m + 1) - delta k f m

private lemma delta_succ_left {R : Type*} [AddCommGroup R] (k : ℕ) (f : ℕ → R) (m : ℕ) :
    delta (k + 1) f m = delta k (fun n => f (n + 1) - f n) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [delta, ih (m + 1), ih m]
    rfl

private lemma delta_add {R : Type*} [AddCommGroup R] (k : ℕ) (f g : ℕ → R) (m : ℕ) :
    delta k (fun n => f n + g n) m = delta k f m + delta k g m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [delta, ih]; abel

private lemma delta_sum {R ι : Type*} [AddCommGroup R] (k : ℕ) (s : Finset ι)
    (f : ι → ℕ → R) (m : ℕ) :
    delta k (fun n => ∑ i ∈ s, f i n) m = ∑ i ∈ s, delta k (f i) m := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction k generalizing m with
    | zero => rfl
    | succ k ih => simp [delta, ih]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, delta_add, ih]

private lemma delta_const_mul {R : Type*} [Ring R] (k : ℕ) (c : R) (f : ℕ → R) (m : ℕ) :
    delta k (fun n => c * f n) m = c * delta k f m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [delta, ih, mul_sub]

private lemma delta_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (k : ℕ)
    (f : ℕ → R) (m : ℕ) :
    φ (delta k f m) = delta k (fun n => φ (f n)) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [delta, map_sub, ih]

private lemma delta_coeff {R : Type*} [Ring R] (k : ℕ) (f : ℕ → Polynomial R) (m t : ℕ) :
    (delta k f m).coeff t = delta k (fun n => (f n).coeff t) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [delta, Polynomial.coeff_sub, ih]

private lemma delta_eq_sum {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) (m : ℕ) :
    delta k f m = ∑ i ∈ Finset.range (k + 1),
      (-1 : R) ^ (k - i) * (k.choose i : R) * f (m + i) := by
  induction k generalizing m with
  | zero => simp [delta]
  | succ k ih =>
    rw [delta, ih (m + 1), ih m]
    have h1 : ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - i) * (k.choose i : R) * f (m + 1 + i) =
        ∑ j ∈ Finset.Ico 1 (k + 2),
        (-1 : R) ^ (k + 1 - j) * (k.choose (j - 1) : R) * f (m + j) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have : k + 2 - 1 = k + 1 := by omega
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub1 : k + 1 - (1 + i) = k - i := by omega
      have hsub2 : 1 + i - 1 = i := by omega
      have hadd : m + (1 + i) = m + 1 + i := by omega
      rw [hsub1, hsub2, hadd]
    rw [h1]
    have hsplit1 : ∑ j ∈ Finset.range (k + 2),
        (-1 : R) ^ (k + 1 - j) * ((k + 1).choose j : R) * f (m + j) =
        (-1 : R) ^ (k + 1) * f m +
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : R) ^ (k + 1 - j) * ((k + 1).choose j : R) * f (m + j) +
        f (m + (k + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, Nat.add_zero,
        Nat.choose_self, Nat.sub_self, pow_zero, one_mul]
      rw [Finset.sum_Ico_eq_sum_range]
      have : k + 1 - 1 = k := by omega
      rw [this]
      have hcongr : ∑ x ∈ Finset.range k,
          (-1 : R) ^ (k + 1 - (1 + x)) * ((k + 1).choose (1 + x) : R) * f (m + (1 + x)) =
          ∑ x ∈ Finset.range k,
          (-1 : R) ^ (k + 1 - (x + 1)) * ((k + 1).choose (x + 1) : R) * f (m + (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.add_comm 1 x]
      rw [hcongr]
      ring
    rw [hsplit1]
    have hA : ∑ j ∈ Finset.Ico 1 (k + 2),
        (-1 : R) ^ (k + 1 - j) * (k.choose (j - 1) : R) * f (m + j) =
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : R) ^ (k + 1 - j) * (k.choose (j - 1) : R) * f (m + j) +
        f (m + (k + 1)) := by
      rw [Finset.sum_Ico_succ_top (by omega)]
      simp
    have hB : ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - i) * (k.choose i : R) * f (m + i) =
        (-1 : R) ^ k * f m +
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : R) ^ (k - j) * (k.choose j : R) * f (m + j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, Nat.add_zero]
      rw [Finset.sum_Ico_eq_sum_range]
      have : k + 1 - 1 = k := by omega
      rw [this]
      have hcongr : ∑ x ∈ Finset.range k,
          (-1 : R) ^ (k - (1 + x)) * (k.choose (1 + x) : R) * f (m + (1 + x)) =
          ∑ x ∈ Finset.range k,
          (-1 : R) ^ (k - (x + 1)) * (k.choose (x + 1) : R) * f (m + (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.add_comm 1 x]
      rw [hcongr, add_comm]
    rw [hA, hB]
    have hmid : ∑ j ∈ Finset.Ico 1 (k + 1),
        (-1 : R) ^ (k + 1 - j) * (k.choose (j - 1) : R) * f (m + j) -
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : R) ^ (k - j) * (k.choose j : R) * f (m + j) =
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : R) ^ (k + 1 - j) * ((k + 1).choose j : R) * f (m + j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1' : k + 1 - (j' + 1) = k - j' := by omega
      have h2' : k - j' = (k - (j' + 1)) + 1 := by omega
      rw [h1', Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, h2', pow_succ]
      ring
    have hpow : (-1 : R) ^ (k + 1) = -((-1 : R) ^ k) := by rw [pow_succ]; ring
    rw [hpow, ← hmid]
    ring

private lemma delta_mul {R : Type*} [CommRing R] (k : ℕ) (g h : ℕ → R) (m : ℕ) :
    delta k (fun n => g n * h n) m =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : R) * delta i g m * delta (k - i) h (m + i) := by
  induction k generalizing g h m with
  | zero => simp [delta]
  | succ k ih =>
    rw [delta_succ_left]
    have hdecomp : (fun n => g (n + 1) * h (n + 1) - g n * h n) =
        (fun n => (g (n + 1) - g n) * h (n + 1) + g n * (h (n + 1) - h n)) := by
      funext n; ring
    rw [hdecomp, delta_add, ih (fun n => g (n + 1) - g n) (fun n => h (n + 1)) m,
      ih g (fun n => h (n + 1) - h n) m]
    have hshift : ∀ r (f' : ℕ → R) n, delta r (fun t => f' (t + 1)) n = delta r f' (n + 1) := by
      intro r f'
      induction r with
      | zero => intro n; rfl
      | succ r ihr => intro n; simp only [delta, ihr]
    have hA : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : R) * delta i (fun n => g (n + 1) - g n) m *
          delta (k - i) (fun n => h (n + 1)) (m + i) =
        ∑ j ∈ Finset.Ico 1 (k + 2),
          (k.choose (j - 1) : R) * delta j g m * delta (k + 1 - j) h (m + j) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have : k + 2 - 1 = k + 1 := by omega
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← delta_succ_left, hshift]
      have h1 : 1 + i = i + 1 := by omega
      rw [h1, Nat.add_sub_cancel, show k + 1 - (i + 1) = k - i by omega,
        show m + (i + 1) = m + i + 1 by omega]
    have hB : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : R) * delta i g m *
          delta (k - i) (fun n => h (n + 1) - h n) (m + i) =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : R) * delta i g m * delta (k + 1 - i) h (m + i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [← delta_succ_left]
      have : k - i + 1 = k + 1 - i := by omega
      rw [this]
    rw [hA, hB]
    rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.sum_range_succ' (fun i => (k.choose i : R) * delta i g m * delta (k + 1 - i) h (m + i)) k]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_zero,
      Nat.choose_self, Nat.sub_self, Nat.add_sub_cancel]
    have hIco : ∑ x ∈ Finset.range k,
        (k.choose (x + 1) : R) * delta (x + 1) g m * delta (k + 1 - (x + 1)) h (m + (x + 1)) =
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (k.choose j : R) * delta j g m * delta (k + 1 - j) h (m + j) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have : k + 1 - 1 = k := by omega
      rw [this]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.add_comm 1 x]
    have hIco2 : ∑ x ∈ Finset.range k,
        ((k + 1).choose (x + 1) : R) * delta (x + 1) g m *
          delta (k + 1 - (x + 1)) h (m + (x + 1)) =
        ∑ j ∈ Finset.Ico 1 (k + 1),
          ((k + 1).choose j : R) * delta j g m * delta (k + 1 - j) h (m + j) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have : k + 1 - 1 = k := by omega
      rw [this]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.add_comm 1 x]
    rw [hIco, hIco2]
    have hcomb : ∑ j ∈ Finset.Ico 1 (k + 1),
        (k.choose (j - 1) : R) * delta j g m * delta (k + 1 - j) h (m + j) +
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (k.choose j : R) * delta j g m * delta (k + 1 - j) h (m + j) =
        ∑ j ∈ Finset.Ico 1 (k + 1),
          ((k + 1).choose j : R) * delta j g m * delta (k + 1 - j) h (m + j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [← hcomb]
    ring

private lemma delta_const_mul_pow {R : Type*} [CommRing R] (r : ℕ) (c a : R) (m : ℕ) :
    delta r (fun n => c * a ^ n) m = c * a ^ m * (a - 1) ^ r := by
  induction r generalizing m with
  | zero => simp [delta]
  | succ r ih =>
    rw [delta, ih (m + 1), ih m, pow_succ, pow_succ]
    ring

private lemma delta_nat_pow_eq_zero :
    ∀ (i k m : ℕ), k < i → delta i (fun n : ℕ => (n : ℚ) ^ k) m = 0 := by
  intro i
  induction i with
  | zero => intro k m hk; omega
  | succ i ih =>
    intro k m hk
    rw [delta_succ_left]
    have hsub : (fun n : ℕ => ((n + 1 : ℕ) : ℚ) ^ k - (n : ℚ) ^ k) =
        (fun n : ℕ => ∑ j ∈ Finset.range k, (k.choose j : ℚ) * (n : ℚ) ^ j) := by
      funext n
      rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsub, delta_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [delta_const_mul, ih j m (by omega), mul_zero]

private lemma delta_eval_poly_eq_zero (i : ℕ) (Q : Polynomial ℚ) (hQ : ∀ k, i ≤ k → Q.coeff k = 0)
    (m : ℕ) :
    delta i (fun n : ℕ => Q.eval (n : ℚ)) m = 0 := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    clear hQ
    simp only [Polynomial.eval_zero]
    induction i generalizing m with
    | zero => rfl
    | succ i ih => simp [delta, ih]
  · have hdeg : Q.natDegree < i := by
      by_contra hle
      have hge : i ≤ Q.natDegree := by omega
      have hne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      exact hne (hQ Q.natDegree hge)
    have heval : (fun n : ℕ => Q.eval (n : ℚ)) =
        (fun n : ℕ => ∑ k ∈ Finset.range i, Q.coeff k * (n : ℚ) ^ k) := by
      funext n
      exact Polynomial.eval_eq_sum_range' hdeg (n : ℚ)
    rw [heval, delta_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [delta_const_mul, delta_nat_pow_eq_zero i k m hk, mul_zero]

private def fallPoly (j : ℕ) : Polynomial ℚ :=
  ∏ t ∈ Finset.range j, (Polynomial.X - Polynomial.C (t : ℚ))

private lemma fallPoly_eval (j n : ℕ) :
    (fallPoly j).eval (n : ℚ) = (n.descFactorial j : ℚ) := by
  induction j with
  | zero => simp [fallPoly]
  | succ j ih =>
    rw [fallPoly, Finset.prod_range_succ, ← fallPoly, Polynomial.eval_mul, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases h : j ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
    · have h0 : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h1 : n - j = 0 := by omega
      rw [h0, h1]
      simp

private lemma fallPoly_natDegree_le (j : ℕ) : (fallPoly j).natDegree ≤ j := by
  induction j with
  | zero => simp [fallPoly]
  | succ j ih =>
    rw [fallPoly, Finset.prod_range_succ, ← fallPoly]
    calc ((fallPoly j) * (Polynomial.X - Polynomial.C (j : ℚ))).natDegree
        ≤ (fallPoly j).natDegree + (Polynomial.X - Polynomial.C (j : ℚ)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ j + 1 := by
          have h1 : (Polynomial.X - Polynomial.C (j : ℚ)).natDegree ≤ 1 := by
            simpa using Polynomial.natDegree_X_sub_C_le (j : ℚ)
          omega

private lemma delta_choose_quad_zero (p r j i : ℕ) (hij : 2 * j < i) :
    delta i (fun m : ℕ => ((r * m ^ 2).choose j : ZMod p)) 0 = 0 := by
  have hint : delta i (fun m : ℕ => ((r * m ^ 2).choose j : ℤ)) 0 = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero]
    change (Int.castRingHom ℚ) (delta i (fun m : ℕ => ((r * m ^ 2).choose j : ℤ)) 0) = 0
    rw [delta_map]
    let Q : Polynomial ℚ :=
      Polynomial.C ((j.factorial : ℚ)⁻¹) *
        (fallPoly j).comp (Polynomial.C (r : ℚ) * Polynomial.X ^ 2)
    have hfun : (fun m : ℕ => (Int.castRingHom ℚ) ((r * m ^ 2).choose j : ℤ)) =
        (fun m : ℕ => Q.eval (m : ℚ)) := by
      funext m
      change (((r * m ^ 2).choose j : ℤ) : ℚ) = Q.eval (m : ℚ)
      simp only [Q, Int.cast_natCast, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
      have hrm : (r : ℚ) * (m : ℚ) ^ 2 = ((r * m ^ 2 : ℕ) : ℚ) := by push_cast; ring
      rw [hrm, fallPoly_eval]
      have hfac := Nat.descFactorial_eq_factorial_mul_choose (r * m ^ 2) j
      have hfacQ : ((r * m ^ 2).descFactorial j : ℚ) =
          (j.factorial : ℚ) * ((r * m ^ 2).choose j : ℚ) := by
        exact_mod_cast hfac
      have hne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [hfacQ]
      field_simp [hne]
    rw [hfun]
    apply delta_eval_poly_eq_zero i Q
    intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg1 : ((fallPoly j).comp (Polynomial.C (r : ℚ) * Polynomial.X ^ 2)).natDegree ≤
        2 * j := by
      calc ((fallPoly j).comp (Polynomial.C (r : ℚ) * Polynomial.X ^ 2)).natDegree
          ≤ (fallPoly j).natDegree * (Polynomial.C (r : ℚ) * Polynomial.X ^ 2).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ j * 2 := by
            apply Nat.mul_le_mul (fallPoly_natDegree_le j)
            calc (Polynomial.C (r : ℚ) * Polynomial.X ^ 2).natDegree
                ≤ (Polynomial.C (r : ℚ)).natDegree + (Polynomial.X ^ 2 : Polynomial ℚ).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + 2 := by simp
              _ = 2 := by omega
        _ = 2 * j := by ring
    have hdegQ : Q.natDegree ≤ 2 * j := by
      change (Polynomial.C ((j.factorial : ℚ)⁻¹) *
        (fallPoly j).comp (Polynomial.C (r : ℚ) * Polynomial.X ^ 2)).natDegree ≤ 2 * j
      have hC : (Polynomial.C ((j.factorial : ℚ)⁻¹)).natDegree = 0 := Polynomial.natDegree_C _
      have hm := Polynomial.natDegree_mul_le (p := Polynomial.C ((j.factorial : ℚ)⁻¹))
        (q := (fallPoly j).comp (Polynomial.C (r : ℚ) * Polynomial.X ^ 2))
      omega
    omega
  have hcast := congrArg (Int.castRingHom (ZMod p)) hint
  rw [map_zero, delta_map] at hcast
  simpa using hcast

private lemma coeff_one_add_X_pow_d_pow {R : Type*} [CommRing R] (d N t : ℕ) (hd : 0 < d) :
    ((1 + (Polynomial.X : Polynomial R) ^ d) ^ N).coeff t =
      if d ∣ t then (N.choose (t / d) : R) else 0 := by
  rw [add_comm 1, add_pow]
  simp only [one_pow, mul_one, ← pow_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
  split_ifs with hdiv
  · obtain ⟨j, rfl⟩ := hdiv
    have htd : d * j / d = j := Nat.mul_div_cancel_left j hd
    rw [htd]
    by_cases hj : j ≤ N
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have : d * j ≠ d * i := fun h => hij (Nat.eq_of_mul_eq_mul_left hd h).symm
        simp [this]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have : d * j ≠ d * i := fun h => by
        have := Nat.eq_of_mul_eq_mul_left hd h
        omega
      simp [this]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : t ≠ d * i := fun h => hdiv ⟨i, h⟩
    simp [this]

private lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (N t : ℕ) :
    ((1 + (Polynomial.X : Polynomial R)) ^ N).coeff t = (N.choose t : R) := by
  simpa using coeff_one_add_X_pow_d_pow (R := R) 1 N t Nat.one_pos

private lemma sum_choose_quad_mod (p d r b c k : ℕ) (hd : 3 ≤ d)
    (hpow : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ d) = 1 + Polynomial.X ^ d) :
    ∑ m ∈ Finset.range (k + 1),
      (-1 : ZMod p) ^ (k - m) * (k.choose m : ZMod p) *
        ((d * r * m ^ 2 + b * m + c).choose k : ZMod p) = (b : ZMod p) ^ k := by
  let G : ℕ → Polynomial (ZMod p) := fun m => (1 + Polynomial.X ^ d) ^ (r * m ^ 2)
  let H : ℕ → Polynomial (ZMod p) := fun m => (1 + Polynomial.X) ^ c * ((1 + Polynomial.X) ^ b) ^ m
  have hGH : ∀ m, G m * H m = (1 + Polynomial.X) ^ (d * r * m ^ 2 + b * m + c) := by
    intro m
    simp only [G, H]
    rw [← hpow, ← pow_mul, ← pow_mul]
    rw [show d * (r * m ^ 2) = d * r * m ^ 2 by ring]
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hLHS : ∑ m ∈ Finset.range (k + 1),
      (-1 : ZMod p) ^ (k - m) * (k.choose m : ZMod p) *
        ((d * r * m ^ 2 + b * m + c).choose k : ZMod p) =
      (delta k (fun m => G m * H m) 0).coeff k := by
    rw [delta_coeff, delta_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.zero_add, hGH, coeff_one_add_X_pow]
  rw [hLHS, delta_mul, Polynomial.finsetSum_coeff]
  have hGzero : ∀ i t, 1 ≤ i → t ≤ i → (delta i G 0).coeff t = 0 := by
    intro i t hi hti
    rw [delta_coeff]
    have hcoeff : (fun m => (G m).coeff t) =
        fun m => if d ∣ t then ((r * m ^ 2).choose (t / d) : ZMod p) else 0 := by
      funext m
      exact coeff_one_add_X_pow_d_pow d (r * m ^ 2) t (by omega)
    rw [hcoeff]
    by_cases hdiv : d ∣ t
    · simp only [hdiv, ↓reduceIte]
      apply delta_choose_quad_zero p r (t / d) i
      obtain ⟨j, rfl⟩ := hdiv
      have htd : d * j / d = j := Nat.mul_div_cancel_left j (by omega)
      rw [htd]
      have h3j : 3 * j ≤ d * j := Nat.mul_le_mul_right j hd
      omega
    · simp only [hdiv, ↓reduceIte]
      have hconst : ∀ n m, delta n (fun _ => (0 : ZMod p)) m = 0 := by
        intro n
        induction n with
        | zero => intro m; rfl
        | succ n ihn => intro m; simp [delta, ihn]
      exact hconst i 0
  have hHvanish : ∀ q i s, s < q → (delta q H i).coeff s = 0 := by
    intro q i s hsq
    have hH : delta q H i = H i * ((1 + Polynomial.X) ^ b - 1) ^ q := by
      simpa [H] using delta_const_mul_pow q ((1 + Polynomial.X : Polynomial (ZMod p)) ^ c)
        ((1 + Polynomial.X) ^ b) i
    rw [hH]
    have hdvd1 : (Polynomial.X : Polynomial (ZMod p)) ∣ (1 + Polynomial.X) ^ b - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, coeff_one_add_X_pow]
      simp
    obtain ⟨Q, hQ⟩ := hdvd1
    rw [hQ, mul_pow, show H i * (Polynomial.X ^ q * Q ^ q) = Polynomial.X ^ q * (H i * Q ^ q) by ring]
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬ q ≤ s by omega]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_zero]
    have hG0 : delta 0 G 0 = 1 := by simp [delta, G]
    have hH0 : delta k H 0 = (1 + Polynomial.X) ^ c * ((1 + Polynomial.X) ^ b - 1) ^ k := by
      simpa [H] using delta_const_mul_pow k ((1 + Polynomial.X : Polynomial (ZMod p)) ^ c)
        ((1 + Polynomial.X) ^ b) 0
    rw [hG0, one_mul, hH0]
    have hdvd1 : (Polynomial.X : Polynomial (ZMod p)) ∣ (1 + Polynomial.X) ^ b - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, coeff_one_add_X_pow]
      simp
    obtain ⟨Q, hQ⟩ := hdvd1
    have hQ0 : Q.coeff 0 = (b : ZMod p) := by
      have h1 := congrArg (fun P => P.coeff 1) hQ
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, coeff_one_add_X_pow] at h1
      simp only [Nat.choose_one_right, Polynomial.coeff_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        sub_zero] at h1
      exact h1.symm
    rw [hQ, mul_pow,
      show (1 + Polynomial.X) ^ c * (Polynomial.X ^ k * Q ^ k) =
        Polynomial.X ^ k * ((1 + Polynomial.X) ^ c * Q ^ k) by ring]
    rw [Polynomial.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, add_zero, one_pow, one_mul]
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0]
  · intro i hi hi0
    rw [Finset.mem_range] at hi
    rw [Nat.zero_add, mul_assoc, Polynomial.coeff_natCast_mul, Polynomial.coeff_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hxi : x.1 ≤ i
    · rw [hGzero i x.1 (by omega) hxi, zero_mul]
    · rw [hHvanish (k - i) i x.2 (by omega), mul_zero]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))

/-! ### Part 2: Lucas's theorem mod 2 and mod 3 and congruences for c(n) -/

private def c (n : ℕ) : ℕ := ((n + 1) * (2 * n + 1)).choose n / (2 * n + 1)

private lemma succ_mul_choose_eq' : ∀ n k : ℕ,
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have h1 : (n + 1) * n.choose (k + 1) = (n + 1).choose (k + 2) * (k + 2) :=
      succ_mul_choose_eq' n (k + 1)
    have h2 : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
      succ_mul_choose_eq' n k
    have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
    have h4 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
      Nat.choose_succ_succ (n + 1) (k + 1)
    change (n + 2) * (n + 1).choose (k + 1) = (n + 2).choose (k + 2) * (k + 2)
    calc (n + 2) * (n + 1).choose (k + 1)
        = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by ring
      _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by
          rw [h3]; ring
      _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
            (n + 1).choose (k + 1) := by rw [h1, h2]
      _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring
      _ = (n + 2).choose (k + 2) * (k + 2) := by rw [← h4]

private lemma mul_c_eq_choose (n : ℕ) :
    (2 * n + 1) * c n = ((n + 1) * (2 * n + 1)).choose n := by
  unfold c
  refine Nat.mul_div_cancel' ?_
  cases n with
  | zero => simp
  | succ m =>
    have h := succ_mul_choose_eq' ((m + 1 + 1) * (2 * (m + 1) + 1) - 1) m
    have hpos : 1 ≤ (m + 1 + 1) * (2 * (m + 1) + 1) := by nlinarith
    rw [Nat.sub_add_cancel hpos] at h
    have hdvd : (2 * (m + 1) + 1) ∣ (m + 1) * ((m + 1 + 1) * (2 * (m + 1) + 1)).choose (m + 1) := by
      rw [mul_comm (m + 1), ← h]
      exact ⟨(m + 1 + 1) * ((m + 1 + 1) * (2 * (m + 1) + 1) - 1).choose m, by ring⟩
    have hcop : Nat.Coprime (2 * (m + 1) + 1) (m + 1) := by
      rw [Nat.coprime_comm]
      have : 2 * (m + 1) + 1 = (m + 1) * 2 + 1 := by ring
      rw [this]
      simp
    exact hcop.dvd_of_dvd_mul_left hdvd

private lemma n_mul_c_eq (n : ℕ) (hn : 1 ≤ n) :
    n * c n = (n + 1) * ((n + 1) * (2 * n + 1) - 1).choose (n - 1) := by
  have h1 : (2 * n + 1) * (n * c n) =
      (2 * n + 1) * ((n + 1) * ((n + 1) * (2 * n + 1) - 1).choose (n - 1)) := by
    calc (2 * n + 1) * (n * c n)
        = n * ((2 * n + 1) * c n) := by ring
      _ = n * ((n + 1) * (2 * n + 1)).choose n := by rw [mul_c_eq_choose]
      _ = ((n + 1) * (2 * n + 1)) * ((n + 1) * (2 * n + 1) - 1).choose (n - 1) := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have h := succ_mul_choose_eq' ((m + 1 + 1) * (2 * (m + 1) + 1) - 1) m
          have hpos : 1 ≤ (m + 1 + 1) * (2 * (m + 1) + 1) := by nlinarith
          rw [Nat.sub_add_cancel hpos] at h
          simp only [Nat.add_sub_cancel]
          linarith
      _ = (2 * n + 1) * ((n + 1) * ((n + 1) * (2 * n + 1) - 1).choose (n - 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h1

private lemma lucas_step (p a b r s : ℕ) (hp : 0 < p) (hb : b < p) (hs : s < p)
    (hpow : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ p) = 1 + Polynomial.X ^ p) :
    ((p * a + b).choose (p * r + s) : ZMod p) = (a.choose r : ZMod p) * (b.choose s : ZMod p) := by
  have h1 : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (p * a + b)) =
      (1 + Polynomial.X ^ p) ^ a * (1 + Polynomial.X) ^ b := by
    rw [pow_add, pow_mul, hpow]
  have hc := congrArg (fun P => P.coeff (p * r + s)) h1
  rw [coeff_one_add_X_pow, Polynomial.coeff_mul] at hc
  rw [hc]
  rw [Finset.sum_eq_single (p * r, s)]
  · rw [coeff_one_add_X_pow_d_pow p a (p * r) hp, coeff_one_add_X_pow]
    simp [Nat.mul_div_cancel_left r hp]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_one_add_X_pow_d_pow p a x.1 hp, coeff_one_add_X_pow]
    split_ifs with hdiv
    · by_cases hxb : x.2 ≤ b
      · exfalso
        obtain ⟨q, hq⟩ := hdiv
        have hq' : p * q + x.2 = p * r + s := by omega
        have hmod : x.2 = s := by
          have := congrArg (· % p) hq'
          simp [Nat.mod_eq_of_lt (by omega : x.2 < p), Nat.mod_eq_of_lt hs] at this
          exact this
        have hqr : q = r := by
          have : p * q = p * r := by omega
          exact Nat.eq_of_mul_eq_mul_left hp this
        apply hne
        ext <;> simp [hq, hqr, hmod]
      · rw [Nat.choose_eq_zero_of_lt (n := b) (by omega : b < x.2), Nat.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private lemma one_add_X_pow_two_zmod2 :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ 2) = 1 + Polynomial.X ^ 2 := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2]; simp [show (2 : ZMod 2) = 0 by decide]
  calc (1 + Polynomial.X : Polynomial (ZMod 2)) ^ 2
      = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 := by ring
    _ = 1 + Polynomial.X ^ 2 := by rw [h2]; ring

private lemma one_add_X_pow_four_zmod2 :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ 4) = 1 + Polynomial.X ^ 4 := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2]; simp [show (2 : ZMod 2) = 0 by decide]
  calc (1 + Polynomial.X : Polynomial (ZMod 2)) ^ 4
      = ((1 + Polynomial.X) ^ 2) ^ 2 := by ring
    _ = (1 + Polynomial.X ^ 2) ^ 2 := by rw [one_add_X_pow_two_zmod2]
    _ = 1 + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by ring
    _ = 1 + Polynomial.X ^ 4 := by rw [h2]; ring

private lemma one_add_X_pow_three_zmod3 :
    ((1 + Polynomial.X : Polynomial (ZMod 3)) ^ 3) = 1 + Polynomial.X ^ 3 := by
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat Polynomial.C 3]; simp [show (3 : ZMod 3) = 0 by decide]
  calc (1 + Polynomial.X : Polynomial (ZMod 3)) ^ 3
      = 1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by ring
    _ = 1 + Polynomial.X ^ 3 := by rw [h3]; ring

private lemma one_sub_X_pow_two_zmod2 :
    ((1 - Polynomial.X : Polynomial (ZMod 2)) ^ 2) = 1 - Polynomial.X ^ 2 := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2]; simp [show (2 : ZMod 2) = 0 by decide]
  calc (1 - Polynomial.X : Polynomial (ZMod 2)) ^ 2
      = 1 - Polynomial.X ^ 2 - 2 * Polynomial.X + 2 * Polynomial.X ^ 2 := by ring
    _ = 1 - Polynomial.X ^ 2 := by rw [h2]; ring

private lemma one_sub_X_pow_three_zmod3 :
    ((1 - Polynomial.X : Polynomial (ZMod 3)) ^ 3) = 1 - Polynomial.X ^ 3 := by
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat Polynomial.C 3]; simp [show (3 : ZMod 3) = 0 by decide]
  calc (1 - Polynomial.X : Polynomial (ZMod 3)) ^ 3
      = 1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by ring
    _ = 1 - Polynomial.X ^ 3 := by rw [h3]; ring

private lemma c_mod2_odd (m : ℕ) : (c (2 * m + 1) : ZMod 2) = 0 := by
  have h := congrArg (fun x : ℕ => (x : ZMod 2)) (mul_c_eq_choose (2 * m + 1))
  push_cast at h
  have hodd : (2 * (2 * (m : ZMod 2) + 1) + 1 : ZMod 2) = 1 := by
    have : (2 : ZMod 2) = 0 := by decide
    simp [this]
  rw [hodd, one_mul] at h
  rw [h]
  have heq : (2 * m + 1 + 1) * (2 * (2 * m + 1) + 1) = 2 * ((m + 1) * (4 * m + 3)) + 0 := by ring
  rw [heq, lucas_step 2 _ 0 m 1 (by omega) (by omega) (by omega) one_add_X_pow_two_zmod2]
  simp

private lemma c_mod2_even (m : ℕ) :
    (c (2 * m) : ZMod 2) = ((4 * m ^ 2 + 3 * m).choose m : ZMod 2) := by
  have h := congrArg (fun x : ℕ => (x : ZMod 2)) (mul_c_eq_choose (2 * m))
  push_cast at h
  have hodd : (2 * (2 * (m : ZMod 2)) + 1 : ZMod 2) = 1 := by
    have : (2 : ZMod 2) = 0 := by decide
    simp [this]
  rw [hodd, one_mul] at h
  rw [h]
  have heq : (2 * m + 1) * (2 * (2 * m) + 1) = 2 * (4 * m ^ 2 + 3 * m) + 1 := by ring
  have h2m : 2 * m = 2 * m + 0 := by omega
  rw [heq, h2m, lucas_step 2 _ 1 m 0 (by omega) (by omega) (by omega) one_add_X_pow_two_zmod2]
  simp

private lemma c_mod3_zero : (c 0 : ZMod 3) = 1 := by
  simp [c]

private lemma c_mod3_mul3_succ (r : ℕ) : (c (3 * (r + 1)) : ZMod 3) = 0 := by
  have h := congrArg (fun x : ℕ => (x : ZMod 3)) (mul_c_eq_choose (3 * (r + 1)))
  push_cast at h
  have h1 : (2 * (3 * ((r : ZMod 3) + 1)) + 1 : ZMod 3) = 1 := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc 2 * (3 * ((r : ZMod 3) + 1)) + 1 = 2 * (0 * ((r : ZMod 3) + 1)) + 1 := by rw [h3]
      _ = 1 := by ring
  rw [h1, one_mul] at h
  rw [h]
  let t := r + 1
  have heq : (3 * t + 1) * (2 * (3 * t) + 1) = 3 * (6 * t ^ 2 + 3 * t) + 1 := by ring
  change (((3 * t + 1) * (2 * (3 * t) + 1)).choose (3 * t) : ZMod 3) = 0
  have hluc := lucas_step 3 (6 * t ^ 2 + 3 * t) 1 t 0 (by omega) (by omega) (by omega)
    one_add_X_pow_three_zmod3
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hluc
  rw [heq, hluc]
  have hdvd : 3 ∣ (6 * t ^ 2 + 3 * t).choose t := by
    have hm := succ_mul_choose_eq' (6 * t ^ 2 + 3 * t - 1) r
    have hpos : 1 ≤ 6 * t ^ 2 + 3 * t := by dsimp only [t]; nlinarith
    rw [Nat.sub_add_cancel hpos] at hm
    have hmul : t * (6 * t ^ 2 + 3 * t).choose t =
        t * (3 * (2 * t + 1) * (6 * t ^ 2 + 3 * t - 1).choose r) := by
      have : 6 * t ^ 2 + 3 * t = t * (3 * (2 * t + 1)) := by ring
      calc t * (6 * t ^ 2 + 3 * t).choose t
          = (6 * t ^ 2 + 3 * t).choose (r + 1) * (r + 1) := by ring
        _ = (6 * t ^ 2 + 3 * t) * (6 * t ^ 2 + 3 * t - 1).choose r := hm.symm
        _ = t * (3 * (2 * t + 1) * (6 * t ^ 2 + 3 * t - 1).choose r) := by rw [this]; ring
    have heq2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) hmul
    rw [heq2]
    exact ⟨(2 * t + 1) * (6 * t ^ 2 + 3 * t - 1).choose r, by ring⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul]

private lemma c_mod3_mod2 (m : ℕ) : (c (3 * m + 2) : ZMod 3) = 0 := by
  have h := congrArg (fun x : ℕ => (x : ZMod 3)) (mul_c_eq_choose (3 * m + 2))
  push_cast at h
  have h2 : (2 * (3 * (m : ZMod 3) + 2) + 1 : ZMod 3) = 2 := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h5 : (5 : ZMod 3) = 2 := by decide
    calc 2 * (3 * (m : ZMod 3) + 2) + 1 = 2 * (0 * (m : ZMod 3)) + 5 := by rw [← h3]; ring
      _ = 2 := by rw [h5]; ring
  rw [h2] at h
  have heq : (3 * m + 2 + 1) * (2 * (3 * m + 2) + 1) = 3 * ((m + 1) * (6 * m + 5)) + 0 := by ring
  rw [heq, lucas_step 3 _ 0 m 2 (by omega) (by omega) (by omega) one_add_X_pow_three_zmod3] at h
  simp only [Nat.choose_eq_zero_of_lt (by omega : 0 < 2), Nat.cast_zero, mul_zero] at h
  have hmul2 := congrArg (2 * ·) h
  have h4 : (2 : ZMod 3) * 2 = 1 := by decide
  rw [← mul_assoc, h4, one_mul, mul_zero] at hmul2
  exact hmul2

private lemma c_mod3_mod1 (m : ℕ) :
    (c (3 * m + 1) : ZMod 3) = -((6 * m ^ 2 + 7 * m + 1).choose m : ZMod 3) := by
  have h := congrArg (fun x : ℕ => (x : ZMod 3)) (n_mul_c_eq (3 * m + 1) (by omega))
  push_cast at h
  have h1 : (3 * (m : ZMod 3) + 1 : ZMod 3) = 1 := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_add]
  have h2 : (1 + 1 : ZMod 3) = -1 := by decide
  rw [h1, one_mul, h2, neg_one_mul] at h
  rw [h]
  congr 1
  have heq : (3 * m + 1 + 1) * (2 * (3 * m + 1) + 1) - 1 = 3 * (6 * m ^ 2 + 7 * m + 1) + 2 := by
    have : (3 * m + 1 + 1) * (2 * (3 * m + 1) + 1) = 3 * (6 * m ^ 2 + 7 * m + 1) + 3 := by ring
    omega
  have hluc := lucas_step 3 (6 * m ^ 2 + 7 * m + 1) 2 m 0 (by omega) (by omega) (by omega)
    one_add_X_pow_three_zmod3
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hluc
  rw [heq, hluc]

/-! ### Part 3: Polynomial identities for P_N(Y) mod 2 and mod 3 -/

private lemma coeff_one_sub_X_pow {R : Type*} [CommRing R] (E r : ℕ) :
    ((1 - (Polynomial.X : Polynomial R)) ^ E).coeff r = (-1 : R) ^ r * (E.choose r : R) := by
  rw [sub_eq_add_neg, add_comm 1, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
  have hterm : ∀ i, (((-Polynomial.X) ^ i * (E.choose i : Polynomial R)).coeff r) =
      if r = i then (-1 : R) ^ i * (E.choose i : R) else 0 := by
    intro i
    rw [neg_eq_neg_one_mul, mul_pow,
      show (-1 : Polynomial R) ^ i = Polynomial.C ((-1 : R) ^ i) by simp]
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hr : r ≤ E
  · rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir; simp [hir.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [show r ≠ i by omega]

private lemma choose_mul_choose_sub_eq (A m r : ℕ) (hmr : m ≤ r) :
    A.choose m * (A - m).choose (r - m) = r.choose m * A.choose r := by
  have h := Nat.choose_mul (n := A) hmr
  linarith

private lemma coeff_comp_X_pow {R : Type*} [CommRing R] (P : Polynomial R) (d k : ℕ) (hd : 0 < d) :
    (P.comp (Polynomial.X ^ d)).coeff k = if d ∣ k then P.coeff (k / d) else 0 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.finsetSum_coeff]
  simp_rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hdiv
  · obtain ⟨j, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left j hd]
    by_cases hj : j < P.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have : d * j ≠ d * i := fun h => hij (Nat.eq_of_mul_eq_mul_left hd h).symm
        simp [this]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have : d * j ≠ d * i := fun h => by
        have := Nat.eq_of_mul_eq_mul_left hd h
        omega
      simp [this]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : k ≠ d * i := fun h => hdiv ⟨i, h⟩
    simp [this]

private lemma coeff_one_sub_X_mul {R : Type*} [CommRing R] (Q : Polynomial R) (r : ℕ) :
    ((1 - Polynomial.X) * Q).coeff r = if r = 0 then Q.coeff 0 else Q.coeff r - Q.coeff (r - 1) := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  cases r with
  | zero => simp
  | succ r => simp

private lemma P_mod2_coeff (N k : ℕ) (hk : k ≤ N) :
    (∑ n ∈ Finset.range (N + 1),
      Polynomial.C (c n : ZMod 2) * Polynomial.X ^ n *
        (1 - Polynomial.X) ^ (2 * n ^ 2 + 2 * n + 2)).coeff k =
    (1 : Polynomial (ZMod 2)).coeff k := by
  let M := N / 2
  let Q : Polynomial (ZMod 2) :=
    ∑ m ∈ Finset.range (M + 1),
      Polynomial.C (((4 * m ^ 2 + 3 * m).choose m : ZMod 2)) *
        Polynomial.X ^ m * (1 - Polynomial.X) ^ (4 * m ^ 2 + 2 * m)
  have hQcoeff : ∀ r ≤ M, Q.coeff r = 1 := by
    intro r hr
    simp only [Q, Polynomial.finsetSum_coeff]
    have hterm : ∀ m, (Polynomial.C (((4 * m ^ 2 + 3 * m).choose m : ZMod 2)) *
        Polynomial.X ^ m * (1 - Polynomial.X) ^ (4 * m ^ 2 + 2 * m)).coeff r =
        if m ≤ r then (-1 : ZMod 2) ^ (r - m) * (r.choose m : ZMod 2) *
          ((4 * m ^ 2 + 3 * m).choose r : ZMod 2) else 0 := by
      intro m
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hmr
      · rw [coeff_one_sub_X_pow]
        have hsub : 4 * m ^ 2 + 2 * m = (4 * m ^ 2 + 3 * m) - m := by omega
        rw [hsub]
        have hcm := congrArg (fun x : ℕ => (x : ZMod 2))
          (choose_mul_choose_sub_eq (4 * m ^ 2 + 3 * m) m r hmr)
        push_cast at hcm
        calc ((4 * m ^ 2 + 3 * m).choose m : ZMod 2) *
              ((-1 : ZMod 2) ^ (r - m) * (((4 * m ^ 2 + 3 * m - m).choose (r - m)) : ZMod 2))
            = (-1 : ZMod 2) ^ (r - m) *
              (((4 * m ^ 2 + 3 * m).choose m : ZMod 2) *
                (((4 * m ^ 2 + 3 * m - m).choose (r - m)) : ZMod 2)) := by ring
          _ = (-1 : ZMod 2) ^ (r - m) *
              ((r.choose m : ZMod 2) * ((4 * m ^ 2 + 3 * m).choose r : ZMod 2)) := by rw [hcm]
          _ = (-1 : ZMod 2) ^ (r - m) * (r.choose m : ZMod 2) *
              ((4 * m ^ 2 + 3 * m).choose r : ZMod 2) := by ring
      · rw [mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ M + 1))]
    · have hclean : ∑ m ∈ Finset.range (r + 1),
          (if m ≤ r then (-1 : ZMod 2) ^ (r - m) * (r.choose m : ZMod 2) *
            ((4 * m ^ 2 + 3 * m).choose r : ZMod 2) else 0) =
          ∑ m ∈ Finset.range (r + 1),
            (-1 : ZMod 2) ^ (r - m) * (r.choose m : ZMod 2) *
              ((4 * 1 * m ^ 2 + 3 * m + 0).choose r : ZMod 2) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        simp [show m ≤ r by omega]
      rw [hclean, sum_choose_quad_mod 2 4 1 3 0 r (by omega) one_add_X_pow_four_zmod2]
      have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
      rw [h3, one_pow]
    · intro m _ hmr
      rw [Finset.mem_range] at hmr
      simp [show ¬ m ≤ r by omega]
  have hPeq : (∑ n ∈ Finset.range (N + 1),
      Polynomial.C (c n : ZMod 2) * Polynomial.X ^ n *
        (1 - Polynomial.X) ^ (2 * n ^ 2 + 2 * n + 2)) =
      ((1 - Polynomial.X) * Q).comp (Polynomial.X ^ 2) := by
    have hcomp : ((1 - Polynomial.X) * Q).comp (Polynomial.X ^ 2) =
        ∑ m ∈ Finset.range (M + 1),
          Polynomial.C (((4 * m ^ 2 + 3 * m).choose m : ZMod 2)) *
            (Polynomial.X ^ 2) ^ m * (1 - Polynomial.X ^ 2) ^ (4 * m ^ 2 + 2 * m + 1) := by
      simp only [Q, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
        Polynomial.X_comp, Polynomial.sum_comp, Polynomial.C_comp, Polynomial.pow_comp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ]
      ring
    rw [hcomp]
    have hsub : (Finset.range (M + 1)).image (2 * ·) ⊆ Finset.range (N + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [c_mod2_even, ← pow_mul, ← one_sub_X_pow_two_zmod2, ← pow_mul]
      congr 2
      ring
    · intro n hn hnot
      rw [Finset.mem_range] at hn
      have hodd : n % 2 = 1 := by
        by_contra hev
        apply hnot
        refine Finset.mem_image.mpr ⟨n / 2, Finset.mem_range.mpr (by omega), by omega⟩
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      rw [hn_eq, c_mod2_odd]
      simp
  rw [hPeq, coeff_comp_X_pow _ 2 k (by omega)]
  cases k with
  | zero =>
    simp [hQcoeff 0 (Nat.zero_le M)]
  | succ k' =>
    simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with hdiv
    · rw [coeff_one_sub_X_mul]
      have hpos : (k' + 1) / 2 ≠ 0 := by omega
      simp only [hpos, ↓reduceIte]
      rw [hQcoeff ((k' + 1) / 2) (by omega), hQcoeff ((k' + 1) / 2 - 1) (by omega), sub_self]
    · rfl

private lemma P_mod3_coeff (N k : ℕ) (hk : k ≤ N) :
    (∑ n ∈ Finset.range (N + 1),
      Polynomial.C (c n : ZMod 3) * Polynomial.X ^ n *
        (1 - Polynomial.X) ^ (2 * n ^ 2 + 2 * n + 2)).coeff k =
    (1 + Polynomial.X ^ 2 : Polynomial (ZMod 3)).coeff k := by
  cases N with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [c_mod3_zero, coeff_one_sub_X_pow]
  | succ N' =>
    let M := N' / 3
    let R : Polynomial (ZMod 3) :=
      ∑ m ∈ Finset.range (M + 1),
        Polynomial.C (((6 * m ^ 2 + 7 * m + 1).choose m : ZMod 3)) *
          Polynomial.X ^ m * (1 - Polynomial.X) ^ (6 * m ^ 2 + 6 * m + 1)
    have hRcoeff : ∀ r ≤ M, R.coeff r = 1 := by
      intro r hr
      simp only [R, Polynomial.finsetSum_coeff]
      have hterm : ∀ m, (Polynomial.C (((6 * m ^ 2 + 7 * m + 1).choose m : ZMod 3)) *
          Polynomial.X ^ m * (1 - Polynomial.X) ^ (6 * m ^ 2 + 6 * m + 1)).coeff r =
          if m ≤ r then (-1 : ZMod 3) ^ (r - m) * (r.choose m : ZMod 3) *
            ((6 * m ^ 2 + 7 * m + 1).choose r : ZMod 3) else 0 := by
        intro m
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        split_ifs with hmr
        · rw [coeff_one_sub_X_pow]
          have hsub : 6 * m ^ 2 + 6 * m + 1 = (6 * m ^ 2 + 7 * m + 1) - m := by omega
          rw [hsub]
          have hcm := congrArg (fun x : ℕ => (x : ZMod 3))
            (choose_mul_choose_sub_eq (6 * m ^ 2 + 7 * m + 1) m r hmr)
          push_cast at hcm
          calc ((6 * m ^ 2 + 7 * m + 1).choose m : ZMod 3) *
                ((-1 : ZMod 3) ^ (r - m) *
                  (((6 * m ^ 2 + 7 * m + 1 - m).choose (r - m)) : ZMod 3))
              = (-1 : ZMod 3) ^ (r - m) *
                (((6 * m ^ 2 + 7 * m + 1).choose m : ZMod 3) *
                  (((6 * m ^ 2 + 7 * m + 1 - m).choose (r - m)) : ZMod 3)) := by ring
            _ = (-1 : ZMod 3) ^ (r - m) *
                ((r.choose m : ZMod 3) * ((6 * m ^ 2 + 7 * m + 1).choose r : ZMod 3)) := by
                rw [hcm]
            _ = (-1 : ZMod 3) ^ (r - m) * (r.choose m : ZMod 3) *
                ((6 * m ^ 2 + 7 * m + 1).choose r : ZMod 3) := by ring
        · rw [mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ M + 1))]
      · have hclean : ∑ m ∈ Finset.range (r + 1),
            (if m ≤ r then (-1 : ZMod 3) ^ (r - m) * (r.choose m : ZMod 3) *
              ((6 * m ^ 2 + 7 * m + 1).choose r : ZMod 3) else 0) =
            ∑ m ∈ Finset.range (r + 1),
              (-1 : ZMod 3) ^ (r - m) * (r.choose m : ZMod 3) *
                ((3 * 2 * m ^ 2 + 7 * m + 1).choose r : ZMod 3) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          simp [show m ≤ r by omega]
        rw [hclean, sum_choose_quad_mod 3 3 2 7 1 r (by omega) one_add_X_pow_three_zmod3]
        have h7 : ((7 : ℕ) : ZMod 3) = 1 := by decide
        rw [h7, one_pow]
      · intro m _ hmr
        rw [Finset.mem_range] at hmr
        simp [show ¬ m ≤ r by omega]
    have hPeq : (∑ n ∈ Finset.range (N' + 1 + 1),
        Polynomial.C (c n : ZMod 3) * Polynomial.X ^ n *
          (1 - Polynomial.X) ^ (2 * n ^ 2 + 2 * n + 2)) =
        (1 + Polynomial.X + Polynomial.X ^ 2) -
          Polynomial.X * ((1 - Polynomial.X) * R).comp (Polynomial.X ^ 3) := by
      rw [Finset.sum_range_succ']
      have h0 : Polynomial.C (c 0 : ZMod 3) * Polynomial.X ^ 0 *
          (1 - Polynomial.X) ^ (2 * 0 ^ 2 + 2 * 0 + 2) =
          1 + Polynomial.X + Polynomial.X ^ 2 := by
        rw [c_mod3_zero]
        have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
          rw [← map_ofNat Polynomial.C 3]; simp [show (3 : ZMod 3) = 0 by decide]
        calc Polynomial.C (1 : ZMod 3) * Polynomial.X ^ 0 * (1 - Polynomial.X) ^ (2 * 0 ^ 2 + 2 * 0 + 2)
            = 1 - 2 * Polynomial.X + Polynomial.X ^ 2 := by simp; ring
          _ = 1 + Polynomial.X + Polynomial.X ^ 2 - 3 * Polynomial.X := by ring
          _ = 1 + Polynomial.X + Polynomial.X ^ 2 := by rw [h3]; ring
      rw [h0, add_comm]
      rw [sub_eq_add_neg (1 + Polynomial.X + Polynomial.X ^ 2)]
      congr 1
      have hcomp : -(Polynomial.X * ((1 - Polynomial.X) * R).comp (Polynomial.X ^ 3)) =
          ∑ m ∈ Finset.range (M + 1),
            Polynomial.C (-((6 * m ^ 2 + 7 * m + 1).choose m : ZMod 3)) *
              (Polynomial.X * (Polynomial.X ^ 3) ^ m) *
              (1 - Polynomial.X ^ 3) ^ (6 * m ^ 2 + 6 * m + 2) := by
        simp only [R, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
          Polynomial.X_comp, Polynomial.sum_comp, Polynomial.C_comp, Polynomial.pow_comp]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_neg, pow_succ]
        ring
      rw [hcomp]
      have hsub : (Finset.range (M + 1)).image (3 * ·) ⊆ Finset.range (N' + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [c_mod3_mod1, ← one_sub_X_pow_three_zmod3, ← pow_mul, ← pow_mul,
          show Polynomial.X * Polynomial.X ^ (3 * m) = Polynomial.X ^ (3 * m + 1) by
            rw [pow_succ]; ring]
        congr 2
        ring
      · intro t ht hnot
        rw [Finset.mem_range] at ht
        have hmod : t % 3 = 1 ∨ t % 3 = 2 := by
          have h0' : t % 3 ≠ 0 := by
            intro h0'
            apply hnot
            exact Finset.mem_image.mpr ⟨t / 3, Finset.mem_range.mpr (by omega), by omega⟩
          omega
        rcases hmod with h1 | h2
        · have ht_eq : t + 1 = 3 * (t / 3) + 2 := by omega
          rw [ht_eq, c_mod3_mod2]
          simp
        · have ht_eq : t + 1 = 3 * (t / 3 + 1) := by omega
          rw [ht_eq, c_mod3_mul3_succ]
          simp
    rw [hPeq, Polynomial.coeff_sub]
    cases k with
    | zero =>
      simp
    | succ k' =>
      rw [Polynomial.coeff_X_mul, coeff_comp_X_pow _ 3 k' (by omega)]
      cases k' with
      | zero =>
        simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
          hRcoeff 0 (Nat.zero_le M)]
      | succ k'' =>
        cases k'' with
        | zero =>
          have hndiv : ¬ (3 ∣ 1) := by omega
          simp [hndiv, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        | succ k''' =>
          have h1 : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 3)).coeff (k''' + 3) = 0 := by
            simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
          have h2 : (1 + Polynomial.X ^ 2 : Polynomial (ZMod 3)).coeff (k''' + 3) = 0 := by
            simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
          rw [h1, h2, zero_sub]
          split_ifs with hdiv
          · rw [coeff_one_sub_X_mul]
            have hpos : (k''' + 2) / 3 ≠ 0 := by omega
            simp only [hpos, ↓reduceIte]
            rw [hRcoeff ((k''' + 2) / 3) (by omega), hRcoeff ((k''' + 2) / 3 - 1) (by omega),
              sub_self, neg_zero]
          · simp

private lemma exists_eq_add_X_pow_mul {R : Type*} [CommRing R] (P T : Polynomial R) (N : ℕ)
    (h : ∀ k ≤ N, P.coeff k = T.coeff k) :
    ∃ Q : Polynomial R, P = T + Polynomial.X ^ (N + 1) * Q := by
  have hdvd : Polynomial.X ^ (N + 1) ∣ P - T := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, h k (by omega), sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  exact ⟨Q, by rw [← hQ]; ring⟩

/-! ### Part 4: Catalan series equation and relating `a(N)` to `PowerSeries` -/

private lemma cat_eq_catalan (k : ℕ) : cat k = catalan k := by
  rw [catalan_eq_centralBinom_div]
  rfl

private lemma cat_succ (k : ℕ) :
    cat (k + 1) = ∑ i ∈ Finset.range (k + 1), cat i * cat (k - i) := by
  simp_rw [cat_eq_catalan]
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) k]

private def C_int : PowerSeries ℤ := PowerSeries.mk fun k => (cat k : ℤ)
private def invC_int : PowerSeries ℤ := 1 - PowerSeries.X * C_int

private lemma catMod_eq_map (m : ℕ) :
    catMod m = PowerSeries.map (Int.castRingHom (ZMod m)) C_int := by
  ext k
  simp [catMod, C_int]

private lemma C_int_eq : C_int = 1 + PowerSeries.X * C_int ^ 2 := by
  ext k
  cases k with
  | zero =>
    simp [C_int, cat]
  | succ k =>
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => C_int.coeff i * C_int.coeff j) k]
    simp only [C_int, PowerSeries.coeff_mk]
    rw [cat_succ]
    push_cast
    rfl

private lemma catMod_eq (m : ℕ) : catMod m = 1 + PowerSeries.X * catMod m ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod m))) C_int_eq
  simpa [catMod_eq_map, map_add, map_mul, map_pow, map_one, PowerSeries.map_X] using h

private lemma foldl_add_range (f : ℕ → ℤ) (n : ℕ) (init : ℤ) :
    (List.range n).foldl (fun s i => s + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, add_assoc]

private lemma getD_map_range (g : ℕ → ℤ) (N k : ℕ) (hk : k ≤ N) :
    ((List.range (N + 1)).map g).getD k 0 = g k := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : k < N + 1)]

private lemma mulT_getD (N : ℕ) (f g : List ℤ) (k : ℕ) (hk : k ≤ N) :
    (mulT N f g).getD k 0 = ∑ i ∈ Finset.range (k + 1), f.getD i 0 * g.getD (k - i) 0 := by
  unfold mulT
  rw [getD_map_range _ N k hk, foldl_add_range, zero_add]

private lemma powT_getD (N : ℕ) (f : List ℤ) (F : PowerSeries ℤ)
    (hf : ∀ k ≤ N, f.getD k 0 = F.coeff k) :
    ∀ m k, k ≤ N → (powT N f m).getD k 0 = (F ^ m).coeff k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    simp only [powT, pow_zero]
    rw [getD_map_range _ N k hk, PowerSeries.coeff_one]
  | succ m ih =>
    intro k hk
    rw [powT, mulT_getD N _ _ k hk, pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (F ^ m).coeff i * F.coeff j) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ih i (by omega), hf (k - i) (by omega)]

private lemma invC_getD (N k : ℕ) (hk : k ≤ N) :
    (invC N).getD k 0 = invC_int.coeff k := by
  unfold invC
  rw [getD_map_range _ N k hk]
  cases k with
  | zero => simp [invC_int]
  | succ k =>
    simp [invC_int, C_int, PowerSeries.coeff_succ_X_mul]

private lemma a_eq_sum (N : ℕ) :
    a N = ∑ n ∈ Finset.range (N + 1),
      (c n : ℤ) * (invC_int ^ (n * (2 * n + 1) + 1)).coeff (N - n) := by
  unfold a
  rw [foldl_add_range, zero_add]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [powT_getD N (invC N) invC_int (invC_getD N) (n * (2 * n + 1) + 1) (N - n) (by omega)]
  rfl

private lemma coeff_X_pow_mul_ps {R : Type*} [CommRing R] (n k : ℕ) (F : PowerSeries R) :
    (PowerSeries.X ^ n * F).coeff k = if n ≤ k then F.coeff (k - n) else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
      simp
    | succ k =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih k]
      by_cases h : n ≤ k
      · simp [show n + 1 ≤ k + 1 by omega, h]
      · simp [show ¬ (n + 1 ≤ k + 1) by omega, h]

private lemma A_coeff_eq_sum (m N k : ℕ) (hk : k ≤ N) :
    (A m).coeff k =
      (∑ n ∈ Finset.range (N + 1),
        PowerSeries.C (c n : ZMod m) * PowerSeries.X ^ n *
          (1 - PowerSeries.X * catMod m) ^ (n * (2 * n + 1) + 1)).coeff k := by
  have hinv : PowerSeries.map (Int.castRingHom (ZMod m)) invC_int =
      1 - PowerSeries.X * catMod m := by
    simp [invC_int, catMod_eq_map, map_sub, map_one, map_mul, PowerSeries.map_X]
  simp only [A, PowerSeries.coeff_mk]
  rw [a_eq_sum k]
  push_cast
  rw [map_sum]
  have hterm : ∀ n,
      (PowerSeries.C (c n : ZMod m) * PowerSeries.X ^ n *
        (1 - PowerSeries.X * catMod m) ^ (n * (2 * n + 1) + 1)).coeff k =
      if n ≤ k then (c n : ZMod m) *
        ((1 - PowerSeries.X * catMod m) ^ (n * (2 * n + 1) + 1)).coeff (k - n) else 0 := by
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_ps]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp only [show n ≤ k by omega, ↓reduceIte]
    congr 1
    have hmap := PowerSeries.coeff_map (Int.castRingHom (ZMod m)) (k - n)
      (invC_int ^ (n * (2 * n + 1) + 1))
    rw [map_pow, hinv] at hmap
    simpa using hmap.symm
  · intro n _ hnk
    rw [Finset.mem_range] at hnk
    simp [show ¬ n ≤ k by omega]

private lemma coeff_mul_congr {R : Type*} [CommRing R] (F G H : PowerSeries R) (N : ℕ)
    (h : ∀ k ≤ N, G.coeff k = H.coeff k) :
    (F * G).coeff N = (F * H).coeff N := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [h x.2 (by omega)]

private lemma coeff_X_pow_mul_eq_zero {R : Type*} [CommRing R] (n k : ℕ) (F : PowerSeries R)
    (hk : k < n) :
    (PowerSeries.X ^ n * F).coeff k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
    | succ k =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
      exact ih k (by omega)

/-! ### Part 5: Proving the main identities mod 2 and mod 3 -/

private lemma one_sub_u_mul_A_coeff (m N : ℕ) (T : Polynomial (ZMod m))
    (hPT : ∀ k ≤ N,
      (∑ n ∈ Finset.range (N + 1),
        Polynomial.C (c n : ZMod m) * Polynomial.X ^ n *
          (1 - Polynomial.X) ^ (2 * n ^ 2 + 2 * n + 2)).coeff k = T.coeff k) :
    ((1 - PowerSeries.X * catMod m) * A m).coeff N =
      (Polynomial.aeval (PowerSeries.X * catMod m) T).coeff N := by
  let u : PowerSeries (ZMod m) := PowerSeries.X * catMod m
  have hcat := catMod_eq m
  have hu1 : (1 - u) * catMod m = 1 := by
    calc (1 - u) * catMod m = catMod m - PowerSeries.X * catMod m ^ 2 := by
          simp only [u]; ring
      _ = 1 := by nth_rw 1 [hcat]; ring
  have hu2 : u * (1 - u) = PowerSeries.X := by
    calc u * (1 - u) = PowerSeries.X * ((1 - u) * catMod m) := by simp only [u]; ring
      _ = PowerSeries.X := by rw [hu1, mul_one]
  let P : Polynomial (ZMod m) :=
    ∑ n ∈ Finset.range (N + 1),
      Polynomial.C (c n : ZMod m) * Polynomial.X ^ n *
        (1 - Polynomial.X) ^ (2 * n ^ 2 + 2 * n + 2)
  let S : PowerSeries (ZMod m) :=
    ∑ n ∈ Finset.range (N + 1),
      PowerSeries.C (c n : ZMod m) * PowerSeries.X ^ n *
        (1 - u) ^ (n * (2 * n + 1) + 1)
  have h1 : ((1 - u) * A m).coeff N = ((1 - u) * S).coeff N :=
    coeff_mul_congr (1 - u) (A m) S N (A_coeff_eq_sum m N)
  have haevalP : Polynomial.aeval u P = (1 - u) * S := by
    simp only [P, S, map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hexp : 2 * n ^ 2 + 2 * n + 2 = n + (n * (2 * n + 1) + 1) + 1 := by ring
    rw [hexp, pow_add, pow_add, pow_one]
    have hC : algebraMap (ZMod m) (PowerSeries (ZMod m)) (c n : ZMod m) =
        PowerSeries.C (c n : ZMod m) := rfl
    rw [hC]
    calc PowerSeries.C (c n : ZMod m) * u ^ n *
          ((1 - u) ^ n * (1 - u) ^ (n * (2 * n + 1) + 1) * (1 - u))
        = (1 - u) * (PowerSeries.C (c n : ZMod m) * (u * (1 - u)) ^ n *
            (1 - u) ^ (n * (2 * n + 1) + 1)) := by rw [mul_pow u (1 - u) n]; ring
      _ = (1 - u) * (PowerSeries.C (c n : ZMod m) * PowerSeries.X ^ n *
            (1 - u) ^ (n * (2 * n + 1) + 1)) := by rw [hu2]
  obtain ⟨Q, hQ⟩ := exists_eq_add_X_pow_mul P T N hPT
  rw [h1, ← haevalP, hQ, map_add, map_mul, map_pow, Polynomial.aeval_X, map_add]
  have hzero : (u ^ (N + 1) * Polynomial.aeval u Q).coeff N = 0 := by
    have : u ^ (N + 1) * Polynomial.aeval u Q =
        PowerSeries.X ^ (N + 1) * (catMod m ^ (N + 1) * Polynomial.aeval u Q) := by
      simp only [u, mul_pow]; ring
    rw [this]
    exact coeff_X_pow_mul_eq_zero (N + 1) N _ (by omega)
  rw [hzero, add_zero]

private lemma A2_eq_catMod2 : A 2 = catMod 2 := by
  have h1 : (1 - PowerSeries.X * catMod 2) * A 2 = 1 := by
    ext N
    have h := one_sub_u_mul_A_coeff 2 N 1 (P_mod2_coeff N)
    simpa using h
  have hcat := catMod_eq 2
  have hu1 : catMod 2 * (1 - PowerSeries.X * catMod 2) = 1 := by
    calc catMod 2 * (1 - PowerSeries.X * catMod 2)
        = catMod 2 - PowerSeries.X * catMod 2 ^ 2 := by ring
      _ = 1 := by nth_rw 1 [hcat]; ring
  calc A 2 = 1 * A 2 := by rw [one_mul]
    _ = catMod 2 * (1 - PowerSeries.X * catMod 2) * A 2 := by rw [hu1]
    _ = catMod 2 * ((1 - PowerSeries.X * catMod 2) * A 2) := by rw [mul_assoc]
    _ = catMod 2 * 1 := by rw [h1]
    _ = catMod 2 := by rw [mul_one]

private lemma A3_eq_catMod3_add : A 3 = catMod 3 + PowerSeries.X ^ 2 * catMod 3 ^ 3 := by
  have h1 : (1 - PowerSeries.X * catMod 3) * A 3 = 1 + (PowerSeries.X * catMod 3) ^ 2 := by
    ext N
    have h := one_sub_u_mul_A_coeff 3 N (1 + Polynomial.X ^ 2) (P_mod3_coeff N)
    simpa [map_add, map_one, map_pow, Polynomial.aeval_X] using h
  have hcat := catMod_eq 3
  have hu1 : catMod 3 * (1 - PowerSeries.X * catMod 3) = 1 := by
    calc catMod 3 * (1 - PowerSeries.X * catMod 3)
        = catMod 3 - PowerSeries.X * catMod 3 ^ 2 := by ring
      _ = 1 := by nth_rw 1 [hcat]; ring
  calc A 3 = 1 * A 3 := by rw [one_mul]
    _ = catMod 3 * (1 - PowerSeries.X * catMod 3) * A 3 := by rw [hu1]
    _ = catMod 3 * ((1 - PowerSeries.X * catMod 3) * A 3) := by rw [mul_assoc]
    _ = catMod 3 * (1 + (PowerSeries.X * catMod 3) ^ 2) := by rw [h1]
    _ = catMod 3 + PowerSeries.X ^ 2 * catMod 3 ^ 3 := by ring

private lemma A3_eq_linear : A 3 = (2 - PowerSeries.X) * catMod 3 - 1 := by
  rw [A3_eq_catMod3_add]
  have hcat := catMod_eq 3
  have hXc2 : PowerSeries.X * catMod 3 ^ 2 = catMod 3 - 1 := by
    calc PowerSeries.X * catMod 3 ^ 2
        = (1 + PowerSeries.X * catMod 3 ^ 2) - 1 := by ring
      _ = catMod 3 - 1 := by rw [← hcat]
  calc catMod 3 + PowerSeries.X ^ 2 * catMod 3 ^ 3
      = catMod 3 + PowerSeries.X * catMod 3 * (PowerSeries.X * catMod 3 ^ 2) := by ring
    _ = catMod 3 + PowerSeries.X * catMod 3 * (catMod 3 - 1) := by rw [hXc2]
    _ = catMod 3 + PowerSeries.X * catMod 3 ^ 2 - PowerSeries.X * catMod 3 := by ring
    _ = catMod 3 + (catMod 3 - 1) - PowerSeries.X * catMod 3 := by rw [hXc2]
    _ = (2 - PowerSeries.X) * catMod 3 - 1 := by ring

/-! ### Part 6: Freshman's dream in `(ZMod 3)⟦X⟧` -/

private lemma add_pow_three_poly (P Q : Polynomial (ZMod 3)) :
    (P + Q) ^ 3 = P ^ 3 + Q ^ 3 := by
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat Polynomial.C 3]; simp [show (3 : ZMod 3) = 0 by decide]
  calc (P + Q) ^ 3 = P ^ 3 + Q ^ 3 + 3 * P ^ 2 * Q + 3 * P * Q ^ 2 := by ring
    _ = P ^ 3 + Q ^ 3 := by rw [h3]; ring

private lemma sum_pow_three_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 3)) :
    (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, (f i) ^ 3 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_three_poly, ih, Finset.sum_insert ha]

private lemma zmod3_pow_three (x : ZMod 3) : x ^ 3 = x := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ZMod.pow_card x

private lemma A3_pow_three :
    A 3 ^ 3 = PowerSeries.mk fun n => if 3 ∣ n then (a (n / 3) : ZMod 3) else 0 := by
  ext n
  let P : Polynomial (ZMod 3) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.C ((A 3).coeff i) * Polynomial.X ^ i
  have hPcoeff : ∀ k ≤ n, (P : PowerSeries (ZMod 3)).coeff k = (A 3).coeff k := by
    intro k hk
    rw [Polynomial.coeff_coe]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  have hpow : (A 3 ^ 3).coeff n = ((P : PowerSeries (ZMod 3)) ^ 3).coeff n := by
    have hsq : ∀ k ≤ n, (A 3 * A 3).coeff k =
        ((P : PowerSeries (ZMod 3)) * (P : PowerSeries (ZMod 3))).coeff k := by
      intro k hk
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [hPcoeff x.1 (by omega), hPcoeff x.2 (by omega)]
    rw [show A 3 ^ 3 = A 3 * (A 3 * A 3) by ring,
      show (P : PowerSeries (ZMod 3)) ^ 3 =
        (P : PowerSeries (ZMod 3)) * ((P : PowerSeries (ZMod 3)) * (P : PowerSeries (ZMod 3))) by ring]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hPcoeff x.1 (by omega), hsq x.2 (by omega)]
  rw [hpow, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  simp only [P, sum_pow_three_poly]
  simp only [mul_pow, ← Polynomial.C_pow, zmod3_pow_three, ← pow_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left q (by omega : 0 < 3)]
    rw [Finset.sum_eq_single q]
    · simp [A, mul_comm]
    · intro i _ hiq
      have : 3 * q ≠ i * 3 := by omega
      simp [this]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : n ≠ i * 3 := fun h => hdiv ⟨i, by omega⟩
    simp [this]

end

end OMA_A352700

theorem OMA.solution : type_of% @OMA.S_oeis_a352700.main := by
  refine ⟨OMA_A352700.A3_pow_three, OMA_A352700.A3_eq_catMod3_add, OMA_A352700.A3_eq_linear,
    OMA_A352700.A2_eq_catMod2, ?_, ?_⟩
  · intro n hn
    have h := congrArg (PowerSeries.coeff n) OMA_A352700.A3_eq_linear
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [OMA.S_oeis_a352700.A, OMA.S_oeis_a352700.catMod, Nat.add_sub_cancel] at h ⊢
    rw [PowerSeries.coeff_mk, sub_mul, map_sub, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_X_mul] at h
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
    rw [show (2 : PowerSeries (ZMod 3)) = PowerSeries.C (2 : ZMod 3) from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
    exact h
  · intro n
    have h := congrArg (PowerSeries.coeff n) OMA_A352700.A2_eq_catMod2
    simpa [OMA.S_oeis_a352700.A, OMA.S_oeis_a352700.catMod] using h
