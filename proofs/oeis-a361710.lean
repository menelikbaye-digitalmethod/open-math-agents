import OMAStatements.S_oeis_a361710

/-!
# Proof of OEIS A361710 (Peter Bala's supercongruence)

For `a(n) = ∑_{k=0}^{n-1} (-1)^k * C(n, k) * C(n-1, k)^2`:
1. We prove the generalized Dixon identity
   `∑_k (-1)^k C(a+b, a+k) C(b+c, b+k) C(c+a, c+k) = (a+b+c)! / (a! b! c!)`
   via a completely denominator-free WZ telescoping identity over `ℤ`.
2. From generalized Dixon we deduce the exact factorial formulas:
   - `6 * a(2*m) * (m!)^3 = (-1)^m * (3*m)!` for `m ≥ 1`,
   - `(2*m + 1) * a(2*m + 1) * (m!)^3 = (-1)^m * (3*m + 1)!` for `m ≥ 0`.
3. For any prime `p ≥ 5`, `n > 0`, `k > 0`, factoring out multiples of `p` from factorials
   reduces `a(n*p^k) ≡ a(n*p^(k-1)) [ZMOD p^(3*k)]` to properties of the `p`-free truncated
   factorial `F_p p N = ∏_{j < N, ¬ p ∣ j} j` in `ZMod (p^(3*k))`.
   Using `(2^2 - 1) = 3` invertible mod `p^k` we show `∑ j⁻² ≡ 0 (mod p^k)` and
   `∑ j⁻¹ ≡ 0 (mod p^(2*k))`, yielding both `F_p(A + B) ≡ F_p(A) F_p(B) (mod p^(3*k))`
   (Jacobsthal-Kazandzidis, resolving the even `n` case) and
   `F_p((3*N+1)/2)^2 ≡ F_p((N+1)/2)^6 (mod p^(3*k))`, which together with Wilson's theorem
   mod `p` resolves the odd `n` case.
-/

namespace OMA.P_oeis_a361710

open OMA.S_oeis_a361710

noncomputable section

/-! ### Part 1: Integer-indexed binomial coefficients -/

private def cBinom (n : ℕ) (r : ℤ) : ℤ :=
  if 0 ≤ r then (n.choose r.toNat : ℤ) else 0

private lemma cBinom_of_nat (n k : ℕ) : cBinom n (k : ℤ) = (n.choose k : ℤ) := by
  simp [cBinom]

private lemma cBinom_of_neg (n : ℕ) {r : ℤ} (hr : r < 0) : cBinom n r = 0 := by
  simp [cBinom, not_le.mpr hr]

private lemma cBinom_of_gt (n : ℕ) {r : ℤ} (hr : (n : ℤ) < r) : cBinom n r = 0 := by
  have h0 : 0 ≤ r := by omega
  simp only [cBinom, h0, ite_true]
  have hlt : n < r.toNat := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma cBinom_pascal (n : ℕ) (r : ℤ) :
    cBinom (n + 1) (r + 1) = cBinom n r + cBinom n (r + 1) := by
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    have h1 : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, cBinom_of_nat, cBinom_of_nat, cBinom_of_nat]
    push_cast [Nat.choose_succ_succ]
    ring
  · push Not at hr
    by_cases hr1 : r = -1
    · subst hr1
      simp [cBinom]
    · have h1 : r + 1 < 0 := by omega
      rw [cBinom_of_neg (n + 1) h1, cBinom_of_neg n hr, cBinom_of_neg n h1]
      ring

private lemma nat_neighbor_choose (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [Nat.choose_succ_succ]
      by_cases hk : k + 1 ≤ n
      · have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        have h3 : (k + 2) * n.choose (k + 2) = (n - (k + 1)) * n.choose (k + 1) := h2
        have h4 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := h1
        zify [hk, show k ≤ n by omega] at h3 h4 ⊢
        linarith
      · have hgt1 : n < k + 1 := by omega
        have hgt2 : n < k + 2 := by omega
        have hsub : n + 1 - (k + 1) = 0 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2, hsub]
        ring

private lemma cBinom_neighbor (n : ℕ) (r : ℤ) :
    (r + 1) * cBinom n (r + 1) = ((n : ℤ) - r) * cBinom n r := by
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    have h1 : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, cBinom_of_nat, cBinom_of_nat]
    by_cases hle : r ≤ n
    · have hnat := nat_neighbor_choose n r
      have hcast : (((r + 1) * n.choose (r + 1) : ℕ) : ℤ) =
          (((n - r) * n.choose r : ℕ) : ℤ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hle] at hcast
      exact hcast
    · have hgt1 : n < r := by omega
      have hgt2 : n < r + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
      ring
  · push Not at hr
    by_cases hr1 : r = -1
    · subst hr1
      simp [cBinom]
    · have h1 : r + 1 < 0 := by omega
      rw [cBinom_of_neg n h1, cBinom_of_neg n hr]
      ring

private lemma cBinom_absorb (n : ℕ) (r : ℤ) :
    ((n : ℤ) + 1 - r) * cBinom (n + 1) r = ((n : ℤ) + 1) * cBinom n r := by
  have hp := cBinom_pascal n (r - 1)
  have hn := cBinom_neighbor n (r - 1)
  have h1 : r - 1 + 1 = r := by ring
  rw [h1] at hp hn
  rw [hp]
  linear_combination -hn

/-! ### Part 2: Generalized Dixon identity via denominator-free WZ telescoping -/

private def zSgn (k : ℤ) : ℤ := if Even k then 1 else -1

private lemma zSgn_succ (k : ℤ) : zSgn (k + 1) = -zSgn k := by
  unfold zSgn
  by_cases h : Even k
  · have h1 : ¬ Even (k + 1) := by
      rcases h with ⟨m, rfl⟩
      intro ⟨t, ht⟩
      omega
    simp [h, h1]
  · have h1 : Even (k + 1) := by
      rcases Int.even_or_odd k with he | ⟨m, rfl⟩
      · exact (h he).elim
      · exact ⟨m + 1, by ring⟩
    simp [h, h1]

private lemma zSgn_nat (m : ℕ) : zSgn (m : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp [zSgn]
  | succ m ih =>
    push_cast
    rw [zSgn_succ, ih, pow_succ]
    ring

private lemma zSgn_add (a b : ℤ) : zSgn (a + b) = zSgn a * zSgn b := by
  unfold zSgn
  rcases Int.even_or_odd a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
  rcases Int.even_or_odd b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have h1 : Even (x + x + (y + y)) := ⟨x + y, by ring⟩
    have h2 : Even (x + x) := ⟨x, rfl⟩
    have h3 : Even (y + y) := ⟨y, rfl⟩
    simp [h1, h2, h3]
  · have h1 : ¬ Even (x + x + (2 * y + 1)) := by intro ⟨t, ht⟩; omega
    have h2 : Even (x + x) := ⟨x, rfl⟩
    have h3 : ¬ Even (2 * y + 1) := by intro ⟨t, ht⟩; omega
    simp [h1, h2, h3]
  · have h1 : ¬ Even (2 * x + 1 + (y + y)) := by intro ⟨t, ht⟩; omega
    have h2 : ¬ Even (2 * x + 1) := by intro ⟨t, ht⟩; omega
    have h3 : Even (y + y) := ⟨y, rfl⟩
    simp [h1, h2, h3]
  · have h1 : Even (2 * x + 1 + (2 * y + 1)) := ⟨x + y + 1, by ring⟩
    have h2 : ¬ Even (2 * x + 1) := by intro ⟨t, ht⟩; omega
    have h3 : ¬ Even (2 * y + 1) := by intro ⟨t, ht⟩; omega
    simp [h1, h2, h3]

private lemma zSgn_neg (a : ℤ) : zSgn (-a) = zSgn a := by
  unfold zSgn
  simp [even_neg]

private def dixonF (a b c : ℕ) (k : ℤ) : ℤ :=
  zSgn k * cBinom (a + b) (a + k) * cBinom (b + c) (b + k) * cBinom (c + a) (c + k)

private def dixonH (a b c : ℕ) (k : ℤ) : ℤ :=
  -zSgn k * ((b : ℤ) + k) * ((c : ℤ) + k) *
    cBinom (a + b) (a + k) * cBinom (b + c) (b + k) * cBinom (c + a + 1) (c + k)

private lemma dixon_wz_step (a b c : ℕ) (k : ℤ) :
    2 * ((a : ℤ) + 1) * ((c : ℤ) + a + 1) * dixonF (a + 1) b c k -
    2 * ((a : ℤ) + b + c + 1) * ((c : ℤ) + a + 1) * dixonF a b c k =
    dixonH a b c (k + 1) - dixonH a b c k := by
  unfold dixonF dixonH
  have h1 : a + 1 + b = (a + b) + 1 := by omega
  have h2 : c + (a + 1) = (c + a) + 1 := by omega
  rw [h1, h2]
  have hpa : cBinom (a + b + 1) (((a + 1 : ℕ) : ℤ) + k) =
      cBinom (a + b) ((a : ℤ) + k) + cBinom (a + b) ((a : ℤ) + k + 1) := by
    have h := cBinom_pascal (a + b) ((a : ℤ) + k)
    have heq : (((a + 1 : ℕ) : ℤ) + k) = (a : ℤ) + k + 1 := by push_cast; ring
    rw [heq]
    exact h
  have hab : (((c + a : ℕ) : ℤ) + 1 - ((c : ℤ) + k)) * cBinom (c + a + 1) ((c : ℤ) + k) =
      (((c + a : ℕ) : ℤ) + 1) * cBinom (c + a) ((c : ℤ) + k) :=
    cBinom_absorb (c + a) ((c : ℤ) + k)
  have hnbX : ((a : ℤ) + k + 1) * cBinom (a + b) ((a : ℤ) + k + 1) =
      (((a + b : ℕ) : ℤ) - ((a : ℤ) + k)) * cBinom (a + b) ((a : ℤ) + k) :=
    cBinom_neighbor (a + b) ((a : ℤ) + k)
  have hnbY : ((b : ℤ) + k + 1) * cBinom (b + c) ((b : ℤ) + k + 1) =
      (((b + c : ℕ) : ℤ) - ((b : ℤ) + k)) * cBinom (b + c) ((b : ℤ) + k) :=
    cBinom_neighbor (b + c) ((b : ℤ) + k)
  have hnbZ : ((c : ℤ) + k + 1) * cBinom (c + a + 1) ((c : ℤ) + k + 1) =
      (((c + a + 1 : ℕ) : ℤ) - ((c : ℤ) + k)) * cBinom (c + a + 1) ((c : ℤ) + k) :=
    cBinom_neighbor (c + a + 1) ((c : ℤ) + k)
  have ha1 : (a : ℤ) + (k + 1) = (a : ℤ) + k + 1 := by ring
  have hb1 : (b : ℤ) + (k + 1) = (b : ℤ) + k + 1 := by ring
  have hc1 : (c : ℤ) + (k + 1) = (c : ℤ) + k + 1 := by ring
  rw [zSgn_succ, ha1, hb1, hc1, hpa]
  push_cast at hab hnbX hnbY hnbZ ⊢
  set X := cBinom (a + b) ((a : ℤ) + k)
  set Xp := cBinom (a + b) ((a : ℤ) + k + 1)
  set Y := cBinom (b + c) ((b : ℤ) + k)
  set Yp := cBinom (b + c) ((b : ℤ) + k + 1)
  set Z := cBinom (c + a + 1) ((c : ℤ) + k)
  set Zp := cBinom (c + a + 1) ((c : ℤ) + k + 1)
  set Z0 := cBinom (c + a) ((c : ℤ) + k)
  set S := zSgn k
  have hYZp : (((b : ℤ) + k + 1) * Yp) * (((c : ℤ) + k + 1) * Zp) =
      ((c : ℤ) - k) * ((a : ℤ) + 1 - k) * Y * Z := by
    rw [hnbY, hnbZ]
    ring
  have hZ0 : ((c : ℤ) + a + 1) * Z0 = ((a : ℤ) + 1 - k) * Z := by
    linear_combination -hab
  have hXrel : ((a : ℤ) + k + 1) * Xp = ((b : ℤ) - k) * X := by
    linear_combination hnbX
  linear_combination
    -2 * ((a : ℤ) + b + c + 1) * S * X * Y * hZ0
    - S * Xp * hYZp
    + S * Y * Z * (2 * (a : ℤ) + c - k + 2) * hXrel

private lemma dixonF_eq_zero_of_lt (a b c : ℕ) {k : ℤ} (hk : k < -(a : ℤ)) :
    dixonF a b c k = 0 := by
  unfold dixonF
  rw [cBinom_of_neg (a + b) (by omega)]
  ring

private lemma dixonF_eq_zero_of_gt (a b c : ℕ) {k : ℤ} (hk : (a : ℤ) < k) :
    dixonF a b c k = 0 := by
  unfold dixonF
  rw [cBinom_of_gt (c + a) (by push_cast; omega)]
  ring

private lemma dixonH_eq_zero_of_lt (a b c : ℕ) {k : ℤ} (hk : k < -(a : ℤ)) :
    dixonH a b c k = 0 := by
  unfold dixonH
  rw [cBinom_of_neg (a + b) (by omega)]
  ring

private lemma dixonH_eq_zero_of_gt (a b c : ℕ) {k : ℤ} (hk : (a : ℤ) + 1 < k) :
    dixonH a b c k = 0 := by
  unfold dixonH
  rw [cBinom_of_gt (c + a + 1) (by push_cast; omega)]
  ring

private def dixonSum (a b c : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-(a : ℤ)) (a : ℤ), dixonF a b c k

private lemma dixonSum_eq_Icc (a b c : ℕ) (L R : ℤ)
    (hL : L ≤ -(a : ℤ)) (hR : (a : ℤ) ≤ R) :
    ∑ k ∈ Finset.Icc L R, dixonF a b c k = dixonSum a b c := by
  unfold dixonSum
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k _ hnot
    rw [Finset.mem_Icc] at hnot
    by_cases h1 : k < -(a : ℤ)
    · exact dixonF_eq_zero_of_lt a b c h1
    · exact dixonF_eq_zero_of_gt a b c (by omega)

private lemma sum_Icc_telescope (f : ℤ → ℤ) (L R : ℤ) (h : L ≤ R + 1) :
    ∑ k ∈ Finset.Icc L R, (f (k + 1) - f k) = f (R + 1) - f L := by
  have hn : 0 ≤ R + 1 - L := by omega
  lift (R + 1 - L) to ℕ using hn with n hn_eq
  have hR : R = L + n - 1 := by omega
  subst hR
  clear h hn_eq
  induction n with
  | zero =>
    have hempty : Finset.Icc L (L + (0 : ℕ) - 1) = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    have h0 : L + (0 : ℕ) - 1 + 1 = L := by omega
    rw [h0]
    ring
  | succ n ih =>
    have hsplit : Finset.Icc L (L + ((n + 1 : ℕ) : ℤ) - 1) =
        insert (L + (n : ℤ)) (Finset.Icc L (L + (n : ℤ) - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (L + (n : ℤ)) ∉ Finset.Icc L (L + (n : ℤ) - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    have h1 : L + (n : ℤ) - 1 + 1 = L + (n : ℤ) := by omega
    have h2 : L + ((n + 1 : ℕ) : ℤ) - 1 + 1 = L + (n : ℤ) + 1 := by push_cast; ring
    rw [h1, h2]
    ring

private lemma dixonSum_succ (a b c : ℕ) :
    ((a : ℤ) + 1) * dixonSum (a + 1) b c =
    ((a : ℤ) + b + c + 1) * dixonSum a b c := by
  have hL : -(a : ℤ) - 1 ≤ -(((a + 1 : ℕ) : ℤ)) := by push_cast; omega
  have hR : (((a + 1 : ℕ) : ℤ)) ≤ (a : ℤ) + 1 := by push_cast; omega
  have hS1 := dixonSum_eq_Icc (a + 1) b c (-(a : ℤ) - 1) ((a : ℤ) + 1) hL hR
  have hS0 := dixonSum_eq_Icc a b c (-(a : ℤ) - 1) ((a : ℤ) + 1) (by omega) (by omega)
  have hsum :
      ∑ k ∈ Finset.Icc (-(a : ℤ) - 1) ((a : ℤ) + 1),
        (2 * ((a : ℤ) + 1) * ((c : ℤ) + a + 1) * dixonF (a + 1) b c k -
         2 * ((a : ℤ) + b + c + 1) * ((c : ℤ) + a + 1) * dixonF a b c k) =
      ∑ k ∈ Finset.Icc (-(a : ℤ) - 1) ((a : ℤ) + 1),
        (dixonH a b c (k + 1) - dixonH a b c k) := by
    apply Finset.sum_congr rfl
    intro k _
    exact dixon_wz_step a b c k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS0] at hsum
  rw [sum_Icc_telescope (dixonH a b c) (-(a : ℤ) - 1) ((a : ℤ) + 1) (by omega)] at hsum
  rw [dixonH_eq_zero_of_gt a b c (by omega), dixonH_eq_zero_of_lt a b c (by omega)] at hsum
  have hne : (2 : ℤ) * ((c : ℤ) + a + 1) ≠ 0 := by omega
  have hfac :
      2 * ((c : ℤ) + a + 1) *
        (((a : ℤ) + 1) * dixonSum (a + 1) b c - ((a : ℤ) + b + c + 1) * dixonSum a b c) = 0 := by
    linarith
  have h0 := (mul_eq_zero.mp hfac).resolve_left hne
  linarith

private lemma dixonSum_zero (b c : ℕ) :
    dixonSum 0 b c * (b.factorial : ℤ) * (c.factorial : ℤ) = ((b + c).factorial : ℤ) := by
  unfold dixonSum dixonF
  have hIcc : Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ) = {0} := by decide
  rw [hIcc, Finset.sum_singleton]
  have h0e : Even (0 : ℤ) := ⟨0, rfl⟩
  simp only [zSgn, h0e, ite_true, Nat.cast_zero, add_zero, zero_add]
  have hcb0 : cBinom b 0 = 1 := by simp [cBinom]
  rw [hcb0, cBinom_of_nat (b + c) b, cBinom_of_nat c c]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, mul_one]
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b c)
  rw [Nat.add_sub_cancel_left] at hnat
  exact_mod_cast hnat

private lemma dixon_identity (a b c : ℕ) :
    dixonSum a b c * (a.factorial : ℤ) * (b.factorial : ℤ) * (c.factorial : ℤ) =
    ((a + b + c).factorial : ℤ) := by
  induction a with
  | zero =>
    simpa [Nat.factorial_zero] using dixonSum_zero b c
  | succ a ih =>
    have hstep := dixonSum_succ a b c
    have hfac1 : ((a + 1).factorial : ℤ) = ((a : ℤ) + 1) * (a.factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((a + 1 + b + c).factorial : ℤ) =
        ((a : ℤ) + b + c + 1) * ((a + b + c).factorial : ℤ) := by
      have hord : a + 1 + b + c = (a + b + c) + 1 := by omega
      rw [hord, Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2]
    calc
      dixonSum (a + 1) b c * (((a : ℤ) + 1) * (a.factorial : ℤ)) *
          (b.factorial : ℤ) * (c.factorial : ℤ)
        = (((a : ℤ) + 1) * dixonSum (a + 1) b c) *
            (a.factorial : ℤ) * (b.factorial : ℤ) * (c.factorial : ℤ) := by ring
      _ = (((a : ℤ) + b + c + 1) * dixonSum a b c) *
            (a.factorial : ℤ) * (b.factorial : ℤ) * (c.factorial : ℤ) := by rw [hstep]
      _ = ((a : ℤ) + b + c + 1) *
            (dixonSum a b c * (a.factorial : ℤ) * (b.factorial : ℤ) * (c.factorial : ℤ)) := by ring
      _ = ((a : ℤ) + b + c + 1) * ((a + b + c).factorial : ℤ) := by rw [ih]

/-! ### Part 3: Exact factorial closed forms of `a(2*m)` and `a(2*m + 1)` -/

private lemma sum_range_symm_neg_cube (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (2 * m),
      (-1 : ℤ) ^ j * (((2 * m - 1).choose j : ℤ) ^ 3) = 0 := by
  set S := ∑ j ∈ Finset.range (2 * m), (-1 : ℤ) ^ j * (((2 * m - 1).choose j : ℤ) ^ 3)
  have hrev : S = -S := by
    change ∑ j ∈ Finset.range (2 * m), (-1 : ℤ) ^ j * (((2 * m - 1).choose j : ℤ) ^ 3) =
      -∑ j ∈ Finset.range (2 * m), (-1 : ℤ) ^ j * (((2 * m - 1).choose j : ℤ) ^ 3)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun j => 2 * m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨2 * m - 1 - j, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp only; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hle : j ≤ 2 * m - 1 := by omega
      rw [Nat.choose_symm hle]
      have hpow : (-1 : ℤ) ^ (2 * m - 1 - j) = -((-1 : ℤ) ^ j) := by
        have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
        have h1 : (-1 : ℤ) ^ (2 * m - 1 - j) * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (2 * m - 1) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hodd.neg_one_pow] at h1
        have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨j, by ring⟩]
        calc
          (-1 : ℤ) ^ (2 * m - 1 - j) =
              ((-1 : ℤ) ^ (2 * m - 1 - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by
                rw [mul_assoc, h2, mul_one]
          _ = -1 * (-1 : ℤ) ^ j := by rw [h1]
          _ = -((-1 : ℤ) ^ j) := by ring
      rw [hpow]
      ring
  linarith

private lemma a_even_eq_dixon (m : ℕ) (hm : 1 ≤ m) :
    2 * a (2 * m) = (-1 : ℤ) ^ m * dixonSum m m (m - 1) := by
  have hsub : m + (m - 1) = 2 * m - 1 := by omega
  have hsub2 : (m - 1) + m = 2 * m - 1 := by omega
  have hsumD : dixonSum m m (m - 1) =
      ∑ j ∈ Finset.range (2 * m),
        zSgn ((j : ℤ) - m) * ((2 * m).choose j : ℤ) *
          ((2 * m - 1).choose j : ℤ) * cBinom (2 * m - 1) ((j : ℤ) - 1) := by
    have hdrop : dixonSum m m (m - 1) =
        ∑ k ∈ Finset.Icc (-(m : ℤ)) ((m : ℤ) - 1), dixonF m m (m - 1) k := by
      unfold dixonSum
      symm
      apply Finset.sum_subset
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        have hkm : k = (m : ℤ) := by omega
        subst hkm
        unfold dixonF
        rw [hsub, cBinom_of_gt (2 * m - 1) (by omega)]
        ring
    rw [hdrop]
    symm
    refine Finset.sum_nbij (fun j => (j : ℤ) - m) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨(k + m).toNat, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp only; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      unfold dixonF
      have ha : (m : ℤ) + ((j : ℤ) - m) = (j : ℤ) := by ring
      have hc : ((m - 1 : ℕ) : ℤ) + ((j : ℤ) - m) = (j : ℤ) - 1 := by omega
      have h2m : m + m = 2 * m := by omega
      rw [h2m, hsub, hsub2, ha, hc, cBinom_of_nat (2 * m) j, cBinom_of_nat (2 * m - 1) j]
  have hmul : (-1 : ℤ) ^ m * dixonSum m m (m - 1) =
      ∑ j ∈ Finset.range (2 * m),
        (-1 : ℤ) ^ j * ((2 * m).choose j : ℤ) *
          ((2 * m - 1).choose j : ℤ) * cBinom (2 * m - 1) ((j : ℤ) - 1) := by
    rw [hsumD, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsgn : (-1 : ℤ) ^ m * zSgn ((j : ℤ) - m) = (-1 : ℤ) ^ j := by
      have h1 : (j : ℤ) - m = (j : ℤ) + -(m : ℤ) := by ring
      rw [h1, zSgn_add, zSgn_neg, zSgn_nat, zSgn_nat]
      have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨m, by ring⟩]
      calc
        (-1 : ℤ) ^ m * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ m) =
            ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * (-1 : ℤ) ^ j := by ring
        _ = (-1 : ℤ) ^ j := by rw [hsq, one_mul]
    linear_combination
      ((2 * m).choose j : ℤ) * ((2 * m - 1).choose j : ℤ) *
        cBinom (2 * m - 1) ((j : ℤ) - 1) * hsgn
  have h2m_pascal : ∀ j : ℕ, ((2 * m).choose j : ℤ) =
      ((2 * m - 1).choose j : ℤ) + cBinom (2 * m - 1) ((j : ℤ) - 1) := by
    intro j
    have h1 : 2 * m = (2 * m - 1) + 1 := by omega
    have h2 := cBinom_pascal (2 * m - 1) ((j : ℤ) - 1)
    have h3 : (j : ℤ) - 1 + 1 = (j : ℤ) := by ring
    rw [h3, cBinom_of_nat, cBinom_of_nat] at h2
    conv_lhs => rw [h1]
    rw [h2]
    ring
  set U := ∑ j ∈ Finset.range (2 * m),
      (-1 : ℤ) ^ j * (((2 * m - 1).choose j : ℤ) ^ 2) * cBinom (2 * m - 1) ((j : ℤ) - 1)
  set V := ∑ j ∈ Finset.range (2 * m),
      (-1 : ℤ) ^ j * ((2 * m - 1).choose j : ℤ) * (cBinom (2 * m - 1) ((j : ℤ) - 1)) ^ 2
  have ha_eq : a (2 * m) = U := by
    unfold a
    have h0 := sum_range_symm_neg_cube m hm
    have hsplit : ∑ j ∈ Finset.range (2 * m),
        (-1 : ℤ) ^ j * ((2 * m).choose j : ℤ) * ((2 * m - 1).choose j : ℤ) ^ 2 =
        (∑ j ∈ Finset.range (2 * m), (-1 : ℤ) ^ j * ((2 * m - 1).choose j : ℤ) ^ 3) + U := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [h2m_pascal j]
      ring
    linarith
  have hD_eq : (-1 : ℤ) ^ m * dixonSum m m (m - 1) = U + V := by
    rw [hmul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [h2m_pascal j]
    ring
  have hUV : U = V := by
    change ∑ j ∈ Finset.range (2 * m),
        (-1 : ℤ) ^ j * (((2 * m - 1).choose j : ℤ) ^ 2) * cBinom (2 * m - 1) ((j : ℤ) - 1) =
      ∑ j ∈ Finset.range (2 * m),
        (-1 : ℤ) ^ j * ((2 * m - 1).choose j : ℤ) * (cBinom (2 * m - 1) ((j : ℤ) - 1)) ^ 2
    have hdropU : ∀ f : ℕ → ℤ, f 0 = 0 →
        ∑ j ∈ Finset.range (2 * m), f j = ∑ j ∈ Finset.Ico 1 (2 * m), f j := by
      intro f hf
      have h1 : Finset.range (2 * m) = insert 0 (Finset.Ico 1 (2 * m)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0 : (0 : ℕ) ∉ Finset.Ico 1 (2 * m) := by simp
      rw [h1, Finset.sum_insert h0, hf, zero_add]
    rw [hdropU _ (by simp [cBinom]), hdropU _ (by simp [cBinom])]
    refine Finset.sum_nbij (fun j => 2 * m - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨2 * m - j, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_Ico]; omega
      · dsimp only; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1 : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
      have hj2 : (((2 * m - j : ℕ) : ℤ) - 1) = ((2 * m - 1 - j : ℕ) : ℤ) := by omega
      rw [hj1, hj2, cBinom_of_nat, cBinom_of_nat]
      have hsym1 : (2 * m - 1).choose (2 * m - j) = (2 * m - 1).choose (j - 1) := by
        have h := Nat.choose_symm (show j - 1 ≤ 2 * m - 1 by omega)
        have heq : 2 * m - 1 - (j - 1) = 2 * m - j := by omega
        rw [heq] at h
        exact h
      have hsym2 : (2 * m - 1).choose (2 * m - 1 - j) = (2 * m - 1).choose j :=
        Nat.choose_symm (show j ≤ 2 * m - 1 by omega)
      have hpow : (-1 : ℤ) ^ (2 * m - j) = (-1 : ℤ) ^ j := by
        have h1 : (-1 : ℤ) ^ (2 * m - j) * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
          exact (even_two_mul m).neg_one_pow
        have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, ← two_mul]
          exact (even_two_mul j).neg_one_pow
        calc
          (-1 : ℤ) ^ (2 * m - j) =
              ((-1 : ℤ) ^ (2 * m - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by
                rw [mul_assoc, h2, mul_one]
          _ = (-1 : ℤ) ^ j := by rw [h1, one_mul]
      rw [hsym1, hsym2, hpow]
      ring
  linarith

private lemma a_even_factorial (m : ℕ) (hm : 1 ≤ m) :
    6 * a (2 * m) * ((m.factorial : ℤ) ^ 3) = (-1 : ℤ) ^ m * ((3 * m).factorial : ℤ) := by
  have hd := dixon_identity m m (m - 1)
  have heq := a_even_eq_dixon m hm
  have h3m : m + m + (m - 1) = 3 * m - 1 := by omega
  rw [h3m] at hd
  have hfac_m : (m.factorial : ℤ) = (m : ℤ) * ((m - 1).factorial : ℤ) := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast
    have h2 : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
    rw [h2]
  have hfac_3m : ((3 * m).factorial : ℤ) = (3 * (m : ℤ)) * ((3 * m - 1).factorial : ℤ) := by
    have h1 : 3 * m = (3 * m - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast
    have h2 : ((3 * m - 1 : ℕ) : ℤ) + 1 = 3 * (m : ℤ) := by omega
    rw [h2]
  calc
    6 * a (2 * m) * ((m.factorial : ℤ) ^ 3)
      = 3 * (2 * a (2 * m)) * ((m.factorial : ℤ) * (m.factorial : ℤ) * (m.factorial : ℤ)) := by ring
    _ = 3 * ((-1 : ℤ) ^ m * dixonSum m m (m - 1)) *
          ((m.factorial : ℤ) * (m.factorial : ℤ) * ((m : ℤ) * ((m - 1).factorial : ℤ))) := by
            rw [heq, hfac_m]
    _ = (-1 : ℤ) ^ m * (3 * (m : ℤ)) *
          (dixonSum m m (m - 1) * (m.factorial : ℤ) * (m.factorial : ℤ) *
            ((m - 1).factorial : ℤ)) := by ring
    _ = (-1 : ℤ) ^ m * (3 * (m : ℤ)) * ((3 * m - 1).factorial : ℤ) := by rw [hd]
    _ = (-1 : ℤ) ^ m * ((3 * m).factorial : ℤ) := by rw [hfac_3m]; ring

private lemma a_odd_eq_dixon (m : ℕ) :
    (2 * (m : ℤ) + 1) * a (2 * m + 1) =
    ((m : ℤ) + 1) * (-1 : ℤ) ^ m * dixonSum (m + 1) m m := by
  have hD : (-1 : ℤ) ^ m * dixonSum (m + 1) m m =
      ∑ j ∈ Finset.range (2 * m + 1),
        (-1 : ℤ) ^ j * ((2 * m + 1).choose (j + 1) : ℤ) *
          ((2 * m).choose j : ℤ) * ((2 * m + 1).choose j : ℤ) := by
    have hsumD : dixonSum (m + 1) m m =
        ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), dixonF (m + 1) m m k := by
      unfold dixonSum
      symm
      apply Finset.sum_subset
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        push_cast; omega
      · intro k _ hnot
        rw [Finset.mem_Icc] at hnot
        unfold dixonF
        by_cases h1 : k < -(m : ℤ)
        · rw [cBinom_of_neg (m + m) (by omega)]; ring
        · rw [cBinom_of_gt (m + m) (by push_cast; omega)]; ring
    rw [hsumD, Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun j => (j : ℤ) - m) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j1 _ j2 _ heq
      dsimp only at heq
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨(k + m).toNat, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp only; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      unfold dixonF
      have h1 : m + 1 + m = 2 * m + 1 := by omega
      have h2 : m + m = 2 * m := by omega
      have h3 : m + (m + 1) = 2 * m + 1 := by omega
      have ha : ((m + 1 : ℕ) : ℤ) + ((j : ℤ) - m) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      have hb : (m : ℤ) + ((j : ℤ) - m) = (j : ℤ) := by ring
      rw [h1, h2, h3, ha, hb, cBinom_of_nat, cBinom_of_nat, cBinom_of_nat]
      have hsgn : (-1 : ℤ) ^ m * zSgn ((j : ℤ) - m) = (-1 : ℤ) ^ j := by
        have hx : (j : ℤ) - m = (j : ℤ) + -(m : ℤ) := by ring
        rw [hx, zSgn_add, zSgn_neg, zSgn_nat, zSgn_nat]
        have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨m, by ring⟩]
        calc
          (-1 : ℤ) ^ m * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ m) =
              ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * (-1 : ℤ) ^ j := by ring
          _ = (-1 : ℤ) ^ j := by rw [hsq, one_mul]
      linear_combination
        -((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) *
          ((2 * m + 1).choose j : ℤ) * hsgn
  have hsym : ∑ j ∈ Finset.range (2 * m + 1),
      (-1 : ℤ) ^ j * ((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) ^ 2 =
      a (2 * m + 1) := by
    unfold a
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub]
    refine Finset.sum_nbij (fun j => 2 * m - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨2 * m - j, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp only; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have h1 : (2 * m + 1).choose (j + 1) = (2 * m + 1).choose (2 * m - j) := by
        have h := Nat.choose_symm (show 2 * m - j ≤ 2 * m + 1 by omega)
        have heq : 2 * m + 1 - (2 * m - j) = j + 1 := by omega
        rw [heq] at h
        exact h
      have h2 : (2 * m).choose (2 * m - j) = (2 * m).choose j :=
        Nat.choose_symm (show j ≤ 2 * m by omega)
      have hpow : (-1 : ℤ) ^ (2 * m - j) = (-1 : ℤ) ^ j := by
        have h0 : (-1 : ℤ) ^ (2 * m - j) * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
          exact (even_two_mul m).neg_one_pow
        have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, ← two_mul]
          exact (even_two_mul j).neg_one_pow
        calc
          (-1 : ℤ) ^ (2 * m - j) =
              ((-1 : ℤ) ^ (2 * m - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by
                rw [mul_assoc, hsq, mul_one]
          _ = (-1 : ℤ) ^ j := by rw [h0, one_mul]
      rw [h1, h2, hpow]
  have hpoint : ∀ j ∈ Finset.range (2 * m + 1),
      (2 * (m : ℤ) + 1) * (((2 * m + 1).choose j : ℤ) * ((2 * m).choose j : ℤ) ^ 2 +
        ((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) ^ 2) =
      (2 * (m : ℤ) + 2) * (((2 * m + 1).choose (j + 1) : ℤ) *
        ((2 * m).choose j : ℤ) * ((2 * m + 1).choose j : ℤ)) := by
    intro j _
    have h1 := cBinom_absorb (2 * m) (j : ℤ)
    rw [cBinom_of_nat, cBinom_of_nat] at h1
    push_cast at h1
    have hnb := cBinom_neighbor (2 * m + 1) (j : ℤ)
    have hj1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hj1, cBinom_of_nat, cBinom_of_nat] at hnb
    push_cast at hnb
    have h2 : ((j : ℤ) + 1) * ((2 * m + 1).choose (j + 1) : ℤ) =
        (2 * (m : ℤ) + 1) * ((2 * m).choose j : ℤ) := by
      rw [hnb, h1]
    linear_combination
      -((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) * h1
      - ((2 * m + 1).choose j : ℤ) * ((2 * m).choose j : ℤ) * h2
  have htot : 2 * (2 * (m : ℤ) + 1) * a (2 * m + 1) =
      (2 * (m : ℤ) + 2) * ((-1 : ℤ) ^ m * dixonSum (m + 1) m m) := by
    rw [hD, Finset.mul_sum]
    have hL : 2 * (2 * (m : ℤ) + 1) * a (2 * m + 1) =
        ∑ j ∈ Finset.range (2 * m + 1),
          (-1 : ℤ) ^ j * ((2 * (m : ℤ) + 1) *
            (((2 * m + 1).choose j : ℤ) * ((2 * m).choose j : ℤ) ^ 2 +
             ((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) ^ 2)) := by
      have h2a : 2 * a (2 * m + 1) =
          a (2 * m + 1) + ∑ j ∈ Finset.range (2 * m + 1),
            (-1 : ℤ) ^ j * ((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) ^ 2 := by
        rw [hsym]; ring
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      calc
        2 * (2 * (m : ℤ) + 1) * a (2 * m + 1)
          = (2 * (m : ℤ) + 1) * (2 * a (2 * m + 1)) := by ring
        _ = (2 * (m : ℤ) + 1) *
              (a (2 * m + 1) + ∑ j ∈ Finset.range (2 * m + 1),
                (-1 : ℤ) ^ j * ((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) ^ 2) := by
                  rw [h2a]
        _ = (2 * (m : ℤ) + 1) *
              ∑ j ∈ Finset.range (2 * m + 1),
                ((-1 : ℤ) ^ j * ((2 * m + 1).choose j : ℤ) * ((2 * m).choose j : ℤ) ^ 2 +
                 (-1 : ℤ) ^ j * ((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) ^ 2) := by
                  unfold a; rw [hsub, Finset.sum_add_distrib]
        _ = ∑ j ∈ Finset.range (2 * m + 1),
              (-1 : ℤ) ^ j * ((2 * (m : ℤ) + 1) *
                (((2 * m + 1).choose j : ℤ) * ((2 * m).choose j : ℤ) ^ 2 +
                 ((2 * m + 1).choose (j + 1) : ℤ) * ((2 * m).choose j : ℤ) ^ 2)) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
    rw [hL]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpoint j hj]
    ring
  linarith

private lemma a_odd_factorial (m : ℕ) :
    (2 * (m : ℤ) + 1) * a (2 * m + 1) * ((m.factorial : ℤ) ^ 3) =
    (-1 : ℤ) ^ m * ((3 * m + 1).factorial : ℤ) := by
  have hd := dixon_identity (m + 1) m m
  have heq := a_odd_eq_dixon m
  have h3m : m + 1 + m + m = 3 * m + 1 := by omega
  rw [h3m] at hd
  have hfac : ((m + 1).factorial : ℤ) = ((m : ℤ) + 1) * (m.factorial : ℤ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac] at hd
  calc
    (2 * (m : ℤ) + 1) * a (2 * m + 1) * ((m.factorial : ℤ) ^ 3)
      = ((m : ℤ) + 1) * (-1 : ℤ) ^ m * dixonSum (m + 1) m m * ((m.factorial : ℤ) ^ 3) := by
          rw [heq]
    _ = (-1 : ℤ) ^ m *
          (dixonSum (m + 1) m m * (((m : ℤ) + 1) * (m.factorial : ℤ)) *
            (m.factorial : ℤ) * (m.factorial : ℤ)) := by ring
    _ = (-1 : ℤ) ^ m * ((3 * m + 1).factorial : ℤ) := by rw [hd]

/-! ### Part 4: `p`-free truncated factorials and supercongruences in `ZMod (p ^ (3 * k))` -/

private def nonMul (p N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun j => ¬ p ∣ j)

private def Fp (p N : ℕ) : ℕ :=
  ∏ j ∈ nonMul p N, j

private lemma Fp_zero (p : ℕ) : Fp p 0 = 1 := by
  simp [Fp, nonMul]

private lemma Fp_succ_of_dvd {p N : ℕ} (h : p ∣ N) : Fp p (N + 1) = Fp p N := by
  unfold Fp nonMul
  rw [Finset.range_add_one, Finset.filter_insert, if_neg (not_not.mpr h)]

private lemma Fp_succ_of_not_dvd {p N : ℕ} (h : ¬ p ∣ N) : Fp p (N + 1) = N * Fp p N := by
  unfold Fp nonMul
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h]
  have hnot : N ∉ (Finset.range N).filter (fun j => ¬ p ∣ j) := by
    simp
  rw [Finset.prod_insert hnot]

private lemma factorial_decomp (p : ℕ) (hp : 0 < p) (N : ℕ) :
    N.factorial = p ^ (N / p) * (N / p).factorial * Fp p (N + 1) := by
  induction N with
  | zero =>
    have h0 : p ∣ 0 := dvd_zero p
    simp [Fp_succ_of_dvd h0, Fp_zero]
  | succ N ih =>
    by_cases h : p ∣ N + 1
    · rcases h with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hne
        · omega
        · exact Nat.pos_of_ne_zero hne
      have hdiv1 : (N + 1) / p = q := by
        rw [hq, Nat.mul_div_cancel_left q hp]
      have hdiv0 : N / p = q - 1 := by
        have hN : N = p * (q - 1) + (p - 1) := by
          have : p * q = p * (q - 1) + p := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [hN, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
      have hq_eq : q = (N / p) + 1 := by omega
      rw [Nat.factorial_succ, ih, Fp_succ_of_dvd ⟨q, hq⟩, hdiv1, hq_eq,
        pow_succ, Nat.factorial_succ]
      have hNp : N + 1 = p * (N / p + 1) := by rw [hq, hq_eq]
      rw [hNp]
      ring
    · have hdiv : (N + 1) / p = N / p := by
        have hm := Nat.div_add_mod N p
        have hlt : N % p < p := Nat.mod_lt N hp
        have hlt1 : N % p + 1 < p := by
          by_contra hge
          have heq : N % p + 1 = p := by omega
          apply h
          refine ⟨N / p + 1, ?_⟩
          have : p * (N / p + 1) = p * (N / p) + p := by ring
          omega
        have hN1 : N + 1 = p * (N / p) + (N % p + 1) := by omega
        rw [hN1, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt1, add_zero]
      rw [Nat.factorial_succ, ih, Fp_succ_of_not_dvd h, hdiv]
      ring

private lemma coprime_Fp {p : ℕ} (hp : p.Prime) (N : ℕ) : Nat.Coprime (Fp p N) p := by
  unfold Fp
  refine Nat.Coprime.prod_left ?_
  intro j hj
  simp only [nonMul, Finset.mem_filter] at hj
  exact (hp.coprime_iff_not_dvd.mpr hj.2).symm

private lemma isUnit_natCast_zmod_pow {p k a : ℕ} (hcop : Nat.Coprime a p) :
    IsUnit (a : ZMod (p ^ k)) := by
  exact (ZMod.isUnit_iff_coprime a (p ^ k)).mpr (hcop.pow_right k)

private lemma isUnit_of_not_dvd {p k j : ℕ} (hp : p.Prime) (hj : ¬ p ∣ j) :
    IsUnit (j : ZMod (p ^ k)) :=
  isUnit_natCast_zmod_pow ((hp.coprime_iff_not_dvd.mpr hj).symm)

private lemma isUnit_two_zmod_pow {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (2 : ZMod (p ^ m)) := by
  have h : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  exact_mod_cast isUnit_of_not_dvd (k := m) hp h

private lemma isUnit_three_zmod_pow {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (3 : ZMod (p ^ m)) := by
  have h : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  exact_mod_cast isUnit_of_not_dvd (k := m) hp h

private lemma isUnit_six_zmod_pow {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (6 : ZMod (p ^ m)) := by
  have h : ¬ p ∣ 6 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide) hd
    have h56 : p = 5 ∨ p = 6 := by omega
    rcases h56 with rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
  exact_mod_cast isUnit_of_not_dvd (k := m) hp h

private lemma isUnit_sixteen_zmod_pow {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (16 : ZMod (p ^ m)) := by
  have h : ¬ p ∣ 16 := by
    intro hd
    have h2 : p ∣ 2 ^ 4 := by simpa using hd
    have := hp.dvd_of_dvd_pow h2
    have := Nat.le_of_dvd (by decide) this
    omega
  exact_mod_cast isUnit_of_not_dvd (k := m) hp h

private lemma not_dvd_sub_of_dvd {p B j : ℕ} (hpB : p ∣ B) (hj : ¬ p ∣ j) (hle : j ≤ B) :
    ¬ p ∣ (B - j) := by
  intro hdvd
  apply hj
  rcases hpB with ⟨a, ha⟩
  rcases hdvd with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  rw [Nat.mul_sub]
  omega

private lemma zmod_inv_eq_of_isUnit {m : ℕ} (a : ZMod m) (h : IsUnit a) :
    a * a⁻¹ = 1 :=
  ZMod.mul_inv_of_unit a h

private lemma prod_add_cube_zero {m : ℕ} (S : Finset ℕ) (A : ZMod m)
    (hA3 : A ^ 3 = 0) (hu : ∀ j ∈ S, IsUnit (j : ZMod m)) :
    2 * ∏ j ∈ S, (A + (j : ZMod m)) =
    (∏ j ∈ S, (j : ZMod m)) *
      (2 + 2 * A * (∑ j ∈ S, (j : ZMod m)⁻¹) +
        A ^ 2 * ((∑ j ∈ S, (j : ZMod m)⁻¹) ^ 2 - ∑ j ∈ S, ((j : ZMod m)⁻¹) ^ 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hua : IsUnit (a : ZMod m) := hu a (Finset.mem_insert_self a s)
    have hus : ∀ j ∈ s, IsUnit (j : ZMod m) := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have ihs := ih hus
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul_inv : (a : ZMod m) * (a : ZMod m)⁻¹ = 1 := zmod_inv_eq_of_isUnit (a : ZMod m) hua
    set P := ∏ j ∈ s, (j : ZMod m)
    set Q := ∏ j ∈ s, (A + (j : ZMod m))
    set s1 := ∑ j ∈ s, (j : ZMod m)⁻¹
    set s2 := ∑ j ∈ s, ((j : ZMod m)⁻¹) ^ 2
    set u := (a : ZMod m)
    set v := (a : ZMod m)⁻¹
    calc
      2 * ((A + u) * Q) = (A + u) * (2 * Q) := by ring
      _ = (A + u) * (P * (2 + 2 * A * s1 + A ^ 2 * (s1 ^ 2 - s2))) := by rw [ihs]
      _ = (u * P) * (2 + 2 * A * (v + s1) + A ^ 2 * ((v + s1) ^ 2 - (v ^ 2 + s2)))
          + P * (1 - u * v) * (2 * A + 2 * A ^ 2 * s1)
          + P * (A ^ 3) * (s1 ^ 2 - s2) := by ring
      _ = (u * P) * (2 + 2 * A * (v + s1) + A ^ 2 * ((v + s1) ^ 2 - (v ^ 2 + s2))) := by
          rw [hmul_inv, hA3]; ring

private lemma sum_inv_sq_zmod_pk {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ∑ j ∈ nonMul p (p ^ k), ((j : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set S : ZMod (p ^ k) := ∑ j ∈ nonMul p (p ^ k), ((j : ZMod (p ^ k))⁻¹) ^ 2
  have hval_nd : ∀ u : (ZMod (p ^ k))ˣ, ¬ p ∣ (u : ZMod (p ^ k)).val := by
    intro u hdvd
    have hu : IsUnit (((u : ZMod (p ^ k)).val : ZMod (p ^ k))) := by
      rw [ZMod.natCast_zmod_val]; exact u.isUnit
    have hcop : Nat.Coprime (u : ZMod (p ^ k)).val (p ^ k) :=
      (ZMod.isUnit_iff_coprime _ _).mp hu
    have h1 : p ∣ Nat.gcd (u : ZMod (p ^ k)).val (p ^ k) :=
      Nat.dvd_gcd hdvd (dvd_pow_self p (by omega))
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hbij : ∑ u : (ZMod (p ^ k))ˣ, (((u : ZMod (p ^ k))⁻¹) ^ 2) = S := by
    symm
    refine Finset.sum_nbij (fun j =>
      if h : ¬ p ∣ j then (isUnit_of_not_dvd (k := k) hp h).unit else 1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range] at hj1 hj2
      dsimp only at heq
      rw [dif_pos hj1.2, dif_pos hj2.2] at heq
      have hcast : (j1 : ZMod (p ^ k)) = (j2 : ZMod (p ^ k)) := by
        have := congrArg Units.val heq
        simpa using this
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hj1.1, ZMod.val_natCast_of_lt hj2.1] at hv
    · intro u _
      refine ⟨(u : ZMod (p ^ k)).val, ?_, ?_⟩
      · rw [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range]
        exact ⟨ZMod.val_lt _, hval_nd u⟩
      · dsimp only
        rw [dif_pos (hval_nd u)]
        ext
        simp
    · intro j hj
      have hjnd : ¬ p ∣ j := (Finset.mem_filter.mp hj).2
      rw [dif_pos hjnd]
      simp
  have h2u : IsUnit (2 : ZMod (p ^ k)) := isUnit_two_zmod_pow hp hp5
  have h3u : IsUnit (3 : ZMod (p ^ k)) := isUnit_three_zmod_pow hp hp5
  set u2 : (ZMod (p ^ k))ˣ := h2u.unit
  have hscale : (4 : ZMod (p ^ k)) * S = S := by
    have hreindex : S =
        ∑ u : (ZMod (p ^ k))ˣ, ((((u2 * u : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))⁻¹) ^ 2) := by
      rw [← hbij]
      symm
      exact Equiv.sum_comp (Equiv.mulLeft u2) (fun u : (ZMod (p ^ k))ˣ => (((u : ZMod (p ^ k))⁻¹) ^ 2))
    have hfac : S = ((2 : ZMod (p ^ k))⁻¹) ^ 2 * S := by
      conv_lhs => rw [hreindex]
      rw [← hbij, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      have hmul : ((u2 * u : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
          (2 : ZMod (p ^ k)) * (u : ZMod (p ^ k)) := by simp [u2]
      rw [hmul]
      have hinv_eq : ((2 : ZMod (p ^ k)) * (u : ZMod (p ^ k)))⁻¹ =
          (2 : ZMod (p ^ k))⁻¹ * (u : ZMod (p ^ k))⁻¹ := by
        have h1 : ((2 : ZMod (p ^ k)) * (u : ZMod (p ^ k))) *
            ((2 : ZMod (p ^ k))⁻¹ * (u : ZMod (p ^ k))⁻¹) = 1 := by
          calc
            ((2 : ZMod (p ^ k)) * (u : ZMod (p ^ k))) *
                ((2 : ZMod (p ^ k))⁻¹ * (u : ZMod (p ^ k))⁻¹)
              = ((2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k))⁻¹) *
                ((u : ZMod (p ^ k)) * (u : ZMod (p ^ k))⁻¹) := by ring
            _ = 1 * 1 := by rw [zmod_inv_eq_of_isUnit _ h2u, zmod_inv_eq_of_isUnit _ u.isUnit]
            _ = 1 := one_mul 1
        have hprod : IsUnit ((2 : ZMod (p ^ k)) * (u : ZMod (p ^ k))) := h2u.mul u.isUnit
        exact hprod.mul_left_cancel ((zmod_inv_eq_of_isUnit _ hprod).trans h1.symm)
      rw [hinv_eq, mul_pow]
    have h2sq : (4 : ZMod (p ^ k)) * ((2 : ZMod (p ^ k))⁻¹) ^ 2 = 1 := by
      have h4 : (4 : ZMod (p ^ k)) = (2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k)) := by norm_num
      rw [h4]
      calc
        (2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k)) * ((2 : ZMod (p ^ k))⁻¹) ^ 2
          = ((2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k))⁻¹) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [zmod_inv_eq_of_isUnit _ h2u]
        _ = 1 := one_pow 2
    calc
      (4 : ZMod (p ^ k)) * S = (4 : ZMod (p ^ k)) * (((2 : ZMod (p ^ k))⁻¹) ^ 2 * S) := by
        conv_lhs => rw [hfac]
      _ = ((4 : ZMod (p ^ k)) * ((2 : ZMod (p ^ k))⁻¹) ^ 2) * S := by ring
      _ = 1 * S := by rw [h2sq]
      _ = S := one_mul S
  have h3S : (3 : ZMod (p ^ k)) * S = 0 := by
    have h3 : (3 : ZMod (p ^ k)) = 4 - 1 := by norm_num
    rw [h3, sub_mul, one_mul, hscale, sub_self]
  exact h3u.mul_left_cancel (by rw [mul_zero]; exact h3S)

private lemma castHom_inv_pow {p a b j : ℕ} (hp : p.Prime) (hab : a ≤ b) (hj : ¬ p ∣ j) :
    ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) ((j : ZMod (p ^ b))⁻¹) =
      (j : ZMod (p ^ a))⁻¹ := by
  have hua : IsUnit (j : ZMod (p ^ a)) := isUnit_of_not_dvd hp hj
  have hub : IsUnit (j : ZMod (p ^ b)) := isUnit_of_not_dvd hp hj
  apply hua.mul_left_cancel
  have h1 : (j : ZMod (p ^ a)) *
      ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) ((j : ZMod (p ^ b))⁻¹) =
      ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a))
        ((j : ZMod (p ^ b)) * (j : ZMod (p ^ b))⁻¹) := by
    rw [map_mul, map_natCast]
  rw [h1, zmod_inv_eq_of_isUnit _ hub, map_one, zmod_inv_eq_of_isUnit _ hua]

private lemma exists_pow_mul_of_castHom_eq_zero {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b)
    {x : ZMod (p ^ b)}
    (hx : ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) x = 0) :
    ∃ c : ZMod (p ^ b), x = ((p ^ a : ℕ) : ZMod (p ^ b)) * c := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have hval : (x.val : ZMod (p ^ a)) = 0 := by
    have h1 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast, hx] at h1
    exact h1
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val (p ^ a)).1 hval
  refine ⟨(q : ZMod (p ^ b)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

private lemma nonMul_add_shift {p A B : ℕ} (hA : p ∣ A) :
    nonMul p (A + B) = nonMul p A ∪ (nonMul p B).image (fun j => A + j) := by
  ext x
  simp only [nonMul, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, hnd⟩
    by_cases hlt : x < A
    · exact Or.inl ⟨hlt, hnd⟩
    · refine Or.inr ⟨x - A, ⟨by omega, ?_⟩, by omega⟩
      intro hdvd
      apply hnd
      have h1 : p ∣ A + (x - A) := dvd_add hA hdvd
      rwa [Nat.add_sub_cancel' (by omega)] at h1
  · rintro (⟨hlt, hnd⟩ | ⟨j, ⟨hjlt, hjnd⟩, rfl⟩)
    · exact ⟨by omega, hnd⟩
    · refine ⟨by omega, ?_⟩
      intro hdvd
      apply hjnd
      exact (Nat.dvd_add_right hA).mp hdvd

private lemma nonMul_disjoint_shift {p A B : ℕ} :
    Disjoint (nonMul p A) ((nonMul p B).image (fun j => A + j)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  simp only [nonMul, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hxA hxB
  rcases hxB with ⟨j, _, rfl⟩
  omega

private lemma Fp_add_eq_prod {p A B : ℕ} (hA : p ∣ A) :
    Fp p (A + B) = Fp p A * ∏ j ∈ nonMul p B, (A + j) := by
  unfold Fp
  rw [nonMul_add_shift hA, Finset.prod_union nonMul_disjoint_shift]
  congr 1
  rw [Finset.prod_image]
  intro x _ y _ hxy
  dsimp only at hxy
  omega

private lemma sum_inv_sq_zmod_pk_of_dvd {p k B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hB : p ^ k ∣ B) :
    ∑ j ∈ nonMul p B, ((j : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
  rcases hB with ⟨q, rfl⟩
  induction q with
  | zero => simp [nonMul]
  | succ q ih =>
    have hsplit : p ^ k * (q + 1) = p ^ k * q + p ^ k := by ring
    have hdvd : p ∣ p ^ k * q := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
    rw [hsplit, nonMul_add_shift hdvd, Finset.sum_union nonMul_disjoint_shift, ih, zero_add]
    rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
    have hcongr : ∑ j ∈ nonMul p (p ^ k), ((((p ^ k * q + j : ℕ) : ZMod (p ^ k))⁻¹) ^ 2) =
        ∑ j ∈ nonMul p (p ^ k), ((j : ZMod (p ^ k))⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      have hcast : ((p ^ k * q + j : ℕ) : ZMod (p ^ k)) = (j : ZMod (p ^ k)) := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [hcast]
    rw [hcongr]
    exact sum_inv_sq_zmod_pk hp hp5 hk

private lemma sum_inv_zmod_p2k_of_dvd {p k B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hB : p ^ k ∣ B) :
    ∑ j ∈ nonMul p B, (j : ZMod (p ^ (2 * k)))⁻¹ = 0 := by
  have hpB : p ∣ B := dvd_trans (dvd_pow_self p (by omega)) hB
  set S : ZMod (p ^ (2 * k)) := ∑ j ∈ nonMul p B, (j : ZMod (p ^ (2 * k)))⁻¹
  have hrev : ∑ j ∈ nonMul p B, ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹ = S := by
    refine Finset.sum_nbij (fun j => B - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hj0 : 0 < j := by
        by_contra h0
        apply hj.2
        rw [show j = 0 by omega]
        exact dvd_zero p
      exact ⟨by omega, not_dvd_sub_of_dvd hpB hj.2 (by omega)⟩
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe] at hj1 hj2
      simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj1 hj2
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe] at hj
      simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj
      have hj0 : 0 < j := by
        by_contra h0
        apply hj.2
        rw [show j = 0 by omega]
        exact dvd_zero p
      refine ⟨B - j, ?_, ?_⟩
      · rw [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, not_dvd_sub_of_dvd hpB hj.2 (by omega)⟩
      · dsimp only; omega
    · intro j _; rfl
  have hB2 : ((B : ZMod (p ^ (2 * k))) ^ 2) = 0 := by
    rcases hB with ⟨q, rfl⟩
    have hpow : (p ^ k * q) ^ 2 = p ^ (2 * k) * q ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [← Nat.cast_pow, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hpair : ∀ j ∈ nonMul p B,
      (j : ZMod (p ^ (2 * k)))⁻¹ + ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹ =
      -(B : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2 := by
    intro j hj
    simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj
    have hj_nd : ¬ p ∣ j := hj.2
    have hBj_nd : ¬ p ∣ (B - j) := not_dvd_sub_of_dvd hpB hj_nd (by omega)
    have hu1 : IsUnit (j : ZMod (p ^ (2 * k))) := isUnit_of_not_dvd hp hj_nd
    have hu2 : IsUnit ((B - j : ℕ) : ZMod (p ^ (2 * k))) := isUnit_of_not_dvd hp hBj_nd
    have hinv1 := zmod_inv_eq_of_isUnit _ hu1
    have hinv2 := zmod_inv_eq_of_isUnit _ hu2
    have hsub : ((B - j : ℕ) : ZMod (p ^ (2 * k))) = (B : ZMod (p ^ (2 * k))) - (j : ZMod (p ^ (2 * k))) :=
      Nat.cast_sub (by omega)
    have hmul_eq : (j : ZMod (p ^ (2 * k))) * ((B - j : ℕ) : ZMod (p ^ (2 * k))) *
        ((j : ZMod (p ^ (2 * k)))⁻¹ + ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹) =
      (j : ZMod (p ^ (2 * k))) * ((B - j : ℕ) : ZMod (p ^ (2 * k))) *
        (-(B : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) := by
      have hL : (j : ZMod (p ^ (2 * k))) * ((B - j : ℕ) : ZMod (p ^ (2 * k))) *
          ((j : ZMod (p ^ (2 * k)))⁻¹ + ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹) =
          (B : ZMod (p ^ (2 * k))) := by
        calc
          (j : ZMod (p ^ (2 * k))) * ((B - j : ℕ) : ZMod (p ^ (2 * k))) *
              ((j : ZMod (p ^ (2 * k)))⁻¹ + ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹)
            = ((j : ZMod (p ^ (2 * k))) * (j : ZMod (p ^ (2 * k)))⁻¹) * ((B - j : ℕ) : ZMod (p ^ (2 * k)))
              + (j : ZMod (p ^ (2 * k))) * (((B - j : ℕ) : ZMod (p ^ (2 * k))) * ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹) := by
                ring
          _ = 1 * ((B - j : ℕ) : ZMod (p ^ (2 * k))) + (j : ZMod (p ^ (2 * k))) * 1 := by
                rw [hinv1, hinv2]
          _ = (B : ZMod (p ^ (2 * k))) := by rw [hsub]; ring
      have hR : (j : ZMod (p ^ (2 * k))) * ((B - j : ℕ) : ZMod (p ^ (2 * k))) *
          (-(B : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) =
          (B : ZMod (p ^ (2 * k))) := by
        rw [hsub]
        calc
          (j : ZMod (p ^ (2 * k))) * ((B : ZMod (p ^ (2 * k))) - (j : ZMod (p ^ (2 * k)))) *
              (-(B : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2)
            = -((B : ZMod (p ^ (2 * k))) ^ 2) * ((j : ZMod (p ^ (2 * k))) * (j : ZMod (p ^ (2 * k)))⁻¹) * (j : ZMod (p ^ (2 * k)))⁻¹
              + (B : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k))) * (j : ZMod (p ^ (2 * k)))⁻¹) ^ 2 := by
                ring
          _ = -0 * 1 * (j : ZMod (p ^ (2 * k)))⁻¹ + (B : ZMod (p ^ (2 * k))) * 1 ^ 2 := by
                rw [hB2, hinv1]
          _ = (B : ZMod (p ^ (2 * k))) := by ring
      rw [hL, hR]
    exact (hu1.mul hu2).mul_left_cancel hmul_eq
  have h2S : (2 : ZMod (p ^ (2 * k))) * S =
      -(B : ZMod (p ^ (2 * k))) * ∑ j ∈ nonMul p B, ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2 := by
    calc
      (2 : ZMod (p ^ (2 * k))) * S = S + S := by ring
      _ = ∑ j ∈ nonMul p B, (j : ZMod (p ^ (2 * k)))⁻¹ +
            ∑ j ∈ nonMul p B, ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹ := by rw [hrev]
      _ = ∑ j ∈ nonMul p B, ((j : ZMod (p ^ (2 * k)))⁻¹ + ((B - j : ℕ) : ZMod (p ^ (2 * k)))⁻¹) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ j ∈ nonMul p B, (-(B : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) :=
            Finset.sum_congr rfl hpair
      _ = -(B : ZMod (p ^ (2 * k))) * ∑ j ∈ nonMul p B, ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2 := by
            rw [← Finset.mul_sum]
  have hcast2 : ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 2 * k by omega)) (ZMod (p ^ k))
      (∑ j ∈ nonMul p B, ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hc : ∑ j ∈ nonMul p B,
        ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 2 * k by omega)) (ZMod (p ^ k))
          (((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) =
        ∑ j ∈ nonMul p B, ((j : ZMod (p ^ k))⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_pow, castHom_inv_pow hp (by omega) (Finset.mem_filter.mp hj).2]
    rw [hc]
    exact sum_inv_sq_zmod_pk_of_dvd hp hp5 hk hB
  obtain ⟨c, hc⟩ := exists_pow_mul_of_castHom_eq_zero hp (show k ≤ 2 * k by omega) hcast2
  rw [hc] at h2S
  rcases hB with ⟨q, rfl⟩
  have hzero : -(↑(p ^ k * q) : ZMod (p ^ (2 * k))) * (↑(p ^ k) * c) = 0 := by
    have hpow : (p ^ k : ℕ) * (p ^ k : ℕ) = p ^ (2 * k) := by
      rw [← pow_add, ← two_mul]
    calc
      -(↑(p ^ k * q) : ZMod (p ^ (2 * k))) * (↑(p ^ k) * c)
        = -(((p ^ k * p ^ k : ℕ) : ZMod (p ^ (2 * k)))) * ((q : ZMod (p ^ (2 * k))) * c) := by
            push_cast; ring
      _ = -((p ^ (2 * k) : ℕ) : ZMod (p ^ (2 * k))) * ((q : ZMod (p ^ (2 * k))) * c) := by
            rw [hpow]
      _ = 0 := by rw [ZMod.natCast_self]; ring
  rw [hzero] at h2S
  have h2u : IsUnit (2 : ZMod (p ^ (2 * k))) := isUnit_two_zmod_pow hp hp5
  exact h2u.mul_left_cancel (by rw [mul_zero]; exact h2S)

private lemma Fp_add_congr {p k A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hA : p ^ k ∣ A) (hB : p ^ k ∣ B) :
    (Fp p (A + B) : ZMod (p ^ (3 * k))) =
    (Fp p A : ZMod (p ^ (3 * k))) * (Fp p B : ZMod (p ^ (3 * k))) := by
  have hpA : p ∣ A := dvd_trans (dvd_pow_self p (by omega)) hA
  rw [Fp_add_eq_prod hpA, Nat.cast_mul, Nat.cast_prod]
  have hA3 : ((A : ZMod (p ^ (3 * k))) ^ 3) = 0 := by
    rcases hA with ⟨q, rfl⟩
    have hpow : (p ^ k * q) ^ 3 = p ^ (3 * k) * q ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm k 3]
    rw [← Nat.cast_pow, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hprod := prod_add_cube_zero (m := p ^ (3 * k)) (nonMul p B) (A : ZMod (p ^ (3 * k)))
    hA3 (fun j hj => isUnit_of_not_dvd hp (Finset.mem_filter.mp hj).2)
  have hcast1 : ZMod.castHom (Nat.pow_dvd_pow p (show 2 * k ≤ 3 * k by omega)) (ZMod (p ^ (2 * k)))
      (∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) = 0 := by
    rw [map_sum]
    have hc : ∑ j ∈ nonMul p B,
        ZMod.castHom (Nat.pow_dvd_pow p (show 2 * k ≤ 3 * k by omega)) (ZMod (p ^ (2 * k)))
          ((j : ZMod (p ^ (3 * k)))⁻¹) =
        ∑ j ∈ nonMul p B, (j : ZMod (p ^ (2 * k)))⁻¹ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact castHom_inv_pow hp (by omega) (Finset.mem_filter.mp hj).2
    rw [hc]
    exact sum_inv_zmod_p2k_of_dvd hp hp5 hk hB
  have hcast2 : ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 3 * k by omega)) (ZMod (p ^ k))
      (∑ j ∈ nonMul p B, ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hc : ∑ j ∈ nonMul p B,
        ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 3 * k by omega)) (ZMod (p ^ k))
          (((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) =
        ∑ j ∈ nonMul p B, ((j : ZMod (p ^ k))⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_pow, castHom_inv_pow hp (by omega) (Finset.mem_filter.mp hj).2]
    rw [hc]
    exact sum_inv_sq_zmod_pk_of_dvd hp hp5 hk hB
  obtain ⟨c1, hc1⟩ := exists_pow_mul_of_castHom_eq_zero hp (show 2 * k ≤ 3 * k by omega) hcast1
  obtain ⟨c2, hc2⟩ := exists_pow_mul_of_castHom_eq_zero hp (show k ≤ 3 * k by omega) hcast2
  rcases hA with ⟨qA, rfl⟩
  have hAS1 : (↑(p ^ k * qA) : ZMod (p ^ (3 * k))) *
      (∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) = 0 := by
    rw [hc1]
    have hpow : p ^ k * p ^ (2 * k) = p ^ (3 * k) := by rw [← pow_add]; congr 1; omega
    calc
      (↑(p ^ k * qA) : ZMod (p ^ (3 * k))) * (↑(p ^ (2 * k)) * c1)
        = ((p ^ k * p ^ (2 * k) : ℕ) : ZMod (p ^ (3 * k))) * ((qA : ZMod (p ^ (3 * k))) * c1) := by
            push_cast; ring
      _ = ((p ^ (3 * k) : ℕ) : ZMod (p ^ (3 * k))) * ((qA : ZMod (p ^ (3 * k))) * c1) := by
            rw [hpow]
      _ = 0 := by rw [ZMod.natCast_self]; ring
  have hA2S2 : (↑(p ^ k * qA) : ZMod (p ^ (3 * k))) ^ 2 *
      (∑ j ∈ nonMul p B, ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) = 0 := by
    rw [hc2]
    have hpow : p ^ k * p ^ k * p ^ k = p ^ (3 * k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (↑(p ^ k * qA) : ZMod (p ^ (3 * k))) ^ 2 * (↑(p ^ k) * c2)
        = ((p ^ k * p ^ k * p ^ k : ℕ) : ZMod (p ^ (3 * k))) *
            ((qA : ZMod (p ^ (3 * k))) ^ 2 * c2) := by
              push_cast; ring
      _ = ((p ^ (3 * k) : ℕ) : ZMod (p ^ (3 * k))) *
            ((qA : ZMod (p ^ (3 * k))) ^ 2 * c2) := by rw [hpow]
      _ = 0 := by rw [ZMod.natCast_self]; ring
  have hA2S12 : (↑(p ^ k * qA) : ZMod (p ^ (3 * k))) ^ 2 *
      (∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2 = 0 := by
    calc
      (↑(p ^ k * qA) : ZMod (p ^ (3 * k))) ^ 2 *
          (∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2
        = ((↑(p ^ k * qA) : ZMod (p ^ (3 * k))) *
            ∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2 := by ring
      _ = 0 ^ 2 := by rw [hAS1]
      _ = 0 := by norm_num
  have h2eq : (2 : ZMod (p ^ (3 * k))) *
      ∏ j ∈ nonMul p B, ((p ^ k * qA : ℕ) + (j : ZMod (p ^ (3 * k)))) =
      (2 : ZMod (p ^ (3 * k))) * (Fp p B : ZMod (p ^ (3 * k))) := by
    have hR : (∏ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))) = (Fp p B : ZMod (p ^ (3 * k))) := by
      unfold Fp; rw [Nat.cast_prod]
    rw [hprod, hR]
    calc
      (Fp p B : ZMod (p ^ (3 * k))) *
          (2 + 2 * ↑(p ^ k * qA) * ∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹ +
            ↑(p ^ k * qA) ^ 2 * ((∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2 -
              ∑ j ∈ nonMul p B, ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2))
        = (Fp p B : ZMod (p ^ (3 * k))) *
            (2 + 2 * (↑(p ^ k * qA) * ∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) +
              (↑(p ^ k * qA) ^ 2 * (∑ j ∈ nonMul p B, (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2 -
               ↑(p ^ k * qA) ^ 2 * ∑ j ∈ nonMul p B, ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2)) := by ring
      _ = (Fp p B : ZMod (p ^ (3 * k))) * (2 + 2 * 0 + (0 - 0)) := by
            rw [hAS1, hA2S12, hA2S2]
      _ = 2 * (Fp p B : ZMod (p ^ (3 * k))) := by ring
  have h2u : IsUnit (2 : ZMod (p ^ (3 * k))) := isUnit_two_zmod_pow hp hp5
  have hcancel := h2u.mul_left_cancel h2eq
  have hcast_prod : (∏ j ∈ nonMul p B, ((p ^ k * qA + j : ℕ) : ZMod (p ^ (3 * k)))) =
      ∏ j ∈ nonMul p B, ((p ^ k * qA : ℕ) + (j : ZMod (p ^ (3 * k)))) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [Nat.cast_add]
  rw [hcast_prod, hcancel]

private lemma Fp_three_mul_congr {p k M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hM : p ^ k ∣ M) :
    (Fp p (3 * M) : ZMod (p ^ (3 * k))) = (Fp p M : ZMod (p ^ (3 * k))) ^ 3 := by
  have h2M : p ^ k ∣ 2 * M := dvd_mul_of_dvd_right hM 2
  have h1 : 3 * M = 2 * M + M := by ring
  have h2 : 2 * M = M + M := by ring
  rw [h1, Fp_add_congr hp hp5 hk h2M hM, h2, Fp_add_congr hp hp5 hk hM hM]
  ring

/-! ### Part 5: Half-product supercongruence for odd `n` -/

private lemma nonMul_odd_split {p m : ℕ} (hm_odd : Odd m) (hpm : p ∣ m) :
    nonMul p m = nonMul p ((m + 1) / 2) ∪ (nonMul p ((m + 1) / 2)).image (fun j => m - j) := by
  rcases hm_odd with ⟨r, rfl⟩
  have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [hhalf]
  ext x
  simp only [nonMul, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, hnd⟩
    by_cases hlt : x < r + 1
    · exact Or.inl ⟨hlt, hnd⟩
    · exact Or.inr ⟨2 * r + 1 - x, ⟨by omega, not_dvd_sub_of_dvd hpm hnd (by omega)⟩, by omega⟩
  · rintro (⟨hlt, hnd⟩ | ⟨j, ⟨hjlt, hjnd⟩, rfl⟩)
    · exact ⟨by omega, hnd⟩
    · have hj0 : 0 < j := by
        by_contra h0
        apply hjnd
        rw [show j = 0 by omega]
        exact dvd_zero p
      exact ⟨by omega, not_dvd_sub_of_dvd hpm hjnd (by omega)⟩

private lemma nonMul_odd_disjoint {p m : ℕ} (hm_odd : Odd m) :
    Disjoint (nonMul p ((m + 1) / 2)) ((nonMul p ((m + 1) / 2)).image (fun j => m - j)) := by
  rcases hm_odd with ⟨r, rfl⟩
  have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [hhalf, Finset.disjoint_left]
  intro x hx1 hx2
  simp only [nonMul, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
  rcases hx2 with ⟨j, ⟨hjlt, _⟩, rfl⟩
  omega

private lemma half_sum_inv_sq_zmod_pk {p k m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hm_odd : Odd m) (hm : p ^ k ∣ m) :
    ∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
  have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hm
  have htot := sum_inv_sq_zmod_pk_of_dvd hp hp5 hk hm
  rw [nonMul_odd_split hm_odd hpm, Finset.sum_union (nonMul_odd_disjoint hm_odd)] at htot
  rw [Finset.sum_image (fun x hx y hy hxy => by
    simp only [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range] at hx hy
    omega)] at htot
  have hcongr : ∑ j ∈ nonMul p ((m + 1) / 2), (((m - j : ℕ) : ZMod (p ^ k))⁻¹) ^ 2 =
      ∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ k))⁻¹) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj
    have hle : j ≤ m := by omega
    have hm0 : (m : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff m (p ^ k)).mpr hm
    have hsub : ((m - j : ℕ) : ZMod (p ^ k)) = -(j : ZMod (p ^ k)) := by
      rw [Nat.cast_sub hle, hm0, zero_sub]
    have hu : IsUnit (j : ZMod (p ^ k)) := isUnit_of_not_dvd hp hj.2
    have hneg_inv : (-(j : ZMod (p ^ k)))⁻¹ = -(j : ZMod (p ^ k))⁻¹ := by
      have h1 : (-(j : ZMod (p ^ k))) * (-(j : ZMod (p ^ k))⁻¹) = 1 := by
        rw [neg_mul_neg]; exact zmod_inv_eq_of_isUnit _ hu
      exact hu.neg.mul_left_cancel ((zmod_inv_eq_of_isUnit _ hu.neg).trans h1.symm)
    rw [hsub, hneg_inv, neg_sq]
  rw [hcongr] at htot
  have h2eq : (2 : ZMod (p ^ k)) * ∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
    linear_combination htot
  have h2u : IsUnit (2 : ZMod (p ^ k)) := isUnit_two_zmod_pow hp hp5
  exact h2u.mul_left_cancel (by rw [mul_zero]; exact h2eq)

private lemma half_sum_inv_3N_eq {p k N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hN_odd : Odd N) (hN : p ^ k ∣ N) :
    ∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (2 * k)))⁻¹ =
    ∑ j ∈ nonMul p ((N + 1) / 2), (j : ZMod (p ^ (2 * k)))⁻¹ := by
  have hpN : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hN
  have hsplit : (3 * N + 1) / 2 = N + (N + 1) / 2 := by
    rcases hN_odd with ⟨r, rfl⟩; omega
  rw [hsplit, nonMul_add_shift hpN, Finset.sum_union nonMul_disjoint_shift]
  rw [sum_inv_zmod_p2k_of_dvd hp hp5 hk hN, zero_add]
  rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
  have hN2 : ((N : ZMod (p ^ (2 * k))) ^ 2) = 0 := by
    rcases hN with ⟨q, rfl⟩
    have hpow : (p ^ k * q) ^ 2 = p ^ (2 * k) * q ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [← Nat.cast_pow, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hterm : ∀ j ∈ nonMul p ((N + 1) / 2),
      ((N + j : ℕ) : ZMod (p ^ (2 * k)))⁻¹ =
      (j : ZMod (p ^ (2 * k)))⁻¹ - (N : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2 := by
    intro j hj
    have hjnd : ¬ p ∣ j := (Finset.mem_filter.mp hj).2
    have hNjnd : ¬ p ∣ (N + j) := by
      intro hdvd; exact hjnd ((Nat.dvd_add_right hpN).mp hdvd)
    have hu1 : IsUnit (j : ZMod (p ^ (2 * k))) := isUnit_of_not_dvd hp hjnd
    have hu2 : IsUnit ((N + j : ℕ) : ZMod (p ^ (2 * k))) := isUnit_of_not_dvd hp hNjnd
    apply hu2.mul_left_cancel
    rw [zmod_inv_eq_of_isUnit _ hu2, Nat.cast_add]
    have hinv1 := zmod_inv_eq_of_isUnit _ hu1
    calc
      1 = (j : ZMod (p ^ (2 * k))) * (j : ZMod (p ^ (2 * k)))⁻¹ -
            ((N : ZMod (p ^ (2 * k))) ^ 2) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2 := by
              rw [hinv1, hN2]; ring
      _ = ((N : ZMod (p ^ (2 * k))) + (j : ZMod (p ^ (2 * k)))) *
            ((j : ZMod (p ^ (2 * k)))⁻¹ - (N : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2)
          - (N : ZMod (p ^ (2 * k))) * (j : ZMod (p ^ (2 * k)))⁻¹ *
              (1 - (j : ZMod (p ^ (2 * k))) * (j : ZMod (p ^ (2 * k)))⁻¹) := by ring
      _ = ((N : ZMod (p ^ (2 * k))) + (j : ZMod (p ^ (2 * k)))) *
            ((j : ZMod (p ^ (2 * k)))⁻¹ - (N : ZMod (p ^ (2 * k))) * ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) := by
              rw [hinv1]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcast2 : ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 2 * k by omega)) (ZMod (p ^ k))
      (∑ j ∈ nonMul p ((N + 1) / 2), ((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hc : ∑ j ∈ nonMul p ((N + 1) / 2),
        ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 2 * k by omega)) (ZMod (p ^ k))
          (((j : ZMod (p ^ (2 * k)))⁻¹) ^ 2) =
        ∑ j ∈ nonMul p ((N + 1) / 2), ((j : ZMod (p ^ k))⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_pow, castHom_inv_pow hp (by omega) (Finset.mem_filter.mp hj).2]
    rw [hc]
    exact half_sum_inv_sq_zmod_pk hp hp5 hk hN_odd hN
  obtain ⟨c, hc⟩ := exists_pow_mul_of_castHom_eq_zero hp (show k ≤ 2 * k by omega) hcast2
  rw [hc]
  rcases hN with ⟨q, rfl⟩
  have hzero : (↑(p ^ k * q) : ZMod (p ^ (2 * k))) * (↑(p ^ k) * c) = 0 := by
    have hpow : p ^ k * p ^ k = p ^ (2 * k) := by rw [← pow_add, ← two_mul]
    calc
      (↑(p ^ k * q) : ZMod (p ^ (2 * k))) * (↑(p ^ k) * c)
        = ((p ^ k * p ^ k : ℕ) : ZMod (p ^ (2 * k))) * ((q : ZMod (p ^ (2 * k))) * c) := by
            push_cast; ring
      _ = ((p ^ (2 * k) : ℕ) : ZMod (p ^ (2 * k))) * ((q : ZMod (p ^ (2 * k))) * c) := by
            rw [hpow]
      _ = 0 := by rw [ZMod.natCast_self]; ring
  rw [hzero, sub_zero]

private lemma Fp_odd_half_sq_eq {p k m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hm_odd : Odd m) (hm : p ^ k ∣ m) :
    (2 : ZMod (p ^ (3 * k))) * (Fp p m : ZMod (p ^ (3 * k))) =
    (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card *
      (Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 *
      (2 - 2 * (m : ZMod (p ^ (3 * k))) *
        (∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) +
        (m : ZMod (p ^ (3 * k))) ^ 2 *
        (∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) := by
  have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hm
  have hFp : Fp p m = Fp p ((m + 1) / 2) * ∏ j ∈ nonMul p ((m + 1) / 2), (m - j) := by
    unfold Fp
    rw [nonMul_odd_split hm_odd hpm, Finset.prod_union (nonMul_odd_disjoint hm_odd)]
    congr 1
    rw [Finset.prod_image]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range] at hx hy
    dsimp only at hxy
    omega
  have hm3 : (-(m : ZMod (p ^ (3 * k)))) ^ 3 = 0 := by
    rcases hm with ⟨q, rfl⟩
    have hpow : (p ^ k * q) ^ 3 = p ^ (3 * k) * q ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm k 3]
    calc
      (-(↑(p ^ k * q) : ZMod (p ^ (3 * k)))) ^ 3
        = -(((p ^ k * q) ^ 3 : ℕ) : ZMod (p ^ (3 * k))) := by push_cast; ring
      _ = -((p ^ (3 * k) * q ^ 3 : ℕ) : ZMod (p ^ (3 * k))) := by rw [hpow]
      _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self]; ring
  have hsub_prod :
      (∏ j ∈ nonMul p ((m + 1) / 2), ((m - j : ℕ) : ZMod (p ^ (3 * k)))) =
      (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card *
        ∏ j ∈ nonMul p ((m + 1) / 2), (-(m : ZMod (p ^ (3 * k))) + (j : ZMod (p ^ (3 * k)))) := by
    have hpow : (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card =
        ∏ _j ∈ nonMul p ((m + 1) / 2), (-1 : ZMod (p ^ (3 * k))) := by
      rw [Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj
    rw [Nat.cast_sub (by omega)]
    ring
  have hcube := prod_add_cube_zero (m := p ^ (3 * k)) (nonMul p ((m + 1) / 2))
    (-(m : ZMod (p ^ (3 * k)))) hm3
    (fun j hj => isUnit_of_not_dvd hp (Finset.mem_filter.mp hj).2)
  have hcast2 : ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 3 * k by omega)) (ZMod (p ^ k))
      (∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hc : ∑ j ∈ nonMul p ((m + 1) / 2),
        ZMod.castHom (Nat.pow_dvd_pow p (show k ≤ 3 * k by omega)) (ZMod (p ^ k))
          (((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) =
        ∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ k))⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_pow, castHom_inv_pow hp (by omega) (Finset.mem_filter.mp hj).2]
    rw [hc]
    exact half_sum_inv_sq_zmod_pk hp hp5 hk hm_odd hm
  obtain ⟨c2, hc2⟩ := exists_pow_mul_of_castHom_eq_zero hp (show k ≤ 3 * k by omega) hcast2
  have hm2S2 : (m : ZMod (p ^ (3 * k))) ^ 2 *
      (∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) = 0 := by
    rw [hc2]
    rcases hm with ⟨q, rfl⟩
    have hpow : p ^ k * p ^ k * p ^ k = p ^ (3 * k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (↑(p ^ k * q) : ZMod (p ^ (3 * k))) ^ 2 * (↑(p ^ k) * c2)
        = ((p ^ k * p ^ k * p ^ k : ℕ) : ZMod (p ^ (3 * k))) *
            ((q : ZMod (p ^ (3 * k))) ^ 2 * c2) := by push_cast; ring
      _ = ((p ^ (3 * k) : ℕ) : ZMod (p ^ (3 * k))) *
            ((q : ZMod (p ^ (3 * k))) ^ 2 * c2) := by rw [hpow]
      _ = 0 := by rw [ZMod.natCast_self]; ring
  have hFp_cast : (∏ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))) =
      (Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) := by
    unfold Fp; rw [Nat.cast_prod]
  rw [hFp, Nat.cast_mul, Nat.cast_prod, hsub_prod]
  calc
    2 * ((Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) *
        ((-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card *
          ∏ j ∈ nonMul p ((m + 1) / 2), (-(m : ZMod (p ^ (3 * k))) + (j : ZMod (p ^ (3 * k))))))
      = (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card *
          (Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) *
          (2 * ∏ j ∈ nonMul p ((m + 1) / 2), (-(m : ZMod (p ^ (3 * k))) + (j : ZMod (p ^ (3 * k))))) := by
            ring
    _ = (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card *
          (Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) *
          ((Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) *
            (2 + 2 * -(m : ZMod (p ^ (3 * k))) * (∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) +
              (-(m : ZMod (p ^ (3 * k)))) ^ 2 *
                ((∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2 -
                  ∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2))) := by
            rw [hcube, hFp_cast]
    _ = (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card *
          (Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 *
          (2 - 2 * (m : ZMod (p ^ (3 * k))) *
            (∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) +
            (m : ZMod (p ^ (3 * k))) ^ 2 *
            (∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2 -
            (m : ZMod (p ^ (3 * k))) ^ 2 *
            ∑ j ∈ nonMul p ((m + 1) / 2), ((j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) := by ring
    _ = (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((m + 1) / 2)).card *
          (Fp p ((m + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 *
          (2 - 2 * (m : ZMod (p ^ (3 * k))) *
            (∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) +
            (m : ZMod (p ^ (3 * k))) ^ 2 *
            (∑ j ∈ nonMul p ((m + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2) := by
            rw [hm2S2, sub_zero]

private lemma half_Fp_sq_congr {p k N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hN_odd : Odd N) (hN : p ^ k ∣ N) :
    (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 =
    (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 := by
  have hpN : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hN
  have h3N_odd : Odd (3 * N) := (show Odd 3 by decide).mul hN_odd
  have h3N : p ^ k ∣ 3 * N := dvd_mul_of_dvd_right hN 3
  have hcard : (nonMul p ((3 * N + 1) / 2)).card = 3 * (nonMul p ((N + 1) / 2)).card := by
    have hsplit1 : (3 * N + 1) / 2 = N + (N + 1) / 2 := by
      rcases hN_odd with ⟨r, rfl⟩; omega
    rw [hsplit1, nonMul_add_shift hpN, Finset.card_union_of_disjoint nonMul_disjoint_shift]
    rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
    rw [nonMul_odd_split hN_odd hpN, Finset.card_union_of_disjoint (nonMul_odd_disjoint hN_odd)]
    have hinj : Set.InjOn (fun j => N - j) (nonMul p ((N + 1) / 2)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range] at hx hy
      dsimp only at hxy
      omega
    rw [Finset.card_image_of_injOn hinj]
    ring
  have hS1_diff : ZMod.castHom (Nat.pow_dvd_pow p (show 2 * k ≤ 3 * k by omega)) (ZMod (p ^ (2 * k)))
      ((∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) -
       (∑ j ∈ nonMul p ((N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹)) = 0 := by
    rw [map_sub, map_sum, map_sum]
    have hc1 : ∑ j ∈ nonMul p ((3 * N + 1) / 2),
        ZMod.castHom (Nat.pow_dvd_pow p (show 2 * k ≤ 3 * k by omega)) (ZMod (p ^ (2 * k)))
          ((j : ZMod (p ^ (3 * k)))⁻¹) =
        ∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (2 * k)))⁻¹ :=
      Finset.sum_congr rfl fun j hj => castHom_inv_pow hp (by omega) (Finset.mem_filter.mp hj).2
    have hc2 : ∑ j ∈ nonMul p ((N + 1) / 2),
        ZMod.castHom (Nat.pow_dvd_pow p (show 2 * k ≤ 3 * k by omega)) (ZMod (p ^ (2 * k)))
          ((j : ZMod (p ^ (3 * k)))⁻¹) =
        ∑ j ∈ nonMul p ((N + 1) / 2), (j : ZMod (p ^ (2 * k)))⁻¹ :=
      Finset.sum_congr rfl fun j hj => castHom_inv_pow hp (by omega) (Finset.mem_filter.mp hj).2
    rw [hc1, hc2, half_sum_inv_3N_eq hp hp5 hk hN_odd hN, sub_self]
  obtain ⟨cS, hcS⟩ := exists_pow_mul_of_castHom_eq_zero hp (show 2 * k ≤ 3 * k by omega) hS1_diff
  have hNS1 : (N : ZMod (p ^ (3 * k))) *
      (∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) =
      (N : ZMod (p ^ (3 * k))) *
      (∑ j ∈ nonMul p ((N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) := by
    have hdiff : (N : ZMod (p ^ (3 * k))) *
        ((∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) -
         (∑ j ∈ nonMul p ((N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹)) = 0 := by
      rw [hcS]
      rcases hN with ⟨q, rfl⟩
      have hpow : p ^ k * p ^ (2 * k) = p ^ (3 * k) := by rw [← pow_add]; congr 1; omega
      calc
        (↑(p ^ k * q) : ZMod (p ^ (3 * k))) * (↑(p ^ (2 * k)) * cS)
          = ((p ^ k * p ^ (2 * k) : ℕ) : ZMod (p ^ (3 * k))) * ((q : ZMod (p ^ (3 * k))) * cS) := by
              push_cast; ring
        _ = ((p ^ (3 * k) : ℕ) : ZMod (p ^ (3 * k))) * ((q : ZMod (p ^ (3 * k))) * cS) := by
              rw [hpow]
        _ = 0 := by rw [ZMod.natCast_self]; ring
    linear_combination hdiff
  set X : ZMod (p ^ (3 * k)) := (N : ZMod (p ^ (3 * k))) *
    (∑ j ∈ nonMul p ((N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹)
  have hX3 : X ^ 3 = 0 := by
    have hN3 : (N : ZMod (p ^ (3 * k))) ^ 3 = 0 := by
      rcases hN with ⟨q, rfl⟩
      have hpow : (p ^ k * q) ^ 3 = p ^ (3 * k) * q ^ 3 := by
        rw [mul_pow, ← pow_mul, mul_comm k 3]
      rw [← Nat.cast_pow, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    calc
      X ^ 3 = (N : ZMod (p ^ (3 * k))) ^ 3 *
          (∑ j ∈ nonMul p ((N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) ^ 3 := by ring
      _ = 0 := by rw [hN3, zero_mul]
  have hE1 := Fp_odd_half_sq_eq hp hp5 hk hN_odd hN
  have hE3 := Fp_odd_half_sq_eq hp hp5 hk h3N_odd h3N
  have hE1_clean : (2 : ZMod (p ^ (3 * k))) * (Fp p N : ZMod (p ^ (3 * k))) =
      (-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((N + 1) / 2)).card *
        (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (2 - 2 * X + X ^ 2) := by
    rw [hE1]; dsimp only [X]; ring
  have hE3_clean : (2 : ZMod (p ^ (3 * k))) * (Fp p (3 * N) : ZMod (p ^ (3 * k))) =
      (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
        (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (2 - 6 * X + 9 * X ^ 2) := by
    rw [hE3, hcard, Nat.cast_mul]
    have h3X : (3 : ZMod (p ^ (3 * k))) * (N : ZMod (p ^ (3 * k))) *
        (∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) = 3 * X := by
      rw [mul_assoc, hNS1]
    have h9X2 : ((3 : ZMod (p ^ (3 * k))) * (N : ZMod (p ^ (3 * k)))) ^ 2 *
        (∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2 = 9 * X ^ 2 := by
      calc
        ((3 : ZMod (p ^ (3 * k))) * (N : ZMod (p ^ (3 * k)))) ^ 2 *
            (∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹) ^ 2
          = ((3 : ZMod (p ^ (3 * k))) * (N : ZMod (p ^ (3 * k))) *
              (∑ j ∈ nonMul p ((3 * N + 1) / 2), (j : ZMod (p ^ (3 * k)))⁻¹)) ^ 2 := by ring
        _ = (3 * X) ^ 2 := by rw [h3X]
        _ = 9 * X ^ 2 := by ring
    push_cast
    linear_combination
      (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
        (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (-2 * h3X + h9X2)
  have hcube_poly : (2 - 2 * X + X ^ 2) ^ 3 = 4 * (2 - 6 * X + 9 * X ^ 2) := by
    linear_combination (-32 + 18 * X - 6 * X ^ 2 + X ^ 3) * hX3
  have h8 : (8 : ZMod (p ^ (3 * k))) * (Fp p N : ZMod (p ^ (3 * k))) ^ 3 =
      (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
        (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 * (4 * (2 - 6 * X + 9 * X ^ 2)) := by
    have hpow := congrArg (fun z => z ^ 3) hE1_clean
    calc
      (8 : ZMod (p ^ (3 * k))) * (Fp p N : ZMod (p ^ (3 * k))) ^ 3
        = (2 * (Fp p N : ZMod (p ^ (3 * k)))) ^ 3 := by ring
      _ = ((-1 : ZMod (p ^ (3 * k))) ^ (nonMul p ((N + 1) / 2)).card *
            (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (2 - 2 * X + X ^ 2)) ^ 3 := hpow
      _ = (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
            (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 * (2 - 2 * X + X ^ 2) ^ 3 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 3]
      _ = (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
            (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 * (4 * (2 - 6 * X + 9 * X ^ 2)) := by
              rw [hcube_poly]
  have h8' : (8 : ZMod (p ^ (3 * k))) * (Fp p N : ZMod (p ^ (3 * k))) ^ 3 =
      (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
        (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (4 * (2 - 6 * X + 9 * X ^ 2)) := by
    rw [← Fp_three_mul_congr hp hp5 hk hN]
    calc
      (8 : ZMod (p ^ (3 * k))) * (Fp p (3 * N) : ZMod (p ^ (3 * k)))
        = 4 * (2 * (Fp p (3 * N) : ZMod (p ^ (3 * k)))) := by ring
      _ = 4 * ((-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
            (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (2 - 6 * X + 9 * X ^ 2)) := by
              rw [hE3_clean]
      _ = (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card) *
            (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (4 * (2 - 6 * X + 9 * X ^ 2)) := by
              ring
  have hpoly_inv : (2 - 6 * X + 9 * X ^ 2) * (2 + 6 * X + 9 * X ^ 2) = 4 := by
    linear_combination (81 * X) * hX3
  have hsign_sq : ((-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h16 : (16 : ZMod (p ^ (3 * k))) * (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 =
      (16 : ZMod (p ^ (3 * k))) * (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 := by
    set sgn := (-1 : ZMod (p ^ (3 * k))) ^ (3 * (nonMul p ((N + 1) / 2)).card)
    have heq := h8'.symm.trans h8
    have hmul := congrArg (fun z => sgn * (2 + 6 * X + 9 * X ^ 2) * z) heq
    have hL : sgn * (2 + 6 * X + 9 * X ^ 2) *
        (sgn * (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (4 * (2 - 6 * X + 9 * X ^ 2))) =
        16 * (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 := by
      calc
        sgn * (2 + 6 * X + 9 * X ^ 2) *
            (sgn * (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 * (4 * (2 - 6 * X + 9 * X ^ 2)))
          = sgn ^ 2 * (4 * ((2 - 6 * X + 9 * X ^ 2) * (2 + 6 * X + 9 * X ^ 2))) *
              (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 := by ring
        _ = 1 * (4 * 4) * (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 := by
              rw [hsign_sq, hpoly_inv]
        _ = 16 * (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 2 := by ring
    have hR : sgn * (2 + 6 * X + 9 * X ^ 2) *
        (sgn * (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 * (4 * (2 - 6 * X + 9 * X ^ 2))) =
        16 * (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 := by
      calc
        sgn * (2 + 6 * X + 9 * X ^ 2) *
            (sgn * (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 * (4 * (2 - 6 * X + 9 * X ^ 2)))
          = sgn ^ 2 * (4 * ((2 - 6 * X + 9 * X ^ 2) * (2 + 6 * X + 9 * X ^ 2))) *
              (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 := by ring
        _ = 1 * (4 * 4) * (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 := by
              rw [hsign_sq, hpoly_inv]
        _ = 16 * (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 6 := by ring
    rw [hL, hR] at hmul
    exact hmul
  have h16u : IsUnit (16 : ZMod (p ^ (3 * k))) := isUnit_sixteen_zmod_pow hp hp5
  exact h16u.mul_left_cancel h16

private lemma Fp_zmod_p_full {p : ℕ} (hp : p.Prime) :
    (Fp p p : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have heq : Fp p p = (p - 1).factorial := by
    have hdec := factorial_decomp p hp.pos (p - 1)
    have hdiv : (p - 1) / p = 0 := Nat.div_eq_of_lt (by have := hp.two_le; omega)
    have hadd : p - 1 + 1 = p := by have := hp.two_le; omega
    rw [hdiv, hadd, pow_zero, Nat.factorial_zero, one_mul, one_mul] at hdec
    exact hdec.symm
  rw [heq]
  exact ZMod.wilsons_lemma p

private lemma Fp_zmod_p_block {p : ℕ} (hp : p.Prime) (q r : ℕ) :
    (Fp p (q * p + r) : ZMod p) = (-1 : ZMod p) ^ q * (Fp p r : ZMod p) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : (q + 1) * p + r = p + (q * p + r) := by ring
    rw [h1, Fp_add_eq_prod (dvd_refl p), Nat.cast_mul, Fp_zmod_p_full hp, Nat.cast_prod]
    have hcongr : (∏ j ∈ nonMul p (q * p + r), ((p + j : ℕ) : ZMod p)) =
        (Fp p (q * p + r) : ZMod p) := by
      unfold Fp
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [hcongr, ih, pow_succ]
    ring

private lemma half_Fp_sq_zmod_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Fp p ((p + 1) / 2) : ZMod p) ^ 2 = (-1 : ZMod p) ^ ((p + 1) / 2) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcard : (nonMul p ((p + 1) / 2)).card = (p - 1) / 2 := by
    have heq : nonMul p ((p + 1) / 2) = Finset.Ico 1 ((p + 1) / 2) := by
      ext j
      simp only [nonMul, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hlt, hnd⟩
        refine ⟨?_, hlt⟩
        by_contra h0
        apply hnd
        rw [show j = 0 by omega]
        exact dvd_zero p
      · rintro ⟨h1, hlt⟩
        exact ⟨hlt, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    rw [heq, Nat.card_Ico]
    rcases hp_odd with ⟨r, rfl⟩
    omega
  have hFp : Fp p p = Fp p ((p + 1) / 2) * ∏ j ∈ nonMul p ((p + 1) / 2), (p - j) := by
    unfold Fp
    rw [nonMul_odd_split hp_odd (dvd_refl p), Finset.prod_union (nonMul_odd_disjoint hp_odd)]
    congr 1
    rw [Finset.prod_image]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range] at hx hy
    dsimp only at hxy
    omega
  have hcast : (Fp p p : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * (Fp p ((p + 1) / 2) : ZMod p) ^ 2 := by
    rw [hFp, Nat.cast_mul, Nat.cast_prod]
    have hprod : (∏ j ∈ nonMul p ((p + 1) / 2), ((p - j : ℕ) : ZMod p)) =
        (-1 : ZMod p) ^ ((p - 1) / 2) * (Fp p ((p + 1) / 2) : ZMod p) := by
      have hpow : (-1 : ZMod p) ^ ((p - 1) / 2) =
          ∏ _j ∈ nonMul p ((p + 1) / 2), (-1 : ZMod p) := by
        rw [Finset.prod_const, hcard]
      unfold Fp
      rw [hpow, Nat.cast_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      ring
    rw [hprod]
    ring
  rw [Fp_zmod_p_full hp] at hcast
  have hstep : (p + 1) / 2 = (p - 1) / 2 + 1 := by rcases hp_odd with ⟨r, rfl⟩; omega
  have hsq : (-1 : ZMod p) ^ ((p - 1) / 2) * (-1 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul ((p - 1) / 2)).neg_one_pow
  conv_rhs => rw [hstep, pow_succ]
  calc
    (Fp p ((p + 1) / 2) : ZMod p) ^ 2
      = ((-1 : ZMod p) ^ ((p - 1) / 2) * (-1 : ZMod p) ^ ((p - 1) / 2)) *
          (Fp p ((p + 1) / 2) : ZMod p) ^ 2 := by rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ ((p - 1) / 2) *
          ((-1 : ZMod p) ^ ((p - 1) / 2) * (Fp p ((p + 1) / 2) : ZMod p) ^ 2) := by ring
    _ = (-1 : ZMod p) ^ ((p - 1) / 2) * (-1 : ZMod p) := by rw [← hcast]

private lemma half_Fp_cube_congr {p k n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hn_odd : Odd n) :
    (Fp p ((3 * (n * p ^ k) + 1) / 2) : ZMod (p ^ (3 * k))) =
    (-1 : ZMod (p ^ (3 * k))) ^ ((n * p ^ k - n * p ^ (k - 1)) / 2) *
      (Fp p ((n * p ^ k + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3 := by
  set N := n * p ^ k
  set N' := n * p ^ (k - 1)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hN_odd : Odd N := hn_odd.mul (hp_odd.pow)
  have hN'_odd : Odd N' := hn_odd.mul (hp_odd.pow)
  have hpk_N : p ^ k ∣ N := dvd_mul_left (p ^ k) n
  have hN_eq : N = p * N' := by
    dsimp only [N, N']
    have h1 : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [h1]; ring
  set u : ZMod (p ^ (3 * k)) := (Fp p ((3 * N + 1) / 2) : ZMod (p ^ (3 * k)))
  set v : ZMod (p ^ (3 * k)) :=
    (-1 : ZMod (p ^ (3 * k))) ^ ((N - N') / 2) * (Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3
  have huv_sq : u ^ 2 = v ^ 2 := by
    dsimp only [u, v]
    rw [mul_pow]
    have hsign_sq : ((-1 : ZMod (p ^ (3 * k))) ^ ((N - N') / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsign_sq, one_mul, ← pow_mul]
    exact half_Fp_sq_congr hp hp5 hk hN_odd hpk_N
  let f : ZMod (p ^ (3 * k)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : 3 * k ≠ 0)) (ZMod p)
  have hfp : f u = f v := by
    dsimp only [u, v]
    rw [map_natCast, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast]
    rcases hN'_odd with ⟨r, hr⟩
    rcases hp_odd with ⟨s, hs⟩
    have hN_val : N = 4 * (s * r) + 2 * s + 2 * r + 1 := by
      rw [hN_eq, hr, hs]; ring
    have h3N_decomp : (3 * N + 1) / 2 = ((3 * N' - 1) / 2) * p + (p + 1) / 2 := by
      have h1 : (3 * N' - 1) / 2 = 3 * r + 1 := by omega
      have h2 : (p + 1) / 2 = s + 1 := by omega
      have h3 : (3 * N + 1) / 2 = 6 * (s * r) + 3 * s + 3 * r + 2 := by omega
      rw [h1, h2, h3, hs]; ring
    have hN_decomp : (N + 1) / 2 = ((N' - 1) / 2) * p + (p + 1) / 2 := by
      have h1 : (N' - 1) / 2 = r := by omega
      have h2 : (p + 1) / 2 = s + 1 := by omega
      have h3 : (N + 1) / 2 = 2 * (s * r) + s + r + 1 := by omega
      rw [h1, h2, h3, hs]; ring
    rw [h3N_decomp, hN_decomp, Fp_zmod_p_block hp, Fp_zmod_p_block hp]
    have hsq := half_Fp_sq_zmod_p hp hp5
    have hcube : (Fp p ((p + 1) / 2) : ZMod p) ^ 3 =
        (-1 : ZMod p) ^ ((p + 1) / 2) * (Fp p ((p + 1) / 2) : ZMod p) := by
      calc
        (Fp p ((p + 1) / 2) : ZMod p) ^ 3
          = (Fp p ((p + 1) / 2) : ZMod p) ^ 2 * (Fp p ((p + 1) / 2) : ZMod p) := by ring
        _ = (-1 : ZMod p) ^ ((p + 1) / 2) * (Fp p ((p + 1) / 2) : ZMod p) := by rw [hsq]
    rw [mul_pow, ← pow_mul, hcube]
    have hexp :
        (-1 : ZMod p) ^ ((3 * N' - 1) / 2) =
        (-1 : ZMod p) ^ ((N - N') / 2) *
          (-1 : ZMod p) ^ (((N' - 1) / 2) * 3) * (-1 : ZMod p) ^ ((p + 1) / 2) := by
      rw [← pow_add, ← pow_add]
      have hpar : Even (((3 * N' - 1) / 2) + ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2)) := by
        have h1 : (3 * N' - 1) / 2 = 3 * r + 1 := by omega
        have h2 : (N' - 1) / 2 = r := by omega
        have h3 : (p + 1) / 2 = s + 1 := by omega
        have h4 : (N - N') / 2 = 2 * (s * r) + s := by omega
        rw [h1, h2, h3, h4]
        exact ⟨3 * r + s * r + s + 1, by ring⟩
      have hmul1 : (-1 : ZMod p) ^ ((3 * N' - 1) / 2) *
          (-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2) = 1 := by
        rw [← pow_add]
        exact hpar.neg_one_pow
      have hsq2 : (-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2) *
          (-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2) = 1 := by
        rw [← pow_add, ← two_mul]
        exact (even_two_mul _).neg_one_pow
      calc
        (-1 : ZMod p) ^ ((3 * N' - 1) / 2)
          = (-1 : ZMod p) ^ ((3 * N' - 1) / 2) *
              ((-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2) *
               (-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2)) := by
                rw [hsq2, mul_one]
        _ = ((-1 : ZMod p) ^ ((3 * N' - 1) / 2) *
              (-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2)) *
              (-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2) := by ring
        _ = (-1 : ZMod p) ^ ((N - N') / 2 + ((N' - 1) / 2) * 3 + (p + 1) / 2) := by
              rw [hmul1, one_mul]
    rw [hexp]
    ring
  have hu_plus_v_unit : IsUnit (u + v) := by
    have : NeZero (p ^ (3 * k)) := ⟨pow_ne_zero (3 * k) hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (u + v), ZMod.isUnit_iff_coprime]
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right (3 * k)
    intro hdvd
    have hzero : ((u + v).val : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (u + v).val p).mpr hdvd
    have hcast0 : f (u + v) = 0 := by
      have h1 := congrArg f (ZMod.natCast_zmod_val (u + v))
      rw [map_natCast, hzero] at h1
      exact h1.symm
    rw [map_add, hfp] at hcast0
    have h2v : f (2 * v) = 0 := by
      rw [map_mul, map_ofNat]
      linear_combination hcast0
    have h2u : IsUnit (2 : ZMod (p ^ (3 * k))) := isUnit_two_zmod_pow hp hp5
    have hv_unit : IsUnit v := by
      dsimp only [v]
      have h1 : IsUnit ((-1 : ZMod (p ^ (3 * k))) ^ ((N - N') / 2)) :=
        (isUnit_one.neg).pow _
      have h2 : IsUnit ((Fp p ((N + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3) :=
        (isUnit_natCast_zmod_pow (coprime_Fp hp ((N + 1) / 2))).pow 3
      exact h1.mul h2
    have hunit_map : IsUnit (f (2 * v)) := (h2u.mul hv_unit).map f
    rw [h2v] at hunit_map
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
    exact not_isUnit_zero hunit_map
  have hprod0 : (u + v) * (u - v) = 0 := by
    calc
      (u + v) * (u - v) = u ^ 2 - v ^ 2 := by ring
      _ = 0 := by rw [huv_sq, sub_self]
  have hsub0 : u - v = 0 := hu_plus_v_unit.mul_left_cancel (by rw [mul_zero]; exact hprod0)
  exact sub_eq_zero.mp hsub0

/-! ### Part 6: Putting even and odd cases together -/

private lemma main_even {p n k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hk : 0 < k)
    (heven : Even n) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have h2m : m + m = 2 * m := by ring
  rw [h2m]
  set M := m * p ^ k
  set M' := m * p ^ (k - 1)
  have hM : 1 ≤ M := Nat.mul_pos hm (pow_pos hp.pos k)
  have hM' : 1 ≤ M' := Nat.mul_pos hm (pow_pos hp.pos (k - 1))
  have hMeq : M = p * M' := by
    dsimp only [M, M']
    have h1 : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [h1]; ring
  have h1 := a_even_factorial M hM
  have h2 := a_even_factorial M' hM'
  have hd3 := factorial_decomp p hp.pos (3 * M)
  have hd1 := factorial_decomp p hp.pos M
  have hdiv3 : 3 * M / p = 3 * M' := by
    rw [show 3 * M = p * (3 * M') by rw [hMeq]; ring, Nat.mul_div_cancel_left _ hp.pos]
  have hdiv1 : M / p = M' := by
    rw [hMeq, Nat.mul_div_cancel_left _ hp.pos]
  have hp3M : p ∣ 3 * M := ⟨3 * M', by rw [hMeq]; ring⟩
  have hpM : p ∣ M := ⟨M', hMeq⟩
  rw [hdiv3, Fp_succ_of_dvd hp3M] at hd3
  rw [hdiv1, Fp_succ_of_dvd hpM] at hd1
  have hsign : (-1 : ℤ) ^ M = (-1 : ℤ) ^ M' := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    rw [hMeq, mul_comm, pow_mul]
    rcases Nat.even_or_odd M' with hM'e | hM'o
    · rw [hM'e.neg_one_pow, one_pow]
    · rw [hM'o.neg_one_pow, hp_odd.neg_one_pow]
  have hid : (6 : ℤ) * a (2 * M) * (Fp p M : ℤ) ^ 3 =
      (6 : ℤ) * a (2 * M') * (Fp p (3 * M) : ℤ) := by
    have hpos : ((p : ℤ) ^ (3 * M') * ((M'.factorial : ℤ) ^ 3)) ≠ 0 := by
      positivity
    have hmul : ((p : ℤ) ^ (3 * M') * ((M'.factorial : ℤ) ^ 3)) *
        ((6 : ℤ) * a (2 * M) * (Fp p M : ℤ) ^ 3) =
        ((p : ℤ) ^ (3 * M') * ((M'.factorial : ℤ) ^ 3)) *
        ((6 : ℤ) * a (2 * M') * (Fp p (3 * M) : ℤ)) := by
      have hd1z : (M.factorial : ℤ) = (p : ℤ) ^ M' * (M'.factorial : ℤ) * (Fp p M : ℤ) := by
        exact_mod_cast hd1
      have hd3z : ((3 * M).factorial : ℤ) =
          (p : ℤ) ^ (3 * M') * ((3 * M').factorial : ℤ) * (Fp p (3 * M) : ℤ) := by
        exact_mod_cast hd3
      calc
        ((p : ℤ) ^ (3 * M') * ((M'.factorial : ℤ) ^ 3)) *
            ((6 : ℤ) * a (2 * M) * (Fp p M : ℤ) ^ 3)
          = 6 * a (2 * M) * (((p : ℤ) ^ M' * (M'.factorial : ℤ) * (Fp p M : ℤ)) ^ 3) := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm M' 3]; ring
        _ = 6 * a (2 * M) * ((M.factorial : ℤ) ^ 3) := by rw [← hd1z]
        _ = (-1 : ℤ) ^ M * ((3 * M).factorial : ℤ) := h1
        _ = (-1 : ℤ) ^ M' * ((p : ℤ) ^ (3 * M') * ((3 * M').factorial : ℤ) * (Fp p (3 * M) : ℤ)) := by
              rw [hsign, hd3z]
        _ = (p : ℤ) ^ (3 * M') * ((-1 : ℤ) ^ M' * ((3 * M').factorial : ℤ)) * (Fp p (3 * M) : ℤ) := by
              ring
        _ = (p : ℤ) ^ (3 * M') * (6 * a (2 * M') * ((M'.factorial : ℤ) ^ 3)) * (Fp p (3 * M) : ℤ) := by
              rw [← h2]
        _ = ((p : ℤ) ^ (3 * M') * ((M'.factorial : ℤ) ^ 3)) *
              ((6 : ℤ) * a (2 * M') * (Fp p (3 * M) : ℤ)) := by ring
    exact mul_left_cancel₀ hpos hmul
  rw [show 2 * m * p ^ k = 2 * M by dsimp only [M]; ring]
  rw [show 2 * m * p ^ (k - 1) = 2 * M' by dsimp only [M']; ring]
  rw [show ((p : ℤ) ^ (3 * k)) = (((p ^ (3 * k) : ℕ) : ℤ)) by push_cast; rfl]
  rw [← ZMod.intCast_eq_intCast_iff]
  have hid_z := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * k))) hid
  push_cast at hid_z
  have hFp3 := Fp_three_mul_congr hp hp5 hk (show p ^ k ∣ M from dvd_mul_left (p ^ k) m)
  rw [hFp3] at hid_z
  have h6u : IsUnit (6 : ZMod (p ^ (3 * k))) := isUnit_six_zmod_pow hp hp5
  have hFpu : IsUnit ((Fp p M : ZMod (p ^ (3 * k))) ^ 3) :=
    (isUnit_natCast_zmod_pow (coprime_Fp hp M)).pow 3
  have hunit : IsUnit ((6 : ZMod (p ^ (3 * k))) * (Fp p M : ZMod (p ^ (3 * k))) ^ 3) :=
    h6u.mul hFpu
  apply hunit.mul_left_cancel
  linear_combination hid_z

private lemma main_odd {p n k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hodd : Odd n) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  set N := n * p ^ k
  set N' := n * p ^ (k - 1)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hN_odd : Odd N := hodd.mul (hp_odd.pow)
  have hN'_odd : Odd N' := hodd.mul (hp_odd.pow)
  have hN_eq : N = p * N' := by
    dsimp only [N, N']
    have h1 : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [h1]; ring
  set M := (N - 1) / 2
  set M' := (N' - 1) / 2
  have hN_2M : N = 2 * M + 1 := by rcases hN_odd with ⟨r, hr⟩; dsimp only [M]; omega
  have hN'_2M' : N' = 2 * M' + 1 := by rcases hN'_odd with ⟨r, hr⟩; dsimp only [M']; omega
  have h1 := a_odd_factorial M
  have h2 := a_odd_factorial M'
  rw [← hN_2M] at h1
  rw [← hN'_2M'] at h2
  have hd3 := factorial_decomp p hp.pos (3 * M + 1)
  have hd1 := factorial_decomp p hp.pos M
  have hdiv3 : (3 * M + 1) / p = 3 * M' + 1 := by
    have hA : 3 * M + 1 = p * (3 * M' + 1) + (p - 1) / 2 := by
      rcases hp_odd with ⟨s, hs⟩
      have hps : (p - 1) / 2 = s := by omega
      have h2 : 2 * (3 * M + 1) + 1 = 3 * N := by omega
      have h3 : 3 * N = p * (2 * (3 * M' + 1) + 1) := by
        rw [hN_eq, hN'_2M']; ring
      have h4 : 2 * (3 * M + 1) + 1 = 2 * (p * (3 * M' + 1) + s) + 1 := by
        rw [h2, h3, hs]; ring
      rw [hps]
      omega
    rw [hA, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv1 : M / p = M' := by
    have hA : M = p * M' + (p - 1) / 2 := by
      rcases hp_odd with ⟨s, hs⟩
      have hps : (p - 1) / 2 = s := by omega
      have h2 : 2 * M + 1 = p * (2 * M' + 1) := by rw [← hN_2M, ← hN'_2M', hN_eq]
      have h4 : 2 * M + 1 = 2 * (p * M' + s) + 1 := by
        rw [h2, hs]; ring
      rw [hps]
      omega
    rw [hA, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have h3M2 : 3 * M + 1 + 1 = (3 * N + 1) / 2 := by omega
  have hM1 : M + 1 = (N + 1) / 2 := by omega
  rw [hdiv3, h3M2] at hd3
  rw [hdiv1, hM1] at hd1
  have hMle : M' ≤ M := by
    have : N' ≤ N := by rw [hN_eq]; exact Nat.le_mul_of_pos_left N' hp.pos
    omega
  have hsub_eq : M - M' = (N - N') / 2 := by omega
  have hid : a N * (Fp p ((N + 1) / 2) : ℤ) ^ 3 =
      (-1 : ℤ) ^ ((N - N') / 2) * a N' * (Fp p ((3 * N + 1) / 2) : ℤ) := by
    have hN'_pos : 0 < N' := by rcases hN'_odd with ⟨r, hr⟩; omega
    have hpos : ((p : ℤ) ^ (3 * M' + 1) * (N' : ℤ) * ((M'.factorial : ℤ) ^ 3)) ≠ 0 := by
      positivity
    have hmul : ((p : ℤ) ^ (3 * M' + 1) * (N' : ℤ) * ((M'.factorial : ℤ) ^ 3)) *
        (a N * (Fp p ((N + 1) / 2) : ℤ) ^ 3) =
        ((p : ℤ) ^ (3 * M' + 1) * (N' : ℤ) * ((M'.factorial : ℤ) ^ 3)) *
        ((-1 : ℤ) ^ ((N - N') / 2) * a N' * (Fp p ((3 * N + 1) / 2) : ℤ)) := by
      have hd1z : (M.factorial : ℤ) = (p : ℤ) ^ M' * (M'.factorial : ℤ) * (Fp p ((N + 1) / 2) : ℤ) := by
        exact_mod_cast hd1
      have hd3z : ((3 * M + 1).factorial : ℤ) =
          (p : ℤ) ^ (3 * M' + 1) * ((3 * M' + 1).factorial : ℤ) * (Fp p ((3 * N + 1) / 2) : ℤ) := by
        exact_mod_cast hd3
      have hNz : (N : ℤ) = (p : ℤ) * (N' : ℤ) := by exact_mod_cast hN_eq
      have h2M1 : 2 * (M : ℤ) + 1 = (N : ℤ) := by exact_mod_cast hN_2M.symm
      have h2M'1 : 2 * (M' : ℤ) + 1 = (N' : ℤ) := by exact_mod_cast hN'_2M'.symm
      rw [h2M1] at h1
      rw [h2M'1] at h2
      have hsgn : (-1 : ℤ) ^ M = (-1 : ℤ) ^ ((N - N') / 2) * (-1 : ℤ) ^ M' := by
        rw [← hsub_eq, ← pow_add, Nat.sub_add_cancel hMle]
      have hsq : (-1 : ℤ) ^ M' * (-1 : ℤ) ^ M' = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨M', by ring⟩]
      calc
        ((p : ℤ) ^ (3 * M' + 1) * (N' : ℤ) * ((M'.factorial : ℤ) ^ 3)) *
            (a N * (Fp p ((N + 1) / 2) : ℤ) ^ 3)
          = ((p : ℤ) * (N' : ℤ)) * a N *
              (((p : ℤ) ^ M' * (M'.factorial : ℤ) * (Fp p ((N + 1) / 2) : ℤ)) ^ 3) := by
                rw [mul_pow, mul_pow, ← pow_mul, mul_comm M' 3, pow_succ]; ring
        _ = (N : ℤ) * a N * ((M.factorial : ℤ) ^ 3) := by rw [← hNz, ← hd1z]
        _ = (-1 : ℤ) ^ M * ((3 * M + 1).factorial : ℤ) := h1
        _ = (-1 : ℤ) ^ ((N - N') / 2) * (-1 : ℤ) ^ M' *
              ((p : ℤ) ^ (3 * M' + 1) * ((3 * M' + 1).factorial : ℤ) *
                (Fp p ((3 * N + 1) / 2) : ℤ)) := by rw [hsgn, hd3z]
        _ = (p : ℤ) ^ (3 * M' + 1) * (-1 : ℤ) ^ ((N - N') / 2) *
              ((-1 : ℤ) ^ M' * ((3 * M' + 1).factorial : ℤ)) *
              (Fp p ((3 * N + 1) / 2) : ℤ) := by ring
        _ = (p : ℤ) ^ (3 * M' + 1) * (-1 : ℤ) ^ ((N - N') / 2) *
              ((N' : ℤ) * a N' * ((M'.factorial : ℤ) ^ 3)) *
              (Fp p ((3 * N + 1) / 2) : ℤ) := by rw [← h2]
        _ = ((p : ℤ) ^ (3 * M' + 1) * (N' : ℤ) * ((M'.factorial : ℤ) ^ 3)) *
              ((-1 : ℤ) ^ ((N - N') / 2) * a N' * (Fp p ((3 * N + 1) / 2) : ℤ)) := by ring
    exact mul_left_cancel₀ hpos hmul
  rw [show ((p : ℤ) ^ (3 * k)) = (((p ^ (3 * k) : ℕ) : ℤ)) by push_cast; rfl]
  rw [← ZMod.intCast_eq_intCast_iff]
  have hid_z := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * k))) hid
  push_cast at hid_z
  have hcube := half_Fp_cube_congr hp hp5 hk hodd
  dsimp only [N, N'] at hid_z ⊢
  rw [hcube] at hid_z
  have hsign_sq : (-1 : ZMod (p ^ (3 * k))) ^ ((n * p ^ k - n * p ^ (k - 1)) / 2) *
      (-1 : ZMod (p ^ (3 * k))) ^ ((n * p ^ k - n * p ^ (k - 1)) / 2) = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨_, by ring⟩]
  have hFpu : IsUnit ((Fp p ((n * p ^ k + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3) :=
    (isUnit_natCast_zmod_pow (coprime_Fp hp _)).pow 3
  apply hFpu.mul_left_cancel
  calc
    (Fp p ((n * p ^ k + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3 * (a (n * p ^ k) : ZMod (p ^ (3 * k)))
      = (a (n * p ^ k) : ZMod (p ^ (3 * k))) * (Fp p ((n * p ^ k + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3 := by
          ring
    _ = ((-1 : ZMod (p ^ (3 * k))) ^ ((n * p ^ k - n * p ^ (k - 1)) / 2) *
          (-1 : ZMod (p ^ (3 * k))) ^ ((n * p ^ k - n * p ^ (k - 1)) / 2)) *
          (Fp p ((n * p ^ k + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3 *
          (a (n * p ^ (k - 1)) : ZMod (p ^ (3 * k))) := by
            rw [hid_z]; ring
    _ = (Fp p ((n * p ^ k + 1) / 2) : ZMod (p ^ (3 * k))) ^ 3 *
          (a (n * p ^ (k - 1)) : ZMod (p ^ (3 * k))) := by
            rw [hsign_sq, one_mul]

private lemma main_proof :
    ∀ p n k : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < k →
      a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  intro p n k hp hp5 hn hk
  rcases Nat.even_or_odd n with heven | hodd
  · exact main_even hp hp5 hn hk heven
  · exact main_odd hp hp5 hk hodd

end

end OMA.P_oeis_a361710

theorem OMA.solution : type_of% @OMA.S_oeis_a361710.main :=
  OMA.P_oeis_a361710.main_proof
