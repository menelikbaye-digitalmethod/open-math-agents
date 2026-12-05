import OMAStatements.S_oeis_a059777

/-!
# Proof of OEIS A059777 (Gladkovskii's continued fraction conjecture)

We prove `OMA.S_oeis_a059777.main`: for every `n : ℕ`,
`(a n : ℚ) = coeff n ((q 0 (n + 1) - 1)⁻¹)`.

## Proof outline
1. **Modular agreement `EqMod N f g`**: `∀ n < N, coeff n f = coeff n g`, closed under
   `+`, `-`, `*`, and `⁻¹` for series with nonzero constant term.
2. **Exact telescoping for the continued fraction**: With `y = -X` and
   `psi = ∑_{m ≥ 0} y^(m*(m+1)/2)`, define `H 0 = 1 + (1 - y) * psi` and for `k ≥ 1`,
   `H k = ∑_{j ≥ 0} y^(j*k + j*(j-1)/2) * (1 - y^(j+1))`. Then `H 1 = 1`,
   `H k = (1 + y^k) * H (k + 1) - y^(k + 2) * H (k + 2)` for all `k ≥ 0`, and
   `EqMod k (H k) (H (k + 1))` for `k ≥ 1`. Induction on depth `d` proves
   `EqMod (k + d) (q k d) (H k * (H (k + 1))⁻¹)` for all `k, d`, hence
   `EqMod (n + 1) (q 0 (n + 1) - 1) ((1 + X) * psi)`.
3. **Finite-polynomial proof of Gauss's identity**: Over `ℚ⟦X⟧`, the degree-`2N` polynomial
   `Qpoly N = ∏_{j=0}^{N-1} (1 + y^(j+1) * Z) * (y^j + Z)` satisfies the q-shift equation
   `(y^N + y * Z) * Qpoly N (y * Z) = y^N * (1 + y^(N+1) * Z) * Qpoly N (Z)`, yielding
   `(Qpoly N).coeff m * qfac m * qfac (2N - m) = y^(triExp N m) * qfac (2N)`.
   Evaluating at `Z = 1` and reducing modulo `X^N` gives
   `EqMod N (∏_{j=0}^{N-1} (1 - y^(2j+2))) ((∏_{j=0}^{N-1} (1 - y^(2j+1))) * psi)`.
4. **Product generating function for `ways`**: Define `W k` with `coeff n (W k) = ways k n`.
   For `N = n + 1`, `W (2N) * (1 + X) * ∏ (1 - y^(2j+2)) = ∏ (1 - y^(2j+1))` and
   `EqMod (n + 1) (W n) (W (2N))`, whence `EqMod (n + 1) (W n * (q 0 (n + 1) - 1)) 1`
   and `(a n : ℚ) = coeff n ((q 0 (n + 1) - 1)⁻¹)`.
-/

namespace OMA.P_oeis_a059777

open PowerSeries
open OMA.S_oeis_a059777

/-! ## Section 1: Congruence modulo `X ^ N` (`EqMod`) -/

private noncomputable def y : ℚ⟦X⟧ := -X

private def EqMod (N : ℕ) (f g : ℚ⟦X⟧) : Prop :=
  ∀ n < N, coeff n f = coeff n g

private lemma eqMod_refl (N : ℕ) (f : ℚ⟦X⟧) : EqMod N f f := fun _ _ => rfl

private lemma eqMod_symm {N : ℕ} {f g : ℚ⟦X⟧} (h : EqMod N f g) : EqMod N g f :=
  fun n hn => (h n hn).symm

private lemma eqMod_trans {N : ℕ} {f g h : ℚ⟦X⟧} (h1 : EqMod N f g) (h2 : EqMod N g h) :
    EqMod N f h := fun n hn => (h1 n hn).trans (h2 n hn)

private lemma eqMod_of_le {M N : ℕ} {f g : ℚ⟦X⟧} (hMN : M ≤ N) (h : EqMod N f g) :
    EqMod M f g := fun n hn => h n (lt_of_lt_of_le hn hMN)

private lemma eqMod_add {N : ℕ} {f₁ f₂ g₁ g₂ : ℚ⟦X⟧}
    (hf : EqMod N f₁ f₂) (hg : EqMod N g₁ g₂) : EqMod N (f₁ + g₁) (f₂ + g₂) := by
  intro n hn
  rw [map_add, map_add, hf n hn, hg n hn]

private lemma eqMod_sub {N : ℕ} {f₁ f₂ g₁ g₂ : ℚ⟦X⟧}
    (hf : EqMod N f₁ f₂) (hg : EqMod N g₁ g₂) : EqMod N (f₁ - g₁) (f₂ - g₂) := by
  intro n hn
  rw [map_sub, map_sub, hf n hn, hg n hn]

private lemma eqMod_mul {N : ℕ} {f₁ f₂ g₁ g₂ : ℚ⟦X⟧}
    (hf : EqMod N f₁ f₂) (hg : EqMod N g₁ g₂) : EqMod N (f₁ * g₁) (f₂ * g₂) := by
  intro n hn
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hf j (by omega), hg (n - j) (by omega)]

private lemma eqMod_mul_left {N : ℕ} (h : ℚ⟦X⟧) {f g : ℚ⟦X⟧} (hfg : EqMod N f g) :
    EqMod N (h * f) (h * g) := eqMod_mul (eqMod_refl N h) hfg

private lemma eqMod_mul_right {N : ℕ} {f g : ℚ⟦X⟧} (h : ℚ⟦X⟧) (hfg : EqMod N f g) :
    EqMod N (f * h) (g * h) := eqMod_mul hfg (eqMod_refl N h)

private lemma eqMod_cancel_left {N : ℕ} {u f g : ℚ⟦X⟧}
    (hu : constantCoeff u ≠ 0) (h : EqMod N (u * f) (u * g)) : EqMod N f g := by
  have h1 := eqMod_mul_left u⁻¹ h
  rw [← mul_assoc, ← mul_assoc, PowerSeries.inv_mul_cancel u hu, one_mul, one_mul] at h1
  exact h1

private lemma eqMod_cancel_right {N : ℕ} {u f g : ℚ⟦X⟧}
    (hu : constantCoeff u ≠ 0) (h : EqMod N (f * u) (g * u)) : EqMod N f g := by
  rw [mul_comm f u, mul_comm g u] at h
  exact eqMod_cancel_left hu h

private lemma eqMod_inv {N : ℕ} {f g : ℚ⟦X⟧}
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) (hfg : EqMod N f g) :
    EqMod N f⁻¹ g⁻¹ := by
  apply eqMod_cancel_left hf
  rw [PowerSeries.mul_inv_cancel f hf]
  have h1 : EqMod N (f * g⁻¹) (g * g⁻¹) := eqMod_mul_right g⁻¹ hfg
  rw [PowerSeries.mul_inv_cancel g hg] at h1
  exact eqMod_symm h1

private lemma coeff_y_pow (k n : ℕ) :
    coeff n (y ^ k) = if n = k then (-1 : ℚ) ^ k else 0 := by
  have hy : y ^ k = C ((-1 : ℚ) ^ k) * X ^ k := by
    unfold y
    rw [show (-X : ℚ⟦X⟧) = C (-1 : ℚ) * X by simp, mul_pow, map_pow]
  rw [hy, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

private lemma coeff_y_pow_mul (k : ℕ) (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (y ^ k * f) = if k ≤ n then (-1 : ℚ) ^ k * coeff (n - k) f else 0 := by
  have hy : y ^ k = C ((-1 : ℚ) ^ k) * X ^ k := by
    unfold y
    rw [show (-X : ℚ⟦X⟧) = C (-1 : ℚ) * X by simp, mul_pow, map_pow]
  rw [hy, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private lemma eqMod_y_pow_mul_zero {N k : ℕ} (f : ℚ⟦X⟧) (hk : N ≤ k) :
    EqMod N (y ^ k * f) 0 := by
  intro n hn
  rw [coeff_y_pow_mul, if_neg (by omega), map_zero]

private lemma eqMod_y_pow_mul_shift {M k : ℕ} {f g : ℚ⟦X⟧} (h : EqMod M f g) :
    EqMod (k + M) (y ^ k * f) (y ^ k * g) := by
  intro n hn
  rw [coeff_y_pow_mul, coeff_y_pow_mul]
  split_ifs with hkn
  · rw [h (n - k) (by omega)]
  · rfl

private lemma eqMod_y_pow_mul_one_sub {N k i : ℕ} (hki : N ≤ k + i) :
    EqMod N (y ^ k * (1 - y ^ i)) (y ^ k) := by
  intro n hn
  rw [mul_sub, mul_one, ← pow_add, map_sub, coeff_y_pow (k + i) n, if_neg (by omega), sub_zero]

private lemma eqMod_y_pow_mul_prod_one_sub {ι : Type*} {N k : ℕ} (s : Finset ι) (e : ι → ℕ)
    (he : ∀ i ∈ s, N ≤ k + e i) :
    EqMod N (y ^ k * ∏ i ∈ s, (1 - y ^ (e i))) (y ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : EqMod N (y ^ k * (1 - y ^ (e a))) (y ^ k) :=
      eqMod_y_pow_mul_one_sub (he a (Finset.mem_insert_self a s))
    have h2 : EqMod N ((y ^ k * (1 - y ^ (e a))) * ∏ i ∈ s, (1 - y ^ (e i)))
        (y ^ k * ∏ i ∈ s, (1 - y ^ (e i))) := eqMod_mul_right _ h1
    rw [mul_assoc] at h2
    exact eqMod_trans h2 (ih (fun i hi => he i (Finset.mem_insert_of_mem hi)))

private lemma eqMod_finset_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, EqMod N (f i) (g i)) :
    EqMod N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro n hn
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi n hn)

private lemma eqMod_finset_prod {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, EqMod N (f i) (g i)) :
    EqMod N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-! ## Section 2: Exact telescoping for Gladkovskii's continued fraction -/

private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by
  unfold tri
  have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ (fun m => by rw [tri_succ]; omega)

private lemma le_tri (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => simp [tri]
  | succ k ih => rw [tri_succ]; omega

private noncomputable def psi : ℚ⟦X⟧ :=
  mk fun n => coeff n (∑ m ∈ Finset.range (n + 1), y ^ (tri m))

private lemma coeff_psi_eq_sum {n M : ℕ} (hM : n ≤ M) :
    coeff n psi = coeff n (∑ m ∈ Finset.range (M + 1), y ^ (tri m)) := by
  unfold psi
  rw [coeff_mk, map_sum, map_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m hm hnot
  rw [Finset.mem_range] at hm hnot
  rw [coeff_y_pow, if_neg]
  have := le_tri m
  omega

private lemma eqMod_psi_sum (N : ℕ) :
    EqMod N psi (∑ m ∈ Finset.range N, y ^ (tri m)) := by
  intro n hn
  rw [coeff_psi_eq_sum (M := N) (by omega), Finset.sum_range_succ, map_add, coeff_y_pow,
      if_neg (by have := le_tri N; omega), add_zero]

private lemma constantCoeff_psi : constantCoeff psi = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_psi_eq_sum le_rfl]
  simp [tri]

private noncomputable def Hpos (k : ℕ) : ℚ⟦X⟧ :=
  mk fun n => coeff n (∑ j ∈ Finset.range (n + 1),
    y ^ (j * k + j * (j - 1) / 2) * (1 - y ^ (j + 1)))

private lemma coeff_Hpos_eq_sum {k n M : ℕ} (hk : 1 ≤ k) (hM : n ≤ M) :
    coeff n (Hpos k) = coeff n (∑ j ∈ Finset.range (M + 1),
      y ^ (j * k + j * (j - 1) / 2) * (1 - y ^ (j + 1))) := by
  unfold Hpos
  rw [coeff_mk, map_sum, map_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hnot
  rw [Finset.mem_range] at hj hnot
  rw [coeff_y_pow_mul, if_neg]
  have : j ≤ j * k := Nat.le_mul_of_pos_right j hk
  omega

private lemma Hpos_one : Hpos 1 = 1 := by
  ext n
  rw [coeff_Hpos_eq_sum le_rfl le_rfl]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      y ^ (j * 1 + j * (j - 1) / 2) * (1 - y ^ (j + 1)) =
      y ^ (tri j) - y ^ (tri (j + 1)) := by
    intro j _
    have hj : j * 1 + j * (j - 1) / 2 = tri j := by
      unfold tri
      cases j with
      | zero => simp
      | succ m =>
        have : (m + 1) * 1 + (m + 1) * m / 2 = (m + 1) * (m + 2) / 2 := by
          have h1 : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          omega
        simpa using this
    rw [hj, mul_sub, mul_one, ← pow_add, tri_succ]
  rw [Finset.sum_congr rfl hterm]
  have htel : ∑ j ∈ Finset.range (n + 1), (y ^ tri j - y ^ tri (j + 1)) =
      y ^ tri 0 - y ^ tri (n + 1) := by
    have h := Finset.sum_range_sub' (fun j => y ^ tri j) (n + 1)
    simpa using h
  rw [htel, show tri 0 = 0 from rfl, pow_zero, map_sub, coeff_y_pow,
      if_neg (by have := le_tri (n + 1); omega), sub_zero]

private lemma constantCoeff_Hpos {k : ℕ} (hk : 1 ≤ k) : constantCoeff (Hpos k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_Hpos_eq_sum hk le_rfl]
  simp [y]

private lemma eqMod_Hpos_succ {k : ℕ} (hk : 1 ≤ k) : EqMod k (Hpos k) (Hpos (k + 1)) := by
  intro n hn
  rw [coeff_Hpos_eq_sum hk le_rfl, coeff_Hpos_eq_sum (by omega) le_rfl, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : k ≤ (m + 1) * k + (m + 1) * m / 2 := by
      have : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k (by omega)
      omega
    have h2 : k ≤ (m + 1) * (k + 1) + (m + 1) * m / 2 := by
      have : k + 1 ≤ (m + 1) * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (by omega)
      omega
    rw [coeff_y_pow_mul, coeff_y_pow_mul, if_neg (by omega), if_neg (by omega)]

private lemma Hpos_rec {k : ℕ} (hk : 1 ≤ k) :
    Hpos k = (1 + y ^ k) * Hpos (k + 1) - y ^ (k + 2) * Hpos (k + 2) := by
  ext n
  have h1 : coeff n ((1 + y ^ k) * Hpos (k + 1)) =
      coeff n (Hpos (k + 1)) + coeff n (y ^ k * Hpos (k + 1)) := by
    rw [add_mul, one_mul, map_add]
  rw [map_sub, h1]
  have hs0 : coeff n (Hpos k) = coeff n (∑ j ∈ Finset.range (n + 2),
      y ^ (j * k + j * (j - 1) / 2) * (1 - y ^ (j + 1))) :=
    coeff_Hpos_eq_sum hk (by omega)
  have hs1 : coeff n (Hpos (k + 1)) = coeff n (∑ j ∈ Finset.range (n + 2),
      y ^ (j * (k + 1) + j * (j - 1) / 2) * (1 - y ^ (j + 1))) :=
    coeff_Hpos_eq_sum (by omega) (by omega)
  have hs1_shift : coeff n (y ^ k * Hpos (k + 1)) =
      coeff n (∑ j ∈ Finset.range (n + 1),
        y ^ ((j + 1) * k + (j + 1) * j / 2) * (1 - y ^ (j + 1))) := by
    rw [coeff_y_pow_mul]
    split_ifs with hkn
    · rw [coeff_Hpos_eq_sum (k := k + 1) (n := n - k) (M := n) (by omega) (by omega)]
      have hback := coeff_y_pow_mul k (∑ j ∈ Finset.range (n + 1),
        y ^ (j * (k + 1) + j * (j - 1) / 2) * (1 - y ^ (j + 1))) n
      rw [if_pos hkn] at hback
      rw [← hback, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← pow_add]
      congr 2
      have hexp : k + (j * (k + 1) + j * (j - 1) / 2) = (j + 1) * k + (j + 1) * j / 2 := by
        cases j with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have htri : (r + 1) + (r + 1) * r / 2 = (r + 1 + 1) * (r + 1) / 2 := by
            have h := tri_succ r
            unfold tri at h
            have h1 : (r + 1 + 1) * (r + 1) = (r + 1) * (r + 1 + 1) := by ring
            have h2 : (r + 1) * r = r * (r + 1) := by ring
            rw [h1, h2]
            omega
          have : (r + 1) * (k + 1) = (r + 1) * k + (r + 1) := by ring
          have : (r + 1 + 1) * k = k + (r + 1) * k := by ring
          omega
      rw [hexp]
    · rw [map_sum]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_y_pow_mul, if_neg]
      have : k ≤ (j + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos j)
      omega
  have hs2_shift : coeff n (y ^ (k + 2) * Hpos (k + 2)) =
      coeff n (∑ j ∈ Finset.range (n + 1),
        y ^ ((j + 1) * k + (j + 1) * j / 2 + (j + 2)) * (1 - y ^ (j + 1))) := by
    rw [coeff_y_pow_mul]
    split_ifs with hkn
    · rw [coeff_Hpos_eq_sum (k := k + 2) (n := n - (k + 2)) (M := n) (by omega) (by omega)]
      have hback := coeff_y_pow_mul (k + 2) (∑ j ∈ Finset.range (n + 1),
        y ^ (j * (k + 2) + j * (j - 1) / 2) * (1 - y ^ (j + 1))) n
      rw [if_pos hkn] at hback
      rw [← hback, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← pow_add]
      congr 2
      have hexp : (k + 2) + (j * (k + 2) + j * (j - 1) / 2) =
          (j + 1) * k + (j + 1) * j / 2 + (j + 2) := by
        cases j with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have htri : (r + 1) + (r + 1) * r / 2 = (r + 1 + 1) * (r + 1) / 2 := by
            have h := tri_succ r
            unfold tri at h
            have h1 : (r + 1 + 1) * (r + 1) = (r + 1) * (r + 1 + 1) := by ring
            have h2 : (r + 1) * r = r * (r + 1) := by ring
            rw [h1, h2]
            omega
          have : (r + 1) * (k + 2) = (r + 1) * k + 2 * (r + 1) := by ring
          have : (r + 1 + 1) * k = k + (r + 1) * k := by ring
          omega
      rw [hexp]
    · rw [map_sum]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_y_pow_mul, if_neg]
      have : k ≤ (j + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos j)
      omega
  rw [hs0, hs1, hs1_shift, hs2_shift, ← map_add, ← map_sub]
  congr 1
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.zero_mul, zero_add, Nat.zero_sub, Nat.zero_div, pow_zero, one_mul,
    Nat.add_sub_cancel, pow_one]
  have hcomb :
      (∑ j ∈ Finset.range (n + 1),
          y ^ ((j + 1) * (k + 1) + (j + 1) * j / 2) * (1 - y ^ (j + 2))) +
        (1 - y) +
        (∑ j ∈ Finset.range (n + 1),
          y ^ ((j + 1) * k + (j + 1) * j / 2) * (1 - y ^ (j + 1))) -
        (∑ j ∈ Finset.range (n + 1),
          y ^ ((j + 1) * k + (j + 1) * j / 2 + (j + 2)) * (1 - y ^ (j + 1))) =
      (∑ j ∈ Finset.range (n + 1),
          y ^ ((j + 1) * k + (j + 1) * j / 2) * (1 - y ^ (j + 2))) +
        (1 - y) := by
    have hsum :
        (∑ j ∈ Finset.range (n + 1),
            y ^ ((j + 1) * (k + 1) + (j + 1) * j / 2) * (1 - y ^ (j + 2))) +
        (∑ j ∈ Finset.range (n + 1),
            y ^ ((j + 1) * k + (j + 1) * j / 2) * (1 - y ^ (j + 1))) -
        (∑ j ∈ Finset.range (n + 1),
            y ^ ((j + 1) * k + (j + 1) * j / 2 + (j + 2)) * (1 - y ^ (j + 1))) =
        ∑ j ∈ Finset.range (n + 1),
            y ^ ((j + 1) * k + (j + 1) * j / 2) * (1 - y ^ (j + 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have he1 : (j + 1) * (k + 1) + (j + 1) * j / 2 =
          ((j + 1) * k + (j + 1) * j / 2) + (j + 1) := by ring
      rw [he1, pow_add, pow_add]
      have hy : y ^ (j + 2) = y ^ (j + 1) * y := by rw [pow_succ]
      ring
    rw [← hsum]
    ring
  exact hcomb.symm

private noncomputable def H : ℕ → ℚ⟦X⟧
  | 0 => 1 + (1 - y) * psi
  | k + 1 => Hpos (k + 1)

private lemma H_zero_rec : H 0 = (1 + y ^ 0) * H 1 - y ^ 2 * H 2 := by
  rw [show H 0 = 1 + (1 - y) * psi from rfl, show H 1 = 1 from Hpos_one,
      show H 2 = Hpos 2 from rfl, pow_zero, mul_one]
  ext n
  have h1 : coeff n (1 + (1 - y) * psi) = coeff n (1 + (1 - y) * ∑ m ∈ Finset.range (n + 2), y ^ tri m) := by
    rw [map_add, map_add]
    congr 1
    rw [sub_mul, one_mul, sub_mul, one_mul, map_sub, map_sub,
        coeff_psi_eq_sum (M := n + 1) (by omega)]
    congr 1
    rw [show y * psi = y ^ 1 * psi by rw [pow_one],
        show y * ∑ m ∈ Finset.range (n + 2), y ^ tri m =
          y ^ 1 * ∑ m ∈ Finset.range (n + 2), y ^ tri m by rw [pow_one],
        coeff_y_pow_mul, coeff_y_pow_mul]
    split_ifs with h1n
    · rw [coeff_psi_eq_sum (M := n + 1) (by omega)]
    · rfl
  have h2 : coeff n (y ^ 2 * Hpos 2) = coeff n (y ^ 2 * ∑ j ∈ Finset.range (n + 1),
      y ^ (j * 2 + j * (j - 1) / 2) * (1 - y ^ (j + 1))) := by
    rw [coeff_y_pow_mul, coeff_y_pow_mul]
    split_ifs with h2n
    · rw [coeff_Hpos_eq_sum (k := 2) (n := n - 2) (M := n) (by omega) (by omega)]
    · rfl
  rw [h1, map_sub, h2, ← map_sub]
  have hpoly : (1 + (1 - y) * ∑ m ∈ Finset.range (n + 2), y ^ tri m) -
      ((1 + 1) - y ^ 2 * ∑ j ∈ Finset.range (n + 1),
        y ^ (j * 2 + j * (j - 1) / 2) * (1 - y ^ (j + 1))) = -y ^ tri (n + 2) := by
    have hsum1 : (1 - y) * ∑ m ∈ Finset.range (n + 2), y ^ tri m =
        1 - y ^ tri (n + 2) - ∑ j ∈ Finset.range (n + 1), (y ^ (tri (j + 1) + 1) - y ^ tri (j + 2)) := by
      rw [Finset.mul_sum]
      have hterm : ∀ m ∈ Finset.range (n + 2), (1 - y) * y ^ tri m = y ^ tri m - y ^ (tri m + 1) := by
        intro m _; rw [sub_mul, one_mul, pow_succ']
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ' _ (n + 1)]
      simp only [show tri 0 = 0 from rfl, pow_zero, zero_add, pow_one]
      have htel : ∑ j ∈ Finset.range (n + 1), (y ^ tri (j + 1) - y ^ tri (j + 2)) =
          y ^ tri 1 - y ^ tri (n + 2) := by
        simpa using Finset.sum_range_sub' (fun j => y ^ tri (j + 1)) (n + 1)
      have hsub_eq : (∑ j ∈ Finset.range (n + 1), (y ^ tri (j + 1) - y ^ (tri (j + 1) + 1))) +
          (∑ j ∈ Finset.range (n + 1), (y ^ (tri (j + 1) + 1) - y ^ tri (j + 2))) =
          ∑ j ∈ Finset.range (n + 1), (y ^ tri (j + 1) - y ^ tri (j + 2)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _; ring
      have ht1 : tri 1 = 1 := rfl
      rw [ht1, pow_one] at htel
      calc (∑ j ∈ Finset.range (n + 1), (y ^ tri (j + 1) - y ^ (tri (j + 1) + 1))) + (1 - y)
          = (∑ j ∈ Finset.range (n + 1), (y ^ tri (j + 1) - y ^ tri (j + 2))) -
              (∑ j ∈ Finset.range (n + 1), (y ^ (tri (j + 1) + 1) - y ^ tri (j + 2))) + (1 - y) := by
                rw [← hsub_eq]; ring
        _ = (y - y ^ tri (n + 2)) -
              (∑ j ∈ Finset.range (n + 1), (y ^ (tri (j + 1) + 1) - y ^ tri (j + 2))) + (1 - y) := by
                rw [htel]
        _ = 1 - y ^ tri (n + 2) -
              ∑ j ∈ Finset.range (n + 1), (y ^ (tri (j + 1) + 1) - y ^ tri (j + 2)) := by ring
    have hsum2 : y ^ 2 * ∑ j ∈ Finset.range (n + 1),
        y ^ (j * 2 + j * (j - 1) / 2) * (1 - y ^ (j + 1)) =
        ∑ j ∈ Finset.range (n + 1), (y ^ (tri (j + 1) + 1) - y ^ tri (j + 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have he1 : 2 + (j * 2 + j * (j - 1) / 2) = tri (j + 1) + 1 := by
        unfold tri
        cases j with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have h1 : (r + 2) * (r + 3) = (r + 1) * r + 2 * (2 * r + 3) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          omega
      have he2 : (tri (j + 1) + 1) + (j + 1) = tri (j + 2) := by
        rw [tri_succ (j + 1)]; omega
      rw [← mul_assoc, ← pow_add, he1, mul_sub, mul_one, ← pow_add, he2]
    rw [hsum1, hsum2]
    ring
  have hzero : coeff n (-y ^ tri (n + 2)) = 0 := by
    rw [map_neg, coeff_y_pow, if_neg (by have := le_tri (n + 2); omega), neg_zero]
  have hsub0 : coeff n ((1 + (1 - y) * ∑ m ∈ Finset.range (n + 2), y ^ tri m) -
      ((1 + 1) - y ^ 2 * ∑ j ∈ Finset.range (n + 1),
        y ^ (j * 2 + j * (j - 1) / 2) * (1 - y ^ (j + 1)))) = 0 := by
    rw [hpoly, hzero]
  rw [map_sub] at hsub0
  linarith

private lemma H_rec (k : ℕ) : H k = (1 + y ^ k) * H (k + 1) - y ^ (k + 2) * H (k + 2) := by
  cases k with
  | zero => exact H_zero_rec
  | succ m => exact Hpos_rec (Nat.succ_pos m)

private lemma constantCoeff_H_pos (k : ℕ) : constantCoeff (H (k + 1)) = 1 :=
  constantCoeff_Hpos (Nat.succ_pos k)

private lemma constantCoeff_q_pos (k d : ℕ) : constantCoeff (q (k + 1) d) = 1 := by
  induction d generalizing k with
  | zero => simp [q]
  | succ m _ =>
    simp [q, zero_pow (Nat.succ_ne_zero _)]

private lemma eqMod_q_H : ∀ (d k : ℕ), EqMod (k + d) (q k d) (H k * (H (k + 1))⁻¹) := by
  intro d
  induction d with
  | zero =>
    intro k
    cases k with
    | zero => intro n hn; omega
    | succ m =>
      simp only [q, add_zero]
      have hH : EqMod (m + 1) (H (m + 1)) (H (m + 2)) := eqMod_Hpos_succ (Nat.succ_pos m)
      have h1 := eqMod_mul_right (H (m + 2))⁻¹ hH
      rw [PowerSeries.mul_inv_cancel (H (m + 2)) (by rw [constantCoeff_H_pos]; norm_num)] at h1
      exact eqMod_symm h1
  | succ m ih =>
    intro k
    have hrec : H k * (H (k + 1))⁻¹ =
        1 + y ^ k - y ^ (k + 2) * (H (k + 1) * (H (k + 2))⁻¹)⁻¹ := by
      have hH1 : constantCoeff (H (k + 1)) ≠ 0 := by rw [constantCoeff_H_pos]; norm_num
      have hH2 : constantCoeff (H (k + 2)) ≠ 0 := by rw [constantCoeff_H_pos]; norm_num
      have hinv : (H (k + 1) * (H (k + 2))⁻¹)⁻¹ = H (k + 2) * (H (k + 1))⁻¹ := by
        rw [PowerSeries.mul_inv_rev]
        have hinv2 : ((H (k + 2))⁻¹)⁻¹ = H (k + 2) := by
          rw [PowerSeries.inv_eq_iff_mul_eq_one (by rw [constantCoeff_inv, constantCoeff_H_pos]; norm_num),
              PowerSeries.mul_inv_cancel _ hH2]
        rw [hinv2]
      rw [hinv, H_rec k, sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hH1, mul_one, mul_assoc]
    rw [hrec]
    change EqMod (k + (m + 1)) (1 + y ^ k - y ^ (k + 2) * (q (k + 1) m)⁻¹)
      (1 + y ^ k - y ^ (k + 2) * (H (k + 1) * (H (k + 2))⁻¹)⁻¹)
    apply eqMod_sub (eqMod_refl _ _)
    have hih : EqMod (k + 1 + m) (q (k + 1) m) (H (k + 1) * (H (k + 2))⁻¹) := ih (k + 1)
    have hq_nz : constantCoeff (q (k + 1) m) ≠ 0 := by rw [constantCoeff_q_pos]; norm_num
    have hH_nz : constantCoeff (H (k + 1) * (H (k + 2))⁻¹) ≠ 0 := by
      rw [map_mul, constantCoeff_inv, constantCoeff_H_pos, constantCoeff_H_pos]
      norm_num
    have hinv_mod : EqMod (k + 1 + m) (q (k + 1) m)⁻¹ (H (k + 1) * (H (k + 2))⁻¹)⁻¹ :=
      eqMod_inv hq_nz hH_nz hih
    have hshift := eqMod_y_pow_mul_shift (k := k + 2) hinv_mod
    exact eqMod_of_le (by omega) hshift

private lemma eqMod_q0_sub_one (n : ℕ) :
    EqMod (n + 1) (q 0 (n + 1) - 1) ((1 + X) * psi) := by
  have h := eqMod_q_H (n + 1) 0
  have hH1 : H 1 = 1 := Hpos_one
  have hinv1 : (1 : ℚ⟦X⟧)⁻¹ = 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), one_mul]
  rw [zero_add, hH1, hinv1, mul_one] at h
  have hsub := eqMod_sub h (eqMod_refl (n + 1) 1)
  have hH0 : H 0 - 1 = (1 + X) * psi := by
    simp only [H, y, sub_neg_eq_add, add_sub_cancel_left]
  rw [hH0] at hsub
  exact hsub

/-! ## Section 3: Finite-polynomial proof of Gauss's triangular number identity -/

private noncomputable def Qpoly (N : ℕ) : Polynomial (ℚ⟦X⟧) :=
  ∏ j ∈ Finset.range N,
    (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) *
      (Polynomial.C (y ^ j) + Polynomial.X)

private noncomputable def scaleZ : Polynomial (ℚ⟦X⟧) →+* Polynomial (ℚ⟦X⟧) :=
  (Polynomial.aeval (Polynomial.C y * Polynomial.X : Polynomial (ℚ⟦X⟧))).toRingHom

private lemma scaleZ_C (a : ℚ⟦X⟧) : scaleZ (Polynomial.C a) = Polynomial.C a := by
  simp [scaleZ]

private lemma scaleZ_X : scaleZ Polynomial.X = Polynomial.C y * Polynomial.X := by
  simp [scaleZ]

private lemma coeff_scaleZ (P : Polynomial (ℚ⟦X⟧)) (m : ℕ) :
    (scaleZ P).coeff m = y ^ m * P.coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleZ_C, scaleZ_X,
        mul_pow, ← map_pow, ← mul_assoc, ← map_mul, mul_comm a (y ^ n),
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · rw [mul_zero]

private lemma Qpoly_func_eq {N : ℕ} (hN : 1 ≤ N) :
    (Polynomial.C (y ^ N) + Polynomial.C y * Polynomial.X) * scaleZ (Qpoly N) =
      Polynomial.C (y ^ N) * (1 + Polynomial.C (y ^ (N + 1)) * Polynomial.X) * Qpoly N := by
  unfold Qpoly
  rw [map_prod]
  have hfactor : ∀ j ∈ Finset.range N,
      scaleZ ((1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) *
        (Polynomial.C (y ^ j) + Polynomial.X)) =
      (1 + Polynomial.C (y ^ (j + 2)) * Polynomial.X) *
        (Polynomial.C (y ^ j) + Polynomial.C y * Polynomial.X) := by
    intro j _
    rw [map_mul, map_add, map_add, map_one, map_mul, scaleZ_C, scaleZ_C, scaleZ_X,
        ← mul_assoc, ← map_mul, ← pow_succ]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  -- Reindex first product: `j ∈ range N` of `(1 + C (y^(j+2)) * X)` vs `(1 + C (y^(j+1)) * X)`
  have hP1 : (1 + Polynomial.C y * Polynomial.X) *
      ∏ j ∈ Finset.range N, (1 + Polynomial.C (y ^ (j + 2)) * Polynomial.X) =
      (1 + Polynomial.C (y ^ (N + 1)) * Polynomial.X) *
      ∏ j ∈ Finset.range N, (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) := by
    have hsplit1 : ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) =
        (1 + Polynomial.C y * Polynomial.X) *
        ∏ j ∈ Finset.range N, (1 + Polynomial.C (y ^ (j + 2)) * Polynomial.X) := by
      rw [Finset.prod_range_succ']
      simp only [zero_add, pow_one, add_assoc]
      rw [mul_comm]
    have hsplit2 : ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) =
        (1 + Polynomial.C (y ^ (N + 1)) * Polynomial.X) *
        ∏ j ∈ Finset.range N, (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) := by
      rw [Finset.prod_range_succ, mul_comm]
    rw [← hsplit1, hsplit2]
  -- Split `j = 0` from second product and pull out `C y` from `j ≥ 1` and `(C (y^N) + C y * X)`
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hP2 : (Polynomial.C (y ^ (M + 1)) + Polynomial.C y * Polynomial.X) *
      ∏ j ∈ Finset.range (M + 1), (Polynomial.C (y ^ j) + Polynomial.C y * Polynomial.X) =
      Polynomial.C (y ^ (M + 1)) * (1 + Polynomial.C y * Polynomial.X) *
      ∏ j ∈ Finset.range (M + 1), (Polynomial.C (y ^ j) + Polynomial.X) := by
    rw [Finset.prod_range_succ' _ M]
    simp only [pow_zero, map_one]
    have hpull : ∀ j ∈ Finset.range M,
        Polynomial.C (y ^ (j + 1)) + Polynomial.C y * Polynomial.X =
        Polynomial.C y * (Polynomial.C (y ^ j) + Polynomial.X) := by
      intro j _
      rw [pow_succ', map_mul, mul_add]
    rw [Finset.prod_congr rfl hpull, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_pow]
    have hlast : Polynomial.C (y ^ (M + 1)) + Polynomial.C y * Polynomial.X =
        Polynomial.C y * (Polynomial.C (y ^ M) + Polynomial.X) := by
      rw [pow_succ', map_mul, mul_add]
    rw [hlast, Finset.prod_range_succ]
    have hpow : Polynomial.C y * Polynomial.C (y ^ M) = Polynomial.C (y ^ (M + 1)) := by
      rw [← map_mul, ← pow_succ']
    calc Polynomial.C y * (Polynomial.C (y ^ M) + Polynomial.X) *
          (Polynomial.C (y ^ M) * (∏ x ∈ Finset.range M, (Polynomial.C (y ^ x) + Polynomial.X)) *
            (1 + Polynomial.C y * Polynomial.X))
        = (Polynomial.C y * Polynomial.C (y ^ M)) * (1 + Polynomial.C y * Polynomial.X) *
            ((∏ x ∈ Finset.range M, (Polynomial.C (y ^ x) + Polynomial.X)) *
              (Polynomial.C (y ^ M) + Polynomial.X)) := by ring
      _ = Polynomial.C (y ^ (M + 1)) * (1 + Polynomial.C y * Polynomial.X) *
            ((∏ x ∈ Finset.range M, (Polynomial.C (y ^ x) + Polynomial.X)) *
              (Polynomial.C (y ^ M) + Polynomial.X)) := by rw [hpow]
  calc (Polynomial.C (y ^ (M + 1)) + Polynomial.C y * Polynomial.X) *
        ((∏ j ∈ Finset.range (M + 1), (1 + Polynomial.C (y ^ (j + 2)) * Polynomial.X)) *
          ∏ j ∈ Finset.range (M + 1), (Polynomial.C (y ^ j) + Polynomial.C y * Polynomial.X))
      = ((Polynomial.C (y ^ (M + 1)) + Polynomial.C y * Polynomial.X) *
          ∏ j ∈ Finset.range (M + 1), (Polynomial.C (y ^ j) + Polynomial.C y * Polynomial.X)) *
          ∏ j ∈ Finset.range (M + 1), (1 + Polynomial.C (y ^ (j + 2)) * Polynomial.X) := by ring
    _ = Polynomial.C (y ^ (M + 1)) *
          ((1 + Polynomial.C y * Polynomial.X) *
            ∏ j ∈ Finset.range (M + 1), (1 + Polynomial.C (y ^ (j + 2)) * Polynomial.X)) *
          ∏ j ∈ Finset.range (M + 1), (Polynomial.C (y ^ j) + Polynomial.X) := by rw [hP2]; ring
    _ = Polynomial.C (y ^ (M + 1)) *
          ((1 + Polynomial.C (y ^ (M + 1 + 1)) * Polynomial.X) *
            ∏ j ∈ Finset.range (M + 1), (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X)) *
          ∏ j ∈ Finset.range (M + 1), (Polynomial.C (y ^ j) + Polynomial.X) := by rw [hP1]
    _ = Polynomial.C (y ^ (M + 1)) * (1 + Polynomial.C (y ^ (M + 1 + 1)) * Polynomial.X) *
          ((∏ j ∈ Finset.range (M + 1), (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X)) *
            ∏ j ∈ Finset.range (M + 1), (Polynomial.C (y ^ j) + Polynomial.X)) := by ring

private lemma Qpoly_coeff_rec {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ 2 * N) :
    y ^ N * (1 - y ^ (m + 1)) * (Qpoly N).coeff (m + 1) =
      y ^ (m + 1) * (1 - y ^ (2 * N - m)) * (Qpoly N).coeff m := by
  have h := congrArg (fun P : Polynomial (ℚ⟦X⟧) => P.coeff (m + 1)) (Qpoly_func_eq hN)
  have hlhs : ((Polynomial.C (y ^ N) + Polynomial.C y * Polynomial.X) * scaleZ (Qpoly N)).coeff (m + 1) =
      y ^ N * (y ^ (m + 1) * (Qpoly N).coeff (m + 1)) +
      y * (y ^ m * (Qpoly N).coeff m) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_scaleZ,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_scaleZ]
  have hrhs : (Polynomial.C (y ^ N) * (1 + Polynomial.C (y ^ (N + 1)) * Polynomial.X) * Qpoly N).coeff (m + 1) =
      y ^ N * (Qpoly N).coeff (m + 1) + y ^ (2 * N + 1) * (Qpoly N).coeff m := by
    have h1 : Polynomial.C (y ^ N) * (1 + Polynomial.C (y ^ (N + 1)) * Polynomial.X) * Qpoly N =
        Polynomial.C (y ^ N) * Qpoly N + Polynomial.C (y ^ (2 * N + 1)) * (Polynomial.X * Qpoly N) := by
      have hp : Polynomial.C (y ^ N) * Polynomial.C (y ^ (N + 1)) = Polynomial.C (y ^ (2 * N + 1)) := by
        rw [← map_mul, ← pow_add, show N + (N + 1) = 2 * N + 1 by omega]
      calc Polynomial.C (y ^ N) * (1 + Polynomial.C (y ^ (N + 1)) * Polynomial.X) * Qpoly N
          = Polynomial.C (y ^ N) * Qpoly N +
              (Polynomial.C (y ^ N) * Polynomial.C (y ^ (N + 1))) * (Polynomial.X * Qpoly N) := by ring
        _ = Polynomial.C (y ^ N) * Qpoly N +
              Polynomial.C (y ^ (2 * N + 1)) * (Polynomial.X * Qpoly N) := by rw [hp]
    rw [h1, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rw [hlhs, hrhs] at h
  have hp1 : y * y ^ m = y ^ (m + 1) := by rw [pow_succ']
  have hp2 : y ^ (2 * N + 1) = y ^ (m + 1) * y ^ (2 * N - m) := by
    rw [← pow_add, show (m + 1) + (2 * N - m) = 2 * N + 1 by omega]
  calc y ^ N * (1 - y ^ (m + 1)) * (Qpoly N).coeff (m + 1)
      = y ^ N * (Qpoly N).coeff (m + 1) - y ^ N * (y ^ (m + 1) * (Qpoly N).coeff (m + 1)) := by ring
    _ = y * (y ^ m * (Qpoly N).coeff m) - y ^ (2 * N + 1) * (Qpoly N).coeff m := by
          have := h
          calc y ^ N * (Qpoly N).coeff (m + 1) - y ^ N * (y ^ (m + 1) * (Qpoly N).coeff (m + 1))
              = (y ^ N * (Qpoly N).coeff (m + 1) + y ^ (2 * N + 1) * (Qpoly N).coeff m) -
                  y ^ N * (y ^ (m + 1) * (Qpoly N).coeff (m + 1)) -
                  y ^ (2 * N + 1) * (Qpoly N).coeff m := by ring
            _ = (y ^ N * (y ^ (m + 1) * (Qpoly N).coeff (m + 1)) + y * (y ^ m * (Qpoly N).coeff m)) -
                  y ^ N * (y ^ (m + 1) * (Qpoly N).coeff (m + 1)) -
                  y ^ (2 * N + 1) * (Qpoly N).coeff m := by rw [← this]
            _ = y * (y ^ m * (Qpoly N).coeff m) - y ^ (2 * N + 1) * (Qpoly N).coeff m := by ring
    _ = (y * y ^ m) * (Qpoly N).coeff m - (y ^ (m + 1) * y ^ (2 * N - m)) * (Qpoly N).coeff m := by
          rw [← mul_assoc, hp2]
    _ = y ^ (m + 1) * (1 - y ^ (2 * N - m)) * (Qpoly N).coeff m := by rw [hp1]; ring

private noncomputable def qfac (t : ℕ) : ℚ⟦X⟧ :=
  ∏ i ∈ Finset.range t, (1 - y ^ (i + 1))

private lemma constantCoeff_qfac (t : ℕ) : constantCoeff (qfac t) = 1 := by
  unfold qfac
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  simp [y, zero_pow (Nat.succ_ne_zero i)]

private lemma qfac_succ (t : ℕ) : qfac (t + 1) = qfac t * (1 - y ^ (t + 1)) :=
  Finset.prod_range_succ _ t

private def triExp (N m : ℕ) : ℕ :=
  if N ≤ m then (m - N) * (m - N + 1) / 2 else (N - m) * (N - m - 1) / 2

private lemma triExp_step (N m : ℕ) : triExp N m + (m + 1) = triExp N (m + 1) + N := by
  unfold triExp
  by_cases h1 : N ≤ m
  · have h2 : N ≤ m + 1 := by omega
    rw [if_pos h1, if_pos h2]
    have hsub : m + 1 - N = (m - N) + 1 := by omega
    rw [hsub]
    have htri := tri_succ (m - N)
    unfold tri at htri
    omega
  · by_cases h2 : N ≤ m + 1
    · have hm : m + 1 = N := by omega
      rw [if_neg h1, if_pos h2]
      have hsub1 : N - m = 1 := by omega
      have hsub2 : m + 1 - N = 0 := by omega
      rw [hsub1, hsub2]
      omega
    · rw [if_neg h1, if_neg h2]
      set r := N - (m + 1) - 1
      have hrm : N - m = r + 2 := by omega
      have hrm1 : N - m - 1 = r + 1 := by omega
      have hrm' : N - (m + 1) = r + 1 := by omega
      have htri : (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
        simpa [tri] using tri_succ r
      have hA : (N - m) * (N - m - 1) = (r + 1) * (r + 2) := by rw [hrm1, hrm]; ring
      have hB : (N - (m + 1)) * (N - (m + 1) - 1) = r * (r + 1) := by
        have hr0 : N - (m + 1) - 1 = r := rfl
        rw [hr0, hrm']; ring
      rw [hA, hB]
      omega

private lemma Qpoly_coeff_zero (N : ℕ) : (Qpoly N).coeff 0 = y ^ (N * (N - 1) / 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Qpoly, Polynomial.eval_prod]
  have hterm : ∀ j ∈ Finset.range N,
      Polynomial.eval 0 ((1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) *
        (Polynomial.C (y ^ j) + Polynomial.X)) = y ^ j := by
    intro j _
    simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
  congr 1
  clear hterm
  have hsum : 2 * ∑ j ∈ Finset.range N, j = N * (N - 1) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ r => simp; ring
  omega

private lemma y_ne_zero : (y : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  simp [y] at h1

private lemma Qpoly_coeff_closed {N : ℕ} (hN : 1 ≤ N) :
    ∀ m ≤ 2 * N, (Qpoly N).coeff m * qfac m * qfac (2 * N - m) =
      y ^ (triExp N m) * qfac (2 * N) := by
  intro m hm
  induction m with
  | zero =>
    have h0 : triExp N 0 = N * (N - 1) / 2 := by
      unfold triExp; rw [if_neg (by omega)]; simp
    simp [Qpoly_coeff_zero, qfac, h0]
  | succ k ih =>
    have hk : k ≤ 2 * N := by omega
    have hrec := Qpoly_coeff_rec hN hk
    have hih := ih hk
    have hqN_ne : y ^ N ≠ 0 := pow_ne_zero N y_ne_zero
    apply mul_left_cancel₀ hqN_ne
    have hsub : 2 * N - k = (2 * N - (k + 1)) + 1 := by omega
    have hqfac_sub : qfac (2 * N - k) = qfac (2 * N - (k + 1)) * (1 - y ^ (2 * N - k)) := by
      conv_lhs => rw [hsub, qfac_succ, ← hsub]
    have hexp : y ^ (k + 1) * y ^ triExp N k = y ^ N * y ^ triExp N (k + 1) := by
      rw [← pow_add, ← pow_add, add_comm (k + 1), triExp_step N k, add_comm]
    calc y ^ N * ((Qpoly N).coeff (k + 1) * qfac (k + 1) * qfac (2 * N - (k + 1)))
        = (y ^ N * (1 - y ^ (k + 1)) * (Qpoly N).coeff (k + 1)) * qfac k *
            qfac (2 * N - (k + 1)) := by rw [qfac_succ]; ring
      _ = (y ^ (k + 1) * (1 - y ^ (2 * N - k)) * (Qpoly N).coeff k) * qfac k *
            qfac (2 * N - (k + 1)) := by rw [hrec]
      _ = y ^ (k + 1) * ((Qpoly N).coeff k * qfac k *
            (qfac (2 * N - (k + 1)) * (1 - y ^ (2 * N - k)))) := by ring
      _ = y ^ (k + 1) * ((Qpoly N).coeff k * qfac k * qfac (2 * N - k)) := by rw [← hqfac_sub]
      _ = y ^ (k + 1) * (y ^ triExp N k * qfac (2 * N)) := by rw [hih]
      _ = (y ^ (k + 1) * y ^ triExp N k) * qfac (2 * N) := by ring
      _ = (y ^ N * y ^ triExp N (k + 1)) * qfac (2 * N) := by rw [hexp]
      _ = y ^ N * (y ^ triExp N (k + 1) * qfac (2 * N)) := by ring

private lemma Qpoly_natDegree_le (N : ℕ) : (Qpoly N).natDegree ≤ 2 * N := by
  unfold Qpoly
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ j ∈ Finset.range N,
        ((1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) *
          (Polynomial.C (y ^ j) + Polynomial.X)).natDegree
      ≤ ∑ _j ∈ Finset.range N, 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h1 : (1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          have ha : (1 : Polynomial (ℚ⟦X⟧)).natDegree ≤ 1 := by simp
          have hb : (Polynomial.C (y ^ (j + 1)) * Polynomial.X).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_mul_le) ?_; simp
          exact max_le ha hb
        have h2 : (Polynomial.C (y ^ j) + Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          exact max_le (by simp) (by simp)
        exact le_trans Polynomial.natDegree_mul_le (by omega)
    _ = 2 * N := by simp [mul_comm]

private lemma qfac_split {a b : ℕ} (hab : a ≤ b) :
    qfac b = qfac a * ∏ i ∈ Finset.Ico a b, (1 - y ^ (i + 1)) := by
  unfold qfac
  have hu : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hu, Finset.prod_union hd]

private lemma eqMod_Qpoly_coeff {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ 2 * N) :
    EqMod N (qfac N ^ 2 * (Qpoly N).coeff m) (qfac (2 * N) * y ^ (triExp N m)) := by
  set d : ℕ := if N ≤ m then m - N else N - m
  have hd_le : d ≤ N := by dsimp only [d]; split_ifs <;> omega
  have hprod_pair : qfac m * qfac (2 * N - m) = qfac (N - d) * qfac (N + d) := by
    dsimp only [d]
    split_ifs with h
    · rw [mul_comm]
      congr 1 <;> congr 1 <;> omega
    · congr 1 <;> congr 1 <;> omega
  have hclosed := Qpoly_coeff_closed hN m hm
  rw [mul_assoc, hprod_pair] at hclosed
  have hqN : qfac N = qfac (N - d) * ∏ i ∈ Finset.Ico (N - d) N, (1 - y ^ (i + 1)) :=
    qfac_split (by omega)
  have hqNd : qfac (N + d) = qfac N * ∏ i ∈ Finset.Ico N (N + d), (1 - y ^ (i + 1)) :=
    qfac_split (by omega)
  have hkey : (qfac (N - d) * qfac N) *
        ((qfac N ^ 2 * (Qpoly N).coeff m) * ∏ i ∈ Finset.Ico N (N + d), (1 - y ^ (i + 1))) =
      (qfac (N - d) * qfac N) *
        (qfac (2 * N) * (y ^ triExp N m * ∏ i ∈ Finset.Ico (N - d) N, (1 - y ^ (i + 1)))) := by
    calc (qfac (N - d) * qfac N) *
          ((qfac N ^ 2 * (Qpoly N).coeff m) * ∏ i ∈ Finset.Ico N (N + d), (1 - y ^ (i + 1)))
        = qfac N ^ 2 * ((Qpoly N).coeff m *
            (qfac (N - d) * (qfac N * ∏ i ∈ Finset.Ico N (N + d), (1 - y ^ (i + 1))))) := by ring
      _ = qfac N ^ 2 * ((Qpoly N).coeff m * (qfac (N - d) * qfac (N + d))) := by rw [← hqNd]
      _ = qfac N ^ 2 * (y ^ triExp N m * qfac (2 * N)) := by rw [hclosed]
      _ = (qfac N * (qfac (N - d) * ∏ i ∈ Finset.Ico (N - d) N, (1 - y ^ (i + 1)))) *
            (y ^ triExp N m * qfac (2 * N)) := by rw [sq]; nth_rewrite 2 [hqN]; rfl
      _ = (qfac (N - d) * qfac N) *
            (qfac (2 * N) * (y ^ triExp N m * ∏ i ∈ Finset.Ico (N - d) N, (1 - y ^ (i + 1)))) := by ring
  have hnz : constantCoeff (qfac (N - d) * qfac N) ≠ 0 := by
    rw [map_mul, constantCoeff_qfac, constantCoeff_qfac]; norm_num
  have hmod_raw : EqMod N
      ((qfac N ^ 2 * (Qpoly N).coeff m) * ∏ i ∈ Finset.Ico N (N + d), (1 - y ^ (i + 1)))
      (qfac (2 * N) * (y ^ triExp N m * ∏ i ∈ Finset.Ico (N - d) N, (1 - y ^ (i + 1)))) :=
    eqMod_cancel_left hnz (by rw [hkey]; exact eqMod_refl N _)
  have hL_prod : EqMod N (∏ i ∈ Finset.Ico N (N + d), (1 - y ^ (i + 1))) 1 := by
    have h := eqMod_y_pow_mul_prod_one_sub (N := N) (k := 0) (Finset.Ico N (N + d)) (fun i => i + 1)
      (fun i hi => by have := (Finset.mem_Ico.mp hi).1; omega)
    simpa using h
  have hL : EqMod N (qfac N ^ 2 * (Qpoly N).coeff m)
      ((qfac N ^ 2 * (Qpoly N).coeff m) * ∏ i ∈ Finset.Ico N (N + d), (1 - y ^ (i + 1))) := by
    have h := eqMod_mul_left (qfac N ^ 2 * (Qpoly N).coeff m) (eqMod_symm hL_prod)
    simpa using h
  have htri_bound : ∀ i ∈ Finset.Ico (N - d) N, N ≤ triExp N m + (i + 1) := by
    intro i hi
    have hi_ge : N - d ≤ i := (Finset.mem_Ico.mp hi).1
    have htri_ge : d ≤ triExp N m + 1 := by
      dsimp only [d, triExp]
      split_ifs with h
      · have h1 : m - N ≤ (m - N) * (m - N + 1) / 2 := le_tri (m - N)
        omega
      · cases hdm : N - m with
        | zero => omega
        | succ r =>
          have h1 : r ≤ r * (r + 1) / 2 := le_tri r
          have h2 : (r + 1) * (r + 1 - 1) = r * (r + 1) := by simp [mul_comm]
          rw [h2]
          omega
    omega
  have hR_prod : EqMod N (y ^ triExp N m * ∏ i ∈ Finset.Ico (N - d) N, (1 - y ^ (i + 1)))
      (y ^ triExp N m) :=
    eqMod_y_pow_mul_prod_one_sub (Finset.Ico (N - d) N) (fun i => i + 1) htri_bound
  have hR : EqMod N
      (qfac (2 * N) * (y ^ triExp N m * ∏ i ∈ Finset.Ico (N - d) N, (1 - y ^ (i + 1))))
      (qfac (2 * N) * y ^ triExp N m) :=
    eqMod_mul_left (qfac (2 * N)) hR_prod
  exact eqMod_trans hL (eqMod_trans hmod_raw hR)

private lemma qfac_two_mul (N : ℕ) :
    qfac (2 * N) =
      (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) *
      (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1))) := by
  unfold qfac
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

private lemma gauss_eqMod {N : ℕ} (hN : 1 ≤ N) :
    EqMod N (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2)))
      ((∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1))) * psi) := by
  have heval_sum : (Qpoly N).eval 1 = ∑ m ∈ Finset.range (2 * N + 1), (Qpoly N).coeff m := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Qpoly_natDegree_le N) (Nat.lt_succ_self _))]
    simp
  have hsum_mod : EqMod N (qfac N ^ 2 * (Qpoly N).eval 1)
      (qfac (2 * N) * ∑ m ∈ Finset.range (2 * N + 1), y ^ triExp N m) := by
    rw [heval_sum, Finset.mul_sum, Finset.mul_sum]
    apply eqMod_finset_sum
    intro m hm
    exact eqMod_Qpoly_coeff hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  -- Evaluate `(1 + y^N) * (Qpoly N).eval 1`
  have heval_prod : (1 + y ^ N) * (Qpoly N).eval 1 =
      2 * (∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) ^ 2 := by
    rw [Qpoly, Polynomial.eval_prod]
    have hterm : ∀ j ∈ Finset.range N,
        Polynomial.eval 1 ((1 + Polynomial.C (y ^ (j + 1)) * Polynomial.X) *
          (Polynomial.C (y ^ j) + Polynomial.X)) =
        (1 + y ^ (j + 1)) * (1 + y ^ j) := by
      intro j _
      simp [add_comm]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    have hshift : (1 + y ^ N) * ∏ j ∈ Finset.range N, (1 + y ^ j) =
        2 * ∏ j ∈ Finset.range N, (1 + y ^ (j + 1)) := by
      have h1 : ∏ j ∈ Finset.range (N + 1), (1 + y ^ j) =
          (1 + y ^ N) * ∏ j ∈ Finset.range N, (1 + y ^ j) := by
        rw [Finset.prod_range_succ, mul_comm]
      have h2 : ∏ j ∈ Finset.range (N + 1), (1 + y ^ j) =
          2 * ∏ j ∈ Finset.range N, (1 + y ^ (j + 1)) := by
        rw [Finset.prod_range_succ']
        simp only [pow_zero, mul_comm]
        ring
      rw [← h1, h2]
    calc (1 + y ^ N) * ((∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) *
            ∏ j ∈ Finset.range N, (1 + y ^ j))
        = (∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) *
            ((1 + y ^ N) * ∏ j ∈ Finset.range N, (1 + y ^ j)) := by ring
      _ = (∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) *
            (2 * ∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) := by rw [hshift]
      _ = 2 * (∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) ^ 2 := by ring
  -- Identify `qfac N * ∏ (1 + y^(j+1)) = ∏ (1 - y^(2*j+2))`
  have hprod_even : qfac N * ∏ j ∈ Finset.range N, (1 + y ^ (j + 1)) =
      ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2)) := by
    unfold qfac
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have h2 : 2 * j + 2 = (j + 1) + (j + 1) := by omega
    rw [h2, pow_add]
    ring
  -- Identify `qfac (2 * N) = (∏ even) * (∏ odd)`
  have hqfac_2N : qfac (2 * N) =
      (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) *
      (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1))) := qfac_two_mul N
  -- Reduce LHS: `(1 + y^N) * qfac N ^ 2 * (Qpoly N).eval 1`
  have hlhs_eq : (1 + y ^ N) * (qfac N ^ 2 * (Qpoly N).eval 1) =
      2 * (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) ^ 2 := by
    calc (1 + y ^ N) * (qfac N ^ 2 * (Qpoly N).eval 1)
        = qfac N ^ 2 * ((1 + y ^ N) * (Qpoly N).eval 1) := by ring
      _ = qfac N ^ 2 * (2 * (∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) ^ 2) := by rw [heval_prod]
      _ = 2 * (qfac N * ∏ j ∈ Finset.range N, (1 + y ^ (j + 1))) ^ 2 := by ring
      _ = 2 * (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) ^ 2 := by rw [hprod_even]
  have h1yN : EqMod N (1 + y ^ N) 1 := by
    intro n hn
    rw [map_add, coeff_y_pow, if_neg (by omega), add_zero]
  have hlhs_mod : EqMod N (2 * (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) ^ 2)
      (qfac N ^ 2 * (Qpoly N).eval 1) := by
    rw [← hlhs_eq]
    simpa using eqMod_mul_right (qfac N ^ 2 * (Qpoly N).eval 1) h1yN
  -- Reduce RHS sum `∑ m ∈ range (2*N+1), y ^ triExp N m ≡ 2 * psi (mod X^N)`
  have hrhs_sum : EqMod N (∑ m ∈ Finset.range (2 * N + 1), y ^ triExp N m) (2 * psi) := by
    rw [Finset.sum_range_succ]
    have hlast : EqMod N (y ^ triExp N (2 * N)) 0 := by
      have hge : N ≤ triExp N (2 * N) := by
        unfold triExp
        rw [if_pos (by omega), show 2 * N - N = N by omega]
        exact le_tri N
      simpa using eqMod_y_pow_mul_zero (N := N) (k := triExp N (2 * N)) 1 hge
    have hsplit : Finset.range (2 * N) = Finset.range N ∪ Finset.Ico N (2 * N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N (2 * N)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hpart1 : ∑ m ∈ Finset.range N, y ^ triExp N m = ∑ r ∈ Finset.range N, y ^ tri r := by
      apply Finset.sum_bij (fun m _ => N - 1 - m)
      · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨N - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_range] at hm
        unfold triExp tri
        rw [if_neg (by omega)]
        congr 1
        have hmul : (N - m) * (N - m - 1) = (N - 1 - m) * (N - 1 - m + 1) := by
          have h1 : N - m = (N - 1 - m) + 1 := by omega
          have h2 : N - m - 1 = N - 1 - m := by omega
          rw [h2, h1]; ring
        rw [hmul]
    have hpart2 : ∑ m ∈ Finset.Ico N (2 * N), y ^ triExp N m = ∑ r ∈ Finset.range N, y ^ tri r := by
      apply Finset.sum_bij (fun m _ => m - N)
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨N + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        unfold triExp tri
        rw [if_pos hm.1]
    have h2N : ∑ m ∈ Finset.range (2 * N), y ^ triExp N m = 2 * ∑ r ∈ Finset.range N, y ^ tri r := by
      rw [hsplit, Finset.sum_union hdisj, hpart1, hpart2, two_mul]
    rw [h2N]
    have hpsi : EqMod N (2 * ∑ r ∈ Finset.range N, y ^ tri r) (2 * psi) :=
      eqMod_mul_left 2 (eqMod_symm (eqMod_psi_sum N))
    simpa using eqMod_add hpsi hlast
  -- Combine LHS and RHS and cancel `2 * ∏ (1 - y^(2*j+2))`
  have hcomb : EqMod N (2 * (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) ^ 2)
      (qfac (2 * N) * (2 * psi)) :=
    eqMod_trans hlhs_mod (eqMod_trans hsum_mod (eqMod_mul_left (qfac (2 * N)) hrhs_sum))
  rw [hqfac_2N] at hcomb
  have hrew : EqMod N
      ((2 * ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) *
        ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2)))
      ((2 * ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) *
        ((∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1))) * psi)) := by
    have hL : (2 * ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) *
        ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2)) =
        2 * (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) ^ 2 := by ring
    have hR : (2 * ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) *
        ((∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1))) * psi) =
        (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) *
          (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1))) * (2 * psi) := by ring
    rw [hL, hR]
    exact hcomb
  have hnz : constantCoeff (2 * ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) ≠ 0 := by
    rw [map_mul, map_prod]
    have hp1 : ∏ j ∈ Finset.range N, constantCoeff (1 - y ^ (2 * j + 2)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      simp [y, zero_pow (by omega : 2 * j + 2 ≠ 0)]
    rw [hp1, mul_one, show (2 : ℚ⟦X⟧) = C (2 : ℚ) by rfl, constantCoeff_C]
    norm_num
  exact eqMod_cancel_left hnz hrew

/-! ## Section 4: Generating function `W k` for `ways k` and conclusion -/

private noncomputable def invOneSubXpow (d : ℕ) : ℚ⟦X⟧ :=
  mk fun r => if d ∣ r then 1 else 0

private lemma one_sub_X_pow_mul_inv {d : ℕ} (hd : 1 ≤ d) :
    (1 - X ^ d : ℚ⟦X⟧) * invOneSubXpow d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', invOneSubXpow, coeff_mk, coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_pos (dvd_zero d), if_neg (by omega), sub_zero, if_pos rfl]
  · rw [if_neg hn0]
    by_cases hdn : d ≤ n
    · rw [if_pos hdn, coeff_mk]
      have hiff : d ∣ n ↔ d ∣ n - d := by
        constructor
        · rintro ⟨m, hm⟩
          refine ⟨m - 1, ?_⟩
          have hm1 : 1 ≤ m := by
            by_contra h
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm; omega
          have : d * (m - 1) + d = d * m := by
            rw [← mul_add_one, Nat.sub_add_cancel hm1]
          omega
        · rintro ⟨m, hm⟩
          exact ⟨m + 1, by rw [mul_add, mul_one]; omega⟩
      by_cases hdiv : d ∣ n
      · rw [if_pos hdiv, if_pos (hiff.mp hdiv), sub_self]
      · rw [if_neg hdiv, if_neg (mt hiff.mpr hdiv), sub_self]
    · rw [if_neg hdn, sub_zero]
      have hndiv : ¬ d ∣ n := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      rw [if_neg hndiv]

private lemma coeff_mul_invOneSubXpow (f : ℚ⟦X⟧) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    coeff n (f * invOneSubXpow d) =
      ∑ m ∈ Finset.range (n / d + 1), coeff (n - m * d) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ j ∈ Finset.range (n + 1), coeff j f * coeff (n - j) (invOneSubXpow d) =
      ∑ r ∈ Finset.range (n + 1), coeff (n - r) f * coeff r (invOneSubXpow d) := by
    apply Finset.sum_bij (fun j _ => n - j)
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨n - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj
      have : n - (n - j) = j := by omega
      rw [this]
  rw [h1]
  have hfilt : ∑ r ∈ Finset.range (n + 1), coeff (n - r) f * coeff r (invOneSubXpow d) =
      ∑ r ∈ (Finset.range (n + 1)).filter (d ∣ ·), coeff (n - r) f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    unfold invOneSubXpow
    rw [coeff_mk]
    split_ifs <;> simp
  rw [hfilt]
  symm
  apply Finset.sum_bij (fun m _ => m * d)
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    have hle : m * d ≤ n := by
      have : m ≤ n / d := by omega
      calc m * d ≤ (n / d) * d := Nat.mul_le_mul_right d this
        _ ≤ n := Nat.div_mul_le_self n d
    exact ⟨by omega, dvd_mul_left d m⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hd hab
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr.2 with ⟨m, rfl⟩
    refine ⟨m, Finset.mem_range.mpr ?_, mul_comm m d⟩
    have : m ≤ d * m / d := by rw [Nat.mul_div_cancel_left m hd]
    have : d * m / d ≤ n / d := Nat.div_le_div_right (by omega)
    omega
  · intro m _
    rfl

private noncomputable def W : ℕ → ℚ⟦X⟧
  | 0 => 1
  | k + 1 =>
    if k + 1 = 1 then W k
    else if (k + 1) % 2 = 0 then W k * invOneSubXpow (k + 1)
    else W k * (1 + X ^ (k + 1))

private lemma W_succ (k : ℕ) :
    W (k + 1) =
      if k + 1 = 1 then W k
      else if (k + 1) % 2 = 0 then W k * invOneSubXpow (k + 1)
      else W k * (1 + X ^ (k + 1)) := rfl

private lemma ways_succ (k n : ℕ) :
    ways (k + 1) n =
      if k + 1 = 1 then ways k n
      else if (k + 1) % 2 = 0 then
        ∑ m ∈ Finset.range (n / (k + 1) + 1), ways k (n - m * (k + 1))
      else ways k n + (if k + 1 ≤ n then ways k (n - (k + 1)) else 0) := rfl

private lemma coeff_W_eq_ways (k : ℕ) : ∀ n : ℕ, coeff n (W k) = (ways k n : ℚ) := by
  induction k with
  | zero =>
    intro n
    simp only [W, ways, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro n
    rw [W_succ, ways_succ]
    by_cases h1 : k + 1 = 1
    · rw [if_pos h1, if_pos h1]; exact ih n
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (k + 1) % 2 = 0
      · rw [if_pos h2, if_pos h2, coeff_mul_invOneSubXpow _ (Nat.succ_pos k)]
        push_cast
        exact Finset.sum_congr rfl (fun m _ => ih (n - m * (k + 1)))
      · rw [if_neg h2, if_neg h2, mul_add, mul_one, map_add, mul_comm (W k),
            coeff_X_pow_mul', ih n]
        by_cases hle : k + 1 ≤ n
        · rw [if_pos hle, if_pos hle, ih (n - (k + 1))]; push_cast; rfl
        · rw [if_neg hle, if_neg hle]; simp

private lemma eqMod_W_ge {n : ℕ} : ∀ {k : ℕ}, n ≤ k → EqMod (n + 1) (W k) (W n) := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r with
  | zero => simp [eqMod_refl]
  | succ m ih =>
    have hstep : EqMod (n + 1) (W (m + 1 + n)) (W (m + n)) := by
      have hidx : m + 1 + n = (m + n) + 1 := by omega
      rw [hidx, W_succ]
      split_ifs with h1 h2
      · exact eqMod_refl (n + 1) _
      · have hinv : EqMod (n + 1) (invOneSubXpow (m + n + 1)) 1 := by
          intro j hj
          rw [invOneSubXpow, coeff_mk, coeff_one]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · rw [if_neg hj0, if_neg]
            intro hdvd
            have := Nat.le_of_dvd (by omega) hdvd
            omega
        simpa using eqMod_mul_left (W (m + n)) hinv
      · have hadd : EqMod (n + 1) (1 + X ^ (m + n + 1)) 1 := by
          intro j hj
          rw [map_add, coeff_X_pow, if_neg (by omega), add_zero]
        simpa using eqMod_mul_left (W (m + n)) hadd
    exact eqMod_trans hstep (ih (by omega))

private lemma W_two_mul_identity {N : ℕ} (hN : 1 ≤ N) :
    W (2 * N) * (1 + X) * (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) =
      ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction r with
  | zero =>
    simp only [Finset.range_one, Finset.prod_singleton, Nat.mul_zero, zero_add]
    have hW1 : W 1 = 1 := by rw [W_succ]; simp [W]
    have hW2 : W 2 = invOneSubXpow 2 := by rw [W_succ, if_neg (by omega), if_pos (by omega), hW1, one_mul]
    have hy2 : (1 - y ^ 2 : ℚ⟦X⟧) = 1 - X ^ 2 := by unfold y; ring
    have hy1 : (1 - y ^ 1 : ℚ⟦X⟧) = 1 + X := by unfold y; ring
    rw [hW2, hy2, hy1]
    calc invOneSubXpow 2 * (1 + X) * (1 - X ^ 2)
        = (1 + X) * ((1 - X ^ 2) * invOneSubXpow 2) := by ring
      _ = (1 + X) * 1 := by rw [one_sub_X_pow_mul_inv (by omega)]
      _ = 1 + X := mul_one _
  | succ k ih =>
    have h2 : 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 := by omega
    have hW_even : W (2 * (k + 1 + 1)) = W (2 * (k + 1) + 1) * invOneSubXpow (2 * (k + 1) + 2) := by
      rw [h2, W_succ, if_neg (by omega), if_pos (by omega)]
    have hW_odd : W (2 * (k + 1) + 1) = W (2 * (k + 1)) * (1 + X ^ (2 * (k + 1) + 1)) := by
      rw [W_succ, if_neg (by omega), if_neg (by omega)]
    have hy_even : (1 - y ^ (2 * (k + 1) + 2) : ℚ⟦X⟧) = 1 - X ^ (2 * (k + 1) + 2) := by
      unfold y
      rw [Even.neg_pow ⟨k + 2, by omega⟩]
    have hy_odd : (1 - y ^ (2 * (k + 1) + 1) : ℚ⟦X⟧) = 1 + X ^ (2 * (k + 1) + 1) := by
      unfold y
      rw [Odd.neg_pow ⟨k + 1, by omega⟩, sub_neg_eq_add]
    have hcancel : invOneSubXpow (2 * (k + 1) + 2) * (1 - y ^ (2 * (k + 1) + 2)) = 1 := by
      rw [hy_even, mul_comm]
      exact one_sub_X_pow_mul_inv (by omega)
    rw [Finset.prod_range_succ (fun j => 1 - y ^ (2 * j + 2)) (k + 1),
        Finset.prod_range_succ (fun j => 1 - y ^ (2 * j + 1)) (k + 1),
        hW_even, hW_odd, hy_odd]
    calc W (2 * (k + 1)) * (1 + X ^ (2 * (k + 1) + 1)) * invOneSubXpow (2 * (k + 1) + 2) *
          (1 + X) * ((∏ j ∈ Finset.range (k + 1), (1 - y ^ (2 * j + 2))) *
            (1 - y ^ (2 * (k + 1) + 2)))
        = (W (2 * (k + 1)) * (1 + X) * ∏ j ∈ Finset.range (k + 1), (1 - y ^ (2 * j + 2))) *
            (1 + X ^ (2 * (k + 1) + 1)) *
            (invOneSubXpow (2 * (k + 1) + 2) * (1 - y ^ (2 * (k + 1) + 2))) := by ring
      _ = (∏ j ∈ Finset.range (k + 1), (1 - y ^ (2 * j + 1))) *
            (1 + X ^ (2 * (k + 1) + 1)) * 1 := by rw [ih (by omega), hcancel]
      _ = (∏ j ∈ Finset.range (k + 1), (1 - y ^ (2 * j + 1))) *
            (1 + X ^ (2 * (k + 1) + 1)) := mul_one _

private theorem main_proved : ∀ n : ℕ, (a n : ℚ) =
    PowerSeries.coeff n ((q 0 (n + 1) - 1)⁻¹) := by
  intro n
  set N := n + 1
  have hN : 1 ≤ N := Nat.succ_pos n
  have hW_mod : EqMod N (W n) (W (2 * N)) :=
    eqMod_symm (eqMod_W_ge (n := n) (k := 2 * N) (by omega))
  have hgauss : EqMod N (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2)))
      ((∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1))) * psi) := gauss_eqMod hN
  have hW_id : W (2 * N) * (1 + X) * (∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))) =
      ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 1)) := W_two_mul_identity hN
  set Peven : ℚ⟦X⟧ := ∏ j ∈ Finset.range N, (1 - y ^ (2 * j + 2))
  have hPeven_nz : constantCoeff Peven ≠ 0 := by
    dsimp only [Peven]
    rw [map_prod]
    have hp1 : ∏ j ∈ Finset.range N, constantCoeff (1 - y ^ (2 * j + 2)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      simp [y, zero_pow (by omega : 2 * j + 2 ≠ 0)]
    rw [hp1]; norm_num
  have hW2N_psi : EqMod N (Peven * (W (2 * N) * ((1 + X) * psi))) (Peven * 1) := by
    have hmul : Peven * (W (2 * N) * ((1 + X) * psi)) =
        (W (2 * N) * (1 + X) * Peven) * psi := by ring
    rw [hmul, hW_id, mul_one]
    exact eqMod_symm hgauss
  have hW2N_inv : EqMod N (W (2 * N) * ((1 + X) * psi)) 1 :=
    eqMod_cancel_left hPeven_nz hW2N_psi
  have hWn_psi : EqMod N (W n * ((1 + X) * psi)) 1 :=
    eqMod_trans (eqMod_mul_right ((1 + X) * psi) hW_mod) hW2N_inv
  have hq0 : EqMod N (q 0 N - 1) ((1 + X) * psi) := eqMod_q0_sub_one n
  have hWn_q0 : EqMod N (W n * (q 0 N - 1)) 1 :=
    eqMod_trans (eqMod_mul_left (W n) hq0) hWn_psi
  have hq0_nz : constantCoeff (q 0 N - 1) ≠ 0 := by
    have h0 := hq0 0 hN
    rw [coeff_zero_eq_constantCoeff] at h0
    rw [h0, map_mul, map_add, map_one, constantCoeff_X, add_zero, one_mul, constantCoeff_psi]
    norm_num
  have hfinal : EqMod N (W n) ((q 0 N - 1)⁻¹) := by
    have hmul := eqMod_mul_right ((q 0 N - 1)⁻¹) hWn_q0
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hq0_nz, mul_one, one_mul] at hmul
    exact hmul
  have hcoeff := hfinal n (Nat.lt_succ_self n)
  unfold a
  rw [← coeff_W_eq_ways n n, hcoeff]

end OMA.P_oeis_a059777

theorem OMA.solution : type_of% @OMA.S_oeis_a059777.main :=
  OMA.P_oeis_a059777.main_proved


