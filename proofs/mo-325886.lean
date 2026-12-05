import OMAStatements.S_mo_325886

-- Problem: MathOverflow 325886, conjecture (1) (Hucht, Ising model on the rectangle II, section 5.1)
-- Upstream: statements/mo-325886.lean (declaration OMA.S_mo_325886.main)
-- Credit: @tmarkovich

/-!
Proof outline (t = q^2).  The Maya-diagram columns `w_b = X^(r-1-b) (1 - ∑_a x_{ab} X^(a+b+1))` satisfy
`w_b = g(X) X^(r-1) Q_b(X + 1/X)` with `g = (1+X)(1-X)^(1/2)` and `Q_b` monic of degree `b`.  Hence their
minors are the values of the universal orthogonal characters `o_λ` at `N = 1/2`, and these are Gaussian
averages (`p_k = N_k + i √k ξ_k`, `N_k = (-1)^(k-1)/2`) of Schur functions.  By the Cauchy identity for
Schur functions, `∑_λ t^|λ| o_λ(1/2)^2` is a product over `k` of one-variable Mehler sums, and this
product is `∏ (1 - t^k)^(-1/4)`.  The Gaussian averages are realised by finite quadrature, and all
exponential identities are identities of formal power series.

The conjecture is due to Alfred Hucht.  The ingredients used here (orthogonal characters and their
Cauchy identity, the Cauchy identity for Schur functions, Mehler's formula) are classical; the proof was
found and formalized by Claude Code (claude-opus-5-5) for @tmarkovich.
-/

namespace Hucht
open PowerSeries Finset

/-- `X F' = A F`, `F(0) = 1`, coefficientwise. -/
def IsE (A F : ℂ⟦X⟧) : Prop := coeff 0 F = 1 ∧ ∀ m : ℕ, (m : ℂ) * coeff m F = coeff m (A * F)

theorem IsE.zero {A F} (h : IsE A F) : coeff 0 A = 0 := by
  have := h.2 0
  rw [coeff_mul, Nat.antidiagonal_zero, sum_singleton, h.1] at this
  simpa using this.symm

theorem IsE.trunc {A B F G} (hF : IsE A F) (hG : IsE B G) (n : ℕ)
    (h : ∀ m ≤ n, coeff m A = coeff m B) : ∀ m ≤ n, coeff m F = coeff m G := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · rw [hF.1, hG.1]
    have e : (m : ℂ) * coeff m F = m * coeff m G := by
      rw [hF.2, hG.2, coeff_mul, coeff_mul]
      refine sum_congr rfl fun p hp' => ?_
      have hp'' := mem_antidiagonal.1 hp'
      by_cases h1 : p.1 = 0
      · rw [h1, hF.zero, hG.zero]; simp
      · rw [h p.1 (by omega), ih p.2 (by omega) (by omega)]
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne') e

theorem IsE.trunc' {A B F G} (hF : IsE A F) (hG : IsE B G) (n : ℕ)
    (h : ∀ m ≤ n, coeff m F = coeff m G) : ∀ m ≤ n, coeff m A = coeff m B := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have e : coeff m (A * F) = coeff m (B * G) := by rw [← hF.2, ← hG.2, h m hm]
    have mem : (m, 0) ∈ antidiagonal m := by simp
    rw [coeff_mul, coeff_mul, ← add_sum_erase (antidiagonal m) (fun p => coeff p.1 A * coeff p.2 F) mem,
      ← add_sum_erase (antidiagonal m) (fun p => coeff p.1 B * coeff p.2 G) mem] at e
    have e2 : ∑ p ∈ (antidiagonal m).erase (m, 0), coeff p.1 A * coeff p.2 F
        = ∑ p ∈ (antidiagonal m).erase (m, 0), coeff p.1 B * coeff p.2 G := by
      refine sum_congr rfl fun p hp => ?_
      have h1 := mem_antidiagonal.1 (mem_of_mem_erase hp)
      have h2 : p ≠ (m, 0) := ne_of_mem_erase hp
      have h3 : p.1 < m := by
        rcases Nat.lt_or_ge p.1 m with h | h'
        · exact h
        · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) h2
      rw [ih p.1 h3 (by omega), h p.2 (by omega)]
    rw [e2, hF.1, hG.1] at e
    simpa using e

theorem IsE.ext {A F G} (hF : IsE A F) (hG : IsE A G) : F = G := by
  ext m; exact hF.trunc hG m (fun _ _ => rfl) m le_rfl

theorem xd (F : ℂ⟦X⟧) (m : ℕ) : coeff m (X * derivative ℂ F) = m * coeff m F := by
  cases m with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem IsE.iff {A F} : IsE A F ↔ coeff 0 F = 1 ∧ X * derivative ℂ F = A * F := by
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h m => ?_⟩
  · ext m; rw [xd, h]
  · rw [← h, xd]

theorem IsE.mul {A B F G} (hF : IsE A F) (hG : IsE B G) : IsE (A + B) (F * G) := by
  rw [IsE.iff] at *
  refine ⟨by simp only [coeff_zero_eq_constantCoeff, map_mul] at *; rw [hF.1, hG.1]; simp, ?_⟩
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination G * hF.2 + F * hG.2

theorem IsE.one : IsE 0 1 := by
  rw [IsE.iff]; simp

theorem IsE.prod {ι : Type*} (s : Finset ι) {A F : ι → ℂ⟦X⟧} (h : ∀ i ∈ s, IsE (A i) (F i)) :
    IsE (∑ i ∈ s, A i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsE.one
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem IsE.rescale {A F} (u : ℂ) (h : IsE A F) : IsE (rescale u A) (rescale u F) := by
  refine ⟨by rw [coeff_rescale, h.1]; simp, fun m => ?_⟩
  rw [← map_mul, coeff_rescale, coeff_rescale, ← h.2]; ring

theorem IsE.expand {A F} (k : ℕ) (hk : k ≠ 0) (h : IsE A F) :
    IsE (C (k : ℂ) * PowerSeries.expand k hk A) (PowerSeries.expand k hk F) := by
  refine ⟨by rw [PowerSeries.coeff_expand]; simpa using h.1, fun m => ?_⟩
  rw [mul_assoc, ← map_mul, coeff_C_mul, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk), ← h.2]; push_cast; ring
  · simp

theorem IsE.geom (x : ℂ) : IsE (mk fun m => if m = 0 then 0 else x ^ m) (mk fun m => x ^ m) := by
  have h : (mk fun m => x ^ m : ℂ⟦X⟧) * (1 - C x * X) = 1 := by
    ext m
    rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm (PowerSeries.mk _) (C x), mul_assoc, coeff_C_mul]
    cases m with
    | zero => simp
    | succ n => rw [coeff_succ_mul_X, coeff_one]; simp [pow_succ']
  rw [IsE.iff]
  refine ⟨by simp, ?_⟩
  have hA : (mk fun m => if m = 0 then 0 else x ^ m : ℂ⟦X⟧) = (mk fun m => x ^ m) - 1 := by
    ext m; simp only [coeff_mk, map_sub, coeff_one]; split_ifs with h <;> simp [h]
  rw [hA]
  have hd := congrArg (derivative ℂ) h
  rw [Derivation.leibniz] at hd
  simp only [map_sub, Derivation.map_one_eq_zero, smul_eq_mul, Derivation.leibniz, derivative_C,
    derivative_X] at hd
  set F : ℂ⟦X⟧ := mk fun m => x ^ m
  have h2 : derivative ℂ F = F * F * C x := by
    linear_combination F * hd - (derivative ℂ F - F * 0) * h
  rw [h2]
  linear_combination (-F) * h

/-- formal exponential -/
noncomputable def ex (c : ℂ) : ℂ⟦X⟧ := mk fun j => c ^ j / (j.factorial : ℂ)

theorem ex_isE (c : ℂ) : IsE (C c * X) (ex c) := by
  refine ⟨by simp [ex], fun m => ?_⟩
  cases m with
  | zero => simp [ex]
  | succ n =>
    rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    simp only [ex, coeff_mk, Nat.factorial_succ]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast; field_simp; ring

/-- `exp (c X^k)`, with `k = i+1` -/
noncomputable def E (i : ℕ) (c : ℂ) : ℂ⟦X⟧ := PowerSeries.expand (i + 1) i.succ_ne_zero (ex c)

theorem E_isE (i : ℕ) (c : ℂ) : IsE (C (((i : ℂ) + 1) * c) * X ^ (i + 1)) (E i c) := by
  have := (ex_isE c).expand (i + 1) i.succ_ne_zero
  unfold E
  convert this using 1
  rw [map_mul, map_mul (PowerSeries.expand _ _), PowerSeries.expand_C, PowerSeries.expand_X]; push_cast; ring

theorem E_add (i : ℕ) (c d : ℂ) : E i c * E i d = E i (c + d) := by
  refine ((E_isE i c).mul (E_isE i d)).ext ?_
  convert E_isE i (c + d) using 1
  simp only [mul_add, map_add]; ring

theorem E_prod {ι : Type*} (s : Finset ι) (i : ℕ) (c : ι → ℂ) :
    ∏ j ∈ s, E i (c j) = E i (∑ j ∈ s, c j) := by
  refine (IsE.prod s fun j _ => E_isE i (c j)).ext ?_
  convert E_isE i (∑ j ∈ s, c j) using 1
  rw [← Finset.sum_mul, mul_sum, map_sum]

theorem E_rescale (i : ℕ) (c u : ℂ) : rescale u (E i c) = E i (c * u ^ (i + 1)) := by
  ext m
  rw [coeff_rescale, E, E, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ i.succ_pos]; simp only [ex, coeff_mk]; rw [mul_pow, pow_mul]; ring
  · simp

/-- The coefficients of `exp (N s - k s^2 / 2)`. -/
noncomputable def eta (k N : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => N
  | (j + 2) => (N * eta k N (j + 1) - k * eta k N j) / (j + 2)

noncomputable def mu (k N p : ℂ) : ℂ⟦X⟧ := mk fun j => p ^ j * eta k N j

theorem mu_isE (k N p : ℂ) : IsE (C (N * p) * X - C (k * p ^ 2) * X ^ 2) (mu k N p) := by
  refine ⟨by simp [mu, eta], fun m => ?_⟩
  rw [sub_mul, mul_assoc, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul]
  match m with
  | 0 => simp
  | 1 =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_X_pow_mul']
    simp [mu, eta]; ring
  | (j + 2) =>
    rw [coeff_succ_X_mul, coeff_X_pow_mul]
    simp only [mu, coeff_mk, eta]
    have : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (j + 1).succ_ne_zero
    push_cast; field_simp; ring

/-- Mehler series -/
noncomputable def meh (k N : ℂ) : ℂ⟦X⟧ := mk fun j => (j.factorial : ℂ) * eta k N j ^ 2 / k ^ j

theorem meh_ode (k N : ℂ) (hk : k ≠ 0) :
    (1 + X) * (1 - X ^ 2) * derivative ℂ (meh k N)
      = (C (N ^ 2 / k) * (1 - X) + (1 + X) * X) * meh k N := by
  set B : ℂ⟦X⟧ := mk fun j => ((j + 1).factorial : ℂ) * eta k N j * eta k N (j + 1) / k ^ j with hB
  have fac : ∀ j : ℕ, ((j + 1).factorial : ℂ) = (j + 1) * j.factorial := fun j => by
    rw [Nat.factorial_succ]; push_cast; ring
  have et : ∀ j : ℕ, ((j : ℂ) + 2) * eta k N (j + 2) = N * eta k N (j + 1) - k * eta k N j := fun j => by
    have : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (j + 1).succ_ne_zero
    rw [eta]; field_simp
  have h1 : (1 + X) * B = C N * meh k N := by
    ext m
    rw [add_mul, one_mul, map_add, coeff_C_mul]
    cases m with
    | zero => simp [hB, meh, eta]
    | succ j =>
      rw [coeff_succ_X_mul]
      simp only [hB, meh, coeff_mk]
      have e := et j
      rw [show j + 1 + 1 = j + 2 from rfl, fac (j + 1), fac j, pow_succ]
      push_cast
      field_simp
      linear_combination (eta k N (j + 1) * (j.factorial : ℂ)) * e
  have h2 : derivative ℂ (meh k N) = C (N / k) * (1 - X) * B + X * meh k N
      + X ^ 2 * derivative ℂ (meh k N) := by
    ext m
    rw [coeff_derivative, map_add, map_add, mul_assoc, coeff_C_mul, sub_mul, one_mul, map_sub]
    match m with
    | 0 => simp [hB, meh, eta, coeff_X_pow_mul']; field_simp
    | 1 =>
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul']
      have e := et 0
      simp [hB, meh, eta, Nat.factorial] at e ⊢
      field_simp
      ring
    | (j + 2) =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul, coeff_derivative]
      simp only [hB, meh, coeff_mk]
      have e := et (j + 1)
      have e0 := et j
      rw [show j + 2 + 1 = j + 1 + 2 from rfl, fac (j + 2), fac (j + 1), fac j, pow_succ, pow_succ, pow_succ]
      push_cast at e ⊢
      rw [show j + 1 + 1 = j + 2 from rfl] at *
      field_simp
      generalize eta k N (j + 1 + 2) = a3 at *
      generalize eta k N (j + 2) = a2 at *
      generalize eta k N (j + 1) = a1 at *
      generalize eta k N j = a0 at *
      have e3 : ((j : ℂ) + 3) * a3 = N * a2 - k * a1 := by linear_combination e
      have e3' : a3 = (N * a2 - k * a1) / (j + 3) := by
        have : ((j : ℂ) + 3) ≠ 0 := by exact_mod_cast (j + 2).succ_ne_zero
        rw [← e3]; field_simp
      have : ((j : ℂ) + 3) ≠ 0 := by exact_mod_cast (j + 2).succ_ne_zero
      rw [e3']
      field_simp
      ring
  have hC : C (N / k) * C N = (C (N ^ 2 / k) : ℂ⟦X⟧) := by rw [← map_mul]; congr 1; ring
  linear_combination (1 + X) * h2 + C (N / k) * (1 - X) * h1 + (1 - X) * meh k N * hC

end Hucht

namespace Hucht
open PowerSeries Finset

/-- exponent vectors of total degree `N` -/
def AD (r N : ℕ) : Finset (Fin r → ℕ) := Finset.piAntidiag univ N

theorem mem_AD {r N : ℕ} {f : Fin r → ℕ} : f ∈ AD r N ↔ ∑ i, f i = N := by
  simp [AD, mem_piAntidiag]

theorem coeff_prod' {r : ℕ} (N : ℕ) (φ : Fin r → ℂ⟦X⟧) :
    coeff N (∏ i, φ i) = ∑ f ∈ AD r N, ∏ i, coeff (f i) (φ i) := by
  rw [PowerSeries.coeff_prod]
  refine sum_bij' (fun l _ => (l : Fin r → ℕ)) (fun f _ => Finsupp.equivFunOnFinite.symm f) ?_ ?_ ?_ ?_ ?_
  · intro l hl; rw [mem_AD]; exact (mem_finsuppAntidiag.1 hl).1
  · intro f hf
    rw [mem_finsuppAntidiag]; exact ⟨by simpa using mem_AD.1 hf, by simp⟩
  · intro l hl; ext; simp
  · intro f hf; ext; simp
  · intro l hl; rfl

theorem det_exp {r : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin r) (Fin r) R) :
    M.det = ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

theorem coeff_int_mul (N : ℕ) (z : ℤ) (F : ℂ⟦X⟧) : coeff N ((z : ℂ⟦X⟧) * F) = (z : ℂ) * coeff N F := by
  rw [← map_intCast (C : ℂ →+* ℂ⟦X⟧) z, coeff_C_mul]

theorem coeff_det_rescale {r : ℕ} (N : ℕ) (u : Fin r → ℂ) (φ : Fin r → ℂ⟦X⟧) :
    coeff N (Matrix.of fun i j => rescale (u i) (φ j)).det
      = ∑ f ∈ AD r N, (∏ i, u i ^ f i) * (Matrix.of fun i j => coeff (f i) (φ j)).det := by
  simp only [det_exp, map_sum, coeff_int_mul, Matrix.of_apply, coeff_prod', coeff_rescale]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]; ring

/-- Hadamard product -/
noncomputable def had (φ ψ : ℂ⟦X⟧) : ℂ⟦X⟧ := mk fun m => coeff m φ * coeff m ψ

theorem coeff_det_had {r : ℕ} (N : ℕ) (φ ψ : Fin r → ℂ⟦X⟧) :
    (r.factorial : ℂ) * coeff N (Matrix.of fun i j => had (φ i) (ψ j)).det
      = ∑ f ∈ AD r N, (Matrix.of fun i j => coeff (f i) (φ j)).det
          * (Matrix.of fun i j => coeff (f i) (ψ j)).det := by
  have key : coeff N (Matrix.of fun i j => had (φ i) (ψ j)).det
      = ∑ f ∈ AD r N, (∏ i, coeff (f i) (φ i)) * (Matrix.of fun i j => coeff (f i) (ψ j)).det := by
    simp only [det_exp, map_sum, coeff_int_mul, Matrix.of_apply, coeff_prod', had, coeff_mk]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun σ _ => ?_
    rw [prod_mul_distrib]; ring
  have h2 : ∀ σ : Equiv.Perm (Fin r),
      ∑ f ∈ AD r N, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, coeff (f (σ i)) (φ i))
          * (Matrix.of fun i j => coeff (f i) (ψ j)).det
        = ∑ f ∈ AD r N, (∏ i, coeff (f i) (φ i)) * (Matrix.of fun i j => coeff (f i) (ψ j)).det := by
    intro σ
    refine sum_bij' (fun f _ => f ∘ σ) (fun f _ => f ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro f hf; rw [mem_AD] at *; rw [← hf]; exact Equiv.sum_comp σ f
    · intro f hf; rw [mem_AD] at *; rw [← hf]; exact Equiv.sum_comp σ.symm f
    · intro f hf; ext; simp
    · intro f hf; ext; simp
    · intro f hf
      have := Matrix.det_permute σ (Matrix.of fun i j => coeff (f i) (ψ j))
      have e : ((Matrix.of fun i j => coeff (f i) (ψ j)).submatrix σ id)
        = Matrix.of fun i j => coeff ((f ∘ σ) i) (ψ j) := by ext; simp
      rw [e] at this
      rw [this]
      simp only [Function.comp]
      ring
  have h3 : ∑ f ∈ AD r N, (Matrix.of fun i j => coeff (f i) (φ j)).det
          * (Matrix.of fun i j => coeff (f i) (ψ j)).det
      = ∑ σ : Equiv.Perm (Fin r), ∑ f ∈ AD r N, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, coeff (f (σ i)) (φ i))
          * (Matrix.of fun i j => coeff (f i) (ψ j)).det := by
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply' (Matrix.of fun i j => coeff (f i) (φ j)), sum_mul]; rfl
  rw [h3, sum_congr rfl fun σ _ => h2 σ, ← key]
  simp [Fintype.card_perm]

theorem det_congr_H {r n : ℕ} (H G : ℂ⟦X⟧) (hHG : ∀ m ≤ n, coeff m H = coeff m G)
    (f : Fin r → ℕ) (hf : ∑ i, f i = n + ∑ i : Fin r, (i : ℕ)) :
    (Matrix.of fun i j : Fin r => coeff (f i) (X ^ (j : ℕ) * H)).det
      = (Matrix.of fun i j : Fin r => coeff (f i) (X ^ (j : ℕ) * G)).det := by
  rw [det_exp, det_exp]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Matrix.of_apply, coeff_X_pow_mul']
  by_cases h : ∀ i, (σ i : ℕ) ≤ f i
  · refine prod_congr rfl fun i _ => ?_
    rw [if_pos (h i), if_pos (h i), hHG]
    have e1 : ∑ i, (f i - (σ i : ℕ)) + ∑ i, (σ i : ℕ) = ∑ i, f i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)
    have e2 : ∑ i, (σ i : ℕ) = ∑ i : Fin r, (i : ℕ) := Equiv.sum_comp σ (fun i : Fin r => (i : ℕ))
    have e3 := single_le_sum (f := fun i => f i - (σ i : ℕ)) (fun i _ => Nat.zero_le _) (mem_univ i)
    omega
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by rw [if_neg (by omega)]), prod_eq_zero (mem_univ i) (by rw [if_neg (by omega)])]

theorem had_rescale (x : ℂ) (G : ℂ⟦X⟧) : had (mk fun m => x ^ m) G = rescale x G := by
  ext m; simp [had, coeff_rescale]

theorem had_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℂ⟦X⟧) (G : ℂ⟦X⟧) :
    had (∑ i ∈ s, C (c i) * φ i) G = ∑ i ∈ s, C (c i) * had (φ i) G := by
  ext m; simp [had, map_sum, coeff_C_mul, sum_mul, mul_assoc]

theorem geom_mul (x : ℂ) : (mk fun m => x ^ m : ℂ⟦X⟧) * (1 - C x * X) = 1 := by
  ext m
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm (PowerSeries.mk _) (C x), mul_assoc, coeff_C_mul]
  cases m with
  | zero => simp
  | succ n => rw [coeff_succ_mul_X, coeff_one]; simp [pow_succ']

theorem det_upper {r : ℕ} (H : ℂ⟦X⟧) (h0 : coeff 0 H = 1) :
    (Matrix.of fun j m : Fin r => coeff (m : ℕ) (X ^ (j : ℕ) * H)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine prod_eq_one fun i _ => ?_
    rw [Matrix.of_apply, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, h0]
  · intro i j hij
    rw [Matrix.of_apply, coeff_X_pow_mul', if_neg]
    simp only [id] at hij
    have : (j : ℕ) < i := hij
    omega

/-- The determinant for a finite alphabet with distinct letters. -/
theorem det_had_alphabet {r : ℕ} (x : Fin r → ℂ) (hx : Function.Injective x) (G : ℂ⟦X⟧) :
    (Matrix.of fun i j : Fin r => had (X ^ (i : ℕ) * ∏ l, (mk fun m => x l ^ m : ℂ⟦X⟧)) (X ^ (j : ℕ) * G)).det
      = X ^ (∑ i : Fin r, (i : ℕ)) * ∏ i, rescale (x i) G := by
  set H : ℂ⟦X⟧ := ∏ l, (mk fun m => x l ^ m : ℂ⟦X⟧) with hH
  have hH0 : coeff 0 H = 1 := by
    rw [hH, coeff_zero_eq_constantCoeff, map_prod]; simp [← coeff_zero_eq_constantCoeff_apply]
  let P : Fin r → Polynomial ℂ := fun i => ∏ l ∈ univ.erase i, (1 - Polynomial.C (x l) * Polynomial.X)
  have hP : ∀ i, (P i).natDegree < r := by
    intro i
    have h1 : (P i).natDegree ≤ ∑ l ∈ univ.erase i, (1 - Polynomial.C (x l) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∑ l ∈ univ.erase i, (1 - Polynomial.C (x l) * Polynomial.X).natDegree ≤ ∑ l ∈ univ.erase i, 1 := by
      refine sum_le_sum fun l _ => ?_
      compute_degree
    have h3 : ∑ l ∈ (univ : Finset (Fin r)).erase i, 1 = r - 1 := by simp [card_erase_of_mem]
    have := i.pos
    omega
  let Q : Matrix (Fin r) (Fin r) ℂ := fun i j => (P i).coeff j
  have hξ : ∀ i, (mk fun m => x i ^ m : ℂ⟦X⟧) = ∑ j, C (Q i j) * (X ^ (j : ℕ) * H) := by
    intro i
    have e1 : ((P i : Polynomial ℂ) : ℂ⟦X⟧) = ∑ j : Fin r, C (Q i j) * X ^ (j : ℕ) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := P i) (hP i)]
      rw [← Fin.sum_univ_eq_sum_range (fun j => Polynomial.C ((P i).coeff j) * Polynomial.X ^ j)]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [Q, Polynomial.coeToPowerSeries.ringHom_apply]
    have e2 : ((P i : Polynomial ℂ) : ℂ⟦X⟧) = ∏ l ∈ univ.erase i, (1 - C (x l) * X) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine prod_congr rfl fun l _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    have e3 : ((P i : Polynomial ℂ) : ℂ⟦X⟧) * H = mk fun m => x i ^ m := by
      rw [e2, hH, ← mul_prod_erase univ _ (mem_univ i), mul_left_comm, ← prod_mul_distrib]
      rw [prod_eq_one, mul_one]
      intro l _; rw [mul_comm, geom_mul]
    rw [← e3, e1, sum_mul]; exact sum_congr rfl fun j _ => by ring
  have hQ : Q.det = (Matrix.vandermonde x).det := by
    have : Matrix.vandermonde x = Q * (Matrix.of fun j m : Fin r => coeff (m : ℕ) (X ^ (j : ℕ) * H)) := by
      ext i m
      rw [Matrix.vandermonde_apply, Matrix.mul_apply]
      have := congrArg (coeff (m : ℕ)) (hξ i)
      rw [coeff_mk] at this
      rw [this, map_sum]
      exact sum_congr rfl fun j _ => by rw [coeff_C_mul]; rfl
    rw [this, Matrix.det_mul, det_upper H hH0, mul_one]
  have hm : (Q.map (C : ℂ →+* ℂ⟦X⟧)) * (Matrix.of fun i j : Fin r => had (X ^ (i : ℕ) * H) (X ^ (j : ℕ) * G))
      = Matrix.of fun i j : Fin r => rescale (x i) G * (C (x i ^ (j : ℕ)) * X ^ (j : ℕ)) := by
    ext1 i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [← had_sum univ (fun k => Q i k) (fun k : Fin r => X ^ (k : ℕ) * H), ← hξ, had_rescale, map_mul, map_pow,
      rescale_X, mul_pow, ← map_pow]
    ring
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul] at hd
  have e4 : (Matrix.of fun i j : Fin r => rescale (x i) G * (C (x i ^ (j : ℕ)) * X ^ (j : ℕ))).det
      = (∏ i, rescale (x i) G) * ((∏ j : Fin r, X ^ (j : ℕ)) * C (Matrix.vandermonde x).det) := by
    rw [RingHom.map_det, ← Matrix.det_mul_row, ← Matrix.det_mul_column]
    congr 1
    ext1 i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    ring
  have e5 : (Q.map (C : ℂ →+* ℂ⟦X⟧)).det = C (Matrix.vandermonde x).det := by
    rw [← hQ, RingHom.map_det]; rfl
  rw [e4, e5, prod_pow_eq_pow_sum] at hd
  have hne : C (Matrix.vandermonde x).det ≠ (0 : ℂ⟦X⟧) := by
    rw [Ne, _root_.map_eq_zero]; exact Matrix.det_vandermonde_ne_zero_iff.2 hx
  apply mul_left_cancel₀ hne
  rw [hd]; ring

end Hucht

namespace Hucht
open PowerSeries Finset

theorem coeff_mul_congr {d : ℕ} {F F' G G' : ℂ⟦X⟧} (hF : ∀ m ≤ d, coeff m F = coeff m F')
    (hG : ∀ m ≤ d, coeff m G = coeff m G') : ∀ m ≤ d, coeff m (F * G) = coeff m (F' * G') := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := mem_antidiagonal.1 hp
  rw [hF _ (by omega), hG _ (by omega)]

theorem coeff_prod_congr {ι : Type*} (s : Finset ι) {d : ℕ} {F G : ι → ℂ⟦X⟧}
    (h : ∀ i ∈ s, ∀ m ≤ d, coeff m (F i) = coeff m (G i)) :
    ∀ m ≤ d, coeff m (∏ i ∈ s, F i) = coeff m (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m _; rfl
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact coeff_mul_congr (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem exists_alphabet (d : ℕ) (H : ℂ⟦X⟧) (h0 : coeff 0 H = 1) :
    ∃ x : Fin (d + 1) → ℂ, Function.Injective x ∧
      ∀ m ≤ d, coeff m (∏ l, (mk fun k => x l ^ k : ℂ⟦X⟧)) = coeff m H := by
  classical
  have h0' : constantCoeff H ≠ 0 := by rw [← coeff_zero_eq_constantCoeff_apply, h0]; exact one_ne_zero
  let p : Polynomial ℂ := trunc (d + 1) H⁻¹
  have hp0 : p.coeff 0 = 1 := by
    simp only [p, coeff_trunc, Nat.zero_lt_succ, if_true]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, ← coeff_zero_eq_constantCoeff_apply, h0, inv_one]
  let W : Polynomial ℂ := Polynomial.X * Polynomial.derivative p - Polynomial.C ((d : ℂ) + 1) * p
  have hW : W ≠ 0 := by
    intro h
    have := congrArg (fun q => Polynomial.coeff q 0) h
    simp only [W, Polynomial.coeff_sub, hp0, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_zero, Polynomial.coeff_zero, Polynomial.coeff_C_zero] at this
    have h1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast d.succ_ne_zero
    apply h1; linear_combination -this
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (insert 0 (W.roots.toFinset.image fun z => - p.eval z / z ^ (d + 1)))
  rw [mem_insert, not_or] at hc
  obtain ⟨hc0, hc⟩ := hc
  let P : Polynomial ℂ := p + Polynomial.C c * Polynomial.X ^ (d + 1)
  have hpdeg : p.degree < (d + 1 : ℕ) := degree_trunc_lt _ _
  have hPdeg : P.natDegree = d + 1 := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    simp only [P]
    rw [Polynomial.degree_add_eq_right_of_degree_lt]
    · exact Polynomial.degree_C_mul_X_pow _ hc0
    · rw [Polynomial.degree_C_mul_X_pow _ hc0]; exact hpdeg
  have hP0 : P ≠ 0 := by rintro h; rw [h] at hPdeg; simp at hPdeg
  have hPe0 : P.eval 0 = 1 := by simp [P, ← Polynomial.coeff_zero_eq_eval_zero, hp0]
  have hnd : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra hlt
    push Not at hlt
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0] at hlt
    obtain ⟨e2, e1⟩ := hlt
    have hz : z ≠ 0 := by
      rintro rfl; rw [Polynomial.IsRoot.def, hPe0] at e2; exact one_ne_zero e2
    apply hc
    rw [mem_image]
    simp only [P, Polynomial.IsRoot.def, Polynomial.derivative_add, Polynomial.eval_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at e1 e2
    push_cast at e1
    refine ⟨z, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hW]
      simp only [W, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [pow_succ] at e2
      linear_combination z * e1 - ((d : ℂ) + 1) * e2
    · rw [div_eq_iff (pow_ne_zero _ hz)]; linear_combination -e2
  have hcard : Multiset.card P.roots = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hfc : P.roots.toFinset.card = d + 1 := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard, hPdeg]
  let e := P.roots.toFinset.equivFinOfCardEq hfc
  let y : Fin (d + 1) → ℂ := fun i => (e.symm i : ℂ)
  have hy : ∀ i, y i ≠ 0 := by
    intro i hi
    have h1 := (e.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0] at h1
    change P.IsRoot (y i) at h1
    rw [hi, Polynomial.IsRoot.def, hPe0] at h1
    exact one_ne_zero h1
  have hyi : Function.Injective y := fun i j h => e.symm.injective (Subtype.ext h)
  have hfac : P = Polynomial.C P.leadingCoeff * ∏ i, (Polynomial.X - Polynomial.C (y i)) := by
    have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    have h2 : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod
        = ∏ a ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C a) := by
      rw [Finset.prod_multiset_map_count]
      refine prod_congr rfl fun a ha => ?_
      rw [Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.1 ha), pow_one]
    rw [h2, ← Finset.prod_coe_sort, ← Equiv.prod_comp e.symm] at h1
    exact h1.symm
  refine ⟨fun i => (y i)⁻¹, fun i j h => hyi (inv_injective h), ?_⟩
  have hfac2 : P = ∏ i, (1 - Polynomial.C (y i)⁻¹ * Polynomial.X) := by
    have e1 : ∀ i, (1 - Polynomial.C (y i)⁻¹ * Polynomial.X : Polynomial ℂ)
        = Polynomial.C (-(y i)⁻¹) * (Polynomial.X - Polynomial.C (y i)) := by
      intro i
      rw [mul_sub, ← Polynomial.C_mul]
      rw [show -(y i)⁻¹ * y i = -1 by field_simp [hy i]]
      simp; ring
    simp only [e1]
    rw [prod_mul_distrib, ← map_prod]
    have e2 : P.leadingCoeff * ∏ i, (- y i) = 1 := by
      have := congrArg (Polynomial.eval 0) hfac
      rw [hPe0] at this
      rw [this]; simp [Polynomial.eval_prod]
    have e3 : (∏ i, (-(y i)⁻¹)) = P.leadingCoeff := by
      have : (∏ i, (-(y i)⁻¹)) * ∏ i, (- y i) = 1 := by
        rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => by field_simp [hy i]
      have hne : ∏ i, (- y i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (hy i)
      exact mul_right_cancel₀ hne (this.trans e2.symm)
    rw [e3]; exact hfac
  set K : ℂ⟦X⟧ := ∏ l, (mk fun k => (y l)⁻¹ ^ k : ℂ⟦X⟧) with hK
  have hKP : K * (P : ℂ⟦X⟧) = 1 := by
    rw [hfac2, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, hK, ← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rw [← geom_mul (y i)⁻¹]; simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hPH : ∀ m ≤ d, coeff m (P : ℂ⟦X⟧) = coeff m H⁻¹ := by
    intro m hm
    rw [Polynomial.coeff_coe]
    simp only [P, p, Polynomial.coeff_add, coeff_trunc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [if_pos (by omega), if_neg (by omega)]; simp
  intro m hm
  have h1 : K = K * (H⁻¹ * H) := by rw [PowerSeries.inv_mul_cancel _ h0', mul_one]
  have h2 : K * ((P : ℂ⟦X⟧) * H) = H := by rw [← mul_assoc, hKP, one_mul]
  rw [h1, ← h2]
  rw [h2]
  conv_rhs => rw [← h2]
  exact coeff_mul_congr (fun _ _ => rfl)
    (coeff_mul_congr (fun m hm => (hPH m hm).symm) (fun _ _ => rfl)) m hm

/-- `H_p(X) = exp (∑ p_k X^k / k)` -/
noncomputable def Hp {d : ℕ} (p : Fin d → ℂ) : ℂ⟦X⟧ := ∏ k : Fin d, E k (p k / ((k : ℂ) + 1))

theorem Hp_isE {d : ℕ} (p : Fin d → ℂ) : IsE (∑ k : Fin d, C (p k) * X ^ ((k : ℕ) + 1)) (Hp p) := by
  have := IsE.prod univ fun (k : Fin d) _ => E_isE k (p k / ((k : ℂ) + 1))
  unfold Hp
  convert this using 1
  refine sum_congr rfl fun k _ => ?_
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (k : ℕ).succ_ne_zero
  rw [mul_div_cancel₀ _ this]

theorem F1 {d n : ℕ} (hn : n ≤ d) (p p' : Fin d → ℂ) :
    coeff (n + ∑ i : Fin (d + 1), (i : ℕ))
      (Matrix.of fun i j : Fin (d + 1) => had (X ^ (i : ℕ) * Hp p) (X ^ (j : ℕ) * Hp p')).det
      = coeff n (∏ k : Fin d, E k (p k * p' k / ((k : ℂ) + 1))) := by
  obtain ⟨x, hx, hxH⟩ := exists_alphabet d (Hp p) (Hp_isE p).1
  have hfac : ((d + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (d + 1).factorial_ne_zero
  have e1 : coeff (n + ∑ i : Fin (d + 1), (i : ℕ))
      (Matrix.of fun i j : Fin (d + 1) => had (X ^ (i : ℕ) * Hp p) (X ^ (j : ℕ) * Hp p')).det
      = coeff (n + ∑ i : Fin (d + 1), (i : ℕ))
      (Matrix.of fun i j : Fin (d + 1) => had (X ^ (i : ℕ) * ∏ l, (mk fun k => x l ^ k : ℂ⟦X⟧))
        (X ^ (j : ℕ) * Hp p')).det := by
    apply mul_left_cancel₀ hfac
    rw [coeff_det_had _ (fun i : Fin (d + 1) => X ^ (i : ℕ) * Hp p) (fun i : Fin (d + 1) => X ^ (i : ℕ) * Hp p'),
      coeff_det_had _ (fun i : Fin (d + 1) => X ^ (i : ℕ) * ∏ l, (mk fun k => x l ^ k : ℂ⟦X⟧))
        (fun i : Fin (d + 1) => X ^ (i : ℕ) * Hp p')]
    refine sum_congr rfl fun f hf => ?_
    rw [det_congr_H (n := n) (Hp p) _ (fun m hm => (hxH m (by omega)).symm) f (mem_AD.1 hf)]
  rw [e1, det_had_alphabet x hx, coeff_X_pow_mul]
  have hps : ∀ k : Fin d, ∑ i, x i ^ ((k : ℕ) + 1) = p k := by
    intro k
    have h := (IsE.prod univ fun l _ => IsE.geom (x l)).trunc' (Hp_isE p) d hxH (k + 1) (by omega)
    rw [map_sum, map_sum] at h
    simp only [coeff_mk, coeff_C_mul, coeff_X_pow] at h
    rw [sum_eq_single k (fun j _ hj => by
      rw [if_neg (fun e => hj (Fin.ext (by omega))), mul_zero]) (fun h => absurd (mem_univ k) h), if_pos rfl, mul_one] at h
    rw [← h]
    exact sum_congr rfl fun i _ => (if_neg (Nat.succ_ne_zero _)).symm
  congr 1
  simp only [Hp, map_prod, E_rescale]
  rw [prod_comm]
  refine prod_congr rfl fun k _ => ?_
  rw [E_prod, ← mul_sum, hps]
  congr 1; ring

end Hucht

namespace Hucht
open PowerSeries Finset

noncomputable def al : ℕ → ℝ
  | 0 => 1
  | (a + 1) => al a * (2 * a + 1) / (2 * a + 2)
noncomputable def be : ℕ → ℝ
  | 0 => 1 / 2
  | (b + 1) => be b * (2 * b + 3) / (2 * b + 2)
/-- the matrix entries at `q = 1` -/
noncomputable def xr (a b : ℕ) : ℝ :=
  2 * al a * be b * (a + 1 / 4) / ((a - b - 1 / 2) * (a + b + 1))

theorem half_ne (z : ℤ) : (z : ℝ) - 1 / 2 ≠ 0 := by
  intro h
  have : (2 * z : ℝ) = 1 := by linarith
  have : 2 * z = 1 := by exact_mod_cast this
  omega

theorem hne (a b : ℕ) (c : ℤ) : (a : ℝ) - b + c - 1 / 2 ≠ 0 := by
  have := half_ne ((a : ℤ) - b + c)
  push_cast at this; exact this

theorem R1s (a b : ℕ) : xr (a + 2) (b + 1) + xr a (b + 1)
    = xr (a + 1) (b + 2) + xr (a + 1) b - xr 0 (b + 1) * xr (a + 1) 0 := by
  simp only [xr, al, be]
  push_cast
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (a : ℝ) = b + c + 1 / 2 := ⟨a - b - 1 / 2, by ring⟩
  have h1 : c + 1 ≠ 0 := by have := hne a b 1; push_cast at this; convert this using 1; rw [hc]; ring
  have h2 : c - 1 ≠ 0 := by have := hne a b (-1); push_cast at this; convert this using 1; rw [hc]; ring
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha : (0 : ℝ) ≤ b + c + 1 / 2 := by rw [← hc]; exact Nat.cast_nonneg a
  rw [hc]
  rw [show (b : ℝ) + c + 1 / 2 + 2 - (b + 1) - 1 / 2 = c + 1 by ring,
    show (b : ℝ) + c + 1 / 2 - (b + 1) - 1 / 2 = c - 1 by ring,
    show (b : ℝ) + c + 1 / 2 + 1 - (b + 2) - 1 / 2 = c - 1 by ring,
    show (b : ℝ) + c + 1 / 2 + 1 - b - 1 / 2 = c + 1 by ring,
    show (b : ℝ) + c + 1 / 2 + 2 + (b + 1) + 1 = (2 * (2 * b + c) + 9) / 2 by ring,
    show (b : ℝ) + c + 1 / 2 + (b + 1) + 1 = (2 * (2 * b + c) + 5) / 2 by ring,
    show (b : ℝ) + c + 1 / 2 + 1 + (b + 2) + 1 = (2 * (2 * b + c) + 9) / 2 by ring,
    show (b : ℝ) + c + 1 / 2 + 1 + b + 1 = (2 * (2 * b + c) + 5) / 2 by ring,
    show (b : ℝ) + c + 1 / 2 + 1 - 0 - 1 / 2 = b + c + 1 by ring,
    show (b : ℝ) + c + 1 / 2 + 1 + 0 + 1 = (2 * (b + c) + 5) / 2 by ring,
    show 2 * ((b : ℝ) + c + 1 / 2) + 2 = 2 * (b + c) + 3 by ring,
    show 2 * ((b : ℝ) + c + 1 / 2 + 1) + 2 = 2 * (b + c) + 5 by ring,
    show (0 : ℝ) - (b + 1) - 1 / 2 = - ((2 * b + 3) / 2) by ring,
    show (0 : ℝ) + (b + 1) + 1 = b + 2 by ring]
  have p1 : 2 * (2 * (b : ℝ) + c) + 9 ≠ 0 := by intro h; linarith
  have p2 : 2 * (2 * (b : ℝ) + c) + 5 ≠ 0 := by intro h; linarith
  have p3 : (b : ℝ) + c + 1 ≠ 0 := by intro h; linarith
  have p4 : 2 * ((b : ℝ) + c) + 5 ≠ 0 := by intro h; linarith
  have p5 : 2 * ((b : ℝ) + c) + 3 ≠ 0 := by intro h; linarith
  have p6 : 2 * (b : ℝ) + 3 ≠ 0 := by positivity
  have p7 : (b : ℝ) + 2 ≠ 0 := by positivity
  have p9 : 2 * (b : ℝ) + 2 ≠ 0 := by positivity
  have p10 : 2 * ((b : ℝ) + 1) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem R1z (b : ℕ) : xr 1 (b + 1) = xr 0 (b + 2) + xr 0 b - xr 0 (b + 1) * xr 0 0 := by
  simp only [xr, al, be]
  push_cast
  rw [show (1 : ℝ) - (b + 1) - 1 / 2 = - ((2 * b + 1) / 2) by ring,
    show (0 : ℝ) - (b + 2) - 1 / 2 = - ((2 * b + 5) / 2) by ring,
    show (0 : ℝ) - (b + 1) - 1 / 2 = - ((2 * b + 3) / 2) by ring,
    show (0 : ℝ) - b - 1 / 2 = - ((2 * b + 1) / 2) by ring,
    show (1 : ℝ) + (b + 1) + 1 = b + 3 by ring, show (0 : ℝ) + (b + 1) + 1 = b + 2 by ring,
    show (0 : ℝ) + (b + 2) + 1 = b + 3 by ring, show (0 : ℝ) + b + 1 = b + 1 by ring]
  have p9 : 2 * (b : ℝ) + 2 ≠ 0 := by positivity
  have p10 : 2 * ((b : ℝ) + 1) + 2 ≠ 0 := by positivity
  have p1 : 2 * (b : ℝ) + 1 ≠ 0 := by positivity
  have p2 : 2 * (b : ℝ) + 5 ≠ 0 := by positivity
  have p3 : 2 * (b : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem R0s (a : ℕ) : xr (a + 2) 0 + xr a 0 = xr (a + 1) 1 - xr 0 0 * xr (a + 1) 0 := by
  simp only [xr, al, be]
  push_cast
  have h2 : 2 * (a : ℝ) - 1 ≠ 0 := by
    have := hne a 0 0; push_cast at this; intro h; apply this; linarith
  rw [show (a : ℝ) + 2 - 0 - 1 / 2 = (2 * a + 3) / 2 by ring,
    show (a : ℝ) - 0 - 1 / 2 = (2 * a - 1) / 2 by ring,
    show (a : ℝ) + 1 - 1 - 1 / 2 = (2 * a - 1) / 2 by ring,
    show (a : ℝ) + 1 - 0 - 1 / 2 = (2 * a + 1) / 2 by ring,
    show (a : ℝ) + 2 + 0 + 1 = a + 3 by ring, show (a : ℝ) + 0 + 1 = a + 1 by ring,
    show (a : ℝ) + 1 + 1 + 1 = a + 3 by ring, show (a : ℝ) + 1 + 0 + 1 = a + 2 by ring]
  have p7 : 2 * (a : ℝ) + 2 ≠ 0 := by positivity
  have p8 : 2 * ((a : ℝ) + 1) + 2 ≠ 0 := by positivity
  have p1 : 2 * (a : ℝ) + 1 ≠ 0 := by positivity
  have p3 : 2 * (a : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem R0z : xr 1 0 = xr 0 1 - xr 0 0 * xr 0 0 + 1 := by
  norm_num [xr, al, be]

/-- `c_b = 1 - ∑ x_{ab} X^{a+b+1}` -/
noncomputable def cs (b : ℕ) : ℂ⟦X⟧ := 1 - X ^ (b + 1) * PowerSeries.mk fun a => (xr a b : ℂ)

theorem cs_one : cs 1 = (1 + X ^ 2) * cs 0 + C (xr 0 0 : ℂ) * X * cs 0 := by
  have key : X * (PowerSeries.mk fun a => (xr a 1 : ℂ) : ℂ⟦X⟧) + X
      = (1 + X ^ 2) * (PowerSeries.mk fun a => (xr a 0 : ℂ)) + C (xr 0 0 : ℂ) * X * (PowerSeries.mk fun a => (xr a 0 : ℂ)) - C (xr 0 0 : ℂ) := by
    ext m
    rw [map_sub, map_add, map_add, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul]
    match m with
    | 0 => simp
    | 1 =>
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul']
      simp only [coeff_mk, coeff_X, coeff_C]
      have := congrArg (fun z : ℝ => (z : ℂ)) R0z
      push_cast at this
      norm_num
      rw [this]; ring
    | (j + 2) =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul]
      simp only [coeff_mk, coeff_X, coeff_C]
      have := congrArg (fun z : ℝ => (z : ℂ)) (R0s j)
      push_cast at this
      rw [if_neg (show ¬ j + 2 = 1 by omega)]
      norm_num
      linear_combination -this
  simp only [cs]
  linear_combination -X * key

theorem cs_two (b : ℕ) : cs (b + 2) = (1 + X ^ 2) * cs (b + 1) - X ^ 2 * cs b
    + C (xr 0 (b + 1) : ℂ) * X ^ (b + 2) * cs 0 := by
  have key : X * (PowerSeries.mk fun a => (xr a (b + 2) : ℂ) : ℂ⟦X⟧) + X * (PowerSeries.mk fun a => (xr a b : ℂ))
      = (1 + X ^ 2) * (PowerSeries.mk fun a => (xr a (b + 1) : ℂ))
        + C (xr 0 (b + 1) : ℂ) * X * (PowerSeries.mk fun a => (xr a 0 : ℂ)) - C (xr 0 (b + 1) : ℂ) := by
    ext m
    rw [map_sub, map_add, map_add, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul]
    match m with
    | 0 => simp
    | 1 =>
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul']
      simp only [coeff_mk, coeff_C]
      have := congrArg (fun z : ℝ => (z : ℂ)) (R1z b)
      push_cast at this
      norm_num
      rw [this]; ring
    | (j + 2) =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul]
      simp only [coeff_mk, coeff_C]
      have := congrArg (fun z : ℝ => (z : ℂ)) (R1s j b)
      push_cast at this
      norm_num
      linear_combination -this
  simp only [cs]
  rw [show b + 2 + 1 = (b + 2) + 1 from rfl]
  linear_combination (-X ^ (b + 2)) * key

/-- homogenization -/
noncomputable def HH (n : ℕ) (Q : Polynomial ℂ) : ℂ⟦X⟧ :=
  ∑ k ∈ range (n + 1), C (Q.coeff k) * (1 + X ^ 2) ^ k * X ^ (n - k)

theorem HH_add (n : ℕ) (P Q : Polynomial ℂ) : HH n (P + Q) = HH n P + HH n Q := by
  simp only [HH, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [Polynomial.coeff_add, map_add]; ring

theorem HH_sub (n : ℕ) (P Q : Polynomial ℂ) : HH n (P - Q) = HH n P - HH n Q := by
  simp only [HH, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [Polynomial.coeff_sub, map_sub]; ring

theorem HH_X (n : ℕ) (Q : Polynomial ℂ) : HH (n + 1) (Polynomial.X * Q) = (1 + X ^ 2) * HH n Q := by
  rw [HH, sum_range_succ', HH, mul_sum]
  simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, map_zero, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_add_right]; ring

theorem HH_succ (n : ℕ) (Q : Polynomial ℂ) (h : Q.natDegree ≤ n) : HH (n + 1) Q = X * HH n Q := by
  rw [HH, sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), HH, mul_sum]
  simp only [map_zero, zero_mul, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [show n + 1 - k = (n - k) + 1 by omega]; ring

theorem HH_C (n : ℕ) (c : ℂ) : HH n (Polynomial.C c) = C c * X ^ n := by
  rw [HH, sum_range_succ']
  simp [Polynomial.coeff_C]

theorem cs_poly (b : ℕ) : ∃ Q : Polynomial ℂ, Q.natDegree = b ∧ Q.Monic ∧ cs b = cs 0 * HH b Q := by
  have key : ∀ b : ℕ, (∃ Q : Polynomial ℂ, Q.natDegree = b ∧ Q.Monic ∧ cs b = cs 0 * HH b Q) ∧
      (∃ Q : Polynomial ℂ, Q.natDegree = b + 1 ∧ Q.Monic ∧ cs (b + 1) = cs 0 * HH (b + 1) Q) := by
    intro b
    induction b with
    | zero =>
      refine ⟨⟨1, by simp, Polynomial.monic_one, by simp [HH]⟩, ⟨Polynomial.X + Polynomial.C (xr 0 0 : ℂ),
        by simp, Polynomial.monic_X_add_C _, ?_⟩⟩
      rw [zero_add, cs_one, HH_add, HH_C]
      have := HH_X 0 1
      rw [mul_one, zero_add] at this
      rw [this]; simp [HH]; ring
    | succ b ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨⟨P, hP, hPm, hPe⟩, ⟨Q, hQ, hQm, hQe⟩⟩ := ih
      have hd1 : (Polynomial.X * Q).natDegree = b + 2 := by
        rw [Polynomial.natDegree_X_mul hQm.ne_zero, hQ]
      have hXm : (Polynomial.X * Q).Monic := Polynomial.monic_X.mul hQm
      have hlt : (P - Polynomial.C (xr 0 (b + 1) : ℂ)).degree < (Polynomial.X * Q).degree := by
        rw [Polynomial.degree_eq_natDegree hXm.ne_zero, hd1]
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hP]; exact_mod_cast (by omega)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega))
      have e : cs (b + 2) = cs 0 * HH (b + 2) (Polynomial.X * Q - (P - Polynomial.C (xr 0 (b + 1) : ℂ))) := by
        rw [HH_sub, HH_sub, HH_C, HH_X, HH_succ (b + 1) P (by omega), HH_succ b P (by omega), cs_two, hPe, hQe]
        ring
      refine ⟨_, ?_, hXm.sub_of_left hlt, e⟩
      apply Polynomial.natDegree_eq_of_degree_eq_some
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_eq_natDegree hXm.ne_zero, hd1]
  exact (key b).1

/-- the Maya column -/
noncomputable def ws (r : ℕ) (b : Fin r) : ℂ⟦X⟧ := X ^ (r - 1 - (b : ℕ)) * cs b

theorem det_ws {r : ℕ} (u : Fin r → ℂ) :
    (Matrix.of fun i j => rescale (u i) (ws r j)).det
      = (∏ i, rescale (u i) (cs 0)) * ∏ i : Fin r, ∏ j ∈ Ioi i,
          ((1 + (C (u j) * X) ^ 2) * (C (u i) * X) - (1 + (C (u i) * X) ^ 2) * (C (u j) * X)) := by
  choose Q hQd hQm hQe using fun b : Fin r => cs_poly b
  have hw : ∀ b : Fin r, ws r b = cs 0 * ∑ k : Fin r, C ((Q b).coeff k) * ((1 + X ^ 2) ^ (k : ℕ) * X ^ (r - 1 - (k : ℕ))) := by
    intro b
    rw [ws, hQe, HH, mul_left_comm]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => C ((Q b).coeff k) * ((1 + X ^ 2) ^ k * X ^ (r - 1 - k) : ℂ⟦X⟧)) r, mul_sum]
    refine Eq.trans ?_ (sum_subset (s₁ := range ((b : ℕ) + 1)) (by intro k; simp only [mem_range]; have := b.2; omega) ?_)
    · refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      have hb := b.2
      rw [show r - 1 - k = (r - 1 - b) + (b - k) by omega, pow_add]; ring
    · intro k _ hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt]; · simp
      rw [hQd]; simp only [mem_range] at hk; omega
  let B : Matrix (Fin r) (Fin r) ℂ⟦X⟧ := Matrix.of fun b k => C ((Q b).coeff k)
  have hB : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine prod_eq_one fun i _ => ?_
      have := (hQm i).coeff_natDegree
      rw [hQd] at this
      simp only [B, Matrix.of_apply, this, map_one]
    · intro i j hij
      simp only [B, Matrix.of_apply]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
      rw [hQd]; exact hij
  have hM : (Matrix.of fun i j => rescale (u i) (ws r j))
      = Matrix.of fun i j => rescale (u i) (cs 0) *
        (Matrix.projVandermonde (fun i => 1 + (C (u i) * X) ^ 2) (fun i => C (u i) * X) * B.transpose : Matrix (Fin r) (Fin r) ℂ⟦X⟧) i j := by
    ext1 i j
    simp only [Matrix.of_apply]
    rw [hw, map_mul, map_sum, Matrix.mul_apply]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.projVandermonde_apply, Matrix.transpose_apply]
    simp only [map_mul, map_pow, map_add, map_one, rescale_X, B, Matrix.of_apply, Fin.val_rev]
    rw [show rescale (u i) (C ((Q j).coeff k)) = C ((Q j).coeff k) by ext m; simp only [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]]
    rw [show r - (k + 1) = r - 1 - (k : ℕ) by omega]
    ring
  rw [hM, Matrix.det_mul_column, Matrix.det_mul, Matrix.det_transpose, hB, mul_one, Matrix.det_projVandermonde]

end Hucht

namespace Hucht
open PowerSeries Finset

/-! ### The logarithmic derivative of the column generating function -/

noncomputable def gam (m : ℕ) : ℂ := if m = 0 then 0 else if 2 ∣ m then -(3 / 2) else 1 / 2

theorem gam_eq : (1 - X ^ 2) * (PowerSeries.mk gam : ℂ⟦X⟧) = C (1 / 2 : ℂ) * X - C (3 / 2 : ℂ) * X ^ 2 := by
  ext m
  rw [sub_mul, one_mul, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
  simp only [coeff_mk, coeff_X, coeff_X_pow]
  match m with
  | 0 => simp [gam]
  | 1 => simp [gam]
  | 2 => simp [gam]
  | (j + 3) =>
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [gam]
    rw [show j + 3 - 2 = j + 1 by omega, if_neg (show ¬ j + 3 = 0 by omega), if_neg (show ¬ j + 1 = 0 by omega)]
    have : (2 ∣ j + 3) ↔ (2 ∣ j + 1) := by omega
    simp only [this, sub_self, mul_zero]

theorem xr0_step (a : ℕ) : xr (a + 1) 0
    = xr a 0 * ((4 * a + 5) * (2 * a - 1) / ((4 * a + 1) * (2 * (a + 2)))) := by
  simp only [xr, al, be]
  push_cast
  have h2 : 2 * (a : ℝ) - 1 ≠ 0 := by
    have := hne a 0 0; push_cast at this; intro h; apply this; linarith
  rw [show (a : ℝ) - 0 - 1 / 2 = (2 * a - 1) / 2 by ring,
    show (a : ℝ) + 1 - 0 - 1 / 2 = (2 * a + 1) / 2 by ring,
    show (a : ℝ) + 0 + 1 = a + 1 by ring,
    show (a : ℝ) + 1 + 0 + 1 = a + 2 by ring, show (a : ℝ) + 1 / 4 = (4 * a + 1) / 4 by ring,
    show (a : ℝ) + 1 + 1 / 4 = (4 * a + 5) / 4 by ring, show 2 * (a : ℝ) + 2 = 2 * (a + 1) by ring]
  have p1 : 2 * (a : ℝ) + 1 ≠ 0 := by positivity
  have p2 : 4 * (a : ℝ) + 1 ≠ 0 := by positivity
  have p3 : (a : ℝ) + 1 ≠ 0 := by positivity
  have p4 : (a : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  try ring

theorem xr0_rec (a : ℕ) : ((a : ℝ) + 3) * xr (a + 2) 0 - ((a : ℝ) + 1) * xr a 0
    = 1 / 2 * xr (a + 1) 0 - 3 / 2 * xr a 0 := by
  rw [show a + 2 = (a + 1) + 1 from rfl, xr0_step (a + 1), xr0_step a]
  push_cast
  rw [show (a : ℝ) + 1 + 2 = a + 3 by ring, show 4 * ((a : ℝ) + 1) + 1 = 4 * a + 5 by ring]
  have p1 : 4 * (a : ℝ) + 5 ≠ 0 := by positivity
  have p2 : 4 * (a : ℝ) + 1 ≠ 0 := by positivity
  have p3 : (a : ℝ) + 3 ≠ 0 := by positivity
  have p4 : (a : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem cs0_coeff (m : ℕ) : coeff (m + 1) (cs 0) = -(xr m 0 : ℂ) := by
  rw [cs, map_sub, zero_add, pow_one, coeff_succ_X_mul, coeff_mk, coeff_one, if_neg (by omega)]; ring

theorem cs0_coeff0 : coeff 0 (cs 0) = 1 := by
  rw [cs, map_sub, zero_add, pow_one]; simp

theorem cs0_isE : IsE (PowerSeries.mk gam) (cs 0) := by
  rw [IsE.iff]
  refine ⟨cs0_coeff0, ?_⟩
  have hne : (1 - X ^ 2 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [coeff_X_pow] at this
  apply mul_left_cancel₀ hne
  rw [show (1 - X ^ 2 : ℂ⟦X⟧) * (PowerSeries.mk gam * cs 0) = ((1 - X ^ 2) * PowerSeries.mk gam) * cs 0 by ring, gam_eq]
  ext m
  rw [sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_sub, map_sub, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul', xd]
  match m with
  | 0 => simp
  | 1 =>
    have c1 : coeff 1 (cs 0) = -(xr 0 0 : ℂ) := cs0_coeff 0
    have x1 : coeff 1 (X * cs 0) = 1 := (coeff_succ_X_mul 0 (cs 0)).trans cs0_coeff0
    rw [c1, x1]
    norm_num [xr, al, be]
  | 2 =>
    have c1 : coeff 1 (cs 0) = -(xr 0 0 : ℂ) := cs0_coeff 0
    have c2 : coeff 2 (cs 0) = -(xr 1 0 : ℂ) := cs0_coeff 1
    have x1 : coeff 2 (X * cs 0) = -(xr 0 0 : ℂ) := (coeff_succ_X_mul 1 (cs 0)).trans c1
    have c0 := cs0_coeff0
    rw [c2, x1, if_pos le_rfl, if_pos le_rfl, Nat.sub_self, c0, coeff_zero_X_mul]
    norm_num [xr, al, be]
  | (j + 3) =>
    rw [show j + 3 = (j + 2) + 1 from rfl, coeff_succ_X_mul, if_pos (by omega), if_pos (by omega),
      show j + 2 + 1 - 2 = j + 1 by omega, xd, cs0_coeff, cs0_coeff, show j + 2 = (j + 1) + 1 from rfl, cs0_coeff]
    have := congrArg (fun z : ℝ => (z : ℂ)) (xr0_rec j)
    push_cast at this ⊢
    rw [show j + 1 + 1 = j + 2 from rfl]
    linear_combination -this

theorem pair_isE (c : ℂ) : IsE (-(C 2 * PowerSeries.expand 2 two_ne_zero
    (PowerSeries.mk fun m => if m = 0 then 0 else c ^ m))) (1 - C c * X ^ 2) := by
  have h1 : IsE (-(PowerSeries.mk fun m => if m = 0 then 0 else c ^ m)) (1 - C c * X) := by
    rw [IsE.iff]
    refine ⟨by simp, ?_⟩
    have hA : (PowerSeries.mk fun m => if m = 0 then 0 else c ^ m : ℂ⟦X⟧) = (PowerSeries.mk fun m => c ^ m) - 1 := by
      ext m; simp only [coeff_mk, map_sub, coeff_one]; split_ifs with h <;> simp [h]
    rw [hA]
    simp only [map_sub, Derivation.map_one_eq_zero, smul_eq_mul, Derivation.leibniz, derivative_C, derivative_X]
    linear_combination geom_mul c
  have h2 := h1.expand 2 two_ne_zero
  convert h2 using 1
  · rw [map_neg]; push_cast; ring
  · rw [map_sub, map_one, map_mul, PowerSeries.expand_C, PowerSeries.expand_X]

theorem sq_sum {r : ℕ} (a : Fin r → ℂ) :
    (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ i, ∑ j ∈ Ioi i, a i * a j := by
  have h1 : (∑ i, a i) ^ 2 = ∑ i, ∑ j, a i * a j := by rw [sq, sum_mul_sum]
  have h2 : ∀ i, ∑ j, a i * a j = ∑ j ∈ Iio i, a i * a j + (a i ^ 2 + ∑ j ∈ Ioi i, a i * a j) := by
    intro i
    have e : (univ : Finset (Fin r)) = Iio i ∪ ({i} ∪ Ioi i) := by
      ext j; simp only [mem_univ, mem_union, mem_Iio, mem_singleton, mem_Ioi, true_iff]
      rcases lt_trichotomy j i with h | h | h <;> simp [h]
    rw [e, sum_union, sum_union]
    · simp [sq]
    · rw [disjoint_left]; simp
    · rw [disjoint_left]; intro j hj; simp only [mem_Iio] at hj
      simp only [mem_union, mem_singleton, mem_Ioi, not_or, not_lt]; exact ⟨hj.ne, hj.le⟩
  have h3 : ∑ i, ∑ j ∈ Iio i, a i * a j = ∑ i, ∑ j ∈ Ioi i, a i * a j := by
    rw [sum_comm' (t' := univ) (s' := fun j => Ioi j) (by intro i j; simp)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, sum_congr rfl fun i _ => h2 i, sum_add_distrib, sum_add_distrib, h3]; ring

/-- generating function of the determinants -/
noncomputable def Psi {r : ℕ} (u : Fin r → ℂ) : ℂ⟦X⟧ :=
  (∏ i, rescale (u i) (cs 0)) * ∏ i : Fin r, ∏ j ∈ Ioi i, (1 - C (u i * u j) * X ^ 2)

noncomputable def NN (k : ℕ) : ℂ := (1 / 2) * (-1) ^ k

theorem NN_sq (k : ℕ) : NN k ^ 2 = 1 / 4 := by
  rw [NN, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

/-- the Gaussian factor -/
noncomputable def GG (k : ℕ) (p : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.expand (k + 1) k.succ_ne_zero (mu ((k : ℂ) + 1) (NN k) (p / ((k : ℂ) + 1)))

theorem GG_isE (k : ℕ) (p : ℂ) :
    IsE (C (NN k * p) * X ^ (k + 1) - C (p ^ 2) * X ^ (2 * (k + 1))) (GG k p) := by
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have := (mu_isE ((k : ℂ) + 1) (NN k) (p / ((k : ℂ) + 1))).expand (k + 1) k.succ_ne_zero
  unfold GG
  convert this using 1
  rw [map_sub, map_mul (PowerSeries.expand (k + 1) k.succ_ne_zero), map_mul (PowerSeries.expand (k + 1) k.succ_ne_zero),
    map_pow (PowerSeries.expand (k + 1) k.succ_ne_zero), PowerSeries.expand_C, PowerSeries.expand_C, PowerSeries.expand_X]
  have a1 : C ((k + 1 : ℕ) : ℂ) * C (NN k * (p / ((k : ℂ) + 1))) = (C (NN k * p) : ℂ⟦X⟧) := by
    rw [← map_mul]; congr 1; push_cast; field_simp
  have a2 : C ((k + 1 : ℕ) : ℂ) * C (((k : ℂ) + 1) * (p / ((k : ℂ) + 1)) ^ 2) = (C (p ^ 2) : ℂ⟦X⟧) := by
    rw [← map_mul]; congr 1; push_cast; field_simp
  linear_combination (-X ^ (k + 1)) * a1 + X ^ (2 * (k + 1)) * a2

theorem gauss_eq_Psi {d r : ℕ} (u : Fin r → ℂ) : ∀ m ≤ d,
    coeff m (∏ k : Fin d, GG k (∑ i, u i ^ ((k : ℕ) + 1))) = coeff m (Psi u) := by
  have hG := IsE.prod univ fun (k : Fin d) _ => GG_isE k (∑ i, u i ^ ((k : ℕ) + 1))
  have hP : IsE _ (Psi u) := (IsE.prod univ fun i _ => cs0_isE.rescale (u i)).mul
    (IsE.prod univ fun (i : Fin r) _ => IsE.prod (Ioi i) fun j _ => pair_isE (u i * u j))
  refine hG.trunc hP d ?_
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · rw [hG.zero, hP.zero]
  simp only [map_sum, map_add, map_sub, map_neg, coeff_C_mul, coeff_rescale, coeff_mk, coeff_X_pow,
    PowerSeries.coeff_expand]
  rw [sum_sub_distrib]
  have e1 : ∑ k : Fin d, NN k * (∑ i, u i ^ ((k : ℕ) + 1)) * (if m = (k : ℕ) + 1 then 1 else 0)
      = NN (m - 1) * ∑ i, u i ^ m := by
    rw [sum_eq_single ⟨m - 1, by omega⟩]
    · simp only; rw [if_pos (by omega), Nat.sub_add_cancel hp, mul_one]
    · intro k _ hk
      rw [if_neg, mul_zero]
      intro h; apply hk; ext; simp; omega
    · intro h; exact absurd (mem_univ _) h
  rw [e1]
  by_cases h2 : 2 ∣ m
  · obtain ⟨j, rfl⟩ := h2
    have e2 : ∑ k : Fin d, (∑ i, u i ^ ((k : ℕ) + 1)) ^ 2 * (if 2 * j = 2 * ((k : ℕ) + 1) then 1 else 0)
        = (∑ i, u i ^ j) ^ 2 := by
      rw [sum_eq_single ⟨j - 1, by omega⟩]
      · simp only; rw [if_pos (by omega), show j - 1 + 1 = j by omega, mul_one]
      · intro k _ hk
        rw [if_neg, mul_zero]
        intro h; apply hk; ext; simp; omega
      · intro h; exact absurd (mem_univ _) h
    rw [e2, sq_sum]
    have hN : NN (2 * j - 1) = -(1 / 2) := by
      rw [NN, Odd.neg_one_pow (by exact ⟨j - 1, by omega⟩)]; ring
    have hg : gam (2 * j) = -(3 / 2) := by
      rw [gam, if_neg (by omega), if_pos (Dvd.intro _ rfl)]
    rw [hN, hg]
    simp only [Dvd.intro _ rfl, if_true, Nat.mul_div_cancel_left j two_pos, if_neg (show ¬ j = 0 by omega),
      dvd_mul_right, mul_pow, ← mul_sum, ← sum_mul, ← pow_mul, mul_comm j 2, sum_neg_distrib]
    ring
  · have e2 : ∑ k : Fin d, (∑ i, u i ^ ((k : ℕ) + 1)) ^ 2 * (if m = 2 * ((k : ℕ) + 1) then (1 : ℂ) else 0) = 0 := by
      refine sum_eq_zero fun k _ => ?_
      rw [if_neg, mul_zero]; intro h; exact h2 ⟨_, h⟩
    have hN : NN (m - 1) = 1 / 2 := by
      rw [NN, Even.neg_one_pow (by rw [Nat.even_iff]; omega)]; ring
    have hg : gam m = 1 / 2 := by
      rw [gam, if_neg (by omega), if_neg h2]
    rw [e2, hN, hg]
    simp only [if_neg h2, mul_zero, neg_zero, sum_const_zero, add_zero, sub_zero, ← sum_mul]
    ring

end Hucht

namespace Hucht
open PowerSeries Finset

theorem exists_weights (d : ℕ) (k N : ℂ) : ∃ c : Fin (d + 1) → ℂ, ∀ j ≤ d,
    ∑ a, c a * ((a : ℕ) : ℂ) ^ j = (j.factorial : ℂ) * eta k N j := by
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.vandermonde fun a => ((a : ℕ) : ℂ)
  have hV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.2 fun a b h => Fin.ext (by exact_mod_cast h)
  let t : Fin (d + 1) → ℂ := fun j => ((j : ℕ).factorial : ℂ) * eta k N j
  refine ⟨Matrix.vecMul t V⁻¹, fun j hj => ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul t V⁻¹) V = t := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
  have := congrFun h ⟨j, by omega⟩
  simpa [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply, t] using this

/-- quadrature weights reproducing the Gaussian moments -/
noncomputable def wt (d : ℕ) (k : ℕ) : Fin (d + 1) → ℂ :=
  Classical.choose (exists_weights d ((k : ℂ) + 1) (NN k))

theorem wt_spec (d k : ℕ) : ∀ j ≤ d, ∑ a, wt d k a * ((a : ℕ) : ℂ) ^ j
    = (j.factorial : ℂ) * eta ((k : ℂ) + 1) (NN k) j :=
  Classical.choose_spec (exists_weights d ((k : ℂ) + 1) (NN k))

/-- nodes -/
def nd {d : ℕ} (α : Fin d → Fin (d + 1)) : Fin d → ℂ := fun k => ((α k : ℕ) : ℂ)

noncomputable def WT {d : ℕ} (α : Fin d → Fin (d + 1)) : ℂ := ∏ k : Fin d, wt d k (α k)

theorem L_prod {d : ℕ} (G : Fin d → Fin (d + 1) → ℂ⟦X⟧) :
    ∑ α : Fin d → Fin (d + 1), C (WT α) * ∏ k, G k (α k) = ∏ k : Fin d, ∑ a, C (wt d k a) * G k a := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun α _ => ?_
  rw [WT, map_prod, ← prod_mul_distrib]

theorem L_E (d : ℕ) (k : ℕ) (p : ℂ) : ∀ m ≤ d,
    coeff m (∑ a, C (wt d k a) * E k (((a : ℕ) : ℂ) * (p / ((k : ℂ) + 1)))) = coeff m (GG k p) := by
  intro m hm
  rw [map_sum, GG, PowerSeries.coeff_expand]
  simp only [coeff_C_mul, E, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ k.succ_pos]
    have hj : j ≤ d := le_trans (Nat.le_mul_of_pos_left j k.succ_pos) hm
    simp only [ex, mu, coeff_mk, mul_pow]
    have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have := wt_spec d k j hj
    calc _ = (∑ a, wt d k a * ((a : ℕ) : ℂ) ^ j) * ((p / ((k : ℂ) + 1)) ^ j / j.factorial) := by
          rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [this]; field_simp
  · simp

theorem poly_ext {r N : ℕ} (c c' : (Fin r → ℕ) → ℂ)
    (h : ∀ u : Fin r → ℂ, ∑ f ∈ AD r N, (∏ i, u i ^ f i) * c f = ∑ f ∈ AD r N, (∏ i, u i ^ f i) * c' f) :
    ∀ f ∈ AD r N, c f = c' f := by
  let P : ((Fin r → ℕ) → ℂ) → MvPolynomial (Fin r) ℂ := fun c =>
    ∑ f ∈ AD r N, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (c f)
  have hP : P c = P c' := by
    apply MvPolynomial.funext
    intro u
    have e : ∀ c, MvPolynomial.eval u (P c) = ∑ f ∈ AD r N, (∏ i, u i ^ f i) * c f := by
      intro c
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      refine sum_congr rfl fun f _ => ?_
      rw [mul_comm, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      rfl
    rw [e, e, h]
  intro f hf
  have e : ∀ c, MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm f) (P c) = c f := by
    intro c
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
    rw [sum_ite_eq' (AD r N) f, if_pos hf]
  rw [← e c, ← e c', hP]

noncomputable def epsi (r : ℕ) : ℂ := ∏ i : Fin r, ∏ _j ∈ Ioi i, (-1 : ℂ)

theorem epsi_sq (r : ℕ) : epsi r * epsi r = 1 := by
  simp only [epsi, ← prod_mul_distrib]; norm_num

/-- vandermonde determinant, scaled -/
theorem det_vand_scaled {r : ℕ} (u : Fin r → ℂ) (G : ℂ⟦X⟧) :
    (Matrix.of fun i j : Fin r => rescale (u i) (X ^ (j : ℕ) * G)).det
      = X ^ (∑ i : Fin r, (i : ℕ)) * (C (Matrix.vandermonde u).det * ∏ i, rescale (u i) G) := by
  have e4 : (Matrix.of fun i j : Fin r => rescale (u i) G * (C (u i ^ (j : ℕ)) * X ^ (j : ℕ))).det
      = (∏ i, rescale (u i) G) * ((∏ j : Fin r, X ^ (j : ℕ)) * C (Matrix.vandermonde u).det) := by
    rw [RingHom.map_det, ← Matrix.det_mul_row, ← Matrix.det_mul_column]
    congr 1
    ext1 i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    ring
  have hm : (Matrix.of fun i j : Fin r => rescale (u i) (X ^ (j : ℕ) * G))
      = Matrix.of fun i j : Fin r => rescale (u i) G * (C (u i ^ (j : ℕ)) * X ^ (j : ℕ)) := by
    ext1 i j
    simp only [Matrix.of_apply]
    rw [map_mul, map_pow, rescale_X, mul_pow, ← map_pow]; ring
  rw [hm, e4, prod_pow_eq_pow_sum]; ring

theorem det_ws' {r : ℕ} (u : Fin r → ℂ) :
    (Matrix.of fun i j => rescale (u i) (ws r j)).det
      = X ^ (∑ i : Fin r, (i : ℕ)) * (C (epsi r * (Matrix.vandermonde u).det) * Psi u) := by
  have hv : X ^ (∑ i : Fin r, (i : ℕ)) * C (Matrix.vandermonde u).det
      = ∏ i : Fin r, ∏ j ∈ Ioi i, (X * C (u j - u i) : ℂ⟦X⟧) := by
    have h1 := det_vand_scaled u 1
    simp only [map_one, prod_const_one, mul_one] at h1
    rw [← h1]
    have : (Matrix.of fun i j : Fin r => rescale (u i) (X ^ (j : ℕ))) = Matrix.vandermonde (fun i => C (u i) * X) := by
      ext1 i j
      rw [Matrix.vandermonde_apply, Matrix.of_apply, map_pow, rescale_X]
    rw [this, Matrix.det_vandermonde]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [map_sub]; ring
  rw [det_ws, Psi, map_mul]
  have : ∏ i : Fin r, ∏ j ∈ Ioi i,
          ((1 + (C (u j) * X) ^ 2) * (C (u i) * X) - (1 + (C (u i) * X) ^ 2) * (C (u j) * X))
      = C (epsi r) * (X ^ (∑ i : Fin r, (i : ℕ)) * C (Matrix.vandermonde u).det)
        * ∏ i : Fin r, ∏ j ∈ Ioi i, (1 - C (u i * u j) * X ^ 2) := by
    rw [hv, epsi, map_prod]
    simp only [map_prod]
    simp only [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [map_sub, map_mul, map_neg, map_one]; ring
  rw [this]; ring

/-- The Gaussian average of a Jacobi-Trudi determinant is a minor of `w`. -/
theorem L_det {d n : ℕ} (hn : n ≤ d) (f : Fin (d + 1) → ℕ)
    (hf : f ∈ AD (d + 1) (n + ∑ i : Fin (d + 1), (i : ℕ))) :
    ∑ α : Fin d → Fin (d + 1), WT α * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det
      = epsi (d + 1) * (Matrix.of fun i j => coeff (f i) (ws (d + 1) j)).det := by
  refine poly_ext (N := n + ∑ i : Fin (d + 1), (i : ℕ))
    (fun f => ∑ α : Fin d → Fin (d + 1), WT α * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det)
    (fun f => epsi (d + 1) * (Matrix.of fun i j => coeff (f i) (ws (d + 1) j)).det) ?_ f hf
  intro u
  have e1 : ∑ f ∈ AD (d + 1) (n + ∑ i : Fin (d + 1), (i : ℕ)), (∏ i, u i ^ f i) *
      ∑ α : Fin d → Fin (d + 1), WT α * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det
      = (Matrix.vandermonde u).det * coeff n (Psi u) := by
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ α : Fin d → Fin (d + 1), ∑ f ∈ AD (d + 1) (n + ∑ i : Fin (d + 1), (i : ℕ)), (∏ i, u i ^ f i) *
        (WT α * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det)
        = (Matrix.vandermonde u).det * coeff n (C (WT α) * ∏ i, rescale (u i) (Hp (nd α))) := by
      intro α
      have h := coeff_det_rescale (n + ∑ i : Fin (d + 1), (i : ℕ)) u (fun j : Fin (d + 1) => X ^ (j : ℕ) * Hp (nd α))
      rw [det_vand_scaled, coeff_X_pow_mul, coeff_C_mul] at h
      rw [coeff_C_mul, mul_left_comm, h, mul_sum]
      exact sum_congr rfl fun f _ => by ring
    rw [sum_congr rfl fun α _ => this α, ← mul_sum, ← map_sum]
    congr 1
    have h2 : ∀ α : Fin d → Fin (d + 1), ∏ i, rescale (u i) (Hp (nd α))
        = ∏ k : Fin d, E k (((α k : ℕ) : ℂ) * ((∑ i, u i ^ ((k : ℕ) + 1)) / ((k : ℂ) + 1))) := by
      intro α
      simp only [Hp, map_prod, E_rescale]
      rw [prod_comm]
      refine prod_congr rfl fun k _ => ?_
      rw [E_prod, ← mul_sum]; congr 1; rw [nd]; ring
    simp only [h2]
    rw [L_prod fun k a => E k (((a : ℕ) : ℂ) * ((∑ i, u i ^ ((k : ℕ) + 1)) / ((k : ℂ) + 1)))]
    refine (coeff_prod_congr univ (fun (k : Fin d) _ => L_E d k (∑ i, u i ^ ((k : ℕ) + 1))) n hn).trans ?_
    exact gauss_eq_Psi u n hn
  have e2 : ∑ f ∈ AD (d + 1) (n + ∑ i : Fin (d + 1), (i : ℕ)), (∏ i, u i ^ f i) *
      (epsi (d + 1) * (Matrix.of fun i j => coeff (f i) (ws (d + 1) j)).det)
      = (Matrix.vandermonde u).det * coeff n (Psi u) := by
    have h := coeff_det_rescale (n + ∑ i : Fin (d + 1), (i : ℕ)) u (ws (d + 1))
    rw [det_ws', coeff_X_pow_mul, coeff_C_mul] at h
    have h' := congrArg (epsi (d + 1) * ·) h
    simp only [mul_sum] at h'
    rw [← mul_assoc, ← mul_assoc, epsi_sq, one_mul] at h'
    rw [h']
    exact sum_congr rfl fun f _ => by ring
  simp only [e1, e2]

theorem core {d n : ℕ} (hn : n ≤ d) :
    coeff (n + ∑ i : Fin (d + 1), (i : ℕ)) (Matrix.of fun i j => had (ws (d + 1) i) (ws (d + 1) j)).det
      = coeff n (∏ k : Fin d, PowerSeries.expand ((k : ℕ) + 1) (k : ℕ).succ_ne_zero (meh ((k : ℂ) + 1) (NN k))) := by
  have hfac : ((d + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (d + 1).factorial_ne_zero
  apply mul_left_cancel₀ hfac
  rw [coeff_det_had]
  have e1 : ∀ f ∈ AD (d + 1) (n + ∑ i : Fin (d + 1), (i : ℕ)),
      (Matrix.of fun i j => coeff (f i) (ws (d + 1) j)).det * (Matrix.of fun i j => coeff (f i) (ws (d + 1) j)).det
      = ∑ α : Fin d → Fin (d + 1), ∑ β : Fin d → Fin (d + 1), WT α * WT β *
        ((Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det
        * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd β))).det) := by
    intro f hf
    have h := L_det hn f hf
    have : (∑ α : Fin d → Fin (d + 1), WT α * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det)
      * (∑ α : Fin d → Fin (d + 1), WT α * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det)
      = (Matrix.of fun i j => coeff (f i) (ws (d + 1) j)).det * (Matrix.of fun i j => coeff (f i) (ws (d + 1) j)).det := by
      rw [h, mul_mul_mul_comm, epsi_sq, one_mul]
    rw [← this, sum_mul_sum]
    exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ α β : Fin d → Fin (d + 1), ∑ f ∈ AD (d + 1) (n + ∑ i : Fin (d + 1), (i : ℕ)), WT α * WT β *
        ((Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd α))).det
        * (Matrix.of fun i j : Fin (d + 1) => coeff (f i) (X ^ (j : ℕ) * Hp (nd β))).det)
      = ((d + 1).factorial : ℂ) * coeff n (C (WT α) * (C (WT β) * ∏ k : Fin d, E k (nd α k * nd β k / ((k : ℂ) + 1)))) := by
    intro α β
    rw [← mul_sum, ← coeff_det_had _ (fun j : Fin (d + 1) => X ^ (j : ℕ) * Hp (nd α))
      (fun j : Fin (d + 1) => X ^ (j : ℕ) * Hp (nd β)), F1 hn, coeff_C_mul, coeff_C_mul]
    ring
  rw [sum_congr rfl fun α _ => sum_comm]
  simp only [e2]
  simp only [← mul_sum, ← map_sum]
  congr 1
  have e3 : ∀ α : Fin d → Fin (d + 1), ∑ β : Fin d → Fin (d + 1), C (WT β) * ∏ k : Fin d, E k (nd α k * nd β k / ((k : ℂ) + 1))
      = ∏ k : Fin d, (fun (k : Fin d) (a : Fin (d + 1)) => ∑ b, C (wt d k b) * E k (((a : ℕ) : ℂ) * ((b : ℕ) : ℂ) / ((k : ℂ) + 1))) k (α k) := by
    intro α
    exact L_prod fun k b => E k (nd α k * ((b : ℕ) : ℂ) / ((k : ℂ) + 1))
  simp only [e3]
  rw [L_prod fun (k : Fin d) (a : Fin (d + 1)) => ∑ b, C (wt d k b) * E k (((a : ℕ) : ℂ) * ((b : ℕ) : ℂ) / ((k : ℂ) + 1))]
  refine coeff_prod_congr univ (fun k _ => ?_) n hn
  intro m hm
  simp only [map_sum, coeff_C_mul, E, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (k : ℕ).succ_pos]
    have hj : j ≤ d := le_trans (Nat.le_mul_of_pos_left j (k : ℕ).succ_pos) hm
    simp only [ex, meh, coeff_mk, mul_pow, div_pow]
    have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (k : ℕ).succ_ne_zero
    have := wt_spec d k j hj
    calc _ = (∑ a, wt d k a * ((a : ℕ) : ℂ) ^ j) * (∑ a, wt d k a * ((a : ℕ) : ℂ) ^ j) / (((k : ℂ) + 1) ^ j * j.factorial) := by
          rw [sum_mul_sum, sum_div]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum, sum_div]; exact sum_congr rfl fun b _ => by field_simp
      _ = _ := by rw [this]; field_simp
  · simp

end Hucht

namespace Hucht
open PowerSeries Finset

/-- log-derivative coefficients of the Mehler factor -/
noncomputable def mA (k : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun j => if j = 0 then 0 else
  (-1) ^ (j + 1) * (j : ℂ) / (4 * k) + if 2 ∣ j then 1 else 0

theorem mA_eq (k : ℂ) : (1 + X) * (1 - X ^ 2) * mA k = C (1 / (4 * k)) * X * (1 - X) + (1 + X) * X ^ 2 := by
  set P : ℂ⟦X⟧ := PowerSeries.mk fun j => (-1) ^ (j + 1) * (j : ℂ) with hP
  set Q : ℂ⟦X⟧ := PowerSeries.mk fun j => if j = 0 then 0 else if 2 ∣ j then 1 else 0 with hQ
  have e0 : mA k = C (1 / (4 * k)) * P + Q := by
    ext j
    rw [map_add, coeff_C_mul]
    simp only [mA, hP, hQ, coeff_mk]
    split_ifs with h1 h2
    · simp [h1]
    · ring
    · ring
  have e1 : (1 + X) * (1 + X) * P = X := by
    ext m
    rw [show (1 + X) * (1 + X) * P = P + X * P + X * P + X ^ 2 * P by ring, map_add, map_add, map_add,
      coeff_X_pow_mul', coeff_X]
    match m with
    | 0 => simp [hP]
    | 1 =>
      have : coeff 1 (X * P) = coeff 0 P := coeff_succ_X_mul 0 P
      rw [this]; simp [hP]
    | (j + 2) =>
      rw [show j + 2 = (j + 1) + 1 from rfl, coeff_succ_X_mul, if_pos (by omega), if_neg (by omega),
        show j + 1 + 1 - 2 = j by omega]
      simp only [hP, coeff_mk]
      push_cast
      ring
  have e2 : (1 - X ^ 2) * Q = X ^ 2 := by
    ext m
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow]
    match m with
    | 0 => simp [hQ]
    | 1 => simp [hQ]
    | 2 => simp [hQ]
    | (j + 3) =>
      rw [if_pos (by omega), show j + 3 - 2 = j + 1 by omega]
      simp only [hQ, coeff_mk]
      rw [if_neg (show ¬ j + 3 = 0 by omega), if_neg (show ¬ j + 1 = 0 by omega), if_neg (show ¬ j + 3 = 2 by omega)]
      have : (2 ∣ j + 3) ↔ (2 ∣ j + 1) := by omega
      simp only [this, sub_self]
  rw [e0]
  linear_combination C (1 / (4 * k)) * (1 - X) * e1 + (1 + X) * e2

theorem meh_isE (k N : ℂ) (hk : k ≠ 0) (hN : N ^ 2 = 1 / 4) : IsE (mA k) (meh k N) := by
  rw [IsE.iff]
  refine ⟨by simp [meh, eta], ?_⟩
  have hne : ((1 + X) * (1 - X ^ 2) : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℂ)) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := meh_ode k N hk
  rw [hN, show (1 / 4 : ℂ) / k = 1 / (4 * k) by rw [div_div]] at h1
  linear_combination X * h1 - meh k N * mA_eq k

/-- sum of divisors as a complex number -/
noncomputable def sg (m : ℕ) : ℂ := ((∑ e ∈ m.divisors, e : ℕ) : ℂ)

/-- generating function of the sum of divisors -/
noncomputable def Asig : ℂ⟦X⟧ := PowerSeries.mk sg

theorem geomsum_coeff {d m : ℕ} (hm : m ≤ d) (hp : 0 < m) (g : ℕ → ℂ) :
    ∑ k : Fin d, (if (k : ℕ) + 1 ∣ m then g ((k : ℕ) + 1) else 0) = ∑ e ∈ m.divisors, g e := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 ∣ m then g (k + 1) else 0) d]
  rw [← sum_filter]
  refine sum_bij' (fun k _ => k + 1) (fun e _ => e - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_filter] at hk; exact Nat.mem_divisors.2 ⟨hk.2, hp.ne'⟩
  · intro e he
    have h1 := Nat.pos_of_mem_divisors he
    have h2 := Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors he)
    rw [mem_filter, mem_range, Nat.sub_add_cancel h1]
    exact ⟨by omega, Nat.dvd_of_mem_divisors he⟩
  · intro k _; simp
  · intro e he; exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors he)
  · intro k _; rfl

theorem divisor_identity {m : ℕ} (hp : 0 < m) :
    ∑ e ∈ m.divisors, (e : ℂ) * ((-1) ^ (m / e + 1) * ((m / e : ℕ) : ℂ) / (4 * e) + if 2 ∣ m / e then 1 else 0)
      = sg m / 4 := by
  have h1 : ∑ e ∈ m.divisors, (e : ℂ) * ((-1) ^ (m / e + 1) * ((m / e : ℕ) : ℂ) / (4 * e) + if 2 ∣ m / e then 1 else 0)
      = ∑ e ∈ m.divisors, (-1 : ℂ) ^ (m / e + 1) * ((m / e : ℕ) : ℂ) / 4
        + ∑ e ∈ m.divisors, (if 2 ∣ m / e then (e : ℂ) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    have : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
    split_ifs
    · field_simp
    · field_simp; ring
  have h2 : ∑ e ∈ m.divisors, (-1 : ℂ) ^ (m / e + 1) * ((m / e : ℕ) : ℂ) / 4
      = ∑ e ∈ m.divisors, (-1 : ℂ) ^ (e + 1) * (e : ℂ) / 4 :=
    Nat.sum_div_divisors m (fun e => (-1 : ℂ) ^ (e + 1) * (e : ℂ) / 4)
  have h3 : ∑ e ∈ m.divisors, (if 2 ∣ m / e then (e : ℂ) else 0)
      = ∑ e ∈ m.divisors, (if 2 ∣ e then (e : ℂ) / 2 else 0) := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun e _ => 2 * e) (fun e _ => e / 2) ?_ ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at *
      obtain ⟨h1, h2⟩ := he
      have hd := Nat.dvd_of_mem_divisors h1
      refine ⟨Nat.mem_divisors.2 ⟨?_, hp.ne'⟩, Dvd.intro _ rfl⟩
      obtain ⟨j, hj⟩ := h2
      refine ⟨j, ?_⟩
      have := Nat.div_mul_cancel hd
      rw [hj] at this; rw [← this]; ring
    · intro e he
      rw [mem_filter] at *
      obtain ⟨h1, ⟨j, rfl⟩⟩ := he
      obtain ⟨l, hl⟩ := Nat.dvd_of_mem_divisors h1
      have hj : 0 < j := by have := Nat.pos_of_mem_divisors h1; omega
      rw [Nat.mul_div_cancel_left j two_pos]
      have hml : m = j * (2 * l) := by rw [hl]; ring
      refine ⟨Nat.mem_divisors.2 ⟨⟨2 * l, hml⟩, hp.ne'⟩, ?_⟩
      rw [hml, Nat.mul_div_cancel_left _ hj]; exact Dvd.intro _ rfl
    · intro e _; simp
    · intro e he
      rw [mem_filter] at he
      exact Nat.mul_div_cancel' he.2
    · intro e _; push_cast; ring
  rw [h1, h2, h3, ← sum_add_distrib, sg]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rw [Odd.neg_one_pow (by obtain ⟨j, rfl⟩ := h; exact ⟨j, rfl⟩)]; ring
  · rw [Even.neg_one_pow (by rw [Nat.even_iff]; omega)]; ring

theorem mehler_prod {d : ℕ} {F : ℂ⟦X⟧} (hF : IsE (C (1 / 4) * Asig) F) : ∀ m ≤ d,
    coeff m (∏ k : Fin d, PowerSeries.expand ((k : ℕ) + 1) (k : ℕ).succ_ne_zero (meh ((k : ℂ) + 1) (NN k)))
      = coeff m F := by
  have hk : ∀ k : ℕ, ((k : ℂ) + 1) ≠ 0 := fun k => by exact_mod_cast k.succ_ne_zero
  have h1 := IsE.prod univ fun (k : Fin d) _ =>
    (meh_isE ((k : ℂ) + 1) (NN k) (hk k) (NN_sq k)).expand ((k : ℕ) + 1) (k : ℕ).succ_ne_zero
  refine h1.trunc hF d fun m hm => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · rw [h1.zero, hF.zero]
  rw [map_sum, coeff_C_mul]
  simp only [coeff_C_mul, PowerSeries.coeff_expand, Asig, coeff_mk]
  rw [div_mul_eq_mul_div, one_mul, ← divisor_identity hp, ← geomsum_coeff hm hp]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : (k : ℕ) + 1 ∣ m
  · have hpos : 0 < m / ((k : ℕ) + 1) := Nat.div_pos (Nat.le_of_dvd hp h) (Nat.succ_pos _)
    rw [if_pos h, if_pos h]
    simp only [mA, coeff_mk, if_neg hpos.ne']
    push_cast
    rfl
  · rw [if_neg h, if_neg h, mul_zero]

/-- `∏_{k ≤ K} (1 - X^k)` -/
noncomputable def qK (K : ℕ) : ℂ⟦X⟧ := ∏ k : Fin K, (1 - X ^ ((k : ℕ) + 1))

theorem qK_trunc {F : ℂ⟦X⟧} (hF : IsE (C (1 / 4) * Asig) F) (K : ℕ) : ∀ m ≤ K,
    coeff m (F ^ 4 * qK K) = if m = 0 then 1 else 0 := by
  have h1 : IsE (-(PowerSeries.mk fun m => if m = 0 then 0 else (1 : ℂ) ^ m)) (1 - X) := by
    rw [IsE.iff]
    refine ⟨by simp, ?_⟩
    have hA : (PowerSeries.mk fun m => if m = 0 then 0 else (1 : ℂ) ^ m : ℂ⟦X⟧) = (PowerSeries.mk fun m => (1 : ℂ) ^ m) - 1 := by
      ext m; simp only [coeff_mk, map_sub, coeff_one]; split_ifs with h <;> simp [h]
    rw [hA]
    simp only [map_sub, Derivation.map_one_eq_zero, derivative_X]
    have := geom_mul 1
    rw [map_one, one_mul] at this
    linear_combination this
  have h2 := IsE.prod univ fun (k : Fin K) _ => h1.expand ((k : ℕ) + 1) (k : ℕ).succ_ne_zero
  have h3 : ∏ k : Fin K, PowerSeries.expand ((k : ℕ) + 1) (k : ℕ).succ_ne_zero (1 - X : ℂ⟦X⟧) = qK K := by
    refine prod_congr rfl fun k _ => ?_
    rw [map_sub, map_one, PowerSeries.expand_X]
  rw [h3] at h2
  have h4 := ((hF.mul hF).mul (hF.mul hF)).mul h2
  have h5 : F * F * (F * F) * qK K = F ^ 4 * qK K := by ring
  rw [h5] at h4
  intro m hm
  rw [h4.trunc IsE.one K _ m hm, coeff_one]
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · rw [h4.zero]; simp
  simp only [map_add, map_sum, coeff_C_mul, PowerSeries.coeff_expand, Asig, coeff_mk, map_zero, map_neg]
  have e : ∑ k : Fin K, (((k : ℕ) + 1 : ℕ) : ℂ) * -(if (k : ℕ) + 1 ∣ m then (if m / ((k : ℕ) + 1) = 0 then 0 else (1 : ℂ) ^ (m / ((k : ℕ) + 1))) else 0)
      = - sg m := by
    rw [sg, Nat.cast_sum, ← geomsum_coeff hm hp, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h h'
    · have hpos : 0 < m / ((k : ℕ) + 1) := Nat.div_pos (Nat.le_of_dvd hp h) (Nat.succ_pos _)
      omega
    · simp
    · simp
  rw [e]; ring

end Hucht

namespace Hucht
open PowerSeries Finset Filter Topology

noncomputable def Fr : ℕ → ℝ
  | 0 => 1
  | (n + 1) => (∑ k : Fin (n + 1), ((∑ e ∈ (n + 1 - (k : ℕ)).divisors, e : ℕ) : ℝ) / 4 * Fr k) / (n + 1)
decreasing_by exact k.2

noncomputable def FR : ℝ⟦X⟧ := PowerSeries.mk Fr

noncomputable def toC : ℝ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom

theorem coeff_toC (m : ℕ) (f : ℝ⟦X⟧) : coeff m (toC f) = ((coeff m f : ℝ) : ℂ) := by
  simp [toC]

theorem Fr_nonneg (n : ℕ) : 0 ≤ Fr n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [Fr]; norm_num
    | succ n =>
      rw [Fr]
      refine div_nonneg (sum_nonneg fun k _ => mul_nonneg (by positivity) (ih k k.2)) (by positivity)

theorem FR_isE : IsE (C (1 / 4) * Asig) (toC FR) := by
  refine ⟨by rw [coeff_toC, FR, coeff_mk, Fr]; norm_num, fun m => ?_⟩
  rw [mul_assoc, coeff_C_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [Prod.swap_prod_mk, Nat.sub_self, Asig, coeff_mk, coeff_toC, FR]
  have h0 : sg 0 = 0 := by simp [sg]
  rw [h0, zero_mul, add_zero]
  cases m with
  | zero => simp
  | succ n =>
    rw [Fr, ← Fin.sum_univ_eq_sum_range (fun k => sg (n + 1 - k) * ((Fr k : ℝ) : ℂ)), mul_sum]
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    rw [mul_div_cancel₀ _ this]
    refine sum_congr rfl fun k _ => ?_
    rw [sg]; push_cast; ring

/-- evaluation -/
noncomputable def ev (f : ℝ⟦X⟧) (t : ℝ) : ℝ := ∑' n, coeff n f * t ^ n
def good (f : ℝ⟦X⟧) (t : ℝ) : Prop := Summable fun n => ‖coeff n f * t ^ n‖

theorem anti_eq (f g : ℝ⟦X⟧) (t : ℝ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (coeff p.1 f * t ^ p.1) * (coeff p.2 g * t ^ p.2) = coeff n (f * g) * t ^ n := by
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, pow_add]; ring

theorem good_mul {f g : ℝ⟦X⟧} {t : ℝ} (hf : good f t) (hg : good g t) : good (f * g) t := by
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  simp only [anti_eq] at this
  exact this

theorem ev_mul {f g : ℝ⟦X⟧} {t : ℝ} (hf : good f t) (hg : good g t) : ev (f * g) t = ev f t * ev g t := by
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  simp only [anti_eq] at this
  exact this.symm

theorem good_fin {f : ℝ⟦X⟧} {t : ℝ} (N : ℕ) (h : ∀ n, N ≤ n → coeff n f = 0) : good f t := by
  refine summable_of_ne_finset_zero (s := range N) fun n hn => ?_
  rw [h n (by simpa using hn)]; simp

theorem good_one_sub (k : ℕ) (t : ℝ) : good (1 - X ^ (k + 1)) t := by
  refine good_fin (k + 2) fun n hn => ?_
  rw [map_sub, coeff_one, coeff_X_pow, if_neg (by omega), if_neg (by omega), sub_zero]

theorem ev_one_sub (k : ℕ) (t : ℝ) : ev (1 - X ^ (k + 1)) t = 1 - t ^ (k + 1) := by
  rw [ev, tsum_eq_sum (s := {0, k + 1})]
  · rw [sum_pair (by omega)]
    simp [coeff_one, coeff_X_pow]; ring
  · intro n hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    rw [map_sub, coeff_one, coeff_X_pow, if_neg hn.1, if_neg hn.2]; simp

noncomputable def qR (K : ℕ) : ℝ⟦X⟧ := ∏ k ∈ range K, (1 - X ^ (k + 1))

theorem qR_good (K : ℕ) (t : ℝ) : good (qR K) t ∧ ev (qR K) t = ∏ k ∈ range K, (1 - t ^ (k + 1)) := by
  induction K with
  | zero =>
    refine ⟨good_fin 1 fun n hn => ?_, ?_⟩
    · simp [qR, coeff_one]; omega
    · rw [ev, tsum_eq_single 0]
      · simp [qR]
      · intro n hn; simp [qR, coeff_one, hn]
  | succ K ih =>
    rw [qR, prod_range_succ, prod_range_succ]
    exact ⟨good_mul ih.1 (good_one_sub K t), by
      rw [← ih.2, ← ev_one_sub K t]; exact ev_mul ih.1 (good_one_sub K t)⟩

noncomputable def GK (K : ℕ) : ℝ⟦X⟧ := FR ^ 4 * qR K

theorem GK_low (K m : ℕ) (hm : m ≤ K) : coeff m (GK K) = if m = 0 then 1 else 0 := by
  have h := qK_trunc FR_isE K m hm
  have e : toC FR ^ 4 * qK K = toC (GK K) := by
    rw [GK, map_mul, map_pow, qR, map_prod, qK,
      Fin.prod_univ_eq_prod_range (fun k => (1 - X ^ (k + 1) : ℂ⟦X⟧)) K]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    simp [toC]
  rw [e, coeff_toC] at h
  split_ifs with h0
  · rw [if_pos h0] at h; exact_mod_cast h
  · rw [if_neg h0] at h; exact_mod_cast h

theorem GK_succ (K m : ℕ) : coeff m (GK (K + 1)) = coeff m (GK K) - if K + 1 ≤ m then coeff (m - (K + 1)) (GK K) else 0 := by
  have : GK (K + 1) = GK K - X ^ (K + 1) * GK K := by
    rw [GK, GK, qR, prod_range_succ, ← qR]; ring
  rw [this, map_sub, coeff_X_pow_mul']

theorem GK_nonneg (m : ℕ) : (∀ K, 0 ≤ coeff m (GK K)) ∧ Antitone fun K => coeff m (GK K) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hanti : Antitone fun K => coeff m (GK K) := by
      refine antitone_nat_of_succ_le fun K => ?_
      rw [GK_succ]
      split_ifs with h
      · have := (ih (m - (K + 1)) (by omega)).1 K
        linarith
      · linarith
    refine ⟨fun K => ?_, hanti⟩
    have h1 := hanti (le_max_left K m)
    have h2 := GK_low (max K m) m (le_max_right K m)
    simp only at h1
    rw [h2] at h1
    refine le_trans ?_ h1
    split_ifs <;> norm_num

theorem final_product {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hg : good FR t) :
    ev FR t = (∏' k : ℕ, (1 - t ^ (k + 1))) ^ (-(1 / 4 : ℝ)) := by
  have hg2 : good (FR ^ 2) t := by rw [sq]; exact good_mul hg hg
  have e2 : ev (FR ^ 2) t = ev FR t ^ 2 := by rw [sq, sq]; exact ev_mul hg hg
  have h4 : FR ^ 4 = FR ^ 2 * FR ^ 2 := by ring
  have hg4 : good (FR ^ 4) t := by rw [h4]; exact good_mul hg2 hg2
  have e4 : ev (FR ^ 4) t = ev FR t ^ 4 := by rw [h4, ev_mul hg2 hg2, e2]; ring
  have hev : ∀ K, ev (GK K) t = ev FR t ^ 4 * ∏ k ∈ range K, (1 - t ^ (k + 1)) := by
    intro K
    rw [GK, ev_mul hg4 (qR_good K t).1, (qR_good K t).2, e4]
  have hGK0 : GK 0 = FR ^ 4 := by simp [GK, qR]
  have lim1 : Tendsto (fun K => ev (GK K) t) atTop (𝓝 (∑' n, (if n = 0 then (1 : ℝ) else 0) * t ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖coeff n (FR ^ 4) * t ^ n‖) hg4 ?_ ?_
    · intro n
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with K hK
      rw [GK_low K n hK]
    · refine Eventually.of_forall fun K n => ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have a1 := (GK_nonneg n).1 K
      have a2 := (GK_nonneg n).2 (Nat.zero_le K)
      simp only [hGK0] at a2
      rw [Real.norm_of_nonneg a1, Real.norm_of_nonneg (a1.trans a2)]; exact a2
  have e1 : ∑' n, (if n = 0 then (1 : ℝ) else 0) * t ^ n = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  rw [e1] at lim1
  have hsum : Summable fun k : ℕ => t ^ (k + 1) := by
    simp_rw [pow_succ]
    exact (summable_geometric_of_lt_one h0.le h1).mul_right t
  have hmul : Multipliable fun k : ℕ => (1 - t ^ (k + 1)) := by
    have := Real.multipliable_one_add_of_summable (f := fun k : ℕ => -t ^ (k + 1)) hsum.neg
    simpa [sub_eq_add_neg] using this
  have lim2 := hmul.hasProd.tendsto_prod_nat
  have lim3 : Tendsto (fun K => ev (GK K) t) atTop (𝓝 (ev FR t ^ 4 * ∏' k : ℕ, (1 - t ^ (k + 1)))) := by
    simp only [hev]; exact lim2.const_mul _
  have hE := tendsto_nhds_unique lim3 lim1
  have hS : 0 < ev FR t := by
    have hs : Summable fun n => coeff n FR * t ^ n := Summable.of_norm hg
    have := hs.sum_le_tsum {0} (fun n _ => mul_nonneg (by rw [FR, coeff_mk]; exact Fr_nonneg n) (by positivity))
    rw [sum_singleton] at this
    have e : coeff 0 FR * t ^ 0 = 1 := by rw [FR, coeff_mk, Fr]; norm_num
    rw [e] at this
    exact lt_of_lt_of_le one_pos this
  set Pr := ∏' k : ℕ, (1 - t ^ (k + 1)) with hPr
  have hP : Pr = (ev FR t ^ 4)⁻¹ := eq_inv_of_mul_eq_one_right hE
  rw [hP, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hS.le, ← Real.rpow_neg hS.le]
  norm_num

end Hucht

namespace Hucht
open PowerSeries Finset Filter Topology

noncomputable def wv (x : ℕ → ℕ → ℝ) (r : ℕ) (b : Fin r) : ℝ⟦X⟧ :=
  X ^ (r - 1 - (b : ℕ)) - X ^ r * PowerSeries.mk fun a => x a b

noncomputable def Bm (x : ℕ → ℕ → ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℝ⟦X⟧ :=
  Matrix.of fun b c => (if b = c then 1 else 0) + X ^ ((b : ℕ) + 1) * PowerSeries.mk fun a => x a b * x a c

theorem had_wv (x : ℕ → ℕ → ℝ) (r : ℕ) (b c : Fin r) :
    had (toC (wv x r b)) (toC (wv x r c)) = X ^ (r - 1 - (b : ℕ)) * toC (Bm x r b c) := by
  have hb := b.2
  have hc := c.2
  ext m
  rw [had, coeff_mk, coeff_toC, coeff_toC, coeff_X_pow_mul', coeff_toC]
  simp only [wv, Bm, Matrix.of_apply, map_sub, map_add, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  rcases Nat.lt_or_ge m r with h | h
  · rw [if_neg (show ¬ r ≤ m by omega), if_neg (show ¬ r ≤ m by omega), if_neg (show ¬ (b : ℕ) + 1 ≤ m - (r - 1 - b) by omega)]
    by_cases hbc : b = c
    · subst hbc
      by_cases h2 : m = r - 1 - b
      · subst h2; simp
      · simp only [if_pos, if_neg h2]
        split_ifs with h3
        · rw [coeff_one, if_neg (by omega)]; simp
        · simp
    · have : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
      simp only [if_neg hbc, map_zero]
      by_cases h2 : m = r - 1 - b
      · rw [if_neg (show ¬ m = r - 1 - c by omega)]; simp
      · rw [if_neg h2]; simp
  · rw [if_pos h, if_pos h, if_neg (show ¬ m = r - 1 - (b : ℕ) by omega), if_neg (show ¬ m = r - 1 - (c : ℕ) by omega),
      if_pos (show r - 1 - (b : ℕ) ≤ m by omega), if_pos (show (b : ℕ) + 1 ≤ m - (r - 1 - b) by omega)]
    rw [show m - (r - 1 - (b : ℕ)) - ((b : ℕ) + 1) = m - r by omega]
    have : coeff (m - (r - 1 - (b : ℕ))) (if b = c then (1 : ℝ⟦X⟧) else 0) = 0 := by
      split_ifs
      · rw [coeff_one, if_neg (by omega)]
      · simp
    rw [this]; push_cast; ring

theorem det_had_wv (x : ℕ → ℕ → ℝ) (r n : ℕ) :
    coeff (n + ∑ i : Fin r, (i : ℕ)) (Matrix.of fun i j => had (toC (wv x r i)) (toC (wv x r j))).det
      = ((coeff n (Bm x r).det : ℝ) : ℂ) := by
  have : (Matrix.of fun i j => had (toC (wv x r i)) (toC (wv x r j)))
      = Matrix.of fun i j : Fin r => X ^ (r - 1 - (i : ℕ)) * ((toC.mapMatrix (Bm x r)) i j) := by
    ext1 i j
    rw [Matrix.of_apply, had_wv]; rfl
  rw [this, Matrix.det_mul_column, prod_pow_eq_pow_sum]
  have hs : ∑ i : Fin r, (r - 1 - (i : ℕ)) = ∑ i : Fin r, (i : ℕ) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := i.2; omega
  rw [hs, coeff_X_pow_mul, ← RingHom.map_det, coeff_toC]

theorem Bm_nonneg (x : ℕ → ℕ → ℝ) (r n : ℕ) : 0 ≤ coeff n (Bm x r).det := by
  have h := coeff_det_had (n + ∑ i : Fin r, (i : ℕ)) (fun i => toC (wv x r i)) (fun i => toC (wv x r i))
  rw [det_had_wv] at h
  have e : ∀ f : Fin r → ℕ, (Matrix.of fun i j => coeff (f i) (toC (wv x r j))).det
      = (((Matrix.of fun i j => coeff (f i) (wv x r j)).det : ℝ) : ℂ) := by
    intro f
    have : (Matrix.of fun i j => coeff (f i) (toC (wv x r j)))
        = Complex.ofRealHom.mapMatrix (Matrix.of fun i j => coeff (f i) (wv x r j)) := by
      ext1 i j; simp [coeff_toC]
    rw [this, ← RingHom.map_det]; rfl
  simp only [e] at h
  have h2 : (r.factorial : ℝ) * coeff n (Bm x r).det
      = ∑ f ∈ AD r (n + ∑ i : Fin r, (i : ℕ)), (Matrix.of fun i j => coeff (f i) (wv x r j)).det
          * (Matrix.of fun i j => coeff (f i) (wv x r j)).det := by
    exact_mod_cast h
  have h3 : 0 ≤ (r.factorial : ℝ) * coeff n (Bm x r).det := by
    rw [h2]; exact sum_nonneg fun f _ => mul_self_nonneg _
  have h4 : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  exact nonneg_of_mul_nonneg_right h3 h4

noncomputable def xt (r : ℕ) (a b : ℕ) : ℝ := if a < r then xr a b else 0

theorem Bm_full {d n : ℕ} (hn : n ≤ d) : coeff n (Bm xr (d + 1)).det = Fr n := by
  have h1 := det_had_wv xr (d + 1) n
  have e : ∀ i : Fin (d + 1), toC (wv xr (d + 1) i) = ws (d + 1) i := by
    intro i
    ext m
    rw [coeff_toC, wv, ws, cs, mul_sub, mul_one, ← mul_assoc, ← pow_add]
    have := i.2
    rw [show d + 1 - 1 - (i : ℕ) + ((i : ℕ) + 1) = d + 1 by omega]
    simp only [map_sub, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
    split_ifs <;> simp
  simp only [e] at h1
  rw [core hn, mehler_prod FR_isE n hn, coeff_toC] at h1
  have h2 : coeff n FR = coeff n (Bm xr (d + 1)).det := by exact_mod_cast h1
  rw [← h2, FR, coeff_mk]

theorem Bm_trunc {d n : ℕ} (hn : n ≤ d) : coeff n (Bm (xt (d + 1)) (d + 1)).det = Fr n := by
  rw [← Bm_full hn]
  have e : ∀ x, ((coeff n (Bm x (d + 1)).det : ℝ) : ℂ) = coeff n (toC.mapMatrix (Bm x (d + 1))).det := by
    intro x; rw [← RingHom.map_det, coeff_toC]
  have : ((coeff n (Bm (xt (d + 1)) (d + 1)).det : ℝ) : ℂ) = ((coeff n (Bm xr (d + 1)).det : ℝ) : ℂ) := by
    rw [e, e, det_exp, det_exp, map_sum, map_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [coeff_int_mul, coeff_int_mul]
    congr 1
    refine coeff_prod_congr univ (fun i _ => ?_) n hn
    intro m hm
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coeff_toC, Bm, Matrix.of_apply, map_add, coeff_X_pow_mul', coeff_mk]
    congr 2
    split_ifs with h
    · rw [xt, xt, if_pos (by omega), if_pos (by omega)]
    · rfl
  exact_mod_cast this

/-- polynomial version -/
noncomputable def BP (r : ℕ) : Matrix (Fin r) (Fin r) (Polynomial ℝ) :=
  Matrix.of fun b c => (if b = c then 1 else 0) +
    ∑ a ∈ range r, Polynomial.C (xr a b * xr a c) * Polynomial.X ^ (a + (b : ℕ) + 1)

theorem Bm_BP (r : ℕ) : (Bm (xt r) r).det = (((BP r).det : Polynomial ℝ) : ℝ⟦X⟧) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  congr 1
  ext b c m
  simp only [Bm, BP, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_add, coeff_X_pow_mul', coeff_mk]
  congr 1
  · split_ifs <;> simp
  · rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · by_cases h2 : m - ((b : ℕ) + 1) < r
      · rw [sum_eq_single (m - ((b : ℕ) + 1))]
        · rw [if_pos (by omega), xt, xt, if_pos h2, if_pos h2, mul_one]
        · intro a _ ha; rw [if_neg (by omega), mul_zero]
        · intro h3; exact absurd (mem_range.2 h2) h3
      · rw [xt, if_neg h2, zero_mul]
        symm
        refine sum_eq_zero fun a ha => ?_
        have := mem_range.1 ha
        rw [if_neg (by omega), mul_zero]
    · symm
      refine sum_eq_zero fun a ha => ?_
      rw [if_neg (by omega), mul_zero]

/-- the truncated matrix -/
noncomputable def XX (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ := fun i j => xr i j * q ^ ((i : ℕ) + (j : ℕ) + 1)

theorem det_XX (M : ℕ) {q : ℝ} (hq : 0 < q) :
    (1 + (XX M q).transpose * XX M q).det = ((BP M).det).eval (q ^ 2) := by
  have h1 : ((BP M).det).eval (q ^ 2) = ((Polynomial.evalRingHom (q ^ 2)).mapMatrix (BP M)).det := by
    rw [← RingHom.map_det]; rfl
  rw [h1]
  have hm : (Matrix.of fun i j : Fin M => q ^ (i : ℕ) * (1 + (XX M q).transpose * XX M q) i j)
      = Matrix.of fun i j : Fin M => q ^ (j : ℕ) * ((Polynomial.evalRingHom (q ^ 2)).mapMatrix (BP M)) i j := by
    ext b c
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, XX, BP, RingHom.mapMatrix_apply,
      Matrix.map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Matrix.one_apply]
    rw [mul_add, mul_add]
    congr 1
    · split_ifs with h
      · rw [h]; simp
      · simp
    · rw [← Fin.sum_univ_eq_sum_range (fun a => xr a b * xr a c * (q ^ 2) ^ (a + (b : ℕ) + 1)) M, mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← pow_mul]; ring
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul_column, Matrix.det_mul_row] at hd
  exact mul_left_cancel₀ (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hq.ne') hd

theorem det_gram_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (1 + A.transpose * A).det ≤ Real.exp (∑ i, ∑ j, A i j ^ 2) := by
  have hA : (A.transpose * A).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hB : (1 + A.transpose * A).PosDef := Matrix.PosDef.one.add_posSemidef hA
  have h1 := hB.1.det_eq_prod_eigenvalues
  have h2 := hB.1.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at h1 h2
  rw [h1]
  have h3 : ∏ i, hB.1.eigenvalues i ≤ ∏ i, Real.exp (hB.1.eigenvalues i - 1) := by
    refine prod_le_prod (fun i _ => (hB.eigenvalues_pos i).le) fun i _ => ?_
    have := Real.add_one_le_exp (hB.1.eigenvalues i - 1)
    linarith
  refine h3.trans ?_
  rw [← Real.exp_sum, sum_sub_distrib, ← h2, Matrix.trace_add, Matrix.trace_one]
  apply le_of_eq
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sum_const, card_univ, smul_eq_mul, nsmul_eq_mul, mul_one]
  rw [sum_comm, add_sub_cancel_left]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem al_bound (a : ℕ) : 0 ≤ al a ∧ al a ≤ 1 := by
  induction a with
  | zero => simp [al]
  | succ a ih =>
    rw [al]
    refine ⟨div_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith [ih.1, ih.2]

theorem be_bound (b : ℕ) : 0 ≤ be b ∧ be b ≤ b + 1 := by
  induction b with
  | zero => norm_num [be]
  | succ b ih =>
    rw [be]
    refine ⟨div_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    push_cast
    nlinarith [ih.1, ih.2]

theorem xr_bound (a b : ℕ) : xr a b ^ 2 ≤ 16 * ((b : ℝ) + 1) ^ 2 := by
  have hA := al_bound a
  have hB := be_bound b
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : (1 / 4 : ℝ) ≤ ((a : ℝ) - b - 1 / 2) ^ 2 := by
    rcases le_or_gt a b with h | h
    · have : (a : ℝ) ≤ b := by exact_mod_cast h
      nlinarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      nlinarith
  have h2 : ((a : ℝ) + 1 / 4) ^ 2 ≤ ((a : ℝ) + b + 1) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have h3 : (al a * be b) ^ 2 ≤ ((b : ℝ) + 1) ^ 2 := by
    apply pow_le_pow_left₀ (mul_nonneg hA.1 hB.1)
    calc al a * be b ≤ 1 * (b + 1) := mul_le_mul hA.2 hB.2 hB.1 zero_le_one
      _ = _ := one_mul _
  have h4 : 0 < ((a : ℝ) + b + 1) ^ 2 := by positivity
  rw [xr, div_pow, div_le_iff₀ (by rw [mul_pow]; exact mul_pos (by linarith) h4)]
  calc (2 * al a * be b * (a + 1 / 4)) ^ 2 = 4 * ((al a * be b) ^ 2 * ((a : ℝ) + 1 / 4) ^ 2) := by ring
    _ ≤ 4 * (((b : ℝ) + 1) ^ 2 * ((a : ℝ) + b + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    _ = 16 * ((b : ℝ) + 1) ^ 2 * (1 / 4 * ((a : ℝ) + b + 1) ^ 2) := by ring
    _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h4.le) (by positivity)

theorem det_bound {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    ∃ K : ℝ, ∀ M, (1 + (XX M q).transpose * XX M q).det ≤ K := by
  have ht0 : 0 ≤ q ^ 2 := by positivity
  have ht1 : q ^ 2 < 1 := by nlinarith
  have s1 : Summable fun a : ℕ => (q ^ 2) ^ a := summable_geometric_of_lt_one ht0 ht1
  have s2 : Summable fun b : ℕ => 16 * ((b : ℝ) + 1) ^ 2 * (q ^ 2) ^ b := by
    have e : ∀ b : ℕ, 16 * ((b : ℝ) + 1) ^ 2 * (q ^ 2) ^ b
        = 16 * ((b : ℝ) ^ 2 * (q ^ 2) ^ b) + 32 * ((b : ℝ) ^ 1 * (q ^ 2) ^ b) + 16 * (q ^ 2) ^ b := fun b => by ring
    simp only [e]
    have hn : ‖q ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
    exact (((summable_pow_mul_geometric_of_norm_lt_one 2 hn).mul_left 16).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left 32)).add (s1.mul_left 16)
  refine ⟨Real.exp ((∑' a : ℕ, (q ^ 2) ^ a) * ∑' b : ℕ, 16 * ((b : ℝ) + 1) ^ 2 * (q ^ 2) ^ b), fun M => ?_⟩
  refine (det_gram_le _).trans (Real.exp_le_exp.2 ?_)
  have h2 : ∀ i j : Fin M, XX M q i j ^ 2 ≤ (q ^ 2) ^ (i : ℕ) * (16 * ((j : ℝ) + 1) ^ 2 * (q ^ 2) ^ (j : ℕ)) := by
    intro i j
    rw [XX, mul_pow]
    have := xr_bound i j
    have e : (q ^ ((i : ℕ) + (j : ℕ) + 1)) ^ 2 = (q ^ 2) ^ (i : ℕ) * (q ^ 2) ^ (j : ℕ) * q ^ 2 := by ring
    have h3 : (q ^ 2) ^ (i : ℕ) * (q ^ 2) ^ (j : ℕ) * q ^ 2 ≤ (q ^ 2) ^ (i : ℕ) * (q ^ 2) ^ (j : ℕ) :=
      mul_le_of_le_one_right (by positivity) ht1.le
    rw [e]
    calc _ ≤ (16 * ((j : ℝ) + 1) ^ 2) * ((q ^ 2) ^ (i : ℕ) * (q ^ 2) ^ (j : ℕ)) :=
          mul_le_mul this h3 (by positivity) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ i : Fin M, ∑ j : Fin M, (q ^ 2) ^ (i : ℕ) * (16 * ((j : ℝ) + 1) ^ 2 * (q ^ 2) ^ (j : ℕ)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h2 i j
    _ = (∑ i ∈ range M, (q ^ 2) ^ i) * ∑ j ∈ range M, 16 * ((j : ℝ) + 1) ^ 2 * (q ^ 2) ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => (q ^ 2) ^ i) M,
          ← Fin.sum_univ_eq_sum_range (fun j => 16 * ((j : ℝ) + 1) ^ 2 * (q ^ 2) ^ j) M, sum_mul_sum]
    _ ≤ _ := by
        refine mul_le_mul (s1.sum_le_tsum _ fun i _ => by positivity) (s2.sum_le_tsum _ fun i _ => by positivity)
          (sum_nonneg fun i _ => by positivity) (tsum_nonneg fun i => by positivity)

theorem eval_ev (p : Polynomial ℝ) (t : ℝ) : p.eval t = ∑' n, p.coeff n * t ^ n := by
  rw [Polynomial.eval_eq_sum_range, tsum_eq_sum]
  intro n hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]

theorem main_limit {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Tendsto (fun M : ℕ => (1 + (XX M q).transpose * XX M q).det) atTop
      (𝓝 ((∏' k : ℕ, (1 - (q ^ 2) ^ (k + 1))) ^ (-(1 / 4 : ℝ)))) := by
  obtain ⟨K, hK⟩ := det_bound (q := Real.sqrt q) (Real.sqrt_pos.2 h0) (by
    rw [Real.sqrt_lt' one_pos]; simpa using h1)
  have hnn : ∀ M n, 0 ≤ ((BP M).det).coeff n := by
    intro M n
    have := Bm_nonneg (xt M) M n
    rwa [Bm_BP, Polynomial.coeff_coe] at this
  have hlim : ∀ n, ∀ᶠ M in atTop, ((BP M).det).coeff n = Fr n := by
    intro n
    filter_upwards [eventually_ge_atTop (n + 1)] with M hM
    obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, by omega⟩
    have := Bm_trunc (d := d) (n := n) (by omega)
    rwa [Bm_BP, Polynomial.coeff_coe] at this
  have hbd : ∀ M n, ((BP M).det).coeff n * q ^ n ≤ K := by
    intro M n
    have h2 := hK M
    rw [det_XX M (Real.sqrt_pos.2 h0), Real.sq_sqrt h0.le, eval_ev] at h2
    refine le_trans ?_ h2
    have hs : Summable fun n => ((BP M).det).coeff n * q ^ n := by
      refine summable_of_ne_finset_zero (s := range (((BP M).det).natDegree + 1)) fun n hn => ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]
    have := hs.sum_le_tsum {n} (fun m _ => mul_nonneg (hnn M m) (by positivity))
    simpa using this
  have hb2 : ∀ M n, ‖((BP M).det).coeff n * (q ^ 2) ^ n‖ ≤ K * q ^ n := by
    intro M n
    rw [Real.norm_of_nonneg (mul_nonneg (hnn M n) (by positivity))]
    calc _ = ((BP M).det).coeff n * q ^ n * q ^ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbd M n) (by positivity)
  have hKs : Summable fun n : ℕ => K * q ^ n := (summable_geometric_of_lt_one h0.le h1).mul_left K
  have hg : good FR (q ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hKs
    obtain ⟨M, hM⟩ := (hlim n).exists
    rw [FR, coeff_mk, ← hM]; exact hb2 M n
  rw [← final_product (by positivity) (by nlinarith) hg]
  have hfun : (fun M : ℕ => (1 + (XX M q).transpose * XX M q).det)
      = fun M => ∑' n, ((BP M).det).coeff n * (q ^ 2) ^ n := by
    funext M; rw [det_XX M h0, eval_ev]
  rw [hfun, ev]
  refine tendsto_tsum_of_dominated_convergence hKs ?_ (Eventually.of_forall hb2)
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim n] with M hM
  rw [hM, FR, coeff_mk]

theorem al_gamma (a : ℕ) : Real.Gamma ((a : ℝ) + 1 / 2) = Real.sqrt Real.pi * a.factorial * al a := by
  induction a with
  | zero => rw [al]; simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]; exact Real.Gamma_one_half_eq
  | succ a ih =>
    have : (a : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [show ((a + 1 : ℕ) : ℝ) + 1 / 2 = ((a : ℝ) + 1 / 2) + 1 by push_cast; ring, Real.Gamma_add_one this, ih, al,
      Nat.factorial_succ]
    push_cast
    field_simp
    try ring

theorem be_gamma (b : ℕ) : Real.Gamma ((b : ℝ) + 3 / 2) = Real.sqrt Real.pi * b.factorial * be b := by
  induction b with
  | zero =>
    rw [be, show ((0 : ℕ) : ℝ) + 3 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    simp; ring
  | succ b ih =>
    have : (b : ℝ) + 3 / 2 ≠ 0 := by positivity
    rw [show ((b + 1 : ℕ) : ℝ) + 3 / 2 = ((b : ℝ) + 3 / 2) + 1 by push_cast; ring, Real.Gamma_add_one this, ih, be,
      Nat.factorial_succ]
    push_cast
    field_simp
    try ring

theorem entry (i j : ℕ) : 2 / Real.pi * (Real.Gamma ((i : ℝ) + 1 - 1 / 2) * Real.Gamma ((j : ℝ) + 1 + 1 / 2) /
        (Real.Gamma ((i : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1))) *
      (((i : ℝ) + 1 - 3 / 4) / (((i : ℝ) + 1 - 3 / 4) ^ 2 - ((j : ℝ) + 1 - 1 / 4) ^ 2)) = xr i j := by
  rw [show (i : ℝ) + 1 - 1 / 2 = i + 1 / 2 by ring, show (j : ℝ) + 1 + 1 / 2 = j + 3 / 2 by ring, al_gamma, be_gamma,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, xr,
    show ((i : ℝ) + 1 - 3 / 4) ^ 2 - ((j : ℝ) + 1 - 1 / 4) ^ 2 = (i - j - 1 / 2) * (i + j + 1) by ring]
  have hi : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have e1 : Real.sqrt Real.pi * i.factorial * al i * (Real.sqrt Real.pi * j.factorial * be j) / ((i.factorial : ℝ) * j.factorial)
      = Real.pi * (al i * be j) := by
    rw [div_eq_iff (mul_ne_zero hi hj)]
    linear_combination (i.factorial * al i * j.factorial * be j) * hs
  rw [e1]
  have e2 : 2 / Real.pi * (Real.pi * (al i * be j)) = 2 * al i * be j := by field_simp
  rw [e2, mul_div_assoc]
  congr 2; ring

end Hucht


theorem OMA.solution : type_of% @OMA.S_mo_325886.main := by
  intro q h0 h1
  have h := Hucht.main_limit h0 h1
  have e1 : ∀ M, OMA.S_mo_325886.X M q = Hucht.XX M q := by
    intro M
    funext i j
    simp only [OMA.S_mo_325886.X, Hucht.XX]
    rw [Hucht.entry]
  simp only [e1]
  have e2 : (fun k : ℕ => 1 - q ^ (2 * (k + 1))) = fun k : ℕ => 1 - (q ^ 2) ^ (k + 1) := by
    funext k; rw [pow_mul]
  rw [e2]
  exact h
