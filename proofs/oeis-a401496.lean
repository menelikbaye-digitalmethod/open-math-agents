import OMAStatements.S_oeis_a401496
import Mathlib

namespace OMA.A401496Proof

open OMA.S_oeis_a401496
open PowerSeries

/-! ### Part 1: Congruence modulo `X^m` in `PowerSeries (ZMod 2)` -/

private def EqMod (m : ℕ) (a b : PowerSeries (ZMod 2)) : Prop :=
  ∀ r < m, PowerSeries.coeff r a = PowerSeries.coeff r b

private lemma eqMod_refl (m : ℕ) (a : PowerSeries (ZMod 2)) : EqMod m a a :=
  fun _ _ => rfl

private lemma eqMod_symm {m : ℕ} {a b : PowerSeries (ZMod 2)} (h : EqMod m a b) : EqMod m b a :=
  fun r hr => (h r hr).symm

private lemma eqMod_trans {m : ℕ} {a b c : PowerSeries (ZMod 2)}
    (h1 : EqMod m a b) (h2 : EqMod m b c) : EqMod m a c :=
  fun r hr => (h1 r hr).trans (h2 r hr)

private lemma eqMod_add {m : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries (ZMod 2)}
    (ha : EqMod m a₁ a₂) (hb : EqMod m b₁ b₂) : EqMod m (a₁ + b₁) (a₂ + b₂) := by
  intro r hr
  rw [map_add, map_add, ha r hr, hb r hr]

private lemma eqMod_mul {m : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries (ZMod 2)}
    (ha : EqMod m a₁ a₂) (hb : EqMod m b₁ b₂) : EqMod m (a₁ * b₁) (a₂ * b₂) := by
  intro r hr
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [ha p.1 (by omega), hb p.2 (by omega)]

private lemma eqMod_pow {m : ℕ} {a b : PowerSeries (ZMod 2)} (h : EqMod m a b) (c : ℕ) :
    EqMod m (a ^ c) (b ^ c) := by
  induction c with
  | zero => exact eqMod_refl m 1
  | succ c ih =>
    rw [pow_succ, pow_succ]
    exact eqMod_mul ih h

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma ps_add_self (a : PowerSeries (ZMod 2)) : a + a = 0 := by
  ext r; rw [map_add, map_zero, zmod2_add_self]

private lemma ps_sq_add (a b : PowerSeries (ZMod 2)) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h : (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
  rw [h, ps_add_self, add_zero]

private lemma eqMod_add_cancel {m : ℕ} {a b c : PowerSeries (ZMod 2)}
    (h : EqMod m (a + c) (b + c)) : EqMod m a b := by
  have h1 := eqMod_add h (eqMod_refl m c)
  rw [add_assoc, ps_add_self, add_zero, add_assoc, ps_add_self, add_zero] at h1
  exact h1

private lemma eqMod_iff_add_zero {m : ℕ} {a b : PowerSeries (ZMod 2)} :
    EqMod m a b ↔ EqMod m (a + b) 0 := by
  constructor
  · intro h
    have h1 := eqMod_add h (eqMod_refl m b)
    rwa [ps_add_self] at h1
  · intro h
    have h1 := eqMod_add h (eqMod_refl m b)
    rw [add_assoc, ps_add_self, add_zero, zero_add] at h1
    exact h1

private lemma eqMod_mul_unit_cancel {m : ℕ} {u a b : PowerSeries (ZMod 2)}
    (hu : IsUnit u) (h : EqMod m (u * a) (u * b)) : EqMod m a b := by
  obtain ⟨v, hv⟩ := hu
  have h1 := eqMod_mul (eqMod_refl m (v⁻¹ : (PowerSeries (ZMod 2))ˣ).1) h
  rw [← mul_assoc, ← mul_assoc, ← hv, Units.inv_mul, one_mul, one_mul] at h1
  exact h1

private lemma isUnit_of_coeff_zero_eq_one {u : PowerSeries (ZMod 2)}
    (hu : PowerSeries.coeff 0 u = 1) : IsUnit u := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hcc : PowerSeries.constantCoeff u = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hu
  rw [hcc]
  exact isUnit_one

/-- `J = 1 + X + X^2 + ... = 1 / (1 + X)` in `PowerSeries (ZMod 2)`. -/
private noncomputable def J : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun _ => 1

private lemma coeff_J (r : ℕ) : PowerSeries.coeff r J = 1 := by
  simp [J]

private lemma isUnit_J : IsUnit J :=
  isUnit_of_coeff_zero_eq_one (coeff_J 0)

private lemma coeff_J_mul_X_pow (c r : ℕ) :
    PowerSeries.coeff r (J * PowerSeries.X ^ c) = if c ≤ r then 1 else 0 := by
  rw [PowerSeries.coeff_mul_X_pow']
  split_ifs
  · exact coeff_J _
  · rfl

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries (ZMod 2)}
    (hf : PowerSeries.constantCoeff f = 0) :
    ∀ c r, r < c → PowerSeries.coeff r (f ^ c) = 0 := by
  intro c
  induction c with
  | zero => intro r hr; omega
  | succ c ih =>
    intro r hr
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_mul_pow_eq_zero_of_lt {g f : PowerSeries (ZMod 2)}
    (hf : PowerSeries.constantCoeff f = 0) {c r : ℕ} (hr : r < c) :
    PowerSeries.coeff r (g * f ^ c) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_pow_eq_zero_of_lt hf c p.2 (by omega), mul_zero]

private lemma coeff_sq_even (u : PowerSeries (ZMod 2)) (d : ℕ) :
    PowerSeries.coeff (2 * d) (u ^ 2) = PowerSeries.coeff d u := by
  rw [sq, PowerSeries.coeff_mul]
  have hsplit : Finset.HasAntidiagonal.antidiagonal (2 * d) =
      insert (d, d) ((Finset.HasAntidiagonal.antidiagonal (2 * d)).filter (fun p => p.1 < p.2) ∪
        (Finset.HasAntidiagonal.antidiagonal (2 * d)).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk.injEq]
    omega
  rw [hsplit, Finset.sum_insert, Finset.sum_union]
  · have hswap : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * d)).filter (fun p => p.2 < p.1),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 u =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * d)).filter (fun p => p.1 < p.2),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 u := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        exact ⟨(b, a), by simp [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega, rfl⟩
      · intro ⟨a, b⟩ _; ring
    rw [hswap, zmod2_add_self, add_zero]
    cases h : PowerSeries.coeff d u using Fin.cases with
    | zero => rfl
    | succ i =>
      fin_cases i; rfl
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  · simp only [Finset.mem_union, Finset.mem_filter]
    omega

private lemma coeff_sq_odd (u : PowerSeries (ZMod 2)) (d : ℕ) :
    PowerSeries.coeff (2 * d + 1) (u ^ 2) = 0 := by
  rw [sq, PowerSeries.coeff_mul]
  have hsplit : Finset.HasAntidiagonal.antidiagonal (2 * d + 1) =
      (Finset.HasAntidiagonal.antidiagonal (2 * d + 1)).filter (fun p => p.1 < p.2) ∪
        (Finset.HasAntidiagonal.antidiagonal (2 * d + 1)).filter (fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [hsplit, Finset.sum_union]
  · have hswap : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * d + 1)).filter (fun p => p.2 < p.1),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 u =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * d + 1)).filter (fun p => p.1 < p.2),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 u := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        exact ⟨(b, a), by simp [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega, rfl⟩
      · intro ⟨a, b⟩ _; ring
    rw [hswap, zmod2_add_self]
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

/-! ### Part 2: Exact algebraic characterization of complement-closed Riordan pairs -/

/-- A pair `(g, f)` with `f(0) = 0` yields a graph whose complement is also Riordan iff
either `g(0) = 0` and `g * (f + X)^2 ≡ 0 (mod X^m)`, or `g(0) = 1` and `(g + J) * (f' + X)^2 ≡ 0`.
Here we characterize the half with `g(0) = 0`. -/
private lemma eqMod_linearize {m : ℕ} {g u : PowerSeries (ZMod 2)}
    (hu2 : EqMod m (g * u ^ 2) 0) :
    ∀ c : ℕ, EqMod m (g * (PowerSeries.X + u) ^ c)
      (g * PowerSeries.X ^ c + (c : PowerSeries (ZMod 2)) * PowerSeries.X ^ (c - 1) * (g * u)) := by
  intro c
  induction c with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
    exact eqMod_refl m g
  | succ c ih =>
    cases c with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, pow_one, pow_zero, Nat.cast_one, one_mul, mul_add]
      exact eqMod_refl m _
    | succ c =>
      rw [pow_succ (PowerSeries.X + u)]
      have h1 : EqMod m (g * ((PowerSeries.X + u) ^ (c + 1) * (PowerSeries.X + u)))
          ((g * PowerSeries.X ^ (c + 1) +
            ((c + 1 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ c * (g * u)) *
            (PowerSeries.X + u)) := by
        rw [← mul_assoc]
        exact eqMod_mul ih (eqMod_refl m (PowerSeries.X + u))
      have h2 : ((g * PowerSeries.X ^ (c + 1) +
            ((c + 1 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ c * (g * u)) *
            (PowerSeries.X + u)) =
          (g * PowerSeries.X ^ (c + 2) +
            ((c + 2 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ (c + 1) * (g * u)) +
          (((c + 1 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ c) * (g * u ^ 2) := by
        push_cast; ring
      have hkill : EqMod m ((((c + 1 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ c) * (g * u ^ 2)) 0 := by
        have := eqMod_mul (eqMod_refl m (((c + 1 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ c)) hu2
        rwa [mul_zero] at this
      have h3 : EqMod m
          ((g * PowerSeries.X ^ (c + 2) +
            ((c + 2 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ (c + 1) * (g * u)) +
            (((c + 1 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ c) * (g * u ^ 2))
          (g * PowerSeries.X ^ (c + 2) +
            ((c + 2 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ (c + 1) * (g * u)) := by
        have := eqMod_add (eqMod_refl m (g * PowerSeries.X ^ (c + 2) +
          ((c + 2 : ℕ) : PowerSeries (ZMod 2)) * PowerSeries.X ^ (c + 1) * (g * u))) hkill
        rwa [add_zero] at this
      rw [h2] at h1
      simpa only [Nat.add_sub_cancel] using eqMod_trans h1 h3

/-- Converse: if `g(0) = 0`, `f(0) = 0`, and `g * (f + X)^2 ≡ 0 (mod X^m)`, then there exist
`g', f'` with `f'(0) = 0` such that `g * f^c + J * X^c ≡ g' * f'^c (mod X^m)` for all `c`. -/
private lemma sq_zero_implies_comp {m : ℕ} {g f : PowerSeries (ZMod 2)}
    (hg0 : PowerSeries.coeff 0 g = 0) (_hf0 : PowerSeries.constantCoeff f = 0)
    (hu2 : EqMod m (g * (f + PowerSeries.X) ^ 2) 0) :
    ∃ g' f' : PowerSeries (ZMod 2), PowerSeries.constantCoeff f' = 0 ∧
      ∀ c : ℕ, EqMod m (g * f ^ c + J * PowerSeries.X ^ c) (g' * f' ^ c) := by
  set g' : PowerSeries (ZMod 2) := g + J
  have hg'0 : PowerSeries.coeff 0 g' = 1 := by
    rw [map_add, hg0, coeff_J, zero_add]
  obtain ⟨u', hu'⟩ := isUnit_of_coeff_zero_eq_one hg'0
  set invg' : PowerSeries (ZMod 2) := (u'⁻¹ : (PowerSeries (ZMod 2))ˣ).1
  have hinv : invg' * g' = 1 := by rw [← hu']; exact Units.inv_mul u'
  set u : PowerSeries (ZMod 2) := f + PowerSeries.X
  set v : PowerSeries (ZMod 2) := invg' * g * u
  set f' : PowerSeries (ZMod 2) := PowerSeries.X + v
  refine ⟨g', f', ?_, ?_⟩
  · simp only [f', v, map_add, map_mul, PowerSeries.constantCoeff_X, zero_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_zero, zero_mul]
  · have hgv : g' * v = g * u := by
      dsimp only [v]
      calc g' * (invg' * g * u) = (invg' * g') * (g * u) := by ring
        _ = g * u := by rw [hinv, one_mul]
    have hv2 : EqMod m (g' * v ^ 2) 0 := by
      have hrew : g' * v ^ 2 = (invg' * g) * (g * u ^ 2) := by
        dsimp only [v]
        calc g' * (invg' * g * u) ^ 2 = (invg' * g') * (invg' * g) * (g * u ^ 2) := by ring
          _ = (invg' * g) * (g * u ^ 2) := by rw [hinv, one_mul]
      rw [hrew]
      have := eqMod_mul (eqMod_refl m (invg' * g)) hu2
      rwa [mul_zero] at this
    intro c
    have hf_eq : f = PowerSeries.X + u := by
      dsimp only [u]; rw [← add_assoc, add_comm PowerSeries.X f, add_assoc, ps_add_self, add_zero]
    rw [hf_eq]
    have hL := eqMod_linearize hu2 c
    have hR := eqMod_linearize hv2 c
    have hL' := eqMod_add hL (eqMod_refl m (J * PowerSeries.X ^ c))
    have heq_alg : (g * PowerSeries.X ^ c +
          (c : PowerSeries (ZMod 2)) * PowerSeries.X ^ (c - 1) * (g * u)) +
          J * PowerSeries.X ^ c =
        g' * PowerSeries.X ^ c +
          (c : PowerSeries (ZMod 2)) * PowerSeries.X ^ (c - 1) * (g' * v) := by
      rw [hgv]; dsimp only [g']; ring
    rw [heq_alg] at hL'
    exact eqMod_trans hL' (eqMod_symm hR)

/-- Explicit condition on coefficients for `g * u^2 ≡ 0 (mod X^m)` when `ord_m(g) = k`. -/
private lemma sq_zero_iff_coeff {m k : ℕ} {g u : PowerSeries (ZMod 2)}
    (_hk : k < m) (hg_lt : ∀ r < k, PowerSeries.coeff r g = 0)
    (hg_k : PowerSeries.coeff k g = 1) :
    EqMod m (g * u ^ 2) 0 ↔ ∀ d : ℕ, k + 2 * d < m → PowerSeries.coeff d u = 0 := by
  constructor
  · intro h d hd
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      have hkd := h (k + 2 * d) hd
      rw [map_zero, PowerSeries.coeff_mul] at hkd
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 2 * d),
          PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 (u ^ 2) =
          PowerSeries.coeff k g * PowerSeries.coeff (2 * d) (u ^ 2) := by
        rw [Finset.sum_eq_single (k, 2 * d)]
        · intro p hp hne
          have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases h1 : p.1 < k
          · rw [hg_lt p.1 h1, zero_mul]
          · have h2 : p.2 < 2 * d := by
              by_contra hge
              have : p.1 = k ∧ p.2 = 2 * d := by omega
              exact hne (Prod.ext this.1 this.2)
            by_cases hodd : p.2 % 2 = 1
            · rw [show p.2 = 2 * (p.2 / 2) + 1 by omega, coeff_sq_odd, mul_zero]
            · rw [show p.2 = 2 * (p.2 / 2) by omega, coeff_sq_even,
                ih (p.2 / 2) (by omega) (by omega), mul_zero]
        · intro hnot; exfalso; apply hnot
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      rw [hsum, hg_k, one_mul, coeff_sq_even] at hkd
      exact hkd
  · intro h r hr
    rw [map_zero, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 < k
    · rw [hg_lt p.1 h1, zero_mul]
    · by_cases hodd : p.2 % 2 = 1
      · rw [show p.2 = 2 * (p.2 / 2) + 1 by omega, coeff_sq_odd, mul_zero]
      · rw [show p.2 = 2 * (p.2 / 2) by omega, coeff_sq_even, h (p.2 / 2) (by omega), mul_zero]

/-! ### Part 3: Uniqueness of `(g mod X^m, f mod X^(m-k))` and exact counting -/

private lemma f_eqMod_of_same_col1 {m k : ℕ} {g f₁ f₂ : PowerSeries (ZMod 2)}
    (_hk : k < m) (hg_lt : ∀ r < k, PowerSeries.coeff r g = 0)
    (hg_k : PowerSeries.coeff k g = 1)
    (hcol1 : EqMod m (g * f₁) (g * f₂)) :
    EqMod (m - k) f₁ f₂ := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hkd := hcol1 (k + d) (by omega)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hkd
    have hsub : ∀ f : PowerSeries (ZMod 2),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + d), PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 f =
        PowerSeries.coeff k g * PowerSeries.coeff d f +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + d)).erase (k, d),
          PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 f := by
      intro f
      have hmem : (k, d) ∈ Finset.HasAntidiagonal.antidiagonal (k + d) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      rw [← Finset.add_sum_erase _ _ hmem]
    rw [hsub f₁, hsub f₂, hg_k, one_mul, one_mul] at hkd
    have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + d)).erase (k, d),
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 f₁ =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + d)).erase (k, d),
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 f₂ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ (k, d) := (Finset.mem_erase.mp hp).1
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      by_cases h1 : p.1 < k
      · rw [hg_lt p.1 h1, zero_mul, zero_mul]
      · have h2 : p.2 < d := by
          by_contra hge
          have : p.1 = k ∧ p.2 = d := by omega
          exact hne (Prod.ext this.1 this.2)
        rw [ih p.2 h2 (by omega)]
    rw [hrest] at hkd
    exact add_right_cancel hkd

private lemma graph_of_pair_eq {m : ℕ} {g₁ f₁ g₂ f₂ : PowerSeries (ZMod 2)}
    (k : ℕ) (hg_lt : ∀ r < k, PowerSeries.coeff r g₁ = 0)
    (hg : EqMod m g₁ g₂) (hf : EqMod (m - k) f₁ f₂) :
    ∀ c : ℕ, EqMod m (g₁ * f₁ ^ c) (g₂ * f₂ ^ c) := by
  intro c
  have h1 := eqMod_mul hg (eqMod_refl m (f₂ ^ c))
  refine eqMod_trans ?_ h1
  -- Show EqMod m (g₁ * f₁ ^ c) (g₁ * f₂ ^ c)
  have hfpow : EqMod (m - k) (f₁ ^ c) (f₂ ^ c) := eqMod_pow hf c
  intro r hr
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hlt : p.1 < k
  · rw [hg_lt p.1 hlt, zero_mul, zero_mul]
  · rw [hfpow p.2 (by omega)]

/-- Graph defined from a pair `(g, f)` on `Fin (m + 1)`. -/
private noncomputable def riordanGraph {m : ℕ} (g f : PowerSeries (ZMod 2)) :
    SimpleGraph (Fin (m + 1)) where
  Adj i j :=
    (j.1 < i.1 ∧ PowerSeries.coeff (i.1 - 1) (g * f ^ j.1) = 1) ∨
    (i.1 < j.1 ∧ PowerSeries.coeff (j.1 - 1) (g * f ^ i.1) = 1)
  symm := ⟨fun _ _ h => by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

private lemma riordanGraph_adj_of_lt {m : ℕ} (g f : PowerSeries (ZMod 2))
    {i j : Fin (m + 1)} (hij : j.1 < i.1) :
    (riordanGraph g f).Adj i j ↔ PowerSeries.coeff (i.1 - 1) (g * f ^ j.1) = 1 := by
  simp only [riordanGraph, hij, true_and, show ¬(i.1 < j.1) by omega, false_and, or_false]

private lemma isRiordanGraph_riordanGraph {m : ℕ} (g f : PowerSeries (ZMod 2))
    (hf0 : PowerSeries.constantCoeff f = 0) :
    IsRiordanGraph (riordanGraph (m := m) g f) :=
  ⟨g, f, hf0, fun _ _ hij => riordanGraph_adj_of_lt g f hij⟩

private lemma graph_ext_lt {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : ∀ i j : Fin n, j.1 < i.1 → (G₁.Adj i j ↔ G₂.Adj i j)) : G₁ = G₂ := by
  ext i j
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · rw [G₁.adj_comm, G₂.adj_comm]; exact h j i hlt
  · have : i = j := Fin.ext heq
    subst this; simp
  · exact h i j hgt

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_eq_one_iff_ne_zero (x : ZMod 2) : x = 1 ↔ x ≠ 0 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

private lemma zmod2_add_one_eq_one_iff (x : ZMod 2) : x + 1 = 1 ↔ ¬ (x = 1) := by
  rcases zmod2_cases x with rfl | rfl
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
    rw [h11]; simp

private lemma graph_compl_riordan_iff {m : ℕ} {g f : PowerSeries (ZMod 2)}
    (hf0 : PowerSeries.constantCoeff f = 0) :
    IsRiordanGraph (riordanGraph (m := m) g f)ᶜ ↔
      ∃ g' f' : PowerSeries (ZMod 2), PowerSeries.constantCoeff f' = 0 ∧
        ∀ c < m, EqMod m (g * f ^ c + J * PowerSeries.X ^ c) (g' * f' ^ c) := by
  constructor
  · rintro ⟨g', f', hf'0, hadj⟩
    refine ⟨g', f', hf'0, fun c hc r hr => ?_⟩
    by_cases hcr : c ≤ r
    · let i : Fin (m + 1) := ⟨r + 1, by omega⟩
      let j : Fin (m + 1) := ⟨c, by omega⟩
      have hij : j.1 < i.1 := by dsimp [i, j]; omega
      have hne : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
      have h1 := hadj i j hij
      rw [SimpleGraph.compl_adj, riordanGraph_adj_of_lt g f hij] at h1
      simp only [hne, ne_eq, not_false_eq_true, true_and] at h1
      have hi : i.1 - 1 = r := by simp [i]
      have hj : j.1 = c := rfl
      rw [hi, hj] at h1
      rw [map_add, coeff_J_mul_X_pow, if_pos hcr]
      have hiff : PowerSeries.coeff r (g * f ^ c) + 1 = 1 ↔
          PowerSeries.coeff r (g' * f' ^ c) = 1 := by
        rw [zmod2_add_one_eq_one_iff]; exact h1
      have ha := zmod2_cases (PowerSeries.coeff r (g * f ^ c) + 1)
      have hb := zmod2_cases (PowerSeries.coeff r (g' * f' ^ c))
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
    · rw [map_add, coeff_J_mul_X_pow, if_neg hcr, add_zero,
        coeff_mul_pow_eq_zero_of_lt hf0 (by omega),
        coeff_mul_pow_eq_zero_of_lt hf'0 (by omega)]
  · rintro ⟨g', f', hf'0, hcomp⟩
    refine ⟨g', f', hf'0, fun i j hij => ?_⟩
    have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    rw [SimpleGraph.compl_adj, riordanGraph_adj_of_lt g f hij]
    simp only [hne, ne_eq, not_false_eq_true, true_and]
    have hcr : j.1 ≤ i.1 - 1 := by omega
    have h1 := hcomp j.1 (by omega) (i.1 - 1) (by omega)
    rw [map_add, coeff_J_mul_X_pow, if_pos hcr] at h1
    rw [← h1, zmod2_add_one_eq_one_iff]

/-- Fix `m <= 2` case in `comp_implies_sq_zero` cleanly by requiring `hf0 : constantCoeff f = 0`. -/
private lemma comp_implies_sq_zero' {m : ℕ} {g f g' f' : PowerSeries (ZMod 2)}
    (hg0 : PowerSeries.coeff 0 g = 0) (hf0 : PowerSeries.constantCoeff f = 0)
    (hcomp : ∀ c < m, EqMod m (g * f ^ c + J * PowerSeries.X ^ c) (g' * f' ^ c)) :
    EqMod m (g * (f + PowerSeries.X) ^ 2) 0 := by
  by_cases hm : m ≤ 2
  · intro r hr
    rw [map_zero, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hu0 : PowerSeries.coeff 0 (f + PowerSeries.X) = 0 := by
      rw [map_add, PowerSeries.coeff_zero_eq_constantCoeff, hf0,
        PowerSeries.constantCoeff_X, add_zero]
    by_cases hp1 : p.1 = 0
    · rw [hp1, hg0, zero_mul]
    · have hp2 : p.2 = 0 := by omega
      rw [hp2, show (0 : ℕ) = 2 * 0 from rfl, coeff_sq_even, hu0, mul_zero]
  · have h0 := hcomp 0 (by omega)
    simp only [pow_zero, mul_one] at h0
    have hg'0 : PowerSeries.coeff 0 g' = 1 := by
      have := h0 0 (by omega)
      rw [map_add, hg0, coeff_J, zero_add] at this
      exact this.symm
    have hJ : EqMod m J (g + g') := by
      have := eqMod_add h0 (eqMod_refl m g)
      rw [add_comm g J, add_assoc, ps_add_self, add_zero] at this
      exact eqMod_trans this (by rw [add_comm]; exact eqMod_refl m _)
    have h1 := hcomp 1 (by omega)
    simp only [pow_one] at h1
    have h1' : EqMod m (g * (f + PowerSeries.X)) (g' * (f' + PowerSeries.X)) := by
      have hsub := eqMod_mul hJ (eqMod_refl m PowerSeries.X)
      have h1a := eqMod_trans (eqMod_add (eqMod_refl m (g * f)) (eqMod_symm hsub)) h1
      have h1b : g * f + (g + g') * PowerSeries.X = g * (f + PowerSeries.X) + g' * PowerSeries.X := by ring
      rw [h1b] at h1a
      have h1c := eqMod_add h1a (eqMod_refl m (g' * PowerSeries.X))
      rw [add_assoc, ps_add_self, add_zero] at h1c
      have h1d : g' * f' + g' * PowerSeries.X = g' * (f' + PowerSeries.X) := by ring
      rwa [h1d] at h1c
    have h2 := hcomp 2 (by omega)
    have h2' : EqMod m (g * (f + PowerSeries.X) ^ 2) (g' * (f' + PowerSeries.X) ^ 2) := by
      have hsub := eqMod_mul hJ (eqMod_refl m (PowerSeries.X ^ 2))
      have h2a := eqMod_trans (eqMod_add (eqMod_refl m (g * f ^ 2)) (eqMod_symm hsub)) h2
      have h2b : g * f ^ 2 + (g + g') * PowerSeries.X ^ 2 =
          g * (f + PowerSeries.X) ^ 2 + g' * PowerSeries.X ^ 2 := by
        rw [ps_sq_add]; ring
      rw [h2b] at h2a
      have h2c := eqMod_add h2a (eqMod_refl m (g' * PowerSeries.X ^ 2))
      rw [add_assoc, ps_add_self, add_zero] at h2c
      have h2d : g' * f' ^ 2 + g' * PowerSeries.X ^ 2 = g' * (f' + PowerSeries.X) ^ 2 := by
        rw [ps_sq_add]; ring
      rwa [h2d] at h2c
    have hsq1 : EqMod m (g ^ 2 * (f + PowerSeries.X) ^ 2) (g' ^ 2 * (f' + PowerSeries.X) ^ 2) := by
      have := eqMod_pow h1' 2
      rwa [mul_pow, mul_pow] at this
    have hmul2 : EqMod m (g' * g * (f + PowerSeries.X) ^ 2) (g' ^ 2 * (f' + PowerSeries.X) ^ 2) := by
      have := eqMod_mul (eqMod_refl m g') h2'
      rwa [← mul_assoc, ← mul_assoc, ← sq] at this
    have heq := eqMod_trans hmul2 (eqMod_symm hsq1)
    have hdiff := eqMod_iff_add_zero.mp heq
    have hfac : g' * g * (f + PowerSeries.X) ^ 2 + g ^ 2 * (f + PowerSeries.X) ^ 2 =
        (g + g') * (g * (f + PowerSeries.X) ^ 2) := by ring
    rw [hfac] at hdiff
    have hJmul := eqMod_trans (eqMod_mul hJ (eqMod_refl m (g * (f + PowerSeries.X) ^ 2))) hdiff
    have hJ0 : EqMod m (J * (g * (f + PowerSeries.X) ^ 2)) (J * 0) := by rwa [mul_zero]
    exact eqMod_mul_unit_cancel isUnit_J hJ0

/-! ### Part 4: Counting complement-closed Riordan graphs on `m + 1` vertices -/

private abbrev Both (n : ℕ) := {G : SimpleGraph (Fin n) // IsRiordanGraph G ∧ IsRiordanGraph Gᶜ}

/-- For `m ≥ 1`, the half of `Both (m + 1)` with `¬ G.Adj 1 0` (i.e. `g(0) = 0`). -/
private abbrev HalfBoth (m : ℕ) (hm : 1 ≤ m) :=
  {G : Both (m + 1) // ¬ G.1.Adj ⟨1, by omega⟩ ⟨0, by omega⟩}

/-- Bijection between `Both (m + 1)` and `HalfBoth m hm ⊕ HalfBoth m hm` via graph complementation. -/
private noncomputable def bothEquivSumHalf (m : ℕ) (hm : 1 ≤ m) :
    Both (m + 1) ≃ HalfBoth m hm ⊕ HalfBoth m hm := by
  classical
  let v1 : Fin (m + 1) := ⟨1, by omega⟩
  let v0 : Fin (m + 1) := ⟨0, by omega⟩
  have hvne : v1 ≠ v0 := fun heq => by
    have := congrArg Fin.val heq; dsimp [v1, v0] at this; omega
  exact
    { toFun := fun G =>
        if h : ¬ G.1.Adj v1 v0 then
          Sum.inl ⟨G, h⟩
        else
          Sum.inr ⟨⟨G.1ᶜ, G.2.2, by simpa using G.2.1⟩, by
            rw [SimpleGraph.compl_adj]; intro hc; exact h hc.2⟩
      invFun := fun s =>
        match s with
        | Sum.inl H => H.1
        | Sum.inr H => ⟨H.1.1ᶜ, H.1.2.2, by simpa using H.1.2.1⟩
      left_inv := fun G => by
        dsimp only
        split_ifs with h
        · ext1; simp
        · rfl
      right_inv := fun s => by
        cases s with
        | inl H =>
          dsimp only
          rw [dif_pos H.2]
        | inr H =>
          have h1 : ¬ ¬ H.1.1ᶜ.Adj v1 v0 := by
            rw [not_not, SimpleGraph.compl_adj]
            exact ⟨hvne, H.2⟩
          dsimp only
          rw [dif_neg h1]
          congr 1; ext1; ext1; simp }

/-- Explicit parameter space for `HalfBoth m` (`m ≥ 1`):
either `none` (the empty graph `g = 0`), or `some ⟨k, g_tail, u_tail⟩` where `1 ≤ k < m`,
`g_tail : Fin (m - 1 - k) → ZMod 2`, and `u_tail : Fin ((m - k) / 2) → ZMod 2`. -/
private abbrev Param (m : ℕ) :=
  Option (Σ k : Fin (m - 1), (Fin (m - 2 - k.1) → ZMod 2) × (Fin ((m - 1 - k.1) / 2) → ZMod 2))

private noncomputable def mkG {m : ℕ} (k : Fin (m - 1)) (gt : Fin (m - 2 - k.1) → ZMod 2) :
    PowerSeries (ZMod 2) :=
  PowerSeries.mk fun r =>
    if r = k.1 + 1 then 1
    else if h : k.1 + 2 ≤ r ∧ r < m then gt ⟨r - (k.1 + 2), by omega⟩
    else 0

private noncomputable def mkF {m : ℕ} (k : Fin (m - 1)) (ut : Fin ((m - 1 - k.1) / 2) → ZMod 2) :
    PowerSeries (ZMod 2) :=
  PowerSeries.X + PowerSeries.mk fun d =>
    if h : m ≤ (k.1 + 1) + 2 * d ∧ d < m - (k.1 + 1) then
      ut ⟨d - (m - (k.1 + 1) - (m - 1 - k.1) / 2), by omega⟩
    else 0

private lemma mkG_props {m : ℕ} (k : Fin (m - 1)) (gt : Fin (m - 2 - k.1) → ZMod 2) :
    PowerSeries.coeff 0 (mkG k gt) = 0 ∧
    (∀ r < k.1 + 1, PowerSeries.coeff r (mkG k gt) = 0) ∧
    PowerSeries.coeff (k.1 + 1) (mkG k gt) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mkG]
  · intro r hr
    have hk2 := k.2
    simp only [mkG, PowerSeries.coeff_mk]
    rw [if_neg (by omega), dif_neg (by omega)]
  · simp [mkG]

private lemma mkF_props {m : ℕ} (k : Fin (m - 1)) (ut : Fin ((m - 1 - k.1) / 2) → ZMod 2) :
    PowerSeries.constantCoeff (mkF k ut) = 0 ∧
    ∀ d : ℕ, (k.1 + 1) + 2 * d < m → PowerSeries.coeff d (mkF k ut + PowerSeries.X) = 0 := by
  constructor
  · simp only [mkF, map_add, PowerSeries.constantCoeff_X, zero_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    have hk2 := k.2
    have hlt : k.1 + 1 + 2 * 0 < m := by omega
    rw [dif_neg (by omega)]
  · intro d hd
    have hrew : mkF k ut + PowerSeries.X = PowerSeries.mk fun d =>
        if h : m ≤ (k.1 + 1) + 2 * d ∧ d < m - (k.1 + 1) then
          ut ⟨d - (m - (k.1 + 1) - (m - 1 - k.1) / 2), by omega⟩
        else 0 := by
      dsimp only [mkF]
      rw [add_comm PowerSeries.X, add_assoc, ps_add_self, add_zero]
    rw [hrew, PowerSeries.coeff_mk, dif_neg (by omega)]

private noncomputable def paramToHalf {m : ℕ} (hm : 1 ≤ m) : Param m → HalfBoth m hm
  | none =>
    ⟨⟨riordanGraph 0 0,
      isRiordanGraph_riordanGraph 0 0 (map_zero _),
      (graph_compl_riordan_iff (map_zero _)).mpr
        ⟨J, PowerSeries.X, PowerSeries.constantCoeff_X, fun c _ => by simp; exact eqMod_refl m _⟩⟩,
      by rw [riordanGraph_adj_of_lt 0 0 (show (0 : ℕ) < 1 by omega)]; simp⟩
  | some ⟨k, gt, ut⟩ =>
    let g := mkG k gt
    let f := mkF k ut
    have hgp := mkG_props k gt
    have hfp := mkF_props k ut
    have hu2 : EqMod m (g * (f + PowerSeries.X) ^ 2) 0 :=
      (sq_zero_iff_coeff (by have := k.2; omega) hgp.2.1 hgp.2.2).mpr hfp.2
    ⟨⟨riordanGraph g f,
      isRiordanGraph_riordanGraph g f hfp.1,
      by
        rcases sq_zero_implies_comp hgp.1 hfp.1 hu2 with ⟨g', f', hf'0, hcomp⟩
        exact (graph_compl_riordan_iff hfp.1).mpr ⟨g', f', hf'0, fun c _ => hcomp c⟩⟩,
      by
        rw [riordanGraph_adj_of_lt g f (show (0 : ℕ) < 1 by omega)]
        simp only [Nat.sub_self, pow_zero, mul_one, g, hgp.1, zero_ne_one, not_false_eq_true]⟩

private lemma paramToHalf_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (paramToHalf (m := m) hm) := by
  constructor
  · -- Injective
    intro p₁ p₂ heq
    have hG : (paramToHalf hm p₁).1.1 = (paramToHalf hm p₂).1.1 := congrArg (fun x => x.1.1) heq
    cases p₁ with
    | none =>
      cases p₂ with
      | none => rfl
      | some s₂ =>
        rcases s₂ with ⟨k₂, gt₂, ut₂⟩
        exfalso
        let i : Fin (m + 1) := ⟨k₂.1 + 2, by omega⟩
        let j : Fin (m + 1) := ⟨0, by omega⟩
        have hadj := congrArg (fun G : SimpleGraph (Fin (m + 1)) => G.Adj i j) hG
        simp only [paramToHalf, riordanGraph_adj_of_lt _ _ (show j.1 < i.1 by dsimp [i, j]; omega)] at hadj
        dsimp [i, j] at hadj
        simp only [pow_zero, mul_one, map_zero, zero_ne_one] at hadj
        have h1 : PowerSeries.coeff (k₂.1 + 1) (mkG k₂ gt₂) = 1 := (mkG_props k₂ gt₂).2.2
        rw [h1] at hadj
        simp at hadj
    | some s₁ =>
      rcases s₁ with ⟨k₁, gt₁, ut₁⟩
      cases p₂ with
      | none =>
        exfalso
        let i : Fin (m + 1) := ⟨k₁.1 + 2, by omega⟩
        let j : Fin (m + 1) := ⟨0, by omega⟩
        have hadj := congrArg (fun G : SimpleGraph (Fin (m + 1)) => G.Adj i j) hG
        simp only [paramToHalf, riordanGraph_adj_of_lt _ _ (show j.1 < i.1 by dsimp [i, j]; omega)] at hadj
        dsimp [i, j] at hadj
        simp only [pow_zero, mul_one, map_zero, zero_ne_one] at hadj
        have h1 : PowerSeries.coeff (k₁.1 + 1) (mkG k₁ gt₁) = 1 := (mkG_props k₁ gt₁).2.2
        rw [h1] at hadj
        simp at hadj
      | some s₂ =>
        rcases s₂ with ⟨k₂, gt₂, ut₂⟩
        -- Column 0 equality gives EqMod m (mkG k₁ gt₁) (mkG k₂ gt₂)
        have hg_eq : EqMod m (mkG k₁ gt₁) (mkG k₂ gt₂) := by
          intro r hr
          let i : Fin (m + 1) := ⟨r + 1, by omega⟩
          let j : Fin (m + 1) := ⟨0, by omega⟩
          have hadj := congrArg (fun G : SimpleGraph (Fin (m + 1)) => G.Adj i j) hG
          simp only [paramToHalf, riordanGraph_adj_of_lt _ _ (show j.1 < i.1 by dsimp [i, j]; omega)] at hadj
          dsimp [i, j] at hadj
          simp only [pow_zero, mul_one] at hadj
          have h1 := zmod2_cases (PowerSeries.coeff r (mkG k₁ gt₁))
          have h2 := zmod2_cases (PowerSeries.coeff r (mkG k₂ gt₂))
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
        -- Hence k₁ = k₂
        have hk_eq : k₁ = k₂ := by
          apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := (mkG_props k₁ gt₁).2.2
            have h2 := (mkG_props k₂ gt₂).2.1 (k₁.1 + 1) (by omega)
            have h3 := hg_eq (k₁.1 + 1) (by omega)
            rw [h1, h2] at h3; exact one_ne_zero h3
          · have h1 := (mkG_props k₂ gt₂).2.2
            have h2 := (mkG_props k₁ gt₁).2.1 (k₂.1 + 1) (by omega)
            have h3 := hg_eq (k₂.1 + 1) (by omega)
            rw [h1, h2] at h3; exact zero_ne_one h3
        subst hk_eq
        -- Hence gt₁ = gt₂
        have hgt_eq : gt₁ = gt₂ := by
          funext idx
          have h3 := hg_eq (k₁.1 + 2 + idx.1) (by omega)
          simp only [mkG, PowerSeries.coeff_mk,
            show ¬(k₁.1 + 2 + idx.1 = k₁.1 + 1) by omega, ↓reduceIte,
            show k₁.1 + 2 ≤ k₁.1 + 2 + idx.1 ∧ k₁.1 + 2 + idx.1 < m by omega, ] at h3
          simpa [Nat.add_sub_cancel_left] using h3
        subst hgt_eq
        -- Column 1 equality gives EqMod m (g * f₁) (g * f₂)
        have hcol1 : EqMod m (mkG k₁ gt₁ * mkF k₁ ut₁) (mkG k₁ gt₁ * mkF k₁ ut₂) := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0
            rw [← pow_one (mkF k₁ ut₁), ← pow_one (mkF k₁ ut₂),
              coeff_mul_pow_eq_zero_of_lt (c := 1) (mkF_props k₁ ut₁).1 (by omega),
              coeff_mul_pow_eq_zero_of_lt (c := 1) (mkF_props k₁ ut₂).1 (by omega)]
          · let i : Fin (m + 1) := ⟨r + 1, by omega⟩
            let j : Fin (m + 1) := ⟨1, by omega⟩
            have hadj := congrArg (fun G : SimpleGraph (Fin (m + 1)) => G.Adj i j) hG
            simp only [paramToHalf, riordanGraph_adj_of_lt _ _ (show j.1 < i.1 by dsimp [i, j]; omega)] at hadj
            dsimp [i, j] at hadj
            simp only [pow_one] at hadj
            have h1 := zmod2_cases (PowerSeries.coeff r (mkG k₁ gt₁ * mkF k₁ ut₁))
            have h2 := zmod2_cases (PowerSeries.coeff r (mkG k₁ gt₁ * mkF k₁ ut₂))
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
        have hf_eq := f_eqMod_of_same_col1 (by omega) (mkG_props k₁ gt₁).2.1
          (mkG_props k₁ gt₁).2.2 hcol1
        have hut_eq : ut₁ = ut₂ := by
          funext idx
          set d := (m - (k₁.1 + 1) - (m - 1 - k₁.1) / 2) + idx.1
          have hd : d < m - (k₁.1 + 1) := by dsimp [d]; omega
          have h3 := hf_eq d hd
          have hd_cond : m ≤ k₁.1 + 1 + 2 * d ∧ d < m - (k₁.1 + 1) := by dsimp [d]; omega
          simp only [mkF, map_add, PowerSeries.coeff_mk, dif_pos hd_cond] at h3
          have h4 := add_left_cancel h3
          simpa [d] using h4
        subst hut_eq
        rfl
  · -- Surjective
    intro ⟨⟨G, hGR, hGcR⟩, hnot0⟩
    rcases hGR with ⟨g, f, hf0, hadj⟩
    have hG_eq : G = riordanGraph g f := by
      apply graph_ext_lt
      intro i j hij
      rw [hadj i j hij, riordanGraph_adj_of_lt g f hij]
    have hg0 : PowerSeries.coeff 0 g = 0 := by
      have h1 := hadj ⟨1, by omega⟩ ⟨0, by omega⟩ (show (0 : ℕ) < 1 by omega)
      simp only [Nat.sub_self, pow_zero, mul_one] at h1
      have hne : PowerSeries.coeff 0 g ≠ 1 := fun h => hnot0 (h1.mpr h)
      rcases zmod2_cases (PowerSeries.coeff 0 g) with h | h
      · exact h
      · exact absurd h hne
    by_cases hall0 : ∀ r < m, PowerSeries.coeff r g = 0
    · refine ⟨none, ?_⟩
      ext1; ext1; dsimp only
      rw [hG_eq]
      apply graph_ext_lt
      intro i j hij
      simp only [paramToHalf, riordanGraph_adj_of_lt _ _ hij, zero_mul, map_zero, zero_ne_one]
      have hzero : PowerSeries.coeff (i.1 - 1) (g * f ^ j.1) = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [hall0 p.1 (by omega), zero_mul]
      rw [hzero]; simp
    · push Not at hall0
      classical
      set k0 := Nat.find hall0
      have hk0_spec : k0 < m ∧ PowerSeries.coeff k0 g ≠ 0 := Nat.find_spec hall0
      have hk0_lt : k0 < m := hk0_spec.1
      have hk0_pos : 1 ≤ k0 := by
        by_contra h0
        have : k0 = 0 := by omega
        rw [this] at hk0_spec
        exact hk0_spec.2 hg0
      have hk0_g : PowerSeries.coeff k0 g = 1 :=
        (zmod2_eq_one_iff_ne_zero _).mpr hk0_spec.2
      have hk0_zero : ∀ r < k0, PowerSeries.coeff r g = 0 := by
        intro r hr
        by_contra hne
        exact Nat.find_min hall0 hr ⟨by omega, hne⟩
      have hcomp_ex : ∃ g' f' : PowerSeries (ZMod 2), PowerSeries.constantCoeff f' = 0 ∧
          ∀ c < m, EqMod m (g * f ^ c + J * PowerSeries.X ^ c) (g' * f' ^ c) := by
        rw [← graph_compl_riordan_iff hf0, ← hG_eq]
        exact hGcR
      rcases hcomp_ex with ⟨g', f', _, hcomp⟩
      have hu2 := comp_implies_sq_zero' hg0 hf0 hcomp
      have hu_coeff := (sq_zero_iff_coeff hk0_lt hk0_zero hk0_g).mp hu2
      let k : Fin (m - 1) := ⟨k0 - 1, by omega⟩
      let gt : Fin (m - 2 - k.1) → ZMod 2 := fun idx => PowerSeries.coeff (k.1 + 2 + idx.1) g
      let ut : Fin ((m - 1 - k.1) / 2) → ZMod 2 := fun idx =>
        PowerSeries.coeff ((m - (k.1 + 1) - (m - 1 - k.1) / 2) + idx.1) (f + PowerSeries.X)
      refine ⟨some ⟨k, gt, ut⟩, ?_⟩
      ext1; ext1; dsimp only
      rw [hG_eq]
      apply graph_ext_lt
      intro i j hij
      simp only [paramToHalf, riordanGraph_adj_of_lt _ _ hij]
      have hgeq : EqMod m (mkG k gt) g := by
        intro r hr
        simp only [mkG, PowerSeries.coeff_mk]
        split_ifs with h1 h2
        · rw [show r = k0 by dsimp [k] at h1; omega, hk0_g]
        · dsimp only [gt]
          have hidx : k.1 + 2 + (r - (k.1 + 2)) = r := by omega
          rw [hidx]
        · have hrlt : r < k0 := by dsimp [k] at h1 h2; omega
          exact (hk0_zero r hrlt).symm
      have hfeq : EqMod (m - k0) (mkF k ut) f := by
        intro d hd
        have hrew : mkF k ut = PowerSeries.X + PowerSeries.mk fun d =>
            if h : m ≤ (k.1 + 1) + 2 * d ∧ d < m - (k.1 + 1) then
              ut ⟨d - (m - (k.1 + 1) - (m - 1 - k.1) / 2), by omega⟩
            else 0 := rfl
        have hadd : PowerSeries.coeff d (mkF k ut + PowerSeries.X) =
            PowerSeries.coeff d (f + PowerSeries.X) := by
          have h1 : mkF k ut + PowerSeries.X = PowerSeries.mk fun d =>
              if h : m ≤ (k.1 + 1) + 2 * d ∧ d < m - (k.1 + 1) then
                ut ⟨d - (m - (k.1 + 1) - (m - 1 - k.1) / 2), by omega⟩
              else 0 := by
            rw [hrew, add_comm PowerSeries.X, add_assoc, ps_add_self, add_zero]
          rw [h1, PowerSeries.coeff_mk]
          split_ifs with hcond
          · dsimp only [ut]
            have hidx : m - (k.1 + 1) - (m - 1 - k.1) / 2 + (d - (m - (k.1 + 1) - (m - 1 - k.1) / 2)) = d := by
              omega
            rw [hidx]
          · have hlt : k0 + 2 * d < m := by dsimp [k] at hcond ⊢; omega
            exact (hu_coeff d hlt).symm
        rw [map_add, map_add] at hadd
        exact add_right_cancel hadd
      have hgf := graph_of_pair_eq k0 (fun r hr => by
          have := (mkG_props k gt).2.1 r (by dsimp [k]; omega); exact this) hgeq hfeq j.1
        (i.1 - 1) (by omega)
      rw [hgf]

private lemma card_param (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (Param m) = 1 + ∑ r ∈ Finset.Icc 1 (m - 1), 2 ^ (r - 1 + r / 2) := by
  classical
  rw [Fintype.card_option, Fintype.card_sigma, add_comm]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ (m - 2 - k + (m - 1 - k) / 2))]
  refine Finset.sum_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 := Finset.mem_range.mp hk₁
    have h2 := Finset.mem_range.mp hk₂
    omega
  · intro r hr
    have hr' := Finset.mem_Icc.mp hr
    exact ⟨m - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    congr 1; omega

private lemma a401496_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    a401496 n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ (3 * (k - 1) / 2) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    unfold a401496
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)),
      Finset.sum_empty, add_zero]
    have huniq : Unique (Both 1) :=
      { default := ⟨⊥, ⟨0, 0, map_zero _, fun i j hij => by omega⟩,
          ⟨0, 0, map_zero _, fun i j hij => by omega⟩⟩
        uniq := fun G => by
          ext1; apply graph_ext_lt; intro i j hij; omega }
    exact Fintype.card_unique
  · set m := n - 1
    have hm : 1 ≤ m := by omega
    have hnm : n = m + 1 := by omega
    unfold a401496
    rw [if_neg (by omega : n ≠ 0), hnm]
    have hcard : Fintype.card (Both (m + 1)) = 2 * Fintype.card (Param m) := by
      have h1 := Fintype.card_congr (bothEquivSumHalf m hm)
      rw [Fintype.card_sum] at h1
      have h2 := Fintype.card_congr (Equiv.ofBijective (paramToHalf hm) (paramToHalf_bijective hm))
      omega
    rw [hcard, card_param m hm, mul_add, mul_one, Finset.mul_sum]
    have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero]
    have hshift : ∑ r ∈ Finset.Icc 1 (m - 1), 2 * 2 ^ (r - 1 + r / 2) =
        ∑ k ∈ Finset.Icc 2 m, 2 ^ (3 * (k - 1) / 2) := by
      refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; have hr' := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r₁ _ r₂ _ h; omega
      · intro k hk; have hk' := Finset.mem_Icc.mp hk
        exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        have hr' := Finset.mem_Icc.mp hr
        rw [← pow_succ']
        congr 1; omega
    rw [hshift]; omega

/-! ### Part 5: Deriving all five OEIS conjectures from the exact sum formula -/

private lemma conj_diff : ∀ n : ℕ, 1 ≤ n →
    a401496 (n + 1) - a401496 n = 2 ^ (3 * (n - 1) / 2) := by
  intro n hn
  rw [a401496_eq_sum (n + 1) (by omega), a401496_eq_sum n hn, Nat.add_sub_cancel]
  rw [show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1)]
  simp only [Nat.add_sub_cancel, ← add_assoc, add_tsub_cancel_left]

private lemma conj_a113836 : ∀ n : ℕ, 1 ≤ n → a401496 n = a113836 (n - 1) + 1 := by
  intro n hn
  rw [a401496_eq_sum n hn, add_comm]
  congr 1
  unfold a113836
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  unfold a001651
  rw [if_neg (by omega), Nat.add_sub_cancel]

private lemma conj_closed_even : ∀ k : ℕ, 1 ≤ k →
    (a401496 (2 * k) : ℚ) = (10 * (8 : ℚ) ^ (k - 1) + 4) / 7 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h2 := a401496_eq_sum 2 (by omega)
      norm_num at h2 ⊢
      rw [h2]; norm_num
    | succ k =>
      have hih := ih (by omega)
      have hd1 := conj_diff (2 * (k + 1)) (by omega)
      have hd2 := conj_diff (2 * (k + 1) + 1) (by omega)
      have hle1 : a401496 (2 * (k + 1)) ≤ a401496 (2 * (k + 1) + 1) := by
        rw [a401496_eq_sum (2 * (k + 1)) (by omega), a401496_eq_sum (2 * (k + 1) + 1) (by omega)]
        gcongr; omega
      have hle2 : a401496 (2 * (k + 1) + 1) ≤ a401496 (2 * (k + 2)) := by
        rw [a401496_eq_sum (2 * (k + 1) + 1) (by omega), a401496_eq_sum (2 * (k + 2)) (by omega)]
        gcongr; omega
      have hstep : a401496 (2 * (k + 2)) =
          a401496 (2 * (k + 1)) + 2 ^ (3 * k + 1) + 2 ^ (3 * k + 3) := by
        have e1 : 3 * (2 * (k + 1) - 1) / 2 = 3 * k + 1 := by omega
        have e2 : 3 * (2 * (k + 1) + 1 - 1) / 2 = 3 * k + 3 := by omega
        rw [e1] at hd1; rw [e2] at hd2
        rw [show 2 * (k + 2) = 2 * (k + 1) + 1 + 1 by omega] at hle2 ⊢
        omega
      have hcast : (a401496 (2 * (k + 2)) : ℚ) =
          (a401496 (2 * (k + 1)) : ℚ) + (2 : ℚ) ^ (3 * k + 1) + (2 : ℚ) ^ (3 * k + 3) := by
        exact_mod_cast hstep
      rw [hcast, hih]
      simp only [Nat.add_sub_cancel]
      have hpow1 : (2 : ℚ) ^ (3 * k + 1) = 2 * (8 : ℚ) ^ k := by
        rw [pow_add, pow_mul]; norm_num; ring
      have hpow2 : (2 : ℚ) ^ (3 * k + 3) = 8 * (8 : ℚ) ^ k := by
        rw [pow_add, pow_mul]; norm_num; ring
      rw [hpow1, hpow2, pow_succ]
      ring

private lemma conj_closed_odd : ∀ k : ℕ,
    (a401496 (2 * k + 1) : ℚ) = (3 * (8 : ℚ) ^ k + 4) / 7 := by
  intro k
  cases k with
  | zero =>
    have h1 := a401496_eq_sum 1 (by omega)
    norm_num at h1 ⊢
    exact h1
  | succ k =>
    have hev := conj_closed_even (k + 1) (by omega)
    have hd := conj_diff (2 * (k + 1)) (by omega)
    have hle : a401496 (2 * (k + 1)) ≤ a401496 (2 * (k + 1) + 1) := by
      rw [a401496_eq_sum (2 * (k + 1)) (by omega), a401496_eq_sum (2 * (k + 1) + 1) (by omega)]
      gcongr; omega
    have hstep : a401496 (2 * (k + 1) + 1) = a401496 (2 * (k + 1)) + 2 ^ (3 * k + 1) := by
      have e1 : 3 * (2 * (k + 1) - 1) / 2 = 3 * k + 1 := by omega
      rw [e1] at hd; omega
    have hcast : (a401496 (2 * (k + 1) + 1) : ℚ) =
        (a401496 (2 * (k + 1)) : ℚ) + (2 : ℚ) ^ (3 * k + 1) := by
      exact_mod_cast hstep
    rw [hcast, hev]
    simp only [Nat.add_sub_cancel]
    have hpow : (2 : ℚ) ^ (3 * k + 1) = 2 * (8 : ℚ) ^ k := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [hpow, pow_succ]
    ring

private lemma conj_rec : ∀ n : ℕ, 3 ≤ n → a401496 n = 8 * a401496 (n - 2) - 4 := by
  intro n hn
  have hq : (a401496 n : ℚ) = 8 * (a401496 (n - 2) : ℚ) - 4 := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : 2 ≤ k := by omega
      rw [show n = 2 * k by omega, show 2 * k - 2 = 2 * (k - 1) by omega,
        conj_closed_even k (by omega), conj_closed_even (k - 1) (by omega)]
      have hpow : (8 : ℚ) ^ (k - 1) = 8 * (8 : ℚ) ^ (k - 1 - 1) := by
        rw [← pow_succ', show k - 1 - 1 + 1 = k - 1 by omega]
      rw [hpow]; ring
    · have hk1 : 1 ≤ k := by omega
      rw [hk, show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega,
        conj_closed_odd k, conj_closed_odd (k - 1)]
      have hpow : (8 : ℚ) ^ k = 8 * (8 : ℚ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      rw [hpow]; ring
  have hge : 1 ≤ a401496 (n - 2) := by
    rw [a401496_eq_sum (n - 2) (by omega)]; omega
  have hq' : ((a401496 n + 4 : ℕ) : ℚ) = ((8 * a401496 (n - 2) : ℕ) : ℚ) := by
    push_cast; linarith
  have hnat : a401496 n + 4 = 8 * a401496 (n - 2) := by exact_mod_cast hq'
  omega

private lemma a401496_init :
    a401496 0 = 0 ∧ a401496 1 = 1 ∧ a401496 2 = 2 ∧ a401496 3 = 4 := by
  refine ⟨by simp [a401496], ?_, ?_, ?_⟩
  · have := a401496_eq_sum 1 (by omega); simpa using this
  · have := a401496_eq_sum 2 (by omega); simpa using this
  · have := a401496_eq_sum 3 (by omega); norm_num at this; exact this

private lemma conj_gf :
    gf * ((1 - PowerSeries.X) * (1 - 8 * PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 - 2 * PowerSeries.X) * (1 + 3 * PowerSeries.X) := by
  ext n
  have hpoly : ((1 - PowerSeries.X : PowerSeries ℤ) * (1 - 8 * PowerSeries.X ^ 2)) =
      1 - PowerSeries.X - PowerSeries.C 8 * PowerSeries.X ^ 2 +
        PowerSeries.C 8 * PowerSeries.X ^ 3 := by
    simp only [map_ofNat]; ring
  have hrhs : (PowerSeries.X * (1 - 2 * PowerSeries.X) * (1 + 3 * PowerSeries.X) : PowerSeries ℤ) =
      PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.C 6 * PowerSeries.X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [hpoly, hrhs, mul_add, mul_sub, mul_sub, mul_one,
    map_add, map_sub, map_sub, map_sub, map_add,
    ← mul_assoc, mul_comm gf (PowerSeries.C 8), mul_assoc, PowerSeries.coeff_C_mul,
    ← mul_assoc, mul_comm gf (PowerSeries.C 8), mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul,
    show gf * (PowerSeries.X : PowerSeries ℤ) = gf * PowerSeries.X ^ 1 by rw [pow_one],
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  simp only [gf, PowerSeries.coeff_mk]
  obtain ⟨h0, h1, h2, h3⟩ := a401496_init
  match n with
  | 0 => simp [h0]
  | 1 => simp [h0, h1]
  | 2 => simp [h0, h1, h2]
  | 3 => simp [h0, h1, h2, h3]
  | m + 4 =>
    have r1 := conj_rec (m + 4) (by omega)
    have r2 := conj_rec (m + 3) (by omega)
    have g1 : 1 ≤ a401496 (m + 2) := by rw [a401496_eq_sum _ (by omega)]; omega
    have g2 : 1 ≤ a401496 (m + 1) := by rw [a401496_eq_sum _ (by omega)]; omega
    simp only [show ¬(m + 4 = 1) by omega, show ¬(m + 4 = 2) by omega,
      show ¬(m + 4 = 3) by omega, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
      show 3 ≤ m + 4 by omega, ite_true, ite_false,
      show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega]
    simp only [show m + 4 - 2 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at r1 r2
    omega

theorem solve :
    (∀ n : ℕ, 3 ≤ n → a401496 n = 8 * a401496 (n - 2) - 4) ∧
    (∀ n : ℕ, 1 ≤ n → a401496 (n + 1) - a401496 n = 2 ^ (3 * (n - 1) / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → a401496 n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ (3 * (k - 1) / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → a401496 n = a113836 (n - 1) + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (a401496 (2 * k) : ℚ) = (10 * (8 : ℚ) ^ (k - 1) + 4) / 7) ∧
    (∀ k : ℕ, (a401496 (2 * k + 1) : ℚ) = (3 * (8 : ℚ) ^ k + 4) / 7) ∧
    gf * ((1 - PowerSeries.X) * (1 - 8 * PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 - 2 * PowerSeries.X) * (1 + 3 * PowerSeries.X) :=
  ⟨conj_rec, conj_diff, a401496_eq_sum, conj_a113836, conj_closed_even, conj_closed_odd, conj_gf⟩

end OMA.A401496Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a401496.main :=
  OMA.A401496Proof.solve
