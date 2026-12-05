import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21
import Mathlib

/-!
# Major-arc Fourier L2 suppression and Gowers U^(k-1) non-uniformity in ZMod P

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21.H3` to three hypotheses:
- `H1`: Discrete Plancherel / progression-convolution L2 energy identity.
- `H2`: Generalized von Neumann theorem on `ZMod P` for prime `P ≥ k ≥ 2`.
- `H3`: Logarithmic power saving in prime cyclic groups `ZMod P` for `k`-AP-free sets
  having both suppressed major-arc L2 Fourier energy and large Gowers `U^(k-1)` norm.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2

open Filter Real

def H1 : Prop :=
  ∀ (N P q M : ℕ) (T : Finset ℕ), T ⊆ Finset.Icc 1 N → 2 * N < P → M * q ≤ N →
    ∑ t ∈ Finset.range P,
      ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 *
      ‖∑ j ∈ Finset.range M,
        Complex.exp ((2 * Real.pi * (t : ℝ) * (j : ℝ) * (q : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 =
    (P : ℝ) * ∑ u ∈ Finset.range P,
      ((((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) ^ 2)

def H2 : Prop :=
  ∀ (k P : ℕ) [Fact P.Prime], 2 ≤ k → k ≤ P → ∀ A : Finset (ZMod P),
    |(((Finset.univ.filter (fun p : ZMod P × ZMod P ↦
        ∀ i < k, p.1 + (i : ZMod P) * p.2 ∈ A)).card : ℝ) / (P : ℝ) ^ 2) -
      ((A.card : ℝ) / (P : ℝ)) ^ k| ^ (2 ^ (k - 1)) ≤
    ((k : ℝ) ^ (2 ^ (k - 1)) / (P : ℝ) ^ k) *
      ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
        ∏ ω : Fin (k - 1) → Bool,
          ((if x + ∑ j : Fin (k - 1), (if ω j then h j else 0) ∈ A then (1 : ℝ) else 0) -
            (A.card : ℝ) / (P : ℝ))

def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop, ∀ [Fact P.Prime],
    ∀ A : Finset (ZMod P),
      (¬ ∃ a d : ZMod P, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod P) * d ∈ A) →
      (∀ q M : ℕ, 1 ≤ q → q ≤ ⌊Real.log (P : ℝ)⌋₊ / 4 →
        P ≤ (⌊Real.log (P : ℝ)⌋₊ / 4) * M → 4 * M * q ≤ P →
        ∑ t ∈ (Finset.range P).filter (fun t ↦
          6 * M * ((t * q) % P) ≤ P ∨ 6 * M * (P - (t * q) % P) ≤ P),
          ‖∑ y ∈ A,
            Complex.exp ((2 * Real.pi * (t : ℝ) * (y.val : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 ≤
        32 * (A.card : ℝ) ^ 2) →
      ((A.card : ℝ) / (P : ℝ)) ^ (k * 2 ^ (k - 1)) ≤
        ((2 * (k : ℝ)) ^ (2 ^ (k - 1)) / (P : ℝ) ^ k) *
          ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
            ∏ ω : Fin (k - 1) → Bool,
              ((if x + ∑ j : Fin (k - 1), (if ω j then h j else 0) ∈ A then (1 : ℝ) else 0) -
                (A.card : ℝ) / (P : ℝ)) →
      (A.card : ℝ) ≤ (P : ℝ) / Real.log (P : ℝ) ^ (1 + ε)

lemma shift_card_le {N Q q M : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N)
    (hreg : ∀ a q M : ℕ, 1 ≤ q → q ≤ Q → N ≤ Q * M →
      (∀ i < M, a + i * q ∈ Finset.Icc 1 N) →
      N * ((Finset.range M).filter (fun i ↦ a + i * q ∈ T)).card ≤ 2 * M * T.card)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hNM : N ≤ Q * M) (hMq : M * q ≤ N) (u : ℕ) :
    N * ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card ≤
      2 * M * T.card := by
  set S := (Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T) with hSdef
  by_cases hne : S.Nonempty
  · let j0 := S.min' hne
    have hj0_mem : j0 ∈ S := Finset.min'_mem S hne
    have hj0_f := Finset.mem_filter.mp hj0_mem
    have hj0_lt : j0 < M := Finset.mem_range.mp hj0_f.1
    have hj0_ge : N ≤ u + j0 * q := hj0_f.2.1
    set x0 := u + j0 * q - N with hx0def
    have hx0_T : x0 ∈ T := hj0_f.2.2
    have hx0_icc : 1 ≤ x0 ∧ x0 ≤ N := Finset.mem_Icc.mp (hT hx0_T)
    have hstep : ∀ j ∈ S, j0 ≤ j ∧ j < M ∧ u + j * q - N = x0 + (j - j0) * q ∧
        x0 + (j - j0) * q ∈ T := by
      intro j hj
      have hj_le : j0 ≤ j := Finset.min'_le S j hj
      have hj_f := Finset.mem_filter.mp hj
      have hj_lt : j < M := Finset.mem_range.mp hj_f.1
      have hmul : j * q = j0 * q + (j - j0) * q := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hj_le]
      have heq : u + j * q - N = x0 + (j - j0) * q := by
        rw [hx0def]
        omega
      exact ⟨hj_le, hj_lt, heq, heq ▸ hj_f.2.2⟩
    by_cases hbranch : x0 + (M - 1) * q ≤ N
    · have hP : ∀ i < M, x0 + i * q ∈ Finset.Icc 1 N := by
        intro i hi
        have hi_le : i ≤ M - 1 := by omega
        have him : i * q ≤ (M - 1) * q := Nat.mul_le_mul_right q hi_le
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard : S.card ≤ ((Finset.range M).filter (fun i ↦ x0 + i * q ∈ T)).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ j - j0) ?_ ?_
        · intro j hj
          obtain ⟨_, hj_lt, _, hmem⟩ := hstep j hj
          dsimp only
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
        · intro j1 hj1 j2 hj2 heq
          have h1 := (hstep j1 hj1).1
          have h2 := (hstep j2 hj2).1
          dsimp only at heq
          omega
      exact (Nat.mul_le_mul_left N hcard).trans (hreg x0 q M hq1 hqQ hNM hP)
    · have hbranch' : N < x0 + (M - 1) * q := Nat.lt_of_not_ge hbranch
      have hM1 : 1 ≤ M := by omega
      set r := (N - x0) / q with hrdef
      have hr_le : x0 + r * q ≤ N := by
        have h1 : r * q ≤ N - x0 := Nat.div_mul_le_self (N - x0) q
        omega
      have hr_lt : N < x0 + (r + 1) * q := by
        have hmod : (N - x0) % q < q := Nat.mod_lt (N - x0) (by omega)
        have hdiv : q * r + (N - x0) % q = N - x0 := Nat.div_add_mod (N - x0) q
        have hmul : (r + 1) * q = q * r + q := by ring
        omega
      have hr_lt_M : r < M - 1 := by
        have h1 : r * q < (M - 1) * q := by omega
        exact Nat.lt_of_mul_lt_mul_right h1
      have hMq_split : M * q = (M - 1) * q + q := by
        have hM_eq : M = (M - 1) + 1 := by omega
        conv_lhs => rw [hM_eq]
        ring
      have hM1q_lt : (M - 1) * q < x0 + r * q := by
        have h1 : (r + 1) * q = r * q + q := by ring
        omega
      set a := x0 + r * q - (M - 1) * q with hadef
      have ha1 : 1 ≤ a := by omega
      have ha_top : a + (M - 1) * q = x0 + r * q := by omega
      have hP : ∀ i < M, a + i * q ∈ Finset.Icc 1 N := by
        intro i hi
        have hi_le : i ≤ M - 1 := by omega
        have him : i * q ≤ (M - 1) * q := Nat.mul_le_mul_right q hi_le
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have ha_mid : a + (M - 1 - r) * q = x0 := by
        have hsplit : (M - 1 - r) * q + r * q = (M - 1) * q := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hcard : S.card ≤ ((Finset.range M).filter (fun i ↦ a + i * q ∈ T)).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ (M - 1 - r) + (j - j0)) ?_ ?_
        · intro j hj
          obtain ⟨_, _, _, hmem⟩ := hstep j hj
          have hmem_le : x0 + (j - j0) * q ≤ N := (Finset.mem_Icc.mp (hT hmem)).2
          have hj_sub_le : j - j0 ≤ r := by
            have h1 : (j - j0) * q < (r + 1) * q := by omega
            have h2 : j - j0 < r + 1 := Nat.lt_of_mul_lt_mul_right h1
            omega
          have hidx : (M - 1 - r) + (j - j0) < M := by omega
          have hval : a + ((M - 1 - r) + (j - j0)) * q = x0 + (j - j0) * q := by
            rw [Nat.add_mul, ← Nat.add_assoc, ha_mid]
          dsimp only
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hval ▸ hmem⟩)
        · intro j1 hj1 j2 hj2 heq
          have h1 := (hstep j1 hj1).1
          have h2 := (hstep j2 hj2).1
          dsimp only at heq
          omega
      exact (Nat.mul_le_mul_left N hcard).trans (hreg a q M hq1 hqQ hNM hP)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma sum_shift_card {N P q M : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N) (hP : 2 * N < P) (hMq : M * q ≤ N) :
    ∑ u ∈ Finset.range P,
      ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card =
    M * T.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range M,
      ∑ u ∈ Finset.range P, (if N ≤ u + j * q ∧ u + j * q - N ∈ T then 1 else 0) = T.card := by
    intro j hj
    rw [← Finset.card_filter]
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hjq : j * q ≤ N := (Nat.mul_le_mul_right q hj_lt.le).trans hMq
    refine Finset.card_bij (fun u _ ↦ u + j * q - N) ?_ ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp hu).2.2
    · intro u1 hu1 u2 hu2 heq
      have h1 := (Finset.mem_filter.mp hu1).2.1
      have h2 := (Finset.mem_filter.mp hu2).2.1
      omega
    · intro x hx
      have hxicc := Finset.mem_Icc.mp (hT hx)
      refine ⟨x + N - j * q, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · omega
      · have : x + N - j * q + j * q - N = x := by omega
        rw [this]
        exact hx
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma progression_l2_energy_le {N P Q q M : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N) (hP : 2 * N < P)
    (hreg : ∀ a q M : ℕ, 1 ≤ q → q ≤ Q → N ≤ Q * M →
      (∀ i < M, a + i * q ∈ Finset.Icc 1 N) →
      N * ((Finset.range M).filter (fun i ↦ a + i * q ∈ T)).card ≤ 2 * M * T.card)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hNM : N ≤ Q * M) (hMq : M * q ≤ N) :
    (N : ℝ) * ∑ u ∈ Finset.range P,
      ((((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) ^ 2) ≤
    2 * (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2 := by
  have hnat : N * ∑ u ∈ Finset.range P,
      ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card ^ 2 ≤
      2 * M ^ 2 * T.card ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ Finset.range P,
          N * ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card ^ 2
        = ∑ u ∈ Finset.range P,
          (N * ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card) *
          ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            ring
      _ ≤ ∑ u ∈ Finset.range P,
          (2 * M * T.card) *
          ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card := by
            refine Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ ?_
            exact shift_card_le hT hreg hq1 hqQ hNM hMq u
      _ = (2 * M * T.card) * ∑ u ∈ Finset.range P,
          ((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card := by
            rw [← Finset.mul_sum]
      _ = (2 * M * T.card) * (M * T.card) := by
            rw [sum_shift_card hT hP hMq]
      _ = 2 * M ^ 2 * T.card ^ 2 := by ring
  exact_mod_cast hnat

lemma dirichlet_major_arc_lower {M : ℕ} {θ : ℝ} {a : ℤ}
    (hθ : |θ - (a : ℝ)| ≤ 1 / (6 * (M : ℝ))) :
    (M : ℝ) ^ 2 / 4 ≤
      ‖∑ j ∈ Finset.range M,
        Complex.exp ((2 * Real.pi * (j : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2 := by
  by_cases hM : M = 0
  · subst hM
    simp
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  set δ : ℝ := θ - (a : ℝ) with hδdef
  have hexp : ∀ j ∈ Finset.range M,
      Complex.exp ((2 * Real.pi * (j : ℝ) * θ : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (j : ℝ) * δ : ℝ) * Complex.I) := by
    intro j _
    have harg : ((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (j : ℝ) * δ : ℝ) : ℂ) * Complex.I +
          (((j : ℤ) * a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hδdef]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [Finset.sum_congr rfl hexp]
  have hre : (M : ℝ) / 2 ≤
      (∑ j ∈ Finset.range M,
        Complex.exp ((2 * Real.pi * (j : ℝ) * δ : ℝ) * Complex.I)).re := by
    rw [Complex.re_sum]
    have hterm : ∀ j ∈ Finset.range M,
        (1 / 2 : ℝ) ≤ (Complex.exp ((2 * Real.pi * (j : ℝ) * δ : ℝ) * Complex.I)).re := by
      intro j hj
      rw [Complex.exp_ofReal_mul_I_re]
      have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have habs : |2 * Real.pi * (j : ℝ) * δ| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (Nat.cast_nonneg j)]
        calc 2 * Real.pi * (j : ℝ) * |δ|
            ≤ 2 * Real.pi * (M : ℝ) * (1 / (6 * (M : ℝ))) := by gcongr
          _ = Real.pi / 3 := by
              field_simp [hMpos.ne']
              ring
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos |2 * Real.pi * (j : ℝ) * δ| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
      rw [Real.cos_abs, Real.cos_pi_div_three] at hcos
      exact hcos
    calc (M : ℝ) / 2 = ∑ _j ∈ Finset.range M, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
      _ ≤ ∑ j ∈ Finset.range M,
            (Complex.exp ((2 * Real.pi * (j : ℝ) * δ : ℝ) * Complex.I)).re :=
          Finset.sum_le_sum hterm
  have hnorm : (M : ℝ) / 2 ≤
      ‖∑ j ∈ Finset.range M,
        Complex.exp ((2 * Real.pi * (j : ℝ) * δ : ℝ) * Complex.I)‖ :=
    hre.trans (Complex.re_le_norm _)
  have hsq : ((M : ℝ) / 2) ^ 2 ≤
      ‖∑ j ∈ Finset.range M,
        Complex.exp ((2 * Real.pi * (j : ℝ) * δ : ℝ) * Complex.I)‖ ^ 2 := by
    nlinarith
  linarith

lemma major_arc_energy_bound {N P Q q M : ℕ} [Fact P.Prime] {T : Finset ℕ}
    (h1 : H1)
    (hT : T ⊆ Finset.Icc 1 N) (hP_lo : 2 * N < P) (hP_hi : P ≤ 4 * N)
    (hreg : ∀ a q M : ℕ, 1 ≤ q → q ≤ Q → N ≤ Q * M →
      (∀ i < M, a + i * q ∈ Finset.Icc 1 N) →
      N * ((Finset.range M).filter (fun i ↦ a + i * q ∈ T)).card ≤ 2 * M * T.card)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hNM : N ≤ Q * M) (hMq : M * q ≤ N)
    (hMpos : 0 < M) (hNpos : 0 < N) :
    ∑ t ∈ (Finset.range P).filter (fun t ↦
      6 * M * ((t * q) % P) ≤ P ∨ 6 * M * (P - (t * q) % P) ≤ P),
      ‖∑ y ∈ T.image (Nat.cast : ℕ → ZMod P),
        Complex.exp ((2 * Real.pi * (t : ℝ) * (y.val : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 ≤
    32 * ((T.image (Nat.cast : ℕ → ZMod P)).card : ℝ) ^ 2 := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod P) (T : Set ℕ) := by
    intro x1 hx1 x2 hx2 heq
    have h1N : x1 ≤ N := (Finset.mem_Icc.mp (hT hx1)).2
    have h2N : x2 ≤ N := (Finset.mem_Icc.mp (hT hx2)).2
    have hv1 : ((x1 : ZMod P)).val = x1 := ZMod.val_natCast_of_lt (by omega)
    have hv2 : ((x2 : ZMod P)).val = x2 := ZMod.val_natCast_of_lt (by omega)
    rw [← hv1, ← hv2, heq]
  have hcardA : (T.image (Nat.cast : ℕ → ZMod P)).card = T.card :=
    Finset.card_image_of_injOn hinj
  have hsumA : ∀ t : ℕ,
      ∑ y ∈ T.image (Nat.cast : ℕ → ZMod P),
        Complex.exp ((2 * Real.pi * (t : ℝ) * (y.val : ℝ) / (P : ℝ) : ℝ) * Complex.I) =
      ∑ x ∈ T,
        Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I) := by
    intro t
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hT hx)).2
    rw [ZMod.val_natCast_of_lt (by omega)]
  simp_rw [hsumA, hcardA]
  set Smaj := (Finset.range P).filter (fun t ↦
    6 * M * ((t * q) % P) ≤ P ∨ 6 * M * (P - (t * q) % P) ≤ P)
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hdir : ∀ t ∈ Smaj,
      (M : ℝ) ^ 2 / 4 ≤
        ‖∑ j ∈ Finset.range M,
          Complex.exp ((2 * Real.pi * (t : ℝ) * (j : ℝ) * (q : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 := by
    intro t ht
    have hcond := (Finset.mem_filter.mp ht).2
    set θ : ℝ := (t : ℝ) * (q : ℝ) / (P : ℝ) with hθdef
    have hsum_eq :
        ∑ j ∈ Finset.range M,
          Complex.exp ((2 * Real.pi * (t : ℝ) * (j : ℝ) * (q : ℝ) / (P : ℝ) : ℝ) * Complex.I) =
        ∑ j ∈ Finset.range M,
          Complex.exp ((2 * Real.pi * (j : ℝ) * θ : ℝ) * Complex.I) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hθdef]
      congr 2
      ring
    rw [hsum_eq]
    have hdivmod : t * q = P * ((t * q) / P) + (t * q) % P := (Nat.div_add_mod (t * q) P).symm
    have hdivmodR : (t : ℝ) * (q : ℝ) =
        (P : ℝ) * (((t * q) / P : ℕ) : ℝ) + (((t * q) % P : ℕ) : ℝ) := by
      exact_mod_cast hdivmod
    rcases hcond with hlo | hhi
    · refine dirichlet_major_arc_lower (a := (((t * q) / P : ℕ) : ℤ)) ?_
      have hdiff : θ - ((((t * q) / P : ℕ) : ℤ) : ℝ) = (((t * q) % P : ℕ) : ℝ) / (P : ℝ) := by
        rw [hθdef, Int.cast_natCast]
        field_simp [hPpos.ne']
        linarith
      rw [hdiff, abs_of_nonneg (by positivity), div_le_div_iff₀ hPpos (by positivity)]
      have hloR : 6 * (M : ℝ) * (((t * q) % P : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hlo
      linarith
    · refine dirichlet_major_arc_lower (a := (((t * q) / P + 1 : ℕ) : ℤ)) ?_
      have hmodlt : (t * q) % P < P := Nat.mod_lt (t * q) (by omega)
      have hsubR : ((P - (t * q) % P : ℕ) : ℝ) = (P : ℝ) - (((t * q) % P : ℕ) : ℝ) :=
        Nat.cast_sub hmodlt.le
      have hdiff : θ - ((((t * q) / P + 1 : ℕ) : ℤ) : ℝ) =
          -(((P - (t * q) % P : ℕ) : ℝ) / (P : ℝ)) := by
        rw [hθdef, hsubR, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
        field_simp [hPpos.ne']
        linarith
      rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ hPpos (by positivity)]
      have hhiR : 6 * (M : ℝ) * ((P - (t * q) % P : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hhi
      linarith
  have hstep1 : ((M : ℝ) ^ 2 / 4) *
      ∑ t ∈ Smaj,
        ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 ≤
      (P : ℝ) * ∑ u ∈ Finset.range P,
        ((((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) ^ 2) := by
    rw [← h1 N P q M T hT hP_lo hMq, Finset.mul_sum]
    calc ∑ t ∈ Smaj, ((M : ℝ) ^ 2 / 4) *
            ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2
        ≤ ∑ t ∈ Smaj,
            ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 *
            ‖∑ j ∈ Finset.range M,
              Complex.exp ((2 * Real.pi * (t : ℝ) * (j : ℝ) * (q : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hdir t ht) (sq_nonneg _)
      _ ≤ ∑ t ∈ Finset.range P,
            ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 *
            ‖∑ j ∈ Finset.range M,
              Complex.exp ((2 * Real.pi * (t : ℝ) * (j : ℝ) * (q : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hl2 := progression_l2_energy_le hT hP_lo hreg hq1 hqQ hNM hMq
  have hPhiR : (P : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hP_hi
  have hcoeff : 0 < (N : ℝ) * ((M : ℝ) ^ 2 / 4) := by positivity
  have hsum_nn : 0 ≤ (N : ℝ) * ∑ u ∈ Finset.range P,
      ((((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) ^ 2) :=
    mul_nonneg hNposR.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmul : (N : ℝ) * ((M : ℝ) ^ 2 / 4) *
      ∑ t ∈ Smaj,
        ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 ≤
      (N : ℝ) * ((M : ℝ) ^ 2 / 4) * (32 * (T.card : ℝ) ^ 2) := by
    calc (N : ℝ) * ((M : ℝ) ^ 2 / 4) *
            ∑ t ∈ Smaj,
              ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2
        = (N : ℝ) * (((M : ℝ) ^ 2 / 4) *
            ∑ t ∈ Smaj,
              ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2) := by ring
      _ ≤ (N : ℝ) * ((P : ℝ) * ∑ u ∈ Finset.range P,
            ((((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep1 hNposR.le
      _ = (P : ℝ) * ((N : ℝ) * ∑ u ∈ Finset.range P,
            ((((Finset.range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) ^ 2)) := by ring
      _ ≤ (4 * (N : ℝ)) * (2 * (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2) :=
          mul_le_mul hPhiR hl2 hsum_nn (mul_nonneg (by norm_num) hNposR.le)
      _ = (N : ℝ) * ((M : ℝ) ^ 2 / 4) * (32 * (T.card : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left hmul hcoeff

lemma zmod_apFree_of_nat {k N P : ℕ} [Fact P.Prime] {T : Finset ℕ}
    (hk : 4 ≤ k) (hT : T ⊆ Finset.Icc 1 N) (hP : 2 * N < P)
    (hTfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) :
    ¬ ∃ a d : ZMod P, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod P) * d ∈ T.image (Nat.cast : ℕ → ZMod P) := by
  rintro ⟨a, d, hd, hmem⟩
  let x : ℕ → ℕ := fun i ↦ (a + (i : ZMod P) * d).val
  have hx_mem : ∀ i < k, x i ∈ T := by
    intro i hi
    obtain ⟨y, hyT, hyEq⟩ := Finset.mem_image.mp (hmem i hi)
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hT hyT)).2
    have hval : x i = y := by
      change (a + (i : ZMod P) * d).val = y
      rw [← hyEq]
      exact ZMod.val_natCast_of_lt (by omega)
    exact hval ▸ hyT
  have hx_icc : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi ↦ Finset.mem_Icc.mp (hT (hx_mem i hi))
  have hx_step : ∀ i, i + 2 < k →
      (x (i + 2) : ℤ) + (x i : ℤ) = 2 * (x (i + 1) : ℤ) := by
    intro i hi
    have h0 := hx_icc i (by omega)
    have h1 := hx_icc (i + 1) (by omega)
    have h2 := hx_icc (i + 2) hi
    have hmod : (((x (i + 2) : ℤ) + (x i : ℤ) - 2 * (x (i + 1) : ℤ) : ℤ) : ZMod P) = 0 := by
      push_cast
      have hc (j : ℕ) : ((x j : ℕ) : ZMod P) = a + (j : ZMod P) * d := ZMod.natCast_zmod_val _
      rw [hc (i + 2), hc i, hc (i + 1)]
      push_cast
      ring
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp hmod
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm
    linarith
  have hx_lin : ∀ i < k, (x i : ℤ) = (x 0 : ℤ) + (i : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      match i with
      | 0 => simp
      | 1 => simp
      | j + 2 =>
        have hstep := hx_step j hi
        have ih0 := ih j (by omega) (by omega)
        have ih1 := ih (j + 1) (by omega) (by omega)
        push_cast at ih1 ⊢
        linarith
  have hne : x 0 ≠ x 1 := by
    intro heq
    have h0 : ((x 0 : ℕ) : ZMod P) = a := by simp [x]
    have h1 : ((x 1 : ℕ) : ZMod P) = a + d := by simp [x]
    have ha : a = a + d := h0.symm.trans ((congrArg (Nat.cast : ℕ → ZMod P) heq).trans h1)
    have hd0 : d = 0 := by
      have := congrArg (fun z ↦ z - a) ha
      simpa using this.symm
    exact hd hd0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hTfree ⟨x 0, x 1 - x 0, by omega, fun i hi ↦ ?_⟩
    have hlin := hx_lin i hi
    have hcast : ((x 0 + i * (x 1 - x 0) : ℕ) : ℤ) = (x i : ℤ) := by
      push_cast
      have hsub : ((x 1 - x 0 : ℕ) : ℤ) = (x 1 : ℤ) - (x 0 : ℤ) := Nat.cast_sub hlt.le
      rw [hsub]
      linarith
    have heq : x 0 + i * (x 1 - x 0) = x i := Int.ofNat.inj hcast
    exact heq ▸ hx_mem i hi
  · refine hTfree ⟨x (k - 1), x 0 - x 1, by omega, fun i hi ↦ ?_⟩
    have hlin1 := hx_lin (k - 1) (by omega)
    have hlin2 := hx_lin (k - 1 - i) (by omega)
    have hcast : ((x (k - 1) + i * (x 0 - x 1) : ℕ) : ℤ) = (x (k - 1 - i) : ℤ) := by
      push_cast
      have hsub1 : ((x 0 - x 1 : ℕ) : ℤ) = (x 0 : ℤ) - (x 1 : ℤ) := Nat.cast_sub hgt.le
      have hsub2 : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) :=
        Nat.cast_sub (by omega)
      rw [hsub1]
      rw [hsub2] at hlin2
      linarith
    have heq : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := Int.ofNat.inj hcast
    exact heq ▸ hx_mem (k - 1 - i) (by omega)

lemma card_ap_eq_card_of_apFree {k P : ℕ} [Fact P.Prime] {A : Finset (ZMod P)}
    (hk : 1 ≤ k)
    (hfree : ¬ ∃ a d : ZMod P, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod P) * d ∈ A) :
    (Finset.univ.filter (fun p : ZMod P × ZMod P ↦
      ∀ i < k, p.1 + (i : ZMod P) * p.2 ∈ A)).card = A.card := by
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    have h0 := (Finset.mem_filter.mp hp).2 0 (by omega)
    simpa using h0
  · intro p1 hp1 p2 hp2 heq
    have hd1 : p1.2 = 0 := by
      by_contra h
      exact hfree ⟨p1.1, p1.2, h, (Finset.mem_filter.mp hp1).2⟩
    have hd2 : p2.2 = 0 := by
      by_contra h
      exact hfree ⟨p2.1, p2.2, h, (Finset.mem_filter.mp hp2).2⟩
    exact Prod.ext heq (hd1.trans hd2.symm)
  · intro a ha
    refine ⟨(a, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ ↦ ?_⟩, rfl⟩
    simpa using ha

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21.H3 := by
  intro h1 h2 h3 k hk
  obtain ⟨ε, hε, hP_ev⟩ := h3 k hk
  obtain ⟨P0, hP0⟩ := eventually_atTop.mp hP_ev
  set ε' : ℝ := ε / 2 with hε'def
  have hε' : 0 < ε' := half_pos hε
  have hLog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) ^ ε') atTop atTop :=
    (tendsto_rpow_atTop hε').comp hLog
  have hSmall : ∀ᶠ N : ℕ in atTop,
      (4 : ℝ) ^ (k - 1) * Real.log (N : ℝ) ^ ((1 + ε') * ((k - 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop ((1 + ε') * ((k - 1 : ℕ) : ℝ)) one_pos).bound
      (show (0 : ℝ) < 1 / (4 : ℝ) ^ (k - 1) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo, hLog.eventually_ge_atTop 1,
      eventually_ge_atTop 1] with N hN hL1 hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    rw [Real.norm_of_nonneg (rpow_nonneg hLpos.le _), Real.rpow_one,
      Real.norm_of_nonneg hNpos.le] at hN
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hN h4pos.le
    calc (4 : ℝ) ^ (k - 1) * Real.log (N : ℝ) ^ ((1 + ε') * ((k - 1 : ℕ) : ℝ))
        ≤ (4 : ℝ) ^ (k - 1) * (1 / (4 : ℝ) ^ (k - 1) * (N : ℝ)) := hmul
      _ = (N : ℝ) := by field_simp [h4pos.ne']
  refine ⟨ε', hε', ?_⟩
  filter_upwards [eventually_ge_atTop P0, eventually_ge_atTop k, eventually_ge_atTop 4,
    hLog.eventually_ge_atTop 1, hPow.eventually_ge_atTop 4, hSmall] with
    N hNP0 hNk hN4 hL1 hLpow hSmallN
  intro T hT hTfree hreg
  by_cases hbound : (T.card : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε')
  · exact hbound
  rw [not_le] at hbound
  obtain ⟨P, hP_prime, hP_lo, hP_hi'⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hP_hi : P ≤ 4 * N := by omega
  have : Fact P.Prime := ⟨hP_prime⟩
  set A : Finset (ZMod P) := T.image (Nat.cast : ℕ → ZMod P) with hAdef
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod P) (T : Set ℕ) := by
    intro x1 hx1 x2 hx2 heq
    have h1N : x1 ≤ N := (Finset.mem_Icc.mp (hT hx1)).2
    have h2N : x2 ≤ N := (Finset.mem_Icc.mp (hT hx2)).2
    have hv1 : ((x1 : ZMod P)).val = x1 := ZMod.val_natCast_of_lt (by omega)
    have hv2 : ((x2 : ZMod P)).val = x2 := ZMod.val_natCast_of_lt (by omega)
    rw [← hv1, ← hv2, heq]
  have hcardA : A.card = T.card := Finset.card_image_of_injOn hinj
  have hAfree : ¬ ∃ a d : ZMod P, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod P) * d ∈ A :=
    zmod_apFree_of_nat hk hT hP_lo hTfree
  have hAmaj : ∀ q M : ℕ, 1 ≤ q → q ≤ ⌊Real.log (P : ℝ)⌋₊ / 4 →
      P ≤ (⌊Real.log (P : ℝ)⌋₊ / 4) * M → 4 * M * q ≤ P →
      ∑ t ∈ (Finset.range P).filter (fun t ↦
        6 * M * ((t * q) % P) ≤ P ∨ 6 * M * (P - (t * q) % P) ≤ P),
        ‖∑ y ∈ A,
          Complex.exp ((2 * Real.pi * (t : ℝ) * (y.val : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 ≤
      32 * (A.card : ℝ) ^ 2 := by
    intro q M hq1 hqP hPM h4Mq
    have hfloor_div : ⌊Real.log (P : ℝ)⌋₊ / 4 ≤ ⌊Real.log (N : ℝ)⌋₊ := by
      apply Nat.le_floor
      have h1_le : 4 * (⌊Real.log (P : ℝ)⌋₊ / 4) ≤ ⌊Real.log (P : ℝ)⌋₊ :=
        Nat.mul_div_le _ 4
      have h2_le : (⌊Real.log (P : ℝ)⌋₊ : ℝ) ≤ Real.log (P : ℝ) :=
        Nat.floor_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega)))
      have hP_pow : (P : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
        have hN4_pow : 4 * N ≤ N ^ 4 := by
          have ha : 4 * N ≤ N * N := Nat.mul_le_mul_right N hN4
          have hb : N * N ≤ N ^ 4 := by
            calc N * N = N ^ 2 := by ring
              _ ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          exact ha.trans hb
        exact_mod_cast (hP_hi.trans hN4_pow)
      have h3_le : Real.log (P : ℝ) ≤ 4 * Real.log (N : ℝ) := by
        calc Real.log (P : ℝ) ≤ Real.log ((N : ℝ) ^ (4 : ℕ)) :=
              Real.log_le_log (by exact_mod_cast (show 0 < P by omega)) hP_pow
          _ = 4 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
      have h1R : 4 * ((⌊Real.log (P : ℝ)⌋₊ / 4 : ℕ) : ℝ) ≤ (⌊Real.log (P : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast h1_le
      linarith
    have hqN : q ≤ ⌊Real.log (N : ℝ)⌋₊ := hqP.trans hfloor_div
    have hNM : N ≤ ⌊Real.log (N : ℝ)⌋₊ * M :=
      (by omega : N ≤ P).trans (hPM.trans (Nat.mul_le_mul_right M hfloor_div))
    have hMq : M * q ≤ N := by
      have h4 : 4 * (M * q) = 4 * M * q := by ring
      omega
    have hMpos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · simp at hPM
        omega
      · exact hpos
    exact major_arc_energy_bound h1 hT hP_lo hP_hi hreg hq1 hqN hNM hMq hMpos (by omega)
  have hAgowers : ((A.card : ℝ) / (P : ℝ)) ^ (k * 2 ^ (k - 1)) ≤
      ((2 * (k : ℝ)) ^ (2 ^ (k - 1)) / (P : ℝ) ^ k) *
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Fin (k - 1) → Bool,
            ((if x + ∑ j : Fin (k - 1), (if ω j then h j else 0) ∈ A then (1 : ℝ) else 0) -
              (A.card : ℝ) / (P : ℝ)) := by
    have hvN := h2 k P (by omega : 2 ≤ k) (by omega : k ≤ P) A
    rw [card_ap_eq_card_of_apFree (by omega : 1 ≤ k) hAfree] at hvN
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hLrpow : 0 < Real.log (N : ℝ) ^ (1 + ε') := rpow_pos_of_pos hLpos _
    have hApos : (0 : ℝ) < (A.card : ℝ) := by
      rw [hcardA]
      exact lt_trans (div_pos hNpos hLrpow) hbound
    have hdens_lo : 1 / (4 * Real.log (N : ℝ) ^ (1 + ε')) ≤ (A.card : ℝ) / (P : ℝ) := by
      rw [hcardA]
      have hPhiR : (P : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hP_hi
      calc 1 / (4 * Real.log (N : ℝ) ^ (1 + ε'))
          = ((N : ℝ) / Real.log (N : ℝ) ^ (1 + ε')) / (4 * (N : ℝ)) := by
            field_simp [hNpos.ne', hLrpow.ne']
        _ ≤ (T.card : ℝ) / (4 * (N : ℝ)) :=
            div_le_div_of_nonneg_right hbound.le (by positivity)
        _ ≤ (T.card : ℝ) / (P : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hPpos hPhiR
    have hpow_lo : 2 / (P : ℝ) ≤ ((A.card : ℝ) / (P : ℝ)) ^ (k - 1) := by
      have h1 : 2 / (P : ℝ) ≤ 1 / (N : ℝ) := by
        rw [div_le_div_iff₀ hPpos hNpos]
        have hPloR : 2 * (N : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_lo.le
        linarith
      have h2 : 1 / (N : ℝ) ≤ (1 / (4 * Real.log (N : ℝ) ^ (1 + ε'))) ^ (k - 1) := by
        have hlog_pow : (Real.log (N : ℝ) ^ (1 + ε')) ^ (k - 1) =
            Real.log (N : ℝ) ^ ((1 + ε') * ((k - 1 : ℕ) : ℝ)) := by
          rw [← rpow_natCast, ← rpow_mul hLpos.le]
        rw [one_div, one_div, inv_pow, mul_pow, hlog_pow]
        exact inv_anti₀ (by positivity) hSmallN
      have h3 : (1 / (4 * Real.log (N : ℝ) ^ (1 + ε'))) ^ (k - 1) ≤
          ((A.card : ℝ) / (P : ℝ)) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) hdens_lo (k - 1)
      exact h1.trans (h2.trans h3)
    have hhalf : ((A.card : ℝ) / (P : ℝ)) ^ k / 2 ≤
        |(A.card : ℝ) / (P : ℝ) ^ 2 - ((A.card : ℝ) / (P : ℝ)) ^ k| := by
      have hsplit : ((A.card : ℝ) / (P : ℝ)) ^ k =
          ((A.card : ℝ) / (P : ℝ)) * ((A.card : ℝ) / (P : ℝ)) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hle : (A.card : ℝ) / (P : ℝ) ^ 2 ≤ ((A.card : ℝ) / (P : ℝ)) ^ k / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hpow_lo
          (show 0 ≤ (A.card : ℝ) / (2 * (P : ℝ)) by positivity)
        calc (A.card : ℝ) / (P : ℝ) ^ 2
            = (A.card : ℝ) / (2 * (P : ℝ)) * (2 / (P : ℝ)) := by field_simp [hPpos.ne']
          _ ≤ (A.card : ℝ) / (2 * (P : ℝ)) * ((A.card : ℝ) / (P : ℝ)) ^ (k - 1) := hmul
          _ = ((A.card : ℝ) / (P : ℝ)) ^ k / 2 := by rw [hsplit]; ring
      have hAk_nn : 0 ≤ ((A.card : ℝ) / (P : ℝ)) ^ k := by positivity
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hpow2 : (((A.card : ℝ) / (P : ℝ)) ^ k / 2) ^ (2 ^ (k - 1)) ≤
        ((k : ℝ) ^ (2 ^ (k - 1)) / (P : ℝ) ^ k) *
          ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
            ∏ ω : Fin (k - 1) → Bool,
              ((if x + ∑ j : Fin (k - 1), (if ω j then h j else 0) ∈ A then (1 : ℝ) else 0) -
                (A.card : ℝ) / (P : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) hhalf _).trans hvN
    have h2pow : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (k - 1)) := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left hpow2 h2pow.le
    calc ((A.card : ℝ) / (P : ℝ)) ^ (k * 2 ^ (k - 1))
        = (2 : ℝ) ^ (2 ^ (k - 1)) * (((A.card : ℝ) / (P : ℝ)) ^ k / 2) ^ (2 ^ (k - 1)) := by
          rw [pow_mul, ← mul_pow]
          congr 1
          ring
      _ ≤ (2 : ℝ) ^ (2 ^ (k - 1)) * (((k : ℝ) ^ (2 ^ (k - 1)) / (P : ℝ) ^ k) *
            ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
              ∏ ω : Fin (k - 1) → Bool,
                ((if x + ∑ j : Fin (k - 1), (if ω j then h j else 0) ∈ A then (1 : ℝ) else 0) -
                  (A.card : ℝ) / (P : ℝ))) := hmul2
      _ = ((2 * (k : ℝ)) ^ (2 ^ (k - 1)) / (P : ℝ) ^ k) *
            ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
              ∏ ω : Fin (k - 1) → Bool,
                ((if x + ∑ j : Fin (k - 1), (if ω j then h j else 0) ∈ A then (1 : ℝ) else 0) -
                  (A.card : ℝ) / (P : ℝ)) := by
          rw [mul_pow]
          ring
  have hAbound := hP0 P (by omega : P0 ≤ P) A hAfree hAmaj hAgowers
  rw [hcardA] at hAbound
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hlogNP : Real.log (N : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log hNpos (by exact_mod_cast (show N ≤ P by omega))
  have hPhiR : (P : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hP_hi
  have hfinal : (T.card : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε') := by
    have h1 : (P : ℝ) / Real.log (P : ℝ) ^ (1 + ε) ≤
        (4 * (N : ℝ)) / Real.log (N : ℝ) ^ (1 + ε) := by
      have hr : Real.log (N : ℝ) ^ (1 + ε) ≤ Real.log (P : ℝ) ^ (1 + ε) :=
        rpow_le_rpow hLpos.le hlogNP (by linarith)
      calc (P : ℝ) / Real.log (P : ℝ) ^ (1 + ε)
          ≤ (4 * (N : ℝ)) / Real.log (P : ℝ) ^ (1 + ε) :=
            div_le_div_of_nonneg_right hPhiR (rpow_nonneg (hLpos.le.trans hlogNP) _)
        _ ≤ (4 * (N : ℝ)) / Real.log (N : ℝ) ^ (1 + ε) :=
            div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos hLpos _) hr
    have hsplit : Real.log (N : ℝ) ^ (1 + ε) =
        Real.log (N : ℝ) ^ (1 + ε') * Real.log (N : ℝ) ^ ε' := by
      rw [← rpow_add hLpos]
      congr 1
      rw [hε'def]
      ring
    have h2 : (4 * (N : ℝ)) / Real.log (N : ℝ) ^ (1 + ε) ≤
        (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε') := by
      rw [hsplit, div_le_div_iff₀ (mul_pos (rpow_pos_of_pos hLpos _) (rpow_pos_of_pos hLpos _))
        (rpow_pos_of_pos hLpos _)]
      have hpos1 : 0 ≤ (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε') := by positivity
      calc 4 * (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε')
          = ((N : ℝ) * Real.log (N : ℝ) ^ (1 + ε')) * 4 := by ring
        _ ≤ ((N : ℝ) * Real.log (N : ℝ) ^ (1 + ε')) * Real.log (N : ℝ) ^ ε' :=
            mul_le_mul_of_nonneg_left hLpow hpos1
        _ = (N : ℝ) * (Real.log (N : ℝ) ^ (1 + ε') * Real.log (N : ℝ) ^ ε') := by ring
    exact hAbound.trans (h1.trans h2)
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2
