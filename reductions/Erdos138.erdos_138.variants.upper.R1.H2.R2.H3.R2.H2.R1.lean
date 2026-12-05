import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2
import Mathlib

/-!
# Phase freezing for Erdős 138 from polynomial recurrence

Target: hypothesis H2 of reduction `Erdos138.erdos_138.variants.upper.R1.H2.R2.H3.R2`.
A real polynomial phase of degree `d` on `{0, ..., L-1}` must be within `ε` of a unimodular
constant on every cell of a partition into progressions of length at least `L^(2^-(2^(d+4)))`.

The only input is polynomial recurrence with polynomial bounds: for every `Q ≥ 1` some
`1 ≤ r ≤ Q^(2^(2^(D+2)))` has `α r^D` within `1/Q` of an integer. This is a weak form of
the theorems of Heilbronn (squares) and Danicic (higher powers), which give a recurrence
time of order `Q^(2^(D-1) + o(1))`. For `D = 1` it is Dirichlet's theorem and is proved here.
The two hypotheses are the cases `D = 2` and `D ≥ 3`.

The proof is an induction on the degree. On a residue class modulo `r` the top coefficient of
the phase becomes `α r^D = n + e` with `n` an integer and `|e| ≤ 1/Q`. Subtracting `n j^D`
does not change the phase at whole numbers. Cutting the class into consecutive chunks of length
`W` makes `e w^D` negligible, so on each chunk the phase is a polynomial of degree `D - 1` up
to a small error, and the induction hypothesis applies with tolerance `ε / 2`. The partitions
compose because a cell `b' + j r'` of a cell `b + i r` is the progression `(b + b' r) + j (r' r)`.
With `T = ⌊L^(2^-(2^(D+4)))⌋`, the recurrence is used with `Q = T^(2^(6A-1))`, the chunks have
length `T^(2^(4A+2))` and the subcells have length at least `T^4`, where `A = 2^(D+1)`.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1

/- ### Partitions into progressions

`Pt N Q` says that `{0, ..., N-1}` is partitioned into progressions `b + j r` (`j < M`) whose
cells satisfy `Q b r M`. Reduction files may declare no definitions besides the hypotheses, so
the predicate is a parameter, pinned down by `hPt`. -/

section Partitions

variable {Pt : ℕ → (ℕ → ℕ → ℕ → Prop) → Prop}
  (hPt : ∀ N Q, Pt N Q ↔
    ∃ (ι : Type) (_ : Fintype ι) (b r M : ι → ℕ),
      (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
      (∀ s j, j < M s → b s + j * r s < N) ∧
      (∀ i, i < N → ∃ s j, j < M s ∧ b s + j * r s = i) ∧
      (∀ s s' j j', j < M s → j' < M s' → b s + j * r s = b s' + j' * r s' → s = s' ∧ j = j'))
include hPt

theorem part_mono {N : ℕ} {Q Q' : ℕ → ℕ → ℕ → Prop} (h : ∀ b r M, Q b r M → Q' b r M)
    (hP : Pt N Q) : Pt N Q' := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  exact (hPt _ _).2 ⟨ι, hι, b, r, M, fun s => ⟨(h1 s).1, (h1 s).2.1, h _ _ _ (h1 s).2.2⟩, h2, h3, h4⟩

theorem part_single {N : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hN : 1 ≤ N) (hQ : Q 0 1 N) :
    Pt N Q := by
  refine (hPt _ _).2 ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun _ => N,
    fun _ => ⟨le_rfl, hN, hQ⟩, ?_, ?_, ?_⟩
  · intro _ j hj
    simpa using hj
  · intro i hi
    exact ⟨(), i, hi, by simp⟩
  · intro s s' j j' _ _ h
    exact ⟨Subsingleton.elim _ _, by simpa using h⟩

theorem part_comp {N : ℕ} {Q : ℕ → ℕ → ℕ → Prop}
    (hP : Pt N (fun b r M => Pt M (fun b' r' M' => Q (b + b' * r) (r' * r) M'))) :
    Pt N Q := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  choose κ hκ b' r' M' h1' h2' h3' h4' using fun s => (hPt _ _).1 (h1 s).2.2
  refine (hPt _ _).2 ⟨Σ s, κ s, inferInstance, fun p => b p.1 + b' p.1 p.2 * r p.1,
    fun p => r' p.1 p.2 * r p.1, fun p => M' p.1 p.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩
    exact ⟨Nat.mul_pos (h1' s t).1 (h1 s).1, (h1' s t).2.1, (h1' s t).2.2⟩
  · rintro ⟨s, t⟩ j hj
    have hin := h2' s t j hj
    have hout := h2 s _ hin
    calc b s + b' s t * r s + j * (r' s t * r s) = b s + (b' s t + j * r' s t) * r s := by ring
      _ < N := hout
  · intro i hi
    obtain ⟨s, j₀, hj₀, hs⟩ := h3 i hi
    obtain ⟨t, j, hj, ht⟩ := h3' s j₀ hj₀
    refine ⟨⟨s, t⟩, j, hj, ?_⟩
    calc b s + b' s t * r s + j * (r' s t * r s) = b s + (b' s t + j * r' s t) * r s := by ring
      _ = i := by rw [ht, hs]
  · rintro ⟨s, t⟩ ⟨s', t'⟩ j j' hj hj' heq
    have e1 : b s + (b' s t + j * r' s t) * r s = b s' + (b' s' t' + j' * r' s' t') * r s' := by
      calc b s + (b' s t + j * r' s t) * r s = b s + b' s t * r s + j * (r' s t * r s) := by ring
        _ = b s' + b' s' t' * r s' + j' * (r' s' t' * r s') := heq
        _ = b s' + (b' s' t' + j' * r' s' t') * r s' := by ring
    obtain ⟨rfl, hi⟩ := h4 s s' _ _ (h2' s t j hj) (h2' s' t' j' hj') e1
    obtain ⟨rfl, rfl⟩ := h4' s t t' j j' hj hj' hi
    exact ⟨rfl, rfl⟩

omit hPt in
private lemma lt_ceil_div {j A r : ℕ} (hr : 1 ≤ r) : j < (A + r - 1) / r ↔ j * r < A := by
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, one_mul]
  generalize j * r = u
  omega

theorem part_residues {N r : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hQ : ∀ c, c < r → Q c r ((N - c + r - 1) / r)) : Pt N Q := by
  refine (hPt _ _).2 ⟨Fin r, inferInstance, fun c => c.1, fun _ => r, fun c => (N - c.1 + r - 1) / r,
    ?_, ?_, ?_, ?_⟩
  · intro c
    refine ⟨hr, ?_, hQ c.1 c.2⟩
    have hc := c.2
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · intro c j hj
    dsimp only at hj ⊢
    have hc := c.2
    have h := (lt_ceil_div hr).1 hj
    generalize j * r = u at h ⊢
    omega
  · intro i hi
    refine ⟨⟨i % r, Nat.mod_lt _ (by omega)⟩, i / r, ?_, Nat.mod_add_div' i r⟩
    show i / r < (N - i % r + r - 1) / r
    rw [lt_ceil_div hr]
    have h := Nat.mod_add_div' i r
    generalize i / r * r = u at h ⊢
    omega
  · intro c c' j j' _ _ h
    have hc := c.2
    have hc' := c'.2
    have hmod : c.1 = c'.1 := by
      have e1 : (c.1 + j * r) % r = c.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      have e2 : (c'.1 + j' * r) % r = c'.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
      have h' : c.1 + j * r = c'.1 + j' * r := h
      rw [← e1, ← e2, h']
    refine ⟨Fin.ext hmod, ?_⟩
    have h' : c.1 + j * r = c'.1 + j' * r := h
    rw [hmod] at h'
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h')

theorem part_chunks {N W : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hW : 1 ≤ W) (hWN : W ≤ N)
    (hQ : ∀ b M, W ≤ M → M < 2 * W → Q b 1 M) : Pt N Q := by
  set k := N / W with hk
  have hk1 : 1 ≤ k := by rw [hk, Nat.le_div_iff_mul_le (by omega)]; omega
  have hdm := Nat.div_add_mod N W
  have hmlt := Nat.mod_lt N (show W > 0 by omega)
  rw [← hk] at hdm
  have hkW : (k - 1) * W + W = W * k := by
    have h1 : k - 1 + 1 = k := by omega
    calc (k - 1) * W + W = (k - 1 + 1) * W := by ring
      _ = W * k := by rw [h1, mul_comm]
  let Mq : Fin k → ℕ := fun q => if q.1 + 1 = k then N - q.1 * W else W
  have hM_last : ∀ q : Fin k, q.1 + 1 = k → Mq q = N - q.1 * W := fun q h => if_pos h
  have hM_mid : ∀ q : Fin k, q.1 + 1 ≠ k → Mq q = W := fun q h => if_neg h
  have hlast_eq : ∀ q : Fin k, q.1 + 1 = k → q.1 * W = (k - 1) * W := fun q h => by
    rw [show q.1 = k - 1 by omega]
  have hmid_le : ∀ q : Fin k, q.1 + 1 ≠ k → q.1 * W + W ≤ N := fun q h => by
    have hq := q.2
    have h1 : (q.1 + 1) * W ≤ k * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.add_mul, one_mul] at h1
    rw [mul_comm k W] at h1
    omega
  refine (hPt _ _).2 ⟨Fin k, inferInstance, fun q => q.1 * W, fun _ => 1, Mq, ?_, ?_, ?_, ?_⟩
  · intro q
    refine ⟨le_rfl, ?_, hQ _ _ ?_ ?_⟩
    · by_cases h : q.1 + 1 = k
      · rw [hM_last q h, hlast_eq q h]; omega
      · rw [hM_mid q h]; exact hW
    · by_cases h : q.1 + 1 = k
      · rw [hM_last q h, hlast_eq q h]; omega
      · rw [hM_mid q h]
    · by_cases h : q.1 + 1 = k
      · rw [hM_last q h, hlast_eq q h]; omega
      · rw [hM_mid q h]; omega
  · intro q j hj
    simp only [mul_one]
    by_cases h : q.1 + 1 = k
    · rw [hM_last q h] at hj
      have := hlast_eq q h
      omega
    · rw [hM_mid q h] at hj
      have := hmid_le q h
      omega
  · intro i hi
    by_cases hik : i / W + 1 < k
    · refine ⟨⟨i / W, by omega⟩, i % W, ?_, ?_⟩
      · rw [hM_mid _ (by simp only; omega)]
        exact Nat.mod_lt _ (by omega)
      · simp only [mul_one]
        have := Nat.div_add_mod i W
        rw [mul_comm] at this
        omega
    · refine ⟨⟨k - 1, by omega⟩, i - (k - 1) * W, ?_, ?_⟩
      · rw [hM_last _ (by simp only; omega)]
        simp only
        have h1 : (k - 1) * W ≤ i := by
          have h2 : (k - 1) * W ≤ (i / W) * W := Nat.mul_le_mul_right W (by omega)
          have h3 := Nat.div_mul_le_self i W
          omega
        omega
      · simp only [mul_one]
        have h1 : (k - 1) * W ≤ i := by
          have h2 : (k - 1) * W ≤ (i / W) * W := Nat.mul_le_mul_right W (by omega)
          have h3 := Nat.div_mul_le_self i W
          omega
        omega
  · have key : ∀ q q' : Fin k, ∀ j j', j < Mq q → q.1 < q'.1 → q.1 * W + j ≠ q'.1 * W + j' := by
      intro q q' j j' hj hlt
      have hq' := q'.2
      rw [hM_mid q (by omega)] at hj
      have h1 : (q.1 + 1) * W ≤ q'.1 * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.add_mul, one_mul] at h1
      omega
    intro q q' j j' hj hj' h
    simp only [mul_one] at h
    rcases lt_trichotomy q.1 q'.1 with hlt | heq | hgt
    · exact absurd h (key q q' j j' hj hlt)
    · have hqq : q = q' := Fin.ext heq
      subst hqq
      exact ⟨rfl, by omega⟩
    · exact absurd h.symm (key q' q j' j hj' hgt)

theorem part_toFin {N : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hP : Pt N Q) :
    ∃ (m : ℕ) (b r M : Fin m → ℕ), (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
      (∀ s, ∀ j ∈ range (M s), b s + j * r s ∈ range N) ∧
      (∀ i ∈ range N, ∃! p : Σ s : Fin m, range (M s), b p.1 + p.2.1 * r p.1 = i) := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun q => b (e q), fun q => r (e q), fun q => M (e q), fun q => h1 _,
    fun q j hj => mem_range.2 (h2 _ j (mem_range.1 hj)), ?_⟩
  intro i hi
  obtain ⟨s, j, hj, hji⟩ := h3 i (mem_range.1 hi)
  have hs : e (e.symm s) = s := e.apply_symm_apply s
  refine ⟨⟨e.symm s, ⟨j, mem_range.2 (by show j < M (e (e.symm s)); rw [hs]; exact hj)⟩⟩, by simp only [hs]; exact hji, ?_⟩
  rintro ⟨q, ⟨j', hj'⟩⟩ hq
  have hq' : b (e q) + j' * r (e q) = b s + j * r s := hq.trans hji.symm
  obtain ⟨h5, h6⟩ := h4 _ _ _ _ (mem_range.1 hj') hj hq'
  have hqs : q = e.symm s := by rw [← h5]; simp
  subst hqs
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Subtype.ext h6


theorem part_mono' {N : ℕ} {Q Q' : ℕ → ℕ → ℕ → Prop}
    (h : ∀ b r M, (∀ j, j < M → b + j * r < N) → Q b r M → Q' b r M)
    (hP : Pt N Q) : Pt N Q' := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  exact (hPt _ _).2 ⟨ι, hι, b, r, M, fun s => ⟨(h1 s).1, (h1 s).2.1, h _ _ _ (h2 s) (h1 s).2.2⟩, h2, h3, h4⟩

end Partitions

/- ### Phases -/

section Phases

variable {ph : ℝ → ℂ} (hph : ∀ x : ℝ, ph x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))
include hph

theorem norm_ph (x : ℝ) : ‖ph x‖ = 1 := by
  rw [hph]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ph_add_int (x : ℝ) (n : ℤ) : ph (x + n) = ph x := by
  rw [hph, hph]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x + n : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (x : ℂ) + n * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem norm_ph_add_sub (x y : ℝ) : ‖ph (x + y) - ph x‖ ≤ 2 * Real.pi * |y| := by
  have h1 : ph (x + y) - ph x = ph x * (Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) - 1) := by
    rw [hph, hph]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, norm_ph hph, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

end Phases

/- ### Polynomials along progressions -/

open Polynomial in
theorem coeff_comp_linear {p : ℝ[X]} {D : ℕ} (hD : 1 ≤ D) (hp : p.natDegree ≤ D) (s a : ℝ) :
    (p.comp (C s * X + C a)).coeff D = p.coeff D * s ^ D := by
  rcases lt_or_eq_of_le hp with hlt | heq
  · have h1 : (p.comp (C s * X + C a)).natDegree < D :=
      lt_of_le_of_lt (natDegree_comp_le.trans
        ((Nat.mul_le_mul_left _ natDegree_linear_le).trans (le_of_eq (mul_one _)))) hlt
    rw [coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  · by_cases hs : s = 0
    · subst hs
      have : (p.comp (C 0 * X + C a)) = C (p.eval a) := by
        rw [C_0, zero_mul, zero_add, comp_C]
      rw [this, coeff_C, if_neg (by omega), zero_pow (by omega), mul_zero]
    · have h := coeff_comp_degree_mul_degree (p := p) (q := C s * X + C a)
        (by rw [natDegree_linear hs]; omega)
      rw [natDegree_linear hs, mul_one, leadingCoeff_linear hs, heq] at h
      rw [h, leadingCoeff, heq]

/- ### The induction on the degree -/

open Polynomial

section Freezing

variable {Pt : ℕ → (ℕ → ℕ → ℕ → Prop) → Prop}
  (hPt : ∀ N Q, Pt N Q ↔
    ∃ (ι : Type) (_ : Fintype ι) (b r M : ι → ℕ),
      (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
      (∀ s j, j < M s → b s + j * r s < N) ∧
      (∀ i, i < N → ∃ s j, j < M s ∧ b s + j * r s = i) ∧
      (∀ s s' j j', j < M s → j' < M s' → b s + j * r s = b s' + j' * r s' → s = s' ∧ j = j'))
  {ph : ℝ → ℂ} (hph : ∀ x : ℝ, ph x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))
  {cx : ℕ → ℝ} (hcx : ∀ d : ℕ, cx d = ((2 : ℝ) ^ (2 ^ (d + 4)))⁻¹)
include hPt hph hcx

theorem freeze_zero (p : ℝ[X]) (hp : p.natDegree ≤ 0) (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : 2 / ε ≤ (N : ℝ) ^ cx 0) : Pt N (fun b r M => ((N : ℝ) ^ cx 0) ≤ (M : ℝ) ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j, j < M → ‖ph (p.eval ((b + j * r : ℕ) : ℝ)) - θ‖ ≤ ε) := by
  have hcxp : 0 < cx 0 := by rw [hcx]; positivity
  have hcx1 : cx 0 ≤ 1 := by
    rw [hcx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow hcxp.ne'] at hN
      have : 0 < 2 / ε := by positivity
      linarith
    · exact h
  refine part_single hPt hN1 ⟨?_, ph (p.coeff 0), norm_ph hph _, fun j _ => ?_⟩
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    calc (N : ℝ) ^ cx 0 ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hcx1
      _ = N := Real.rpow_one _
  · rw [eq_C_of_natDegree_le_zero hp]
    simp [hε.le]

theorem freeze_succ (hRec : (∀ D : ℕ, 1 ≤ D → ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ (D + 2))) ∧ |α * (r : ℝ) ^ D - n| ≤ (Q : ℝ)⁻¹)) (d : ℕ)
    (ih : ∀ p : ℝ[X], p.natDegree ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ,
      2 / ε ≤ (N : ℝ) ^ cx d → Pt N (fun b r M => ((N : ℝ) ^ cx d) ≤ (M : ℝ) ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j, j < M → ‖ph (p.eval ((b + j * r : ℕ) : ℝ)) - θ‖ ≤ ε))
    (p : ℝ[X]) (hp : p.natDegree ≤ d + 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ)
    (hN : 2 / ε ≤ (N : ℝ) ^ cx (d + 1)) : Pt N (fun b r M => ((N : ℝ) ^ cx (d + 1)) ≤ (M : ℝ) ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j, j < M → ‖ph (p.eval ((b + j * r : ℕ) : ℝ)) - θ‖ ≤ ε) := by
  -- exponents
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ (d + 2) := ⟨_, rfl⟩
  have hx : d < 2 ^ d := Nat.lt_two_pow_self
  have hA' : A = 2 ^ d * 4 := by rw [hA, pow_add]; norm_num
  have hdA : 4 * (d + 1) ≤ A := by omega
  have h8 : 2 ^ (d + 1 + 4) = 8 * A := by
    rw [hA, show d + 1 + 4 = (d + 2) + 3 by omega, pow_add]; ring
  have h4 : 2 ^ (d + 4) = 4 * A := by
    rw [hA, show d + 4 = (d + 2) + 2 by omega, pow_add]; ring
  have h2 : 2 ^ (d + 1 + 2) = 2 * A := by
    rw [hA, show d + 1 + 2 = (d + 2) + 1 by omega, pow_add]; ring
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ (8 * A) := ⟨_, rfl⟩
  obtain ⟨Kh, hKhd⟩ : ∃ Kh, Kh = 2 ^ (8 * A - 1) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = 2 ^ (4 * A) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ (2 * A) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (6 * A - 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ (4 * A + 2) := ⟨_, rfl⟩
  have hKh : K = Kh * 2 := by
    rw [hK, hKhd, ← pow_succ]; congr 1; omega
  have hPE : P * E = Kh := by
    rw [hP, hE, hKhd, ← pow_add]; congr 1; omega
  have hGK' : G = K' * 4 := by
    rw [hG, hK', pow_add]; norm_num
  have hGKh : G ≤ Kh := by
    rw [hG, hKhd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hGP : G * (d + 1) + (d + 1) + 5 ≤ P := by
    have h1 : 2 * (d + 1) + 5 ≤ 2 ^ (2 * A - 3) := by
      have h2' : 2 ^ (d + 4) ≤ 2 ^ (2 * A - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (d + 4) = 2 ^ d * 16 := by rw [pow_add]; norm_num
      omega
    have h2' : G * 2 ^ (2 * A - 3) = P := by
      rw [hG, hP, ← pow_add]; congr 1; omega
    have hG1 : 1 ≤ G := by rw [hG]; exact Nat.one_le_two_pow
    have h3 := Nat.mul_le_mul_right (d + 6) hG1
    have h4' : G * (2 * (d + 1) + 5) = G * (d + 1) + G * (d + 6) := by ring
    have h5 := Nat.mul_le_mul_left G h1
    omega
  have hcxD : cx (d + 1) = ((K : ℕ) : ℝ)⁻¹ := by
    rw [hcx, h8, hK]; push_cast; rfl
  have hcxd : cx d = ((K' : ℕ) : ℝ)⁻¹ := by
    rw [hcx, h4, hK']; push_cast; rfl
  have hKpos : K ≠ 0 := by rw [hK]; positivity
  have hK'pos : K' ≠ 0 := by rw [hK']; positivity
  -- the scale `T`
  set τ := (N : ℝ) ^ cx (d + 1) with hτ
  have h2ε : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have hτ2 : 2 ≤ τ := h2ε.trans hN
  obtain ⟨T, hT⟩ : ∃ T, T = ⌊τ⌋₊ := ⟨_, rfl⟩
  have hT2 : 2 ≤ T := by
    rw [hT]; exact Nat.le_floor (by exact_mod_cast hτ2)
  have hTτ : (T : ℝ) ≤ τ := by rw [hT]; exact Nat.floor_le (by linarith)
  have hτT : τ < T + 1 := by rw [hT]; exact Nat.lt_floor_add_one τ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hεT : 1 < ε * T := by
    have h1 : 2 / ε < T + 1 := lt_of_le_of_lt hN hτT
    rw [div_lt_iff₀ hε] at h1
    nlinarith
  have hTK : T ^ K ≤ N := by
    have h1 : (T : ℝ) ^ K ≤ τ ^ K := pow_le_pow_left₀ (by positivity) hTτ K
    have h2' : τ ^ K = N := by
      rw [hτ, hcxD]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hKpos
    exact_mod_cast h1.trans h2'.le
  -- the recurrence for the top coefficient
  obtain ⟨r, n, hr1, hrQ, he⟩ :=
    hRec (d + 1) (by omega) (p.coeff (d + 1)) (T ^ P) (Nat.one_le_pow _ _ (by omega))
  have hrKh : r ≤ T ^ Kh := by
    rw [h2, ← hE, ← pow_mul, hPE] at hrQ; exact hrQ
  set e : ℝ := p.coeff (d + 1) * (r : ℝ) ^ (d + 1) - n with he_def
  have he' : |e| ≤ ((T : ℝ) ^ P)⁻¹ := by
    have := he; push_cast at this; exact this
  have hrN : r ≤ N :=
    hrKh.trans ((Nat.pow_le_pow_right (by omega) (by omega : Kh ≤ K)).trans hTK)
  obtain ⟨W, hW⟩ : ∃ W, W = T ^ G := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [hW]; exact Nat.one_le_pow _ _ (by omega)
  have hWℓ : ∀ c, c < r → W ≤ (N - c + r - 1) / r := by
    intro c hc
    rw [Nat.le_div_iff_mul_le (by omega), hW]
    have h1 : T ^ G * r ≤ T ^ Kh * T ^ Kh :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hGKh) hrKh
    have h2' : T ^ Kh * T ^ Kh = T ^ K := by rw [← pow_add, hKh, mul_two]
    omega
  -- the perturbation bound
  have hstar : 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) * (2 * T) ≤ (T : ℝ) ^ P := by
    have hpi := Real.pi_le_four
    have h16 : (16 : ℝ) ≤ (T : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTR 4
      norm_num at this; linarith
    have h2d : (2 : ℝ) ^ (d + 1) ≤ (T : ℝ) ^ (d + 1) := pow_le_pow_left₀ (by norm_num) hTR _
    have hX : 0 ≤ (T : ℝ) ^ (G * (d + 1)) * T := by positivity
    calc 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) * (2 * T)
        = (4 * Real.pi) * (2 : ℝ) ^ (d + 1) * ((T : ℝ) ^ (G * (d + 1)) * T) := by ring
      _ ≤ 16 * (T : ℝ) ^ (d + 1) * ((T : ℝ) ^ (G * (d + 1)) * T) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) h2d (by positivity) (by norm_num)) hX
      _ ≤ (T : ℝ) ^ 4 * (T : ℝ) ^ (d + 1) * ((T : ℝ) ^ (G * (d + 1)) * T) := by gcongr
      _ = (T : ℝ) ^ (G * (d + 1) + (d + 1) + 5) := by ring
      _ ≤ (T : ℝ) ^ P := pow_le_pow_right₀ (by linarith) hGP
  -- residue classes, then chunks
  refine part_comp hPt ?_
  refine part_residues hPt hr1 hrN (fun c hc => ?_)
  refine part_comp hPt ?_
  refine part_chunks hPt hW1 (hWℓ c hc) (fun j0 W' hW' hW'2 => ?_)
  -- the polynomial on one chunk, with the near-integer top coefficient removed
  obtain ⟨p1, hp1d⟩ : ∃ q : ℝ[X],
      q = p.comp (C (r : ℝ) * X + C (c : ℝ)) - C (n : ℝ) * X ^ (d + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2d⟩ : ∃ q : ℝ[X], q = p1.comp (C 1 * X + C (j0 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨p3, hp3d⟩ : ∃ q : ℝ[X], q = p2 - C e * X ^ (d + 1) := ⟨_, rfl⟩
  have hdeg_comp : ∀ (q : ℝ[X]) (a s : ℝ), q.natDegree ≤ d + 1 →
      (q.comp (C s * X + C a)).natDegree ≤ d + 1 := fun q a s hq =>
    natDegree_comp_le.trans ((Nat.mul_le_mul hq natDegree_linear_le).trans (le_of_eq (mul_one _)))
  have hdeg_mon : ∀ a : ℝ, (C a * X ^ (d + 1)).natDegree ≤ d + 1 := fun a =>
    natDegree_C_mul_X_pow_le a (d + 1)
  have hp1 : p1.natDegree ≤ d + 1 := by
    rw [hp1d]; exact (natDegree_sub_le _ _).trans (max_le (hdeg_comp p _ _ hp) (hdeg_mon _))
  have hp1c : p1.coeff (d + 1) = e := by
    rw [hp1d, coeff_sub, coeff_comp_linear (by omega) hp, coeff_C_mul_X_pow, if_pos rfl, he_def]
  have hp2 : p2.natDegree ≤ d + 1 := by rw [hp2d]; exact hdeg_comp p1 _ _ hp1
  have hp2c : p2.coeff (d + 1) = e := by
    rw [hp2d, coeff_comp_linear (by omega) hp1, hp1c, one_pow, mul_one]
  have hp3 : p3.natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hp3d, coeff_sub, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge (d + 1) k with hk' | hk'
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp2 hk'), if_neg (by omega), sub_zero]
    · have hk1 : k = d + 1 := by omega
      rw [hk1, if_pos rfl, hp2c, sub_self]
  have hev : ∀ w : ℝ, p.eval ((r : ℝ) * (1 * w + j0) + c) =
      p3.eval w + e * w ^ (d + 1) + n * (1 * w + j0) ^ (d + 1) := by
    intro w
    rw [hp3d, hp2d, hp1d]
    simp only [eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  -- the inner freezing partition
  have hWge : (T : ℝ) ^ 4 ≤ (W' : ℝ) ^ cx d := by
    have h1 : ((T ^ G : ℕ) : ℝ) ≤ W' := by exact_mod_cast (hW ▸ hW')
    calc (T : ℝ) ^ 4 = (((T : ℝ) ^ 4) ^ K') ^ (((K' : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hK'pos).symm
      _ = ((T ^ G : ℕ) : ℝ) ^ cx d := by
          rw [hcxd, hGK', ← pow_mul, mul_comm 4 K']; push_cast; rfl
      _ ≤ (W' : ℝ) ^ cx d := Real.rpow_le_rpow (by positivity) h1 (by rw [hcxd]; positivity)
  have h4T : (4 : ℝ) * T ≤ (T : ℝ) ^ 4 := by
    have h8' : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTR 3
      norm_num at this; linarith
    nlinarith
  have hthr : 2 / (ε / 2) ≤ (W' : ℝ) ^ cx d := by
    have h1 : 2 / (ε / 2) ≤ 4 * T := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ε / 2)]; nlinarith
    linarith
  have inner := ih p3 hp3 (ε / 2) (by positivity) (by linarith) W' hthr
  refine part_mono' hPt (fun b'' r'' M'' hmem hcell => ?_) inner
  obtain ⟨hlen, θ, hθ, hcl⟩ := hcell
  refine ⟨?_, θ, hθ, fun j hj => ?_⟩
  · have hT1 : (T : ℝ) + 1 ≤ (T : ℝ) ^ 4 := by linarith
    linarith
  · have hw := hmem j hj
    have hpt : (((c + (j0 + b'' * 1) * r + j * (r'' * 1 * r)) : ℕ) : ℝ) =
        (r : ℝ) * (1 * ((b'' + j * r'' : ℕ) : ℝ) + j0) + c := by push_cast; ring
    rw [hpt, hev]
    have hz : (n : ℝ) * (1 * ((b'' + j * r'' : ℕ) : ℝ) + j0) ^ (d + 1) =
        (((n * (((b'' + j * r'' + j0 : ℕ) : ℤ)) ^ (d + 1)) : ℤ) : ℝ) := by push_cast; ring
    rw [hz, ph_add_int hph]
    have hw2 : ((b'' + j * r'' : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ G := by
      have : b'' + j * r'' ≤ 2 * T ^ G := by rw [← hW]; omega
      exact_mod_cast this
    have hpert : 2 * Real.pi * |e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)| ≤ ε / 2 := by
      have hY : 0 ≤ 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) := by positivity
      have hTP : 0 < (T : ℝ) ^ P := by positivity
      calc 2 * Real.pi * |e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)|
          = 2 * Real.pi * (|e| * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1))]
        _ ≤ 2 * Real.pi * (((T : ℝ) ^ P)⁻¹ * (2 * (T : ℝ) ^ G) ^ (d + 1)) := by
            gcongr
        _ = (2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1)) / (T : ℝ) ^ P := by
            rw [div_eq_mul_inv]; ring
        _ ≤ ε / 2 := by
            rw [div_le_iff₀ hTP]
            have h1 := mul_le_mul_of_nonneg_left hstar (by linarith : (0 : ℝ) ≤ ε / 2)
            calc 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1)
                ≤ (ε * T) * (2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1)) :=
                  le_mul_of_one_le_left hY hεT.le
              _ = ε / 2 * (2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) * (2 * T)) := by ring
              _ ≤ ε / 2 * (T : ℝ) ^ P := h1
    calc ‖ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3 + e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)) - θ‖
        ≤ ‖ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3 + e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)) -
            ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3)‖ +
          ‖ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3) - θ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * Real.pi * |e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)| + ε / 2 :=
          add_le_add (norm_ph_add_sub hph _ _) (hcl j hj)
      _ ≤ ε := by linarith

theorem freeze (hRec : (∀ D : ℕ, 1 ≤ D → ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ (D + 2))) ∧ |α * (r : ℝ) ^ D - n| ≤ (Q : ℝ)⁻¹)) : ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree ≤ d → ∀ ε : ℝ, 0 < ε →
    ε ≤ 1 → ∀ N : ℕ, 2 / ε ≤ (N : ℝ) ^ cx d → Pt N (fun b r M => ((N : ℝ) ^ cx d) ≤ (M : ℝ) ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j, j < M → ‖ph (p.eval ((b + j * r : ℕ) : ℝ)) - θ‖ ≤ ε)
  | 0 => fun p hp ε hε _ N hN => freeze_zero hPt hph hcx p hp ε hε N hN
  | d + 1 => fun p hp ε hε hε1 N hN => freeze_succ hPt hph hcx hRec d (freeze hRec d) p hp ε hε hε1 N hN

/- ### The freezing statement -/

theorem H2_of_MonoRec (hRec : (∀ D : ℕ, 1 ≤ D → ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ (D + 2))) ∧ |α * (r : ℝ) ^ D - n| ≤ (Q : ℝ)⁻¹)) : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2.H2 := by
  intro d _ ε hε hε1 L hL φ
  set p : ℝ[X] := ∑ u : Fin (d + 1), C (φ u) * X ^ u.1 with hp_def
  have hpdeg : p.natDegree ≤ d := by
    rw [hp_def]
    refine natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hev : ∀ x : ℝ, p.eval x = ∑ u : Fin (d + 1), φ u * x ^ u.1 := by
    intro x; rw [hp_def, eval_finsetSum]; simp
  have hthr : 2 / ε ≤ (L : ℝ) ^ cx d := by
    have hn : (2 ^ (2 ^ (d + 4)) : ℕ) ≠ 0 := by positivity
    have hc : cx d = (((2 ^ (2 ^ (d + 4)) : ℕ) : ℝ))⁻¹ := by rw [hcx]; push_cast; rfl
    rw [hc]
    calc 2 / ε = ((2 / ε) ^ (2 ^ (2 ^ (d + 4)))) ^ (((2 ^ (2 ^ (d + 4)) : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hn).symm
      _ ≤ (L : ℝ) ^ (((2 ^ (2 ^ (d + 4)) : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hL (by positivity)
  obtain ⟨m, b, r, M, h1, h2, h3⟩ := part_toFin hPt (freeze hPt hph hcx hRec d p hpdeg ε hε hε1 L hthr)
  refine ⟨m, b, r, M, fun s => ⟨(h1 s).1, (h1 s).2.1, by rw [← hcx]; exact (h1 s).2.2.1⟩, h2, h3, fun s => ?_⟩
  obtain ⟨θ, hθ, hc⟩ := (h1 s).2.2.2
  refine ⟨θ, hθ, fun j hj => ?_⟩
  have := hc j (mem_range.1 hj)
  rw [hev, hph] at this
  exact this


/- ### Degree one is Dirichlet -/

omit hPt hph hcx in
theorem monoRec_of_two (h : (∀ D : ℕ, 2 ≤ D → ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ (D + 2))) ∧ |α * (r : ℝ) ^ D - n| ≤ (Q : ℝ)⁻¹)) :
    (∀ D : ℕ, 1 ≤ D → ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ (D + 2))) ∧ |α * (r : ℝ) ^ D - n| ≤ (Q : ℝ)⁻¹) := by
  intro D hD α Q hQ
  rcases Nat.lt_or_ge D 2 with hD2 | hD2
  · have hD1 : D = 1 := by omega
    subst hD1
    obtain ⟨k, hk0, hkQ, hk⟩ := Real.exists_nat_abs_mul_sub_round_le α (n := Q) (by omega)
    refine ⟨k, round ((k : ℝ) * α), hk0, hkQ.trans (Nat.le_self_pow (by positivity) Q), ?_⟩
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    calc |α * (k : ℝ) ^ 1 - round ((k : ℝ) * α)| = |(k : ℝ) * α - round ((k : ℝ) * α)| := by
          rw [pow_one, mul_comm]
      _ ≤ 1 / (Q + 1) := hk
      _ ≤ (Q : ℝ)⁻¹ := by
          rw [one_div]; exact inv_anti₀ hQR (by linarith)
  · exact h D hD2 α Q hQ

end Freezing

/- ### Hypotheses -/

/-- Polynomial recurrence for squares, a weak form of Heilbronn's theorem: for every `Q ≥ 1`
some `1 ≤ r ≤ Q^(2^16)` has `α r^2` within `1/Q` of an integer. -/
def H1 : Prop :=
  ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q →
    ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ 4)) ∧ |α * (r : ℝ) ^ 2 - n| ≤ (Q : ℝ)⁻¹

/-- Polynomial recurrence for higher powers, a weak form of Danicic's theorem: for `D ≥ 3` and
every `Q ≥ 1` some `1 ≤ r ≤ Q^(2^(2^(D+2)))` has `α r^D` within `1/Q` of an integer. -/
def H2 : Prop :=
  ∀ D : ℕ, 3 ≤ D → ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q →
    ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ (D + 2))) ∧ |α * (r : ℝ) ^ D - n| ≤ (Q : ℝ)⁻¹

/- ### Glue -/

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2.H2 := by
  intro h1 h2
  refine H2_of_MonoRec
    (Pt := fun (N : ℕ) (Q : ℕ → ℕ → ℕ → Prop) =>
      ∃ (ι : Type) (_ : Fintype ι) (b r M : ι → ℕ),
        (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
        (∀ s j, j < M s → b s + j * r s < N) ∧
        (∀ i, i < N → ∃ s j, j < M s ∧ b s + j * r s = i) ∧
        (∀ s s' j j', j < M s → j' < M s' → b s + j * r s = b s' + j' * r s' → s = s' ∧ j = j'))
    (fun _ _ => Iff.rfl)
    (ph := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) (fun _ => rfl)
    (cx := fun d => ((2 : ℝ) ^ (2 ^ (d + 4)))⁻¹) (fun _ => rfl) (monoRec_of_two ?_)
  intro D hD α Q hQ
  rcases Nat.lt_or_ge D 3 with hD3 | hD3
  · have hD2 : D = 2 := by omega
    subst hD2
    exact h1 α Q hQ
  · exact h2 D hD3 α Q hQ

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1
