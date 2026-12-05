import OMAReductions.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction `Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1` of step
`Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1` (Alekseev-Liu-Thom, Theorem A / Theorem 4.3).

Splits Theorem 4.3 into its four modular ingredients from arXiv:2609.37761v2:
- `H1`: Theorem 2.4 (`pre:repair`, almost-invariant projection repair from ultraproduct spectral gap)
- `H2`: Lemma 3.3 (`phy:covariance`, resolvent-difference covariance orthogonalization)
- `H3`: Proposition 3.5 (`pov:rounding`, orthogonalization of a covering projection family)
- `H4`: Lemma 4.2 (`phy:pruning`, pruning and polar doubling via Quantum Cheeger)
-/

namespace OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Filter Matrix
open scoped Topology ComplexOrder

/-- Alekseev-Liu-Thom, Theorem 2.4 (`pre:repair`): given a spectral gap in the tracial ultraproduct,
there exist coordinatewise projections `r n` with `τ(1 - r n) ≤ α n →_ω 0` such that every
projection `p ≤ r n` with boundary energy `≤ (κ / 64) τ(p)` admits an almost-invariant repair
projection `f` close to `p` in `L^2` with comparable trace and energy `≤ α n τ(p)`. -/
def H1 : Prop :=
  ∀ (d : ℕ → ℕ), (∀ n, 0 < d n) → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
    (u : ι → (n : ℕ) → Matrix.unitaryGroup (Fin (d n)) ℂ) (κ : ℝ), 0 < κ → κ ≤ 1 →
  let q := fun (n : ℕ) (y : Matrix (Fin (d n)) (Fin (d n)) ℂ) => (∑ a, ∑ b, ‖y a b‖ ^ 2) / (d n : ℝ)
  let E := fun (n : ℕ) (y : Matrix (Fin (d n)) (Fin (d n)) ℂ) =>
    (1 / (4 * (Fintype.card ι : ℝ))) * ∑ a : ι, q n ((u a n : Matrix _ _ ℂ) * y - y * (u a n : Matrix _ _ ℂ))
  let B := fun (y : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ) =>
    ∃ C : ℝ, ∀ n, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (y n)‖ ≤ C
  let K := fun (y : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ) => B y ∧ ∀ a,
    Tendsto (fun n => q n ((u a n : Matrix _ _ ℂ) * y n - y n * (u a n : Matrix _ _ ℂ))) (hyperfilter ℕ) (𝓝 0)
  (∀ y, B y → ∃ e, K e ∧ ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, κ * q n (y n - e n) ≤ ε + E n (y n)) →
  ∃ (r : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ) (α : ℕ → ℝ),
    (∀ n, star (r n) = r n ∧ r n * r n = r n) ∧
    (∀ n, 0 < α n) ∧
    Tendsto α (hyperfilter ℕ) (𝓝 0) ∧
    (∀ n, ((1 - r n).trace).re / (d n : ℝ) ≤ α n) ∧
    ∀ n (p : Matrix (Fin (d n)) (Fin (d n)) ℂ),
      star p = p → p * p = p → p * r n = p →
      E n p ≤ (κ / 64) * ((p.trace).re / (d n : ℝ)) →
      ∃ f : Matrix (Fin (d n)) (Fin (d n)) ℂ,
        star f = f ∧ f * f = f ∧
        q n (f - p) ≤ (36 / κ) * E n p ∧
        (1 / 3 : ℝ) * (p.trace).re ≤ (f.trace).re ∧
        (f.trace).re ≤ (5 / 3 : ℝ) * (p.trace).re ∧
        E n f ≤ α n * ((p.trace).re / (d n : ℝ))

/-- Alekseev-Liu-Thom, Lemma 3.3 (`phy:covariance`): resolvent increments of an increasing sum of
almost-invariant projections produce a projection family `q` with controlled rank, energy,
past-overlap moment `∑ τ(S_{i-1}^2 q_i)`, and positive-part covering defect. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (d m : ℕ), 0 < d → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (e : Matrix (Fin d) (Fin d) ℂ) (f : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (pLow : Matrix (Fin d) (Fin d) ℂ) (γ : ℝ),
    0 < γ → γ ≤ 1 / 4 →
    (star e = e ∧ e * e = e) →
    (∀ i, star (f i) = f i ∧ f i * f i = f i) →
    (star pLow = pLow ∧ pLow * pLow = pLow) →
    let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ r, ∑ c, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r c‖ ^ 2
    let S : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
      (1 - e) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j
    let Sm : Matrix (Fin d) (Fin d) ℂ := (1 - e) + ∑ j : Fin m, f j
    (((1 - e).trace).re + ∑ i, ((f i).trace).re) / (d : ℝ) ≤ 3 →
    E (1 - e) + ∑ i, E (f i) ≤ γ ^ 16 →
    (Sm - (γ : ℂ) • (1 - pLow)).PosSemidef →
    ∃ (q : Fin m → Matrix (Fin d) (Fin d) ℂ) (R : Matrix (Fin d) (Fin d) ℂ),
      (∀ i, star (q i) = q i ∧ q i * q i = q i) ∧
      (∀ i, ((q i).trace).re ≤ ((f i).trace).re) ∧
      (∑ i, E (q i) ≤ C * γ ^ 2) ∧
      (∑ i, ((S i * S i * q i).trace).re / (d : ℝ) ≤ 3 * γ) ∧
      R.PosSemidef ∧
      (R - (1 - ∑ i, q i)).PosSemidef ∧
      (R.trace).re / (d : ℝ) ≤ (((1 - e).trace).re + (pLow.trace).re) / (d : ℝ) + 7 * γ

/-- Alekseev-Liu-Thom, Proposition 3.5 (`pov:rounding`): a family of almost-invariant projections
with total trace at most 3 and positive-part covering defect controlled by `R` admits partial
isometries `V i` with mutually orthogonal initial projections `P i = V i* V i`, ranges
`Q i = V i V i* ≤ q i`, small total energy, and controlled uncovered trace `τ(1 - ∑ P i)`. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (d m : ℕ), 0 < d → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (q : Fin m → Matrix (Fin d) (Fin d) ℂ) (R : Matrix (Fin d) (Fin d) ℂ) (s : ℝ),
    0 < s → s ≤ Real.exp (-16) →
    (∀ i, star (q i) = q i ∧ q i * q i = q i) →
    R.PosSemidef →
    (R - (1 - ∑ i, q i)).PosSemidef →
    (∑ i, ((q i).trace).re) / (d : ℝ) ≤ 3 →
    let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ r, ∑ c, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r c‖ ^ 2
    (∑ i, E (q i) ≤ s) →
    ∃ V : Fin m → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, (star (V i) * V i) * (star (V i) * V i) = star (V i) * V i) ∧
      (∀ i, (V i * star (V i)) * (V i * star (V i)) = V i * star (V i)) ∧
      (∀ i j, i ≠ j → (star (V i) * V i) * (star (V j) * V j) = 0) ∧
      (∀ i, (V i * star (V i)) * q i = V i * star (V i)) ∧
      (∑ i, E (V i) ≤ C / Real.sqrt (Real.log (1 / s))) ∧
      ((1 - ∑ i, star (V i) * V i).trace).re / (d : ℝ) ≤
        (R.trace).re / (d : ℝ) + C / Real.sqrt (Real.log (1 / s))

/-- Alekseev-Liu-Thom, Lemma 4.2 (`phy:pruning`): a block-diagonal unitary tuple with almost
expansion beneath each block `P i` can be pruned to subprojections `e i ≤ P i` and perturbed to
a doubled unitary tuple `v b a` commuting with all `e i`, acting as the identity on
`e0 = 1 - ∑ e i`, close to `w` in `L^2`, and having scalar gap `(κ')^2 / 256` on every nonzero
retained block `e i`. -/
def H4 : Prop :=
  ∀ (d m : ℕ), 0 < d → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
    (w : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (P0 : Matrix (Fin d) (Fin d) ℂ) (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (κ' : ℝ) (ξ : Fin m → ℝ),
    0 < κ' → κ' < 1 → (∀ i, 0 ≤ ξ i) →
    (star P0 = P0 ∧ P0 * P0 = P0) →
    (∀ i, star (P i) = P i ∧ P i * P i = P i) →
    (∀ i, P0 * P i = 0) →
    (∀ i j, i ≠ j → P i * P j = 0) →
    (P0 + ∑ i, P i = 1) →
    (∀ a, (w a : Matrix _ _ ℂ) * P0 = P0 * (w a : Matrix _ _ ℂ)) →
    (∀ a i, (w a : Matrix _ _ ℂ) * P i = P i * (w a : Matrix _ _ ℂ)) →
    let q := fun (y : Matrix (Fin d) (Fin d) ℂ) => (∑ r, ∑ c, ‖y r c‖ ^ 2) / (d : ℝ)
    let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ))) * ∑ a : ι, q ((w a : Matrix _ _ ℂ) * y - y * (w a : Matrix _ _ ℂ))
    (∀ i (p : Matrix (Fin d) (Fin d) ℂ), star p = p → p * p = p → p * P i = p →
      2 * (p.trace).re ≤ ((P i).trace).re → κ' * ((p.trace).re / (d : ℝ)) - ξ i ≤ E p) →
    ∃ (e : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (v : Bool → ι → Matrix.unitaryGroup (Fin d) ℂ),
      let e0 := (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, e i
      (∀ i, star (e i) = e i ∧ e i * e i = e i ∧ e i * P i = e i) ∧
      (∀ b a i, (v b a : Matrix _ _ ℂ) * e i = e i * (v b a : Matrix _ _ ℂ)) ∧
      (∀ b a, (v b a : Matrix _ _ ℂ) * e0 = e0) ∧
      (e0.trace).re / (d : ℝ) ≤ (P0.trace).re / (d : ℝ) + 16 * (∑ i, ξ i) / κ' ∧
      (∑ b : Bool, ∑ a : ι, q ((v b a : Matrix _ _ ℂ) - (w a : Matrix _ _ ℂ))) ≤
        2 * (Fintype.card ι : ℝ) * (∑ i, ξ i) +
        8 * (Fintype.card ι : ℝ) * ((e0.trace).re / (d : ℝ)) ∧
      ∀ i, e i ≠ 0 → ∀ x : Matrix (Fin d) (Fin d) ℂ, e i * x * e i = x →
        (κ' ^ 2 / 256) * q (x - (x.trace / (e i).trace) • e i) ≤
          (1 / (8 * (Fintype.card ι : ℝ))) *
            ∑ b : Bool, ∑ a : ι, q ((v b a : Matrix _ _ ℂ) * x - x * (v b a : Matrix _ _ ℂ))

/- ### Section 1: Def-free Hilbert-Schmidt, operator-bound, spectral, and projection helpers -/

lemma ss_conjTranspose_r {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖Aᴴ i j‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Finset.sum_comm]; simp [Matrix.conjTranspose_apply]

lemma ss_eq_zero_iff_r {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    (∑ i, ∑ j, ‖A i j‖ ^ 2) = 0 ↔ A = 0 := by
  constructor
  · intro h; ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 j (Finset.mem_univ _)
    simpa using h2
  · rintro rfl; simp

lemma trace_conjTranspose_mul_self_r {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma re_trace_conjTranspose_mul_self_r {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ((Aᴴ * A).trace).re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [trace_conjTranspose_mul_self_r, Complex.ofReal_re]

lemma re_trace_conjTranspose_mul_comm_r {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℂ) : ((Aᴴ * B).trace).re = ((Bᴴ * A).trace).re := by
  have h : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
    rw [Matrix.trace, star_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul',
      Matrix.conjTranspose_apply, star_star, mul_comm]
  rw [← Complex.conj_re, ← Complex.star_def, h]

lemma ss_add_eq_r {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 =
      (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * ((Aᴴ * B).trace).re + (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  rw [← re_trace_conjTranspose_mul_self_r, ← re_trace_conjTranspose_mul_self_r,
    ← re_trace_conjTranspose_mul_self_r]
  have h : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  rw [h, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re,
    Complex.add_re, re_trace_conjTranspose_mul_comm_r B A]
  ring

lemma ss_sub_eq_r {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 =
      (∑ i, ∑ j, ‖A i j‖ ^ 2) - 2 * ((Aᴴ * B).trace).re + (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  have h := ss_add_eq_r A (-B)
  rw [← sub_eq_add_neg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at h
  have hneg : ∑ i, ∑ j, ‖(-B) i j‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by simp
  rw [hneg] at h; linarith

lemma ss_add_le_r {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 ≤
      2 * (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  have h1 := ss_add_eq_r A B
  have h2 := ss_sub_eq_r A B
  have h3 : 0 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma ss_sub_le_r {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 ≤
      2 * (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  have h := ss_add_le_r A (-B)
  have hneg : ∑ i, ∑ j, ‖(-B) i j‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by simp
  rw [← sub_eq_add_neg, hneg] at h; exact h

lemma ss_add3_le_r {α β : Type*} [Fintype α] [Fintype β] (A B C : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖(A + B + C) i j‖ ^ 2 ≤
      2 * (∑ i, ∑ j, ‖A i j‖ ^ 2) + 4 * (∑ i, ∑ j, ‖B i j‖ ^ 2) +
        4 * (∑ i, ∑ j, ‖C i j‖ ^ 2) := by
  have h1 : A + B + C = A + (B + C) := by abel
  rw [h1]
  linarith [ss_add_le_r A (B + C), ss_add_le_r B C]

lemma sqrt_ss_add_le_r {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖(A + B) i j‖ ^ 2) ≤
      Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  have hnnA : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnnB : 0 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ((Aᴴ * B).trace).re ≤
      Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
    have htr : ((Aᴴ * B).trace).re = ∑ i, ∑ j, (star (A i j) * B i j).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
    rw [htr]
    have h1 : ∑ i, ∑ j, (star (A i j) * B i j).re ≤ ∑ p : α × β, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      calc (star (A i j) * B i j).re ≤ ‖star (A i j) * B i j‖ := Complex.re_le_norm _
        _ = ‖A i j‖ * ‖B i j‖ := by rw [norm_mul, norm_star]
    have h2 : (∑ p : α × β, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤
        (∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
      have hAeq : (∑ p : α × β, ‖A p.1 p.2‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := Fintype.sum_prod_type _
      have hBeq : (∑ p : α × β, ‖B p.1 p.2‖ ^ 2) = ∑ i, ∑ j, ‖B i j‖ ^ 2 := Fintype.sum_prod_type _
      rw [← hAeq, ← hBeq]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul hnnA] at h3
    exact h1.trans h3
  have hsq : ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 ≤
      (Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2)) ^ 2 := by
    rw [ss_add_eq_r, add_sq, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB]; linarith
  calc Real.sqrt (∑ i, ∑ j, ‖(A + B) i j‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma vec_norm_sq_eq_dot_r {α : Type*} [Fintype α] (v : α → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma opBound_mul_r {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℂ} {B : Matrix β γ ℂ} {CA CB : ℝ}
    (hA : ∀ v : β → ℂ, ∑ i, ‖(A.mulVec v) i‖ ^ 2 ≤ CA ^ 2 * ∑ j, ‖v j‖ ^ 2)
    (hB : ∀ v : γ → ℂ, ∑ i, ‖(B.mulVec v) i‖ ^ 2 ≤ CB ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ∀ v : γ → ℂ, ∑ i, ‖((A * B).mulVec v) i‖ ^ 2 ≤ (CA * CB) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  intro v; rw [← Matrix.mulVec_mulVec]
  calc ∑ i, ‖(A.mulVec (B.mulVec v)) i‖ ^ 2
      ≤ CA ^ 2 * ∑ j, ‖(B.mulVec v) j‖ ^ 2 := hA _
    _ ≤ CA ^ 2 * (CB ^ 2 * ∑ k, ‖v k‖ ^ 2) := mul_le_mul_of_nonneg_left (hB v) (sq_nonneg CA)
    _ = (CA * CB) ^ 2 * ∑ k, ‖v k‖ ^ 2 := by ring

lemma opBound_conjTranspose_r {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α β ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ v : β → ℂ, ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ∀ w : α → ℂ, ∑ j, ‖(Mᴴ.mulVec w) j‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  intro w
  let v : β → ℂ := Mᴴ.mulVec w
  have hv_nn : 0 ≤ ∑ j, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_nn : 0 ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ (M.mulVec v) := by
    rw [vec_norm_sq_eq_dot_r]
    have hL : star v ⬝ᵥ v = ∑ j : β, ∑ i : α, ∑ k : α, star (w i) * (M i j * (star (M k j) * w k)) := by
      simp only [dotProduct, v, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hR : star w ⬝ᵥ (M.mulVec v) = ∑ i : α, ∑ j : β, ∑ k : α, star (w i) * (M i j * (star (M k j) * w k)) := by
      simp only [dotProduct, v, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [hL, hR, Finset.sum_comm]
  have hre : ∑ j, ‖v j‖ ^ 2 = (star w ⬝ᵥ (M.mulVec v)).re := by
    have := congrArg Complex.re hinner
    rwa [Complex.ofReal_re] at this
  have hcs : ∑ j, ‖v j‖ ^ 2 ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖(M.mulVec v) i‖ ^ 2) := by
    rw [hre]
    have h1 : (star w ⬝ᵥ (M.mulVec v)).re ≤ ∑ i, ‖w i‖ * ‖(M.mulVec v) i‖ := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (star (w i) * (M.mulVec v) i).re ≤ ‖star (w i) * (M.mulVec v) i‖ := Complex.re_le_norm _
        _ = ‖w i‖ * ‖(M.mulVec v) i‖ := by rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun i => ‖w i‖) (fun i => ‖(M.mulVec v) i‖)
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul hw_nn] at h3
    exact h1.trans h3
  have hbd : Real.sqrt (∑ i, ‖(M.mulVec v) i‖ ^ 2) ≤ C * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
    have h1 := Real.sqrt_le_sqrt (hM v)
    rwa [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at h1
  have hstep : ∑ j, ‖v j‖ ^ 2 ≤ C * Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
    calc ∑ j, ‖v j‖ ^ 2 ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖(M.mulVec v) i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * (C * Real.sqrt (∑ j, ‖v j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _)
      _ = _ := by ring
  by_cases hv0 : ∑ j, ‖v j‖ ^ 2 = 0
  · rw [hv0]; exact mul_nonneg (sq_nonneg C) hw_nn
  · have hv_pos : 0 < Real.sqrt (∑ j, ‖v j‖ ^ 2) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne hv_nn (Ne.symm hv0))
    have hrt : Real.sqrt (∑ j, ‖v j‖ ^ 2) ≤ C * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
      have hsq : Real.sqrt (∑ j, ‖v j‖ ^ 2) * Real.sqrt (∑ j, ‖v j‖ ^ 2) ≤
          (C * Real.sqrt (∑ i, ‖w i‖ ^ 2)) * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
        rwa [Real.mul_self_sqrt hv_nn]
      exact le_of_mul_le_mul_right hsq hv_pos
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rwa [Real.sq_sqrt hv_nn, mul_pow, Real.sq_sqrt hw_nn] at hsq2

lemma ss_mul_left_le_r {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℂ} {C : ℝ}
    (hA : ∀ v : β → ℂ, ∑ i, ‖(A.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2)
    (B : Matrix β γ ℂ) :
    ∑ i, ∑ k, ‖(A * B) i k‖ ^ 2 ≤ C ^ 2 * ∑ j, ∑ k, ‖B j k‖ ^ 2 := by
  rw [Finset.sum_comm (f := fun i k => ‖(A * B) i k‖ ^ 2),
    Finset.sum_comm (f := fun j k => ‖B j k‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := hA (fun j => B j k)
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hk

lemma ss_mul_right_le_r {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℂ) {B : Matrix β γ ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ v : γ → ℂ, ∑ i, ‖(B.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ∑ i, ∑ k, ‖(A * B) i k‖ ^ 2 ≤ C ^ 2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [← ss_conjTranspose_r (A * B), Matrix.conjTranspose_mul, ← ss_conjTranspose_r A]
  exact ss_mul_left_le_r (opBound_conjTranspose_r hC hB) Aᴴ

lemma opBound_unitary_r {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    ∀ v : α → ℂ, ∑ i, ‖(U.mulVec v) i‖ ^ 2 ≤ 1 ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  intro v; rw [one_pow, one_mul]
  have heq : ((∑ i, ‖(U.mulVec v) i‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [vec_norm_sq_eq_dot_r, vec_norm_sq_eq_dot_r]
    have h1 : star (U.mulVec v) = star v ᵥ* star U := by
      ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.star_apply, mul_comm]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Unitary.star_mul_self_of_mem hU,
      Matrix.vecMul_one]
  exact le_of_eq (Complex.ofReal_injective heq)

lemma ss_unitary_mul_r {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (A : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖(U * A) i j‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [← re_trace_conjTranspose_mul_self_r, ← re_trace_conjTranspose_mul_self_r,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
    ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, Matrix.one_mul]

lemma ss_mul_unitary_r {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {U : Matrix β β ℂ} (hU : U ∈ Matrix.unitaryGroup β ℂ) (A : Matrix α β ℂ) :
    ∑ i, ∑ j, ‖(A * U) i j‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [← ss_conjTranspose_r (A * U), Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
    ss_unitary_mul_r (Unitary.star_mem hU), ss_conjTranspose_r]

lemma opBound_of_conjTranspose_mul_le_r {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix α β ℂ} {C : ℝ}
    (h : ((C : ℂ) ^ 2 • (1 : Matrix β β ℂ) - Mᴴ * M).PosSemidef) :
    ∀ v : β → ℂ, ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  intro v
  have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.1 h).2 v
  have h1 : star v ⬝ᵥ (((C : ℂ) ^ 2 • (1 : Matrix β β ℂ) - Mᴴ * M).mulVec v) =
      ((C ^ 2 * ∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(M.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hmv : star v ⬝ᵥ (Mᴴ.mulVec (M.mulVec v)) = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
      rw [Matrix.dotProduct_mulVec]
      have hvm : star v ᵥ* Mᴴ = star (M.mulVec v) := by
        ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hvm]
    rw [hmv, ← vec_norm_sq_eq_dot_r, ← vec_norm_sq_eq_dot_r]
    push_cast; ring
  rw [h1] at hv
  have hre := (Complex.le_def.1 hv).1
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

/- Unitary-diagonal & spectral functional calculus lemmas (def-free) -/

lemma udiag_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (d : α → ℝ) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U).IsHermitian := by
  change star _ = _
  rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  congr 2; ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.star_apply]
  · simp [Matrix.star_apply, h, Ne.symm h]

lemma specFn_id {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix α α ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix α α ℂ) = A := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using h.symm

lemma udiag_const {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (c : ℝ) :
    U * Matrix.diagonal (fun _ : α => (c : ℂ)) * star U = (c : ℂ) • (1 : Matrix α α ℂ) := by
  have h1 : Matrix.diagonal (fun _ : α => (c : ℂ)) = (c : ℂ) • (1 : Matrix α α ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.mul_star_self_of_mem hU]

lemma udiag_mul {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (d1 d2 : α → ℝ) :
    (U * Matrix.diagonal (fun i => (d1 i : ℂ)) * star U) *
    (U * Matrix.diagonal (fun i => (d2 i : ℂ)) * star U) =
    U * Matrix.diagonal (fun i => ((d1 i * d2 i : ℝ) : ℂ)) * star U := by
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  calc U * diagonal (fun i => (d1 i : ℂ)) * star U * (U * diagonal (fun i => (d2 i : ℂ)) * star U)
      = U * diagonal (fun i => (d1 i : ℂ)) * (star U * U) * diagonal (fun i => (d2 i : ℂ)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (d1 i : ℂ)) * diagonal (fun i => (d2 i : ℂ))) * star U := by
        rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; simp [Complex.ofReal_mul]

lemma udiag_add {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (d1 d2 : α → ℝ) :
    (U * Matrix.diagonal (fun i => (d1 i : ℂ)) * star U) +
    (U * Matrix.diagonal (fun i => (d2 i : ℂ)) * star U) =
    U * Matrix.diagonal (fun i => ((d1 i + d2 i : ℝ) : ℂ)) * star U := by
  rw [← add_mul, ← mul_add]
  congr 2; ext i j; by_cases h : i = j <;> simp [h]

lemma udiag_sub {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (d1 d2 : α → ℝ) :
    (U * Matrix.diagonal (fun i => (d1 i : ℂ)) * star U) -
    (U * Matrix.diagonal (fun i => (d2 i : ℂ)) * star U) =
    U * Matrix.diagonal (fun i => ((d1 i - d2 i : ℝ) : ℂ)) * star U := by
  rw [← sub_mul, ← mul_sub]
  congr 2; ext i j; by_cases h : i = j <;> simp [h]

lemma udiag_smul {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (c : ℝ) (d : α → ℝ) :
    (c : ℂ) • (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) =
    U * Matrix.diagonal (fun i => ((c * d i : ℝ) : ℂ)) * star U := by
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2; ext i j; by_cases h : i = j <;> simp [h]

lemma udiag_re_trace {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) :
    ((U * Matrix.diagonal (fun i => (d i : ℂ)) * star U).trace).re = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  simp

lemma udiag_ss {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) :
    ∑ i, ∑ j, ‖(U * Matrix.diagonal (fun k => (d k : ℂ)) * star U) i j‖ ^ 2 = ∑ i, (d i) ^ 2 := by
  rw [← re_trace_conjTranspose_mul_self_r, (udiag_isHermitian U d).eq, udiag_mul hU, udiag_re_trace hU]
  refine Finset.sum_congr rfl fun i _ => (sq _).symm

lemma udiag_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (d : α → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U).PosSemidef := by
  have h1 := (Matrix.posSemidef_diagonal_iff.2 fun i =>
    show (0 : ℂ) ≤ (d i : ℂ) from Complex.le_def.2 ⟨by simpa using hd i, by simp⟩).mul_mul_conjTranspose_same U
  simpa [Matrix.star_eq_conjTranspose] using h1

lemma udiag_opBound {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) {C : ℝ}
    (hd : ∀ i, |d i| ≤ C) :
    ∀ v : α → ℂ, ∑ i, ‖((U * Matrix.diagonal (fun k => (d k : ℂ)) * star U).mulVec v) i‖ ^ 2 ≤
      C ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  refine opBound_of_conjTranspose_mul_le_r ?_
  rw [(udiag_isHermitian U d).eq, udiag_mul hU, ← Complex.ofReal_pow, ← udiag_const hU (C ^ 2),
    udiag_sub]
  refine udiag_posSemidef U (fun i => C ^ 2 - d i * d i) fun i => ?_
  have hi := hd i; nlinarith [sq_abs (d i), abs_nonneg (d i)]

lemma diag_intertwine_fn_r {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {μ : α → ℝ} {ν : β → ℝ} {Q : Matrix α β ℂ}
    (hQ : Matrix.diagonal (fun i => (μ i : ℂ)) * Q = Q * Matrix.diagonal (fun j => (ν j : ℂ)))
    (f : ℝ → ℝ) :
    Matrix.diagonal (fun i => (f (μ i) : ℂ)) * Q = Q * Matrix.diagonal (fun j => (f (ν j) : ℂ)) := by
  ext i j
  have hij := congrFun (congrFun hQ i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
  by_cases h0 : Q i j = 0
  · simp [h0]
  · have heq : (μ i : ℂ) = (ν j : ℂ) := by
      have : ((μ i : ℂ) - (ν j : ℂ)) * Q i j = 0 := by linear_combination hij
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
    rw [Complex.ofReal_injective heq, mul_comm]

lemma specFn_intertwine {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {B : Matrix β β ℂ} (hB : B.IsHermitian)
    {X : Matrix α β ℂ} (hX : A * X = X * B) (f : ℝ → ℝ) :
    ((hA.eigenvectorUnitary : Matrix α α ℂ) * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix α α ℂ)) * X =
    X * ((hB.eigenvectorUnitary : Matrix β β ℂ) * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) *
      star (hB.eigenvectorUnitary : Matrix β β ℂ)) := by
  let UA := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let UB := (hB.eigenvectorUnitary : Matrix β β ℂ)
  let Q := star UA * X * UB
  have hUA1 : star UA * UA = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hUA2 : UA * star UA = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hUB1 : star UB * UB = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hUB2 : UB * star UB = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have hQ : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Q =
      Q * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
    have h1 := congrArg (fun M => star UA * M * UB) hX
    rw [← specFn_id A hA, ← specFn_id B hB] at h1
    have lhs_eq : star UA * (UA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star UA * X) * UB =
        diagonal (fun i => (hA.eigenvalues i : ℂ)) * Q := by
      simp only [Q, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star UA) UA, hUA1, Matrix.one_mul]
    have rhs_eq : star UA * (X * (UB * diagonal (fun j => (hB.eigenvalues j : ℂ)) * star UB)) * UB =
        Q * diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
      simp only [Q, Matrix.mul_assoc, hUB1, Matrix.mul_one]
    rwa [lhs_eq, rhs_eq] at h1
  have hQf := diag_intertwine_fn_r hQ f
  have h2 := congrArg (fun M => UA * M * star UB) hQf
  have lhs2 : UA * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q) * star UB =
      (UA * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * star UA) * X := by
    simp only [Q, Matrix.mul_assoc, hUB2, Matrix.mul_one]
  have rhs2 : UA * (Q * diagonal (fun j => (f (hB.eigenvalues j) : ℂ))) * star UB =
      X * (UB * diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) * star UB) := by
    simp only [Q, Matrix.mul_assoc]; rw [← Matrix.mul_assoc UA (star UA), hUA2, Matrix.one_mul]
  rwa [lhs2, rhs2] at h2

lemma specFn_indep_diag {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (μ : α → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U) (f : ℝ → ℝ) :
    (hA.eigenvectorUnitary : Matrix α α ℂ) * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix α α ℂ) =
      U * Matrix.diagonal (fun i => (f (μ i) : ℂ)) * star U := by
  let D : Matrix α α ℂ := Matrix.diagonal (fun i => (μ i : ℂ))
  have hD : D.IsHermitian := by
    change Dᴴ = D; ext i j
    by_cases h : i = j
    · subst h; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hUA : A * U = U * D := by
    rw [hdiag, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
  have hinter := specFn_intertwine hA hD hUA f
  have hDf : (hD.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (f (hD.eigenvalues i) : ℂ)) *
      star (hD.eigenvectorUnitary : Matrix α α ℂ) = Matrix.diagonal (fun i => (f (μ i) : ℂ)) := by
    let UD := (hD.eigenvectorUnitary : Matrix α α ℂ)
    have hUD1 : star UD * UD = 1 := Unitary.star_mul_self_of_mem hD.eigenvectorUnitary.2
    have hUD2 : UD * star UD = 1 := Unitary.mul_star_self_of_mem hD.eigenvectorUnitary.2
    have hQ : D * UD = UD * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
      calc D * UD = (UD * diagonal (fun i => (hD.eigenvalues i : ℂ)) * star UD) * UD := by
            rw [specFn_id D hD]
        _ = UD * diagonal (fun i => (hD.eigenvalues i : ℂ)) * (star UD * UD) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUD1, Matrix.mul_one]
    have hQf := diag_intertwine_fn_r hQ f
    calc UD * diagonal (fun i => (f (hD.eigenvalues i) : ℂ)) * star UD
        = diagonal (fun i => (f (μ i) : ℂ)) * UD * star UD := by rw [← hQf]
      _ = _ := by rw [Matrix.mul_assoc, hUD2, Matrix.mul_one]
  rw [hDf] at hinter
  let M := (hA.eigenvectorUnitary : Matrix α α ℂ) * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix α α ℂ)
  calc M = M * (U * star U) := by rw [Unitary.mul_star_self_of_mem hU, Matrix.mul_one]
    _ = M * U * star U := (Matrix.mul_assoc _ _ _).symm
    _ = U * diagonal (fun i => (f (μ i) : ℂ)) * star U := by rw [hinter]

lemma specFn_eig_lower {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {a : ℝ}
    (h : (A - (a : ℂ) • (1 : Matrix α α ℂ)).PosSemidef) (i : α) :
    a ≤ hA.eigenvalues i := by
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hsub : A - (a : ℂ) • (1 : Matrix α α ℂ) =
      U * Matrix.diagonal (fun j => ((hA.eigenvalues j - a : ℝ) : ℂ)) * star U := by
    rw [← udiag_sub U hA.eigenvalues (fun _ => a), specFn_id, udiag_const hA.eigenvectorUnitary.2]
  have hd : (Matrix.diagonal (fun j => ((hA.eigenvalues j - a : ℝ) : ℂ))).PosSemidef := by
    have h1 := h.conjTranspose_mul_mul_same U
    have heq : Uᴴ * (A - (a : ℂ) • 1) * U =
        Matrix.diagonal (fun j => ((hA.eigenvalues j - a : ℝ) : ℂ)) := by
      rw [hsub, ← Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h1
  have hre := (Complex.le_def.1 ((Matrix.posSemidef_diagonal_iff.1 hd) i)).1
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

lemma specFn_eig_upper {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {b : ℝ}
    (h : ((b : ℂ) • (1 : Matrix α α ℂ) - A).PosSemidef) (i : α) :
    hA.eigenvalues i ≤ b := by
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hsub : (b : ℂ) • (1 : Matrix α α ℂ) - A =
      U * Matrix.diagonal (fun j => ((b - hA.eigenvalues j : ℝ) : ℂ)) * star U := by
    rw [← udiag_sub U (fun _ => b) hA.eigenvalues, specFn_id, udiag_const hA.eigenvectorUnitary.2]
  have hd : (Matrix.diagonal (fun j => ((b - hA.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
    have h1 := h.conjTranspose_mul_mul_same U
    have heq : Uᴴ * ((b : ℂ) • 1 - A) * U =
        Matrix.diagonal (fun j => ((b - hA.eigenvalues j : ℝ) : ℂ)) := by
      rw [hsub, ← Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h1
  have hre := (Complex.le_def.1 ((Matrix.posSemidef_diagonal_iff.1 hd) i)).1
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

lemma udiag_indicator_proj {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (p : α → Prop) [DecidablePred p] :
    let P := U * Matrix.diagonal (fun i => ((if p i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U
    star P = P ∧ P * P = P := by
  intro P
  refine ⟨udiag_isHermitian U _, ?_⟩
  dsimp only [P]; rw [udiag_mul hU]
  congr 2; ext i j; by_cases hij : i = j <;> simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
  · split_ifs <;> norm_num

lemma posSemidef_re_trace_nonneg_r {α : Type*} [Fintype α] {A : Matrix α α ℂ}
    (hA : A.PosSemidef) : 0 ≤ (A.trace).re :=
  (Complex.le_def.1 hA.trace_nonneg).1

lemma posSemidef_trace_mul_nonneg_r {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  have hAeig : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i :=
    hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hA
  let U := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let S := U * Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) * star U
  have hSsa : Sᴴ = S := (udiag_isHermitian U _).eq
  have hSsq : S * S = A := by
    dsimp only [S]
    rw [udiag_mul hA.isHermitian.eigenvectorUnitary.2]
    have hdiag : Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) *
        Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
      congr 1; ext i; rw [Real.mul_self_sqrt (hAeig i)]
    rw [hdiag, specFn_id]
  have htr : (A * B).trace = (Sᴴ * B * S).trace := by
    rw [hSsa, Matrix.trace_mul_comm (S * B) S, ← Matrix.mul_assoc, hSsq]
  rw [htr]
  exact posSemidef_re_trace_nonneg_r (hB.conjTranspose_mul_mul_same S)

lemma posSemidef_trace_mul_le_r {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Matrix α α ℂ} (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    ((A * B).trace).re ≤ ((A * C).trace).re := by
  have h := posSemidef_trace_mul_nonneg_r hA hBC
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at h; linarith

lemma posSemidef_conjTranspose_mul_self_r {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℂ) : (Aᴴ * A).PosSemidef := by
  simpa using (Matrix.PosSemidef.one (n := α) (R := ℂ)).conjTranspose_mul_mul_same A

/- Projection helpers -/

lemma proj_posSemidef_r {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self_r P
  rwa [← Matrix.star_eq_conjTranspose, hP.1, hP.2] at h

lemma proj_one_sub_r {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) : star (1 - P) = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  refine ⟨by rw [star_sub, star_one, hP.1], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP.2]; abel

lemma proj_opBound_r {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) :
    ∀ v : α → ℂ, ∑ i, ‖(P.mulVec v) i‖ ^ 2 ≤ 1 ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  refine opBound_of_conjTranspose_mul_le_r ?_
  rw [← Matrix.star_eq_conjTranspose, hP.1, hP.2]
  simpa using proj_posSemidef_r (proj_one_sub_r hP)

lemma proj_ss_eq_re_trace_r {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) : (∑ i, ∑ j, ‖P i j‖ ^ 2) = (P.trace).re := by
  rw [← re_trace_conjTranspose_mul_self_r, ← Matrix.star_eq_conjTranspose, hP.1, hP.2]

lemma proj_eigenvalues_zero_or_one_r {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) (i : α) :
    (show P.IsHermitian from hP.1).eigenvalues i = 0 ∨ (show P.IsHermitian from hP.1).eigenvalues i = 1 := by
  have hA : P.IsHermitian := hP.1
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hdiff : ∑ r, ∑ c, ‖(U * Matrix.diagonal (fun k => ((hA.eigenvalues k * hA.eigenvalues k - hA.eigenvalues k : ℝ) : ℂ)) * star U) r c‖ ^ 2 = 0 := by
    rw [← udiag_sub U (fun k => hA.eigenvalues k * hA.eigenvalues k) hA.eigenvalues,
      ← udiag_mul hA.eigenvectorUnitary.2 hA.eigenvalues hA.eigenvalues, specFn_id, hP.2, sub_self]
    simp
  rw [udiag_ss hA.eigenvectorUnitary.2] at hdiff
  have hi : (hA.eigenvalues i * hA.eigenvalues i - hA.eigenvalues i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hdiff i (Finset.mem_univ _)
  have h0 : hA.eigenvalues i * (hA.eigenvalues i - 1) = 0 := by
    have := sq_eq_zero_iff.1 hi; linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

lemma proj_re_trace_eq_card_r {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) :
    ((Finset.univ.filter (fun i => (show P.IsHermitian from hP.1).eigenvalues i = 1)).card : ℝ) =
      (P.trace).re := by
  have hA : P.IsHermitian := hP.1
  have htr := udiag_re_trace hA.eigenvectorUnitary.2 hA.eigenvalues
  rw [specFn_id] at htr
  rw [htr, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases proj_eigenvalues_zero_or_one_r hP i with h0 | h1
  · simp [h0]
  · simp [h1]

lemma proj_le_symm_r {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) (hQ : star Q = Q ∧ Q * Q = Q) (h : P * Q = P) :
    Q * P = P := by
  have := congrArg star h; rwa [star_mul, hP.1, hQ.1] at this

lemma proj_sub_isProj_r {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) (hQ : star Q = Q ∧ Q * Q = Q) (h : P * Q = P) :
    star (Q - P) = Q - P ∧ (Q - P) * (Q - P) = Q - P := by
  have hQP := proj_le_symm_r hP hQ h
  exact ⟨by rw [star_sub, hQ.1, hP.1],
    by rw [sub_mul, mul_sub, mul_sub, hQ.2, hP.2, h, hQP]; abel⟩

lemma proj_dist_sq_r {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) (hQ : star Q = Q ∧ Q * Q = Q) :
    ∑ i, ∑ j, ‖(P - Q) i j‖ ^ 2 = (P.trace).re + (Q.trace).re - 2 * ((P * Q).trace).re := by
  rw [ss_sub_eq_r, proj_ss_eq_re_trace_r hP, proj_ss_eq_re_trace_r hQ,
    ← Matrix.star_eq_conjTranspose, hP.1]; ring

lemma proj_trace_mul_le_left_r {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) (hQ : star Q = Q ∧ Q * Q = Q) :
    ((P * Q).trace).re ≤ (P.trace).re := by
  have h := posSemidef_trace_mul_nonneg_r (proj_posSemidef_r hP) (proj_posSemidef_r (proj_one_sub_r hQ))
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re] at h; linarith

lemma proj_abs_trace_sub_le_r {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : star P = P ∧ P * P = P) (hQ : star Q = Q ∧ Q * Q = Q) :
    |(P.trace).re - (Q.trace).re| ≤ ∑ i, ∑ j, ‖(P - Q) i j‖ ^ 2 := by
  rw [proj_dist_sq_r hP hQ, abs_le]
  have h1 := proj_trace_mul_le_left_r hP hQ
  have h2 : ((P * Q).trace).re ≤ (Q.trace).re := by
    rw [Matrix.trace_mul_comm]; exact proj_trace_mul_le_left_r hQ hP
  constructor <;> linarith

lemma proj_finrank_range_r {α : Type*} [Fintype α] [DecidableEq α] {R : Matrix α α ℂ}
    (hR : star R = R ∧ R * R = R) :
    (Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin R)) : ℝ) = (R.trace).re := by
  have hA : R.IsHermitian := hR.1
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  let eU : (α → ℂ) ≃ₗ[ℂ] (α → ℂ) := LinearEquiv.ofLinearMap (Matrix.mulVecLin U)
    (Matrix.mulVecLin (star U))
    (LinearMap.ext fun v => by
      ext i; change (U.mulVec ((star U).mulVec v)) i = v i
      rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      ext i; change ((star U).mulVec (U.mulVec v)) i = v i
      rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec])
  have hR_eq : Matrix.mulVecLin R =
      eU.toLinearMap.comp ((Matrix.mulVecLin D).comp eU.symm.toLinearMap) := by
    ext v i
    have hspec : R = U * D * star U := (specFn_id R hA).symm
    simp [eU, hspec, Matrix.mulVec_mulVec]
  have hran_eq : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin R)) =
      Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin D)) := by
    rw [hR_eq, LinearMap.range_comp, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]
  rw [hran_eq, ← proj_re_trace_eq_card_r hR]
  congr 1
  let Tset : Finset α := Finset.univ.filter (fun i => hA.eigenvalues i = 1)
  have hD_ran : LinearMap.range (Matrix.mulVecLin D) =
      Submodule.span ℂ ((fun i : α => Pi.single (M := fun _ : α => ℂ) i (1 : ℂ)) '' (Tset : Set α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : Matrix.mulVecLin D v =
          ∑ i ∈ Tset, (v i) • Pi.single (M := fun _ : α => ℂ) i (1 : ℂ) := by
        ext j
        simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Tset]
        rcases proj_eigenvalues_zero_or_one_r hR j with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hv]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi1 : hA.eigenvalues i = 1 := (Finset.mem_filter.1 hi).2
      refine ⟨Pi.single (M := fun _ : α => ℂ) i (1 : ℂ), ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Pi.single_apply]
      split_ifs with hji
      · subst hji; simp [hi1]
      · simp
  rw [hD_ran]
  have hli : LinearIndependent ℂ (fun i : Tset => Pi.single (M := fun _ : α => ℂ) (i : α) (1 : ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun hg (i : α)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Pi.zero_apply] at h1
    have h2 : ∑ x : Tset, (if (i : α) = (x : α) then g x else 0) = g i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Subtype.coe_ne_coe.2 hbi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h2] at h1; exact h1
  have himg : ((fun i : α => Pi.single (M := fun _ : α => ℂ) i (1 : ℂ)) '' (Tset : Set α)) =
      Set.range (fun i : Tset => Pi.single (M := fun _ : α => ℂ) (i : α) (1 : ℂ)) := by
    ext x; simp
  rw [himg, finrank_span_eq_card hli, Fintype.card_coe]

/- Hilbert-Schmidt Lipschitz & Araki-Yamagami inequality -/

lemma hs_lipschitz_r {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {g : ℝ → ℝ} {L : ℝ} (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    ∑ i, ∑ j, ‖(((hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun k => (g (hA.eigenvalues k) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix α α ℂ)) -
      ((hB.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun k => (g (hB.eigenvalues k) : ℂ)) *
      star (hB.eigenvectorUnitary : Matrix α α ℂ))) i j‖ ^ 2 ≤
      L ^ 2 * ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 := by
  let UA := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let UB := (hB.eigenvectorUnitary : Matrix α α ℂ)
  let Q := star UA * UB
  have hUA1 : star UA * UA = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hUB1 : star UB * UB = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hss_gen : ∀ (f : ℝ → ℝ),
      ∑ i, ∑ j, ‖((UA * Matrix.diagonal (fun k => (f (hA.eigenvalues k) : ℂ)) * star UA) -
        (UB * Matrix.diagonal (fun k => (f (hB.eigenvalues k) : ℂ)) * star UB)) i j‖ ^ 2 =
        ∑ i, ∑ j, ‖Q i j‖ ^ 2 * (f (hA.eigenvalues i) - f (hB.eigenvalues j)) ^ 2 := fun f => by
    have hconj : star UA * ((UA * Matrix.diagonal (fun k => (f (hA.eigenvalues k) : ℂ)) * star UA) -
        (UB * Matrix.diagonal (fun k => (f (hB.eigenvalues k) : ℂ)) * star UB)) * UB =
        Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q -
          Q * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) := by
      rw [mul_sub, sub_mul]
      congr 1
      · simp only [Q, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star UA) UA, hUA1, Matrix.one_mul]
      · simp only [Q, Matrix.mul_assoc, hUB1, Matrix.mul_one]
    rw [← ss_unitary_mul_r (Unitary.star_mem hA.eigenvectorUnitary.2),
      ← ss_mul_unitary_r hB.eigenvectorUnitary.2, hconj]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hfac : (f (hA.eigenvalues i) : ℂ) * Q i j - Q i j * (f (hB.eigenvalues j) : ℂ) =
        Q i j * ((f (hA.eigenvalues i) - f (hB.eigenvalues j) : ℝ) : ℂ) := by push_cast; ring
    rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hss_gen g]
  have hid : ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 =
      ∑ i, ∑ j, ‖Q i j‖ ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 := by
    have := hss_gen (fun t => t)
    rwa [specFn_id A hA, specFn_id B hB] at this
  rw [hid, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := hg (hA.eigenvalues i) (hB.eigenvalues j)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  calc ‖Q i j‖ ^ 2 * (g (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2
      ≤ ‖Q i j‖ ^ 2 * (L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = L ^ 2 * (‖Q i j‖ ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2) := by ring

lemma araki_yamagami_r {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X Y : Matrix β α ℂ) :
    let hX := (posSemidef_conjTranspose_mul_self_r X).isHermitian
    let hY := (posSemidef_conjTranspose_mul_self_r Y).isHermitian
    ∑ i, ∑ j, ‖(((hX.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun k => (Real.sqrt (hX.eigenvalues k) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix α α ℂ)) -
      ((hY.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun k => (Real.sqrt (hY.eigenvalues k) : ℂ)) *
      star (hY.eigenvectorUnitary : Matrix α α ℂ))) i j‖ ^ 2 ≤
      2 * ∑ i, ∑ j, ‖(X - Y) i j‖ ^ 2 := by
  intro hX hY
  have hdil_herm : ∀ Z : Matrix β α ℂ, (Matrix.fromBlocks (0 : Matrix α α ℂ) Zᴴ Z (0 : Matrix β β ℂ)).IsHermitian := by
    intro Z; change (Matrix.fromBlocks 0 Zᴴ Z 0)ᴴ = Matrix.fromBlocks 0 Zᴴ Z 0
    ext i j; cases i <;> cases j <;> simp [Matrix.conjTranspose_apply]
  have hdil_abs : ∀ Z : Matrix β α ℂ,
      let A := Matrix.fromBlocks (0 : Matrix α α ℂ) Zᴴ Z (0 : Matrix β β ℂ)
      let hA := hdil_herm Z
      let hZ := (posSemidef_conjTranspose_mul_self_r Z).isHermitian
      ((hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) *
        Matrix.diagonal (fun k => ((|hA.eigenvalues k| : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ)).toBlocks₁₁ =
      (hZ.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun k => (Real.sqrt (hZ.eigenvalues k) : ℂ)) *
        star (hZ.eigenvectorUnitary : Matrix α α ℂ) := by
    intro Z A hA hZ
    have hA2 : A * A = Matrix.fromBlocks (Zᴴ * Z) 0 0 (Z * Zᴴ) := by
      simp [A, Matrix.fromBlocks_multiply]
    have hA2_diag : A * A = (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) *
        Matrix.diagonal (fun k => ((hA.eigenvalues k * hA.eigenvalues k : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) := by
      rw [← udiag_mul hA.eigenvectorUnitary.2 hA.eigenvalues hA.eigenvalues, specFn_id]
    have hA2_herm : (A * A).IsHermitian := by
      rw [hA2_diag]; exact udiag_isHermitian _ _
    have hfn_eq : (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) *
        Matrix.diagonal (fun k => ((|hA.eigenvalues k| : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) =
        (hA2_herm.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) *
        Matrix.diagonal (fun k => (Real.sqrt (hA2_herm.eigenvalues k) : ℂ)) *
        star (hA2_herm.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) := by
      rw [specFn_indep_diag hA2_herm hA.eigenvectorUnitary.2 (fun k => hA.eigenvalues k * hA.eigenvalues k) hA2_diag Real.sqrt]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp [← sq, Real.sqrt_sq_eq_abs]
      · simp [hij]
    let ιL : Matrix (α ⊕ β) α ℂ := Matrix.of fun p j => match p with
      | Sum.inl i => if i = j then 1 else 0
      | Sum.inr _ => 0
    have hint : (A * A) * ιL = ιL * (Zᴴ * Z) := by
      rw [hA2]; ext p j; cases p with
      | inl i =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ιL, Matrix.of_apply, mul_zero,
          Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
      | inr i =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ιL, Matrix.of_apply, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
    have hint_g := specFn_intertwine hA2_herm hZ hint Real.sqrt
    rw [← hfn_eq] at hint_g
    let F := (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) *
      Matrix.diagonal (fun k => ((|hA.eigenvalues k| : ℝ) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    let G := (hZ.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun k => (Real.sqrt (hZ.eigenvalues k) : ℂ)) *
      star (hZ.eigenvectorUnitary : Matrix α α ℂ)
    change F * ιL = ιL * G at hint_g
    ext i j
    have hij := congrFun (congrFun hint_g (Sum.inl i)) j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, ιL, Matrix.of_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq'] at hij
    exact hij
  have h1 := hs_lipschitz_r (hdil_herm X) (hdil_herm Y) (g := abs) (L := 1)
    (fun x y => by simpa using abs_abs_sub_abs_le_abs_sub x y)
  have hdiff : Matrix.fromBlocks (0 : Matrix α α ℂ) Xᴴ X (0 : Matrix β β ℂ) -
      Matrix.fromBlocks (0 : Matrix α α ℂ) Yᴴ Y (0 : Matrix β β ℂ) =
      Matrix.fromBlocks (0 : Matrix α α ℂ) (X - Y)ᴴ (X - Y) (0 : Matrix β β ℂ) := by
    ext i j; cases i <;> cases j <;> simp [Matrix.conjTranspose_apply]
  have hss_dil : ∑ i, ∑ j, ‖(Matrix.fromBlocks (0 : Matrix α α ℂ) (X - Y)ᴴ (X - Y) (0 : Matrix β β ℂ)) i j‖ ^ 2 =
      2 * ∑ i, ∑ j, ‖(X - Y) i j‖ ^ 2 := by
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add, add_zero]
    rw [ss_conjTranspose_r]; ring
  rw [one_pow, one_mul, hdiff, hss_dil] at h1
  let DX := ((hdil_herm X).eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) *
    Matrix.diagonal (fun k => ((|(hdil_herm X).eigenvalues k| : ℝ) : ℂ)) *
    star ((hdil_herm X).eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ)
  let DY := ((hdil_herm Y).eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ) *
    Matrix.diagonal (fun k => ((|(hdil_herm Y).eigenvalues k| : ℝ) : ℂ)) *
    star ((hdil_herm Y).eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ)
  have hD11 : (DX - DY).toBlocks₁₁ =
      ((hX.eigenvectorUnitary : Matrix α α ℂ) * Matrix.diagonal (fun k => (Real.sqrt (hX.eigenvalues k) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix α α ℂ)) -
      ((hY.eigenvectorUnitary : Matrix α α ℂ) * Matrix.diagonal (fun k => (Real.sqrt (hY.eigenvalues k) : ℂ)) *
        star (hY.eigenvectorUnitary : Matrix α α ℂ)) := by
    ext i j
    change DX.toBlocks₁₁ i j - DY.toBlocks₁₁ i j = _
    rw [hdil_abs X, hdil_abs Y]; rfl
  have hsub : ∑ i, ∑ j, ‖(DX - DY).toBlocks₁₁ i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖(DX - DY) i j‖ ^ 2 := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have h2 : 0 ≤ ∑ x : α, ∑ y : β, ‖(DX - DY) (Sum.inl x) (Sum.inr y)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : 0 ≤ ∑ x : β, ∑ y : α, ‖(DX - DY) (Sum.inr x) (Sum.inl y)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : 0 ≤ ∑ x : β, ∑ y : β, ‖(DX - DY) (Sum.inr x) (Sum.inr y)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    change ∑ x : α, ∑ y : α, ‖(DX - DY) (Sum.inl x) (Sum.inl y)‖ ^ 2 ≤ _
    linarith
  rw [← hD11]
  exact hsub.trans h1

/- Unitary completion of a corner compression `q * u * q` (square case) -/

lemma proj_unitary_offdiag_eq_r {α : Type*} [Fintype α] [DecidableEq α]
    {q : Matrix α α ℂ} (hq : star q = q ∧ q * q = q)
    {u : Matrix α α ℂ} (hu : u ∈ Matrix.unitaryGroup α ℂ) :
    (∑ i, ∑ j, ‖((1 - q) * u * q) i j‖ ^ 2) = (∑ i, ∑ j, ‖(q * u * (1 - q)) i j‖ ^ 2) ∧
    (∑ i, ∑ j, ‖(u * q - q * u) i j‖ ^ 2) =
      (∑ i, ∑ j, ‖((1 - q) * u * q) i j‖ ^ 2) + (∑ i, ∑ j, ‖(q * u * (1 - q)) i j‖ ^ 2) ∧
    (∑ i, ∑ j, ‖(q * u * q) i j‖ ^ 2) + (∑ i, ∑ j, ‖((1 - q) * u * q) i j‖ ^ 2) =
      ∑ i, ∑ j, ‖q i j‖ ^ 2 := by
  have h1 : (∑ i, ∑ j, ‖(q * u * q) i j‖ ^ 2) + (∑ i, ∑ j, ‖((1 - q) * u * q) i j‖ ^ 2) =
      ∑ i, ∑ j, ‖q i j‖ ^ 2 := by
    have hsplit : u * q = q * u * q + (1 - q) * u * q := by
      rw [sub_mul, one_mul, sub_mul, add_sub_cancel]
    have horth : ((q * u * q)ᴴ * ((1 - q) * u * q)).trace = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, show qᴴ = q from hq.1]
      have h0 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.2, sub_self]
      have hprod : q * (uᴴ * q) * ((1 - q) * u * q) = q * uᴴ * (q * (1 - q)) * u * q := by
        simp only [Matrix.mul_assoc]
      rw [hprod, h0]; simp
    have hss := congrArg (fun M : Matrix α α ℂ => ∑ i, ∑ j, ‖M i j‖ ^ 2) hsplit
    rw [ss_unitary_mul_r hu, ss_add_eq_r, horth, Complex.zero_re, mul_zero, add_zero] at hss
    exact hss.symm
  have h2 : (∑ i, ∑ j, ‖(q * u * q) i j‖ ^ 2) + (∑ i, ∑ j, ‖(q * u * (1 - q)) i j‖ ^ 2) =
      ∑ i, ∑ j, ‖q i j‖ ^ 2 := by
    have hsplit : q * u = q * u * q + q * u * (1 - q) := by
      rw [mul_sub, mul_one, add_sub_cancel]
    have horth : ((q * u * q)ᴴ * (q * u * (1 - q))).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, show qᴴ = q from hq.1, ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    have hss := congrArg (fun M : Matrix α α ℂ => ∑ i, ∑ j, ‖M i j‖ ^ 2) hsplit
    rw [ss_mul_unitary_r hu, ss_add_eq_r, horth, Complex.zero_re, mul_zero, add_zero] at hss
    exact hss.symm
  have h3 : (∑ i, ∑ j, ‖(u * q - q * u) i j‖ ^ 2) =
      (∑ i, ∑ j, ‖((1 - q) * u * q) i j‖ ^ 2) + (∑ i, ∑ j, ‖(q * u * (1 - q)) i j‖ ^ 2) := by
    have hsplit : u * q - q * u = (1 - q) * u * q - q * u * (1 - q) := by
      rw [sub_mul, one_mul, sub_mul, mul_sub, mul_one]; abel
    have horth : (((1 - q) * u * q)ᴴ * (q * u * (1 - q))).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, show qᴴ = q from hq.1,
        show (1 - q)ᴴ = 1 - q from (proj_one_sub_r hq).1, ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    rw [hsplit, ss_sub_eq_r, horth, Complex.zero_re, mul_zero, sub_zero]
  exact ⟨by linarith, h3, h1⟩

lemma unitary_completion_proj_r {α : Type*} [Fintype α] [DecidableEq α]
    {q : Matrix α α ℂ} (hq : star q = q ∧ q * q = q)
    {u : Matrix α α ℂ} (hu : u ∈ Matrix.unitaryGroup α ℂ) :
    ∃ v : Matrix α α ℂ,
      star v * v = q ∧ v * star v = q ∧ v * q = v ∧ q * v = v ∧
      (∑ i, ∑ j, ‖(v - q * u * q) i j‖ ^ 2) ≤ (∑ i, ∑ j, ‖((1 - q) * u * q) i j‖ ^ 2) ∧
      (∑ i, ∑ j, ‖(v - q * u) i j‖ ^ 2) ≤ (∑ i, ∑ j, ‖(u * q - q * u) i j‖ ^ 2) := by
  let M := q * u * q
  have hMP : M * q = M := by dsimp only [M]; rw [Matrix.mul_assoc, hq.2]
  have hQM : q * M = M := by dsimp only [M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq.2]
  have hM_op : ∀ v : α → ℂ, ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ 1 ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
    have h1 := opBound_mul_r (opBound_mul_r (proj_opBound_r hq) (opBound_unitary_r hu)) (proj_opBound_r hq)
    intro v; simpa [M] using h1 v
  let hMM := (posSemidef_conjTranspose_mul_self_r M).isHermitian
  let UM := (hMM.eigenvectorUnitary : Matrix α α ℂ)
  have hUM : UM ∈ Matrix.unitaryGroup α ℂ := hMM.eigenvectorUnitary.2
  have hMM_psd := posSemidef_conjTranspose_mul_self_r M
  have hMM_eig_nn : ∀ i, 0 ≤ hMM.eigenvalues i :=
    hMM.posSemidef_iff_eigenvalues_nonneg.1 hMM_psd
  have hMM_eig_le1 : ∀ i, hMM.eigenvalues i ≤ 1 := by
    have hpsd : ((1 : ℂ) • (1 : Matrix α α ℂ) - Mᴴ * M).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by change ((1 : ℂ) • (1 : Matrix α α ℂ) - Mᴴ * M)ᴴ = _
                 simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul], fun v => ?_⟩
      have hv : ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by simpa using hM_op v
      have hcalc : star v ⬝ᵥ (((1 : ℂ) • (1 : Matrix α α ℂ) - Mᴴ * M).mulVec v) =
          ((∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(M.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
        have hs : star v ⬝ᵥ (Mᴴ.mulVec (M.mulVec v)) = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
          rw [Matrix.dotProduct_mulVec]
          have hvm : star v ᵥ* Mᴴ = star (M.mulVec v) := by
            ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          rw [hvm]
        rw [hs, ← vec_norm_sq_eq_dot_r, ← vec_norm_sq_eq_dot_r]; push_cast; ring
      rw [hcalc]; exact Complex.le_def.2 ⟨sub_nonneg.2 hv, rfl⟩
    exact specFn_eig_upper hMM (by simpa using hpsd)
  let dInv : α → ℝ := fun i => if 0 < hMM.eigenvalues i then (Real.sqrt (hMM.eigenvalues i))⁻¹ else 0
  let W0 := M * (UM * Matrix.diagonal (fun i => (dInv i : ℂ)) * star UM)
  let P0 := W0ᴴ * W0
  let Q0 := W0 * W0ᴴ
  have hP0_eq : P0 = UM * Matrix.diagonal (fun i => ((if 0 < hMM.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star UM := by
    dsimp only [P0, W0]
    rw [Matrix.conjTranspose_mul, (udiag_isHermitian UM dInv).eq, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M]
    calc (UM * diagonal (fun i => (dInv i : ℂ)) * star UM) *
          ((Mᴴ * M) * (UM * diagonal (fun i => (dInv i : ℂ)) * star UM))
        = (UM * diagonal (fun i => (dInv i : ℂ)) * star UM) *
          ((UM * diagonal (fun i => (hMM.eigenvalues i : ℂ)) * star UM) *
            (UM * diagonal (fun i => (dInv i : ℂ)) * star UM)) := by rw [specFn_id (Mᴴ * M) hMM]
      _ = _ := by
          rw [udiag_mul hUM, udiag_mul hUM]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, dInv]
            congr 1; split_ifs with hi
            · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
              have hsq : Real.sqrt (hMM.eigenvalues i) * Real.sqrt (hMM.eigenvalues i) = hMM.eigenvalues i :=
                Real.mul_self_sqrt hi.le
              field_simp [hs.ne']; linarith
            · ring
          · simp [hij]
  have hP0 : star P0 = P0 ∧ P0 * P0 = P0 := by
    rw [hP0_eq]; exact udiag_indicator_proj hUM (fun i => 0 < hMM.eigenvalues i)
  have hW0_P0 : W0 * P0 = W0 := by
    dsimp only [W0]; rw [hP0_eq, Matrix.mul_assoc, udiag_mul hUM]
    congr 3; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, dInv]; congr 1; split_ifs <;> ring
    · simp [hij]
  have hQ0 : star Q0 = Q0 ∧ Q0 * Q0 = Q0 := by
    refine ⟨by change (W0 * W0ᴴ)ᴴ = W0 * W0ᴴ
               rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_⟩
    dsimp only [Q0]
    calc W0 * W0ᴴ * (W0 * W0ᴴ) = W0 * P0 * W0ᴴ := by dsimp only [P0]; simp only [Matrix.mul_assoc]
      _ = W0 * W0ᴴ := by rw [hW0_P0]
  have hP0_le : P0 * q = P0 := by
    have h0 : (Mᴴ * M) * (1 - q) = 0 := by rw [mul_sub, mul_one, Matrix.mul_assoc, hMP, sub_self]
    let dSinv : α → ℝ := fun i => if 0 < hMM.eigenvalues i then (hMM.eigenvalues i)⁻¹ else 0
    have hP0_fac : P0 = (UM * Matrix.diagonal (fun i => (dSinv i : ℂ)) * star UM) * (Mᴴ * M) := by
      rw [hP0_eq]
      calc UM * diagonal (fun i => ((if 0 < hMM.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star UM
          = UM * diagonal (fun i => ((dSinv i * hMM.eigenvalues i : ℝ) : ℂ)) * star UM := by
              congr 2; ext i j; by_cases hij : i = j
              · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, dSinv]; congr 1
                split_ifs with hi
                · exact (inv_mul_cancel₀ hi.ne').symm
                · simp
              · simp [hij]
        _ = (UM * diagonal (fun i => (dSinv i : ℂ)) * star UM) *
            (UM * diagonal (fun i => (hMM.eigenvalues i : ℂ)) * star UM) := (udiag_mul hUM dSinv hMM.eigenvalues).symm
        _ = _ := by rw [specFn_id (Mᴴ * M) hMM]
    have hmul0 : P0 * (1 - q) = 0 := by rw [hP0_fac, Matrix.mul_assoc, h0, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at hmul0; exact hmul0.symm
  have hQ0_le : Q0 * q = Q0 := by
    have hQW0 : q * W0 = W0 := by dsimp only [W0]; rw [← Matrix.mul_assoc, hQM]
    have hW0Q : W0ᴴ * q = W0ᴴ := by
      have := congrArg Matrix.conjTranspose hQW0
      rwa [Matrix.conjTranspose_mul, show qᴴ = q from hq.1] at this
    dsimp only [Q0]; rw [Matrix.mul_assoc, hW0Q]
  let P1 := q - P0
  let Q1 := q - Q0
  have hP1 : star P1 = P1 ∧ P1 * P1 = P1 := proj_sub_isProj_r hP0 hq hP0_le
  have hQ1 : star Q1 = Q1 ∧ Q1 * Q1 = Q1 := proj_sub_isProj_r hQ0 hq hQ0_le
  have hP1h : P1.IsHermitian := hP1.1
  have hQ1h : Q1.IsHermitian := hQ1.1
  let SP1 : Finset α := Finset.univ.filter (fun i => hP1h.eigenvalues i = 1)
  let SQ1 : Finset α := Finset.univ.filter (fun j => hQ1h.eigenvalues j = 1)
  have hcard : SP1.card = SQ1.card := by
    have h1 : (SP1.card : ℝ) = (SQ1.card : ℝ) := by
      rw [proj_re_trace_eq_card_r hP1, proj_re_trace_eq_card_r hQ1]
      dsimp only [P1, Q1, P0, Q0]
      rw [Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Matrix.trace_mul_comm]
    exact_mod_cast h1
  let e1 : SP1 ≃ SQ1 := Fintype.equivOfCardEq (by simp [hcard])
  let UP1 := (hP1h.eigenvectorUnitary : Matrix α α ℂ)
  let UQ1 := (hQ1h.eigenvectorUnitary : Matrix α α ℂ)
  let J1 : Matrix α α ℂ := Matrix.of fun j i =>
    if hi : i ∈ SP1 then if (e1 ⟨i, hi⟩ : α) = j then 1 else 0 else 0
  let W1 : Matrix α α ℂ := UQ1 * J1 * star UP1
  have hJ1_sm : J1ᴴ * J1 = Matrix.diagonal (fun i => (hP1h.eigenvalues i : ℂ)) := by
    ext i1 i2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J1, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h1 : i1 ∈ SP1
    · by_cases h2 : i2 ∈ SP1
      · simp only [dif_pos h1, dif_pos h2]
        have hsum : ∑ x : α, star (if (e1 ⟨i1, h1⟩ : α) = x then (1 : ℂ) else 0) *
            (if (e1 ⟨i2, h2⟩ : α) = x then 1 else 0) = if e1 ⟨i1, h1⟩ = e1 ⟨i2, h2⟩ then 1 else 0 := by
          rw [Finset.sum_eq_single (e1 ⟨i1, h1⟩ : α)]
          · simp only [↓reduceIte, star_one, one_mul]
            by_cases he : e1 ⟨i1, h1⟩ = e1 ⟨i2, h2⟩
            · simp [he]
            · have hne : (e1 ⟨i2, h2⟩ : α) ≠ (e1 ⟨i1, h1⟩ : α) := fun hv => he (Subtype.ext hv.symm)
              simp [he, hne]
          · intro b _ hb; simp [Ne.symm hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsum]
        by_cases he : i1 = i2
        · subst he; simp [(Finset.mem_filter.1 h1).2]
        · have hne : e1 ⟨i1, h1⟩ ≠ e1 ⟨i2, h2⟩ := fun h => he (congrArg Subtype.val (e1.injective h))
          simp [he, hne]
      · simp only [dif_pos h1, dif_neg h2, mul_zero, Finset.sum_const_zero]
        by_cases he : i1 = i2
        · exact (h2 (he ▸ h1)).elim
        · simp [he]
    · simp only [dif_neg h1, star_zero, zero_mul, Finset.sum_const_zero]
      by_cases he : i1 = i2
      · subst he
        rcases proj_eigenvalues_zero_or_one_r hP1 i1 with h0 | h1'
        · simp [h0]
        · exact (h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩)).elim
      · simp [he]
  have hJ1_ms : J1 * J1ᴴ = Matrix.diagonal (fun j => (hQ1h.eigenvalues j : ℂ)) := by
    ext j1 j2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J1, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h1 : j1 ∈ SQ1
    · by_cases h2 : j2 ∈ SQ1
      · let i1 := e1.symm ⟨j1, h1⟩
        have hsum : ∑ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : α) = j1 then (1 : ℂ) else 0 else 0) *
            star (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : α) = j2 then 1 else 0 else 0) =
            if j1 = j2 then 1 else 0 := by
          rw [Finset.sum_eq_single (i1 : α)]
          · have hi1 : (e1 i1 : α) = j1 := by simp [i1]
            simp only [dif_pos i1.2, hi1, ↓reduceIte, one_mul]; split_ifs <;> simp
          · intro b _ hb
            by_cases hbm : b ∈ SP1
            · rw [dif_pos hbm]
              by_cases heq : (e1 ⟨b, hbm⟩ : α) = j1
              · exfalso; apply hb
                have : (⟨b, hbm⟩ : SP1) = i1 := by apply e1.injective; ext; simpa [i1] using heq
                exact congrArg Subtype.val this
              · simp [heq]
            · simp [dif_neg hbm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsum]
        by_cases he : j1 = j2
        · subst he; simp [(Finset.mem_filter.1 h1).2]
        · simp [he]
      · have hzero : ∀ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : α) = j2 then (1 : ℂ) else 0 else 0) = 0 := by
          intro x; split_ifs with hx heq
          · exact (h2 (heq ▸ (e1 ⟨x, hx⟩).2)).elim
          · rfl
          · rfl
        simp_rw [hzero, star_zero, mul_zero, Finset.sum_const_zero]
        by_cases he : j1 = j2
        · exact (h2 (he ▸ h1)).elim
        · simp [he]
    · have hzero : ∀ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : α) = j1 then (1 : ℂ) else 0 else 0) = 0 := by
        intro x; split_ifs with hx heq
        · exact (h1 (heq ▸ (e1 ⟨x, hx⟩).2)).elim
        · rfl
        · rfl
      simp_rw [hzero, zero_mul, Finset.sum_const_zero]
      by_cases he : j1 = j2
      · subst he
        rcases proj_eigenvalues_zero_or_one_r hQ1 j1 with h0 | h1'
        · simp [h0]
        · exact (h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩)).elim
      · simp [he]
  have hW1_P1 : W1ᴴ * W1 = P1 := by
    dsimp only [W1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, show (star UP1)ᴴ = UP1 from star_star UP1,
      show UQ1ᴴ = star UQ1 from rfl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star UQ1) UQ1, Unitary.star_mul_self_of_mem hQ1h.eigenvectorUnitary.2,
      Matrix.one_mul, ← Matrix.mul_assoc J1ᴴ J1, hJ1_sm, ← Matrix.mul_assoc UP1]
    exact specFn_id P1 hP1h
  have hW1_Q1 : W1 * W1ᴴ = Q1 := by
    dsimp only [W1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, show (star UP1)ᴴ = UP1 from star_star UP1,
      show UQ1ᴴ = star UQ1 from rfl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star UP1) UP1, Unitary.star_mul_self_of_mem hP1h.eigenvectorUnitary.2,
      Matrix.one_mul, ← Matrix.mul_assoc J1 J1ᴴ, hJ1_ms, ← Matrix.mul_assoc UQ1]
    exact specFn_id Q1 hQ1h
  have hP0P1 : P0 * P1 = 0 := by dsimp only [P1]; rw [mul_sub, hP0_le, hP0.2, sub_self]
  have hQ0Q1 : Q0 * Q1 = 0 := by dsimp only [Q1]; rw [mul_sub, hQ0_le, hQ0.2, sub_self]
  have hW0_W1_l : W0ᴴ * W1 = 0 := (ss_eq_zero_iff_r _).1 <| by
    rw [← re_trace_conjTranspose_mul_self_r, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have : W1ᴴ * W0 * (W0ᴴ * W1) = W1ᴴ * Q0 * W1 := by dsimp only [Q0]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm (W1ᴴ * Q0) W1, ← Matrix.mul_assoc, hW1_Q1,
      Matrix.trace_mul_comm Q1 Q0, hQ0Q1, Matrix.trace_zero, Complex.zero_re]
  have hW1_W0_l : W1ᴴ * W0 = 0 := by
    have := congrArg Matrix.conjTranspose hW0_W1_l
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have hW0_W1_r : W0 * W1ᴴ = 0 := (ss_eq_zero_iff_r _).1 <| by
    rw [← re_trace_conjTranspose_mul_self_r, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have : W1 * W0ᴴ * (W0 * W1ᴴ) = W1 * P0 * W1ᴴ := by dsimp only [P0]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm (W1 * P0) W1ᴴ, ← Matrix.mul_assoc, hW1_P1,
      Matrix.trace_mul_comm P1 P0, hP0P1, Matrix.trace_zero, Complex.zero_re]
  have hW1_W0_r : W1 * W0ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hW0_W1_r
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  let v := W0 + W1
  have hv_sm : star v * v = q := by
    rw [Matrix.star_eq_conjTranspose]; dsimp only [v]
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hW0_W1_l, hW1_W0_l, hW1_P1]
    change P0 + 0 + (0 + (q - P0)) = q; abel
  have hv_ms : v * star v = q := by
    rw [Matrix.star_eq_conjTranspose]; dsimp only [v]
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hW0_W1_r, hW1_W0_r, hW1_Q1]
    change Q0 + 0 + (0 + (q - Q0)) = q; abel
  have hvq : v * q = v := by
    have h0 : v * (1 - q) = 0 := (ss_eq_zero_iff_r _).1 <| by
      rw [← re_trace_conjTranspose_mul_self_r, Matrix.conjTranspose_mul,
        show (1 - q)ᴴ = 1 - q from (proj_one_sub_r hq).1, Matrix.mul_assoc,
        ← Matrix.mul_assoc vᴴ v, ← Matrix.star_eq_conjTranspose, hv_sm,
        Matrix.trace_mul_comm (1 - q), Matrix.mul_assoc, (proj_one_sub_r hq).2]
      have : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.2, sub_self]
      rw [this, Matrix.trace_zero, Complex.zero_re]
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have hqv : q * v = v := by
    have h0 : (1 - q) * v = 0 := (ss_eq_zero_iff_r _).1 <| by
      rw [← re_trace_conjTranspose_mul_self_r, Matrix.conjTranspose_mul,
        show (1 - q)ᴴ = 1 - q from (proj_one_sub_r hq).1, Matrix.mul_assoc,
        ← Matrix.mul_assoc (1 - q) (1 - q), (proj_one_sub_r hq).2,
        Matrix.trace_mul_comm vᴴ, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, hv_ms]
      have : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [this, Matrix.trace_zero, Complex.zero_re]
    rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm
  have hW0M : W0ᴴ * M = UM * Matrix.diagonal (fun i => (Real.sqrt (hMM.eigenvalues i) : ℂ)) * star UM := by
    dsimp only [W0]
    rw [Matrix.conjTranspose_mul, (udiag_isHermitian UM dInv).eq, Matrix.mul_assoc]
    calc (UM * diagonal (fun i => (dInv i : ℂ)) * star UM) * (Mᴴ * M)
        = (UM * diagonal (fun i => (dInv i : ℂ)) * star UM) *
          (UM * diagonal (fun i => (hMM.eigenvalues i : ℂ)) * star UM) := by rw [specFn_id (Mᴴ * M) hMM]
      _ = _ := by
          rw [udiag_mul hUM]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, dInv]; congr 1
            split_ifs with hi
            · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
              rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt hi.le]
            · have h0 : hMM.eigenvalues i = 0 := le_antisymm (not_lt.1 hi) (hMM_eig_nn i)
              simp [h0]
          · simp [hij]
  have hW1M : W1ᴴ * M = 0 := (ss_eq_zero_iff_r _).1 <| by
    rw [← re_trace_conjTranspose_mul_self_r, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hMP0 : M * P0 = M := by
      have h0 : M * (1 - P0) = 0 := (ss_eq_zero_iff_r _).1 <| by
        rw [← re_trace_conjTranspose_mul_self_r, Matrix.conjTranspose_mul,
          show (1 - P0)ᴴ = 1 - P0 from (proj_one_sub_r hP0).1, Matrix.mul_assoc,
          ← Matrix.mul_assoc Mᴴ M, Matrix.trace_mul_comm (1 - P0), Matrix.mul_assoc,
          (proj_one_sub_r hP0).2]
        have h1P0 : 1 - P0 = UM * Matrix.diagonal (fun i => ((if 0 < hMM.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * star UM := by
          rw [hP0_eq, show (1 : Matrix α α ℂ) = UM * Matrix.diagonal (fun _ : α => ((1 : ℝ) : ℂ)) * star UM from by
              rw [udiag_const hUM]; simp, udiag_sub]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1; split_ifs <;> ring
          · simp [hij]
        have hzero : (Mᴴ * M) * (1 - P0) = 0 := by
          rw [h1P0]
          calc (Mᴴ * M) * (UM * diagonal (fun i => ((if 0 < hMM.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * star UM)
              = (UM * diagonal (fun i => (hMM.eigenvalues i : ℂ)) * star UM) *
                (UM * diagonal (fun i => ((if 0 < hMM.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * star UM) := by
                  rw [specFn_id (Mᴴ * M) hMM]
            _ = UM * diagonal (fun _ : α => ((0 : ℝ) : ℂ)) * star UM := by
                  rw [udiag_mul hUM]; congr 2; ext i j; by_cases hij : i = j
                  · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
                    split_ifs with hi
                    · ring
                    · have h0 : hMM.eigenvalues i = 0 := le_antisymm (not_lt.1 hi) (hMM_eig_nn i)
                      simp [h0]
                  · simp [hij]
            _ = 0 := by rw [udiag_const hUM]; simp
        rw [hzero, Matrix.trace_zero, Complex.zero_re]
      rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
    have hQ0M : Q0 * M = M := by
      dsimp only [Q0]; rw [Matrix.mul_assoc, hW0M]; dsimp only [W0]
      rw [Matrix.mul_assoc, udiag_mul hUM]
      have h3 : UM * Matrix.diagonal (fun i => ((dInv i * Real.sqrt (hMM.eigenvalues i) : ℝ) : ℂ)) * star UM = P0 := by
        rw [hP0_eq]; congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, dInv]; congr 1
          split_ifs with hi
          · exact inv_mul_cancel₀ (Real.sqrt_pos.2 hi).ne'
          · simp
        · simp [hij]
      rw [h3, hMP0]
    have hQ1M : Q1 * M = 0 := by dsimp only [Q1]; rw [sub_mul, hQM, hQ0M, sub_self]
    calc ((Mᴴ * W1 * (W1ᴴ * M)).trace).re
        = ((Mᴴ * (W1 * W1ᴴ) * M).trace).re := by simp only [Matrix.mul_assoc]
      _ = ((Mᴴ * (Q1 * M)).trace).re := by rw [hW1_Q1, Matrix.mul_assoc]
      _ = 0 := by rw [hQ1M, mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hvM : vᴴ * M = UM * Matrix.diagonal (fun i => (Real.sqrt (hMM.eigenvalues i) : ℂ)) * star UM := by
    dsimp only [v]; rw [Matrix.conjTranspose_add, Matrix.add_mul, hW0M, hW1M, add_zero]
  have htr_ge : (∑ i, ∑ j, ‖M i j‖ ^ 2) ≤ ((vᴴ * M).trace).re := by
    have htr_M : (∑ i, ∑ j, ‖M i j‖ ^ 2) = ∑ i, hMM.eigenvalues i := by
      rw [← re_trace_conjTranspose_mul_self_r]
      have h1 := udiag_re_trace hUM hMM.eigenvalues
      rwa [specFn_id (Mᴴ * M) hMM] at h1
    rw [hvM, udiag_re_trace hUM, htr_M]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : Real.sqrt (hMM.eigenvalues i) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hMM_eig_le1 i)
    calc hMM.eigenvalues i = Real.sqrt (hMM.eigenvalues i) * Real.sqrt (hMM.eigenvalues i) :=
          (Real.mul_self_sqrt (hMM_eig_nn i)).symm
      _ ≤ Real.sqrt (hMM.eigenvalues i) * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hssv : (∑ i, ∑ j, ‖v i j‖ ^ 2) = ∑ i, ∑ j, ‖q i j‖ ^ 2 := by
    rw [← re_trace_conjTranspose_mul_self_r, ← Matrix.star_eq_conjTranspose, hv_sm,
      proj_ss_eq_re_trace_r hq]
  obtain ⟨hoff_eq, hcomm_eq, hdiag_eq⟩ := proj_unitary_offdiag_eq_r hq hu
  have hvb : ∑ i, ∑ j, ‖(v - M) i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖((1 - q) * u * q) i j‖ ^ 2 := by
    rw [ss_sub_eq_r, hssv]; linarith
  have hv_qu : ∑ i, ∑ j, ‖(v - q * u) i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖(u * q - q * u) i j‖ ^ 2 := by
    have hsplit : v - q * u = (v - M) - q * u * (1 - q) := by
      dsimp only [M]; rw [mul_sub, mul_one]; abel
    have horth : ((v - M)ᴴ * (q * u * (1 - q))).trace = 0 := by
      have h1 : (v - M) * q = v - M := by rw [sub_mul, hvq, hMP]
      rw [← h1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        show qᴴ = q from hq.1, ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    rw [hsplit, ss_sub_eq_r, horth, Complex.zero_re, mul_zero, sub_zero]; linarith
  exact ⟨v, hv_sm, hv_ms, hvq, hqv, hvb, hv_qu⟩

/- Discrete spectral coarea (single Hermitian matrix) -/

lemma spectral_coarea_single_r {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [Nonempty ι] [Nonempty α]
    {u : ι → Matrix α α ℂ} (hu : ∀ a, u a ∈ Matrix.unitaryGroup α ℂ)
    {x : Matrix α α ℂ} (hx : x.IsHermitian) {a b : ℝ} (hab : a < b) :
    let E := fun (y : Matrix α α ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ r : ι, ∑ i, ∑ j, ‖(u r * y - y * u r) i j‖ ^ 2
    ∃ s ∈ Set.Ioo a b, (∀ i, hx.eigenvalues i ≠ s) ∧
      E ((hx.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => ((if s ≤ hx.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) *
        star (hx.eigenvectorUnitary : Matrix α α ℂ)) ≤
        Real.sqrt (E x) / (2 * (b - a)) := by
  classical
  intro E
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let S : Finset ℝ := Finset.univ.image hx.eigenvalues
  let T : Finset ℝ := insert a (insert b (S.filter (fun z => a < z ∧ z < b)))
  let L : List ℝ := T.sort (· ≤ ·)
  have haT : a ∈ T := Finset.mem_insert_self a _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_sorted_lt : L.Pairwise (· < ·) :=
    (hL_sorted_le.and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ z, z ∈ L ↔ z ∈ T := fun z => Finset.mem_sort (· ≤ ·)
  have hT_bounds : ∀ z ∈ T, a ≤ z ∧ z ≤ b := by
    intro z hz; simp only [T, Finset.mem_insert, Finset.mem_filter] at hz
    rcases hz with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have hL_len : 2 ≤ L.length := by
    have hcard : 2 ≤ T.card := by
      have hsub : ({a, b} : Finset ℝ) ⊆ T := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact haT; exact hbT
      have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hab)
      exact h2 ▸ Finset.card_le_card hsub
    simpa [L, Finset.length_sort] using hcard
  let m := L.length - 1
  have hm : 0 < m := by omega
  have hm1 : m + 1 = L.length := by omega
  let t : Fin (m + 1) → ℝ := fun r => L[r.1]'(by omega)
  have ht_strict : StrictMono t := fun r1 r2 h =>
    List.pairwise_iff_getElem.1 hL_sorted_lt r1.1 r2.1 (by omega) (by omega) h
  have ht0 : t ⟨0, by omega⟩ = a := by
    have hge : a ≤ t ⟨0, by omega⟩ := (hT_bounds _ ((hL_mem _).1 (List.getElem_mem _))).1
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem a).2 haT)
    have hle : t ⟨0, by omega⟩ ≤ a :=
      (ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨idx, by omega⟩ from Nat.zero_le _)).trans (le_of_eq hidx_eq)
    exact le_antisymm hle hge
  have htm : t ⟨m, by omega⟩ = b := by
    have hle : t ⟨m, by omega⟩ ≤ b := (hT_bounds _ ((hL_mem _).1 (List.getElem_mem _))).2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem b).2 hbT)
    have hge : b ≤ t ⟨m, by omega⟩ :=
      (le_of_eq hidx_eq.symm).trans (ht_strict.monotone (show (⟨idx, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ by change idx ≤ m; omega))
    exact le_antisymm hle hge
  have ht_no_between : ∀ (k : Fin m) (z : ℝ), z ∈ T → ¬ (t ⟨k.1, by omega⟩ < z ∧ z < t ⟨k.1 + 1, by omega⟩) := by
    intro k z hz hbt; obtain ⟨h1, h2⟩ := hbt
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem z).2 hz)
    have hk1 : k.1 < idx := by
      by_contra hle; push Not at hle
      have hze : z ≤ t ⟨k.1, by omega⟩ :=
        (le_of_eq hidx_eq.symm).trans (ht_strict.monotone (show (⟨idx, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from hle))
      linarith
    have hk2 : idx < k.1 + 1 := by
      by_contra hle; push Not at hle
      have hze : t ⟨k.1 + 1, by omega⟩ ≤ z :=
        (ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨idx, by omega⟩ from hle)).trans (le_of_eq hidx_eq)
      linarith
    omega
  let s : Fin m → ℝ := fun k => (t ⟨k.1, by omega⟩ + t ⟨k.1 + 1, by omega⟩) / 2
  let w : Fin m → ℝ := fun k => t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩
  have htk_lt : ∀ k : Fin m, t ⟨k.1, by omega⟩ < t ⟨k.1 + 1, by omega⟩ := fun k =>
    ht_strict (by simp [Fin.lt_def])
  have hs_between : ∀ k : Fin m, t ⟨k.1, by omega⟩ < s k ∧ s k < t ⟨k.1 + 1, by omega⟩ := fun k => by
    have h := htk_lt k; dsimp only [s]; constructor <;> linarith
  have hs_props : ∀ k : Fin m, a < s k ∧ s k < b ∧ s k ∉ S := by
    intro k
    have h0 : a ≤ t ⟨k.1, by omega⟩ :=
      (le_of_eq ht0.symm).trans (ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from Nat.zero_le _))
    have hb' : t ⟨k.1 + 1, by omega⟩ ≤ b :=
      (ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ from k.2)).trans (le_of_eq htm)
    have ha_lt : a < s k := lt_of_le_of_lt h0 (hs_between k).1
    have hb_lt : s k < b := lt_of_lt_of_le (hs_between k).2 hb'
    refine ⟨ha_lt, hb_lt, fun hmem => ?_⟩
    exact ht_no_between k (s k) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨hmem, ha_lt, hb_lt⟩))) (hs_between k)
  have hw_pos : ∀ k : Fin m, 0 < w k := fun k => sub_pos.2 (htk_lt k)
  have htelescope : ∀ (c : Fin (m + 1) → ℝ),
      ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) = c ⟨m, by omega⟩ - c ⟨0, by omega⟩ := by
    intro c
    let f : ℕ → ℝ := fun n => if h : n < m + 1 then c ⟨n, h⟩ else 0
    have h1 : ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) =
        ∑ k ∈ Finset.range m, (f (k + 1) - f k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) m]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, dif_pos (show k.1 + 1 < m + 1 by omega), dif_pos (show k.1 < m + 1 by omega)]
    rw [h1, Finset.sum_range_sub f m]; simp [f]
  have hw_sum : ∑ k : Fin m, w k = b - a := by
    rw [show ∑ k : Fin m, w k = ∑ k : Fin m, (t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩) from rfl,
      htelescope t, htm, ht0]
  have hs_le_iff : ∀ z ∈ S, ∀ k : Fin m, s k ≤ z ↔ t ⟨k.1 + 1, by omega⟩ ≤ z := by
    intro z hz k; constructor
    · intro hle; by_contra hlt; push Not at hlt
      have hlt_a : a < z := lt_of_lt_of_le (hs_props k).1 hle
      have hlt_b : z < b := lt_of_lt_of_le hlt
        ((ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ from k.2)).trans (le_of_eq htm))
      exact ht_no_between k z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hz, hlt_a, hlt_b⟩))) ⟨lt_of_lt_of_le (hs_between k).1 hle, hlt⟩
    · intro hle; exact (hs_between k).2.le.trans hle
  have hnot_le_iff : ∀ z ∈ S, ∀ k : Fin m, ¬ (s k ≤ z) ↔ z ≤ t ⟨k.1, by omega⟩ := by
    intro z hz k; rw [not_le]; constructor
    · intro hlt; by_contra hgt; push Not at hgt
      have hlt_a : a < z := lt_of_le_of_lt
        ((le_of_eq ht0.symm).trans (ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from Nat.zero_le _))) hgt
      have hlt_b : z < b := lt_trans hlt (hs_props k).2.1
      exact ht_no_between k z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hz, hlt_a, hlt_b⟩))) ⟨hgt, lt_trans hlt (hs_between k).2⟩
    · intro hle; exact lt_of_le_of_lt hle (hs_between k).1
  have hpair : ∀ x1 ∈ S, ∀ y1 ∈ S,
      ∑ k : Fin m, w k * (if (s k ≤ x1) ≠ (s k ≤ y1) then (1 : ℝ) else 0) ≤ |x1 - y1| := by
    have hpair_le : ∀ x1 ∈ S, ∀ y1 ∈ S, x1 ≤ y1 →
        ∑ k : Fin m, w k * (if (s k ≤ x1) ≠ (s k ≤ y1) then (1 : ℝ) else 0) ≤ y1 - x1 := by
      intro x1 hx1 y1 hy1 hxy
      let c : Fin (m + 1) → ℝ := fun r => max x1 (min y1 (t r))
      have hterm : ∀ k : Fin m,
          w k * (if (s k ≤ x1) ≠ (s k ≤ y1) then (1 : ℝ) else 0) ≤
            c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ := by
        intro k; by_cases hne : (s k ≤ x1) ≠ (s k ≤ y1)
        · rw [if_pos hne, mul_one]
          have h1 : ¬ (s k ≤ x1) := fun hx' => hne (propext ⟨fun _ => hx'.trans hxy, fun _ => hx'⟩)
          have h2 : s k ≤ y1 := by by_contra hy'; exact hne (propext ⟨fun h => (h1 h).elim, fun h => (hy' h).elim⟩)
          have hlo : x1 ≤ t ⟨k.1, by omega⟩ := (hnot_le_iff x1 hx1 k).1 h1
          have hhi : t ⟨k.1 + 1, by omega⟩ ≤ y1 := (hs_le_iff y1 hy1 k).1 h2
          dsimp only [c, w]
          rw [min_eq_right hhi, max_eq_right (hlo.trans (htk_lt k).le),
            min_eq_right ((htk_lt k).le.trans hhi), max_eq_right hlo]
        · rw [if_neg hne, mul_zero]; linarith [max_le_max_left x1 (min_le_min_left y1 (htk_lt k).le)]
      calc ∑ k : Fin m, w k * (if (s k ≤ x1) ≠ (s k ≤ y1) then (1 : ℝ) else 0)
          ≤ ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) := Finset.sum_le_sum fun k _ => hterm k
        _ = c ⟨m, by omega⟩ - c ⟨0, by omega⟩ := htelescope c
        _ ≤ y1 - x1 := by
            have hc1 : c ⟨m, by omega⟩ ≤ y1 := max_le hxy (min_le_left _ _)
            have hc0 : x1 ≤ c ⟨0, by omega⟩ := le_max_left _ _
            linarith
    intro x1 hx1 y1 hy1
    rcases le_total x1 y1 with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]; exact hpair_le x1 hx1 y1 hy1 hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
      have hsym : ∑ k : Fin m, w k * (if (s k ≤ x1) ≠ (s k ≤ y1) then (1 : ℝ) else 0) =
          ∑ k : Fin m, w k * (if (s k ≤ y1) ≠ (s k ≤ x1) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ => by
          congr 1; simp only [ne_eq, eq_iff_iff, iff_comm]
      rw [hsym]; exact hpair_le y1 hy1 x1 hx1 hyx
  let U := (hx.eigenvectorUnitary : Matrix α α ℂ)
  let c : α → α → ℝ := fun i j =>
    (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) * ∑ r : ι, ‖(star U * u r * U) i j‖ ^ 2
  have hc_nn : ∀ i j, 0 ≤ c i j := fun i j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hc_sum : ∑ i, ∑ j, c i j = 1 / 4 := by
    have hrow : ∀ r (i : α), ∑ j, ‖(star U * u r * U) i j‖ ^ 2 = 1 := by
      intro r i
      let W := star U * u r * U
      have hWu : W ∈ Matrix.unitaryGroup α ℂ :=
        Submonoid.mul_mem (Matrix.unitaryGroup α ℂ)
          (Submonoid.mul_mem (Matrix.unitaryGroup α ℂ)
            (Unitary.star_mem hx.eigenvectorUnitary.2) (hu r))
          hx.eigenvectorUnitary.2
      have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem hWu
      have hii := congrArg Complex.re (congrFun (congrFun hWW i) i)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.re_sum,
        Complex.one_re] at hii
      rw [← hii]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ∀ i, ∑ j, c i j = 1 / (4 * (Fintype.card α : ℝ)) := fun i => by
      dsimp only [c]; rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hι.ne', hα.ne']
    simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hα.ne']
  have hE_fn : ∀ f : ℝ → ℝ,
      E (U * Matrix.diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * star U) =
        ∑ i, ∑ j, c i j * (f (hx.eigenvalues i) - f (hx.eigenvalues j)) ^ 2 := fun f => by
    have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hx.eigenvectorUnitary.2
    have hterm : ∀ r : ι, ∑ i, ∑ j, ‖(u r * (U * Matrix.diagonal (fun k => (f (hx.eigenvalues k) : ℂ)) * star U) -
        (U * Matrix.diagonal (fun k => (f (hx.eigenvalues k) : ℂ)) * star U) * u r) i j‖ ^ 2 =
        ∑ i, ∑ j, ‖(star U * u r * U) i j‖ ^ 2 * (f (hx.eigenvalues i) - f (hx.eigenvalues j)) ^ 2 := by
      intro r; let W := star U * u r * U
      have hconj : star U * (u r * (U * Matrix.diagonal (fun k => (f (hx.eigenvalues k) : ℂ)) * star U) -
          (U * Matrix.diagonal (fun k => (f (hx.eigenvalues k) : ℂ)) * star U) * u r) * U =
          W * Matrix.diagonal (fun j => (f (hx.eigenvalues j) : ℂ)) -
            Matrix.diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * W := by
        rw [mul_sub, sub_mul]; congr 1
        · simp only [W, Matrix.mul_assoc, hU1, Matrix.mul_one]
        · simp only [W, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
      rw [← ss_unitary_mul_r (Unitary.star_mem hx.eigenvectorUnitary.2),
        ← ss_mul_unitary_r hx.eigenvectorUnitary.2, hconj]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hfac : W i j * (f (hx.eigenvalues j) : ℂ) - (f (hx.eigenvalues i) : ℂ) * W i j =
          -(W i j * ((f (hx.eigenvalues i) - f (hx.eigenvalues j) : ℝ) : ℂ)) := by push_cast; ring
      rw [hfac, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [E]; simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset α))]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]; rw [← Finset.sum_mul, ← mul_assoc]
  have hEx : E x = ∑ i, ∑ j, c i j * (hx.eigenvalues i - hx.eigenvalues j) ^ 2 := by
    have h := hE_fn (fun t => t); rwa [specFn_id x hx] at h
  have hEs : ∀ k : Fin m,
      E (U * Matrix.diagonal (fun i => ((if s k ≤ hx.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U) =
        ∑ i, ∑ j, c i j * (if (s k ≤ hx.eigenvalues i) ≠ (s k ≤ hx.eigenvalues j) then (1 : ℝ) else 0) := by
    intro k; rw [hE_fn (fun t => if s k ≤ t then 1 else 0)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    by_cases hi : s k ≤ hx.eigenvalues i <;> by_cases hj : s k ≤ hx.eigenvalues j
    · rw [if_pos hi, if_pos hj, if_neg (not_not.2 (propext ⟨fun _ => hj, fun _ => hi⟩))]; norm_num
    · rw [if_pos hi, if_neg hj, if_pos (fun (h : (s k ≤ hx.eigenvalues i) = (s k ≤ hx.eigenvalues j)) => hj (h ▸ hi))]; norm_num
    · rw [if_neg hi, if_pos hj, if_pos (fun (h : (s k ≤ hx.eigenvalues i) = (s k ≤ hx.eigenvalues j)) => hi (h.symm ▸ hj))]; norm_num
    · rw [if_neg hi, if_neg hj, if_neg (not_not.2 (propext ⟨fun h => (hi h).elim, fun h => (hj h).elim⟩))]; norm_num
  have havg : ∑ k : Fin m, w k * E (U * Matrix.diagonal (fun i => ((if s k ≤ hx.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U) ≤
      (1 / 2) * Real.sqrt (E x) := by
    simp_rw [hEs]
    calc ∑ k : Fin m, w k * ∑ i, ∑ j, c i j * (if (s k ≤ hx.eigenvalues i) ≠ (s k ≤ hx.eigenvalues j) then (1 : ℝ) else 0)
        = ∑ i, ∑ j, c i j * ∑ k : Fin m, w k * (if (s k ≤ hx.eigenvalues i) ≠ (s k ≤ hx.eigenvalues j) then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ i, ∑ j, c i j * |hx.eigenvalues i - hx.eigenvalues j| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hpair _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (hc_nn i j)
      _ ≤ Real.sqrt (∑ i, ∑ j, c i j) * Real.sqrt (E x) := by
          rw [hEx]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × α))
            (fun p => Real.sqrt (c p.1 p.2))
            (fun p => Real.sqrt (c p.1 p.2) * |hx.eigenvalues p.1 - hx.eigenvalues p.2|)
          have hlhs : (∑ p : α × α, Real.sqrt (c p.1 p.2) * (Real.sqrt (c p.1 p.2) * |hx.eigenvalues p.1 - hx.eigenvalues p.2|)) =
              ∑ i, ∑ j, c i j * |hx.eigenvalues i - hx.eigenvalues j| := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [← mul_assoc, Real.mul_self_sqrt (hc_nn i j)]
          have hr1 : (∑ p : α × α, Real.sqrt (c p.1 p.2) ^ 2) = ∑ i, ∑ j, c i j := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hc_nn i j)
          have hr2 : (∑ p : α × α, (Real.sqrt (c p.1 p.2) * |hx.eigenvalues p.1 - hx.eigenvalues p.2|) ^ 2) =
              ∑ i, ∑ j, c i j * (hx.eigenvalues i - hx.eigenvalues j) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [mul_pow, Real.sq_sqrt (hc_nn i j), sq_abs]
          rw [hlhs, hr1, hr2] at hcs
          have hsq := Real.sqrt_le_sqrt hcs
          rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (hc_nn i j) (abs_nonneg _)),
            Real.sqrt_mul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc_nn i j)] at hsq
          exact hsq
      _ = (1 / 2) * Real.sqrt (E x) := by rw [hc_sum, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num]
  obtain ⟨k0, _, hk0⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin m => E (U * Matrix.diagonal (fun i => ((if s k ≤ hx.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨s k0, ⟨(hs_props k0).1, (hs_props k0).2.1⟩,
    fun i hi => (hs_props k0).2.2 (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hmin_le : (b - a) * E (U * Matrix.diagonal (fun i => ((if s k0 ≤ hx.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U) ≤
      (1 / 2) * Real.sqrt (E x) := by
    calc (b - a) * E _ = ∑ k : Fin m, w k * E _ := by rw [← Finset.sum_mul, hw_sum]
      _ ≤ ∑ k : Fin m, w k * E (U * Matrix.diagonal (fun i => ((if s k ≤ hx.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk0 k (Finset.mem_univ k)) (hw_pos k).le
      _ ≤ _ := havg
  rw [le_div_iff₀ (by linarith)]; linarith


/- ### Section 2: Proof of Theorem 4.3 (`phy:decomposition`) from `H1`, `H2`, `H3`, `H4` -/

lemma energy_sqrt_sum_proj_r {d k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (g : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hg : ∀ r, star (g r) = g r ∧ g r * g r = g r) :
    let S : Matrix (Fin d) (Fin d) ℂ := ∑ r, g r
    have hS : S.IsHermitian := by
      change star S = S; dsimp only [S]; rw [star_sum]
      exact Finset.sum_congr rfl fun r _ => (hg r).1
    let Ssqrt := (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (Real.sqrt (hS.eigenvalues i) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    ∀ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * Ssqrt -
        Ssqrt * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 ≤
      2 * ∑ r : Fin k, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * g r -
        g r * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 := by
  intro S hS Ssqrt a
  let U : Matrix (Fin d) (Fin d) ℂ := (u a : Matrix (Fin d) (Fin d) ℂ)
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := (u a).2
  have hchoice : ∀ r : Fin k, ∃ v : Matrix (Fin d) (Fin d) ℂ,
      star v * v = g r ∧
      (∑ i, ∑ j, ‖(v - g r * U) i j‖ ^ 2) ≤ ∑ i, ∑ j, ‖(U * g r - g r * U) i j‖ ^ 2 := fun r => by
    obtain ⟨v, hsm, _, _, _, _, hbd⟩ := unitary_completion_proj_r (hg r) hU
    exact ⟨v, hsm, hbd⟩
  choose v hv_sm hv_bd using hchoice
  let X : Matrix (Fin k × Fin d) (Fin d) ℂ := Matrix.of fun p j => v p.1 p.2 j
  let Y : Matrix (Fin k × Fin d) (Fin d) ℂ := Matrix.of fun p j => (g p.1 * U) p.2 j
  have hXX : Xᴴ * X = S := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X, Matrix.of_apply,
      Fintype.sum_prod_type, S, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr := congrFun (congrFun (hv_sm r) i) j
    simpa [Matrix.mul_apply, Matrix.star_apply] using hr
  have hYY : Yᴴ * Y = star U * S * U := by
    ext i j
    have h1 : Yᴴ * Y = ∑ r : Fin k, star U * g r * U := by
      ext i1 j1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Y, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : (g r * U)ᴴ * (g r * U) = star U * g r * U := by
        rw [Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
          (hg r).1, Matrix.mul_assoc, ← Matrix.mul_assoc (g r) (g r), (hg r).2, Matrix.mul_assoc]
      have hrij := congrFun (congrFun hr i1) j1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using hrij
    rw [h1]
    simp only [S, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  have hX_abs : let hX := (posSemidef_conjTranspose_mul_self_r X).isHermitian
      (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (Real.sqrt (hX.eigenvalues i) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = Ssqrt := by
    intro hX
    have hdiag : Xᴴ * X = (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (hS.eigenvalues i : ℂ)) *
        star (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hXX, specFn_id S hS]
    exact specFn_indep_diag hX hS.eigenvectorUnitary.2 hS.eigenvalues hdiag Real.sqrt
  have hY_abs : let hY := (posSemidef_conjTranspose_mul_self_r Y).isHermitian
      (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (Real.sqrt (hY.eigenvalues i) : ℂ)) *
        star (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = star U * Ssqrt * U := by
    intro hY
    let W := star U * (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Submonoid.mul_mem (Matrix.unitaryGroup (Fin d) ℂ) (Unitary.star_mem hU) hS.eigenvectorUnitary.2
    have hdiag : Yᴴ * Y = W * Matrix.diagonal (fun i => (hS.eigenvalues i : ℂ)) * star W := by
      rw [hYY]; dsimp only [W]; rw [star_mul, star_star]
      have hSid := (specFn_id S hS).symm
      conv_lhs => arg 1; arg 2; rw [hSid]
      simp only [Matrix.mul_assoc]
    rw [specFn_indep_diag hY hW hS.eigenvalues hdiag Real.sqrt]
    dsimp only [W, Ssqrt]; rw [star_mul, star_star]; simp only [Matrix.mul_assoc]
  have hay := araki_yamagami_r X Y
  dsimp only at hay hX_abs hY_abs
  rw [hX_abs, hY_abs] at hay
  have hcomm : ∑ i, ∑ j, ‖(U * Ssqrt - Ssqrt * U) i j‖ ^ 2 =
      ∑ i, ∑ j, ‖(Ssqrt - star U * Ssqrt * U) i j‖ ^ 2 := by
    rw [← ss_unitary_mul_r (Unitary.star_mem hU)]
    have hm : star U * (U * Ssqrt - Ssqrt * U) = Ssqrt - star U * Ssqrt * U := by
      rw [mul_sub, ← Matrix.mul_assoc (star U) U Ssqrt, Unitary.star_mul_self_of_mem hU,
        one_mul, ← Matrix.mul_assoc (star U) Ssqrt U]
    rw [hm]
  have hXY : ∑ p : Fin k × Fin d, ∑ j : Fin d, ‖(X - Y) p j‖ ^ 2 =
      ∑ r : Fin k, ∑ i, ∑ j, ‖(v r - g r * U) i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => rfl
  rw [hcomm]; rw [hXY] at hay
  exact hay.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ => hv_bd r) (by norm_num))

lemma step1_polar_transfer {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ) {κ0 : ℝ} (hκ0 : 0 < κ0) (hκ1 : κ0 ≤ 1)
    {r S : Matrix (Fin d) (Fin d) ℂ} (hr : star r = r ∧ r * r = r)
    (hS : S.IsHermitian) (hS_ge : (S - (1 - r)).PosSemidef) :
    let US := (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let b := US * Matrix.diagonal (fun i => ((if hS.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US
    let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2
    (star b = b ∧ b * b = b) ∧
    ∃ w : Matrix (Fin d) (Fin d) ℂ,
      star w * w = b ∧
      (star (w * star w) = w * star w ∧ (w * star w) * (w * star w) = w * star w) ∧
      (w * star w) * r = w * star w ∧
      w * b = w ∧
      ∀ p : Matrix (Fin d) (Fin d) ℂ, (star p = p ∧ p * p = p) → p * b = p →
        let p' := w * p * star w
        (star p' = p' ∧ p' * p' = p') ∧
        p' * (w * star w) = p' ∧
        (p'.trace).re = (p.trace).re ∧
        (∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2) ≤ (κ0 / 256) * (p.trace).re ∧
        E p' ≤ 2 * E p + (κ0 / 128) * ((p.trace).re / (d : ℝ)) := by
  intro US b E
  have _ := hκ0
  have hUS : US ∈ Matrix.unitaryGroup (Fin d) ℂ := hS.eigenvectorUnitary.2
  have hb : star b = b ∧ b * b = b := udiag_indicator_proj hUS (fun i => hS.eigenvalues i ≤ κ0 / 512)
  let B := b * r * b
  have hB : B.IsHermitian := by
    change star (b * r * b) = b * r * b
    rw [star_mul (b * r) b, hb.1, star_mul b r, hr.1, hb.1, Matrix.mul_assoc b r b]
  have hB_psd : B.PosSemidef := by
    have h1 := (proj_posSemidef_r hr).conjTranspose_mul_mul_same b
    simpa [B, show bᴴ = b from hb.1] using h1
  have hB_low : (B - ((1 - κ0 / 512 : ℝ) : ℂ) • b).PosSemidef := by
    have h1 : (b * S * b - b * (1 - r) * b).PosSemidef := by
      have h := hS_ge.conjTranspose_mul_mul_same b
      rw [show bᴴ = b from hb.1, Matrix.mul_sub, Matrix.sub_mul] at h; exact h
    have h2 : (((κ0 / 512 : ℝ) : ℂ) • b - b * S * b).PosSemidef := by
      have hbSb : b * S * b = US * Matrix.diagonal (fun i =>
          ((if hS.eigenvalues i ≤ κ0 / 512 then hS.eigenvalues i else 0 : ℝ) : ℂ)) * star US := by
        dsimp only [b]
        calc (US * diagonal (fun i => ((if hS.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US) * S *
              (US * diagonal (fun i => ((if hS.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US)
            = (US * diagonal (fun i => ((if hS.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US) *
              (US * diagonal (fun i => (hS.eigenvalues i : ℂ)) * star US) *
              (US * diagonal (fun i => ((if hS.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US) := by
                rw [specFn_id S hS]
          _ = _ := by
                rw [udiag_mul hUS, udiag_mul hUS]
                congr 2; ext i j; by_cases hij : i = j
                · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1; split_ifs <;> ring
                · simp [hij]
      rw [hbSb, udiag_smul, udiag_sub]
      refine udiag_posSemidef US _ fun i => ?_
      split_ifs with hi
      · linarith
      · norm_num
    have hsum := h2.add h1
    have heq : (((κ0 / 512 : ℝ) : ℂ) • b - b * S * b) + (b * S * b - b * (1 - r) * b) =
        B - ((1 - κ0 / 512 : ℝ) : ℂ) • b := by
      have hbr : b * (1 - r) * b = b - B := by
        dsimp only [B]; rw [mul_sub, mul_one, sub_mul, hb.2]
      rw [hbr]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rwa [heq] at hsum
  let UB := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUB : UB ∈ Matrix.unitaryGroup (Fin d) ℂ := hB.eigenvectorUnitary.2
  let q := UB * Matrix.diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star UB
  have hq : star q = q ∧ q * q = q := udiag_indicator_proj hUB (fun i => 1 / 2 ≤ hB.eigenvalues i)
  have hb_eq_q : b = q := by
    have h1bB : (1 - b) * B = 0 := by
      have h1bb : (1 - b) * b = 0 := by rw [sub_mul, one_mul, hb.2, sub_self]
      calc (1 - b) * B = ((1 - b) * b) * r * b := by dsimp only [B]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1bb, zero_mul, zero_mul]
    have hq_fac : q = B * (UB * Matrix.diagonal (fun i =>
        ((if 1 / 2 ≤ hB.eigenvalues i then (hB.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) * star UB) := by
      dsimp only [q]
      calc UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * star UB
          = UB * diagonal (fun i => ((hB.eigenvalues i * (if 1 / 2 ≤ hB.eigenvalues i then (hB.eigenvalues i)⁻¹ else 0) : ℝ) : ℂ)) * star UB := by
              congr 2; ext i j; by_cases hij : i = j
              · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
                split_ifs with hi
                · exact (mul_inv_cancel₀ (by linarith)).symm
                · ring
              · simp [hij]
        _ = (UB * diagonal (fun i => (hB.eigenvalues i : ℂ)) * star UB) *
            (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (hB.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) * star UB) :=
              (udiag_mul hUB _ _).symm
        _ = _ := by rw [specFn_id B hB]
    have h1bq : (1 - b) * q = 0 := by rw [hq_fac, ← Matrix.mul_assoc, h1bB, zero_mul]
    have hbq : b * q = q := by rw [sub_mul, one_mul, sub_eq_zero] at h1bq; exact h1bq.symm
    have hqb : q * b = q := by have := congrArg star hbq; rwa [star_mul, hb.1, hq.1] at this
    have hbmq : star (b - q) = b - q ∧ (b - q) * (b - q) = b - q := proj_sub_isProj_r hq hb hqb
    have hlow_tr : (1 - κ0 / 512) * ((b - q).trace).re ≤ (((b - q) * B).trace).re := by
      have h1 := posSemidef_trace_mul_nonneg_r (proj_posSemidef_r hbmq) hB_low
      rw [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul] at h1
      have hbb : (b - q) * b = b - q := by rw [sub_mul, hb.2, hqb]
      rw [hbb] at h1; linarith
    have hhi_tr : (((b - q) * B).trace).re ≤ (1 / 2) * ((b - q).trace).re := by
      have h1q : (1 - q) * (b - q) = b - q := by
        rw [sub_mul, one_mul, mul_sub, hqb, hq.2, sub_self, sub_zero]
      have hB1q : B * (1 - q) = UB * Matrix.diagonal (fun i =>
          ((if 1 / 2 ≤ hB.eigenvalues i then (0 : ℝ) else hB.eigenvalues i : ℝ) : ℂ)) * star UB := by
        have h1q_eq : 1 - q = UB * Matrix.diagonal (fun i =>
            ((if 1 / 2 ≤ hB.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * star UB := by
          dsimp only [q]
          rw [show (1 : Matrix (Fin d) (Fin d) ℂ) = UB * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * star UB from by
            rw [udiag_const hUB]; simp, udiag_sub]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1; split_ifs <;> ring
          · simp [hij]
        rw [h1q_eq]
        calc B * (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * star UB)
            = (UB * diagonal (fun i => (hB.eigenvalues i : ℂ)) * star UB) *
              (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * star UB) := by
                rw [specFn_id B hB]
          _ = _ := by
                rw [udiag_mul hUB]; congr 2; ext i j; by_cases hij : i = j
                · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1; split_ifs <;> ring
                · simp [hij]
      have hpsd_hi : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - B * (1 - q)).PosSemidef := by
        rw [← udiag_const hUB (1 / 2), hB1q, udiag_sub]
        refine udiag_posSemidef UB _ fun i => ?_
        split_ifs with hi
        · norm_num
        · linarith [not_le.1 hi]
      have h2 := posSemidef_trace_mul_le_r (proj_posSemidef_r hbmq) hpsd_hi
      have htr1 : ((b - q) * (B * (1 - q))).trace = ((b - q) * B).trace := by
        calc ((b - q) * (B * (1 - q))).trace = (((b - q) * B) * (1 - q)).trace := by
              rw [← Matrix.mul_assoc (b - q) B (1 - q)]
          _ = ((1 - q) * ((b - q) * B)).trace := Matrix.trace_mul_comm _ _
          _ = (((1 - q) * (b - q)) * B).trace := by rw [← Matrix.mul_assoc (1 - q) (b - q) B]
          _ = ((b - q) * B).trace := by rw [h1q]
      rw [htr1, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h2
      exact h2
    have htr_nn : 0 ≤ ((b - q).trace).re := posSemidef_re_trace_nonneg_r (proj_posSemidef_r hbmq)
    have htr0 : ((b - q).trace).re = 0 := by nlinarith
    have hss0 : ∑ i, ∑ j, ‖(b - q) i j‖ ^ 2 = 0 := by rw [proj_ss_eq_re_trace_r hbmq, htr0]
    exact sub_eq_zero.1 ((ss_eq_zero_iff_r _).1 hss0)
  have hB_eig_gap : ∀ i, 1 / 2 ≤ hB.eigenvalues i → 1 - κ0 / 512 ≤ hB.eigenvalues i := by
    intro i hi
    have hdiag_psd : (Matrix.diagonal (fun j =>
        ((hB.eigenvalues j - (1 - κ0 / 512) * (if 1 / 2 ≤ hB.eigenvalues j then (1 : ℝ) else 0) : ℝ) : ℂ))).PosSemidef := by
      have h1 := hB_low.conjTranspose_mul_mul_same UB
      have heq : UBᴴ * (B - ((1 - κ0 / 512 : ℝ) : ℂ) • b) * UB =
          Matrix.diagonal (fun j =>
            ((hB.eigenvalues j - (1 - κ0 / 512) * (if 1 / 2 ≤ hB.eigenvalues j then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
        rw [hb_eq_q]
        have hsub : B - ((1 - κ0 / 512 : ℝ) : ℂ) • q = UB * Matrix.diagonal (fun j =>
            ((hB.eigenvalues j - (1 - κ0 / 512) * (if 1 / 2 ≤ hB.eigenvalues j then (1 : ℝ) else 0) : ℝ) : ℂ)) * star UB := by
          dsimp only [q]
          rw [udiag_smul, ← udiag_sub UB hB.eigenvalues _, specFn_id B hB]
        rw [hsub, ← Matrix.star_eq_conjTranspose]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star UB) UB, Unitary.star_mul_self_of_mem hUB, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at h1
    have hre := (Complex.le_def.1 ((Matrix.posSemidef_diagonal_iff.1 hdiag_psd) i)).1
    simp only [Complex.ofReal_re, Complex.zero_re, if_pos hi, mul_one] at hre
    linarith
  let Binv := UB * Matrix.diagonal (fun i =>
    ((if 1 / 2 ≤ hB.eigenvalues i then (Real.sqrt (hB.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) * star UB
  let Bsqrt := UB * Matrix.diagonal (fun i => (Real.sqrt (hB.eigenvalues i) : ℂ)) * star UB
  have hBinv_sa : star Binv = Binv := udiag_isHermitian UB _
  have hBsqrt_sa : star Bsqrt = Bsqrt := udiag_isHermitian UB _
  let w := r * b * Binv
  have hBinv_b : b * Binv = Binv := by
    rw [hb_eq_q]; dsimp only [q, Binv]; rw [udiag_mul hUB]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1; split_ifs <;> ring
    · simp [hij]
  have hBinv_br : Binv * b = Binv := by
    have := congrArg star hBinv_b
    rwa [star_mul, hb.1, hBinv_sa] at this
  have hw_sm : star w * w = b := by
    have hw_star : star w = Binv * b * r := by
      change star (r * b * Binv) = Binv * b * r
      rw [star_mul (r * b) Binv, hBinv_sa, star_mul r b, hb.1, hr.1, Matrix.mul_assoc Binv b r]
    have hmid : star w * w = Binv * B * Binv := by
      rw [hw_star]
      calc Binv * b * r * (r * b * Binv) = Binv * (b * (r * r) * b) * Binv := by simp only [Matrix.mul_assoc]
        _ = Binv * (b * r * b) * Binv := by rw [hr.2]
    rw [hmid, hb_eq_q]
    dsimp only [Binv, q]
    calc (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (Real.sqrt (hB.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) * star UB) *
          B * (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (Real.sqrt (hB.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) * star UB)
        = (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (Real.sqrt (hB.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) * star UB) *
          (UB * diagonal (fun i => (hB.eigenvalues i : ℂ)) * star UB) *
          (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (Real.sqrt (hB.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) * star UB) := by
            rw [specFn_id B hB]
      _ = _ := by
            rw [udiag_mul hUB, udiag_mul hUB]
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
              split_ifs with hi
              · have hpos : 0 < hB.eigenvalues i := by linarith
                have hs : 0 < Real.sqrt (hB.eigenvalues i) := Real.sqrt_pos.2 hpos
                have hsq : Real.sqrt (hB.eigenvalues i) * Real.sqrt (hB.eigenvalues i) = hB.eigenvalues i :=
                  Real.mul_self_sqrt hpos.le
                field_simp [hs.ne']; linarith
              · ring
            · simp [hij]
  have hwb : w * b = w := by change r * b * Binv * b = r * b * Binv; rw [Matrix.mul_assoc, hBinv_br]
  have hww_proj : star (w * star w) = w * star w ∧ (w * star w) * (w * star w) = w * star w := by
    refine ⟨by rw [star_mul, star_star], ?_⟩
    calc w * star w * (w * star w) = w * (star w * w) * star w := by simp only [Matrix.mul_assoc]
      _ = w * b * star w := by rw [hw_sm]
      _ = w * star w := by rw [hwb]
  have hrw : r * w = w := by
    calc r * w = (r * r) * b * Binv := by dsimp only [w]; simp only [Matrix.mul_assoc]
      _ = w := by rw [hr.2]
  have hww_r : (w * star w) * r = w * star w := by
    have h1 : star w * r = star w := by have := congrArg star hrw; rwa [star_mul, hr.1] at this
    rw [Matrix.mul_assoc, h1]
  have hbw : b * w = Bsqrt := by
    have h1 : b * w = B * Binv := by dsimp only [w, B]; simp only [Matrix.mul_assoc]
    rw [h1]; dsimp only [Binv, Bsqrt]
    calc B * (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (Real.sqrt (hB.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) * star UB)
        = (UB * diagonal (fun i => (hB.eigenvalues i : ℂ)) * star UB) *
          (UB * diagonal (fun i => ((if 1 / 2 ≤ hB.eigenvalues i then (Real.sqrt (hB.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) * star UB) := by
            rw [specFn_id B hB]
      _ = _ := by
            rw [udiag_mul hUB]; congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
              split_ifs with hi
              · have hpos : 0 < hB.eigenvalues i := by linarith
                have hs : 0 < Real.sqrt (hB.eigenvalues i) := Real.sqrt_pos.2 hpos
                rw [← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt hpos.le]
              · have h0 : hB.eigenvalues i = 0 := by
                  have hBq : B * q = B := by
                    rw [← hb_eq_q]; dsimp only [B]; rw [Matrix.mul_assoc, hb.2]
                  have hBq' : UB * Matrix.diagonal (fun k => ((hB.eigenvalues k *
                      (if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0) : ℝ) : ℂ)) * star UB = B := by
                    calc UB * Matrix.diagonal (fun k => ((hB.eigenvalues k *
                          (if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0) : ℝ) : ℂ)) * star UB
                        = (UB * Matrix.diagonal (fun k => (hB.eigenvalues k : ℂ)) * star UB) * q :=
                          (udiag_mul hUB _ _).symm
                      _ = B * q := by rw [specFn_id B hB]
                      _ = B := hBq
                  have hss0 : ∑ r, ∑ c, ‖(UB * Matrix.diagonal (fun k => (hB.eigenvalues k : ℂ)) * star UB -
                      UB * Matrix.diagonal (fun k => ((hB.eigenvalues k *
                      (if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0) : ℝ) : ℂ)) * star UB) r c‖ ^ 2 = 0 := by
                    rw [specFn_id B hB, hBq', sub_self]; simp
                  rw [udiag_sub, udiag_ss hUB] at hss0
                  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hss0 i (Finset.mem_univ _)
                  have hzero := sq_eq_zero_iff.1 hterm
                  rw [if_neg hi, mul_zero, sub_zero] at hzero; exact hzero
                simp [h0]
            · simp [hij]
  have hBsqrt_low : (Bsqrt - (Real.sqrt (1 - κ0 / 512) : ℂ) • b).PosSemidef := by
    rw [hb_eq_q]; dsimp only [Bsqrt, q]
    rw [udiag_smul, udiag_sub]
    refine udiag_posSemidef UB _ fun i => ?_
    split_ifs with hi
    · rw [mul_one]; exact sub_nonneg.2 (Real.sqrt_le_sqrt (hB_eig_gap i hi))
    · rw [mul_zero, sub_zero]; exact Real.sqrt_nonneg _
  refine ⟨hb, w, hw_sm, hww_proj, hww_r, hwb, fun p hp hpb => ?_⟩
  have hbp : b * p = p := proj_le_symm_r hp hb hpb
  let p' := w * p * star w
  have hp' : star p' = p' ∧ p' * p' = p' := by
    refine ⟨by change star (w * p * star w) = w * p * star w
               rw [star_mul (w * p) (star w), star_star w, star_mul w p, hp.1, Matrix.mul_assoc w p (star w)], ?_⟩
    dsimp only [p']
    calc w * p * star w * (w * p * star w) = w * p * (star w * w) * p * star w := by
          rw [Matrix.mul_assoc (w * p) (star w) (w * p * star w),
            ← Matrix.mul_assoc (star w) (w * p) (star w),
            ← Matrix.mul_assoc (star w) w p,
            ← Matrix.mul_assoc (w * p) (star w * w * p) (star w),
            ← Matrix.mul_assoc (w * p) (star w * w) p]
      _ = w * (p * b) * p * star w := by rw [hw_sm, Matrix.mul_assoc w p b]
      _ = w * (p * p) * star w := by rw [hpb, Matrix.mul_assoc w p p]
      _ = w * p * star w := by rw [hp.2]
  have hp'_le : p' * (w * star w) = p' := by
    dsimp only [p']
    calc w * p * star w * (w * star w) = w * p * (star w * w) * star w := by
          rw [Matrix.mul_assoc (w * p) (star w) (w * star w),
            ← Matrix.mul_assoc (star w) w (star w),
            ← Matrix.mul_assoc (w * p) (star w * w) (star w)]
      _ = w * (p * b) * star w := by rw [hw_sm, Matrix.mul_assoc w p b]
      _ = w * p * star w := by rw [hpb]
  have hp'_tr : (p'.trace).re = (p.trace).re := by
    dsimp only [p']
    rw [Matrix.trace_mul_comm (w * p) (star w), ← Matrix.mul_assoc (star w) w p, hw_sm, hbp]
  have hdist : ∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2 ≤ (κ0 / 256) * (p.trace).re := by
    let X := p * Bsqrt * p
    let c := Real.sqrt (1 - κ0 / 512)
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = 1 - κ0 / 512 := Real.sq_sqrt (by linarith)
    have hX_low : (X - (c : ℂ) • p).PosSemidef := by
      have h1 := hBsqrt_low.conjTranspose_mul_mul_same p
      rw [show pᴴ = p from hp.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        hpb, hp.2] at h1
      exact h1
    have hX_sq : (X * X - ((c ^ 2 : ℝ) : ℂ) • p).PosSemidef := by
      have hXp : X * p = X := by dsimp only [X]; rw [Matrix.mul_assoc (p * Bsqrt) p p, hp.2]
      have hpX : p * X = X := by
        dsimp only [X]; rw [← Matrix.mul_assoc p (p * Bsqrt) p, ← Matrix.mul_assoc p p Bsqrt, hp.2]
      have hXh : Xᴴ = X := by
        change star (p * Bsqrt * p) = p * Bsqrt * p
        rw [star_mul (p * Bsqrt) p, hp.1, star_mul p Bsqrt, hBsqrt_sa, hp.1, Matrix.mul_assoc p Bsqrt p]
      have hsq1 : ((X - (c : ℂ) • p) * (X - (c : ℂ) • p)).PosSemidef := by
        have h := posSemidef_conjTranspose_mul_self_r (X - (c : ℂ) • p)
        have hsa : (X - (c : ℂ) • p)ᴴ = X - (c : ℂ) • p := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hXh, show pᴴ = p from hp.1,
            Complex.star_def, Complex.conj_ofReal]
        rwa [hsa] at h
      have h2c : (((2 * c : ℝ) : ℂ) • (X - (c : ℂ) • p)).PosSemidef :=
        hX_low.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩)
      have heq : (X - (c : ℂ) • p) * (X - (c : ℂ) • p) + ((2 * c : ℝ) : ℂ) • (X - (c : ℂ) • p) =
          X * X - ((c ^ 2 : ℝ) : ℂ) • p := by
        have hcp : ((c : ℂ) • p) * ((c : ℂ) • p) = ((c ^ 2 : ℝ) : ℂ) • p := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp.2]
          congr 1; push_cast; ring
        rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hXp, hpX, hcp]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [← heq]; exact hsq1.add h2c
    have htrX : (1 - κ0 / 512) * (p.trace).re ≤ ((X * X).trace).re := by
      have h := posSemidef_re_trace_nonneg_r hX_sq
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
        Complex.re_ofReal_mul, hc_sq] at h
      linarith
    have htr_pp' : ((p' * p).trace).re = ((X * X).trace).re := by
      have hpw : p * w * p = X := by
        dsimp only [X]; rw [← hbw, ← Matrix.mul_assoc p b w, hpb]
      have hpw_sa : p * star w * p = X := by
        have hst := congrArg star hpw
        rw [star_mul (p * w) p, hp.1, star_mul p w, hp.1, ← Matrix.mul_assoc p (star w) p] at hst
        have hXs : star X = X := by
          change star (p * Bsqrt * p) = p * Bsqrt * p
          rw [star_mul (p * Bsqrt) p, hp.1, star_mul p Bsqrt, hBsqrt_sa, hp.1, Matrix.mul_assoc p Bsqrt p]
        rwa [hXs] at hst
      have h1 : (p' * p).trace = (X * X).trace := by
        have hstep1 : p' * p = (p' * p) * p := by rw [Matrix.mul_assoc p' p p, hp.2]
        have hstep2 : p * (p' * p) = (p * w * p) * (p * star w * p) := by
          dsimp only [p']
          calc p * (w * p * star w * p)
              = (p * w * p) * (star w * p) := by
                rw [← Matrix.mul_assoc p (w * p * star w) p, ← Matrix.mul_assoc p (w * p) (star w),
                  ← Matrix.mul_assoc p w p, Matrix.mul_assoc (p * w * p) (star w) p]
            _ = (p * w * (p * p)) * (star w * p) := by rw [hp.2]
            _ = (p * w * p) * (p * star w * p) := by
                rw [← Matrix.mul_assoc (p * w) p p, Matrix.mul_assoc (p * w * p) p (star w * p),
                  ← Matrix.mul_assoc p (star w) p]
        calc (p' * p).trace = ((p' * p) * p).trace := congrArg Matrix.trace hstep1
          _ = (p * (p' * p)).trace := Matrix.trace_mul_comm (p' * p) p
          _ = ((p * w * p) * (p * star w * p)).trace := congrArg Matrix.trace hstep2
          _ = (X * X).trace := by rw [hpw, hpw_sa]
      rw [h1]
    rw [proj_dist_sq_r hp' hp, hp'_tr, htr_pp']
    linarith
  have hE_le : E p' ≤ 2 * E p + (κ0 / 128) * ((p.trace).re / (d : ℝ)) := by
    have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
    dsimp only [E]
    have hterm : ∀ a : ι,
        ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p' - p' * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 ≤
          2 * (∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) +
          8 * (∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2) := fun a => by
      let U := (u a : Matrix (Fin d) (Fin d) ℂ)
      have hsplit : U * p' - p' * U = (U * p - p * U) + (U * (p' - p) - (p' - p) * U) := by
        rw [mul_sub, sub_mul]; abel
      rw [hsplit]
      have h1 := ss_add_le_r (U * p - p * U) (U * (p' - p) - (p' - p) * U)
      have h2 := ss_sub_le_r (U * (p' - p)) ((p' - p) * U)
      rw [ss_unitary_mul_r (u a).2, ss_mul_unitary_r (u a).2] at h2
      linarith
    have hsum : ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p' - p' * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 ≤
        2 * (∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) +
        (Fintype.card ι : ℝ) * (8 * (∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2)) := by
      calc ∑ a : ι, _ ≤ ∑ a : ι, (2 * (∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) +
              8 * (∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2)) := Finset.sum_le_sum fun a _ => hterm a
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ)))
    have hcoeff : 1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ)) * ((Fintype.card ι : ℝ) * (8 * ∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2)) =
        2 * ((∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2) / (d : ℝ)) := by field_simp [hι.ne', hd'.ne']; ring
    have hdist_div : 2 * ((∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2) / (d : ℝ)) ≤ (κ0 / 128) * ((p.trace).re / (d : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hdist hd'.le
      rw [mul_div_assoc] at h1
      linarith
    calc _ ≤ _ := hmul
      _ = 2 * (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ)) * ∑ a : ι, ∑ i, ∑ j,
            ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) +
          2 * ((∑ i, ∑ j, ‖(p' - p) i j‖ ^ 2) / (d : ℝ)) := by rw [mul_add, hcoeff]; ring
      _ ≤ _ := by linarith
  exact ⟨hp', hp'_le, hp'_tr, hdist, hE_le⟩

lemma step1_resolvent_gain {d : ℕ} {κ0 : ℝ} (hκ0 : 0 < κ0) (hκ1 : κ0 ≤ 1)
    {S f : Matrix (Fin d) (Fin d) ℂ} (hS : S.PosSemidef) (hf : star f = f ∧ f * f = f)
    (hbf : let US := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
           let b := US * Matrix.diagonal (fun i => ((if hS.isHermitian.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US
           (1 / 2 : ℝ) * (f.trace).re ≤ ((b * f).trace).re) :
    have hSf : (S + f).PosSemidef := hS.add (proj_posSemidef_r hf)
    (3 / 8 : ℝ) * (f.trace).re ≤
      (∑ i : Fin d, (1 - (1 + 4 * hSf.isHermitian.eigenvalues i)⁻¹)) -
      (∑ i : Fin d, (1 - (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹)) := by
  intro hSf
  let US := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUS : US ∈ Matrix.unitaryGroup (Fin d) ℂ := hS.isHermitian.eigenvectorUnitary.2
  let USf := (hSf.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUSf : USf ∈ Matrix.unitaryGroup (Fin d) ℂ := hSf.isHermitian.eigenvectorUnitary.2
  have hSeig : ∀ i, 0 ≤ hS.isHermitian.eigenvalues i :=
    hS.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hS
  have hSfeig : ∀ i, 0 ≤ hSf.isHermitian.eigenvalues i :=
    hSf.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hSf
  let D := US * Matrix.diagonal (fun i => (((1 + 4 * hS.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star US
  let D' := USf * Matrix.diagonal (fun i => (((1 + 4 * hSf.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star USf
  have hD_inv : D * (1 + (4 : ℂ) • S) = 1 := by
    have h14S : 1 + (4 : ℂ) • S = US * Matrix.diagonal (fun i => ((1 + 4 * hS.isHermitian.eigenvalues i : ℝ) : ℂ)) * star US := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = US * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * star US := by
        rw [udiag_const hUS]; simp
      have hS4 : (4 : ℂ) • S = US * Matrix.diagonal (fun i => ((4 * hS.isHermitian.eigenvalues i : ℝ) : ℂ)) * star US := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) from rfl, ← udiag_smul US (4 : ℝ) hS.isHermitian.eigenvalues,
          specFn_id S hS.isHermitian]
      rw [h1, hS4, udiag_add]
    rw [h14S]; dsimp only [D]; rw [udiag_mul hUS]
    have h1 : Matrix.diagonal (fun i => (((1 + 4 * hS.isHermitian.eigenvalues i)⁻¹ *
        (1 + 4 * hS.isHermitian.eigenvalues i) : ℝ) : ℂ)) = Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) := by
      congr 1; ext i; rw [inv_mul_cancel₀ (by linarith [hSeig i])]
    rw [h1, udiag_const hUS]; simp
  have hD'_inv : (1 + (4 : ℂ) • (S + f)) * D' = 1 := by
    have h14Sf : 1 + (4 : ℂ) • (S + f) = USf * Matrix.diagonal (fun i => ((1 + 4 * hSf.isHermitian.eigenvalues i : ℝ) : ℂ)) * star USf := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = USf * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * star USf := by
        rw [udiag_const hUSf]; simp
      have hSf4 : (4 : ℂ) • (S + f) = USf * Matrix.diagonal (fun i => ((4 * hSf.isHermitian.eigenvalues i : ℝ) : ℂ)) * star USf := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) from rfl, ← udiag_smul USf (4 : ℝ) hSf.isHermitian.eigenvalues,
          specFn_id (S + f) hSf.isHermitian]
      rw [h1, hSf4, udiag_add]
    rw [h14Sf]; dsimp only [D']; rw [udiag_mul hUSf]
    have h1 : Matrix.diagonal (fun i => (((1 + 4 * hSf.isHermitian.eigenvalues i) *
        (1 + 4 * hSf.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) = Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) := by
      congr 1; ext i; rw [mul_inv_cancel₀ (by linarith [hSfeig i])]
    rw [h1, udiag_const hUSf]; simp
  have hD_psd : D.PosSemidef := udiag_posSemidef US _ fun i => by positivity [hSeig i]
  have hD_le1 : (1 - D).PosSemidef := by
    rw [show (1 : Matrix (Fin d) (Fin d) ℂ) = US * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * star US from by
      rw [udiag_const hUS]; simp]; dsimp only [D]; rw [udiag_sub]
    refine udiag_posSemidef US _ fun i => ?_
    have h1 : (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hSeig i])
    linarith
  let M := (1 : Matrix (Fin d) (Fin d) ℂ) + (4 : ℂ) • (f * D * f)
  have hM_ge1 : (M - 1).PosSemidef := by
    have heq : M - 1 = ((4 : ℝ) : ℂ) • (f * D * f) := by dsimp only [M]; abel
    rw [heq]
    have h1 := hD_psd.conjTranspose_mul_mul_same f
    rw [show fᴴ = f from hf.1] at h1
    exact h1.smul (Complex.le_def.2 ⟨by norm_num, by simp⟩)
  have hM_le5 : (((5 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - M).PosSemidef := by
    have h1 : (1 - f * D * f).PosSemidef := by
      have h1a : (f - f * D * f).PosSemidef := by
        have h := hD_le1.conjTranspose_mul_mul_same f
        rwa [show fᴴ = f from hf.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hf.2] at h
      have heq : (1 - f) + (f - f * D * f) = 1 - f * D * f := by abel
      rw [← heq]; exact (proj_posSemidef_r (proj_one_sub_r hf)).add h1a
    have heq : ((5 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - M = ((4 : ℝ) : ℂ) • (1 - f * D * f) := by
      dsimp only [M]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [heq]; exact h1.smul (Complex.le_def.2 ⟨by norm_num, by simp⟩)
  have hM_herm : M.IsHermitian := by
    have h1 : M = 1 + (M - 1) := by abel
    rw [h1]; exact Matrix.isHermitian_one.add hM_ge1.isHermitian
  have hM_eig_lo : ∀ i, 1 ≤ hM_herm.eigenvalues i := fun i =>
    specFn_eig_lower hM_herm (by simpa using hM_ge1) i
  have hM_eig_hi : ∀ i, hM_herm.eigenvalues i ≤ 5 := fun i =>
    specFn_eig_upper hM_herm hM_le5 i
  let UM := (hM_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUM : UM ∈ Matrix.unitaryGroup (Fin d) ℂ := hM_herm.eigenvectorUnitary.2
  let Minv := UM * Matrix.diagonal (fun i => (((hM_herm.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star UM
  have hMinv_M : Minv * M = 1 := by
    calc Minv * M = Minv * (UM * Matrix.diagonal (fun i => (hM_herm.eigenvalues i : ℂ)) * star UM) := by
          rw [specFn_id M hM_herm]
      _ = UM * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * star UM := by
          dsimp only [Minv]; rw [udiag_mul hUM]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
            exact inv_mul_cancel₀ (by linarith [hM_eig_lo i])
          · simp [hij]
      _ = 1 := by rw [udiag_const hUM]; simp
  have hdiff : D - D' = (4 : ℂ) • (D * f * Minv * f * D) := by
    have hprod : (D - (4 : ℂ) • (D * f * Minv * f * D)) * (1 + (4 : ℂ) • (S + f)) = 1 := by
      have hMf : M * f = f + (4 : ℂ) • (f * D * f) := by
        dsimp only [M]; rw [add_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc (f * D) f f, hf.2]
      let A := (1 : Matrix (Fin d) (Fin d) ℂ) + (4 : ℂ) • S
      have hA_eq : (1 : Matrix (Fin d) (Fin d) ℂ) + (4 : ℂ) • (S + f) = A + (4 : ℂ) • f := by
        dsimp only [A]; rw [smul_add]; abel
      have hDA : D * A = 1 := hD_inv
      calc (D - (4 : ℂ) • (D * f * Minv * f * D)) * (1 + (4 : ℂ) • (S + f))
          = (D - (4 : ℂ) • (D * f * Minv * f * D)) * (A + (4 : ℂ) • f) := by rw [hA_eq]
        _ = D * A + (4 : ℂ) • (D * f) -
            (4 : ℂ) • (D * f * Minv * f * (D * A)) -
            (16 : ℂ) • (D * f * Minv * (f * D * f)) := by
              rw [sub_mul, mul_add D A, Matrix.smul_mul, mul_add (D * f * Minv * f * D) A,
                Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_smul,
                show (4 : ℂ) * 4 = 16 by norm_num,
                Matrix.mul_assoc (D * f * Minv * f) D A,
                Matrix.mul_assoc (D * f * Minv) f D,
                Matrix.mul_assoc (D * f * Minv) (f * D) f]
              abel
        _ = 1 + (4 : ℂ) • (D * f) - (4 : ℂ) • (D * f * Minv * (f + (4 : ℂ) • (f * D * f))) := by
              rw [hDA, Matrix.mul_one, mul_add (D * f * Minv) f, Matrix.mul_smul, smul_add, smul_smul,
                show (4 : ℂ) * 4 = 16 by norm_num]
              abel
        _ = 1 + (4 : ℂ) • (D * f) - (4 : ℂ) • (D * f * (Minv * M) * f) := by
              rw [← hMf, ← Matrix.mul_assoc (D * f * Minv) M f, Matrix.mul_assoc (D * f) Minv M]
        _ = 1 := by
              rw [hMinv_M, Matrix.mul_one, Matrix.mul_assoc D f f, hf.2, add_sub_cancel_right]
    have h1 := congrArg (· * D') hprod
    rw [Matrix.mul_assoc, hD'_inv, Matrix.mul_one, Matrix.one_mul] at h1
    rw [← h1]; abel
  have hMinv_ge : (Minv - ((1 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    rw [← udiag_const hUM (1 / 5)]; dsimp only [Minv]; rw [udiag_sub]
    refine udiag_posSemidef UM _ fun i => ?_
    have hlo : (0 : ℝ) < hM_herm.eigenvalues i := by linarith [hM_eig_lo i]
    have hhi : hM_herm.eigenvalues i ≤ 5 := hM_eig_hi i
    have : 1 / 5 ≤ (hM_herm.eigenvalues i)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hlo hhi
    linarith
  have htr_ge1 : (4 / 5 : ℝ) * ((f * (D * D)).trace).re ≤ ((D - D').trace).re := by
    have hconj := hMinv_ge.conjTranspose_mul_mul_same (f * D)
    have hDsa : Dᴴ = D := (udiag_isHermitian US _).eq
    have h1 : (f * D)ᴴ = D * f := by rw [Matrix.conjTranspose_mul, hDsa, show fᴴ = f from hf.1]
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hconj
    have htr := posSemidef_re_trace_nonneg_r hconj
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at htr
    have htrA : ((D * f * Minv * (f * D)).trace).re = ((D - D').trace).re / 4 := by
      rw [hdiff, Matrix.trace_smul, smul_eq_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) from rfl,
        Complex.re_ofReal_mul]; simp only [Matrix.mul_assoc]; ring
    have htrB : ((D * f * (f * D)).trace).re = ((f * (D * D)).trace).re := by
      have h : (D * f * (f * D)).trace = (f * (D * D)).trace := by
        calc (D * f * (f * D)).trace = (D * (f * f) * D).trace := by
              rw [← Matrix.mul_assoc (D * f) f D, Matrix.mul_assoc D f f]
          _ = (D * f * D).trace := by rw [hf.2]
          _ = (D * (D * f)).trace := Matrix.trace_mul_comm (D * f) D
          _ = ((D * D) * f).trace := by rw [← Matrix.mul_assoc D D f]
          _ = (f * (D * D)).trace := Matrix.trace_mul_comm (D * D) f
      rw [h]
    rw [htrA, htrB] at htr; linarith
  let b := US * Matrix.diagonal (fun i => ((if hS.isHermitian.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US
  have hD2_ge : (D * D - ((((1 + κ0 / 128) ^ 2)⁻¹ : ℝ) : ℂ) • b).PosSemidef := by
    dsimp only [D, b]
    rw [udiag_mul hUS, udiag_smul, udiag_sub]
    refine udiag_posSemidef US _ fun i => ?_
    split_ifs with hi
    · rw [mul_one]
      have hpos : 0 < 1 + 4 * hS.isHermitian.eigenvalues i := by linarith [hSeig i]
      have hle : 1 + 4 * hS.isHermitian.eigenvalues i ≤ 1 + κ0 / 128 := by linarith
      have hsq : (1 + 4 * hS.isHermitian.eigenvalues i) ^ 2 ≤ (1 + κ0 / 128) ^ 2 :=
        pow_le_pow_left₀ hpos.le hle 2
      have hinv : ((1 + κ0 / 128) ^ 2)⁻¹ ≤ ((1 + 4 * hS.isHermitian.eigenvalues i) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hpos) hsq
      have heq : (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹ * (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹ =
          ((1 + 4 * hS.isHermitian.eigenvalues i) ^ 2)⁻¹ := by rw [sq, mul_inv]
      linarith
    · rw [mul_zero, sub_zero]; positivity [hSeig i]
  have htr_ge2 : (((1 + κ0 / 128) ^ 2)⁻¹ : ℝ) * ((b * f).trace).re ≤ ((f * (D * D)).trace).re := by
    have h := posSemidef_trace_mul_le_r (proj_posSemidef_r hf) hD2_ge
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.trace_mul_comm f b] at h
    exact h
  have htr_diff : ((D - D').trace).re =
      (∑ i : Fin d, (1 - (1 + 4 * hSf.isHermitian.eigenvalues i)⁻¹)) -
      (∑ i : Fin d, (1 - (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹)) := by
    rw [Matrix.trace_sub, Complex.sub_re]
    dsimp only [D, D']
    rw [udiag_re_trace hUS, udiag_re_trace hUSf, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [← htr_diff]
  have hf_nn : 0 ≤ (f.trace).re := posSemidef_re_trace_nonneg_r (proj_posSemidef_r hf)
  have hden : (1 + κ0 / 128) ^ 2 ≤ (129 / 128 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hinv_lo : (128 / 129 : ℝ) ^ 2 ≤ ((1 + κ0 / 128) ^ 2)⁻¹ := by
    have h1 : ((129 / 128 : ℝ) ^ 2)⁻¹ ≤ ((1 + κ0 / 128) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hden
    have h2 : ((129 / 128 : ℝ) ^ 2)⁻¹ = (128 / 129 : ℝ) ^ 2 := by norm_num
    linarith
  have hbf_nn : 0 ≤ ((b * f).trace).re := by linarith
  have hstep : (4 / 5 : ℝ) * ((128 / 129 : ℝ) ^ 2 * ((1 / 2 : ℝ) * (f.trace).re)) ≤ ((D - D').trace).re := by
    calc (4 / 5 : ℝ) * ((128 / 129 : ℝ) ^ 2 * ((1 / 2 : ℝ) * (f.trace).re))
        ≤ (4 / 5 : ℝ) * (((1 + κ0 / 128) ^ 2)⁻¹ * ((b * f).trace).re) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul hinv_lo hbf (by linarith) (by positivity)
      _ ≤ (4 / 5 : ℝ) * ((f * (D * D)).trace).re := mul_le_mul_of_nonneg_left htr_ge2 (by norm_num)
      _ ≤ ((D - D').trace).re := htr_ge1
  nlinarith


lemma step1_one_step {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ) {κ0 α : ℝ} (hκ0 : 0 < κ0) (hκ1 : κ0 ≤ 1)
    {r S : Matrix (Fin d) (Fin d) ℂ} (hr : star r = r ∧ r * r = r)
    (hS : S.PosSemidef) (hS_ge : (S - (1 - r)).PosSemidef)
    (hrepair : ∀ p : Matrix (Fin d) (Fin d) ℂ, star p = p → p * p = p → p * r = p →
      ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) ≤
        (κ0 / 64) * ((p.trace).re / (d : ℝ)) →
      ∃ f : Matrix (Fin d) (Fin d) ℂ, star f = f ∧ f * f = f ∧
        (∑ i, ∑ j, ‖(f - p) i j‖ ^ 2) / (d : ℝ) ≤ (36 / κ0) *
          ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) ∧
        (1 / 3 : ℝ) * (p.trace).re ≤ (f.trace).re ∧
        (f.trace).re ≤ (5 / 3 : ℝ) * (p.trace).re ∧
        ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
          ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f - f * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) ≤
          α * ((p.trace).re / (d : ℝ))) :
    let US := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let b := US * Matrix.diagonal (fun i => ((if hS.isHermitian.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US
    let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2
    (∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * b = q →
      (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤ E q) ∨
    (∃ p f : Matrix (Fin d) (Fin d) ℂ,
      ∃ (hf : star f = f ∧ f * f = f), (star p = p ∧ p * p = p) ∧ p ≠ 0 ∧
      (1 / 3 : ℝ) * (p.trace).re ≤ (f.trace).re ∧ (f.trace).re ≤ (5 / 3 : ℝ) * (p.trace).re ∧
      E f ≤ α * ((p.trace).re / (d : ℝ)) ∧
      (∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * b = q →
        (q.trace).re < (p.trace).re → (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤ E q) ∧
      (3 / 8 : ℝ) * (f.trace).re ≤
        (∑ i : Fin d, (1 - (1 + 4 * (hS.add (proj_posSemidef_r hf)).isHermitian.eigenvalues i)⁻¹)) -
        (∑ i : Fin d, (1 - (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹))) := by
  classical
  intro US b E
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  obtain ⟨hb, w, hw_sm, hww_proj, hww_r, hwb, htrans⟩ :=
    step1_polar_transfer hd u hκ0 hκ1 hr hS.isHermitian hS_ge
  let Adm : ℕ → Prop := fun k =>
    ∃ p : Matrix (Fin d) (Fin d) ℂ,
      (star p = p ∧ p * p = p) ∧ p ≠ 0 ∧ p * (w * star w) = p ∧
      E p < (κ0 / 64) * ((p.trace).re / (d : ℝ)) ∧ (p.trace).re = (k : ℝ)
  by_cases hex : ∃ k : ℕ, Adm k
  · right
    let k0 := Nat.find hex
    obtain ⟨p, hp, hp_ne, hp_ww, hp_E, hp_tr⟩ := Nat.find_spec hex
    have hmin_q : ∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * b = q →
        (q.trace).re < (p.trace).re → (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤ E q := by
      intro q hq hqb hlt
      by_cases hq0 : q = 0
      · subst hq0; simp only [Matrix.trace_zero, Complex.zero_re, zero_div, mul_zero]
        dsimp only [E]; positivity
      · obtain ⟨hq', hq'_ww, hq'_tr, _, hEq'⟩ := htrans q hq hqb
        have hq'_ne : w * q * star w ≠ 0 := by
          intro h0
          have h1 : (q.trace).re = 0 := by rw [← hq'_tr, h0, Matrix.trace_zero, Complex.zero_re]
          have hss0 : ∑ i, ∑ j, ‖q i j‖ ^ 2 = 0 := by rw [proj_ss_eq_re_trace_r hq, h1]
          exact hq0 ((ss_eq_zero_iff_r q).1 hss0)
        let kq := (Finset.univ.filter (fun i => (show q.IsHermitian from hq.1).eigenvalues i = 1)).card
        have hkq_eq : (q.trace).re = (kq : ℝ) := (proj_re_trace_eq_card_r hq).symm
        have hkq_lt : kq < k0 := by
          have : (kq : ℝ) < (k0 : ℝ) := by linarith
          exact_mod_cast this
        have hnot : ¬ Adm kq := Nat.find_min hex hkq_lt
        have hge : (κ0 / 64) * ((q.trace).re / (d : ℝ)) ≤ E (w * q * star w) := by
          by_contra hltE; push Not at hltE
          exact hnot ⟨w * q * star w, hq', hq'_ne, hq'_ww, by rwa [hq'_tr], by rw [hq'_tr, hkq_eq]⟩
        linarith
    have hpr : p * r = p := by rw [← hp_ww, Matrix.mul_assoc, hww_r]
    obtain ⟨f, hf1, hf2, hfp, htr_lo, htr_hi, hfE⟩ := hrepair p hp.1 hp.2 hpr hp_E.le
    have hf : star f = f ∧ f * f = f := ⟨hf1, hf2⟩
    let pTilde := star w * p * w
    have hp_ww_l : (w * star w) * p = p := proj_le_symm_r hp hww_proj hp_ww
    have hpTilde : star pTilde = pTilde ∧ pTilde * pTilde = pTilde := by
      refine ⟨by dsimp only [pTilde]; rw [star_mul, star_mul, star_star, hp.1, Matrix.mul_assoc], ?_⟩
      dsimp only [pTilde]
      calc star w * p * w * (star w * p * w) = star w * (p * (w * star w)) * p * w := by simp only [Matrix.mul_assoc]
        _ = star w * (p * p) * w := by rw [hp_ww]; simp only [Matrix.mul_assoc]
        _ = star w * p * w := by rw [hp.2]
    have hpTilde_b : pTilde * b = pTilde := by dsimp only [pTilde]; rw [Matrix.mul_assoc, hwb]
    have hwpT : w * pTilde * star w = p := by
      dsimp only [pTilde]
      calc w * (star w * p * w) * star w = ((w * star w) * p) * (w * star w) := by simp only [Matrix.mul_assoc]
        _ = p * (w * star w) := by rw [hp_ww_l]
        _ = p := hp_ww
    have hpT_tr : (pTilde.trace).re = (p.trace).re := by
      have h := (htrans pTilde hpTilde hpTilde_b).2.2.1
      rw [hwpT] at h; exact h.symm
    have hdist1 : ∑ i, ∑ j, ‖(p - pTilde) i j‖ ^ 2 ≤ (1 / 256 : ℝ) * (p.trace).re := by
      have h1 := (htrans pTilde hpTilde hpTilde_b).2.2.2.1
      rw [hwpT, hpT_tr] at h1
      have hp_nn : 0 ≤ (p.trace).re := posSemidef_re_trace_nonneg_r (proj_posSemidef_r hp)
      nlinarith
    have hdist2 : ∑ i, ∑ j, ‖(f - p) i j‖ ^ 2 ≤ (9 / 16 : ℝ) * (p.trace).re := by
      have h1 : (∑ i, ∑ j, ‖(f - p) i j‖ ^ 2) / (d : ℝ) ≤ (9 / 16 : ℝ) * ((p.trace).re / (d : ℝ)) := by
        calc (∑ i, ∑ j, ‖(f - p) i j‖ ^ 2) / (d : ℝ) ≤ (36 / κ0) * E p := hfp
          _ ≤ (36 / κ0) * ((κ0 / 64) * ((p.trace).re / (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hp_E.le (by positivity)
          _ = (9 / 16 : ℝ) * ((p.trace).re / (d : ℝ)) := by field_simp [hκ0.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right h1 hd'.le
      rw [div_mul_cancel₀ _ hd'.ne', mul_div_assoc', div_mul_cancel₀ _ hd'.ne'] at h2
      exact h2
    have hdist_comb : ∑ i, ∑ j, ‖(f - pTilde) i j‖ ^ 2 ≤ (3 / 4 : ℝ) * (p.trace).re := by
      have hp_nn : 0 ≤ (p.trace).re := posSemidef_re_trace_nonneg_r (proj_posSemidef_r hp)
      have hsplit : f - pTilde = (f - p) + (p - pTilde) := by abel
      have hrt : Real.sqrt (∑ i, ∑ j, ‖(f - pTilde) i j‖ ^ 2) ≤ (13 / 16 : ℝ) * Real.sqrt ((p.trace).re) := by
        rw [hsplit]
        calc Real.sqrt (∑ i, ∑ j, ‖((f - p) + (p - pTilde)) i j‖ ^ 2)
            ≤ Real.sqrt (∑ i, ∑ j, ‖(f - p) i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖(p - pTilde) i j‖ ^ 2) :=
              sqrt_ss_add_le_r _ _
          _ ≤ Real.sqrt ((9 / 16 : ℝ) * (p.trace).re) + Real.sqrt ((1 / 256 : ℝ) * (p.trace).re) :=
              add_le_add (Real.sqrt_le_sqrt hdist2) (Real.sqrt_le_sqrt hdist1)
          _ = (3 / 4 : ℝ) * Real.sqrt ((p.trace).re) + (1 / 16 : ℝ) * Real.sqrt ((p.trace).re) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
                show Real.sqrt (9 / 16 : ℝ) = 3 / 4 by norm_num,
                show Real.sqrt (1 / 256 : ℝ) = 1 / 16 by norm_num]
          _ = (13 / 16 : ℝ) * Real.sqrt ((p.trace).re) := by ring
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        mul_pow, Real.sq_sqrt hp_nn] at hsq
      nlinarith
    have hbf : (1 / 2 : ℝ) * (f.trace).re ≤ ((b * f).trace).re := by
      have h1 : (1 / 2 : ℝ) * (f.trace).re ≤ ((pTilde * f).trace).re := by
        have hd_eq := proj_dist_sq_r hf hpTilde
        rw [Matrix.trace_mul_comm f pTilde, hpT_tr] at hd_eq
        have hp_nn : 0 ≤ (p.trace).re := posSemidef_re_trace_nonneg_r (proj_posSemidef_r hp)
        linarith
      have h2 : ((pTilde * f).trace).re ≤ ((b * f).trace).re := by
        rw [Matrix.trace_mul_comm pTilde f, Matrix.trace_mul_comm b f]
        exact posSemidef_trace_mul_le_r (proj_posSemidef_r hf)
          (proj_posSemidef_r (proj_sub_isProj_r hpTilde hb hpTilde_b))
      exact h1.trans h2
    have hgain := step1_resolvent_gain hκ0 hκ1 hS hf hbf
    exact ⟨p, f, hf, hp, hp_ne, htr_lo, htr_hi, hfE, hmin_q, hgain⟩
  · left
    intro q hq hqb
    by_cases hq0 : q = 0
    · subst hq0; simp only [Matrix.trace_zero, Complex.zero_re, zero_div, mul_zero]
      dsimp only [E]; positivity
    · obtain ⟨hq', hq'_ww, hq'_tr, _, hEq'⟩ := htrans q hq hqb
      have hq'_ne : w * q * star w ≠ 0 := by
        intro h0
        have h1 : (q.trace).re = 0 := by rw [← hq'_tr, h0, Matrix.trace_zero, Complex.zero_re]
        exact hq0 ((ss_eq_zero_iff_r q).1 (by rw [proj_ss_eq_re_trace_r hq, h1]))
      let kq := (Finset.univ.filter (fun i => (show q.IsHermitian from hq.1).eigenvalues i = 1)).card
      have hge : (κ0 / 64) * ((q.trace).re / (d : ℝ)) ≤ E (w * q * star w) := by
        by_contra hltE; push Not at hltE
        exact hex ⟨kq, w * q * star w, hq', hq'_ne, hq'_ww, by rwa [hq'_tr],
          by rw [hq'_tr, ← proj_re_trace_eq_card_r hq]⟩
      linarith

lemma step1_greedy {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ) {κ0 α : ℝ} (hκ0 : 0 < κ0) (hκ1 : κ0 ≤ 1)
    {r : Matrix (Fin d) (Fin d) ℂ} (hr : star r = r ∧ r * r = r)
    (hrepair : ∀ p : Matrix (Fin d) (Fin d) ℂ, star p = p → p * p = p → p * r = p →
      ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) ≤
        (κ0 / 64) * ((p.trace).re / (d : ℝ)) →
      ∃ f : Matrix (Fin d) (Fin d) ℂ, star f = f ∧ f * f = f ∧
        (∑ i, ∑ j, ‖(f - p) i j‖ ^ 2) / (d : ℝ) ≤ (36 / κ0) *
          ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) ∧
        (1 / 3 : ℝ) * (p.trace).re ≤ (f.trace).re ∧
        (f.trace).re ≤ (5 / 3 : ℝ) * (p.trace).re ∧
        ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
          ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f - f * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2) ≤
          α * ((p.trace).re / (d : ℝ))) :
    let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ i, ∑ j, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2
    ∃ (m : ℕ) (p f b : Fin m → Matrix (Fin d) (Fin d) ℂ) (bEnd : Matrix (Fin d) (Fin d) ℂ),
      (∀ i, star (p i) = p i ∧ p i * p i = p i ∧ p i ≠ 0) ∧
      (∀ i, star (f i) = f i ∧ f i * f i = f i) ∧
      (∀ i, star (b i) = b i ∧ b i * b i = b i) ∧
      (star bEnd = bEnd ∧ bEnd * bEnd = bEnd) ∧
      (∀ i, (1 / 3 : ℝ) * ((p i).trace).re ≤ ((f i).trace).re ∧ ((f i).trace).re ≤ (5 / 3 : ℝ) * ((p i).trace).re) ∧
      (∀ i, E (f i) ≤ α * (((p i).trace).re / (d : ℝ))) ∧
      (∑ i, ((p i).trace).re) / (d : ℝ) ≤ 8 ∧
      (∑ i, ((f i).trace).re) / (d : ℝ) ≤ 8 / 3 ∧
      (∀ i : Fin m,
        let Si := (1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j
        ((((512 / κ0) ^ 2 : ℝ) : ℂ) • (Si * Si) - (1 - b i)).PosSemidef) ∧
      (∀ i : Fin m, ∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * b i = q →
        (q.trace).re < ((p i).trace).re → (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤ E q) ∧
      (∀ (hSm : ((1 - r) + ∑ i, f i).IsHermitian),
        bEnd = (hSm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun i => ((if hSm.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
          star (hSm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) ∧
      (∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * bEnd = q →
        (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤ E q) := by
  intro E
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  let hr1 := proj_one_sub_r hr
  let Inv : List (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) → Prop :=
    fun L =>
      let S := (1 - r) + (L.map (fun x => x.2.1)).sum
      ∃ (hS : S.PosSemidef),
        (S - (1 - r)).PosSemidef ∧
        (∀ x ∈ L, (star x.1 = x.1 ∧ x.1 * x.1 = x.1 ∧ x.1 ≠ 0) ∧
                  (star x.2.1 = x.2.1 ∧ x.2.1 * x.2.1 = x.2.1) ∧
                  (star x.2.2 = x.2.2 ∧ x.2.2 * x.2.2 = x.2.2) ∧
                  (1 / 3 : ℝ) * (x.1.trace).re ≤ (x.2.1.trace).re ∧
                  (x.2.1.trace).re ≤ (5 / 3 : ℝ) * (x.1.trace).re ∧
                  E x.2.1 ≤ α * ((x.1.trace).re / (d : ℝ))) ∧
        (3 / 8 : ℝ) * (L.map (fun x => (x.2.1.trace).re)).sum ≤
          ∑ i : Fin d, (1 - (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹) ∧
        (∀ (k : ℕ) (hk : k < L.length),
          let Sk := (1 - r) + ((L.take k).map (fun x => x.2.1)).sum
          ((((512 / κ0) ^ 2 : ℝ) : ℂ) • (Sk * Sk) - (1 - (L[k]'hk).2.2)).PosSemidef ∧
          ∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * (L[k]'hk).2.2 = q →
            (q.trace).re < ((L[k]'hk).1.trace).re → (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤ E q)
  have hlen_bound : ∀ L, Inv L → L.length ≤ 8 * d := by
    intro L ⟨hS, _, hmem, hpot, _⟩
    have hSeig : ∀ i, 0 ≤ hS.isHermitian.eigenvalues i :=
      hS.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hS
    have hpot_le : ∑ i : Fin d, (1 - (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹) ≤ (d : ℝ) := by
      calc ∑ i : Fin d, (1 - (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹)
          ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have : 0 ≤ (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹ := by positivity [hSeig i]
            linarith
        _ = (d : ℝ) := by simp
    have hsum_ge : (L.length : ℝ) / 3 ≤ (L.map (fun x => (x.2.1.trace).re)).sum := by
      have h1 : ∀ x ∈ L, (1 / 3 : ℝ) ≤ (x.2.1.trace).re := fun x hx => by
        have ⟨⟨hp1, hp2, hpne⟩, _, _, hlo, _, _⟩ := hmem x hx
        have hcard_pos : 1 ≤ (Finset.univ.filter (fun i => (show x.1.IsHermitian from hp1).eigenvalues i = 1)).card := by
          by_contra h0; push Not at h0
          have hc0 : (Finset.univ.filter (fun i => (show x.1.IsHermitian from hp1).eigenvalues i = 1)).card = 0 := by omega
          have htr0 : (x.1.trace).re = 0 := by rw [← proj_re_trace_eq_card_r ⟨hp1, hp2⟩, hc0]; simp
          exact hpne ((ss_eq_zero_iff_r x.1).1 (by rw [proj_ss_eq_re_trace_r ⟨hp1, hp2⟩, htr0]))
        have hp_ge1 : (1 : ℝ) ≤ (x.1.trace).re := by
          rw [← proj_re_trace_eq_card_r ⟨hp1, hp2⟩]; exact_mod_cast hcard_pos
        linarith
      have hsum_aux : ∀ (M : List (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ)),
          (∀ x ∈ M, (1 / 3 : ℝ) ≤ (x.2.1.trace).re) →
          (M.length : ℝ) / 3 ≤ (M.map (fun x => (x.2.1.trace).re)).sum := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons a t ih =>
          intro hM
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have ha := hM a List.mem_cons_self
          have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
          linarith
      exact hsum_aux L h1
    have hreal : (L.length : ℝ) ≤ (8 * d : ℕ) := by push_cast; linarith
    exact_mod_cast hreal
  have hloop : ∀ N L, Inv L → L.length + N = 8 * d + 1 →
      ∃ L', Inv L' ∧
        ∀ hS' : ((1 - r) + (L'.map (fun x => x.2.1)).sum).IsHermitian,
          let U' := (hS'.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
          let b' := U' * Matrix.diagonal (fun i => ((if hS'.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U'
          ∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * b' = q →
            (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤ E q := by
    intro N
    induction N with
    | zero =>
      intro L hInv hlen
      have := hlen_bound L hInv; omega
    | succ N ih =>
      intro L hInv hlen
      rcases hInv with ⟨hS, hS_ge, hmem, hpot, hprev⟩
      let S := (1 - r) + (L.map (fun x => x.2.1)).sum
      let US := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      have hUS : US ∈ Matrix.unitaryGroup (Fin d) ℂ := hS.isHermitian.eigenvectorUnitary.2
      let bcur := US * Matrix.diagonal (fun i => ((if hS.isHermitian.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US
      rcases step1_one_step hd u hκ0 hκ1 hr hS hS_ge hrepair with hstop | ⟨p, f, hf, hp, hp_ne, hlo, hhi, hfE, hmin_q, hgain⟩
      · refine ⟨L, ⟨hS, hS_ge, hmem, hpot, hprev⟩, fun hS' q hq hqb => ?_⟩
        have hb_eq : (hS'.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun i => ((if hS'.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
            star (hS'.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = bcur :=
          specFn_indep_diag hS' hUS hS.isHermitian.eigenvalues (specFn_id S hS.isHermitian).symm
            (fun t => if t ≤ κ0 / 512 then 1 else 0)
        rw [hb_eq] at hqb
        exact hstop q hq hqb
      · let Lnew := L ++ [(p, f, bcur)]
        have hSnew_eq : (1 - r) + (Lnew.map (fun x => x.2.1)).sum = S + f := by
          dsimp only [Lnew, S]; simp [List.map_append, List.sum_append, add_assoc]
        have hSnew : ((1 - r) + (Lnew.map (fun x => x.2.1)).sum).PosSemidef := by
          rw [hSnew_eq]; exact hS.add (proj_posSemidef_r hf)
        have hInv_new : Inv Lnew := by
          refine ⟨hSnew, ?_, ?_, ?_, ?_⟩
          · rw [hSnew_eq]
            have : S + f - (1 - r) = (S - (1 - r)) + f := by abel
            rw [this]; exact hS_ge.add (proj_posSemidef_r hf)
          · intro x hx
            simp only [Lnew, List.mem_append, List.mem_singleton] at hx
            rcases hx with hxL | rfl
            · exact hmem x hxL
            · exact ⟨⟨hp.1, hp.2, hp_ne⟩, hf, udiag_indicator_proj hUS _, hlo, hhi, hfE⟩
          · have hsum_eq : (Lnew.map (fun x => (x.2.1.trace).re)).sum =
                (L.map (fun x => (x.2.1.trace).re)).sum + (f.trace).re := by
              dsimp only [Lnew]; simp [List.map_append, List.sum_append]
            have hpot_eq : ∑ i : Fin d, (1 - (1 + 4 * hSnew.isHermitian.eigenvalues i)⁻¹) =
                ∑ i : Fin d, (1 - (1 + 4 * (hS.add (proj_posSemidef_r hf)).isHermitian.eigenvalues i)⁻¹) := by
              have h1 := udiag_re_trace hSnew.isHermitian.eigenvectorUnitary.2
                (fun i => 1 - (1 + 4 * hSnew.isHermitian.eigenvalues i)⁻¹)
              have h2 := udiag_re_trace (hS.add (proj_posSemidef_r hf)).isHermitian.eigenvectorUnitary.2
                (fun i => 1 - (1 + 4 * (hS.add (proj_posSemidef_r hf)).isHermitian.eigenvalues i)⁻¹)
              have hmat : (hSnew.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
                  Matrix.diagonal (fun i => ((1 - (1 + 4 * hSnew.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
                  star (hSnew.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) =
                  ((hS.add (proj_posSemidef_r hf)).isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
                  Matrix.diagonal (fun i => ((1 - (1 + 4 * (hS.add (proj_posSemidef_r hf)).isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
                  star ((hS.add (proj_posSemidef_r hf)).isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
                exact specFn_indep_diag hSnew.isHermitian (hS.add (proj_posSemidef_r hf)).isHermitian.eigenvectorUnitary.2
                  (hS.add (proj_posSemidef_r hf)).isHermitian.eigenvalues
                  (by rw [hSnew_eq, specFn_id]) (fun t => 1 - (1 + 4 * t)⁻¹)
              rw [← h1, ← h2, hmat]
            rw [hsum_eq, hpot_eq]; linarith
          · intro k hk
            by_cases hlt : k < L.length
            · have htake : Lnew.take k = L.take k := by
                dsimp only [Lnew]; rw [List.take_append_of_le_length hlt.le]
              have hget : Lnew[k]'hk = L[k]'hlt := by
                dsimp only [Lnew]; exact List.getElem_append_left hlt
              rw [htake, hget]; exact hprev k hlt
            · have hkeq : k = L.length := by
                have : Lnew.length = L.length + 1 := by simp [Lnew]
                omega
              subst hkeq
              have htake : Lnew.take L.length = L := by dsimp only [Lnew]; simp
              have hget : Lnew[L.length]'hk = (p, f, bcur) := by dsimp only [Lnew]; simp
              rw [htake, hget]
              refine ⟨?_, hmin_q⟩
              have hS2 : S * S = US * Matrix.diagonal (fun i => ((hS.isHermitian.eigenvalues i * hS.isHermitian.eigenvalues i : ℝ) : ℂ)) * star US := by
                rw [← udiag_mul hUS, specFn_id S hS.isHermitian]
              have h1b : 1 - bcur = US * Matrix.diagonal (fun i => ((if hS.isHermitian.eigenvalues i ≤ κ0 / 512 then (0 : ℝ) else 1 : ℝ) : ℂ)) * star US := by
                have h1eq : (1 : Matrix (Fin d) (Fin d) ℂ) = US * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * star US := by
                  rw [udiag_const hUS]; simp
                dsimp only [bcur]
                conv_lhs => arg 1; rw [h1eq]
                rw [udiag_sub]
                congr 2; ext i j; by_cases hij : i = j
                · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1; split_ifs <;> ring
                · simp [hij]
              change ((((512 / κ0) ^ 2 : ℝ) : ℂ) • (S * S) - (1 - bcur)).PosSemidef
              rw [hS2, h1b, udiag_smul, udiag_sub]
              refine udiag_posSemidef US _ fun i => ?_
              split_ifs with hi
              · rw [sub_zero, ← sq]; positivity
              · have hgt : κ0 / 512 < hS.isHermitian.eigenvalues i := not_le.1 hi
                have h1 : 1 ≤ (512 / κ0) * hS.isHermitian.eigenvalues i := by
                  have := mul_le_mul_of_nonneg_left hgt.le (by positivity : (0 : ℝ) ≤ 512 / κ0)
                  have hprod : (512 / κ0) * (κ0 / 512) = 1 := by field_simp [hκ0.ne']
                  linarith
                have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
                rw [one_pow, mul_pow, sq (hS.isHermitian.eigenvalues i)] at hsq
                linarith
        exact ih Lnew hInv_new (by simp [Lnew]; omega)
  have hInv0 : Inv [] := by
    have hS0 : ((1 - r) + (([].map (fun x : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ => x.2.1)).sum)).PosSemidef := by
      simpa using proj_posSemidef_r hr1
    refine ⟨hS0, by simp [Matrix.PosSemidef.zero], by simp, ?_, fun k hk => (Nat.not_lt_zero k hk).elim⟩
    rw [show ([].map (fun x : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ => (x.2.1.trace).re)).sum = 0 from rfl, mul_zero]
    refine Finset.sum_nonneg fun i _ => sub_nonneg.2 (inv_le_one_of_one_le₀ ?_)
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (hS0.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hS0 i))
  obtain ⟨L, ⟨hS, _, hmem, hpot, hprev⟩, hstop⟩ := hloop (8 * d + 1) [] hInv0 (by simp)
  let m := L.length
  let p : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => (L[i.1]'i.2).1
  let f : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => (L[i.1]'i.2).2.1
  let b : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => (L[i.1]'i.2).2.2
  have hSm_eq : (1 - r) + ∑ i : Fin m, f i = (1 - r) + (L.map (fun x => x.2.1)).sum := by
    congr 1; rw [← Fin.sum_univ_getElem (L.map (fun x => x.2.1))]
    exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => by simp [f]
  let US := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUS : US ∈ Matrix.unitaryGroup (Fin d) ℂ := hS.isHermitian.eigenvectorUnitary.2
  let bEnd := US * Matrix.diagonal (fun i => ((if hS.isHermitian.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) * star US
  have hsum_f_eq : ∑ i : Fin m, ((f i).trace).re = (L.map (fun x => (x.2.1.trace).re)).sum := by
    rw [← Fin.sum_univ_getElem (L.map (fun x => (x.2.1.trace).re))]
    exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => by simp [f]
  have hpot_le : ∑ i : Fin d, (1 - (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹) ≤ (d : ℝ) := by
    have hSeig : ∀ i, 0 ≤ hS.isHermitian.eigenvalues i := hS.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hS
    calc _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have : 0 ≤ (1 + 4 * hS.isHermitian.eigenvalues i)⁻¹ := by positivity [hSeig i]
            linarith
      _ = (d : ℝ) := by simp
  have hsum_f_le : (∑ i : Fin m, ((f i).trace).re) / (d : ℝ) ≤ 8 / 3 := by
    rw [div_le_iff₀ hd', hsum_f_eq]; linarith
  have hsum_p_le : (∑ i : Fin m, ((p i).trace).re) / (d : ℝ) ≤ 8 := by
    have h1 : (1 / 3 : ℝ) * ∑ i : Fin m, ((p i).trace).re ≤ ∑ i : Fin m, ((f i).trace).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hmem (L[i.1]'i.2) (List.getElem_mem _)).2.2.2.1
    rw [div_le_iff₀ hd'] at hsum_f_le ⊢; linarith
  have hSi_eq : ∀ i : Fin m,
      (1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j =
      (1 - r) + ((L.take i.1).map (fun x => x.2.1)).sum := fun i => by
    congr 1
    rw [← Fin.sum_univ_getElem ((L.take i.1).map (fun x => x.2.1))]
    have hi_lt : i.1 < L.length := i.2
    have hlen : ((L.take i.1).map (fun x => x.2.1)).length = i.1 := by
      simp [List.length_take]; omega
    let e : {j : Fin m // j.1 < i.1} ≃ Fin ((L.take i.1).map (fun x => x.2.1)).length :=
      { toFun := fun j => ⟨j.1.1, by omega⟩
        invFun := fun k => ⟨⟨k.1, lt_trans (Nat.lt_of_lt_of_eq k.2 hlen) hi_lt⟩,
          Nat.lt_of_lt_of_eq k.2 hlen⟩
        left_inv := fun j => by ext; rfl
        right_inv := fun k => by ext; rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun j : Fin m => j.1 < i.1)) f]
    let e0 : {j // j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1)} ≃ {j : Fin m // j.1 < i.1} :=
      Equiv.subtypeEquivRight (fun j => by simp)
    exact Fintype.sum_equiv (e0.trans e) _ _ fun j => by simp [e0, e, f]
  refine ⟨m, p, f, b, bEnd,
    fun i => (hmem (L[i.1]'i.2) (List.getElem_mem _)).1,
    fun i => (hmem (L[i.1]'i.2) (List.getElem_mem _)).2.1,
    fun i => (hmem (L[i.1]'i.2) (List.getElem_mem _)).2.2.1,
    udiag_indicator_proj hUS _,
    fun i => ⟨(hmem (L[i.1]'i.2) (List.getElem_mem _)).2.2.2.1, (hmem (L[i.1]'i.2) (List.getElem_mem _)).2.2.2.2.1⟩,
    fun i => (hmem (L[i.1]'i.2) (List.getElem_mem _)).2.2.2.2.2,
    hsum_p_le, hsum_f_le,
    fun i => by dsimp only; rw [hSi_eq i]; exact (hprev i.1 i.2).1,
    fun i => (hprev i.1 i.2).2,
    fun hSm => (specFn_indep_diag hSm hUS hS.isHermitian.eigenvalues
      (by rw [hSm_eq, specFn_id]) (fun t => if t ≤ κ0 / 512 then 1 else 0)).symm,
    fun q hq hqb => hstop hS.isHermitian q hq hqb⟩


lemma step2_orthogonalize {d m : ℕ} (hd : 0 < d) {ι : Type} [Fintype ι] [Nonempty ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ) {κ0 α C2 C3 : ℝ}
    (hκ0 : 0 < κ0) (hκ1 : κ0 ≤ 1) (hα0 : 0 < α) (hα_small : α ≤ 1 / 3)
    (hC2 : 0 < C2) (hC3 : 0 < C3)
    (hH2 : ∀ (d m : ℕ), 0 < d → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
      (u : ι → Matrix.unitaryGroup (Fin d) ℂ)
      (e : Matrix (Fin d) (Fin d) ℂ) (f : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (pLow : Matrix (Fin d) (Fin d) ℂ) (γ : ℝ),
      0 < γ → γ ≤ 1 / 4 →
      (star e = e ∧ e * e = e) →
      (∀ i, star (f i) = f i ∧ f i * f i = f i) →
      (star pLow = pLow ∧ pLow * pLow = pLow) →
      let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
        (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
          ∑ a : ι, ∑ r, ∑ c, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r c‖ ^ 2
      let S : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
        (1 - e) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j
      let Sm : Matrix (Fin d) (Fin d) ℂ := (1 - e) + ∑ j : Fin m, f j
      (((1 - e).trace).re + ∑ i, ((f i).trace).re) / (d : ℝ) ≤ 3 →
      E (1 - e) + ∑ i, E (f i) ≤ γ ^ 16 →
      (Sm - (γ : ℂ) • (1 - pLow)).PosSemidef →
      ∃ (q : Fin m → Matrix (Fin d) (Fin d) ℂ) (R : Matrix (Fin d) (Fin d) ℂ),
        (∀ i, star (q i) = q i ∧ q i * q i = q i) ∧
        (∀ i, ((q i).trace).re ≤ ((f i).trace).re) ∧
        (∑ i, E (q i) ≤ C2 * γ ^ 2) ∧
        (∑ i, ((S i * S i * q i).trace).re / (d : ℝ) ≤ 3 * γ) ∧
        R.PosSemidef ∧
        (R - (1 - ∑ i, q i)).PosSemidef ∧
        (R.trace).re / (d : ℝ) ≤ (((1 - e).trace).re + (pLow.trace).re) / (d : ℝ) + 7 * γ)
    (hH3 : ∀ (d m : ℕ), 0 < d → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
      (u : ι → Matrix.unitaryGroup (Fin d) ℂ)
      (q : Fin m → Matrix (Fin d) (Fin d) ℂ) (R : Matrix (Fin d) (Fin d) ℂ) (s : ℝ),
      0 < s → s ≤ Real.exp (-16) →
      (∀ i, star (q i) = q i ∧ q i * q i = q i) →
      R.PosSemidef →
      (R - (1 - ∑ i, q i)).PosSemidef →
      (∑ i, ((q i).trace).re) / (d : ℝ) ≤ 3 →
      let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
        (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
          ∑ a : ι, ∑ r, ∑ c, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r c‖ ^ 2
      (∑ i, E (q i) ≤ s) →
      ∃ V : Fin m → Matrix (Fin d) (Fin d) ℂ,
        (∀ i, (star (V i) * V i) * (star (V i) * V i) = star (V i) * V i) ∧
        (∀ i, (V i * star (V i)) * (V i * star (V i)) = V i * star (V i)) ∧
        (∀ i j, i ≠ j → (star (V i) * V i) * (star (V j) * V j) = 0) ∧
        (∀ i, (V i * star (V i)) * q i = V i * star (V i)) ∧
        (∑ i, E (V i) ≤ C3 / Real.sqrt (Real.log (1 / s))) ∧
        ((1 - ∑ i, star (V i) * V i).trace).re / (d : ℝ) ≤
          (R.trace).re / (d : ℝ) + C3 / Real.sqrt (Real.log (1 / s)))
    {r : Matrix (Fin d) (Fin d) ℂ} (hr : star r = r ∧ r * r = r)
    (hr_tr : ((1 - r).trace).re / (d : ℝ) ≤ α)
    (p f b : Fin m → Matrix (Fin d) (Fin d) ℂ) (bEnd : Matrix (Fin d) (Fin d) ℂ)
    (hf : ∀ i, star (f i) = f i ∧ f i * f i = f i)
    (hf_le : ∀ i, ((f i).trace).re ≤ (5 / 3 : ℝ) * ((p i).trace).re)
    (hf_E : ∀ i, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
        α * (((p i).trace).re / (d : ℝ)))
    (hp_sum : (∑ i, ((p i).trace).re) / (d : ℝ) ≤ 8)
    (hf_sum : (∑ i, ((f i).trace).re) / (d : ℝ) ≤ 8 / 3)
    (hb_dom : ∀ i : Fin m,
      let Si := (1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j
      ((((512 / κ0) ^ 2 : ℝ) : ℂ) • (Si * Si) - (1 - b i)).PosSemidef)
    (hbEnd_eq : ∀ (hSm : ((1 - r) + ∑ i, f i).IsHermitian),
      bEnd = (hSm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => ((if hSm.eigenvalues i ≤ κ0 / 512 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
        star (hSm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))
    (hstop : ∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * bEnd = q →
      (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤
        (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
          ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * q - q * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2)
    (hγ_le1 : Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * α)))) ≤ 1 / 4)
    (hγ_le2 : Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * α)))) ≤ κ0 / 1024)
    (hs_le : C2 * (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * α))))) ^ 2 ≤ Real.exp (-16)) :
    let γ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * α))))
    let s := C2 * γ ^ 2
    let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
      (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2
    ∃ V : Fin m → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, (star (V i) * V i) * (star (V i) * V i) = star (V i) * V i) ∧
      (∀ i, (V i * star (V i)) * (V i * star (V i)) = V i * star (V i)) ∧
      (∀ i j, i ≠ j → (star (V i) * V i) * (star (V j) * V j) = 0) ∧
      (∀ i, ((star (V i) * V i).trace).re ≤ (5 / 3 : ℝ) * ((p i).trace).re) ∧
      (∑ i, E (V i) ≤ C3 / Real.sqrt (Real.log (1 / s))) ∧
      (((1 - ∑ i, star (V i) * V i).trace).re / (d : ℝ) ≤
        α + (128 / (κ0 * (Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024)))) * Real.sqrt (18 * α) +
        7 * γ + C3 / Real.sqrt (Real.log (1 / s))) ∧
      (∑ i, (((1 - b i) * (V i * star (V i))).trace).re / (d : ℝ) ≤ (512 / κ0) ^ 2 * (3 * γ)) := by
  intro γ s E
  have _ := hC3
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hι' : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ16 : γ ^ 16 = 9 * α := by
    have h1 : (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * α))))) ^ 2 =
        Real.sqrt (Real.sqrt (Real.sqrt (9 * α))) := Real.sq_sqrt (by positivity)
    have h2 : (Real.sqrt (Real.sqrt (Real.sqrt (9 * α)))) ^ 2 =
        Real.sqrt (Real.sqrt (9 * α)) := Real.sq_sqrt (by positivity)
    have h3 : (Real.sqrt (Real.sqrt (9 * α))) ^ 2 = Real.sqrt (9 * α) := Real.sq_sqrt (by positivity)
    have h4 : (Real.sqrt (9 * α)) ^ 2 = 9 * α := Real.sq_sqrt (by positivity)
    calc γ ^ 16 = (((γ ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = 9 * α := by dsimp only [γ]; rw [h1, h2, h3, h4]
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hE1r : E (1 - r) ≤ ((1 - r).trace).re / (d : ℝ) := by
    have hr1 := proj_one_sub_r hr
    have hterm : ∀ a : ι, ∑ r1, ∑ c1,
        ‖((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - r) - (1 - r) * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
        2 * ((1 - r).trace).re := fun a => by
      obtain ⟨hoff, hcomm, hdiag⟩ := proj_unitary_offdiag_eq_r hr1 (u a).2
      have hnn : 0 ≤ ∑ r1, ∑ c1, ‖((1 - r) * (u a : Matrix (Fin d) (Fin d) ℂ) * (1 - r)) r1 c1‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [proj_ss_eq_re_trace_r hr1] at hdiag; linarith
    dsimp only [E]
    calc (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) * ∑ a : ι, _
        ≤ (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) * ∑ _a : ι, (2 * ((1 - r).trace).re) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)
      _ = (1 / 2) * (((1 - r).trace).re / (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hι'.ne', hd'.ne']; ring
      _ ≤ ((1 - r).trace).re / (d : ℝ) := by
          have hnn : 0 ≤ ((1 - r).trace).re / (d : ℝ) :=
            div_nonneg (posSemidef_re_trace_nonneg_r (proj_posSemidef_r hr1)) hd'.le
          linarith
  have hE_tot : E (1 - r) + ∑ i, E (f i) ≤ 9 * α := by
    have h1 : ∑ i, E (f i) ≤ 8 * α := by
      calc ∑ i, E (f i) ≤ ∑ i, α * (((p i).trace).re / (d : ℝ)) := Finset.sum_le_sum fun i _ => hf_E i
        _ = α * ((∑ i, ((p i).trace).re) / (d : ℝ)) := by rw [← Finset.mul_sum, Finset.sum_div]
        _ ≤ α * 8 := mul_le_mul_of_nonneg_left hp_sum hα0.le
        _ = 8 * α := by ring
    linarith
  let Sm : Matrix (Fin d) (Fin d) ℂ := (1 - r) + ∑ i : Fin m, f i
  have hSm_psd : Sm.PosSemidef := by
    have hsum : (∑ i : Fin m, f i).PosSemidef := by
      have : ∀ t : Finset (Fin m), (∑ i ∈ t, f i).PosSemidef := fun t => by
        classical
        induction t using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert a t ha ih => rw [Finset.sum_insert ha]; exact (proj_posSemidef_r (hf a)).add ih
      exact this Finset.univ
    exact (proj_posSemidef_r (proj_one_sub_r hr)).add hsum
  have hSm : Sm.IsHermitian := hSm_psd.isHermitian
  have hSm_eig_nn : ∀ i, 0 ≤ hSm.eigenvalues i := hSm.posSemidef_iff_eigenvalues_nonneg.1 hSm_psd
  let USm := (hSm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUSm : USm ∈ Matrix.unitaryGroup (Fin d) ℂ := hSm.eigenvectorUnitary.2
  let Ssqrt := USm * Matrix.diagonal (fun i => (Real.sqrt (hSm.eigenvalues i) : ℂ)) * star USm
  have hSsqrt_herm : Ssqrt.IsHermitian := udiag_isHermitian USm _
  have hE_sqrt : E Ssqrt ≤ 18 * α := by
    let g : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ := Fin.cons (1 - r) f
    have hg : ∀ k, star (g k) = g k ∧ g k * g k = g k := fun k =>
      Fin.cases (proj_one_sub_r hr) hf k
    have hSg_eq : ∑ k : Fin (m + 1), g k = Sm := by
      dsimp only [g, Sm]; rw [Fin.sum_univ_succ]; rfl
    have hay := energy_sqrt_sum_proj_r u g hg
    have hSg_herm : (∑ k : Fin (m + 1), g k).IsHermitian := by rw [hSg_eq]; exact hSm
    have hSsqrt_eq : (hSg_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (Real.sqrt (hSg_herm.eigenvalues i) : ℂ)) *
        star (hSg_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = Ssqrt :=
      specFn_indep_diag hSg_herm hUSm hSm.eigenvalues (by rw [hSg_eq, specFn_id Sm hSm]) Real.sqrt
    have hterm : ∀ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * Ssqrt - Ssqrt * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
        2 * (∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - r) - (1 - r) * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
          ∑ i : Fin m, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) := by
      intro a
      have ha := hay a
      have h1 : (∑ k : Fin (m + 1), ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * g k - g k * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) =
          (∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - r) - (1 - r) * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) +
          ∑ i : Fin m, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 := by
        rw [Fin.sum_univ_succ]; rfl
      rw [hSsqrt_eq, h1] at ha; exact ha
    have hE_le2 : E Ssqrt ≤ 2 * (E (1 - r) + ∑ i, E (f i)) := by
      dsimp only [E]
      calc (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) * ∑ a : ι, _
          ≤ (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) * ∑ a : ι,
              2 * ((∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - r) - (1 - r) * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) +
                ∑ i : Fin m, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)
        _ = 2 * ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) * ∑ a : ι, ∑ r1, ∑ c1,
              ‖((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - r) - (1 - r) * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
            ∑ i : Fin m, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) * ∑ a : ι, ∑ r1, ∑ c1,
              ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) := by
            have hswap : ∑ a : ι, ∑ i : Fin m, ∑ r1, ∑ c1,
                ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 =
                ∑ i : Fin m, ∑ a : ι, ∑ r1, ∑ c1,
                ‖((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 :=
              Finset.sum_comm
            rw [← Finset.mul_sum, Finset.sum_add_distrib, hswap, ← Finset.mul_sum]; ring
    linarith
  have hgap_int : Real.sqrt (κ0 / 1024) < Real.sqrt (κ0 / 512) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  obtain ⟨θ, ⟨hθ_lo, hθ_hi⟩, hθ_ne, hθ_E⟩ :=
    spectral_coarea_single_r (u := fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) (fun a => (u a).2)
      hSsqrt_herm hgap_int
  simp only [Fintype.card_fin] at hθ_E
  let qHi := (hSsqrt_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((if θ ≤ hSsqrt_herm.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) *
    star (hSsqrt_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hqHi_eq : qHi = USm * Matrix.diagonal (fun i => ((if θ ≤ Real.sqrt (hSm.eigenvalues i) then (1 : ℝ) else 0 : ℝ) : ℂ)) * star USm :=
    specFn_indep_diag hSsqrt_herm hUSm (fun i => Real.sqrt (hSm.eigenvalues i)) rfl (fun t => if θ ≤ t then 1 else 0)
  let pLow := 1 - qHi
  have hpLow_eq : pLow = USm * Matrix.diagonal (fun i => ((if θ ≤ Real.sqrt (hSm.eigenvalues i) then (0 : ℝ) else 1 : ℝ) : ℂ)) * star USm := by
    dsimp only [pLow]; rw [hqHi_eq, show (1 : Matrix (Fin d) (Fin d) ℂ) = USm * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * star USm from by
      rw [udiag_const hUSm]; simp, udiag_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1; split_ifs <;> ring
    · simp [hij]
  have hpLow : star pLow = pLow ∧ pLow * pLow = pLow :=
    proj_one_sub_r (udiag_indicator_proj hSsqrt_herm.eigenvectorUnitary.2 _)
  have hEpLow : E pLow ≤ Real.sqrt (18 * α) / (2 * (Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024))) := by
    have hE_eq : E pLow = E qHi := by
      dsimp only [E, pLow]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      have hc : (u a : Matrix (Fin d) (Fin d) ℂ) * (1 - qHi) - (1 - qHi) * (u a : Matrix (Fin d) (Fin d) ℂ) =
          -((u a : Matrix (Fin d) (Fin d) ℂ) * qHi - qHi * (u a : Matrix (Fin d) (Fin d) ℂ)) := by
        rw [mul_sub, sub_mul, mul_one, one_mul]; abel
      rw [hc]; simp only [Matrix.neg_apply, norm_neg]
    rw [hE_eq]
    have hnum : Real.sqrt (E Ssqrt) ≤ Real.sqrt (18 * α) := Real.sqrt_le_sqrt hE_sqrt
    exact hθ_E.trans (div_le_div_of_nonneg_right hnum (by linarith))
  have hpLow_bEnd : pLow * bEnd = pLow := by
    rw [hbEnd_eq hSm, hpLow_eq, udiag_mul hUSm]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
      by_cases h1 : θ ≤ Real.sqrt (hSm.eigenvalues i)
      · rw [if_pos h1, zero_mul]
      · have hlt : Real.sqrt (hSm.eigenvalues i) < θ := not_le.1 h1
        have hlt2 : Real.sqrt (hSm.eigenvalues i) < Real.sqrt (κ0 / 512) := hlt.trans hθ_hi
        have hle : hSm.eigenvalues i ≤ κ0 / 512 := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt2.le 2
          rwa [Real.sq_sqrt (hSm_eig_nn i), Real.sq_sqrt (by positivity)] at hsq
        rw [if_neg h1, if_pos hle, mul_one]
    · simp [hij]
  have hpLow_tr : (pLow.trace).re / (d : ℝ) ≤
      (128 / (κ0 * (Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024)))) * Real.sqrt (18 * α) := by
    have h1 := (hstop pLow hpLow hpLow_bEnd).trans hEpLow
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 256 / κ0)
    have hL : (256 / κ0) * ((κ0 / 256) * ((pLow.trace).re / (d : ℝ))) = (pLow.trace).re / (d : ℝ) := by
      field_simp [hκ0.ne']
    have hR : (256 / κ0) * (Real.sqrt (18 * α) / (2 * (Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024)))) =
        (128 / (κ0 * (Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024)))) * Real.sqrt (18 * α) := by
      have hdiff : Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024) ≠ 0 := (sub_pos.2 hgap_int).ne'
      field_simp [hκ0.ne', hdiff]; ring
    linarith
  have hSm_low : (Sm - (γ : ℂ) • (1 - pLow)).PosSemidef := by
    have h1p : 1 - pLow = qHi := by dsimp only [pLow]; abel
    rw [h1p, hqHi_eq]
    conv => arg 1; arg 1; rw [← specFn_id Sm hSm]
    rw [udiag_smul, udiag_sub]
    refine udiag_posSemidef USm _ fun i => ?_
    split_ifs with hi
    · rw [mul_one]
      have hge1 : Real.sqrt (κ0 / 1024) ≤ Real.sqrt (hSm.eigenvalues i) := hθ_lo.le.trans hi
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge1 2
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (hSm_eig_nn i)] at hsq
      linarith
    · rw [mul_zero, sub_zero]; exact hSm_eig_nn i
  have htr3 : (((1 - r).trace).re + ∑ i, ((f i).trace).re) / (d : ℝ) ≤ 3 := by
    rw [add_div]; linarith
  obtain ⟨q, R, hq, hq_le, hq_E, hq_S2, hR_psd, hR_ge, hR_tr⟩ :=
    hH2 d m hd ι u r f pLow γ hγ_pos hγ_le1 hr hf hpLow htr3 (by linarith) hSm_low
  have hq_sum3 : (∑ i, ((q i).trace).re) / (d : ℝ) ≤ 3 := by
    have h1 : (∑ i, ((q i).trace).re) / (d : ℝ) ≤ (∑ i, ((f i).trace).re) / (d : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hq_le i) hd'.le
    linarith
  obtain ⟨V, hV_P, hV_Q, hV_orth, hV_range, hV_E, hV_P0⟩ :=
    hH3 d m hd ι u q R s hs_pos hs_le hq hR_psd hR_ge hq_sum3 hq_E
  refine ⟨V, hV_P, hV_Q, hV_orth, ?_, hV_E, ?_, ?_⟩
  · intro i
    have hQi_proj : star (V i * star (V i)) = V i * star (V i) ∧ (V i * star (V i)) * (V i * star (V i)) = V i * star (V i) :=
      ⟨by rw [star_mul, star_star], hV_Q i⟩
    have htr_eq : ((star (V i) * V i).trace).re = ((V i * star (V i)).trace).re := by
      rw [Matrix.trace_mul_comm]
    have hle_qi : ((V i * star (V i)).trace).re ≤ ((q i).trace).re := by
      have hsub := proj_posSemidef_r (proj_sub_isProj_r hQi_proj (hq i) (hV_range i))
      have h := posSemidef_re_trace_nonneg_r hsub
      rw [Matrix.trace_sub, Complex.sub_re] at h; linarith
    linarith [hq_le i, hf_le i]
  · calc ((1 - ∑ i, star (V i) * V i).trace).re / (d : ℝ)
        ≤ (R.trace).re / (d : ℝ) + C3 / Real.sqrt (Real.log (1 / s)) := hV_P0
      _ ≤ (((1 - r).trace).re + (pLow.trace).re) / (d : ℝ) + 7 * γ + C3 / Real.sqrt (Real.log (1 / s)) := by
          linarith
      _ = ((1 - r).trace).re / (d : ℝ) + (pLow.trace).re / (d : ℝ) + 7 * γ + C3 / Real.sqrt (Real.log (1 / s)) := by
          rw [add_div]
      _ ≤ _ := by linarith
  · calc ∑ i, (((1 - b i) * (V i * star (V i))).trace).re / (d : ℝ)
        ≤ ∑ i, ((((512 / κ0) ^ 2 : ℝ) * (((((1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j) *
            ((1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j)) * q i).trace).re) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ hd'.le
          let Si := (1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j
          have hQi_proj : star (V i * star (V i)) = V i * star (V i) ∧ (V i * star (V i)) * (V i * star (V i)) = V i * star (V i) :=
            ⟨by rw [star_mul, star_star], hV_Q i⟩
          have h1 : (((1 - b i) * (V i * star (V i))).trace).re ≤
              (((((512 / κ0) ^ 2 : ℝ) : ℂ) • (Si * Si) * (V i * star (V i))).trace).re := by
            rw [Matrix.trace_mul_comm (1 - b i), Matrix.trace_mul_comm _ (V i * star (V i))]
            exact posSemidef_trace_mul_le_r (proj_posSemidef_r hQi_proj) (hb_dom i)
          have hSi_sa : Siᴴ = Si := by
            change star Si = Si; dsimp only [Si]; rw [star_add, (proj_one_sub_r hr).1, star_sum]
            congr 1; exact Finset.sum_congr rfl fun j _ => (hf j).1
          have hSi2_psd : (Si * Si).PosSemidef := by
            have h := posSemidef_conjTranspose_mul_self_r Si; rwa [hSi_sa] at h
          have h2 : (((Si * Si) * (V i * star (V i))).trace).re ≤ (((Si * Si) * q i).trace).re :=
            posSemidef_trace_mul_le_r hSi2_psd (proj_posSemidef_r (proj_sub_isProj_r hQi_proj (hq i) (hV_range i)))
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (512 / κ0) ^ 2 * ∑ i, ((((1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j) *
            ((1 - r) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j) * q i).trace).re / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]
      _ ≤ (512 / κ0) ^ 2 * (3 * γ) := mul_le_mul_of_nonneg_left hq_S2 (by positivity)

set_option maxHeartbeats 600000 in
lemma step3_block_and_prune {d m : ℕ} (hd : 0 < d) {ι : Type} [Fintype ι] [Nonempty ι]
    (u : ι → Matrix.unitaryGroup (Fin d) ℂ) {κ0 : ℝ} (hκ0 : 0 < κ0) (hκ1 : κ0 ≤ 1)
    (hH4 : ∀ (d m : ℕ), 0 < d → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
      (w : ι → Matrix.unitaryGroup (Fin d) ℂ)
      (P0 : Matrix (Fin d) (Fin d) ℂ) (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (κ' : ℝ) (ξ : Fin m → ℝ),
      0 < κ' → κ' < 1 → (∀ i, 0 ≤ ξ i) →
      (star P0 = P0 ∧ P0 * P0 = P0) →
      (∀ i, star (P i) = P i ∧ P i * P i = P i) →
      (∀ i, P0 * P i = 0) →
      (∀ i j, i ≠ j → P i * P j = 0) →
      (P0 + ∑ i, P i = 1) →
      (∀ a, (w a : Matrix _ _ ℂ) * P0 = P0 * (w a : Matrix _ _ ℂ)) →
      (∀ a i, (w a : Matrix _ _ ℂ) * P i = P i * (w a : Matrix _ _ ℂ)) →
      let q := fun (y : Matrix (Fin d) (Fin d) ℂ) => (∑ r, ∑ c, ‖y r c‖ ^ 2) / (d : ℝ)
      let E := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
        (1 / (4 * (Fintype.card ι : ℝ))) * ∑ a : ι, q ((w a : Matrix _ _ ℂ) * y - y * (w a : Matrix _ _ ℂ))
      (∀ i (p : Matrix (Fin d) (Fin d) ℂ), star p = p → p * p = p → p * P i = p →
        2 * (p.trace).re ≤ ((P i).trace).re → κ' * ((p.trace).re / (d : ℝ)) - ξ i ≤ E p) →
      ∃ (e : Fin m → Matrix (Fin d) (Fin d) ℂ)
        (v : Bool → ι → Matrix.unitaryGroup (Fin d) ℂ),
        let e0 := (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, e i
        (∀ i, star (e i) = e i ∧ e i * e i = e i ∧ e i * P i = e i) ∧
        (∀ b a i, (v b a : Matrix _ _ ℂ) * e i = e i * (v b a : Matrix _ _ ℂ)) ∧
        (∀ b a, (v b a : Matrix _ _ ℂ) * e0 = e0) ∧
        (e0.trace).re / (d : ℝ) ≤ (P0.trace).re / (d : ℝ) + 16 * (∑ i, ξ i) / κ' ∧
        (∑ b : Bool, ∑ a : ι, q ((v b a : Matrix _ _ ℂ) - (w a : Matrix _ _ ℂ))) ≤
          2 * (Fintype.card ι : ℝ) * (∑ i, ξ i) +
          8 * (Fintype.card ι : ℝ) * ((e0.trace).re / (d : ℝ)) ∧
        ∀ i, e i ≠ 0 → ∀ x : Matrix (Fin d) (Fin d) ℂ, e i * x * e i = x →
          (κ' ^ 2 / 256) * q (x - (x.trace / (e i).trace) • e i) ≤
            (1 / (8 * (Fintype.card ι : ℝ))) *
              ∑ b : Bool, ∑ a : ι, q ((v b a : Matrix _ _ ℂ) * x - x * (v b a : Matrix _ _ ℂ)))
    (p1 b V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hp1 : ∀ i, star (p1 i) = p1 i ∧ p1 i * p1 i = p1 i ∧ p1 i ≠ 0)
    (hb : ∀ i, star (b i) = b i ∧ b i * b i = b i)
    (hmin : ∀ i : Fin m, ∀ q : Matrix (Fin d) (Fin d) ℂ, (star q = q ∧ q * q = q) → q * b i = q →
      (q.trace).re < ((p1 i).trace).re →
      (κ0 / 256) * ((q.trace).re / (d : ℝ)) ≤
        (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
          ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * q - q * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2)
    (hV_P : ∀ i, (star (V i) * V i) * (star (V i) * V i) = star (V i) * V i)
    (hV_Q : ∀ i, (V i * star (V i)) * (V i * star (V i)) = V i * star (V i))
    (hV_orth : ∀ i j, i ≠ j → (star (V i) * V i) * (star (V j) * V j) = 0)
    (hP_tr : ∀ i, ((star (V i) * V i).trace).re ≤ (5 / 3 : ℝ) * ((p1 i).trace).re)
    {errE errP0 errB : ℝ}
    (hE_sum : ∑ i, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤ errE)
    (hP0_tr : ((1 - ∑ i, star (V i) * V i).trace).re / (d : ℝ) ≤ errP0)
    (hB_sum : ∑ i, (((1 - b i) * (V i * star (V i))).trace).re / (d : ℝ) ≤ errB) :
    let q := fun (y : Matrix (Fin d) (Fin d) ℂ) => (∑ r1, ∑ c1, ‖y r1 c1‖ ^ 2) / (d : ℝ)
    let h := (Fintype.card ι : ℝ)
    let κ' := κ0 / 4608
    ∃ (m' : ℕ) (e' : Fin m' → Matrix (Fin d) (Fin d) ℂ)
      (v : Bool → ι → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ i, star (e' i) = e' i ∧ e' i * e' i = e' i ∧ e' i ≠ 0) ∧
      (∀ i j, i ≠ j → e' i * e' j = 0) ∧
      (∑ i, e' i = 1) ∧
      (∀ b0 a i, (v b0 a : Matrix _ _ ℂ) * e' i = e' i * (v b0 a : Matrix _ _ ℂ)) ∧
      (∀ b0 a, q ((v b0 a : Matrix _ _ ℂ) - (u a : Matrix _ _ ℂ)) ≤
        24 * h * errP0 + (4 * h + 256 * h / κ') * (41 * errE + errB) + 32 * h * errE) ∧
      ∀ i (x : Matrix (Fin d) (Fin d) ℂ), e' i * x * e' i = x →
        (κ' ^ 2 / 256) * q (x - (x.trace / (e' i).trace) • e' i) ≤
          (1 / (8 * h)) *
            ∑ b0 : Bool, ∑ a : ι, q ((v b0 a : Matrix _ _ ℂ) * x - x * (v b0 a : Matrix _ _ ℂ)) := by
  classical
  intro q h κ'
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hι' : (0 : ℝ) < h := Nat.cast_pos.2 Fintype.card_pos
  have hκ'_pos : 0 < κ' := by dsimp only [κ']; positivity
  have hκ'_lt1 : κ' < 1 := by dsimp only [κ']; linarith
  let P : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => star (V i) * V i
  let Q : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => V i * star (V i)
  have hP : ∀ i, star (P i) = P i ∧ P i * P i = P i := fun i => ⟨by dsimp only [P]; rw [star_mul, star_star], hV_P i⟩
  have hQ : ∀ i, star (Q i) = Q i ∧ Q i * Q i = Q i := fun i => ⟨by dsimp only [Q]; rw [star_mul, star_star], hV_Q i⟩
  have hV_op : ∀ i, ∀ v : Fin d → ℂ, ∑ r1, ‖((V i).mulVec v) r1‖ ^ 2 ≤ 1 ^ 2 * ∑ c1, ‖v c1‖ ^ 2 := fun i =>
    opBound_of_conjTranspose_mul_le_r (C := 1) (by
      have h1 := proj_posSemidef_r (proj_one_sub_r (hP i))
      simpa [P, Matrix.star_eq_conjTranspose] using h1)
  have hVs_op : ∀ i, ∀ v : Fin d → ℂ, ∑ r1, ‖((star (V i)).mulVec v) r1‖ ^ 2 ≤ 1 ^ 2 * ∑ c1, ‖v c1‖ ^ 2 := fun i =>
    opBound_conjTranspose_r (by norm_num) (hV_op i)
  let Psum := ∑ i : Fin m, P i
  have hPsum_proj : star Psum = Psum ∧ Psum * Psum = Psum := by
    refine ⟨by dsimp only [Psum]; rw [star_sum]; exact Finset.sum_congr rfl fun i _ => (hP i).1, ?_⟩
    dsimp only [Psum]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hP i).2
    · intro j _ hji; exact hV_orth i j (Ne.symm hji)
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  let P0 := (1 : Matrix (Fin d) (Fin d) ℂ) - Psum
  have hP0 : star P0 = P0 ∧ P0 * P0 = P0 := proj_one_sub_r hPsum_proj
  have hP0_sum : P0 + ∑ i, P i = 1 := by dsimp only [P0, Psum]; abel
  have hP0_orth : ∀ i, P0 * P i = 0 := fun i => by
    have hPi : Psum * P i = P i := by
      dsimp only [Psum]; rw [Finset.sum_mul, Finset.sum_eq_single i]
      · exact (hP i).2
      · intro j _ hji; exact hV_orth j i hji
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    dsimp only [P0]; rw [sub_mul, one_mul, hPi, sub_self]
  have hPi_P0 : ∀ i, P i * P0 = 0 := fun i => by
    have := congrArg star (hP0_orth i)
    rwa [star_mul, hP0.1, (hP i).1, star_zero] at this
  have hcomm_star : ∀ (U : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∀ i, ∑ r1, ∑ c1, ‖(U * star (V i) - star (V i) * U) r1 c1‖ ^ 2 =
           ∑ r1, ∑ c1, ‖(U * V i - V i * U) r1 c1‖ ^ 2 := by
    intro U hU i
    have h1 : star (U * star (V i) - star (V i) * U) = star U * (U * V i - V i * U) * star U := by
      have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
      have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hU
      calc star (U * star (V i) - star (V i) * U)
          = V i * star U - star U * V i := by rw [star_sub, star_mul, star_mul, star_star]
        _ = (star U * U) * V i * star U - star U * V i * (U * star U) := by
            rw [hU1, one_mul, hU2, mul_one]
        _ = star U * (U * V i - V i * U) * star U := by
            rw [mul_sub, sub_mul, ← Matrix.mul_assoc (star U) U (V i), ← Matrix.mul_assoc (star U) (V i) U,
              Matrix.mul_assoc (star U * V i) U (star U)]
    rw [← ss_conjTranspose_r (U * star (V i) - star (V i) * U),
      show (U * star (V i) - star (V i) * U)ᴴ = star (U * star (V i) - star (V i) * U) from rfl,
      h1]
    rw [ss_mul_unitary_r (Unitary.star_mem hU), ss_unitary_mul_r (Unitary.star_mem hU)]
  have hcomm_P_le : ∀ (U : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∀ i, ∑ r1, ∑ c1, ‖(U * P i - P i * U) r1 c1‖ ^ 2 ≤
           4 * ∑ r1, ∑ c1, ‖(U * V i - V i * U) r1 c1‖ ^ 2 := by
    intro U hU i
    have hsplit : U * P i - P i * U =
        (U * star (V i) - star (V i) * U) * V i + star (V i) * (U * V i - V i * U) := by
      dsimp only [P]; rw [sub_mul, mul_sub]; simp only [Matrix.mul_assoc]; abel
    rw [hsplit]
    have h1 := ss_add_le_r ((U * star (V i) - star (V i) * U) * V i) (star (V i) * (U * V i - V i * U))
    have h2 := ss_mul_right_le_r (U * star (V i) - star (V i) * U) (by norm_num) (hV_op i)
    have h3 := ss_mul_left_le_r (hVs_op i) (U * V i - V i * U)
    rw [one_pow, one_mul, hcomm_star U hU i] at h2
    rw [one_pow, one_mul] at h3
    linarith
  -- Construct block-diagonal unitaries w a via unitary_completion_proj_r on each block P i
  have hw_ex : ∀ a : ι, ∃ (W : Matrix.unitaryGroup (Fin d) ℂ),
      (W : Matrix (Fin d) (Fin d) ℂ) * P0 = P0 ∧ P0 * (W : Matrix (Fin d) (Fin d) ℂ) = P0 ∧
      (∀ i, (W : Matrix (Fin d) (Fin d) ℂ) * P i = P i * (W : Matrix (Fin d) (Fin d) ℂ)) ∧
      (∀ i, ∑ r1, ∑ c1, ‖(P i * ((W : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ))) r1 c1‖ ^ 2 ≤
        ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * P i - P i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) ∧
      (∑ r1, ∑ c1, ‖((W : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
        4 * (P0.trace).re + 4 * ∑ i, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) := by
    intro a
    let U := (u a : Matrix (Fin d) (Fin d) ℂ)
    have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := (u a).2
    choose vi hvi_sm hvi_ms hvi_r hvi_l _ hvi_bd using fun i => unitary_completion_proj_r (hP i) hU
    let W := P0 + ∑ i : Fin m, vi i
    have hP0_vi : ∀ i, P0 * vi i = 0 := fun i => by rw [← hvi_l i, ← Matrix.mul_assoc, hP0_orth i, zero_mul]
    have hvi_P0 : ∀ i, vi i * P0 = 0 := fun i => by rw [← hvi_r i, Matrix.mul_assoc, hPi_P0 i, mul_zero]
    have hst_vi_l : ∀ i, P i * star (vi i) = star (vi i) := fun i => by
      have := congrArg star (hvi_r i); rwa [star_mul, (hP i).1] at this
    have hst_vi_r : ∀ i, star (vi i) * P i = star (vi i) := fun i => by
      have := congrArg star (hvi_l i); rwa [star_mul, (hP i).1] at this
    have hvi_Pj : ∀ i j, i ≠ j → vi i * P j = 0 := fun i j hij => by
      rw [← hvi_r i, Matrix.mul_assoc, hV_orth i j hij, mul_zero]
    have hPj_vi : ∀ i j, i ≠ j → P j * vi i = 0 := fun i j hij => by
      rw [← hvi_l i, ← Matrix.mul_assoc, hV_orth j i (Ne.symm hij), zero_mul]
    have hWP0 : W * P0 = P0 := by
      dsimp only [W]; rw [add_mul, hP0.2, Finset.sum_mul, Finset.sum_eq_zero fun i _ => hvi_P0 i, add_zero]
    have hP0W : P0 * W = P0 := by
      dsimp only [W]; rw [mul_add, hP0.2, Finset.mul_sum, Finset.sum_eq_zero fun i _ => hP0_vi i, add_zero]
    have hWPi : ∀ i, W * P i = vi i := fun i => by
      dsimp only [W]; rw [add_mul, hP0_orth i, zero_add, Finset.sum_mul, Finset.sum_eq_single i]
      · exact hvi_r i
      · intro j _ hji; exact hvi_Pj j i hji
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hPiW : ∀ i, P i * W = vi i := fun i => by
      dsimp only [W]; rw [mul_add, hPi_P0 i, zero_add, Finset.mul_sum, Finset.sum_eq_single i]
      · exact hvi_l i
      · intro j _ hji; exact hPj_vi j i hji
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hW_mem : W ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have hstW : star W = P0 + ∑ i : Fin m, star (vi i) := by
        dsimp only [W]; rw [star_add, hP0.1, star_sum]
      change star W * W = 1
      rw [hstW, add_mul, hP0W, Finset.sum_mul]
      have hterm : ∀ i, star (vi i) * W = P i := fun i => by
        rw [← hst_vi_r i, Matrix.mul_assoc, hPiW i, hvi_sm i]
      rw [Finset.sum_congr rfl fun i _ => hterm i]; exact hP0_sum
    have hpyth : ∑ r1, ∑ c1, ‖(W - U) r1 c1‖ ^ 2 =
        (∑ r1, ∑ c1, ‖(P0 * (W - U)) r1 c1‖ ^ 2) +
        ∑ i, ∑ r1, ∑ c1, ‖(P i * (W - U)) r1 c1‖ ^ 2 := by
      have h1 : (W - U)ᴴ * (W - U) =
          (P0 * (W - U))ᴴ * (P0 * (W - U)) + ∑ i, (P i * (W - U))ᴴ * (P i * (W - U)) := by
        have hstep : (W - U)ᴴ * (P0 + ∑ i, P i) * (W - U) =
            (W - U)ᴴ * P0 * (W - U) + ∑ i, (W - U)ᴴ * P i * (W - U) := by
          rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        rw [hP0_sum, mul_one] at hstep
        rw [hstep]; congr 1
        · calc (W - U)ᴴ * P0 * (W - U) = (W - U)ᴴ * (P0 * P0) * (W - U) := by rw [hP0.2]
            _ = (P0 * (W - U))ᴴ * (P0 * (W - U)) := by
                rw [Matrix.conjTranspose_mul, show P0ᴴ = P0 from hP0.1,
                  ← Matrix.mul_assoc (W - U)ᴴ P0 P0, Matrix.mul_assoc ((W - U)ᴴ * P0) P0 (W - U)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          calc (W - U)ᴴ * P i * (W - U) = (W - U)ᴴ * (P i * P i) * (W - U) := by rw [(hP i).2]
            _ = (P i * (W - U))ᴴ * (P i * (W - U)) := by
                rw [Matrix.conjTranspose_mul, show (P i)ᴴ = P i from (hP i).1,
                  ← Matrix.mul_assoc (W - U)ᴴ (P i) (P i), Matrix.mul_assoc ((W - U)ᴴ * P i) (P i) (W - U)]
      have htr := congrArg (fun M => (M.trace).re) h1
      rw [re_trace_conjTranspose_mul_self_r, Matrix.trace_add, Complex.add_re,
        re_trace_conjTranspose_mul_self_r, Matrix.trace_sum, Complex.re_sum] at htr
      rw [htr]; congr 1
      exact Finset.sum_congr rfl fun i _ => re_trace_conjTranspose_mul_self_r _
    have hP0_dist : ∑ r1, ∑ c1, ‖(P0 * (W - U)) r1 c1‖ ^ 2 ≤ 4 * (P0.trace).re := by
      rw [mul_sub, hP0W]
      have h1 := ss_sub_le_r P0 (P0 * U)
      rw [ss_mul_unitary_r hU, proj_ss_eq_re_trace_r hP0] at h1
      linarith
    have hPi_dist : ∀ i, ∑ r1, ∑ c1, ‖(P i * (W - U)) r1 c1‖ ^ 2 ≤
        ∑ r1, ∑ c1, ‖(U * P i - P i * U) r1 c1‖ ^ 2 := fun i => by
      rw [mul_sub, hPiW i]; exact hvi_bd i
    refine ⟨⟨W, hW_mem⟩, hWP0, hP0W, fun i => by rw [hWPi i, hPiW i], hPi_dist, ?_⟩
    rw [hpyth]
    have hsum_le : ∑ i, ∑ r1, ∑ c1, ‖(P i * (W - U)) r1 c1‖ ^ 2 ≤
        4 * ∑ i, ∑ r1, ∑ c1, ‖(U * V i - V i * U) r1 c1‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hPi_dist i).trans (hcomm_P_le U hU i)
    linarith
  choose w hw_P0r hw_P0l hw_Pi hw_Pibd hw_dist using hw_ex
  have hw_P0 : ∀ a, (w a : Matrix _ _ ℂ) * P0 = P0 * (w a : Matrix _ _ ℂ) := fun a => by
    rw [hw_P0r a, hw_P0l a]
  let Eu := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
    (1 / (4 * h * (d : ℝ))) *
      ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2
  let Ew := fun (y : Matrix (Fin d) (Fin d) ℂ) =>
    (1 / (4 * h)) * ∑ a : ι, q ((w a : Matrix _ _ ℂ) * y - y * (w a : Matrix _ _ ℂ))
  have hEw_eq : ∀ y, Ew y = (1 / (4 * h * (d : ℝ))) *
      ∑ a : ι, ∑ r1, ∑ c1, ‖((w a : Matrix (Fin d) (Fin d) ℂ) * y - y * (w a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 := fun y => by
    dsimp only [Ew, q]; rw [← Finset.sum_div]; field_simp [hι'.ne', hd'.ne']
  let ξ : Fin m → ℝ := fun i => 41 * Eu (V i) + (((1 - b i) * Q i).trace).re / (d : ℝ)
  have hξ_nn : ∀ i, 0 ≤ ξ i := fun i => by
    dsimp only [ξ, Eu]
    have h1 : 0 ≤ (1 / (4 * h * (d : ℝ))) *
        ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 := by
      positivity
    have h2 : 0 ≤ (((1 - b i) * Q i).trace).re / (d : ℝ) :=
      div_nonneg (posSemidef_trace_mul_nonneg_r (proj_posSemidef_r (proj_one_sub_r (hb i)))
        (proj_posSemidef_r (hQ i))) hd'.le
    linarith
  have hξ_sum : ∑ i, ξ i ≤ 41 * errE + errB := by
    dsimp only [ξ]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  -- Verify H4 almost-expansion hypothesis
  have hexp : ∀ i (p : Matrix (Fin d) (Fin d) ℂ), star p = p → p * p = p → p * P i = p →
      2 * (p.trace).re ≤ ((P i).trace).re → κ' * ((p.trace).re / (d : ℝ)) - ξ i ≤ Ew p := by
    intro i p hp1_sa hp1_id hpPi hp_half
    have hp : star p = p ∧ p * p = p := ⟨hp1_sa, hp1_id⟩
    have hPip : P i * p = p := proj_le_symm_r hp (hP i) hpPi
    let y := V i * p * star (V i)
    have hy : star y = y ∧ y * y = y := by
      refine ⟨by dsimp only [y]; rw [star_mul (V i * p) (star (V i)), star_star (V i),
                   star_mul (V i) p, hp.1, Matrix.mul_assoc (V i) p (star (V i))], ?_⟩
      dsimp only [y]
      calc V i * p * star (V i) * (V i * p * star (V i))
          = V i * p * (star (V i) * V i) * p * star (V i) := by
              rw [Matrix.mul_assoc (V i * p) (star (V i)) (V i * p * star (V i)),
                ← Matrix.mul_assoc (star (V i)) (V i * p) (star (V i)),
                ← Matrix.mul_assoc (star (V i)) (V i) p,
                ← Matrix.mul_assoc (V i * p) (star (V i) * V i * p) (star (V i)),
                ← Matrix.mul_assoc (V i * p) (star (V i) * V i) p]
        _ = V i * (p * P i) * p * star (V i) := by rw [Matrix.mul_assoc (V i) p (P i)]
        _ = V i * (p * p) * star (V i) := by rw [hpPi, Matrix.mul_assoc (V i) p p]
        _ = V i * p * star (V i) := by rw [hp.2]
    have hy_tr : (y.trace).re = (p.trace).re := by
      dsimp only [y]
      rw [Matrix.trace_mul_comm (V i * p) (star (V i)), ← Matrix.mul_assoc (star (V i)) (V i) p, hPip]
    have hyQ : y * Q i = y := by
      dsimp only [y, Q]
      calc V i * p * star (V i) * (V i * star (V i))
          = V i * p * (star (V i) * V i) * star (V i) := by
              rw [Matrix.mul_assoc (V i * p) (star (V i)), ← Matrix.mul_assoc (star (V i)) (V i),
                ← Matrix.mul_assoc (V i * p) (star (V i) * V i)]
        _ = V i * (p * P i) * star (V i) := by rw [Matrix.mul_assoc (V i) p (P i)]
        _ = V i * p * star (V i) := by rw [hpPi]
    have hy_lt : (y.trace).re < ((p1 i).trace).re := by
      have hp1_pos : (0 : ℝ) < ((p1 i).trace).re := by
        have h1 : 0 ≤ ((p1 i).trace).re :=
          posSemidef_re_trace_nonneg_r (proj_posSemidef_r ⟨(hp1 i).1, (hp1 i).2.1⟩)
        rcases h1.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hss0 : ∑ r1, ∑ c1, ‖p1 i r1 c1‖ ^ 2 = 0 := by
            rw [proj_ss_eq_re_trace_r ⟨(hp1 i).1, (hp1 i).2.1⟩, ← heq]
          exact (hp1 i).2.2 ((ss_eq_zero_iff_r (p1 i)).1 hss0)
      linarith [hP_tr i]
    -- Construct yHat = 1_{[1/2, ∞)}(b i * y * b i)
    let B := b i * y * b i
    have hB : B.IsHermitian := by
      change star (b i * y * b i) = b i * y * b i
      rw [star_mul (b i * y) (b i), (hb i).1, star_mul (b i) y, hy.1, (hb i).1, Matrix.mul_assoc (b i) y (b i)]
    have hB_psd : B.PosSemidef := by
      have h1 := (proj_posSemidef_r hy).conjTranspose_mul_mul_same (b i)
      simpa [B, show (b i)ᴴ = b i from (hb i).1] using h1
    have hB_le1 : ((1 : Matrix (Fin d) (Fin d) ℂ) - B).PosSemidef := by
      have h1 : (b i - B).PosSemidef := by
        have h := (proj_posSemidef_r (proj_one_sub_r hy)).conjTranspose_mul_mul_same (b i)
        rwa [show (b i)ᴴ = b i from (hb i).1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (hb i).2] at h
      have heq : (1 - b i) + (b i - B) = 1 - B := by abel
      rw [← heq]; exact (proj_posSemidef_r (proj_one_sub_r (hb i))).add h1
    have hB_eig_nn : ∀ k, 0 ≤ hB.eigenvalues k := hB.posSemidef_iff_eigenvalues_nonneg.1 hB_psd
    have hB_eig_le1 : ∀ k, hB.eigenvalues k ≤ 1 := fun k =>
      specFn_eig_upper hB (by simpa using hB_le1) k
    let UB := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have hUB : UB ∈ Matrix.unitaryGroup (Fin d) ℂ := hB.eigenvectorUnitary.2
    let yHat := UB * Matrix.diagonal (fun k => ((if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0 : ℝ) : ℂ)) * star UB
    have hyHat : star yHat = yHat ∧ yHat * yHat = yHat := udiag_indicator_proj hUB _
    let Binv := UB * Matrix.diagonal (fun k => ((if 1 / 2 ≤ hB.eigenvalues k then (hB.eigenvalues k)⁻¹ else 0 : ℝ) : ℂ)) * star UB
    have hyHat_fac : yHat = B * Binv := by
      dsimp only [yHat, Binv]
      calc UB * Matrix.diagonal (fun k => ((if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0 : ℝ) : ℂ)) * star UB
          = UB * Matrix.diagonal (fun k => ((hB.eigenvalues k *
              (if 1 / 2 ≤ hB.eigenvalues k then (hB.eigenvalues k)⁻¹ else 0) : ℝ) : ℂ)) * star UB := by
              congr 2; ext r1 c1; by_cases hrc : r1 = c1
              · subst hrc; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
                split_ifs with hk
                · exact (mul_inv_cancel₀ (by linarith)).symm
                · ring
              · simp [hrc]
        _ = (UB * Matrix.diagonal (fun k => (hB.eigenvalues k : ℂ)) * star UB) *
            (UB * Matrix.diagonal (fun k => ((if 1 / 2 ≤ hB.eigenvalues k then (hB.eigenvalues k)⁻¹ else 0 : ℝ) : ℂ)) * star UB) :=
              (udiag_mul hUB _ _).symm
        _ = _ := by rw [specFn_id B hB]
    have hyHat_bi : yHat * b i = yHat := by
      have h1bB : (1 - b i) * B = 0 := by
        have h1bb : (1 - b i) * b i = 0 := by rw [sub_mul, one_mul, (hb i).2, sub_self]
        dsimp only [B]; rw [← Matrix.mul_assoc (1 - b i) (b i * y) (b i),
          ← Matrix.mul_assoc (1 - b i) (b i) y, h1bb, zero_mul, zero_mul]
      have h1by : (1 - b i) * yHat = 0 := by rw [hyHat_fac, ← Matrix.mul_assoc, h1bB, zero_mul]
      have hby : b i * yHat = yHat := by rw [sub_mul, one_mul, sub_eq_zero] at h1by; exact h1by.symm
      have := congrArg star hby; rwa [star_mul, (hb i).1, hyHat.1] at this
    have hbi_yHat : b i * yHat = yHat := proj_le_symm_r hyHat (hb i) hyHat_bi
    have hyHat_tr_le : (yHat.trace).re ≤ (y.trace).re := by
      rw [← proj_finrank_range_r hyHat, ← proj_finrank_range_r hy]
      exact_mod_cast (show Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin yHat)) ≤
          Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin y)) from by
        have hle1 : LinearMap.range (Matrix.mulVecLin yHat) ≤
            LinearMap.range (Matrix.mulVecLin (b i * y)) := by
          rintro _ ⟨v, rfl⟩
          refine ⟨(b i * Binv).mulVec v, ?_⟩
          change (b i * y).mulVec ((b i * Binv).mulVec v) = yHat.mulVec v
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc (b i * y) (b i) Binv, ← hyHat_fac]
        have hmap : LinearMap.range (Matrix.mulVecLin (b i * y)) =
            Submodule.map (Matrix.mulVecLin (b i)) (LinearMap.range (Matrix.mulVecLin y)) := by
          ext w; simp only [LinearMap.mem_range, Submodule.mem_map]
          constructor
          · rintro ⟨v, rfl⟩; exact ⟨y.mulVec v, ⟨v, rfl⟩, by simp [Matrix.mulVec_mulVec]⟩
          · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, by simp [Matrix.mulVec_mulVec]⟩
        calc Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin yHat))
            ≤ Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (b i * y))) := Submodule.finrank_mono hle1
          _ = Module.finrank ℂ (Submodule.map (Matrix.mulVecLin (b i)) (LinearMap.range (Matrix.mulVecLin y))) := by
              rw [hmap]
          _ ≤ Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin y)) := Submodule.finrank_map_le _ _)
    have h1by_le : (((1 - b i) * y).trace).re ≤ (((1 - b i) * Q i).trace).re :=
      posSemidef_trace_mul_le_r (proj_posSemidef_r (proj_one_sub_r (hb i)))
        (proj_posSemidef_r (proj_sub_isProj_r hy (hQ i) hyQ))
    have htrB : (B.trace).re = (y.trace).re - (((1 - b i) * y).trace).re := by
      have h1 : B.trace = (b i * y).trace := by
        dsimp only [B]; rw [Matrix.trace_mul_comm (b i * y) (b i), ← Matrix.mul_assoc (b i) (b i) y, (hb i).2]
      have h2 : y = b i * y + (1 - b i) * y := by rw [sub_mul, one_mul]; abel
      have h3 := congrArg (fun M => (M.trace).re) h2
      rw [Matrix.trace_add, Complex.add_re] at h3
      rw [h1]; linarith
    have htrB2 : ((B - B * B).trace).re ≤ (((1 - b i) * y).trace).re := by
      have heq : (B - B * B).trace = ((y * b i * y) * (1 - b i)).trace := by
        have h1 : (B * B).trace = ((y * b i * y) * b i).trace := by
          dsimp only [B]
          calc (b i * y * b i * (b i * y * b i)).trace
              = (b i * y * (b i * b i) * y * b i).trace := by
                  rw [Matrix.mul_assoc (b i * y) (b i) (b i * y * b i),
                    ← Matrix.mul_assoc (b i) (b i * y) (b i),
                    ← Matrix.mul_assoc (b i) (b i) y,
                    ← Matrix.mul_assoc (b i * y) (b i * b i * y) (b i),
                    ← Matrix.mul_assoc (b i * y) (b i * b i) y]
            _ = (b i * (b i * y * b i * y)).trace := by
                  rw [(hb i).2, Matrix.trace_mul_comm (b i * y * b i * y) (b i)]
            _ = (b i * y * b i * y).trace := by
                  rw [← Matrix.mul_assoc (b i) (b i * y * b i) y, ← Matrix.mul_assoc (b i) (b i * y) (b i),
                    ← Matrix.mul_assoc (b i) (b i) y, (hb i).2]
            _ = (y * (b i * y * b i)).trace := Matrix.trace_mul_comm (b i * y * b i) y
            _ = ((y * b i * y) * b i).trace := by
                  rw [← Matrix.mul_assoc y (b i * y) (b i), ← Matrix.mul_assoc y (b i) y]
        have h2 : B.trace = (y * b i * y).trace := by
          dsimp only [B]
          calc (b i * y * b i).trace = (b i * (b i * y)).trace := Matrix.trace_mul_comm (b i * y) (b i)
            _ = (b i * y).trace := by rw [← Matrix.mul_assoc (b i) (b i) y, (hb i).2]
            _ = (y * b i).trace := Matrix.trace_mul_comm (b i) y
            _ = ((y * y) * b i).trace := by rw [hy.2]
            _ = (y * (y * b i)).trace := by rw [Matrix.mul_assoc y y (b i)]
            _ = (y * b i * y).trace := Matrix.trace_mul_comm y (y * b i)
        rw [Matrix.trace_sub, mul_sub, mul_one, Matrix.trace_sub, h1, h2]
      rw [heq]
      have hsub : (y - y * b i * y).PosSemidef := by
        have h := (proj_posSemidef_r (proj_one_sub_r (hb i))).conjTranspose_mul_mul_same y
        rwa [show yᴴ = y from hy.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hy.2] at h
      have hle := posSemidef_trace_mul_le_r (proj_posSemidef_r (proj_one_sub_r (hb i))) hsub
      rw [Matrix.trace_mul_comm (1 - b i) (y * b i * y)] at hle
      exact hle
    have htr_yyHat : ((y * yHat).trace).re = ((B * yHat).trace).re := by
      have h1 : (y * yHat).trace = (B * yHat).trace := by
        calc (y * yHat).trace = (y * (b i * yHat * b i)).trace := by rw [hbi_yHat, hyHat_bi]
          _ = ((y * (b i * yHat)) * b i).trace := by rw [← Matrix.mul_assoc y (b i * yHat) (b i)]
          _ = (b i * (y * (b i * yHat))).trace := Matrix.trace_mul_comm _ (b i)
          _ = ((b i * y * b i) * yHat).trace := by
                rw [← Matrix.mul_assoc (b i) y (b i * yHat), ← Matrix.mul_assoc (b i * y) (b i) yHat]
      rw [h1]
    have hByHat_eq : ((B * yHat).trace).re =
        ∑ k, hB.eigenvalues k * (if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0) := by
      have h1 : B * yHat = UB * Matrix.diagonal (fun k => ((hB.eigenvalues k *
          (if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0) : ℝ) : ℂ)) * star UB := by
        dsimp only [yHat]; rw [← udiag_mul hUB hB.eigenvalues _, specFn_id B hB]
      rw [h1, udiag_re_trace hUB]
    have hB_tr_eq : (B.trace).re = ∑ k, hB.eigenvalues k := by
      conv_lhs => rw [← specFn_id B hB]
      exact udiag_re_trace hUB _
    have hB2_tr_eq : ((B - B * B).trace).re = ∑ k, (hB.eigenvalues k - hB.eigenvalues k * hB.eigenvalues k) := by
      have h1 : B - B * B = UB * Matrix.diagonal (fun k => ((hB.eigenvalues k - hB.eigenvalues k * hB.eigenvalues k : ℝ) : ℂ)) * star UB := by
        have hB2 : B * B = UB * Matrix.diagonal (fun k => ((hB.eigenvalues k * hB.eigenvalues k : ℝ) : ℂ)) * star UB := by
          rw [← udiag_mul hUB, specFn_id B hB]
        conv_lhs => arg 1; rw [← specFn_id B hB]
        rw [hB2, udiag_sub]
      rw [h1, udiag_re_trace hUB]
    have hyHat_tr_eq : (yHat.trace).re = ∑ k, (if 1 / 2 ≤ hB.eigenvalues k then (1 : ℝ) else 0) :=
      udiag_re_trace hUB _
    have hpoly1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t + (if 1 / 2 ≤ t then (1 : ℝ) else 0) - 2 * (t * (if 1 / 2 ≤ t then (1 : ℝ) else 0)) ≤ 2 * (t - t * t) := by
      intro t h0 h1; split_ifs with hk
      · have : 0 ≤ (1 - t) * (2 * t - 1) := mul_nonneg (by linarith only [h1]) (by linarith only [hk])
        linarith only [this]
      · have hlt : t < 1 / 2 := not_le.1 hk
        have : 0 ≤ t * (1 - 2 * t) := mul_nonneg h0 (by linarith only [hlt])
        linarith only [this]
    have hpoly2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t - (if 1 / 2 ≤ t then (1 : ℝ) else 0) ≤ 2 * (t - t * t) := by
      intro t h0 h1; split_ifs with hk
      · have : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith only [h1])
        linarith only [h1, this]
      · have hlt : t < 1 / 2 := not_le.1 hk
        have : 0 ≤ t * (1 - 2 * t) := mul_nonneg h0 (by linarith only [hlt])
        linarith only [this]
    have hyHat_dist : ∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2 ≤ 3 * (((1 - b i) * Q i).trace).re := by
      have hspec : (B.trace).re + (yHat.trace).re - 2 * ((B * yHat).trace).re ≤ 2 * ((B - B * B).trace).re := by
        rw [hB_tr_eq, hyHat_tr_eq, hByHat_eq, hB2_tr_eq, ← Finset.sum_add_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hpoly1 (hB.eigenvalues k) (hB_eig_nn k) (hB_eig_le1 k)
      rw [proj_dist_sq_r hy hyHat, htr_yyHat]
      linarith
    have hyHat_tr_ge : (y.trace).re - 3 * (((1 - b i) * Q i).trace).re ≤ (yHat.trace).re := by
      have hspec : (B.trace).re - (yHat.trace).re ≤ 2 * ((B - B * B).trace).re := by
        rw [hB_tr_eq, hyHat_tr_eq, hB2_tr_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hpoly2 (hB.eigenvalues k) (hB_eig_nn k) (hB_eig_le1 k)
      linarith
    -- Energy chain: min(yHat) <= Eu(yHat) <= 2 Eu(y) + ... <= 6 Eu(p) + ... <= 18 Ew(p) + ...
    have hstep1 : (κ0 / 256) * ((yHat.trace).re / (d : ℝ)) ≤ Eu yHat :=
      hmin i yHat hyHat hyHat_bi (hyHat_tr_le.trans_lt hy_lt)
    have hstep2 : Eu yHat ≤ 2 * Eu y + 6 * ((((1 - b i) * Q i).trace).re / (d : ℝ)) := by
      have hterm : ∀ a : ι,
          ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * yHat - yHat * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
          2 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
          8 * ∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2 := fun a => by
        let U := (u a : Matrix (Fin d) (Fin d) ℂ)
        have hsp : U * yHat - yHat * U = (U * y - y * U) + ((y - yHat) * U - U * (y - yHat)) := by
          rw [sub_mul, mul_sub]; abel
        rw [hsp]
        have h1 := ss_add_le_r (U * y - y * U) ((y - yHat) * U - U * (y - yHat))
        have h2 := ss_sub_le_r ((y - yHat) * U) (U * (y - yHat))
        rw [ss_mul_unitary_r (u a).2, ss_unitary_mul_r (u a).2] at h2
        linarith
      dsimp only [Eu]
      have hsum : ∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * yHat - yHat * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
          2 * (∑ a : ι, ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) +
          h * (8 * ∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2) := by
        calc ∑ a : ι, _ ≤ ∑ a : ι, (2 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
              8 * ∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2) := Finset.sum_le_sum fun a _ => hterm a
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (4 * h * (d : ℝ)))
      have hcoeff : 1 / (4 * h * (d : ℝ)) * (h * (8 * ∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2)) =
          2 * ((∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2) / (d : ℝ)) := by field_simp [hι'.ne', hd'.ne']; ring
      have hd_le : 2 * ((∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2) / (d : ℝ)) ≤
          6 * ((((1 - b i) * Q i).trace).re / (d : ℝ)) := by
        have := div_le_div_of_nonneg_right hyHat_dist hd'.le; rw [mul_div_assoc] at this; linarith
      calc _ ≤ _ := hmul
        _ = 2 * (1 / (4 * h * (d : ℝ)) * ∑ a : ι, _) + 2 * ((∑ r1, ∑ c1, ‖(y - yHat) r1 c1‖ ^ 2) / (d : ℝ)) := by
            rw [mul_add, hcoeff]; ring
        _ ≤ _ := by linarith
    have hstep3 : Eu y ≤ 4 * Eu p + 6 * Eu (V i) := by
      have hterm : ∀ a : ι,
          ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * y - y * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
          4 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
          6 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 := fun a => by
        let U := (u a : Matrix (Fin d) (Fin d) ℂ)
        have hsp : U * y - y * U =
            (U * V i - V i * U) * (p * star (V i)) +
            V i * (U * p - p * U) * star (V i) +
            (V i * p) * (U * star (V i) - star (V i) * U) := by
          dsimp only [y]; rw [sub_mul, mul_sub, mul_sub, sub_mul]; simp only [Matrix.mul_assoc]; abel
        rw [hsp]
        have h1 := ss_add3_le_r ((U * V i - V i * U) * (p * star (V i)))
          (V i * (U * p - p * U) * star (V i)) ((V i * p) * (U * star (V i) - star (V i) * U))
        have hA := ss_mul_right_le_r (U * V i - V i * U) (by norm_num) (opBound_mul_r (proj_opBound_r hp) (hVs_op i))
        have hB1 := ss_mul_right_le_r (V i * (U * p - p * U)) (by norm_num) (hVs_op i)
        have hB2 := ss_mul_left_le_r (hV_op i) (U * p - p * U)
        have hC := ss_mul_left_le_r (opBound_mul_r (hV_op i) (proj_opBound_r hp)) (U * star (V i) - star (V i) * U)
        rw [mul_one, one_pow, one_mul] at hA hC
        rw [one_pow, one_mul] at hB1 hB2
        rw [hcomm_star U (u a).2 i] at hC
        linarith
      dsimp only [Eu]
      calc (1 / (4 * h * (d : ℝ))) * ∑ a : ι, _
          ≤ (1 / (4 * h * (d : ℝ))) * ∑ a : ι, (4 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
              6 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hstep4 : Eu p ≤ 2 * Ew p + 80 * Eu (V i) := by
      have hterm : ∀ a : ι,
          ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * p - p * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 ≤
          2 * ∑ r1, ∑ c1, ‖((w a : Matrix (Fin d) (Fin d) ℂ) * p - p * (w a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
          80 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 := fun a => by
        let U := (u a : Matrix (Fin d) (Fin d) ℂ)
        let W := (w a : Matrix (Fin d) (Fin d) ℂ)
        have hsp : U * p - p * U =
            (W * p - p * W) + ((U - W) * P i) * p + (-(p * (P i * (U - W)))) := by
          rw [Matrix.mul_assoc (U - W) (P i) p, hPip, ← Matrix.mul_assoc p (P i) (U - W), hpPi,
            sub_mul, mul_sub]; abel
        rw [hsp]
        have h1 := ss_add3_le_r (W * p - p * W) (((U - W) * P i) * p) (-(p * (P i * (U - W))))
        have hneg : ∑ r1, ∑ c1, ‖(-(p * (P i * (U - W)))) r1 c1‖ ^ 2 =
            ∑ r1, ∑ c1, ‖(p * (P i * (U - W))) r1 c1‖ ^ 2 := by simp
        rw [hneg] at h1
        have hL := ss_mul_right_le_r ((U - W) * P i) (by norm_num) (proj_opBound_r hp)
        have hR := ss_mul_left_le_r (proj_opBound_r hp) (P i * (U - W))
        rw [one_pow, one_mul] at hL hR
        have hPbd : ∑ r1, ∑ c1, ‖(P i * (U - W)) r1 c1‖ ^ 2 ≤
            ∑ r1, ∑ c1, ‖(U * P i - P i * U) r1 c1‖ ^ 2 := by
          have hneg2 : P i * (U - W) = -(P i * (W - U)) := by rw [mul_sub, mul_sub]; abel
          rw [hneg2]; simp only [Matrix.neg_apply, norm_neg]; exact hw_Pibd a i
        have hUWP : ∑ r1, ∑ c1, ‖((U - W) * P i) r1 c1‖ ^ 2 ≤
            4 * ∑ r1, ∑ c1, ‖(U * P i - P i * U) r1 c1‖ ^ 2 := by
          have hsp2 : (U - W) * P i = (U * P i - P i * U) + P i * (U - W) := by
            rw [sub_mul, mul_sub, hw_Pi a i]; abel
          rw [hsp2]
          have h2 := ss_add_le_r (U * P i - P i * U) (P i * (U - W))
          linarith
        have hcommP := hcomm_P_le U (u a).2 i
        linarith
      rw [hEw_eq]; dsimp only [Eu]
      calc (1 / (4 * h * (d : ℝ))) * ∑ a : ι, _
          ≤ (1 / (4 * h * (d : ℝ))) * ∑ a : ι, (2 * ∑ r1, ∑ c1, ‖((w a : Matrix (Fin d) (Fin d) ℂ) * p - p * (w a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2 +
              80 * ∑ r1, ∑ c1, ‖((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hB_nn : 0 ≤ (((1 - b i) * Q i).trace).re / (d : ℝ) :=
      div_nonneg (posSemidef_trace_mul_nonneg_r (proj_posSemidef_r (proj_one_sub_r (hb i)))
        (proj_posSemidef_r (hQ i))) hd'.le
    have hE_nn : 0 ≤ Eu (V i) := by dsimp only [Eu]; positivity
    have hp_nn : 0 ≤ (p.trace).re / (d : ℝ) :=
      div_nonneg (posSemidef_re_trace_nonneg_r (proj_posSemidef_r hp)) hd'.le
    have hyHat_div : (p.trace).re / (d : ℝ) - 3 * ((((1 - b i) * Q i).trace).re / (d : ℝ)) ≤ (yHat.trace).re / (d : ℝ) := by
      have := div_le_div_of_nonneg_right hyHat_tr_ge hd'.le
      rw [sub_div, mul_div_assoc, hy_tr] at this; exact this
    have hstep1' : (κ0 / 256) * ((p.trace).re / (d : ℝ)) -
        (3 * κ0 / 256) * ((((1 - b i) * Q i).trace).re / (d : ℝ)) ≤ Eu yHat := by
      have := mul_le_mul_of_nonneg_left hyHat_div (by positivity : (0 : ℝ) ≤ κ0 / 256)
      linarith
    dsimp only [κ', ξ]
    have h18 : (3 * κ0 / 256) * ((((1 - b i) * Q i).trace).re / (d : ℝ)) ≤
        (1 : ℝ) * ((((1 - b i) * Q i).trace).re / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hκ1]) hB_nn
    have hκp : (16 * (κ0 / 4608)) * ((p.trace).re / (d : ℝ)) ≤ (κ0 / 256) * ((p.trace).re / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hκ0]) hp_nn
    linarith only [hstep1', hstep2, hstep3, hstep4, h18, hκp, hB_nn, hE_nn]
  -- Apply H4
  obtain ⟨e, v, he, hv_e, hv_e0, he0_tr, hv_w, hgap_e⟩ :=
    hH4 d m hd ι w P0 P κ' ξ hκ'_pos hκ'_lt1 hξ_nn hP0 hP hP0_orth hV_orth hP0_sum hw_P0 hw_Pi hexp
  let e0 := (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, e i
  have he_orth : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij => by
    have hPj : P j * e j = e j := proj_le_symm_r ⟨(he j).1, (he j).2.1⟩ (hP j) (he j).2.2
    calc e i * e j = (e i * P i) * (P j * e j) := by rw [(he i).2.2, hPj]
      _ = e i * (P i * P j) * e j := by rw [Matrix.mul_assoc (e i) (P i), ← Matrix.mul_assoc (P i) (P j), ← Matrix.mul_assoc (e i) (P i * P j)]
      _ = 0 := by rw [hV_orth i j hij, mul_zero, zero_mul]
  have he_sum_proj : star (∑ i, e i) = ∑ i, e i ∧ (∑ i, e i) * (∑ i, e i) = ∑ i, e i := by
    refine ⟨by rw [star_sum]; exact Finset.sum_congr rfl fun i _ => (he i).1, ?_⟩
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (he i).2.1
    · intro j _ hji; exact he_orth i j (Ne.symm hji)
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have he0_proj : star e0 = e0 ∧ e0 * e0 = e0 := proj_one_sub_r he_sum_proj
  have he0_orth : ∀ i, e0 * e i = 0 := fun i => by
    have h1 : (∑ j, e j) * e i = e i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · exact (he i).2.1
      · intro j _ hji; exact he_orth j i hji
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    dsimp only [e0]; rw [sub_mul, one_mul, h1, sub_self]
  have hei_e0 : ∀ i, e i * e0 = 0 := fun i => by
    have := congrArg star (he0_orth i); rwa [star_mul, he0_proj.1, (he i).1, star_zero] at this
  have he0_v : ∀ b0 a, e0 * (v b0 a : Matrix _ _ ℂ) = e0 := fun b0 a => by
    have h1 := congrArg star (hv_e0 b0 a)
    rw [star_mul, he0_proj.1] at h1
    have h2 := congrArg (· * (v b0 a : Matrix _ _ ℂ)) h1
    rw [Matrix.mul_assoc, Unitary.star_mul_self_of_mem (v b0 a).2, mul_one] at h2
    exact h2.symm
  -- Spectral rank-1 decomposition of e0
  have hE0 : e0.IsHermitian := he0_proj.1
  let U0 := (hE0.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ := hE0.eigenvectorUnitary.2
  let q0 : Fin d → Matrix (Fin d) (Fin d) ℂ := fun k =>
    U0 * Matrix.diagonal (fun j => ((if j = k then (1 : ℝ) else 0 : ℝ) : ℂ)) * star U0
  have hq0_proj : ∀ k, star (q0 k) = q0 k ∧ q0 k * q0 k = q0 k := fun k => udiag_indicator_proj hU0 _
  have hq0_tr : ∀ k, (q0 k).trace = 1 := fun k => by
    dsimp only [q0]
    rw [Matrix.trace_mul_comm (U0 * _) (star U0), ← Matrix.mul_assoc (star U0) U0,
      Unitary.star_mul_self_of_mem hU0, one_mul, Matrix.trace_diagonal]
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hq0_ne : ∀ k, q0 k ≠ 0 := fun k h0 => by
    have := hq0_tr k; rw [h0, Matrix.trace_zero] at this; exact zero_ne_one this
  have hq0_orth : ∀ k l, k ≠ l → q0 k * q0 l = 0 := fun k l hkl => by
    dsimp only [q0]; rw [udiag_mul hU0]
    have h0 : Matrix.diagonal (fun j : Fin d => (((if j = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) : ℝ) : ℂ)) = 0 := by
      ext r1 c1; by_cases hrc : r1 = c1
      · subst hrc; simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.zero_apply]
        split_ifs with h1 h2
        · exfalso; exact hkl (h1.symm.trans h2)
        · simp
        · simp
        · simp
      · simp [hrc]
    rw [h0, mul_zero, zero_mul]
  let S_keep := Finset.univ.filter (fun i : Fin m => e i ≠ 0)
  let S_e0 := Finset.univ.filter (fun k : Fin d => hE0.eigenvalues k = 1)
  have hq0_le_e0 : ∀ k ∈ S_e0, q0 k * e0 = q0 k := fun k hk => by
    have hk1 : hE0.eigenvalues k = 1 := (Finset.mem_filter.1 hk).2
    dsimp only [q0]; conv_lhs => arg 2; rw [← specFn_id e0 hE0]
    rw [udiag_mul hU0]
    congr 2; ext r1 c1; by_cases hrc : r1 = c1
    · subst hrc; simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
      split_ifs with hrk
      · subst hrk; rw [hk1, mul_one]
      · rw [zero_mul]
    · simp [hrc]
  have hq0_sum : ∑ k ∈ S_e0, q0 k = e0 := by
    have hdiag : ∑ k ∈ S_e0, Matrix.diagonal (fun j : Fin d => ((if j = k then (1 : ℝ) else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun j : Fin d => (hE0.eigenvalues j : ℂ)) := by
      ext r1 c1; rw [Matrix.sum_apply]
      by_cases hrc : r1 = c1
      · subst hrc
        simp only [Matrix.diagonal_apply, ↓reduceIte]
        rcases proj_eigenvalues_zero_or_one_r he0_proj r1 with h0 | h1
        · rw [h0]; simp only [Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : r1 ≠ k := fun heq => by
            subst heq; have := (Finset.mem_filter.1 hk).2; linarith
          simp [hne]
        · rw [h1]; simp only [Complex.ofReal_one]
          rw [Finset.sum_eq_single r1]
          · simp
          · intro k _ hkr; simp [Ne.symm hkr]
          · intro hr1; exfalso; exact hr1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
      · simp [hrc]
    dsimp only [q0]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hdiag, specFn_id e0 hE0]
  have hq0_rank1 : ∀ k (x : Matrix (Fin d) (Fin d) ℂ), q0 k * x * q0 k = x →
      x = (x.trace / (q0 k).trace) • q0 k := fun k x hx => by
    let Dk : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => ((if j = k then (1 : ℝ) else 0 : ℝ) : ℂ))
    let Y := star U0 * x * U0
    have hY_eq : Dk * Y * Dk = Y := by
      have h1 := congrArg (fun M => star U0 * M * U0) hx
      have hL : star U0 * (q0 k * x * q0 k) * U0 = Dk * Y * Dk := by
        dsimp only [q0, Dk, Y]
        calc star U0 * ((U0 * Dk * star U0) * x * (U0 * Dk * star U0)) * U0
            = (star U0 * U0) * Dk * (star U0 * x * U0) * Dk * (star U0 * U0) := by simp only [Matrix.mul_assoc]
          _ = Dk * (star U0 * x * U0) * Dk := by rw [Unitary.star_mul_self_of_mem hU0, one_mul, mul_one]
      rwa [hL] at h1
    have hY_smul : Y = Y k k • Dk := by
      ext r1 c1
      have hrc := congrFun (congrFun hY_eq r1) c1
      have hmul : (Dk * Y * Dk) r1 c1 =
          ((if r1 = k then (1 : ℝ) else 0 : ℝ) : ℂ) * Y r1 c1 * ((if c1 = k then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        dsimp only [Dk]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [hmul] at hrc
      rw [← hrc]
      simp only [Dk, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hr : r1 = k
      · subst r1; by_cases hc : c1 = k
        · subst c1; simp
        · simp [hc, Ne.symm hc]
      · by_cases hrc' : r1 = c1
        · subst c1; simp [hr]
        · simp [hr, hrc']
    have hx_smul : x = Y k k • q0 k := by
      have h1 : x = U0 * Y * star U0 := by
        dsimp only [Y]
        calc x = (U0 * star U0) * x * (U0 * star U0) := by rw [Unitary.mul_star_self_of_mem hU0, one_mul, mul_one]
          _ = U0 * (star U0 * x * U0) * star U0 := by simp only [Matrix.mul_assoc]
      calc x = U0 * Y * star U0 := h1
        _ = U0 * (Y k k • Dk) * star U0 := congrArg (· * star U0) (congrArg (U0 * ·) hY_smul)
        _ = Y k k • q0 k := by rw [Matrix.mul_smul, Matrix.smul_mul]
    have htr_x : x.trace = Y k k := by
      calc x.trace = (Y k k • q0 k).trace := congrArg Matrix.trace hx_smul
        _ = Y k k := by rw [Matrix.trace_smul, smul_eq_mul, hq0_tr k, mul_one]
    rw [htr_x, hq0_tr k, div_one]; exact hx_smul
  -- Package S_keep ⊕ S_e0 into Fin m'
  let m' := Fintype.card (S_keep ⊕ S_e0)
  let eqv : Fin m' ≃ S_keep ⊕ S_e0 := (Fintype.equivFin (S_keep ⊕ S_e0)).symm
  let e' : Fin m' → Matrix (Fin d) (Fin d) ℂ := fun idx =>
    Sum.elim (fun i => e i.1) (fun k => q0 k.1) (eqv idx)
  refine ⟨m', e', v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx; dsimp only [e']
    rcases eqv idx with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact ⟨(he i).1, (he i).2.1, (Finset.mem_filter.1 hi).2⟩
    · exact ⟨(hq0_proj k).1, (hq0_proj k).2, hq0_ne k⟩
  · intro idx1 idx2 hne; dsimp only [e']
    have hne' : eqv idx1 ≠ eqv idx2 := fun h => hne (eqv.injective h)
    rcases h1 : eqv idx1 with ⟨i1, hi1⟩ | ⟨k1, hk1⟩ <;> rcases h2 : eqv idx2 with ⟨i2, hi2⟩ | ⟨k2, hk2⟩
    · simp only [Sum.elim_inl]
      exact he_orth i1 i2 fun heq => hne' (by rw [h1, h2]; congr 1; exact Subtype.ext heq)
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hq0_l : e0 * q0 k2 = q0 k2 := proj_le_symm_r (hq0_proj k2) he0_proj (hq0_le_e0 k2 hk2)
      rw [← hq0_l, ← Matrix.mul_assoc, hei_e0 i1, zero_mul]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← hq0_le_e0 k1 hk1, Matrix.mul_assoc, he0_orth i2, mul_zero]
    · simp only [Sum.elim_inr]
      exact hq0_orth k1 k2 fun heq => hne' (by rw [h1, h2]; congr 1; exact Subtype.ext heq)
  · dsimp only [e']
    rw [Fintype.sum_equiv eqv _ (Sum.elim (fun i : S_keep => e i.1) (fun k : S_e0 => q0 k.1)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hS1 : ∑ i : S_keep, e i.1 = ∑ i : Fin m, e i := by
      rw [Finset.sum_coe_sort S_keep e]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        simp only [S_keep, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
    have hS2 : ∑ k : S_e0, q0 k.1 = e0 := by
      rw [Finset.sum_coe_sort S_e0 q0]; exact hq0_sum
    rw [hS1, hS2]; dsimp only [e0]; abel
  · intro b0 a idx; dsimp only [e']
    rcases eqv idx with ⟨i, _⟩ | ⟨k, hk⟩
    · exact hv_e b0 a i
    · have hq0_l : e0 * q0 k = q0 k := proj_le_symm_r (hq0_proj k) he0_proj (hq0_le_e0 k hk)
      calc (v b0 a : Matrix _ _ ℂ) * q0 k = ((v b0 a : Matrix _ _ ℂ) * e0) * q0 k := by
            rw [Matrix.mul_assoc, hq0_l]
        _ = q0 k := by rw [hv_e0 b0 a, hq0_l]
        _ = q0 k * (e0 * (v b0 a : Matrix _ _ ℂ)) := by rw [he0_v b0 a, hq0_le_e0 k hk]
        _ = q0 k * (v b0 a : Matrix _ _ ℂ) := by rw [← Matrix.mul_assoc, hq0_le_e0 k hk]
  · intro b0 a
    have hsplit : (v b0 a : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ) =
        ((v b0 a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ)) +
        ((w a : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ)) := by abel
    have htri : q ((v b0 a : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ)) ≤
        2 * q ((v b0 a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ)) +
        2 * q ((w a : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ)) := by
      dsimp only [q]; rw [hsplit]
      have h1 := div_le_div_of_nonneg_right (ss_add_le_r ((v b0 a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ))
        ((w a : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ))) hd'.le
      calc _ ≤ _ := h1
        _ = _ := by rw [add_div, mul_div_assoc, mul_div_assoc]
    have hvw1 : q ((v b0 a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ)) ≤
        ∑ b1 : Bool, ∑ a1 : ι, q ((v b1 a1 : Matrix (Fin d) (Fin d) ℂ) - (w a1 : Matrix (Fin d) (Fin d) ℂ)) := by
      have h1 : q ((v b0 a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ)) ≤
          ∑ a1 : ι, q ((v b0 a1 : Matrix (Fin d) (Fin d) ℂ) - (w a1 : Matrix (Fin d) (Fin d) ℂ)) :=
        Finset.single_le_sum (f := fun a1 => q ((v b0 a1 : Matrix (Fin d) (Fin d) ℂ) - (w a1 : Matrix (Fin d) (Fin d) ℂ)))
          (fun a1 _ => by dsimp only [q]; positivity) (Finset.mem_univ a)
      have h2 : ∑ a1 : ι, q ((v b0 a1 : Matrix (Fin d) (Fin d) ℂ) - (w a1 : Matrix (Fin d) (Fin d) ℂ)) ≤
          ∑ b1 : Bool, ∑ a1 : ι, q ((v b1 a1 : Matrix (Fin d) (Fin d) ℂ) - (w a1 : Matrix (Fin d) (Fin d) ℂ)) :=
        Finset.single_le_sum (f := fun b1 => ∑ a1 : ι, q ((v b1 a1 : Matrix (Fin d) (Fin d) ℂ) - (w a1 : Matrix (Fin d) (Fin d) ℂ)))
          (fun b1 _ => Finset.sum_nonneg fun a1 _ => by dsimp only [q]; positivity) (Finset.mem_univ b0)
      exact h1.trans h2
    have hwu_sum : ∑ a1 : ι, q ((w a1 : Matrix (Fin d) (Fin d) ℂ) - (u a1 : Matrix (Fin d) (Fin d) ℂ)) ≤
        4 * h * ((P0.trace).re / (d : ℝ)) + 16 * h * ∑ i, Eu (V i) := by
      have hterm : ∀ a1 : ι, q ((w a1 : Matrix (Fin d) (Fin d) ℂ) - (u a1 : Matrix (Fin d) (Fin d) ℂ)) ≤
          4 * ((P0.trace).re / (d : ℝ)) +
          4 * ∑ i, (∑ r1, ∑ c1, ‖((u a1 : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a1 : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ) := fun a1 => by
        dsimp only [q]
        calc (∑ r1, ∑ c1, ‖((w a1 : Matrix (Fin d) (Fin d) ℂ) - (u a1 : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ)
            ≤ (4 * (P0.trace).re + 4 * ∑ i, ∑ r1, ∑ c1, ‖((u a1 : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a1 : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ) :=
              div_le_div_of_nonneg_right (hw_dist a1) hd'.le
          _ = 4 * ((P0.trace).re / (d : ℝ)) +
              4 * ∑ i, (∑ r1, ∑ c1, ‖((u a1 : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a1 : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ) := by
              rw [add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
      calc ∑ a1 : ι, q ((w a1 : Matrix (Fin d) (Fin d) ℂ) - (u a1 : Matrix (Fin d) (Fin d) ℂ))
          ≤ ∑ a1 : ι, (4 * ((P0.trace).re / (d : ℝ)) +
              4 * ∑ i, (∑ r1, ∑ c1, ‖((u a1 : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a1 : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ)) :=
            Finset.sum_le_sum fun a1 _ => hterm a1
        _ = 4 * h * ((P0.trace).re / (d : ℝ)) + 16 * h * ∑ i, Eu (V i) := by
            have hswap : ∑ a1 : ι, ∑ i : Fin m, (∑ r1, ∑ c1, ‖((u a1 : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a1 : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ) =
                ∑ i : Fin m, ∑ a1 : ι, (∑ r1, ∑ c1, ‖((u a1 : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a1 : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ) :=
              Finset.sum_comm
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, hswap]
            congr 1; · ring
            · dsimp only [Eu]; rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_div]; field_simp [hι'.ne', hd'.ne']; ring
    have hwu1 : q ((w a : Matrix (Fin d) (Fin d) ℂ) - (u a : Matrix (Fin d) (Fin d) ℂ)) ≤
        ∑ a1 : ι, q ((w a1 : Matrix (Fin d) (Fin d) ℂ) - (u a1 : Matrix (Fin d) (Fin d) ℂ)) :=
      Finset.single_le_sum (f := fun a1 => q ((w a1 : Matrix (Fin d) (Fin d) ℂ) - (u a1 : Matrix (Fin d) (Fin d) ℂ)))
        (fun a1 _ => by dsimp only [q]; positivity) (Finset.mem_univ a)
    have hξ_div : 16 * (∑ i, ξ i) / κ' ≤ 16 * (41 * errE + errB) / κ' :=
      div_le_div_of_nonneg_right (by linarith) hκ'_pos.le
    have hP0_eq : (P0.trace).re / (d : ℝ) ≤ errP0 := hP0_tr
    have h1 : (e0.trace).re / (d : ℝ) ≤ errP0 + 16 * (41 * errE + errB) / κ' := by linarith
    have h2 : ∑ b1 : Bool, ∑ a1 : ι, q ((v b1 a1 : Matrix _ _ ℂ) - (w a1 : Matrix _ _ ℂ)) ≤
        2 * h * (41 * errE + errB) + 8 * h * (errP0 + 16 * (41 * errE + errB) / κ') := by
      have ha : 2 * h * (∑ i, ξ i) ≤ 2 * h * (41 * errE + errB) := mul_le_mul_of_nonneg_left hξ_sum (by positivity)
      have hb1 : 8 * h * ((e0.trace).re / (d : ℝ)) ≤ 8 * h * (errP0 + 16 * (41 * errE + errB) / κ') :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have h3 : ∑ a1 : ι, q ((w a1 : Matrix _ _ ℂ) - (u a1 : Matrix _ _ ℂ)) ≤
        4 * h * errP0 + 16 * h * errE := by
      have ha : 4 * h * ((P0.trace).re / (d : ℝ)) ≤ 4 * h * errP0 := mul_le_mul_of_nonneg_left hP0_eq (by positivity)
      have hb1 : 16 * h * ∑ i, Eu (V i) ≤ 16 * h * errE := mul_le_mul_of_nonneg_left hE_sum (by positivity)
      linarith
    have hdiv_eq : 2 * (8 * h * (16 * (41 * errE + errB) / κ')) = (256 * h / κ') * (41 * errE + errB) := by
      field_simp [hκ'_pos.ne']; ring
    linarith
  · intro idx x hx; dsimp only [e'] at hx ⊢
    rcases heqv : eqv idx with ⟨i, hi⟩ | ⟨k, _⟩
    · rw [heqv] at hx; simp only [Sum.elim_inl] at hx ⊢
      exact hgap_e i (Finset.mem_filter.1 hi).2 x hx
    · rw [heqv] at hx; simp only [Sum.elim_inr] at hx ⊢
      have hxeq := hq0_rank1 k x hx
      rw [← hxeq, sub_self]
      have hq0_zero : q 0 = 0 := by dsimp only [q]; simp
      rw [hq0_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [q]; positivity)

lemma fallback_rank1 {d : ℕ} (hd : 0 < d) {ι : Type} [Fintype ι] [Nonempty ι] {c : ℝ} :
    let q := fun (y : Matrix (Fin d) (Fin d) ℂ) => (∑ r1, ∑ c1, ‖y r1 c1‖ ^ 2) / (d : ℝ)
    ∃ (m' : ℕ) (e' : Fin m' → Matrix (Fin d) (Fin d) ℂ)
      (v : Bool → ι → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ i, star (e' i) = e' i ∧ e' i * e' i = e' i ∧ e' i ≠ 0) ∧
      (∀ i j, i ≠ j → e' i * e' j = 0) ∧
      (∑ i, e' i = 1) ∧
      (∀ b0 a i, (v b0 a : Matrix _ _ ℂ) * e' i = e' i * (v b0 a : Matrix _ _ ℂ)) ∧
      ∀ i (x : Matrix (Fin d) (Fin d) ℂ), e' i * x * e' i = x →
        c * q (x - (x.trace / (e' i).trace) • e' i) ≤
          (1 / (8 * (Fintype.card ι : ℝ))) *
            ∑ b0 : Bool, ∑ a : ι, q ((v b0 a : Matrix _ _ ℂ) * x - x * (v b0 a : Matrix _ _ ℂ)) := by
  intro q
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  let e' : Fin d → Matrix (Fin d) (Fin d) ℂ := fun k =>
    Matrix.diagonal (fun j => if j = k then (1 : ℂ) else 0)
  let v : Bool → ι → Matrix.unitaryGroup (Fin d) ℂ := fun _ _ => 1
  refine ⟨d, e', v, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · ext r1 c1; by_cases hrc : r1 = c1
      · subst hrc; simp only [e', Matrix.star_apply, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> simp
      · simp [e', Matrix.star_apply, hrc, Ne.symm hrc]
    · ext r1 c1; dsimp only [e']; rw [Matrix.diagonal_mul_diagonal]
      by_cases hrc : r1 = c1
      · subst hrc; simp only [Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> simp
      · simp [hrc]
    · intro h0
      have h1 := congrFun (congrFun h0 k) k
      simp [e'] at h1
  · intro i j hij; ext r1 c1; dsimp only [e']; rw [Matrix.diagonal_mul_diagonal]
    by_cases hrc : r1 = c1
    · subst hrc; simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso; exact hij (h1.symm.trans h2)
      · simp
      · simp
      · simp
    · simp [hrc]
  · ext r1 c1; rw [Matrix.sum_apply]; by_cases hrc : r1 = c1
    · subst hrc; simp only [e', Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply]
      rw [Finset.sum_eq_single r1]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro hr1; exact (hr1 (Finset.mem_univ _)).elim
    · simp [e', hrc]
  · intro _ _ _; simp [v]
  · intro k x hx
    have htr_e : (e' k).trace = 1 := by dsimp only [e']; rw [Matrix.trace_diagonal]; simp
    have hx_eq : x = x k k • e' k := by
      ext r1 c1
      have hrc := congrFun (congrFun hx r1) c1
      have hmul : (e' k * x * e' k) r1 c1 =
          (if r1 = k then (1 : ℂ) else 0) * x r1 c1 * (if c1 = k then (1 : ℂ) else 0) := by
        dsimp only [e']; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [hmul] at hrc
      rw [← hrc]
      simp only [e', Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hr : r1 = k
      · subst r1; by_cases hc : c1 = k
        · subst c1; simp
        · simp [hc, Ne.symm hc]
      · by_cases hrc' : r1 = c1
        · subst c1; simp [hr]
        · simp [hr, hrc']
    have htr_x : x.trace = x k k := by
      calc x.trace = (x k k • e' k).trace := congrArg Matrix.trace hx_eq
        _ = x k k := by rw [Matrix.trace_smul, smul_eq_mul, htr_e, mul_one]
    rw [htr_x, htr_e, div_one, ← hx_eq, sub_self]
    have hq0 : q 0 = 0 := by dsimp only [q]; simp
    rw [hq0, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [q]; positivity)

/-- Main reduction theorem: Theorem 4.3 (`OMA.R_..._H3_R1.H1`) follows from `H1`, `H2`, `H3`, `H4`. -/
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro hH1 hH2 hH3 hH4 d hd ι _ _ u κ hκ q B K hgap
  let h : ℝ := (Fintype.card ι : ℝ)
  have hh_pos : 0 < h := Nat.cast_pos.2 Fintype.card_pos
  let κ0 : ℝ := min (κ / (4 * h)) 1
  have hκ0_pos : 0 < κ0 := lt_min (by positivity) (by norm_num)
  have hκ0_le1 : κ0 ≤ 1 := min_le_right _ _
  have hκ0_le : κ0 ≤ κ / (4 * h) := min_le_left _ _
  -- Adapt the spectral gap hypothesis to E_n = (1/(4h)) ∑_a q_n([u_a, y]) with constant κ0
  have hgap1 : ∀ y : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ,
      (∃ C : ℝ, ∀ n, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (y n)‖ ≤ C) →
      ∃ e : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ,
        ((∃ C : ℝ, ∀ n, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (e n)‖ ≤ C) ∧
          ∀ a : ι, Tendsto (fun n => (∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * e n - e n * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) / (d n : ℝ))
            (hyperfilter ℕ) (𝓝 0)) ∧
        ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ,
          κ0 * ((∑ r1, ∑ c1, ‖(y n - e n) r1 c1‖ ^ 2) / (d n : ℝ)) ≤
            ε + (1 / (4 * h)) * ∑ a : ι,
              (∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * y n - y n * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) / (d n : ℝ) := by
    intro y hy
    obtain ⟨e, heK, he_gap⟩ := hgap y hy
    refine ⟨e, heK, fun ε hε => ?_⟩
    filter_upwards [he_gap (4 * h * ε) (by positivity)] with n hn
    have hdiv := div_le_div_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 4 * h)
    have hq_nn : 0 ≤ (∑ r1, ∑ c1, ‖(y n - e n) r1 c1‖ ^ 2) / (d n : ℝ) := by
      have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); positivity
    have hL : κ0 * ((∑ r1, ∑ c1, ‖(y n - e n) r1 c1‖ ^ 2) / (d n : ℝ)) ≤
        (κ * ((∑ r1, ∑ c1, ‖(y n - e n) r1 c1‖ ^ 2) / (d n : ℝ))) / (4 * h) := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hκ0_le hq_nn
    have hR : (4 * h * ε + ∑ a : ι, (∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * y n - y n * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) / (d n : ℝ)) / (4 * h) =
        ε + (1 / (4 * h)) * ∑ a : ι, (∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * y n - y n * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) / (d n : ℝ) := by
      field_simp [hh_pos.ne']
    linarith
  obtain ⟨r, α, hr, hα_pos, hα_lim, hr_tr, hrepair⟩ := hH1 d hd ι u κ0 hκ0_pos hκ0_le1 hgap1
  obtain ⟨C2, hC2_pos, hH2'⟩ := hH2
  obtain ⟨C3, hC3_pos, hH3'⟩ := hH3
  let γ : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * α n))))
  let s : ℕ → ℝ := fun n => C2 * (γ n) ^ 2
  have hγ_lim : Tendsto γ (hyperfilter ℕ) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * t))))) := by fun_prop
    have h0 : Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (9 * (0 : ℝ))))) = 0 := by simp
    rw [← h0]; exact (hcont.tendsto 0).comp hα_lim
  have hs_lim : Tendsto s (hyperfilter ℕ) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => C2 * t ^ 2) := by fun_prop
    have h0 : C2 * (0 : ℝ) ^ 2 = 0 := by simp
    rw [← h0]; exact (hcont.tendsto 0).comp hγ_lim
  have hsqrt_lim : Tendsto (fun n => Real.sqrt (18 * α n)) (hyperfilter ℕ) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => Real.sqrt (18 * t)) := by fun_prop
    have h0 : Real.sqrt (18 * (0 : ℝ)) = 0 := by simp
    rw [← h0]; exact (hcont.tendsto 0).comp hα_lim
  have hlog_lim : Tendsto (fun n => C3 / Real.sqrt (Real.log (1 / s n))) (hyperfilter ℕ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := C3 / ε + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hδ_pos : 0 < Real.exp (-(M ^ 2)) := Real.exp_pos _
    have hev : ∀ᶠ n in hyperfilter ℕ, s n < Real.exp (-(M ^ 2)) :=
      (tendsto_order.1 hs_lim).2 (Real.exp (-(M ^ 2))) hδ_pos
    filter_upwards [hev] with n hn
    have hs_pos : 0 < s n := by dsimp only [s, γ]; have := hα_pos n; positivity
    have hinv_gt : Real.exp (M ^ 2) < 1 / s n := by
      rw [lt_div_iff₀ hs_pos]
      have h1 := mul_lt_mul_of_pos_left hn (Real.exp_pos (M ^ 2))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      linarith
    have hlog_gt : M ^ 2 < Real.log (1 / s n) := by
      have h1 := Real.log_lt_log (Real.exp_pos (M ^ 2)) hinv_gt
      rwa [Real.log_exp] at h1
    have hrt_gt : M < Real.sqrt (Real.log (1 / s n)) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg M) hlog_gt
      rwa [Real.sqrt_sq hM_pos.le] at h1
    have hpos_val : 0 ≤ C3 / Real.sqrt (Real.log (1 / s n)) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos_val, div_lt_iff₀ (hM_pos.trans hrt_gt)]
    have hC3_lt : C3 < ε * M := by
      dsimp only [M]; rw [mul_add, mul_div_cancel₀ _ hε.ne']; linarith
    nlinarith
  let κ' : ℝ := κ0 / 4608
  have hκ'_pos : 0 < κ' := by dsimp only [κ']; positivity
  let c : ℝ := κ' ^ 2 / 256
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let errP0 : ℕ → ℝ := fun n =>
    α n + (128 / (κ0 * (Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024)))) * Real.sqrt (18 * α n) +
    7 * γ n + C3 / Real.sqrt (Real.log (1 / s n))
  let errE : ℕ → ℝ := fun n => C3 / Real.sqrt (Real.log (1 / s n))
  let errB : ℕ → ℝ := fun n => (512 / κ0) ^ 2 * (3 * γ n)
  let bound : ℕ → ℝ := fun n =>
    24 * h * errP0 n + (4 * h + 256 * h / κ') * (41 * errE n + errB n) + 32 * h * errE n
  let Good : ℕ → Prop := fun n =>
    α n ≤ 1 / 3 ∧ γ n ≤ 1 / 4 ∧ γ n ≤ κ0 / 1024 ∧ s n ≤ Real.exp (-16)
  have hGood_ev : ∀ᶠ n in hyperfilter ℕ, Good n := by
    have h1 : ∀ᶠ n in hyperfilter ℕ, α n < 1 / 3 := (tendsto_order.1 hα_lim).2 (1 / 3) (by norm_num)
    have h2 : ∀ᶠ n in hyperfilter ℕ, γ n < 1 / 4 := (tendsto_order.1 hγ_lim).2 (1 / 4) (by norm_num)
    have h3 : ∀ᶠ n in hyperfilter ℕ, γ n < κ0 / 1024 := (tendsto_order.1 hγ_lim).2 (κ0 / 1024) (by positivity)
    have h4 : ∀ᶠ n in hyperfilter ℕ, s n < Real.exp (-16) := (tendsto_order.1 hs_lim).2 (Real.exp (-16)) (Real.exp_pos _)
    filter_upwards [h1, h2, h3, h4] with n h1' h2' h3' h4'
    exact ⟨h1'.le, h2'.le, h3'.le, h4'.le⟩
  -- Pointwise construction for each n
  have hpt : ∀ n : ℕ, ∃ (mn : ℕ) (en : Fin mn → Matrix (Fin (d n)) (Fin (d n)) ℂ)
      (vn : Bool → ι → Matrix.unitaryGroup (Fin (d n)) ℂ),
      (∀ i, star (en i) = en i ∧ en i * en i = en i ∧ en i ≠ 0) ∧
      (∀ i j, i ≠ j → en i * en j = 0) ∧
      (∑ i, en i = 1) ∧
      (∀ b0 a i, (vn b0 a : Matrix _ _ ℂ) * en i = en i * (vn b0 a : Matrix _ _ ℂ)) ∧
      (Good n → ∀ b0 a, (∑ r1, ∑ c1, ‖((vn b0 a : Matrix (Fin (d n)) (Fin (d n)) ℂ) - (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) / (d n : ℝ) ≤ bound n) ∧
      ∀ i (x : Matrix (Fin (d n)) (Fin (d n)) ℂ), en i * x * en i = x →
        c * ((∑ r1, ∑ c1, ‖(x - (x.trace / (en i).trace) • en i) r1 c1‖ ^ 2) / (d n : ℝ)) ≤
          (1 / (8 * h)) *
            ∑ b0 : Bool, ∑ a : ι,
              (∑ r1, ∑ c1, ‖((vn b0 a : Matrix (Fin (d n)) (Fin (d n)) ℂ) * x - x * (vn b0 a : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) / (d n : ℝ) := by
    intro n
    by_cases hG : Good n
    · rcases hG with ⟨hα_le, hγ_le1, hγ_le2, hs_le⟩
      have hdn' : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
      have hrep_n : ∀ p : Matrix (Fin (d n)) (Fin (d n)) ℂ, star p = p → p * p = p → p * r n = p →
          ((1 / (4 * h * (d n : ℝ))) *
            ∑ a : ι, ∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * p - p * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) ≤
            (κ0 / 64) * ((p.trace).re / (d n : ℝ)) →
          ∃ f : Matrix (Fin (d n)) (Fin (d n)) ℂ, star f = f ∧ f * f = f ∧
            (∑ r1, ∑ c1, ‖(f - p) r1 c1‖ ^ 2) / (d n : ℝ) ≤ (36 / κ0) *
              ((1 / (4 * h * (d n : ℝ))) *
                ∑ a : ι, ∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * p - p * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) ∧
            (1 / 3 : ℝ) * (p.trace).re ≤ (f.trace).re ∧
            (f.trace).re ≤ (5 / 3 : ℝ) * (p.trace).re ∧
            ((1 / (4 * h * (d n : ℝ))) *
              ∑ a : ι, ∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * f - f * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) ≤
              α n * ((p.trace).re / (d n : ℝ)) := by
        intro p hp1 hp2 hpr hEp
        have hE_conv : ∀ y : Matrix (Fin (d n)) (Fin (d n)) ℂ,
            (1 / (4 * h)) * ∑ a : ι, (∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * y - y * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2) / (d n : ℝ) =
            (1 / (4 * h * (d n : ℝ))) * ∑ a : ι, ∑ r1, ∑ c1, ‖((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * y - y * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) r1 c1‖ ^ 2 := fun y => by
          rw [← Finset.sum_div]; field_simp [hh_pos.ne', hdn'.ne']
        obtain ⟨f, hf1, hf2, hfp, hlo, hhi, hfE⟩ := hrepair n p hp1 hp2 hpr (by dsimp only; rw [hE_conv]; exact hEp)
        exact ⟨f, hf1, hf2, by dsimp only at hfp; rw [← hE_conv]; exact hfp, hlo, hhi, by dsimp only at hfE; rw [← hE_conv]; exact hfE⟩
      obtain ⟨m1, p1, f1, b1, bEnd, hp1, hf1, hb1, _, hf_tr, hf_E, hp_sum, hf_sum, hb_dom, hmin, hbEnd_eq, hstop⟩ :=
        step1_greedy (hd n) (fun a => u a n) hκ0_pos hκ0_le1 (hr n) hrep_n
      obtain ⟨V, hV_P, hV_Q, hV_orth, hP_tr, hV_E, hV_P0, hV_B⟩ :=
        step2_orthogonalize (hd n) (fun a => u a n) hκ0_pos hκ0_le1 (hα_pos n) hα_le hC2_pos hC3_pos
          hH2' hH3' (hr n) (hr_tr n) p1 f1 b1 bEnd hf1 (fun i => (hf_tr i).2) hf_E hp_sum hf_sum
          hb_dom hbEnd_eq hstop hγ_le1 hγ_le2 hs_le
      obtain ⟨mn, en, vn, hen, he_orth, he_sum, hv_e, hv_dist, hv_gap⟩ :=
        step3_block_and_prune (hd n) (fun a => u a n) hκ0_pos hκ0_le1 hH4 p1 b1 V hp1 hb1 hmin
          hV_P hV_Q hV_orth hP_tr hV_E hV_P0 hV_B
      exact ⟨mn, en, vn, hen, he_orth, he_sum, hv_e, fun _ => hv_dist, hv_gap⟩
    · obtain ⟨mn, en, vn, hen, he_orth, he_sum, hv_e, hv_gap⟩ := fallback_rank1 (hd n) (ι := ι) (c := c)
      exact ⟨mn, en, vn, hen, he_orth, he_sum, hv_e, fun hG' => (hG hG').elim, hv_gap⟩
  choose mn en vn hen he_orth he_sum hv_e hv_dist hv_gap using hpt
  have hbound_lim : Tendsto bound (hyperfilter ℕ) (𝓝 0) := by
    have herrP0_lim : Tendsto errP0 (hyperfilter ℕ) (𝓝 0) := by
      dsimp only [errP0]
      have h1 := ((hα_lim.add (hsqrt_lim.const_mul (128 / (κ0 * (Real.sqrt (κ0 / 512) - Real.sqrt (κ0 / 1024)))))).add
        (hγ_lim.const_mul 7)).add hlog_lim
      simpa using h1
    have herrB_lim : Tendsto errB (hyperfilter ℕ) (𝓝 0) := by
      dsimp only [errB]
      simpa using (hγ_lim.const_mul 3).const_mul ((512 / κ0) ^ 2)
    dsimp only [bound, errE]
    have h1 := ((herrP0_lim.const_mul (24 * h)).add
      (((hlog_lim.const_mul 41).add herrB_lim).const_mul (4 * h + 256 * h / κ'))).add (hlog_lim.const_mul (32 * h))
    simpa using h1
  refine ⟨mn, en, fun b0 a n => vn n b0 a, c, hc_pos, hen, he_orth, he_sum,
    fun b0 a n i => hv_e n b0 a i, ?_, hv_gap⟩
  intro b0 a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by
      have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); dsimp only [q]; positivity
  · filter_upwards [hGood_ev] with n hG
    exact hv_dist n hG b0 a

end OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
