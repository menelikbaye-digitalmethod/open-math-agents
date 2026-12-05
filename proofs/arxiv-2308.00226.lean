import OMAStatements.S_arxiv_2308_00226
import Mathlib

namespace OMA.S_arxiv_2308_00226

private noncomputable def phi {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (f g h : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j, ∑ i, ∑ k, T j i k * f j i * g j k * h i k

private lemma expect_act2_eq {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (f g h : Fin n → Fin n → ℝ) (hh : ∀ i j, h i j = h j i) :
    expect n (fun i k => act2 T f g i k * h i k) = (1 / (n : ℝ) ^ 2) * phi T f g h := by
  unfold expect act2 phi
  congr 1
  have hsum1 : ∑ i, ∑ k, (∑ j, T j i k * f j i * g j k) * h i k =
      ∑ j, ∑ i, ∑ k, T j i k * f j i * g j k * h i k := by
    calc ∑ i, ∑ k, (∑ j, T j i k * f j i * g j k) * h i k
        = ∑ i, ∑ k, ∑ j, T j i k * f j i * g j k * h i k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, ∑ k, T j i k * f j i * g j k * h i k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j, ∑ i, ∑ k, T j i k * f j i * g j k * h i k := Finset.sum_comm
  have hsum2 : ∑ i, ∑ k, (∑ j, T j k i * f j k * g j i) * h i k =
      ∑ j, ∑ i, ∑ k, T j i k * f j i * g j k * h i k := by
    rw [Finset.sum_comm]
    calc ∑ k, ∑ i, (∑ j, T j k i * f j k * g j i) * h i k
        = ∑ i, ∑ k, (∑ j, T j i k * f j i * g j k) * h i k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hh k i]
      _ = ∑ j, ∑ i, ∑ k, T j i k * f j i * g j k * h i k := hsum1
  calc ∑ i, ∑ k, (1 / 2) * (∑ j, T j i k * f j i * g j k + ∑ j, T j k i * f j k * g j i) * h i k
      = (1 / 2) * ((∑ i, ∑ k, (∑ j, T j i k * f j i * g j k) * h i k) +
          (∑ i, ∑ k, (∑ j, T j k i * f j k * g j i) * h i k)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j, ∑ i, ∑ k, T j i k * f j i * g j k * h i k := by rw [hsum1, hsum2]; ring

private lemma phi_swap12 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin n),
      T (x (σ 0)) (x (σ 1)) (x (σ 2)) = T (x 0) (x 1) (x 2))
    (f g h : Fin n → Fin n → ℝ) (hh : ∀ i j, h i j = h j i) :
    phi T f g h = phi T g f h := by
  unfold phi
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hT' : T j k i = T j i k := by
    have := hT (Equiv.swap (1 : Fin 3) 2) ![j, i, k]
    simpa [Equiv.swap_apply_def] using this
  rw [hT', hh k i]
  ring

private lemma phi_swap23 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin n),
      T (x (σ 0)) (x (σ 1)) (x (σ 2)) = T (x 0) (x 1) (x 2))
    (f g h : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    phi T f g h = phi T f h g := by
  unfold phi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hT' : T i j k = T j i k := by
    have := hT (Equiv.swap (0 : Fin 3) 1) ![j, i, k]
    simpa [Equiv.swap_apply_def] using this
  rw [hT', hf i j]
  ring

private theorem w_main :
    ∀ (n : ℕ) (T : Fin n → Fin n → Fin n → ℝ),
      (∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin n),
        T (x (σ 0)) (x (σ 1)) (x (σ 2)) = T (x 0) (x 1) (x 2)) →
      ∀ (v : Fin 3 → Fin n → Fin n → ℝ), (∀ m i j, v m i j = v m j i) →
      ∀ (π : Equiv.Perm (Fin 3)),
        expect n (fun i k => act2 T (v 0) (v 1) i k * v 2 i k) =
          expect n (fun i k => act2 T (v (π 0)) (v (π 1)) i k * v (π 2) i k) := by
  intro n T hT v hv π
  rw [expect_act2_eq T (v 0) (v 1) (v 2) (hv 2),
    expect_act2_eq T (v (π 0)) (v (π 1)) (v (π 2)) (hv (π 2))]
  congr 1
  have h01 : π 0 ≠ π 1 := fun h => absurd (π.injective h) (by decide)
  have h02 : π 0 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  have h12 : π 1 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  have s12 := fun a b c => phi_swap12 T hT (v a) (v b) (v c) (hv c)
  have s23 := fun a b c => phi_swap23 T hT (v a) (v b) (v c) (hv a)
  generalize hp0 : π 0 = p0 at h01 h02 ⊢
  generalize hp1 : π 1 = p1 at h01 h12 ⊢
  generalize hp2 : π 2 = p2 at h02 h12 ⊢
  fin_cases p0 <;> fin_cases p1 <;> fin_cases p2
  all_goals first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | rfl
    | exact s23 0 1 2
    | exact s12 0 1 2
    | exact (s12 0 1 2).trans (s23 1 0 2)
    | exact (s23 0 1 2).trans (s12 0 2 1)
    | exact ((s12 0 1 2).trans (s23 1 0 2)).trans (s12 1 2 0)

end OMA.S_arxiv_2308_00226

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00226.main := OMA.S_arxiv_2308_00226.w_main
