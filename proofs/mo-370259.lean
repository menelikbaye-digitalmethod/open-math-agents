import OMAStatements.S_mo_370259
import Mathlib

namespace MO370259

open OMA.S_mo_370259

/-- The vectors `(1, -b, b - N)` for `b = 0, ..., N`. -/
def f (N : ℕ) (b : ℕ) : Fin 3 → ℤ := ![1, -(b : ℤ), (b : ℤ) - N]

lemma f_inj (N : ℕ) : Function.Injective (f N) := by
  intro a b h
  have := congrFun h 1
  simp [f] at this
  exact_mod_cast this

lemma lin_ind (N : ℕ) :
    LinearIndependent ℤ ![(![0, 1, -1] : Fin 3 → ℤ), ![1, 0, -(N : ℤ)]] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact ⟨h1, h0⟩

lemma count_ge (N : ℕ) :
    N + 1 ≤ count ![0, 1, -1] ![1, 0, -(N : ℤ)] ![1, (N : ℝ), (N : ℝ)] := by
  set S := {x : Fin 3 → ℤ | x ∈ Submodule.span ℤ
      ({(![0, 1, -1] : Fin 3 → ℤ), ![1, 0, -(N : ℤ)]} : Set (Fin 3 → ℤ)) ∧
    IsPrimitive x ∧ ∀ i, |(x i : ℝ)| ≤ (![1, (N : ℝ), (N : ℝ)] : Fin 3 → ℝ) i} with hS
  have hfin : S.Finite := by
    apply (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-((N : ℤ) + 1)) (N + 1))
      (fun _ => Set.finite_Icc _ _)).subset
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    have hi := hx.2.2 i
    have hR : (![1, (N : ℝ), (N : ℝ)] : Fin 3 → ℝ) i ≤ N + 1 := by
      fin_cases i <;> simp
    have h2 : |(x i : ℝ)| ≤ N + 1 := hi.trans hR
    rw [abs_le] at h2
    constructor
    · have : (-((N : ℝ) + 1)) ≤ (x i : ℝ) := h2.1
      exact_mod_cast this
    · exact_mod_cast h2.2
  have hsub : ((Finset.range (N + 1)).image (f N) : Set (Fin 3 → ℤ)) ⊆ S := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · rw [Submodule.mem_span_pair]
      refine ⟨-(b : ℤ), 1, ?_⟩
      ext i
      fin_cases i <;> simp [f]
      ring
    · rintro ⟨r, hr, y, hy⟩
      have h0 := congrFun hy 0
      simp [f] at h0
      have : (r : ℤ) ∣ 1 := ⟨y 0, h0⟩
      have : r ∣ 1 := by exact_mod_cast this
      have := Nat.le_of_dvd one_pos this
      omega
    · intro i
      have hb' : (b : ℝ) ≤ N := by exact_mod_cast (show b ≤ N by omega)
      have hb0 : (0 : ℝ) ≤ b := by positivity
      fin_cases i
      · simp [f]
      · simp [f]
        omega
      · simp [f]
        rw [abs_le]
        constructor <;> linarith
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (f_inj N),
    Finset.card_range] at this
  exact this

end MO370259

open OMA.S_mo_370259 MO370259 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370259.main) := by
  rintro ⟨C, hC⟩
  set M : ℕ := ⌈|C|⌉₊ + 2 with hMdef
  have hM : |C| + 2 ≤ (M : ℝ) := by
    rw [hMdef]; push_cast
    linarith [Nat.le_ceil |C|]
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have h := hC ![0, 1, -1] ![1, 0, -((M ^ 3 : ℕ) : ℤ)] (lin_ind _) ![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)]
    (by intro i; fin_cases i <;> simp <;> exact_mod_cast Nat.one_le_pow _ _ (by omega))
  have hcnt := count_ge (M ^ 3)
  have hcnt' : ((M : ℝ) ^ 3 + 1) ≤
      (count ![0, 1, -1] ![1, 0, -((M ^ 3 : ℕ) : ℤ)] ![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)] : ℝ) := by
    exact_mod_cast hcnt
  have hdet : latDet ![0, 1, -1] ![1, 0, -((M ^ 3 : ℕ) : ℤ)] = Real.sqrt ((M : ℝ) ^ 6 + 2) := by
    unfold latDet dot
    congr 1
    simp [Fin.sum_univ_three]
    ring
  have hpow : ((![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)] : Fin 3 → ℝ) 0 *
      (![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)] : Fin 3 → ℝ) 1 *
      (![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)] : Fin 3 → ℝ) 2) ^ ((2 : ℝ) / 3)
      = (M : ℝ) ^ 4 := by
    have : (![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)] : Fin 3 → ℝ) 0 *
      (![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)] : Fin 3 → ℝ) 1 *
      (![1, ((M ^ 3 : ℕ) : ℝ), ((M ^ 3 : ℕ) : ℝ)] : Fin 3 → ℝ) 2 = (M : ℝ) ^ ((6 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; simp; ring
    rw [this, ← Real.rpow_mul hM0]
    norm_num
  rw [hpow, hdet] at h
  have hsq : (M : ℝ) ^ 3 ≤ Real.sqrt ((M : ℝ) ^ 6 + 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hM3 : 0 < (M : ℝ) ^ 3 := by positivity
  have hX : (M : ℝ) ^ 4 / Real.sqrt ((M : ℝ) ^ 6 + 2) ≤ M := by
    rw [div_le_iff₀ (hM3.trans_le hsq)]
    nlinarith
  have hX0 : 0 ≤ (M : ℝ) ^ 4 / Real.sqrt ((M : ℝ) ^ 6 + 2) := by positivity
  have h1 : C * ((M : ℝ) ^ 4 / Real.sqrt ((M : ℝ) ^ 6 + 2) + 1) ≤ |C| * ((M : ℝ) + 1) := by
    calc C * ((M : ℝ) ^ 4 / Real.sqrt ((M : ℝ) ^ 6 + 2) + 1)
        ≤ |C| * ((M : ℝ) ^ 4 / Real.sqrt ((M : ℝ) ^ 6 + 2) + 1) := by
          apply mul_le_mul_of_nonneg_right (le_abs_self C); positivity
      _ ≤ |C| * ((M : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C); linarith
  have h2 : |C| * ((M : ℝ) + 1) ≤ ((M : ℝ) - 2) * ((M : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : ((M : ℝ) - 2) * ((M : ℝ) + 1) < (M : ℝ) ^ 3 + 1 := by
    nlinarith [sq_nonneg ((M : ℝ) - 1)]
  linarith
