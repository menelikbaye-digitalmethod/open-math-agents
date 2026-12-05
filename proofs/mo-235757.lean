import OMAStatements.S_mo_235757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235757.main := by
  intro h hh
  dsimp only
  have hn : h ≠ 0 := by simpa using hh 0
  let Ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I / (2*h)
  have hs : Ω = Real.pi * Complex.I / h := by
    dsimp [Ω]
    field_simp
  have hv : h * Ω = Real.pi * Complex.I := by rw [hs]; field_simp
  have shift (u : ℂ) : Complex.exp (h * (u + Ω)) = -Complex.exp (h*u) := by
    rw [mul_add, hv, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  refine ⟨hs, shift, ?_, ?_⟩
  · intro Y a m u
    apply Finset.prod_congr rfl
    intro j hj
    congr 1
    convert shift (u + 2 * (j : ℂ)) using 1 <;> congr 1 <;> ring
  · intro r hr S ht
    constructor
    · intro m u hm
      have he := ht m u hm
      rw [shift] at he
      simpa only [mul_sub, mul_add, mul_one, Complex.exp_sub, Complex.exp_add] using he
    · have he := ht 2 (-2) (by decide)
      rw [shift] at he
      have hp (n : ℤ) : Complex.exp (h * (n : ℂ)) = Complex.exp h ^ n := by
        rw [mul_comm, Complex.exp_int_mul]
      norm_num at he
      have h3 := hp (-3)
      have h2 := hp (-2)
      have h1 := hp (-1)
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, mul_neg, mul_one] at h3 h2 h1
      rw [h3, h2, h1] at he
      exact he
