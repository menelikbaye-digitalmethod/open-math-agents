import OMAStatements.S_mo_344458
import Mathlib

open OMA.S_mo_344458

theorem OMA.solution : type_of% @OMA.S_mo_344458.main := by
  letI : CharP k 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) k).injective 2
  refine ⟨Polynomial.X ^ 2, 0, by simp, ?_, ?_⟩
  · intro s t
    simpa [frobenius_def] using (map_add (frobenius K 2) s t)
  · simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_add]
    rintro ⟨S, hS⟩
    let m : ℤ → k := fun i => HahnSeries.single i (1 : ZMod 2)
    have hm (i : ℤ) : (m i).order = i := HahnSeries.order_single one_ne_zero
    have hn (i : ℤ) : m i ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have ho (i : ℤ) : ((m i)^2).order = i+i := by
      rw [pow_two, HahnSeries.order_mul (hn i) (hn i), hm]
    have hi : Function.Injective (fun i : ℤ => (m i)^2) := by
      intro i j hij
      have he := congrArg (fun z : k => z.order) hij
      change ((m i)^2).order = ((m j)^2).order at he
      rw [ho, ho] at he
      omega
    have hall (Q : Polynomial k) (hQ : Q ∈ S) : Q = 0 := by
      apply Q.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective hi).mono
      rintro y ⟨i, rfl⟩
      exact (hS _).mp ⟨m i, rfl⟩ Q hQ
    obtain ⟨u, hu⟩ := (hS (m 1)).mpr (by intro Q hQ; simp [hall Q hQ])
    have hnu : u ≠ 0 := by
      rintro rfl
      exact hn 1 (by simpa using hu.symm)
    have he := congrArg (fun z : k => z.order) hu
    change (u^2).order = (m 1).order at he
    rw [pow_two, HahnSeries.order_mul hnu hnu, hm] at he
    omega
