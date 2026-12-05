import OMAStatements.S_mo_487715
import Mathlib

open Polynomial Finset OMA.S_mo_487715
open scoped ComplexConjugate

private lemma freqs {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n)) (z : ℂ) :
    z ^ n = -1 ↔ ∃ i < n, frequency ζ i = z := by
  have hw : IsPrimitiveRoot (ζ ^ 2) n := IsPrimitiveRoot.pow (by omega) hζ rfl
  have hhalf : ζ ^ n = -1 :=
    (IsPrimitiveRoot.pow (by omega : 0 < 2 * n) hζ (mul_comm 2 n)).eq_neg_one_of_two_right
  have e := congrArg (eval z) (X_pow_sub_C_eq_prod hw hn hhalf)
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at e
  rw [← sub_eq_zero, e, prod_eq_zero_iff]
  simp only [sub_eq_zero, mem_range, frequency, pow_add, pow_one, pow_mul, eq_comm (a := z)]

private lemma orth {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n))
    {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ k ∈ range n, frequency ζ k ^ a * conj (frequency ζ k ^ b) =
      if a = b then (n : ℂ) else 0 := by
  let w := ζ ^ 2
  have hw : IsPrimitiveRoot w n := IsPrimitiveRoot.pow (by omega) hζ rfl
  have nζ := hζ.norm'_eq_one (by omega)
  have nw := hw.norm'_eq_one hn.ne'
  let u := w ^ a * conj (w ^ b)
  have htw (k c : ℕ) : frequency ζ k ^ c = ζ ^ c * (w ^ c) ^ k := by
    simp only [frequency, w, pow_add, pow_one, mul_pow, ← pow_mul]; ring
  have hfac : ∑ k ∈ range n, frequency ζ k ^ a * conj (frequency ζ k ^ b) =
      (ζ ^ a * conj (ζ ^ b)) * ∑ k ∈ range n, u ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    simp only [htw, map_mul, map_pow, u, mul_pow]; ring
  rw [hfac]; split_ifs with hab
  · subst hab
    have hu : u = 1 := by simp [u, Complex.mul_conj', norm_pow, nw]
    rw [Complex.mul_conj']; simp [hu, norm_pow, nζ]
  · have hu : u ≠ 1 := fun hh => hab <| hw.pow_inj ha hb <| mul_right_cancel₀
      (show conj (w ^ b) ≠ 0 by simpa using pow_ne_zero b (hw.ne_zero hn.ne'))
      (hh.trans (by rw [Complex.mul_conj']; simp [norm_pow, nw]))
    have huN : u ^ n = 1 := by
      have hp (i : ℕ) : (w ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow]
      simp [u, mul_pow, ← map_pow, hp]
    rw [geom_sum_eq hu, huN, sub_self, zero_div, mul_zero]

private lemma parseval {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n)) (f : ℕ → ℂ) :
    ∑ k ∈ range n, ‖∑ a ∈ range n, f a * frequency ζ k ^ a‖ ^ 2 =
      (n : ℝ) * ∑ a ∈ range n, ‖f a‖ ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  simp only [← Complex.mul_conj']
  calc _ = ∑ k ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n,
        (f a * conj (f b)) * (frequency ζ k ^ a * conj (frequency ζ k ^ b)) := by
        simp only [map_sum, map_mul, sum_mul, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = ∑ a ∈ range n, ∑ b ∈ range n, (f a * conj (f b)) *
        ∑ k ∈ range n, frequency ζ k ^ a * conj (frequency ζ k ^ b) := by
      rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]; simp only [mul_sum]
    _ = _ := by
      rw [mul_sum]; refine sum_congr rfl fun a ha => ?_
      rw [sum_eq_single_of_mem a ha, orth hn hζ (mem_range.mp ha) (mem_range.mp ha), if_pos rfl, mul_comm]
      intro b hb hba; rw [orth hn hζ (mem_range.mp ha) (mem_range.mp hb), if_neg hba.symm, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_487715.main := by
  intro d n ζ hζ
  have hn : 0 < n := by positivity
  refine ⟨fun i _ => hζ.pow_of_coprime _ <| by
    have ho : Odd (2 * i + 1) := ⟨i, rfl⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨ho.coprime_two_right, ho.coprime_two_right.pow_right d⟩,
    freqs hn hζ, fun m s c => ?_⟩
  rw [mul_sum]
  have hterm (p : ℤ[X]) : (n : ℝ) * coefficientNormSq n (representative n (c * p)) =
      ∑ j ∈ range n, ‖aeval (frequency ζ j) c‖ ^ 2 * ‖aeval (frequency ζ j) p‖ ^ 2 := by
    let f := representative n (c * p)
    have hdeg : f.natDegree < n := by
      have H := natDegree_modByMonic_lt (c * p)
        (monic_X_pow_add_C (1 : ℤ) hn.ne') (X_pow_add_C_ne_one hn 1)
      rw [natDegree_X_pow_add_C] at H
      simpa only [f, representative, C_1] using H
    refine (parseval hn hζ fun k => (f.coeff k : ℂ)).symm.trans (sum_congr rfl fun j hj => ?_)
    have ht : frequency ζ j ^ n = -1 := (freqs hn hζ _).mpr ⟨j, mem_range.mp hj, rfl⟩
    have hev : aeval (frequency ζ j) f = aeval (frequency ζ j) (c * p) :=
      aeval_modByMonic_eq_self_of_root (by simp [ht])
    rw [aeval_eq_sum_range' hdeg, map_mul] at hev
    simp only [zsmul_eq_mul] at hev
    rw [hev, norm_mul, mul_pow]
  simp_rw [hterm]
  rw [sum_comm]; simp only [mul_sum]
