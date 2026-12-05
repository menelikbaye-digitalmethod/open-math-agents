import OMAStatements.S_mo_469250
import Mathlib

open OMA.S_mo_469250

private noncomputable def d (z h : ℂ) := z.re * h.re + z.im * h.im

private theorem entry (z h : ℂ) (w : ℝ) : HasDerivAt (fun t : ℝ => w * Complex.normSq (z + t • h)) (2*w*d z h) 0 := by
  have a := ((hasDerivAt_id' (0 : ℝ)).mul_const h.re).const_add z.re
  have b := ((hasDerivAt_id' (0 : ℝ)).mul_const h.im).const_add z.im
  have e := ((a.fun_mul a).add (b.fun_mul b)).const_mul w
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  simp only [one_mul, zero_mul, add_zero] at e
  rw [show 2*w*d z h = w*(h.re*z.re + z.re*h.re + (h.im*z.im + z.im*h.im)) by unfold d; ring]
  exact e

private theorem projection {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℂ) (hs : H.IsSymm) : frob (sym G) H = frob G H := by
  have swap : (∑ p, ∑ q, d (G q p) (H p q)) = ∑ p, ∑ q, d (G p q) (H p q) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs.apply i j]
  change (∑ p, ∑ q, d (sym G p q) (H p q)) = _
  have he (p q : Fin n) : d (sym G p q) (H p q) = (d (G p q) (H p q) + d (G q p) (H p q))/2 := by
    simp [d, sym, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
  simp only [he, ← Finset.sum_div, Finset.sum_add_distrib, swap]
  change (_ + _)/2 = ∑ p, ∑ q, d (G p q) (H p q)
  ring

private theorem algebraic {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m) (Fin n) ℝ) (L H : Matrix (Fin n) (Fin n) ℂ) :
  (∑ i, ∑ q, 2*W i q*d ((A*L) i q) ((A*H) i q)) = frob (ambient A W L) H := by
  let Z := A*L
  let F := fun (i : Fin m) (p q : Fin n) => d ((2*W i q) • (star (A i p) * Z i q)) (H p q)
  have first (i : Fin m) (q : Fin n) : 2*W i q*d (Z i q) ((A*H) i q) = ∑ p, F i p q := by
    simp only [Matrix.mul_apply, d, Complex.re_sum, Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp [F, d, Complex.mul_re, Complex.mul_im]; ring
  have last (p q : Fin n) : d (ambient A W L p q) (H p q) = ∑ i, F i p q := by
    simp [ambient, d, F, Z, Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_add_distrib]
  change (∑ i, ∑ q, 2*W i q*d (Z i q) ((A*H) i q)) = ∑ p, ∑ q, d (ambient A W L p q) (H p q)
  simp only [first, last]
  calc
    _ = ∑ i, ∑ p, ∑ q, F i p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ q, F i p q := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_469250.main := by
  intro m n A W L hs
  dsimp only
  have hg : (sym (ambient A W L)).IsSymm := Matrix.IsSymm.ext fun i j => by simp [sym, add_comm]
  refine ⟨hg, fun α => hs.sub (hg.smul α), fun H hH => ?_⟩
  rw [projection _ _ hH, ← algebraic]
  unfold loss
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun q _ => entry _ _ _
