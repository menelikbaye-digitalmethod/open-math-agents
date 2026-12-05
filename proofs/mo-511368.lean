import OMAStatements.S_mo_511368
import Mathlib
open OMA.S_mo_511368
private def prodL {A B} [Fintype A] [Fintype B] (x : Law A) (z : Law B) : Law (A × B) :=
  ⟨fun i => x.p i.1 * z.p i.2, fun i => mul_nonneg (x.pos _) (z.pos _), by simp [Fintype.sum_prod_type, ← Finset.mul_sum, z.total, x.total]⟩
private theorem calcP {A B} [Fintype A] [Fintype B] (x : Law A) (z : Law B) (f : A → ℝ) (k : B → ℝ) :
    (∑ i : A × B, (prodL x z).p i * (f i.1 + k i.2)) = (∑ i, x.p i * f i) + ∑ j, z.p j * k j := by
  simp only [prodL, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [mul_right_comm _ (z.p _) (f _), ← Finset.mul_sum, z.total, mul_one]
  · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, x.total, one_mul]
private noncomputable def mix {A B} [Fintype A] [Fintype B] (x : Law A) (z : Law B) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : Law (A ⊕ B) := by
  refine ⟨Sum.elim (fun i => c/(a+c)*x.p i) (fun i => a/(a+c)*z.p i), ?_, ?_⟩
  · intro i; cases i with
    | inl i => exact mul_nonneg (by positivity) (x.pos i)
    | inr i => exact mul_nonneg (by positivity) (z.pos i)
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, x.total, z.total, mul_one]
    field_simp [ne_of_gt (add_pos ha hc)] <;> ring
private theorem factors {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : 0 < r*s) : 0 < r ∧ 0 < s := by
  constructor
  · exact lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hh hs)) h
  · exact lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr hh)) h
private theorem support {r s : ℝ} (hs : 0 ≤ s) (h : 0 < r*s) : 0 < s := by
  by_contra! hn
  have : s = 0 := le_antisymm hn hs
  simp [this] at h
theorem OMA.solution : type_of% @OMA.S_mo_511368.main := by
  intro A B C D _ _ _ _ g h a b c d ha hb hc hd hg hh
  obtain ⟨x,y,hu,hus,hv,hvs⟩ := hg
  obtain ⟨z,w,ku,kus,kv,kvs⟩ := hh
  constructor
  · refine ⟨prodL x z, prodL y w, ?_, ?_, ?_, ?_⟩
    · intro i; rw [show (∑ j, (prodL y w).p j * (series g h).u i j) = _ from calcP y w (g.u i.1) (h.u i.2)]; exact add_le_add (hu _) (ku _)
    · intro i hi; obtain ⟨h1,h2⟩ := factors (x.pos i.1) (z.pos i.2) hi; rw [show (∑ j, (prodL y w).p j * (series g h).u i j) = _ from calcP y w (g.u i.1) (h.u i.2), hus _ h1, kus _ h2]
    · intro j; rw [show (∑ i, (prodL x z).p i * (series g h).v i j) = _ from calcP x z (fun i => g.v i j.1) (fun i => h.v i j.2)]; exact add_le_add (hv _) (kv _)
    · intro j hj; obtain ⟨h1,h2⟩ := factors (y.pos j.1) (w.pos j.2) hj; rw [show (∑ i, (prodL x z).p i * (series g h).v i j) = _ from calcP x z (fun i => g.v i j.1) (fun i => h.v i j.2), hvs _ h1, kvs _ h2]
  · refine ⟨mix x z b d hb hd, mix y w a c ha hc, ?_, ?_, ?_, ?_⟩ <;> intro i <;> cases i <;> rename_i i <;> simp only [parallel, mix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, block, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_assoc, ← Finset.mul_sum]
    · exact (mul_le_mul_of_nonneg_left (hu i) (show 0 ≤ c/(a+c) by positivity)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left (ku i) (show 0 ≤ a/(a+c) by positivity)).trans_eq (by ring)
    · intro hi; rw [hus i (support (x.pos i) hi)]; ring
    · intro hi; rw [kus i (support (z.pos i) hi)]; ring
    · exact (mul_le_mul_of_nonneg_left (hv i) (show 0 ≤ d/(b+d) by positivity)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left (kv i) (show 0 ≤ b/(b+d) by positivity)).trans_eq (by ring)
    · intro hi; rw [hvs i (support (y.pos i) hi)]; ring
    · intro hi; rw [kvs i (support (w.pos i) hi)]; ring
