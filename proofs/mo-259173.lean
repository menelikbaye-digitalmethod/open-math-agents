import OMAStatements.S_mo_259173
import Mathlib

-- Proof: lifting x to x + p z is affine in z modulo p^2, so each fibre over a residue mod p is an
-- affine F_p-space of dimension at least n minus the number of nonconstant f_i; pigeonhole.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_259173
open OMA.S_mo_259173 MvPolynomial

/-- The point `x + p * a`. -/
def sh (p : ℕ) {n : ℕ} (x a : Fin n → ZMod (p ^ 2)) : Fin n → ZMod (p ^ 2) :=
  fun j => x j + (p : ZMod (p ^ 2)) * a j

/-- Lift a vector of residues below `p` to `ZMod (p ^ 2)`. -/
def lft (p : ℕ) {n : ℕ} (z : Fin n → Fin p) : Fin n → ZMod (p ^ 2) :=
  fun j => ((z j : ℕ) : ZMod (p ^ 2))

/-- First-order expansion: shifting by multiples of `p` is affine modulo `p ^ 2`,
and moves the value only by a multiple of `p`. -/
lemma key (p : ℕ) {n : ℕ} (x : Fin n → ZMod (p ^ 2)) (f : MvPolynomial (Fin n) (ZMod (p ^ 2))) :
    ∀ a b : Fin n → ZMod (p ^ 2),
      eval (sh p x (a + b)) f + eval x f = eval (sh p x a) f + eval (sh p x b) f ∧
      (p : ZMod (p ^ 2)) * (eval (sh p x a) f - eval x f) = 0 := by
  have hp2 : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  induction f using MvPolynomial.induction_on with
  | C c => intro a b; simp
  | add f g hf hg =>
    intro a b
    obtain ⟨hf1, hf2⟩ := hf a b
    obtain ⟨hg1, hg2⟩ := hg a b
    simp only [map_add]
    exact ⟨by linear_combination hf1 + hg1, by linear_combination hf2 + hg2⟩
  | mul_X f j hf =>
    intro a b
    obtain ⟨h1, ha⟩ := hf a b
    obtain ⟨_, hab⟩ := hf (a + b) 0
    obtain ⟨_, hb⟩ := hf b 0
    have ex : ∀ c : Fin n → ZMod (p ^ 2),
        eval (sh p x c) (f * X j) = eval (sh p x c) f * (x j + (p : ZMod (p ^ 2)) * c j) := by
      intro c; simp [sh]
    have e0 : eval x (f * X j) = eval x f * x j := by simp
    rw [ex, ex, ex, e0]
    generalize eval (sh p x (a + b)) f = A at *
    generalize eval (sh p x a) f = Fa at *
    generalize eval (sh p x b) f = Fb at *
    generalize eval x f = F0 at *
    simp only [Pi.add_apply]
    exact ⟨by linear_combination (x j) * h1 + (a j) * (hab - ha) + (b j) * (hab - hb),
      by linear_combination (x j) * ha + (a j * Fa) * hp2⟩

lemma dvd_val_of_mul_eq_zero {p : ℕ} (hp : 0 < p) (c : ZMod (p ^ 2))
    (h : (p : ZMod (p ^ 2)) * c = 0) : p ∣ c.val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have h2 : ((p * c.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨m, hm⟩ := h2
  exact ⟨m, Nat.eq_of_mul_eq_mul_left hp (by rw [hm]; ring)⟩

lemma lift_inj {p : ℕ} (hp : 0 < p) (u v : Fin p)
    (h : (p : ZMod (p ^ 2)) * ((u : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * ((v : ℕ) : ZMod (p ^ 2))) :
    u = v := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff'] at h
  have hu : p * (u : ℕ) < p ^ 2 := by have := u.isLt; rw [pow_two]; nlinarith
  have hv : p * (v : ℕ) < p ^ 2 := by have := v.isLt; rw [pow_two]; nlinarith
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp h)

theorem solution : ∀ (p : ℕ), p.Prime → ∀ (n k : ℕ) (f : Fin k → MvPolynomial (Fin n) (ZMod (p ^ 2))),
    ∑ i, (f i).totalDegree < n →
    ¬ ∃! x : Fin n → ZMod (p ^ 2), ∀ i, MvPolynomial.eval x (f i) = 0 := by
  intro p hp n k f hdeg huniq
  obtain ⟨x, hx, hxu⟩ := huniq
  have hp0 : 0 < p := hp.pos
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hconst : ∀ i, (f i).totalDegree = 0 → ∀ y, eval y (f i) = 0 := by
    intro i hi y
    have h1 := totalDegree_eq_zero_iff_eq_C.mp hi
    have h2 := hx i
    rw [h1, eval_C] at h2 ⊢
    exact h2
  have hmul : ∀ i (a : Fin n → ZMod (p ^ 2)), (p : ZMod (p ^ 2)) * eval (sh p x a) (f i) = 0 := by
    intro i a
    have := (key p x (f i) a 0).2
    rw [hx i, sub_zero] at this
    exact this
  have hlt : ∀ c : ZMod (p ^ 2), c.val / p < p := by
    intro c
    have := ZMod.val_lt c
    rw [Nat.div_lt_iff_lt_mul hp0]
    exact this.trans_eq (sq p)
  let S := {i : Fin k // (f i).totalDegree ≠ 0}
  let g : (Fin n → Fin p) → (S → Fin p) :=
    fun z i => ⟨(eval (sh p x (lft p z)) (f i.1)).val / p, hlt _⟩
  have hcardS : Fintype.card S ≤ ∑ i, (f i).totalDegree := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
    calc ∑ i ∈ Finset.univ.filter (fun i => (f i).totalDegree ≠ 0), 1
        ≤ ∑ i ∈ Finset.univ.filter (fun i => (f i).totalDegree ≠ 0), (f i).totalDegree :=
          Finset.sum_le_sum (fun i hi => by
            rw [Finset.mem_filter] at hi
            omega)
      _ ≤ ∑ i, (f i).totalDegree :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcard : Fintype.card (S → Fin p) < Fintype.card (Fin n → Fin p) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact pow_lt_pow_right₀ hp.one_lt (by omega)
  obtain ⟨z1, z2, hne, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have heq : ∀ i, eval (sh p x (lft p z1)) (f i) = eval (sh p x (lft p z2)) (f i) := by
    intro i
    by_cases hi : (f i).totalDegree = 0
    · rw [hconst i hi, hconst i hi]
    · have h : (eval (sh p x (lft p z1)) (f i)).val / p = (eval (sh p x (lft p z2)) (f i)).val / p :=
        congrArg Fin.val (congrFun hg ⟨i, hi⟩)
      apply ZMod.val_injective
      have e1 := Nat.div_mul_cancel (dvd_val_of_mul_eq_zero hp0 _ (hmul i (lft p z1)))
      have e2 := Nat.div_mul_cancel (dvd_val_of_mul_eq_zero hp0 _ (hmul i (lft p z2)))
      rw [← e1, ← e2, h]
  have hsol : ∀ i, eval (sh p x (lft p z1 - lft p z2)) (f i) = 0 := by
    intro i
    have := (key p x (f i) (lft p z1 - lft p z2) (lft p z2)).1
    rw [sub_add_cancel, hx i, add_zero, heq i] at this
    linear_combination (-1 : ZMod (p ^ 2)) * this
  have hyx := hxu _ hsol
  apply hne
  funext j
  have hj := congrFun hyx j
  simp only [sh, lft, Pi.sub_apply] at hj
  apply lift_inj hp0
  linear_combination hj

end OMA.P_mo_259173

theorem OMA.solution : type_of% @OMA.S_mo_259173.main := OMA.P_mo_259173.solution
