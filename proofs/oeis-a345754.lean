import OMAStatements.S_oeis_a345754
import Mathlib

open OMA.S_oeis_a345754

namespace P345754

open Finset

theorem per2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  rw [Matrix.permanent]
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide]
  rw [Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]
  ring

theorem step1 (n : ℕ) [NeZero n] :
    a n = Fintype.card {M : Matrix (Fin 2) (Fin 2) (ZMod n) // 2 * M 0 1 * M 1 0 = 0} := by
  rw [a, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro M _
  rw [per2, Matrix.det_fin_two]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

def eqv (n : ℕ) : {M : Matrix (Fin 2) (Fin 2) (ZMod n) // 2 * M 0 1 * M 1 0 = 0} ≃
    (ZMod n × ZMod n) × {p : ZMod n × ZMod n // 2 * p.1 * p.2 = 0} where
  toFun M := ((M.1 0 0, M.1 1 1), ⟨(M.1 0 1, M.1 1 0), M.2⟩)
  invFun x := ⟨!![x.1.1, x.2.1.1; x.2.1.2, x.1.2], by simpa using x.2.2⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv x := rfl

theorem step2 (n : ℕ) [NeZero n] :
    a n = n ^ 2 * Fintype.card {p : ZMod n × ZMod n // 2 * p.1 * p.2 = 0} := by
  rw [step1, Fintype.card_congr (eqv n), Fintype.card_prod, Fintype.card_prod, ZMod.card]
  ring

theorem count_mul (n : ℕ) [NeZero n] (m : ℕ) :
    (univ.filter (fun c : ZMod n => (m : ZMod n) * c = 0)).card = Nat.gcd m n := by
  have := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) m
  rw [Nat.card_zmod] at this
  rw [Nat.gcd_comm, ← this, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [nsmul_eq_mul])

theorem step3 (n : ℕ) [NeZero n] :
    Fintype.card {p : ZMod n × ZMod n // 2 * p.1 * p.2 = 0} =
      ∑ b : ZMod n, Nat.gcd (2 * b.val) n := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [← card_filter, ← count_mul n (2 * b.val)]
  congr 1
  apply Finset.filter_congr
  intro c _
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem step4 (n : ℕ) [NeZero n] :
    ∑ b : ZMod n, Nat.gcd (2 * b.val) n = A344372 n := by
  have h1 : ∑ b : ZMod n, Nat.gcd (2 * b.val) n = ∑ k ∈ range n, Nat.gcd (2 * k) n := by
    apply Finset.sum_nbij' (fun c : ZMod n => c.val) (fun k : ℕ => (k : ZMod n))
    · intro c _; simp [ZMod.val_lt c]
    · intro k _; simp
    · intro c _; exact ZMod.natCast_zmod_val c
    · intro k hk
      simp only [mem_range] at hk
      simp [ZMod.val_cast_of_lt hk]
    · intro c _; rfl
  rw [h1, A344372, range_eq_Ico, sum_eq_sum_Ico_succ_bot (NeZero.pos n),
    ← Ico_insert_right (NeZero.pos n), sum_insert (by simp)]
  simp

end P345754

theorem OMA.solution : type_of% @OMA.S_oeis_a345754.main := by
  intro n _
  rw [P345754.step2, P345754.step3, P345754.step4, mul_comm]
