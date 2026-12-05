import OMAReductions.R_oeis_a228574_R1
import Mathlib

namespace OMA.R_oeis_a228574_R1_H2_R1
open Matrix
open scoped Kronecker

/-- The prime-sum bipartite graph admits a perfect matching. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → ∃ σ : Equiv.Perm (Fin n), ∀ i,
    Nat.Prime (4 * (i.val + (σ i).val) + 5)

/-- When it has a perfect matching, the two parities of perfect matchings
have different counts in this family of graphs. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → (∃ σ : Equiv.Perm (Fin n), ∀ i,
    Nat.Prime (4 * (i.val + (σ i).val) + 5)) →
    ((Equiv.Perm.ofSign (α := Fin n) 1).filter (fun σ => ∀ i, Nat.Prime (4 * (i.val + (σ i).val) + 5))).card ≠
    ((Equiv.Perm.ofSign (α := Fin n) (-1)).filter (fun σ => ∀ i, Nat.Prime (4 * (i.val + (σ i).val) + 5))).card

/-- The fourth root of the original determinant is a prime-indicator Hankel
determinant of one quarter the matrix size. The four residue classes yield
four identical blocks, with the residue classes paired in reverse order. -/
theorem four_blocks (n : ℕ) :
    OMA.S_oeis_a228574.a (2*n) =
      (Matrix.of fun i j : Fin n =>
        if Nat.Prime (4 * (i.val + j.val) + 5) then (1:ℤ) else 0).det ^ 4 := by
  let e : Fin n × Fin 4 ≃ Fin (2*(2*n)) :=
    finProdFinEquiv.trans (finCongr (by omega))
  let H := Matrix.of fun i j : Fin n =>
    if Nat.Prime (4 * (i.val + j.val) + 5) then (1:ℤ) else 0
  let J := Matrix.of fun r s : Fin 4 => if r.val+s.val = 3 then (1:ℤ) else 0
  let M := Matrix.of fun i j : Fin (2*(2*n)) =>
    if (i.val+1+(j.val+1)).Prime ∧ (i.val+1+(j.val+1)) % 4 = 1 then (1:ℤ) else 0
  have blocks : M.submatrix e e = H ⊗ₖ J := by
    ext ⟨i,r⟩ ⟨j,s⟩
    change (if (r.val + 4*i.val + 1 + (s.val+4*j.val+1)).Prime ∧
      (r.val + 4*i.val + 1 + (s.val+4*j.val+1)) % 4 = 1 then (1:ℤ) else 0) =
      (if Nat.Prime (4*(i.val+j.val)+5) then 1 else 0) *
      (if r.val+s.val=3 then 1 else 0)
    by_cases h : r.val+s.val=3
    · have he : r.val+4*i.val+1+(s.val+4*j.val+1) = 4*(i.val+j.val)+5 := by omega
      simp [h,he,show (4*(i.val+j.val)+5) % 4 = 1 by omega]
    · have hr := r.isLt
      have hs := s.isLt
      simp [h,show (r.val+4*i.val+1+(s.val+4*j.val+1)) % 4 ≠ 1 by omega]
  have detJ : J.det = 1 := by
    norm_num [J, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix]
    decide
  change M.det = H.det ^ 4
  rw [← Matrix.det_submatrix_equiv_self e M,blocks,det_kronecker,detJ]
  simp

private theorem signed_count (n : ℕ) (s : ℤˣ) :
    (Matrix.of fun i j : Fin n => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).detp s =
      (((Equiv.Perm.ofSign (α := Fin n) s).filter
        (fun σ => ∀ i, Nat.Prime (4*(i.val+(σ i).val)+5))).card : ℤ) := by
  classical
  simp only [Matrix.detp, Matrix.of_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ i, Nat.Prime (4*(i.val+(σ i).val)+5)
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- A prime in each window [4n+1,8n-3] that is 1 modulo 4 gives an
involutive matching: reverse a suffix about the corresponding prime and
recursively match the remaining prefix. -/
theorem window_matching
    (window : ∀ n : ℕ, 0 < n → ∃ k < n, Nat.Prime (4 * (k+n) + 1)) : H1 := by
  have build (n : ℕ) : ∃ f : Fin n → Fin n, Function.Involutive f ∧
      ∀ i, Nat.Prime (4 * (i.val + (f i).val) + 5) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        exact ⟨id,fun _ => rfl,fun i => Fin.elim0 i⟩
      obtain ⟨k,hk,hp⟩ := window n (by omega)
      obtain ⟨g, hg, hgprime⟩ := ih k hk
      let f (i : Fin n) : Fin n := if hi : i.val < k then
        ⟨(g ⟨i.val,hi⟩).val, Nat.lt_trans (g _).isLt hk⟩ else
        ⟨k+n-1-i.val, by omega⟩
      refine ⟨f, ?_, ?_⟩
      · intro i
        by_cases hi : i.val < k
        · have hg' := hg ⟨i.val,hi⟩
          apply Fin.ext
          simpa [f, hi, (g ⟨i.val,hi⟩).isLt] using congrArg Fin.val hg'
        · have hs : ¬ k+n-1-i.val < k := by omega
          apply Fin.ext
          simp [f,hi,hs]
          omega
      · intro i
        by_cases hi : i.val < k
        · simpa [f,hi] using hgprime ⟨i.val,hi⟩
        · simpa [f,hi,show 4*(i.val + (k+n-1-i.val))+5 = 4*(k+n)+1 by omega] using hp
  intro n _
  obtain ⟨f,hf,hp⟩ := build n
  exact ⟨hf.toPerm f,hp⟩

theorem main : H1 → H2 → OMA.R_oeis_a228574_R1.H2 := by
  intro h1 h2 n hn
  rw [four_blocks, ne_eq, pow_eq_zero_iff (by decide : 4 ≠ 0), Matrix.det_eq_detp_sub_detp,
    signed_count, signed_count, sub_eq_zero]
  exact_mod_cast h2 n hn (h1 n hn)

/-- Nonvanishing also implies each of the two matching conditions. -/
theorem converse (h : OMA.R_oeis_a228574_R1.H2) : H1 ∧ H2 := by
  have diff (n : ℕ) (hn : 9 < n) := h n hn
  simp only [four_blocks, ne_eq, pow_eq_zero_iff (by decide : 4 ≠ 0),
    Matrix.det_eq_detp_sub_detp, signed_count, sub_eq_zero, Nat.cast_inj] at diff
  refine ⟨?_, fun n hn _ => diff n hn⟩
  intro n hn
  by_contra! hnone
  have none (σ : Equiv.Perm (Fin n)) :
      ¬ ∀ i, Nat.Prime (4 * (i.val+(σ i).val)+5) := by simpa using hnone σ
  exact diff n hn (by simp [none])

end OMA.R_oeis_a228574_R1_H2_R1
