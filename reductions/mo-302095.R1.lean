import OMAStatements.S_mo_302095
import Mathlib

/-!
# Möbius Hankel determinants at binary singular blocks

Credit: @sturdy4days

Zhi-Wei Sun asked whether both determinants are nonzero for every positive
size in MathOverflow question 302095. The two child statements test rational
monic recurrences at orders where a binary column dependence exists. At
arbitrarily large common sizes both original integer determinants are odd.

Source: https://mathoverflow.net/questions/302095
-/

namespace OMA.R_mo_302095_R1

def H1 : Prop :=
  let a (k : ℕ) : ℤ := ArithmeticFunction.moebius (k+1)
  ∀ n : ℕ,
    (∃ v : Fin (n+1) → ZMod 2, v ≠ 0 ∧
      ∀ i : Fin (n+1), ∑ j : Fin (n+1), (a (i.val+j.val) : ZMod 2) * v j = 0) →
    ∀ c : Fin n → ℚ,
      (∀ i < n, (a (i+n) : ℚ) + ∑ j : Fin n, c j * (a (i+j.val) : ℚ) = 0) →
      (a (n+n) : ℚ) + ∑ j : Fin n, c j * (a (n+j.val) : ℚ) ≠ 0

def H2 : Prop :=
  let a (k : ℕ) : ℤ := ArithmeticFunction.moebius (k+2)^2
  ∀ n : ℕ,
    (∃ v : Fin (n+1) → ZMod 2, v ≠ 0 ∧
      ∀ i : Fin (n+1), ∑ j : Fin (n+1), (a (i.val+j.val) : ZMod 2) * v j = 0) →
    ∀ c : Fin n → ℚ,
      (∀ i < n, (a (i+n) : ℚ) + ∑ j : Fin n, c j * (a (i+j.val) : ℚ) = 0) →
      (a (n+n) : ℚ) + ∑ j : Fin n, c j * (a (n+j.val) : ℚ) ≠ 0

end OMA.R_mo_302095_R1

namespace MobiusHankel
open Matrix Finset

set_option maxHeartbeats 2000000 in
/-- A recurrence criterion for two adjacent sequences of principal Hankel minors:
a sequence over a field that satisfies no monic linear recurrence from its first term
has arbitrarily large orders with both the original and once-shifted determinant nonzero. -/
theorem unbounded_pair {F : Type*} [Field F] (a : ℕ → F)
    (hnon : ∀ (n : ℕ) (c : Fin n → F), ∃ i,
      a (i+n) + ∑ j : Fin n, c j * a (i+j.val) ≠ 0)
    (B : ℕ) : ∃ n>B, (Matrix.of (fun i j : Fin n => a (i.val+j.val))).det ≠ 0 ∧
      (Matrix.of (fun i j : Fin n => a ((i.val+j.val)+1))).det ≠ 0 := by
  classical
  let H (a : ℕ → F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j => a (i.val+j.val)
  let res (a : ℕ → F) {n : ℕ} (c : Fin n → F) (i : ℕ) : F :=
    a (i+n) + ∑ j : Fin n, c j * a (i+j.val)
  let constant {n : ℕ} (c : Fin n → F) : F := if h : 0<n then c ⟨0,h⟩ else 1
  have annihilator (a : ℕ → F) (n : ℕ) (hn : (H a n).det ≠ 0) :
      ∃ c : Fin n → F, ∀ i < n, res a c i = 0 := by
    classical
    let v : Fin n → F := fun i => -a (i.val+n)
    let c := (H a n)⁻¹ *ᵥ v
    have e : H a n *ᵥ c = v := by
      dsimp only [c]
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), one_mulVec]
    refine ⟨c, fun i hi => ?_⟩
    have ei := congrFun e (⟨i,hi⟩ : Fin n)
    change (∑ j : Fin n, a (i+j.val) * c j) = -a (i+n) at ei
    simp only [res, mul_comm (c _) _, ei, add_neg_cancel]
  have first_failure (a : ℕ → F)
      (hnon : ∀ (n : ℕ) (c : Fin n → F), ∃ i, res a c i ≠ 0)
      (n : ℕ) (hn : (H a n).det ≠ 0) :
      ∃ (t : ℕ) (c : Fin n → F), n ≤ t ∧ (∀ i < t, res a c i = 0) ∧ res a c t ≠ 0 := by
    classical
    obtain ⟨c,hc⟩ := annihilator a n hn
    have ex := hnon n c
    refine ⟨Nat.find ex,c,?_,?_,Nat.find_spec ex⟩
    · by_contra! h
      exact Nat.find_spec ex (hc _ h)
    · intro i hi
      simpa using Nat.find_min ex hi
  let pairing (a q : ℕ → F) (n i : ℕ) : F :=
    ∑ j ∈ range (n+1), q j * a (i+j)
  have remove_constant (a q : ℕ → F) (n i : ℕ) (hq : q 0=0) :
      pairing a q n i = ∑ j ∈ range n, q (j+1)*a (i+(j+1)) := by
    simp only [pairing]
    rw [sum_range_succ']
    simp [hq]
  have pairing_comm (a q Q : ℕ → F) (n r : ℕ) (hq : q 0=0) (hQ : Q 0=0) :
      ∑ i ∈ range r, Q (i+1)*pairing a q n i =
        ∑ j ∈ range n, q (j+1)*pairing a Q r j := by
    simp_rw [remove_constant a q n _ hq, remove_constant a Q r _ hQ, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [show i+(j+1)=j+(i+1) by omega]
    ring
  have separated_constants (a q Q : ℕ → F) (n r : ℕ) (nr : n<r)
      (top : Q r = 1) (before : ∀ i, i<r-1 → pairing a q n i=0)
      (at_last : pairing a q n (r-1) ≠ 0) (upper : ∀ j, j<n → pairing a Q r j=0) :
      q 0 ≠ 0 ∨ Q 0 ≠ 0 := by
    by_contra! both
    obtain ⟨q0,Q0⟩ := both
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.succ_sub_one] at before at_last
      have h := pairing_comm a q Q n (r+1) q0 Q0
      have lo : ∑ i ∈ range r, Q (i+1)*pairing a q n i = 0 :=
        sum_eq_zero fun i hi => by rw [before i (mem_range.mp hi),mul_zero]
      have hi : ∑ j ∈ range n, q (j+1)*pairing a Q (r+1) j = 0 :=
        sum_eq_zero fun j hj => by rw [upper j (mem_range.mp hj),mul_zero]
      rw [sum_range_succ, lo, zero_add, top, one_mul, hi] at h
      exact at_last h
  let extended {n : ℕ} (c : Fin n → F) (j : ℕ) : F :=
    if h : j<n then c ⟨j,h⟩ else 1
  have pairing_extended (a : ℕ → F) {n : ℕ} (c : Fin n → F) (i : ℕ) :
      pairing a (extended c) n i = res a c i := by
    have coeffs : ∑ j ∈ range n, extended c j * a (i+j) = ∑ j : Fin n, c j * a (i+j.val) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => extended c j * a (i+j)) n]
      apply sum_congr rfl
      intro j _
      simp [extended,j.isLt]
    simp only [pairing]
    rw [sum_range_succ, coeffs]
    simp [extended, res, add_comm]
  have consecutive_not_both_zero (a : ℕ → F) {n r : ℕ} (nr : n<r)
      (c : Fin n → F) (d : Fin r → F)
      (before : ∀ i, i<r-1 → res a c i=0) (at_last : res a c (r-1) ≠ 0)
      (upper : ∀ i, i<r → res a d i=0) :
      constant c ≠ 0 ∨ constant d ≠ 0 := by
    change extended c 0 ≠ 0 ∨ extended d 0 ≠ 0
    exact separated_constants a _ _ n r nr (by simp [extended])
      (fun i hi => by simpa only [pairing_extended] using before i hi)
      (by simpa only [pairing_extended] using at_last)
      (fun i hi => by simpa only [pairing_extended] using upper i (hi.trans nr))
  have regular_antidiagonal {s : ℕ} (D : Matrix (Fin (s+1)) (Fin (s+1)) F)
      (hz : ∀ i j, i.val+j.val<s → D i j=0)
      (hn : ∀ i, D i i.rev ≠ 0) : D.det ≠ 0 := by
    intro h
    have hd : (D.submatrix id (Fin.revPerm (n:=s+1))).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular]
      · apply Finset.prod_ne_zero_iff.mpr
        exact fun i _ => hn i
      · intro i j hij
        apply hz
        simp only [id_eq, Fin.revPerm_apply, Fin.val_rev]
        change i.val<j.val at hij
        omega
    exact hd (by rw [Matrix.det_permute',h,mul_zero])
  let Ix (n s : ℕ) := Fin n ⊕ Fin (s+1)
  let place {n s : ℕ} (u : Fin (s+1)) (k : Fin n) : Ix n s :=
    finSumFinEquiv.symm ⟨u.val+k.val,by omega⟩
  let rows {n s : ℕ} (c : Fin n → F) : Matrix (Ix n s) (Ix n s) F :=
    fun r => match r with
      | .inl i => Pi.single (.inl i) 1
      | .inr u => Pi.single (.inr u) 1 + ∑ k : Fin n, Pi.single (place u k) (c k)
  have apply_single {I : Type} [Fintype I] [DecidableEq I] (j : I) (v : F) (f : I → F) :
      ∑ k, (Pi.single j v : I → F) k * f k = v * f j := by
    classical
    simp [Pi.single_apply, ite_mul]
  have lower_rows (a : ℕ → F) {n s : ℕ} (c : Fin n → F)
      (u : Fin (s+1)) (j : Ix n s) :
      (rows (s:=s) c * (H a (n+(s+1))).submatrix finSumFinEquiv finSumFinEquiv) (.inr u) j =
        res a c (u.val + (finSumFinEquiv j).val) := by
    classical
    rw [Matrix.mul_apply]
    simp only [rows,Pi.add_apply,Finset.sum_apply,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
    rw [apply_single,Finset.sum_comm]
    simp only [apply_single,one_mul, Matrix.submatrix_apply,H, Matrix.of_apply, place,
      Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, res]
    congr 1
    · congr 1
      omega
    · apply Finset.sum_congr rfl
      intro k _
      congr 2
      omega
  have jump_det (a : ℕ → F) {n s : ℕ} (c : Fin n → F)
      (hH : (H a n).det ≠ 0) (hzero : ∀ i < n+s, res a c i=0)
      (hlead : res a c (n+s)≠0) : (H a (n+s+1)).det ≠ 0 := by
    classical
    let J := (H a (n+(s+1))).submatrix finSumFinEquiv finSumFinEquiv
    let B : Matrix (Fin n) (Fin (s+1)) F := Matrix.of fun i j => a (i.val+(n+j.val))
    let D : Matrix (Fin (s+1)) (Fin (s+1)) F := Matrix.of fun i j => res a c (i.val+(n+j.val))
    have eq : rows (s:=s) c * J = Matrix.fromBlocks (H a n) B 0 D := by
      ext i j
      cases i with
      | inl i =>
        rw [Matrix.mul_apply]
        change (∑ k, (Pi.single (.inl i : Ix n s) (1:F) : Ix n s → F) k * J k j) = _
        rw [apply_single, one_mul]
        cases j <;> rfl
      | inr i =>
        rw [show (rows (s:=s) c * J) (.inr i) j = _ from lower_rows a c i j]
        cases j with
        | inl j =>
          apply hzero
          change i.val+j.val<n+s
          omega
        | inr j => rfl
    have hnD : D.det ≠ 0 := by
      apply regular_antidiagonal
      · intro i j h
        apply hzero
        omega
      · intro i
        change res a c (i.val+(n+(i.rev).val)) ≠ 0
        simpa only [show i.val+(n+(i.rev).val)=n+s by simp [Fin.val_rev]; omega] using hlead
    have reg : (rows (s:=s) c * J).det ≠ 0 := by
      rw [eq, Matrix.det_fromBlocks_zero₂₁]
      exact mul_ne_zero hH hnD
    rw [Matrix.det_mul] at reg
    intro bad
    apply reg
    have z : J.det=0 := by
      dsimp only [J]
      rw [Matrix.det_submatrix_equiv_self, show n+(s+1) = n+s+1 by omega]
      exact bad
    rw [z,mul_zero]
  have det_shift (s : ℕ → F) (n : ℕ)
      (c : Fin n → F) (orth : ∀ i < n, res s c i = 0) :
      (H (fun k => s (k+1)) n).det = (-1:F)^n * constant c * (H s n).det := by
    cases n with
    | zero => simp [constant,H]
    | succ m =>
      let A := H s (m+1)
      let h (i : Fin (m+1)) := ∑ j : Fin (m+1), (-c j) * A i j
      let C := A.updateCol 0 h
      have hn (i : Fin (m+1)) : h i = s (i.val+(m+1)) := by
        have eq := orth i.val i.isLt
        simp only [h,A,H,Matrix.of_apply,neg_mul,sum_neg_distrib]
        exact neg_eq_of_add_eq_zero_left eq
      have mat : H (fun k => s (k+1)) (m+1) = C.submatrix id (finRotate (m+1)) := by
        ext i j
        obtain ⟨j,hj⟩ := j
        by_cases hlt : j < m
        · change s (i.val+j+1)=A.updateCol 0 h i (finRotate (m+1) ⟨j,hj⟩)
          have ne : (⟨j+1,Nat.succ_lt_succ hlt⟩ : Fin (m+1)) ≠ 0 := by
            intro he
            have eq := congrArg Fin.val he
            simp at eq
          rw [finRotate_of_lt hlt,Matrix.updateCol_ne ne]
          simp [A,H,Nat.add_assoc]
        · have last : j=m := by omega
          subst j
          change s (i.val+m+1)=A.updateCol 0 h i (finRotate (m+1) (Fin.last m))
          rw [finRotate_last,Matrix.updateCol_self,hn]
          simp [Nat.add_assoc]
      have detC : C.det = (-c 0) * A.det := Matrix.det_updateCol_sum A 0 (fun j => -c j)
      rw [mat,Matrix.det_permute',detC,sign_finRotate]
      simp [constant,pow_succ,A,mul_assoc]
  have unbounded_pair_from_jump (a : ℕ → F)
      (hnon : ∀ (n : ℕ) (c : Fin n → F), ∃ i, res a c i ≠ 0)
      (jump : ∀ {n s : ℕ} (c : Fin n → F), (H a n).det ≠ 0 →
        (∀ i < n+s, res a c i=0) → res a c (n+s) ≠ 0 → (H a (n+s+1)).det ≠ 0)
      (shift : ∀ {n : ℕ} (c : Fin n → F), (H a n).det ≠ 0 →
        (∀ i<n, res a c i=0) → constant c ≠ 0 → (H (fun k => a (k+1)) n).det ≠ 0)
      (B : ℕ) : ∃ n>B, (H a n).det ≠ 0 ∧ (H (fun k => a (k+1)) n).det ≠ 0 := by
    have later {n : ℕ} (hn : (H a n).det ≠ 0) :
        ∃ (t : ℕ) (c : Fin n → F), n≤t ∧ (∀ i<t, res a c i=0) ∧
          res a c t ≠ 0 ∧ (H a (t+1)).det ≠ 0 := by
      obtain ⟨t,c,ht,h0,h1⟩ := first_failure a hnon n hn
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
      exact ⟨n+d,c,ht,h0,h1,jump c hn h0 h1⟩
    have arbitrarily (k : ℕ) : ∃ n ≥ k, (H a n).det ≠ 0 := by
      induction k with
      | zero => exact ⟨0,Nat.zero_le _,by simp⟩
      | succ k ih =>
        obtain ⟨n,hn,hH⟩ := ih
        obtain ⟨t,c,ht,h0,h1,hT⟩ := later hH
        exact ⟨t+1,by omega,hT⟩
    obtain ⟨n,hn,hH⟩ := arbitrarily (B+1)
    obtain ⟨t,c,ht,h0,h1,hT⟩ := later hH
    obtain ⟨d,hd⟩ := annihilator a (t+1) hT
    rcases consecutive_not_both_zero a (show n<t+1 by omega) c d (by simpa using h0)
      (by simpa using h1) hd with hc | he
    · exact ⟨n,by omega,hH,shift c hH (fun i hi => h0 i (by omega)) hc⟩
    · exact ⟨t+1,by omega,hT,shift d hT hd he⟩
  apply unbounded_pair_from_jump a hnon (fun c hn h0 h1 => jump_det a c hn h0 h1) _ B
  intro n c hn h0 hc
  rw [det_shift a n c h0]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc) hn

end MobiusHankel

namespace MobiusGaps
open Finset

/-- An arbitrarily late block of length n consists of nonsquarefree arguments. -/
theorem zero_run (n B : ℕ) : ∃ M ≥ B, ∀ i<n, ArithmeticFunction.moebius (M+i+1)=0 := by
  let p (i : ℕ) := Nat.nth Nat.Prime i
  let s (i : ℕ) := (p i)^2
  have prime (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i
  have pos (i : ℕ) : 0<s i := pow_pos (prime i).pos 2
  have co : Set.Pairwise (↑(range n) : Set ℕ) (fun i j => (s i).Coprime (s j)) := by
    intro i hi j hj ne
    exact Nat.coprime_pow_primes 2 2 (prime i) (prime j)
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne ne)
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset (fun i => s i-(i+1)) s (range n)
    (fun i _ => (pos i).ne') co
  let P := ∏ i ∈ range n, s i
  have hP : 0<P := prod_pos fun i _ => pos i
  refine ⟨x+P*B, by have := Nat.mul_le_mul_right B hP; omega, ?_⟩
  intro i hi
  have mem := mem_range.mpr hi
  have arg : i+1 ≤ s i := by
    have bound : i+2 ≤ p i := Nat.add_two_le_nth_prime i
    have one := (prime i).one_le
    dsimp [s]
    nlinarith
  have residue := (hx i mem).add_right (i+1)
  rw [Nat.sub_add_cancel arg] at residue
  have init : s i ∣ x+(i+1) := Nat.modEq_zero_iff_dvd.mp
    (residue.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have mult : s i ∣ P*B := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem s mem) B
  have div : s i ∣ x+P*B+i+1 := by
    rw [show x+P*B+i+1 = (x+(i+1))+P*B by omega]
    exact dvd_add init mult
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro sq
  exact (Nat.squarefree_iff_prime_squarefree.mp sq (p i) (prime i)) (by simpa [s,pow_two] using div)

/-- Arbitrarily far out, the next argument is prime and has Möbius value −1. -/
theorem nonzero_later (B : ℕ) : ∃ k≥B, ArithmeticFunction.moebius (k+1) = -1 := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (B+1)
  exact ⟨p-1,by omega,by rw [show p-1+1=p by omega]; exact ArithmeticFunction.moebius_apply_prime prime⟩

end MobiusGaps

namespace SunParity
open ArithmeticFunction MobiusHankel

/-- At arbitrarily large common sizes both of Sun's integer determinants are odd. -/
theorem infinitely_many_simultaneously_odd (B : ℕ) :
    ∃ n > B, Odd (Matrix.of (fun i j : Fin n => moebius (i.val+j.val+1))).det ∧
      Odd (Matrix.of (fun i j : Fin n => moebius (i.val+j.val+2)^2)).det := by
  let s (k : ℕ) : ZMod 2 := (moebius (k+1):ℤ)
  let H (a : ℕ → ZMod 2) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of fun i j => a (i.val+j.val)
  let res (a : ℕ → ZMod 2) {n : ℕ} (c : Fin n → ZMod 2) (i : ℕ) : ZMod 2 :=
    a (i+n) + ∑ j : Fin n, c j * a (i+j.val)
  have zero_from_block (s : ℕ → ZMod 2) (n M : ℕ) (c : Fin n → ZMod 2)
      (recurs : ∀ t, res s c t = 0) (gap : ∀ i < n, s (M+i)=0) :
      ∀ i, s (M+i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases lt : i<n
      · exact gap i lt
      · let t := i-n
        have eti : t+n=i := Nat.sub_add_cancel (by omega)
        have term := recurs (M+t)
        unfold res at term
        have tail : ∑ j : Fin n, c j * s (M+t+j.val)=0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [Nat.add_assoc, ih (t+j.val) (by have := j.isLt; omega), mul_zero]
        rwa [tail,add_zero,Nat.add_assoc,eti] at term

  have not_recurrent_of_gaps (s : ℕ → ZMod 2)
      (gaps : ∀ n, ∃ M, ∀ i<n, s (M+i)=0) (late : ∀ M, ∃ k≥M, s k ≠ 0)
      {n : ℕ} (c : Fin n → ZMod 2) : ∃ i, res s c i ≠ 0 := by
    by_contra! all
    obtain ⟨M,hM⟩ := gaps n
    obtain ⟨k,hk,h⟩ := late M
    apply h
    simpa [Nat.add_sub_of_le hk] using zero_from_block s n M c all hM (k-M)
  have native_odd (n : ℕ) (h : (H s n).det ≠ 0)
      (h' : (H (fun k => s (k+1)) n).det ≠ 0) :
      Odd (Matrix.of (fun i j : Fin n => moebius (i.val+j.val+1))).det ∧
      Odd (Matrix.of (fun i j : Fin n => moebius (i.val+j.val+2)^2)).det := by
    have lift (a : ℕ → ℤ) :
        ((Matrix.of fun i j : Fin n => a (i.val+j.val)).det : ZMod 2) =
        (H (fun k => (a k : ZMod 2)) n).det := by
      rw [Int.cast_det]
      rfl
    have odd_of_nonzero (z : ℤ) (hz : (z : ZMod 2) ≠ 0) : Odd z := by
      rw [← Int.not_even_iff_odd]
      exact fun he => hz he.intCast_zmod_two
    constructor
    · apply odd_of_nonzero
      rw [lift (fun k => moebius (k+1))]
      exact h
    · apply odd_of_nonzero
      rw [lift (fun k => moebius (k+2)^2)]
      have square (k : ℕ) : ((moebius (k+2)^2 : ℤ):ZMod 2) = s (k+1) := by
        push_cast
        exact ZMod.pow_card (moebius (k+2) : ZMod 2)
      simpa only [square] using h'
  have no_recurrence (n : ℕ) (c : Fin n → ZMod 2) : ∃ i, res s c i ≠ 0 := by
    refine not_recurrent_of_gaps s ?_ ?_ c
    · intro k
      obtain ⟨M,_,h⟩ := MobiusGaps.zero_run k 0
      exact ⟨M,fun i hi => by simp [s,h i hi]⟩
    · intro M
      obtain ⟨k,hk,h⟩ := MobiusGaps.nonzero_later M
      exact ⟨k,hk,by simp [s,h]⟩
  obtain ⟨n,hn,h0,h1⟩ := MobiusHankel.unbounded_pair s no_recurrence B
  exact ⟨n,hn,native_odd n h0 h1⟩

end SunParity

namespace MobiusHankel
open Matrix

/-- Every rational Hankel matrix is regular exactly when the scalar recurrence
test succeeds at each of the sizes having a binary obstruction. -/
theorem filtered_criterion (seq : ℕ → ℤ) :
    let A (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => (seq (i.val+j.val):ℚ)
    let r {n : ℕ} (c : Fin n → ℚ) (i : ℕ) :=
      (seq (i+n):ℚ) + ∑ j : Fin n, c j * (seq (i+j.val):ℚ)
    let blocked (n : ℕ) := ∃ v : Fin n → ZMod 2, v≠0 ∧
      ∀ i : Fin n, ∑ j : Fin n, (seq (i.val+j.val):ZMod 2)*v j = 0
    (∀ n, (A n).det≠0) ↔
      ∀ n, blocked (n+1) → ∀ c : Fin n → ℚ, (∀ i<n, r c i=0) → r c n≠0 := by
  classical
  let H {F : Type} [Field F] (a : ℕ → F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j => a (i.val+j.val)
  let res {F : Type} [Field F] (a : ℕ → F) {n : ℕ} (c : Fin n → F) (i : ℕ) : F :=
    a (i+n) + ∑ j : Fin n, c j * a (i+j.val)
  let BinaryObstruction (a : ℕ → ℤ) (n : ℕ) := ∃ v : Fin n → ZMod 2, v≠0 ∧
    ∀ i : Fin n, ∑ j : Fin n, (a (i.val+j.val):ZMod 2)*v j=0
  have annihilator {F : Type} [Field F] (a : ℕ → F) (n : ℕ) (hn : (H a n).det ≠ 0) :
      ∃ c : Fin n → F, ∀ i < n, res a c i = 0 := by
    classical
    let v : Fin n → F := fun i => -a (i.val+n)
    let c := (H a n)⁻¹ *ᵥ v
    have e : H a n *ᵥ c = v := by
      dsimp only [c]
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), one_mulVec]
    refine ⟨c, fun i hi => ?_⟩
    have ei := congrFun e (⟨i,hi⟩ : Fin n)
    change (∑ j : Fin n, a (i+j.val) * c j) = -a (i+n) at ei
    simp only [res, mul_comm (c _) _, ei, add_neg_cancel]
  have det_succ_res {F : Type} [Field F] (a : ℕ → F) {n : ℕ} (c : Fin n → F)
      (hz : ∀ i<n, res a c i=0) :
      (H a (n+1)).det = res a c n * (H a n).det := by
    classical
    let A := H a (n+1)
    let q : Fin (n+1) → F := Fin.snoc c 1
    let B := A.updateCol (Fin.last n) (fun i => res a c i.val)
    have col (i : Fin (n+1)) : (∑ k, q k • A i k) = res a c i.val := by
      rw [Fin.sum_univ_castSucc]
      simp only [q, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul, one_mul, A, H, of_apply,
        Fin.val_castSucc, Fin.val_last, res, add_comm (a _)]
    have same : B.det = A.det := by
      simpa only [col, q, Fin.snoc_last, one_smul] using A.det_updateCol_sum (Fin.last n) q
    have minor : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = H a n := by
      ext i j
      simp only [submatrix_apply, Fin.succAbove_last, B,
        updateCol_ne (Fin.castSucc_ne_last j)]
      rfl
    change A.det=_
    rw [←same, det_succ_column B (Fin.last n), Fin.sum_univ_castSucc]
    have van (i : Fin n) : B i.castSucc (Fin.last n) = 0 := by
      simpa only [B, updateCol_self, Fin.val_castSucc] using hz i i.isLt
    have sign : (-1:F)^(n+n)=1 := by rw [← Nat.two_mul, pow_mul]; norm_num
    simp only [van, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last,
      sign, one_mul, minor, B, updateCol_self]
  have binaryObstruction_iff_det_zero (a : ℕ → ℤ) (n : ℕ) :
      BinaryObstruction a n ↔ (H (fun k => (a k : ZMod 2)) n).det=0 := by
    let A := H (fun k => (a k : ZMod 2)) n
    have equival : BinaryObstruction a n ↔ ¬ Function.Injective A.mulVec := by
      constructor
      · rintro ⟨v,hv,zero⟩ inj
        apply hv
        apply inj
        rw [Matrix.mulVec_zero]
        exact funext zero
      · intro hi
        obtain ⟨u,v,e,ne⟩ := Function.not_injective_iff.mp hi
        refine ⟨u-v,sub_ne_zero.mpr ne,?_⟩
        have zero : A.mulVec (u-v) = 0 := by rw [Matrix.mulVec_sub,e,sub_self]
        exact fun i => congrFun zero i
    rw [equival,Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero,not_not]
  have binaryObstruction_of_zero (a : ℕ → ℤ) (n : ℕ)
      (h : (H (fun k => (a k : ℚ)) n).det=0) : BinaryObstruction a n := by
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => a (i.val+j.val)
    have int_zero : A.det = 0 := by
      have e := Int.cast_det (R:=ℚ) A
      change (A.det:ℚ)=(H (fun k => (a k:ℚ)) n).det at e
      exact_mod_cast e.trans h
    apply (binaryObstruction_iff_det_zero a n).2
    have e := Int.cast_det (R:=ZMod 2) A
    change (A.det:ZMod 2)=(H (fun k => (a k:ZMod 2)) n).det at e
    simp [← e,int_zero]
  let v (k : ℕ) : ℚ := seq k
  change (∀ n, (H v n).det≠0) ↔ ∀ n, BinaryObstruction seq (n+1) →
    ∀ c : Fin n → ℚ, (∀ i<n, res v c i=0) → res v c n≠0
  constructor
  · intro h n _ c hc bad
    exact h (n+1) (by rw [det_succ_res v c hc, bad, zero_mul])
  · intro h n
    induction n with
    | zero => simp
    | succ n ih =>
      intro bad
      obtain ⟨c,hc⟩ := annihilator v n ih
      have obs := binaryObstruction_of_zero seq (n+1) bad
      exact mul_ne_zero (h n obs c hc) ih ((det_succ_res v c hc).symm.trans bad)

end MobiusHankel

namespace OMA.R_mo_302095_R1

private theorem scalar_native (a : ℕ → ℤ) :
    (∀ n : ℕ, (Matrix.of (fun i j : Fin n => a (i.val+j.val))).det ≠ 0) ↔
    ∀ n : ℕ,
      (∃ v : Fin (n+1) → ZMod 2, v ≠ 0 ∧
        ∀ i : Fin (n+1), ∑ j : Fin (n+1), (a (i.val+j.val) : ZMod 2) * v j = 0) →
      ∀ c : Fin n → ℚ,
        (∀ i < n, (a (i+n) : ℚ) + ∑ j : Fin n, c j * (a (i+j.val) : ℚ) = 0) →
        (a (n+n) : ℚ) + ∑ j : Fin n, c j * (a (n+j.val) : ℚ) ≠ 0 := by
  have lift (n : ℕ) :
      ((Matrix.of (fun i j : Fin n => a (i.val+j.val))).det : ℚ) =
      (Matrix.of (fun i j : Fin n => (a (i.val+j.val) : ℚ))).det := by
    rw [Int.cast_det]
    rfl
  have cast : (∀ n : ℕ, (Matrix.of (fun i j : Fin n => a (i.val+j.val))).det ≠ 0) ↔
      (∀ n : ℕ, (Matrix.of (fun i j : Fin n => (a (i.val+j.val) : ℚ))).det ≠ 0) := by
    constructor
    · intro nonzero n
      rw [←lift]
      exact_mod_cast nonzero n
    · intro nonzero n
      have h := nonzero n
      rw [←lift] at h
      exact_mod_cast h
  exact cast.trans (MobiusHankel.filtered_criterion a)

/-- Both scalar tests are necessary as well as sufficient. -/
theorem registered_iff : (type_of% @OMA.S_mo_302095.main) ↔ H1 ∧ H2 := by
  constructor
  · intro original
    constructor
    · apply (scalar_native (fun k => ArithmeticFunction.moebius (k+1))).mp
      intro n
      cases n with
      | zero => simp
      | succ n => exact (original _ (by omega)).1
    · apply (scalar_native (fun k => ArithmeticFunction.moebius (k+2)^2)).mp
      intro n
      cases n with
      | zero => simp
      | succ n => exact (original _ (by omega)).2
  · rintro ⟨h1,h2⟩ n _
    exact ⟨(scalar_native (fun k => ArithmeticFunction.moebius (k+1))).mpr h1 n,
      (scalar_native (fun k => ArithmeticFunction.moebius (k+2)^2)).mpr h2 n⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_302095.main := by
  intro h1 h2
  exact registered_iff.mpr ⟨h1,h2⟩

end OMA.R_mo_302095_R1
