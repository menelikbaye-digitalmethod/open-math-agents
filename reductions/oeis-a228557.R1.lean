import OMAStatements.S_oeis_a228557
import Mathlib

/-!
# Residue classes of the twin-prime Hankel determinant

Credit: @sturdy4days

Zhi-Wei Sun's OEIS A228557 records a signed-square identity with A228615.
Here the A228615 matrix is also split modulo three. Its exceptional entry
is the twin-prime pair (3,5). The decomposition gives exact products of two
smaller Hankel determinants and an equivalent pair of eventual nonvanishing
questions.

Sources: https://oeis.org/A228557 and https://oeis.org/A228615
-/

namespace OMA.R_oeis_a228557_R1

def H1 : Prop :=
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  ∃ M : ℕ, ∀ m ≥ M, (Matrix.of (fun i j : Fin m => u (i.val+j.val))).det ≠ 0

def H2 : Prop :=
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  ∃ M : ℕ, ∀ m ≥ M, (Matrix.of (fun i j : Fin m => u (i.val+j.val+1))).det ≠ 0

end OMA.R_oeis_a228557_R1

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

namespace TwinKernel

/-- Infinitely many twin primes are equivalent to simultaneous oddness, at arbitrarily
large common orders, of the two adjacent compressed Hankel minors. -/
theorem twin_primes_iff_joint_odd :
    let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
    (∀ N : ℕ, ∃ p>N, p.Prime ∧ (p+2).Prime) ↔
      ∀ B₀ : ℕ, ∃ n>B₀, Odd (Matrix.of (fun i j : Fin n => u (i.val+j.val))).det ∧
        Odd (Matrix.of (fun i j : Fin n => u (i.val+j.val+1))).det := by
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  let hank (s : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => s (i.val+j.val)
  let C (n : ℕ) : ℤ := (hank u n).det
  let E (n : ℕ) : ℤ := (hank (fun k => u (k+1)) n).det
  change (∀ N : ℕ, ∃ p>N, p.Prime ∧ (p+2).Prime) ↔ ∀ B₀ : ℕ, ∃ n>B₀, Odd (C n) ∧ Odd (E n)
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
  have twin_start_five {p : ℕ} (h : 3 < p) (hp : p.Prime) (hq : (p+2).Prime) :
      p = 6 * (p / 6) + 5 := by
    have h2 : ¬ 2 ∣ p := by
      intro hd
      have := (Nat.dvd_prime hp).mp hd
      omega
    have h3 : ¬ 3 ∣ p := by
      intro hd
      have := (Nat.dvd_prime hp).mp hd
      omega
    have h3' : ¬ 3 ∣ p+2 := by
      intro hd
      have := (Nat.dvd_prime hq).mp hd
      omega
    have hdiv := Nat.mod_add_div p 6
    have hr : p % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases hh : p % 6 <;> omega

  have u_late_iff :
      (∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime) ↔
        (∀ N : ℕ, ∃ k ≥ N, u k = 1) := by
    constructor
    · intro hl N
      obtain ⟨p,hp,h₁,h₂⟩ := hl (6*N+4)
      have he := twin_start_five (p := p) (by omega) h₁ h₂
      refine ⟨p/6, by omega, ?_⟩
      have h₃ : (6*(p/6)+5).Prime := he ▸ h₁
      have h₄ : (6*(p/6)+7).Prime := (show p+2=6*(p/6)+7 by omega) ▸ h₂
      simp [u,h₃,h₄]
    · intro hl N
      obtain ⟨k,hk,hu⟩ := hl N
      by_cases hs : (6*k+5).Prime ∧ (6*k+7).Prime
      · exact ⟨6*k+5, by omega, hs.1, hs.2⟩
      · simp [u,hs] at hu


  have u_gaps (n : ℕ) : ∃ M : ℕ, ∀ i < n, u (M+i) = 0 := by
    let M := (6*n+5).factorial
    refine ⟨M, ?_⟩
    intro i hi
    have hd : 6*i+5 ∣ M := Nat.dvd_factorial (by omega) (by omega)
    have hm : 0 < M := Nat.factorial_pos _
    have hsum : 6*i+5 ∣ 6*(M+i)+5 := by
      rw [show 6*(M+i)+5 = 6*M+(6*i+5) by omega]
      exact dvd_add (dvd_mul_of_dvd_right hd 6) dvd_rfl
    have hn : ¬(6*(M+i)+5).Prime := by
      intro h
      have := (Nat.dvd_prime h).mp hsum
      omega
    simp [u,hn]
  have odd_from_mod_two (s : ℕ → ℤ) (n : ℕ)
      (h : (H (fun k => (s k : ZMod 2)) n).det ≠ 0) : Odd (hank s n).det := by
    rw [← Int.not_even_iff_odd]
    intro he
    apply h
    have lift : ((hank s n).det : ZMod 2) = (H (fun k => (s k : ZMod 2)) n).det := by
      rw [Int.cast_det]
      rfl
    rw [← lift]
    exact he.intCast_zmod_two


  have odd_pair_of_support
      (gaps : ∀ n : ℕ, ∃ M : ℕ, ∀ i<n, u (M+i)=0)
      (late : ∀ N : ℕ, ∃ k≥N, u k=1) :
      ∀ B₀ : ℕ, ∃ n>B₀, Odd (C n) ∧ Odd (E n) := by
    let s := fun k => (u k : ZMod 2)
    have varies (n : ℕ) (c : Fin n → ZMod 2) : ∃ i, res s c i ≠ 0 := by
      refine not_recurrent_of_gaps s ?_ ?_ c
      · intro k
        obtain ⟨M,hM⟩ := gaps k
        exact ⟨M,fun i hi => by simp [s,hM i hi]⟩
      · intro N
        obtain ⟨k,hk,e⟩ := late N
        exact ⟨k,hk,by simp [s,e]⟩
    intro B₀
    obtain ⟨n,hn,hc,he⟩ := MobiusHankel.unbounded_pair s varies B₀
    exact ⟨n,hn,odd_from_mod_two u n hc,odd_from_mod_two (fun k=>u (k+1)) n he⟩

  have support_of_odd_pair (h : ∀ B₀ : ℕ, ∃ n>B₀, Odd (C n) ∧ Odd (E n)) :
      ∀ N : ℕ, ∃ k≥N, u k=1 := by
    intro N
    by_contra! hn
    obtain ⟨n,hN,hc,_⟩ := h N
    have hz : C n=0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero (⟨N,hN⟩ : Fin n)
      intro j
      change u (N+j.val)=0
      have ne := hn (N+j.val) (by omega)
      simpa [u] using ne
    rw [hz] at hc
    exact (Int.not_even_iff_odd.mpr hc) ⟨0,by norm_num⟩
  rw [u_late_iff]
  exact ⟨odd_pair_of_support u_gaps,support_of_odd_pair⟩

end TwinKernel

namespace TwinKernel
open Matrix

variable {R : Type*} [CommRing R]

/-- A quarter-turn on two equal groups of coordinates is a product of
three elementary shears, each of determinant one. -/
private theorem rotation_det (m : ℕ) :
    (fromBlocks (0 : Matrix (Fin m) (Fin m) R) (-1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R) 0).det = 1 := by
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := fromBlocks 1 (-1) 0 1
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := fromBlocks 1 0 1 1
  have rot : U * L * U = fromBlocks 0 (-1) 1 0 := by
    simp [U, L, fromBlocks_multiply]
  rw [← rot, det_mul, det_mul]
  simp [U,L]

/-- The upper-left block may be arbitrary: it becomes strictly
off-diagonal after the rotation. -/
theorem det_cross_blocks {m : ℕ} (P A B : Matrix (Fin m) (Fin m) R) :
    (fromBlocks P A B 0).det = (-1:R)^m*A.det*B.det := by
  have turn : fromBlocks P A B 0 * fromBlocks 0 (-1) 1 0 = fromBlocks A (-P) 0 (-B) := by
    simp [fromBlocks_multiply]
  have h := congrArg Matrix.det turn
  rw [det_mul, rotation_det, mul_one, det_fromBlocks_zero₂₁, det_neg, Fintype.card_fin] at h
  rw [h]
  ring

/-- Determinant of the paired and isolated blocks for orders 3m and 3m+2. -/
theorem det_pair_blocks {m n : ℕ} (P A : Matrix (Fin m) (Fin m) R)
    (E : Matrix (Fin n) (Fin n) R) :
    (fromBlocks (fromBlocks P A A 0) 0 0 E).det = (-1:R)^m*A.det^2*E.det := by
  rw [det_fromBlocks_zero₂₁,det_cross_blocks]
  ring

end TwinKernel

namespace TwinKernel
open Matrix

/-- Removing the single exceptional diagonal entry changes only one corner
of two equal cross blocks, yielding the cube of their common determinant. -/
theorem cube_rect (u : ℕ→ℤ) (m : ℕ) :
    let K : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j => if i.val+j.val=0 then 1 else 0
    let R : Matrix (Fin (m+1)) (Fin m) ℤ := fun i j => u (i.val+j.val)
    let S : Matrix (Fin m) (Fin (m+1)) ℤ := fun i j => u (i.val+j.val)
    let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => u (i.val+j.val+1)
    (fromBlocks (fromBlocks K R S 0) 0 0 A).det = (-1:ℤ)^m * A.det^3 := by
  intro K R S A
  let e : Unit ⊕ (Fin m ⊕ Fin m) ≃ Fin (m+1) ⊕ Fin m := {
    toFun
      | .inl _ => .inl 0
      | .inr (.inl i) => .inr i
      | .inr (.inr i) => .inl i.succ
    invFun
      | .inl i => Fin.cases (.inl ()) (fun j => .inr (.inr j)) i
      | .inr i => .inr (.inl i)
    left_inv := by rintro (x|x|x) <;> rfl
    right_inv := by
      rintro (x|x)
      · refine Fin.cases ?_ (fun _ => ?_) x <;> rfl
      · rfl
  }
  let b : Matrix Unit (Fin m ⊕ Fin m) ℤ := fun _ j => Sum.elim (fun i : Fin m => u i.val) (fun _ => 0) j
  let c : Matrix (Fin m ⊕ Fin m) Unit ℤ := fun j _ => Sum.elim (fun i : Fin m => u i.val) (fun _ => 0) j
  let D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := fromBlocks 0 A A 0
  let M := fromBlocks K R S 0
  let P : Matrix (Fin m) (Fin m) ℤ := fun i j => -(u i.val * u j.val)
  have block : M.submatrix (e) (e) = fromBlocks 1 b c D := by
    ext (i|i|i) (j|j|j)
    · cases i; cases j; rfl
    · change u (0+j.val) = u j.val
      rw [Nat.zero_add]
    · change (if 0+(j.val+1)=0 then (1:ℤ) else 0) = 0
      simp
    · change u (i.val+0) = u i.val
      rfl
    · rfl
    · change u (i.val+(j.val+1)) = u (i.val+j.val+1)
      rw [Nat.add_assoc]
    · change (if (i.val+1)+0=0 then (1:ℤ) else 0) = 0
      simp
    · change u (i.val+1+j.val) = u (i.val+j.val+1)
      congr 1
      omega
    · change (if (i.val+1)+(j.val+1)=0 then (1:ℤ) else 0) = 0
      simp
  have schur : D - c * b = fromBlocks P A A 0 := by
    ext (i|i) (j|j) <;>
      rw [Matrix.sub_apply,Matrix.mul_apply] <;>
      simp [D,P,c,b,Matrix.fromBlocks]
  rw [det_fromBlocks_zero₂₁]
  change M.det * A.det = _
  rw [← Matrix.det_submatrix_equiv_self e M,block,det_fromBlocks_one₁₁,schur,det_cross_blocks]
  ring

end TwinKernel

namespace TwinKernel

/-- Apart from (3,5), a twin pair is 5,7 modulo 6. -/
theorem residue_rules :
    let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
    let v (j : ℕ) : ℤ := if (2*j+3).Prime ∧ (2*j+5).Prime then 1 else 0
    (∀ k : ℕ, v (3*k) = if k=0 then 1 else 0) ∧
    (∀ k : ℕ, v (3*k+1)=u k) ∧ (∀ k : ℕ, v (3*k+2)=0) := by
  intro u v
  have v_three (k : ℕ) : v (3*k) = if k=0 then 1 else 0 := by
    cases k with
    | zero => decide
    | succ k =>
      have div : 3 ∣ 2*(3*(k+1))+3 := ⟨2*k+3,by omega⟩
      have bad : ¬ (2*(3*(k+1))+3).Prime := by
        intro h
        have h' := (Nat.dvd_prime h).mp div
        omega
      simp [v,bad]
  have v_three_one (k : ℕ) : v (3*k+1)=u k := by
    dsimp [v,u]
    rw [show 2*(3*k+1)+3=6*k+5 by omega,show 2*(3*k+1)+5=6*k+7 by omega]
  have v_three_two (k : ℕ) : v (3*k+2)=0 := by
    have div : 3 ∣ 2*(3*k+2)+5 := ⟨2*k+3,by omega⟩
    have bad : ¬ (2*(3*k+2)+5).Prime := by
      intro h
      have h' := (Nat.dvd_prime h).mp div
      omega
    simp [v,bad]
  exact ⟨v_three,v_three_one,v_three_two⟩
end TwinKernel

namespace TwinKernel
open Matrix

/-- Sort the Hankel coefficient matrix by its three residue classes. -/
theorem three_sorted (u v : ℕ → ℤ)
    (v_three : ∀ k : ℕ, v (3*k)=if k=0 then 1 else 0)
    (v_three_one : ∀ k : ℕ, v (3*k+1)=u k)
    (v_three_two : ∀ k : ℕ, v (3*k+2)=0)
    (n a b c : ℕ) (h0 : a=(n+2)/3) (h1 : b=(n+1)/3) (h2 : c=n/3) :
    let rect (i j : ℕ) : Matrix (Fin i) (Fin j) ℤ := fun x y => u (x.val+y.val)
    let corner (i : ℕ) : Matrix (Fin i) (Fin i) ℤ := fun x y => if x.val+y.val=0 then 1 else 0
    let hank (s : ℕ → ℤ) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun i j => s (i.val+j.val)
    ∃ e : ((Fin a ⊕ Fin b) ⊕ Fin c) ≃ Fin n,
      (hank v n).submatrix e e =
        fromBlocks (fromBlocks (corner a) (rect a b) (rect b a) 0) 0 0
          (hank (fun k => u (k+1)) c) := by
  intro rect corner hank
  let threeEquiv (n a b c : ℕ) (h0 : a=(n+2)/3) (h1 : b=(n+1)/3) (h2 : c=n/3) :
      ((Fin a ⊕ Fin b) ⊕ Fin c) ≃ Fin n := by
    let f : ((Fin a ⊕ Fin b) ⊕ Fin c) → Fin n
      | .inl (.inl i) => ⟨3*i.val,by have := i.isLt; omega⟩
      | .inl (.inr i) => ⟨3*i.val+1,by have := i.isLt; omega⟩
      | .inr i => ⟨3*i.val+2,by have := i.isLt; omega⟩
    let g (i : Fin n) : (Fin a ⊕ Fin b) ⊕ Fin c :=
      if h : i.val%3=0 then .inl (.inl ⟨i.val/3,by have := i.isLt; omega⟩)
      else if h' : i.val%3=1 then .inl (.inr ⟨i.val/3,by have := i.isLt; omega⟩)
      else .inr ⟨i.val/3,by have := i.isLt; omega⟩
    refine ⟨f,g,?_,?_⟩
    · rintro ((i|i)|i) <;> simp [f,g,Nat.add_mod] <;> apply Fin.ext <;> dsimp <;> omega
    · intro i
      dsimp only [g]
      split
      · apply Fin.ext; dsimp [f]; omega
      · split <;> apply Fin.ext <;> dsimp [f] <;> omega
  have val_zero (n a b c h0 h1 h2) (i : Fin a) :
      (threeEquiv n a b c h0 h1 h2 (.inl (.inl i))).val = 3*i.val := rfl
  have val_one (n a b c h0 h1 h2) (i : Fin b) :
      (threeEquiv n a b c h0 h1 h2 (.inl (.inr i))).val = 3*i.val+1 := rfl
  have val_two (n a b c h0 h1 h2) (i : Fin c) :
      (threeEquiv n a b c h0 h1 h2 (.inr i)).val = 3*i.val+2 := rfl
  refine ⟨threeEquiv n a b c h0 h1 h2,?_⟩
  have K00 (i j:ℕ) : v (3*i+3*j) = (if i+j=0 then 1 else 0) := by
    rw [show 3*i+3*j=3*(i+j) by omega,v_three]
  have K01 (i j:ℕ) : v (3*i+(3*j+1)) = u (i+j) := by
    rw [show 3*i+(3*j+1)=3*(i+j)+1 by omega,v_three_one]
  have K02 (i j:ℕ) : v (3*i+(3*j+2)) = 0 := by
    rw [show 3*i+(3*j+2)=3*(i+j)+2 by omega,v_three_two]
  have K11 (i j:ℕ) : v (3*i+1+(3*j+1))=0 := by
    rw [show 3*i+1+(3*j+1)=3*(i+j)+2 by omega,v_three_two]
  have K12 (i j:ℕ) : v (3*i+1+(3*j+2))=0 := by
    rw [show 3*i+1+(3*j+2)=3*(i+j+1) by omega,v_three]
    simp
  have K22 (i j:ℕ) : v (3*i+2+(3*j+2))=u (i+j+1) := by
    rw [show 3*i+2+(3*j+2)=3*(i+j+1)+1 by omega,v_three_one]
  ext ((i|i)|i) ((j|j)|j) <;> simp only [submatrix_apply,hank,Matrix.of_apply,
    val_zero,val_one,val_two,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,rect,corner,Matrix.zero_apply]
  · exact K00 _ _
  · exact K01 _ _
  · exact K02 _ _
  · rw [Nat.add_comm, K01,Nat.add_comm]; rfl
  · exact K11 _ _
  · exact K12 _ _
  · rw [Nat.add_comm,K02]
  · rw [Nat.add_comm,K12]
  · exact K22 _ _
end TwinKernel

namespace TwinKernel
open Matrix

/-- All three congruence classes for the determinant of the half-size matrix. -/
theorem actual_factors :
    let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
    let v (j : ℕ) : ℤ := if (2*j+3).Prime ∧ (2*j+5).Prime then 1 else 0
    let C (m : ℕ) := (Matrix.of (fun i j : Fin m => u (i.val+j.val))).det
    let E (m : ℕ) := (Matrix.of (fun i j : Fin m => u (i.val+j.val+1))).det
    let B (m : ℕ) := (Matrix.of (fun i j : Fin m => v (i.val+j.val))).det
    (∀ m, B (3*m)=(-1:ℤ)^m*(C m)^2*E m) ∧
    (∀ m, B (3*m+1)=(-1:ℤ)^m*(E m)^3) ∧
    (∀ m, B (3*m+2)=(-1:ℤ)^(m+1)*(C (m+1))^2*E m) := by
  intro u v C E B
  obtain ⟨h0,h1,h2⟩ := residue_rules
  let K (i : ℕ) : Matrix (Fin i) (Fin i) ℤ := fun x y => if x.val+y.val=0 then 1 else 0
  let rect (i j : ℕ) : Matrix (Fin i) (Fin j) ℤ := fun x y => u (x.val+y.val)
  let shift (m : ℕ) := Matrix.of (fun i j : Fin m => u (i.val+j.val+1))
  have matched (n a c : ℕ) (s0 : a=(n+2)/3) (s1 : a=(n+1)/3) (s2 : c=n/3) :
      B n = (-1:ℤ)^a*(C a)^2*E c := by
    obtain ⟨e,he⟩ := three_sorted u v h0 h1 h2 n a a c s0 s1 s2
    dsimp only [B]
    rw [←Matrix.det_submatrix_equiv_self e, he]
    exact det_pair_blocks (K a) (rect a a) (shift c)
  refine ⟨fun m => matched (3*m) m m (by omega) (by omega) (by omega),?_,
    fun m => matched (3*m+2) (m+1) m (by omega) (by omega) (by omega)⟩
  intro m
  obtain ⟨e,he⟩ := three_sorted u v h0 h1 h2 (3*m+1) (m+1) m m (by omega) (by omega) (by omega)
  dsimp only [B]
  rw [←Matrix.det_submatrix_equiv_self e,he]
  exact cube_rect u m

end TwinKernel

namespace TwinKernel
open Matrix OMA.S_oeis_a228557

/-- Sorting the even and odd indices gives the signed square recorded in A228557. -/
theorem even_square (n : ℕ) : a (2*n)=(-1:ℤ)^n *
    (Matrix.of (fun i j : Fin n =>
      if (2*(i.val+j.val)+3).Prime ∧ (2*(i.val+j.val)+5).Prime then (1:ℤ) else 0)).det^2 := by
  let f : Fin n ⊕ Fin n → Fin (2*n)
    | .inl i => ⟨2*i.val,by have := i.isLt; omega⟩
    | .inr i => ⟨2*i.val+1,by have := i.isLt; omega⟩
  let g (i : Fin (2*n)) : Fin n ⊕ Fin n :=
    if i.val%2=0 then .inl ⟨i.val/2,by have := i.isLt; omega⟩
    else .inr ⟨i.val/2,by have := i.isLt; omega⟩
  let e : (Fin n ⊕ Fin n) ≃ Fin (2*n) := {
    toFun := f, invFun := g
    left_inv := by
      rintro (i|i) <;> simp [f,g]
      all_goals apply Fin.ext
      all_goals dsimp
      all_goals omega
    right_inv := by intro i; dsimp only [g]; split <;> apply Fin.ext <;> dsimp [f] <;> omega }
  let w := Matrix.of (fun i j : Fin n =>
    if (2*(i.val+j.val)+3).Prime ∧ (2*(i.val+j.val)+5).Prime then (1:ℤ) else 0)
  have bad (t : ℕ) : ¬(2*t+4).Prime := by
    intro hp
    have dd : 2 ∣ 2*t+4 := ⟨t+2,by omega⟩
    have h := (Nat.dvd_prime hp).mp dd
    omega
  have blocks : (M (2*n)).submatrix e e = fromBlocks 0 w w 0 := by
    ext (i|i) (j|j)
    · change (if (2*i.val+1+(2*j.val+1)).Prime ∧ (2*i.val+1+(2*j.val+1)+2).Prime then (1:ℤ) else 0)=0
      rw [if_neg (fun h => bad (i.val+j.val) (by convert h.2 using 1; omega))]
    · change (if _ then (1:ℤ) else 0)=if _ then 1 else 0
      congr 1; dsimp [M,e,f,w]; congr 2 <;> omega
    · change (if _ then (1:ℤ) else 0)=if _ then 1 else 0
      congr 1; dsimp [M,e,f,w]; congr 2 <;> omega
    · change (if (2*i.val+1+1+(2*j.val+1+1)).Prime ∧ _ then (1:ℤ) else 0)=0
      rw [if_neg (fun h => bad (i.val+j.val) (by convert h.1 using 1; omega))]
  change (M (2*n)).det = (-1:ℤ)^n*w.det^2
  rw [← Matrix.det_submatrix_equiv_self e (M (2*n)),blocks,det_cross_blocks,pow_two,mul_assoc]
end TwinKernel

namespace TwinKernel

/-- Eventual nonvanishing of the large sequence is exactly eventual nonvanishing of both factors. -/
theorem eventual_factor_iff (A B C E : ℕ → ℤ)
    (sq : ∀ n, A (2*n)=(-1:ℤ)^n * (B n)^2)
    (z : ∀ m, B (3*m)=(-1:ℤ)^m*(C m)^2*E m)
    (o : ∀ m, B (3*m+1)=(-1:ℤ)^m*(E m)^3)
    (t : ∀ m, B (3*m+2)=(-1:ℤ)^(m+1)*(C (m+1))^2*E m) :
    (∃ N, ∀ n : ℕ, N ≤ n → A (2*n) ≠ 0) ↔
      (∃ N, ∀ m : ℕ, N ≤ m → C m ≠ 0) ∧ (∃ N, ∀ m : ℕ, N ≤ m → E m ≠ 0) := by
  constructor
  · rintro ⟨N,h⟩
    have both (m : ℕ) (hm : N ≤ m) : C m ≠ 0 ∧ E m ≠ 0 := by
      have hc := h (3*m) (by omega)
      rw [sq,z] at hc
      constructor <;> intro bad <;> simp [bad] at hc
    exact ⟨⟨N,fun m hm => (both m hm).1⟩,⟨N,fun m hm => (both m hm).2⟩⟩
  · rintro ⟨⟨K,hc⟩,⟨L,he⟩⟩
    refine ⟨3*max K L,fun n hn => ?_⟩
    let m := n/3
    have width : max K L ≤ m := by dsimp [m]; omega
    have hm := hc m ((le_max_left K L).trans width)
    have hp := hc (m+1) (by have := (le_max_left K L).trans width; omega)
    have hE := he m ((le_max_right K L).trans width)
    rw [sq]
    apply mul_ne_zero (pow_ne_zero _ (by decide))
    apply pow_ne_zero
    rcases (show n=3*m ∨ n=3*m+1 ∨ n=3*m+2 by dsimp [m]; omega) with h|h|h
    · rw [h,z]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hm)) hE
    · rw [h,o]; exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hE)
    · rw [h,t]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp)) hE

end TwinKernel

namespace TwinKernel
open OMA.S_oeis_a228557

/-- Twin-prime infinitude is equivalent both to unbounded odd values and to unbounded nonzero values. -/
theorem registered_unbounded :
    ((∀ N : ℕ, ∃ p>N, p.Prime ∧ (p+2).Prime) ↔ ∀ N : ℕ, ∃ n>N, Odd (a (2*n))) ∧
    ((∀ N : ℕ, ∃ p>N, p.Prime ∧ (p+2).Prime) ↔ ∀ N : ℕ, ∃ n>N, a (2*n)≠0) := by
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  let C (m : ℕ) := (Matrix.of (fun i j : Fin m => u (i.val+j.val))).det
  let E (m : ℕ) := (Matrix.of (fun i j : Fin m => u (i.val+j.val+1))).det
  let v (j : ℕ) : ℤ := if (2*j+3).Prime ∧ (2*j+5).Prime then 1 else 0
  let B (m : ℕ) := (Matrix.of (fun i j : Fin m => v (i.val+j.val))).det
  have square (n : ℕ) : a (2*n)=(-1:ℤ)^n*(B n)^2 := even_square n
  have factor (m : ℕ) : B (3*m)=(-1:ℤ)^m*(C m)^2*E m := actual_factors.1 m
  have forward (tw : ∀ N : ℕ, ∃ p>N, p.Prime ∧ (p+2).Prime) (N : ℕ) :
      ∃ n>N, Odd (a (2*n)) := by
    obtain ⟨m,hm,hC,hE⟩ := twin_primes_iff_joint_odd.mp tw N
    change Odd (C m) at hC
    change Odd (E m) at hE
    have hsign (t : ℕ) : Odd ((-1:ℤ)^t) := (show Odd (-1:ℤ) from ⟨-1,by norm_num⟩).pow
    refine ⟨3*m,by omega,?_⟩
    rw [square,factor]
    exact (hsign _).mul (((hsign _).mul hC.pow).mul hE).pow
  have nonzero (h : ∀ N : ℕ, ∃ n>N, Odd (a (2*n))) (N : ℕ) : ∃ n>N, a (2*n)≠0 := by
    obtain ⟨n,hn,ho⟩ := h N
    exact ⟨n,hn,fun e => (Int.not_even_iff_odd.mpr ho) (e ▸ ⟨0,by norm_num⟩)⟩
  have backward (h : ∀ N : ℕ, ∃ n>N, a (2*n)≠0) (N : ℕ) : ∃ p>N, p.Prime ∧ (p+2).Prime := by
    by_contra! no
    obtain ⟨n,hn,ha⟩ := h N
    apply ha
    apply Matrix.det_eq_zero_of_row_eq_zero (⟨N,by omega⟩ : Fin (2*n))
    intro j
    change (if (N+1+(j.val+1)).Prime ∧ (N+1+(j.val+1)+2).Prime then (1:ℤ) else 0)=0
    rw [if_neg]
    rintro ⟨p,q⟩
    exact no _ (by omega) p q
  exact ⟨⟨forward,fun h => backward (nonzero h)⟩, ⟨fun h => nonzero (forward h),backward⟩⟩

end TwinKernel

namespace OMA.R_oeis_a228557_R1
open OMA.S_oeis_a228557 TwinKernel

/-- The two compressed nonvanishing assertions are individually necessary and jointly sufficient. -/
theorem registered_iff : (type_of% @OMA.S_oeis_a228557.main) ↔ H1 ∧ H2 := by
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  let v (j : ℕ) : ℤ := if (2*j+3).Prime ∧ (2*j+5).Prime then 1 else 0
  let C (m : ℕ) := (Matrix.of (fun i j : Fin m => u (i.val+j.val))).det
  let E (m : ℕ) := (Matrix.of (fun i j : Fin m => u (i.val+j.val+1))).det
  let B (m : ℕ) := (Matrix.of (fun i j : Fin m => v (i.val+j.val))).det
  obtain ⟨z,o,t⟩ := TwinKernel.actual_factors
  exact TwinKernel.eventual_factor_iff a B C E TwinKernel.even_square z o t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228557.main := by
  intro h1 h2
  exact registered_iff.mpr ⟨h1,h2⟩

end OMA.R_oeis_a228557_R1
