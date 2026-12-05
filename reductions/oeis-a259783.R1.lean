import OMAStatements.S_oeis_a259783

-- Credit: @manolosake

namespace BandwidthRestart

/-- A scalar recurrence with nonzero constant coefficient propagates a zero tail backwards. -/
theorem zero_tail {d : ℕ} (hd : 0 < d) {c : Fin d → ℚ} (hc : c ⟨0,hd⟩ ≠ 0)
    (e : ℕ → ℚ) (law : ∀ n, e (n+d)=∑ i : Fin d, c i*e (n+i.val))
    (N : ℕ) (hN : ∀ n, N≤n → e n=0) : ∀ n, e n=0 := by
  have back (n : ℕ) (vanishes : ∀ m, n < m → e m=0) : e n=0 := by
    let z : Fin d := ⟨0,hd⟩
    have only : (∑ i : Fin d,c i*e (n+i.val))=c z*e n := by
      rw [Finset.sum_eq_single z]
      · rfl
      · intro i _ hi
        have h : 0 < i.val := by
          by_contra! hi'
          exact hi (Fin.ext (by change i.val=0; omega))
        simp [vanishes (n+i.val) (by omega)]
      · simp
    have he := law n
    rw [vanishes _ (by omega),only] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  have drain (k : ℕ) : ∀ n, N≤n+k → e n=0 := by
    induction k with
    | zero => simpa using hN
    | succ k ih => intro n hn; exact back n (fun m h => ih m (by omega))
  intro n
  exact drain N n (by omega)

/-- Any eventual linear relation restarts at zero for a sequence obeying a reversible recurrence. -/
theorem restart {d : ℕ} (hd : 0 < d) (s : ℕ → ℚ) (c : Fin d → ℚ) (hc : c ⟨0,hd⟩ ≠ 0)
    (law : ∀ n, s (n+d)=∑ i : Fin d, c i*s (n+i.val)) (r N : ℕ) (t : Fin r → ℚ)
    (h : ∀ n, N≤n → s (n+r)=∑ j : Fin r, t j*s (n+j.val)) :
    ∀ n, s (n+r)=∑ j : Fin r, t j*s (n+j.val) := by
  let e := fun n => s (n+r)-∑ j : Fin r,t j*s (n+j.val)
  have residual_law (n : ℕ) : e (n+d)=∑ i : Fin d,c i*e (n+i.val) := by
    have shift (j : ℕ) : s (n+d+j)=∑ i : Fin d,c i*s (n+i.val+j) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using law (n+j)
    change s (n+d+r) - ∑ j : Fin r,t j*s (n+d+j.val)=_
    simp_rw [shift]
    simp only [e,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  intro n
  exact sub_eq_zero.mp (zero_tail hd hc e residual_law N (fun n hn => sub_eq_zero.mpr (h n hn)) n)

end BandwidthRestart

namespace BandwidthRestart

/-- An obstruction on the shifted initial window makes the maximal recurrence reversible. -/
theorem reversible {D : ℕ} (s : ℕ → ℚ) (c : Fin (D+1) → ℚ)
    (law : ∀ n, s (n+(D+1))=∑ i : Fin (D+1),c i*s (n+i.val))
    (block : ∀ t : Fin D → ℚ, ∃ n < D+1, s (n+1+D) ≠ ∑ j : Fin D,t j*s (n+1+j.val)) :
    c 0 ≠ 0 := by
  intro hzero
  obtain ⟨n,_,bad⟩ := block (fun j => c j.succ)
  have h := law n
  rw [Fin.sum_univ_succ] at h
  simp only [hzero,zero_mul,zero_add,Fin.val_succ] at h
  apply bad
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem minimal {D : ℕ} (s : ℕ → ℚ) (c : Fin (D+1) → ℚ)
    (law : ∀ n, s (n+(D+1))=∑ i : Fin (D+1),c i*s (n+i.val))
    (block : ∀ r, r < D+1 → ∀ t : Fin r → ℚ, ∃ n < D+1,
      s (n+1+r) ≠ ∑ j : Fin r,t j*s (n+1+j.val))
    (r N : ℕ) (t : Fin r → ℚ) (eventual : ∀ n, N≤n → s (n+r)=∑ j : Fin r,t j*s (n+j.val)) :
    D+1 ≤ r := by
  by_contra! short
  have hc := reversible s c law (block D (by omega))
  obtain ⟨n,_,bad⟩ := block r short t
  exact bad (restart (Nat.zero_lt_succ D) s c hc law r N t eventual (n+1))

end BandwidthRestart

namespace BandwidthHankel

/-- Invertibility of the shifted moment matrix gives a finite witness against each lower-order recurrence. -/
theorem finite_obstruction {K : Type*} [Field K] {d : ℕ} (s : ℕ → K)
    (unit : (Matrix.of (fun i j : Fin d => s (i.val+1+j.val))).det ≠ 0) :
    ∀ r, r < d → ∀ t : Fin r → K, ∃ n < d, s (n+1+r) ≠ ∑ j : Fin r, t j*s (n+1+j.val) := by
  classical
  let M : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => s (i.val+1+j.val)
  have li : LinearIndependent K M.col := Matrix.linearIndependent_cols_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr unit))
  intro r short t
  by_contra! agreement
  let last : Fin d := ⟨r,short⟩
  let cut : Set (Fin d) := {i | i.val < r}
  let embed : Fin r → Fin d := fun j => ⟨j.val,j.isLt.trans short⟩
  have same : M.col last = ∑ j : Fin r, t j • M.col (embed j) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact agreement i.val i.isLt
  apply (li.notMem_span_image (s:=cut) (x:=last) (by simp [cut,last]))
  rw [same]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨embed j,j.isLt,rfl⟩)

end BandwidthHankel

open Polynomial Finset

namespace BandwidthPade

variable {K : Type*} [Field K]

/-- A finite Padé certificate forces the shifted square Hankel block to have full rank.
The proof uses only the first two times the dimension many coefficients. -/
theorem hankel {d : ℕ} (hd : 0 < d) (S P Q : K[X])
    (hp : P.natDegree < d) (hq : Q.natDegree = d) (cop : IsCoprime P Q)
    (cert : X^(d+d) ∣ S*Q-P) :
    (Matrix.of (fun i j : Fin d => S.coeff (i.val+1+j.val))).det ≠ 0 := by
  classical
  let M := Matrix.of (fun i j : Fin d => S.coeff (i.val+1+j.val))
  intro singular
  obtain ⟨v,nz,kernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=M)).mpr singular
  let R : K[X] := ofFn d (fun j : Fin d => v j.rev)
  have Rsum : R = ∑ j : Fin d, monomial j.rev.val (v j) := by
    rw [show R = _ from ofFn_eq_sum_monomial _]
    simpa using (Equiv.sum_comp (Fin.revPerm (n:=d))
      (fun j : Fin d => monomial j.val (v j.rev))).symm
  have Rdeg : R.natDegree < d := ofFn_natDegree_lt hd _
  have Rnz : R ≠ 0 := by
    intro e
    apply nz
    funext j
    have h := congrArg (fun f : K[X] => f.coeff j.rev.val) e
    change (ofFn d (fun k : Fin d => v k.rev)).coeff j.rev.val = (0:K[X]).coeff _ at h
    rw [ofFn_coeff_eq_val_of_lt _ j.rev.isLt] at h
    change v j.rev.rev = 0 at h
    change v j = 0
    simpa only [Fin.rev_rev] using h
  have gap (i : Fin d) : (S*R).coeff (d+i.val)=0 := by
    rw [Rsum,Finset.mul_sum,finsetSum_coeff]
    have row := congrFun kernel i
    change (∑ j : Fin d, S.coeff (i.val+1+j.val)*v j)=0 at row
    rw [← row]
    refine Finset.sum_congr rfl fun j _ => ?_
    have eq : d+i.val=(i.val+1+j.val)+j.rev.val := by
      rw [Fin.val_rev]; have := j.isLt; omega
    rw [eq,coeff_mul_monomial]
  let H : K[X] := ofFn d fun j : Fin d => (S*R).coeff j.val
  have Hdeg : H.natDegree < d := ofFn_natDegree_lt hd _
  have window : X^(d+d) ∣ S*R-H := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [coeff_sub,sub_eq_zero]
    by_cases inside : k < d
    · exact (ofFn_coeff_eq_val_of_lt (fun j : Fin d => (S*R).coeff j.val) inside).symm
    · have i : k-d < d := by omega
      have x := gap ⟨k-d,i⟩
      change (S*R).coeff (d+(k-d))=0 at x
      rwa [show d+(k-d)=k by omega, ← ofFn_coeff_eq_zero_of_ge
        (fun j : Fin d => (S*R).coeff j.val) (Nat.le_of_not_gt inside)] at x
  have cross : X^(d+d) ∣ P*R-Q*H := by
    convert dvd_sub (dvd_mul_of_dvd_right window Q) (dvd_mul_of_dvd_right cert R) using 1 <;> ring
  have small : (P*R-Q*H).natDegree < d+d := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (natDegree_mul_le ..).trans_lt (by omega)
    · exact (natDegree_mul_le ..).trans_lt (by omega)
  have ident : P*R=Q*H := by
    apply sub_eq_zero.mp
    by_contra ne
    have high := natDegree_le_of_dvd cross ne
    rw [natDegree_X_pow] at high
    omega
  have divides : Q ∣ R := cop.symm.dvd_of_dvd_mul_left ⟨H,ident⟩
  exact (not_lt_of_ge (natDegree_le_of_dvd divides Rnz)) (by simpa [hq] using Rdeg)

end BandwidthPade

namespace BandwidthPade
open Polynomial

/-- A nonsingular shifted Hankel matrix after reduction is a certificate over the rationals. -/
theorem lift_obstruction {d p : ℕ} [Fact p.Prime] (s : ℕ → ℕ)
    (good : (Matrix.of (fun i j : Fin d => (s (i.val+1+j.val) : ZMod p))).det ≠ 0) :
    ∀ r, r<d → ∀ v : Fin r → ℚ, ∃ n<d, (s (n+1+r) : ℚ) ≠
      ∑ j : Fin r, v j*(s (n+1+j.val) : ℚ) := by
  let T : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => (s (i.val+1+j.val):ℤ)
  have nonzero : T.det ≠ 0 := by
    intro zero
    apply good
    have e := (Int.castRingHom (ZMod p)).map_det T
    simpa [T,zero,RingHom.mapMatrix,Matrix.map,Function.comp_def] using e.symm
  apply BandwidthHankel.finite_obstruction (s:=fun n => (s n:ℚ))
  intro zero
  apply nonzero
  have e := (Int.castRingHom ℚ).map_det T
  have rat : (T.det:ℚ)=0 := by
    simpa only [Int.coe_castRingHom] using e.trans (by exact_mod_cast zero)
  exact_mod_cast rat

/-- It suffices to match the observed prefix, followed by a polynomial certificate. -/
theorem from_prefix {d p : ℕ} [Fact p.Prime] (hd : 0<d) (s : ℕ → ℕ) (S P Q : (ZMod p)[X])
    (observed : ∀ i, i<d+d → S.coeff i = s i)
    (hp : P.natDegree<d) (hq : Q.natDegree=d) (cop : IsCoprime P Q)
    (cert : X^(d+d) ∣ S*Q-P) :
    ∀ r, r<d → ∀ v : Fin r → ℚ, ∃ n<d, (s (n+1+r) : ℚ) ≠
      ∑ j : Fin r, v j*(s (n+1+j.val):ℚ) := by
  apply lift_obstruction (p:=p) s
  have eq : Matrix.of (fun i j : Fin d => S.coeff (i.val+1+j.val)) =
    Matrix.of (fun i j : Fin d => (s (i.val+1+j.val):ZMod p)) := by
    ext i j
    exact observed _ (by have := i.isLt; have := j.isLt; omega)
  rw [←eq]
  exact hankel hd S P Q hp hq cop cert

end BandwidthPade

namespace BoundedDisplacementParity
open Finset Matrix Polynomial OMA.S_oeis_a259783

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
/-- Complete binary characteristic of the catalogue sequence, by the finite-band boundary
equations. The set bits of the displayed integer specify the odd residues modulo 110. -/
theorem catalogue_parity : ∀ n : ℕ, (sequence n : ZMod 2) =
    if (1650279742094925635282617685 : ℕ).testBit (n%110) then 1 else 0 := by
  /- The band matrix whose permanent is the number of bounded derangements. -/
  let band (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j =>
    if i ≠ j ∧ Nat.dist i.val j.val ≤ 10 then 1 else 0

  have count_det (n : ℕ) : (OMA.S_oeis_a259783.sequence n : (ZMod 2)) = (band n).det := by
    classical
    rw [Matrix.det_apply']
    have sig (σ : Equiv.Perm (Fin n)) : (((Equiv.Perm.sign σ : ℤ) : (ZMod 2))) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq | eq <;> rw [eq] <;> decide
    simp_rw [sig,one_mul]
    simp only [band, Fintype.prod_boole]
    let p := fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ 10
    calc
      _ = ∑ σ, if p σ then (1:(ZMod 2)) else 0 := Finset.natCast_card_filter p univ
      _ = _ := by
        apply sum_congr rfl
        intro σ _
        by_cases h : p σ
        · simp only [h,if_true]
          simp only [p] at h
          simp [h]
        · simp only [h,if_false]
          simp only [p] at h
          simp [h]

  /- Extend the vector by ten zero entries on the left and an infinite zero tail. -/
  let pad {n : ℕ} (v : Fin n → (ZMod 2)) (t : ℕ) : (ZMod 2) :=
    if h : 10 ≤ t ∧ t < n + 10 then v ⟨t-10, by omega⟩ else 0

  have pad_inside {n : ℕ} (v : Fin n → (ZMod 2)) (i : Fin n) :
      pad v (10+i.val) = v i := by
    simp [pad,show 10+i.val<n+10 by have := i.isLt; omega]

  have pad_left {n : ℕ} (v : Fin n → (ZMod 2)) {t : ℕ} (h : t < 10) : pad v t = 0 := by
    simp [pad,show ¬10≤t by omega]

  have pad_right {n : ℕ} (v : Fin n → (ZMod 2)) {t : ℕ} (h : n+10 ≤ t) : pad v t = 0 := by
    simp [pad,show ¬t<n+10 by omega]

  /- The sum at offsets 0..20, with the central position omitted. -/
  let window (x : ℕ → (ZMod 2)) (t : ℕ) : (ZMod 2) :=
    ∑ k : Fin 21, if k.val = 10 then 0 else x (t+k.val)

  /- A padded coordinate can equivalently be evaluated by testing all actual columns. -/
  have pad_sum {n : ℕ} (v : Fin n → (ZMod 2)) (t : ℕ) :
      pad v t = ∑ j : Fin n, if 10+j.val=t then v j else 0 := by
    classical
    by_cases inside : 10 ≤ t ∧ t<n+10
    · let j : Fin n := ⟨t-10, by omega⟩
      have eq : 10+j.val=t := by dsimp [j]; omega
      rw [←eq,pad_inside]
      simp [Fin.val_inj]
    · rw [Finset.sum_eq_zero]
      · simp [pad,inside]
      · intro j _
        have := j.isLt
        simp [show 10+j.val≠t by omega]

  have omit_sum {α : Type} [Fintype α] (b : Prop) [Decidable b] (f : α → (ZMod 2)) :
      (if b then 0 else ∑ j, f j) = ∑ j, if b then 0 else f j := by
    by_cases h : b <;> simp [h]

  /- Row i of the original matrix sees exactly the noncentral entries of the padded window. -/
  have window_eq {n : ℕ} (v : Fin n → (ZMod 2)) (i : Fin n) :
      window (pad v) i.val = (band n *ᵥ v) i := by
    classical
    have row (k : Fin 21) : (if k.val=10 then (0:ZMod 2) else pad v (i.val+k.val)) =
        ∑ j : Fin n, if k.val=10 then 0 else if 10+j.val=i.val+k.val then v j else 0 := by
      by_cases h : k.val=10 <;> simp only [h,if_true,if_false,sum_const_zero,pad_sum]
    change (∑ k : Fin 21, if k.val=10 then (0:ZMod 2) else pad v (i.val+k.val)) = _
    simp_rw [row]
    rw [Finset.sum_comm]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    by_cases ij : i ≠ j ∧ Nat.dist i.val j.val ≤ 10
    · have hv : i.val ≠ j.val := fun e => ij.1 (Fin.ext e)
      have dist := ij.2
      unfold Nat.dist at dist
      let k : Fin 21 := ⟨10+j.val-i.val, by omega⟩
      have key : k.val ≠ 10 ∧ 10+j.val=i.val+k.val := by dsimp [k]; omega
      rw [Finset.sum_eq_single k]
      · simp [band,ij,key]
      · intro l _ hl
        have ne : 10+j.val≠i.val+l.val := fun e => hl (Fin.ext (by omega))
        simp [ne]
      · simp
    · have none (l : Fin 21) (h : l.val ≠ 10) : 10+j.val ≠ i.val+l.val := by
        intro e
        apply ij
        constructor
        · intro q; subst j; omega
        · unfold Nat.dist; have := l.isLt; omega
      rw [Finset.sum_eq_zero]
      · simp [band,ij]
      · intro l _
        by_cases h : l.val=10 <;> simp [h,none l]

  let bit (a : ℕ) (j : Fin 10) : (ZMod 2) := if a.testBit j.val then 1 else 0

  let rows : Array ℕ := #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 8,
    16, 32, 64, 128, 256, 512, 1022, 3, 6, 12, 24, 48, 96, 192,
    384, 768, 510, 1020, 7, 14, 28, 56, 112, 224, 448, 896, 254, 508,
    1016, 15, 30, 60, 120, 240, 480, 960, 126, 252, 504, 1008, 31, 62,
    124, 248, 496, 992, 62, 124, 248, 496, 992, 63, 126, 252, 504, 1008,
    30, 60, 120, 240, 480, 960, 127, 254, 508, 1016, 14, 28, 56, 112,
    224, 448, 896, 255, 510, 1020, 6, 12, 24, 48, 96, 192, 384, 768,
    511, 1022, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1023
  ]

  let form (t : ℕ) (j : Fin 10) : (ZMod 2) := bit (rows[t%110]!) j

  let value (y : Fin 10 → (ZMod 2)) (t : ℕ) : (ZMod 2) := ∑ j, form t j * y j

  let boundaryMatrix (n : ℕ) : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
    fun i j => form (n+10+i.val) j

  let isOddResidue (n : ℕ) := (1650279742094925635282617685:ℕ).testBit (n%110)

  let inverseRows : Array ℕ := #[
    1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1023, 511, 1, 2, 4, 8, 16, 32,
    64, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 767, 639,
    895, 383, 1, 2, 4, 8, 16, 32, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 703, 671, 735, 607, 863, 351, 1, 2, 4, 8,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 687, 679, 695, 663,
    727, 599, 855, 343, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 683, 681, 685, 677, 693, 661, 725, 597, 853, 341, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    341, 682, 767, 597, 596, 598, 594, 602, 586, 618, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 895, 277, 554, 959, 149, 298, 299, 297,
    301, 293, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 293, 586, 875, 297, 594, 859, 329, 658, 731, 585,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 877, 292, 584, 878,
    290, 580, 886, 274, 548, 950, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1023, 73, 146, 292, 439, 145, 290, 443, 137, 274, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 137, 274, 548, 951, 145, 290, 580, 887,
    273, 546, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 955, 409,
    137, 681, 957, 405, 145, 665, 989, 341, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 341, 682, 699, 665,
    733, 597, 528, 666, 731, 601, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 861, 260, 520, 942, 959, 925, 132, 264, 528, 926, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 991, 65, 130, 260, 520, 1007,
    33, 66, 132, 264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 66, 132, 264,
    528, 991, 65, 130, 260, 520, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1007, 487, 33, 66, 132, 743, 1015, 471, 65, 130, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 747, 617, 877, 357, 33, 681,
    749, 613, 885, 341, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 341, 682, 751, 613, 548, 678, 759, 597,
    580, 614, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 887, 273,
    546, 955, 137, 274, 548, 951, 145, 290, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 145, 290, 580, 886, 274, 548, 950, 146, 292, 584, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1023, 439, 145, 290, 443, 137,
    274, 475, 73, 146, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    731, 585, 877, 293, 586, 875, 297, 594, 859, 329, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 329, 658,
    722, 594, 850, 338, 676, 1015, 337, 674, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1019, 345, 329, 361, 297, 425, 169, 681, 1021, 341,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 341, 682, 683, 681, 685, 677, 693, 661, 725, 597, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 853, 256, 512, 938, 939, 937,
    941, 933, 949, 917, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    981, 64, 128, 256, 512, 1002, 1003, 1001, 1005, 997, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1013, 16, 32, 64, 128, 256, 512, 1018,
    1019, 1017, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1021, 4,
    8, 16, 32, 64, 128, 256, 512, 1022, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1023, 1, 2, 4, 8, 16, 32, 64, 128, 256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  ]

  let nullSeeds : Array ℕ := #[
    0, 1, 0, 7, 0, 31, 0, 127, 0, 511, 0, 1023, 1, 1022,
    0, 13, 0, 987, 109, 950, 0, 877, 0, 1, 0, 435, 435, 25,
    426, 716, 0, 409, 0, 1023, 1, 1022, 0, 829, 0, 49, 0, 99,
    99, 99, 99, 1, 98, 164, 296, 560, 0, 97, 0, 487, 0, 1023,
    1, 1022, 0, 205, 0, 411, 411, 193, 346, 620, 0, 1, 0, 439,
    0, 879, 433, 734, 0, 385, 0, 1023, 1, 1022, 0, 1021, 0, 1009,
    0, 961, 0, 769, 0, 1, 0, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512
  ]

  let leftMatrix (r : Fin 110) : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
    fun i j => bit (inverseRows[10*r.val+i.val]!) j

  let seed (r : Fin 110) : Fin 10 → (ZMod 2) := bit (nullSeeds[r.val]!)

  have table_rec : ∀ r : Fin 110, ∀ j : Fin 10,
      window (fun t => form t j) r.val = 0 := by decide +kernel

  have first_rows : (∀ i j : Fin 10, form i.val j = 0) ∧
      ∀ i j : Fin 10, form (10+i.val) j = if i=j then 1 else 0 := by decide +kernel

  have rank_full : ∀ r : Fin 110, isOddResidue r.val = true →
      leftMatrix r * boundaryMatrix r.val = 1 := by decide +kernel

  have rank_deficient : ∀ r : Fin 110, isOddResidue r.val = false →
      seed r ≠ 0 ∧ boundaryMatrix r.val *ᵥ seed r = 0 := by decide +kernel

  have value_left (y : Fin 10 → (ZMod 2)) {t : ℕ} (ht : t<10) : value y t = 0 := by
    dsimp only [value]
    apply sum_eq_zero
    intro j _
    rw [first_rows.1 ⟨t,ht⟩ j,zero_mul]

  have value_seed (y : Fin 10 → (ZMod 2)) (i : Fin 10) : value y (10+i.val) = y i := by
    dsimp only [value]
    simp_rw [first_rows.2]
    simp [ite_mul]

  have form_rec (t : ℕ) (j : Fin 10) : window (fun a => form a j) t = 0 := by
    let r : Fin 110 := ⟨t%110,Nat.mod_lt _ (by decide)⟩
    simpa only [window,form,r,Nat.mod_add_mod] using table_rec r j

  have value_rec (y : Fin 10 → (ZMod 2)) (t : ℕ) : window (value y) t = 0 := by
    have row (k : Fin 21) : (if k.val=10 then (0:ZMod 2) else value y (t+k.val)) =
        ∑ j : Fin 10, (if k.val=10 then 0 else form (t+k.val) j)*y j := by
      by_cases h : k.val=10 <;> simp only [h,if_true,if_false,zero_mul,sum_const_zero,value]
    change (∑ k : Fin 21, if k.val=10 then (0:ZMod 2) else value y (t+k.val))=0
    simp_rw [row]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    have h := congrArg (fun a : (ZMod 2) => a*y j) (form_rec t j)
    simpa only [window,sum_mul,ite_mul,zero_mul] using h

  let firstTwenty (x : ℕ → (ZMod 2)) (t : ℕ) : (ZMod 2) :=
    ∑ k : Fin 20, if k.val=10 then 0 else x (t+k.val)

  have split_window (x : ℕ → (ZMod 2)) (t : ℕ) :
      window x t = firstTwenty x t + x (t+20) := by
    dsimp only [window]
    rw [Fin.sum_univ_castSucc]
    rfl

  /- The last coordinate in each row has coefficient one, so a zero left boundary and
  ten initial coordinates determine the whole finite solution. -/
  have finite_uniqueness (n : ℕ) (x y : ℕ → (ZMod 2))
      (start : ∀ t, t<20 → x t=y t)
      (hx : ∀ t, t<n → window x t=0) (hy : ∀ t, t<n → window y t=0) :
      ∀ u, u<n+20 → x u=y u := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu
      by_cases small : u<20
      · exact start u small
      let t := u-20
      have tu : t+20=u := by dsimp [t]; omega
      have tn : t<n := by omega
      have same : firstTwenty x t=firstTwenty y t := by
        apply sum_congr rfl
        intro k _
        have lt : t+k.val<u := by have := k.isLt; omega
        rw [ih _ lt (by omega)]
      have ex := hx t tn
      have ey := hy t tn
      rw [split_window,tu,same] at ex
      rw [split_window,tu] at ey
      exact add_left_cancel (ex.trans ey.symm)

  let initialSeed {n : ℕ} (v : Fin n → (ZMod 2)) : Fin 10 → (ZMod 2) := fun i => pad v (10+i.val)

  have padded_agreement {n : ℕ} (v : Fin n → (ZMod 2)) (hv : band n *ᵥ v = 0) :
      ∀ t, t<n+20 → pad v t = value (initialSeed v) t := by
    apply finite_uniqueness
    · intro t ht
      by_cases left : t<10
      · rw [pad_left v left,value_left _ left]
      · let j : Fin 10 := ⟨t-10,by omega⟩
        have eq : 10+j.val=t := by dsimp [j]; omega
        rw [←eq,value_seed]
    · intro t ht
      exact (window_eq v ⟨t,ht⟩).trans (congrFun hv ⟨t,ht⟩)
    · intro t _; exact value_rec _ t

  let restricted (n : ℕ) (y : Fin 10 → (ZMod 2)) : Fin n → (ZMod 2) := fun i => value y (10+i.val)

  have boundary_apply (n : ℕ) (y : Fin 10 → (ZMod 2)) (i : Fin 10) :
      (boundaryMatrix n *ᵥ y) i = value y (n+10+i.val) := rfl

  have agrees_on_window {n : ℕ} (y : Fin 10 → (ZMod 2)) (hy : boundaryMatrix n *ᵥ y=0)
      (t : ℕ) (ht : t<n+20) : pad (restricted n y) t = value y t := by
    by_cases left : t<10
    · rw [pad_left _ left, value_left _ left]
    by_cases middle : t<n+10
    · let j : Fin n := ⟨t-10,by omega⟩
      have eq : 10+j.val=t := by dsimp [j]; omega
      rw [←eq,pad_inside]
    · let i : Fin 10 := ⟨t-(n+10),by omega⟩
      have eq : n+10+i.val=t := by dsimp [i];omega
      rw [pad_right _ (by omega),←eq,←boundary_apply]
      exact (congrFun hy i).symm

  have kernel_equiv (n : ℕ) : (∃ v ≠ 0, band n *ᵥ v=0) ↔
      ∃ y ≠ 0, boundaryMatrix n *ᵥ y=0 := by
    constructor
    · rintro ⟨v,vne,hv⟩
      let y := initialSeed v
      have ag := padded_agreement v hv
      refine ⟨y,?_,?_⟩
      · intro zero; apply vne; funext i
        have eq := ag (10+i.val) (by have := i.isLt; omega)
        change pad v (10+i.val)=value y (10+i.val) at eq
        simpa [zero,value,pad_inside] using eq
      · funext i
        have eq := ag (n+10+i.val) (by have := i.isLt; omega)
        rw [boundary_apply]
        exact eq.symm.trans (pad_right _ (by omega))
    · rintro ⟨y,yne,hy⟩
      let v := restricted n y
      have ag := agrees_on_window y hy
      refine ⟨v,?_,?_⟩
      · intro zero; apply yne; funext i
        have eq := ag (10+i.val) (by have := i.isLt; omega)
        change pad v (10+i.val)=value y (10+i.val) at eq
        rw [value_seed,zero] at eq
        simpa [pad] using eq.symm
      · funext i
        rw [←window_eq]
        change window (pad (restricted n y)) i.val=0
        rw [←value_rec y i.val]
        apply sum_congr rfl
        intro k _
        rw [ag _ (by have := i.isLt; have := k.isLt; omega)]

  have det_zero_iff (n : ℕ) : (band n).det = 0 ↔ (boundaryMatrix n).det = 0 := by
    rw [←Matrix.exists_mulVec_eq_zero_iff,←Matrix.exists_mulVec_eq_zero_iff]
    exact kernel_equiv n

  have boundary_mod (n : ℕ) : boundaryMatrix (n%110)=boundaryMatrix n := by
    ext i j
    simp only [boundaryMatrix,form,Nat.add_assoc,Nat.mod_add_mod]

  have parity (n : ℕ) : (OMA.S_oeis_a259783.sequence n : (ZMod 2)) =
      if isOddResidue n then 1 else 0 := by
    let r : Fin 110 := ⟨n%110,Nat.mod_lt _ (by decide)⟩
    have eq : boundaryMatrix r.val=boundaryMatrix n := boundary_mod n
    have same : isOddResidue r.val=isOddResidue n := by simp [isOddResidue,r]
    rw [count_det]
    cases h : isOddResidue n with
    | false =>
      obtain ⟨ne,ker⟩ := rank_deficient r (same.trans h)
      rw [eq] at ker
      exact (det_zero_iff n).mpr (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,ne,ker⟩)
    | true =>
      have inverse := rank_full r (same.trans h)
      rw [eq] at inverse
      have ne : (band n).det≠0 := fun z => Matrix.det_ne_zero_of_left_inverse inverse ((det_zero_iff n).mp z)
      have all : ∀ a : (ZMod 2), a≠0 → a=1 := by decide
      exact all _ ne

  exact parity

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
/-- A nonsingular binary Hankel block occurs arbitrarily far out. It excludes each
smaller rational recurrence, even with arbitrary rational denominators. The same data
identify the minimal binary recurrence and the least positive parity period. -/
theorem binary_results :
    (∀ r N : ℕ, HasRecurrence r N → 88 ≤ r) ∧
    (∀ n : ℕ, (sequence (n+88) : ZMod 2) = (sequence n : ZMod 2) +
      (sequence (n+22) : ZMod 2) + (sequence (n+44) : ZMod 2) + (sequence (n+66) : ZMod 2)) ∧
    (∀ r N : ℕ, ∀ c : Fin r → ZMod 2,
      (∀ n, N≤n → (sequence (n+r) : ZMod 2) = ∑ j : Fin r,c j*(sequence (n+j.val):ZMod 2)) →
      88 ≤ r) ∧
    (∀ p : ℕ, (∀ n, (sequence (n+p):ZMod 2) = (sequence n : ZMod 2)) → 110 ∣ p) := by
  let lane (m a k : ℕ) : (ZMod 2) := if k < m ∧ a.testBit k=true then 1 else 0

  let packed (m a : ℕ) : (ZMod 2)[X] := ofFn m fun j : Fin m => lane m a j.val

  have at_lane (m a k : ℕ) : (packed m a).coeff k = lane m a k := by
    by_cases h : k < m
    · exact ofFn_coeff_eq_val_of_lt (fun j : Fin m => lane m a j.val) h
    · dsimp only [packed]
      rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h)]
      simp [lane,h]

  let conv (m a n b k : ℕ) : (ZMod 2) :=
    ∑ j ∈ range (k+1), lane m a j * lane n b (k-j)

  have conv_coeff (m a n b k : ℕ) :
      (packed m a * packed n b).coeff k = conv m a n b k := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [at_lane,conv]

  let s : ℕ := 1901415510427776076628483837584557173783946297689429
  let p : ℕ := 393457268418094908757
  let q : ℕ := 309485083608338955753226241
  let u : ℕ := 19740968791124084944557392
  let v : ℕ := 24289060703438180625

  let S := packed 176 s
  let P := packed 69 p
  let Q := packed 89 q
  let U := packed 85 u
  let V := packed 65 v

  have products : (∀ k : Fin 176, conv 176 s 89 q k.val = lane 69 p k.val) ∧
      (∀ k : Fin 160, conv 85 u 69 p k.val + conv 65 v 89 q k.val =
        if k.val=0 then 1 else 0) := by decide +kernel

  have bound {m : ℕ} (hm : 1 ≤ m) (a : ℕ) : (packed m a).natDegree < m :=
    ofFn_natDegree_lt hm _

  have degrees : P.natDegree<88 ∧ Q.natDegree=88 := by
    have hp  : P.natDegree < 69 := bound (m:=69) (by decide) p
    have hq  : Q.natDegree < 89 := bound (m:=89) (by decide) q
    refine ⟨hp.trans (by decide),natDegree_eq_of_le_of_coeff_ne_zero (by omega) ?_⟩
    rw [at_lane]
    decide

  have coprime : IsCoprime P Q := by
    refine ⟨U,V,?_⟩
    have small : (U*P+V*Q).natDegree < 160 := by
      have p0  : P.natDegree < 69 := bound (m:=69) (by decide) p
      have q0  : Q.natDegree < 89 := bound (m:=89) (by decide) q
      have u0  : U.natDegree < 85 := bound (m:=85) (by decide) u
      have v0  : V.natDegree < 65 := bound (m:=65) (by decide) v
      apply (natDegree_add_le ..).trans_lt
      apply max_lt
      · exact (natDegree_mul_le ..).trans_lt (by omega)
      · exact (natDegree_mul_le ..).trans_lt (by omega)
    ext k
    by_cases h : k<160
    · rw [coeff_add,conv_coeff,conv_coeff,coeff_one]
      simpa [eq_comm] using products.2 ⟨k,h⟩
    · rw [coeff_eq_zero_of_natDegree_lt (small.trans_le (Nat.le_of_not_gt h)),coeff_one]
      simp [show k≠0 by omega]

  have truncated : X^(88+88) ∣ S*Q-P := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [coeff_sub,sub_eq_zero,conv_coeff,at_lane]
    exact products.1 ⟨k,hk⟩

  have nonzero_hankel : (Matrix.of (fun i j : Fin 88 => S.coeff (i.val+1+j.val))).det ≠ 0 :=
    BandwidthPade.hankel (by decide) _ P Q degrees.1 degrees.2 coprime truncated

  let residue (n : ℕ) : (ZMod 2) := if (1650279742094925635282617685:ℕ).testBit (n%110) then 1 else 0

  have actual_residue (n : ℕ) : (sequence n : (ZMod 2)) = residue n := catalogue_parity n

  have residue_congr (a b : ℕ) (h : a%110 = b%110) : residue a = residue b :=
    congrArg (fun k : ℕ => if (1650279742094925635282617685:ℕ).testBit k then (1:(ZMod 2)) else 0) h

  have observed_small : ∀ i : Fin 176, lane 176 s i.val = residue i.val := by
    decide +kernel

  have observed_after (N i : ℕ) (hi : i<176) :
      S.coeff i = (sequence (110*N+i) : (ZMod 2)) := by
    rw [at_lane,actual_residue]
    exact (observed_small ⟨i,hi⟩).trans (residue_congr _ _ (by simp [Nat.add_mod]))

  /- The lower bound applies to every possible starting index and arbitrary rational coefficients. -/
  have lower_eighty_eight (r N : ℕ) (h : HasRecurrence r N) : 88 ≤ r := by
    by_contra! short
    obtain ⟨c,law⟩ := h
    let f := fun i => sequence (110*N+i)
    have certificate := BandwidthPade.from_prefix (d:=88) (p:=2) (by decide)
      f S P Q (observed_after N) degrees.1 degrees.2
      coprime truncated
    obtain ⟨m,_,bad⟩ := certificate r short c
    apply bad
    simpa only [f,Nat.add_assoc] using law (110*N+(m+1)) (by omega)

  have small_recurrence : ∀ i : Fin 110,
      residue (i.val+88) = residue i.val + residue (i.val+22) +
        residue (i.val+44) + residue (i.val+66) := by decide +kernel

  have binary_recurrence (n : ℕ) :
      (sequence (n+88) : (ZMod 2)) = (sequence n : (ZMod 2)) + (sequence (n+22) : (ZMod 2)) +
        (sequence (n+44) : (ZMod 2)) + (sequence (n+66) : (ZMod 2)) := by
    simp only [actual_residue]
    have g (k : ℕ) : residue (n%110+k) = residue (n+k) :=
      residue_congr _ _ (Nat.mod_add_mod ..)
    have e := small_recurrence ⟨n%110, Nat.mod_lt _ (by decide)⟩
    change residue (n%110+88) = residue (n%110) + residue (n%110+22) +
      residue (n%110+44) + residue (n%110+66) at e
    rw [g 88,g 22,g 44,g 66,residue_congr (n%110) n (Nat.mod_mod ..)] at e
    exact e

  /- Over the binary field the order 88 just exhibited is minimal even on a tail. -/
  have binary_minimal (r N : ℕ) (c : Fin r → (ZMod 2))
      (law : ∀ n, N≤n → (sequence (n+r) : (ZMod 2)) = ∑ j : Fin r,c j*(sequence (n+j.val):(ZMod 2))) :
      88 ≤ r := by
    by_contra! short
    let f := fun i => (sequence (110*N+i) : (ZMod 2))
    have block : (Matrix.of fun i j : Fin 88 => f (i.val+1+j.val)).det ≠ 0 := by
      have eq : (Matrix.of fun i j : Fin 88 => S.coeff (i.val+1+j.val)) =
          Matrix.of fun i j : Fin 88 => f (i.val+1+j.val) := by
        ext i j
        exact observed_after N _ (by have := i.isLt; have := j.isLt; omega)
      exact eq ▸ nonzero_hankel
    obtain ⟨m,_,bad⟩ := BandwidthHankel.finite_obstruction f block r short c
    apply bad
    simpa only [f,Nat.add_assoc] using law (110*N+(m+1)) (by omega)

  have distinguish : ∀ k : Fin 110, k.val ≠ 0 →
      ∃ i : Fin 110, residue (i.val+k.val) ≠ residue i.val := by decide +kernel

  have period_dvd (p : ℕ) (hp : ∀ n, (sequence (n+p):(ZMod 2)) = (sequence n : (ZMod 2))) : 110 ∣ p := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra bad
    let k : Fin 110 := ⟨p%110,Nat.mod_lt _ (by decide)⟩
    obtain ⟨i,hi⟩ := distinguish k bad
    apply hi
    have e := hp i.val
    simp only [actual_residue] at e
    exact (residue_congr (i.val+k.val) (i.val+p) (Nat.add_mod_mod ..)).trans e

  exact ⟨lower_eighty_eight,binary_recurrence,binary_minimal,period_dvd⟩

end BoundedDisplacementParity

namespace OMA.R_oeis_a259783_R1
open OMA.S_oeis_a259783

/-- The transpose-symmetric transfer gives a monic upper recurrence from the empty permutation onward. -/
def H1 : Prop := HasRecurrence 92890 0


/-- The remaining finite obstruction is needed only for orders at least 88. -/
def H2 : Prop := ∀ r : ℕ, 88 ≤ r → r < 92890 → ∀ t : Fin r → ℚ, ∃ n < 92890,
  (sequence (n+1+r) : ℚ) ≠ ∑ j : Fin r,t j*sequence (n+1+j.val)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259783.main := by
  intro upper obstruction
  refine ⟨upper,?_⟩
  obtain ⟨c,law⟩ := upper
  rintro r N ⟨t,eventual⟩
  have bound := BoundedDisplacementParity.binary_results.1 r N ⟨t,eventual⟩
  by_contra! short
  let s := fun n => (sequence n : ℚ)
  have global (n : ℕ) : s (n+92890)=∑ j : Fin 92890,c j*s (n+j.val) :=
    law n (Nat.zero_le n)
  have reversible := BandwidthRestart.reversible (D:=92889) s c global
    (obstruction 92889 (by decide) (by decide))
  obtain ⟨m,_,bad⟩ := obstruction r bound short t
  exact bad (BandwidthRestart.restart (d:=92890) (by decide) s c reversible global
    r N t eventual (m+1))

end OMA.R_oeis_a259783_R1

namespace BoundedDisplacementCertificates
open Polynomial OMA.S_oeis_a259783

/-- A reduced Padé fraction modulo five, together with its first 185780 actual
coefficients and the upper recurrence, gives the exact eventual rational order. -/
theorem minimal_of_mod_five_prefix (upper : HasRecurrence 92890 0) {d : ℕ} (size : d = 92890)
    (S P Q : (ZMod 5)[X])
    (observed : ∀ i : ℕ, i < d + d → S.coeff i = (sequence i : ZMod 5))
    (degP : P.natDegree < d) (degQ : Q.natDegree = d)
    (cop : IsCoprime P Q) (pade : X^(d+d) ∣ S * Q - P) :
    type_of% @OMA.S_oeis_a259783.main := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : 0 < d := by omega
  have obstruction := BandwidthPade.from_prefix (d := d) (p := 5) hd
    sequence S P Q observed degP degQ cop pade
  subst d
  exact OMA.R_oeis_a259783_R1.main upper (fun r _ hr t => obstruction r hr t)

end BoundedDisplacementCertificates
