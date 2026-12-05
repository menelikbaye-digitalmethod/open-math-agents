import OMAReductions.R_oeis_a106303_R1
import Mathlib

/-! Prime-power lifting for the order of the pentanacci companion matrix. -/

namespace OMA.PentanacciLift

private theorem expansion {R : Type*} [Ring R] (x : R) (n : ℕ) :
    ∃ t : R, (1+x)^n = 1 + (n:R)*x + (n.choose 2:R)*x^2 + t*x^3 := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(n.choose 2:R)+t+t*x,?_⟩
    rw [pow_succ, ht, show (n+1).choose 2 = n+n.choose 2 by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]]
    push_cast
    noncomm_ring

theorem expansion_at {R : Type*} [Ring R] (B : R) (p j d : ℕ)
    (h₂ : p^d ∣ (p.choose 2) * p^(2*j)) (h₃ : d ≤ 3*j) :
    ∃ C : R, (1+((p^j:ℕ):R)*B)^p =
      1+((p^(j+1):ℕ):R)*B+((p^d:ℕ):R)*C := by
  let x : R := ((p^j:ℕ):R) * B
  obtain ⟨t,ht⟩ := expansion x p
  obtain ⟨a,ha⟩ := h₂
  obtain ⟨b,hb⟩ := pow_dvd_pow p h₃
  have xpow (k : ℕ) : x^k = ((p^(k*j):ℕ):R)*B^k := by
    dsimp [x]
    rw [(Nat.cast_commute _ B).mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm j k]
  have linear : (p:R)*x = ((p^(j+1):ℕ):R)*B := by
    dsimp [x]
    rw [← mul_assoc, ← Nat.cast_mul, pow_succ']
  have quadratic : (p.choose 2:R)*x^2 = ((p^d:ℕ):R)*((a:R)*B^2) := by
    rw [xpow,← mul_assoc,← Nat.cast_mul,ha,Nat.cast_mul,mul_assoc]
  have cubic : t*x^3 = ((p^d:ℕ):R)*((b:R)*(t*B^3)) := by
    rw [xpow,← mul_assoc,(Nat.cast_commute (p^(3*j)) t).eq.symm, hb, Nat.cast_mul]
    noncomm_ring
  refine ⟨(a:R)*B^2+(b:R)*(t*B^3),?_⟩
  change (1+x)^p = _
  rw [ht,linear,quadratic,cubic,mul_add]
  abel

theorem raised {R : Type*} [Ring R] (B : R) (p j : ℕ) (hj : 1 ≤ j) :
    ∃ C : R, (1+((p^j:ℕ):R)*B)^p = 1+((p^(j+1):ℕ):R)*C := by
  obtain ⟨C,hC⟩ := expansion_at B p j (j+1)
    (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : j+1 ≤ 2*j)) _) (by omega)
  exact ⟨B+C,by rwa [mul_add,← add_assoc]⟩

theorem raised_linear {R : Type*} [Ring R] (B : R) (p j : ℕ) (hp : p.Prime)
    (hj : 1 ≤ j) (h : p ≠ 2 ∨ 2 ≤ j) :
    ∃ C : R, (1+((p^j:ℕ):R)*B)^p =
      1+((p^(j+1):ℕ):R)*(B+(p:R)*C) := by
  have divis : p^(j+2) ∣ p.choose 2 * p^(2*j) := by
    rcases h with h | h
    · obtain ⟨v,hv⟩ := hp.dvd_choose_self (by decide : (2:ℕ) ≠ 0) (by have := hp.two_le; omega)
      rw [hv, mul_right_comm, ← pow_succ']
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : j+2 ≤ 2*j)) _
  obtain ⟨C,hC⟩ := expansion_at B p j (j+2) divis (by omega)
  refine ⟨C,?_⟩
  rw [hC,mul_add,← mul_assoc,← Nat.cast_mul,← pow_succ,← add_assoc]

end OMA.PentanacciLift

namespace OMA.PentanacciOrder

open OMA.S_oeis_a106303
open scoped Matrix

private abbrev Mat (R : Type*) := Matrix (Fin 5) (Fin 5) R

private def companion (R : Type*) [Zero R] [One R] : Mat R :=
  !![0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1;
     1, 1, 1, 1, 1]

private def backwards : Mat ℤ :=
  !![-1, -1, -1, -1, 1;
     1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0]

private def integerUnit : (Mat ℤ)ˣ where
  val := companion ℤ
  inv := backwards
  val_inv := by decide +kernel
  inv_val := by decide +kernel

private def reduce (m : ℕ) : Mat ℤ →+* Mat (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix

private def unitAt (m : ℕ) : (Mat (ZMod m))ˣ :=
  Units.map (reduce m).toMonoidHom integerUnit

private theorem unit_value (m : ℕ) :
    (unitAt m).val = companion (ZMod m) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitAt, reduce, integerUnit, companion]

private def basis (m : ℕ) (i : Fin 5) : Fin 5 → ZMod m := Pi.single i 1

private def state (m n : ℕ) (i : Fin 5) : ZMod m :=
  (f (n+i.val) : ZMod m)

private theorem state_zero (m : ℕ) : state m 0 = basis m 4 := by
  funext i
  fin_cases i <;> simp [state,basis,f]

private theorem state_succ (m n : ℕ) :
    companion (ZMod m) *ᵥ state m n = state m (n+1) := by
  funext i
  fin_cases i <;> 
    simp [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, state, Nat.add_assoc, f]

private theorem state_pow (m n : ℕ) :
    state m n = (companion (ZMod m))^n *ᵥ basis m 4 := by
  induction n with
  | zero => rw [state_zero, pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, state_succ]

private theorem matrix_basis (m : ℕ) (j : Fin 4) :
    companion (ZMod m) *ᵥ basis m j.succ = basis m j.castSucc + basis m 4 := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [companion,basis,Matrix.mulVec,dotProduct,Pi.single_apply]

private theorem fixed_basis_of_fixed_seed (m : ℕ) (P : ℕ)
    (h : (companion (ZMod m))^P *ᵥ basis m 4 = basis m 4) :
    (companion (ZMod m))^P = 1 := by
  let C := companion (ZMod m)
  let T := C^P
  have step (j : Fin 4) (hj : T *ᵥ basis m j.succ = basis m j.succ) :
      T *ᵥ basis m j.castSucc = basis m j.castSucc := by
    have e := calc
      T *ᵥ (basis m j.castSucc + basis m 4) = T *ᵥ (C *ᵥ basis m j.succ) := by rw [matrix_basis]
      _ = C *ᵥ (T *ᵥ basis m j.succ) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [T, ← pow_succ, ← pow_succ']
      _ = basis m j.castSucc + basis m 4 := by rw [hj, matrix_basis]
    rw [Matrix.mulVec_add, h] at e
    exact add_right_cancel e
  have h3 : T *ᵥ basis m 3 = basis m 3 := step 3 h
  have h2 : T *ᵥ basis m 2 = basis m 2 := step 2 h3
  have h1 : T *ᵥ basis m 1 = basis m 1 := step 1 h2
  have h0 : T *ᵥ basis m 0 = basis m 0 := step 0 h1
  have every (i : Fin 5) : T *ᵥ basis m i = basis m i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h
  ext i j
  have col := congrFun (every j) i
  simpa [basis, Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using col

private theorem period_iff (m P : ℕ) :
    (∀ n, f (n+P) ≡ f n [MOD m]) ↔ (unitAt m)^P = 1 := by
  have powers : ∀ r : ℕ, ((unitAt m)^r).val = (companion (ZMod m))^r := by
    intro r
    rw [Units.val_pow_eq_pow_val, unit_value]
  constructor
  · intro h
    apply Units.ext
    rw [powers, Units.val_one]
    apply fixed_basis_of_fixed_seed
    rw [← state_pow, ← state_zero]
    funext j
    simp only [state, zero_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (by simpa [Nat.add_comm] using h j.val)
  · intro h n
    have hh : (companion (ZMod m))^P = 1 := by
      simpa only [powers, Units.val_one] using congrArg Units.val h
    have eq : state m (n+P) = state m n := by
      rw [state_pow, state_pow, pow_add, hh, mul_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [state] using congrFun eq (0 : Fin 5))

theorem period_order (m : ℕ) [NeZero m] : a m = orderOf (unitAt m) := by
  have positive := orderOf_pos (unitAt m)
  have member : orderOf (unitAt m) ∈ {P : ℕ | 0 < P ∧ ∀ n, f (n+P) ≡ f n [MOD m]} :=
    ⟨positive,(period_iff _ _).2 (pow_orderOf_eq_one _)⟩
  unfold a
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) member)
  refine le_csInf ⟨_,member⟩ ?_
  intro P h
  exact Nat.le_of_dvd h.1 (orderOf_dvd_iff_pow_eq_one.2 ((period_iff _ _).1 h.2))

private theorem scalar_entry (m : ℕ) (B : Mat ℤ) (i j : Fin 5) :
    (((m : Mat ℤ) * B) i j) = (m : ℤ)*B i j := by
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_mul]

private theorem kernel_iff (m : ℕ) (B : Mat ℤ) :
    reduce m B = 0 ↔ ∃ C : Mat ℤ, B = (m : Mat ℤ)*C := by
  constructor
  · intro h
    have all : ∀ i j, (m : ℤ) ∣ B i j := by
      intro i j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      have e := congrFun (congrFun h i) j
      simpa [reduce, RingHom.mapMatrix_apply] using e
    choose C hC using all
    let D : Mat ℤ := Matrix.of C
    refine ⟨D,?_⟩
    ext i j
    rw [scalar_entry]
    exact hC i j
  · rintro ⟨C, rfl⟩
    simp [map_mul]

private theorem state_return (m r : ℕ) :
    (unitAt m)^r = 1 ↔
      ∃ B : Mat ℤ, (companion ℤ)^r = 1+(m:Mat ℤ)*B := by
  have equ : (unitAt m)^r = 1 ↔ reduce m ((companion ℤ)^r - 1) = 0 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, map_sub, map_one, sub_eq_zero,
      map_pow]
    rfl
  rw [equ,kernel_iff]
  constructor
  · rintro ⟨B,h⟩
    exact ⟨B,by rw [← h]; abel⟩
  · rintro ⟨B,h⟩
    exact ⟨B,by rw [h]; abel⟩

private noncomputable def order (m : ℕ) := orderOf (unitAt m)

private theorem order_pos (m : ℕ) (hm : 0 < m) : 0 < order m := by
  let : NeZero m := ⟨hm.ne'⟩
  exact orderOf_pos _

private theorem return_order (m : ℕ) :
    ∃ B : Mat ℤ, (companion ℤ)^order m = 1+(m:Mat ℤ)*B :=
  (state_return _ _).1 (pow_orderOf_eq_one _)

private theorem order_divides {m r : ℕ}
    (h : ∃ B : Mat ℤ, (companion ℤ)^r = 1+(m:Mat ℤ)*B) :
    order m ∣ r := orderOf_dvd_iff_pow_eq_one.2 ((state_return _ _).2 h)

private theorem order_mono {m n : ℕ} (h : m ∣ n) : order m ∣ order n := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨B,hB⟩ := return_order (m*t)
  exact order_divides ⟨(t:Mat ℤ)*B,by rw [hB,Nat.cast_mul,mul_assoc]⟩

private theorem residue_cancel {p j : ℕ} (hp : 0 < p) (B : Mat ℤ) :
    (∃ D : Mat ℤ, ((p^j:ℕ):Mat ℤ)*B = ((p^(j+1):ℕ):Mat ℤ)*D) ↔
      reduce p B = 0 := by
  rw [kernel_iff]
  constructor
  · rintro ⟨D,h⟩
    refine ⟨D,?_⟩
    ext i k
    have e := congrFun (congrFun h i) k
    simp only [scalar_entry] at e ⊢
    rw [pow_succ, Nat.cast_mul,mul_assoc] at e
    exact mul_left_cancel₀ (by exact_mod_cast (pow_pos hp j).ne') e
  · rintro ⟨D,rfl⟩
    exact ⟨D,by rw [pow_succ,Nat.cast_mul,mul_assoc]⟩

private theorem order_mismatch {p j : ℕ}
    (h : order (p^j) ≠ order (p^(j+1))) :
    ¬ (unitAt (p^(j+1)))^order (p^j) = 1 := by
  intro hoff
  exact h (Nat.dvd_antisymm
    (order_mono (pow_dvd_pow p (by omega)))
    (orderOf_dvd_iff_pow_eq_one.2 hoff))

private theorem difference_entry {p j : ℕ} (hp : 0 < p) {B : Mat ℤ}
    (hB : (companion ℤ)^order (p^j) = 1+((p^j:ℕ):Mat ℤ)*B) :
    ((unitAt (p^(j+1)))^order (p^j) = 1) ↔ reduce p B = 0 := by
  rw [state_return,hB,← residue_cancel hp]
  constructor
  · rintro ⟨D,h⟩
    exact ⟨D,add_left_cancel h⟩
  · rintro ⟨D,h⟩
    exact ⟨D,by rw [h]⟩

private theorem exact_factor {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (h : order (p^j) ≠ order (p^(j+1))) :
    order (p^(j+1)) = p * order (p^j) := by
  obtain ⟨B,hB⟩ := return_order (p^j)
  obtain ⟨C,hC⟩ := OMA.PentanacciLift.raised B p j hj
  have hi : order (p^(j+1)) ∣ order (p^j)*p :=
    order_divides ⟨C,by rw [pow_mul,hB,hC]⟩
  obtain ⟨d,hd⟩ := order_mono (m := p^j) (n := p^(j+1)) (pow_dvd_pow p (by omega))
  rw [hd] at hi
  have div : d ∣ p := (Nat.mul_dvd_mul_iff_left (order_pos _ (pow_pos hp.pos _))).1 hi
  rcases (Nat.dvd_prime hp).1 div with d1 | dp
  · rw [d1,mul_one] at hd
    exact False.elim (h hd.symm)
  · rw [hd,dp,mul_comm]

private theorem maintain {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hlevel : p ≠ 2 ∨ 2 ≤ j)
    (hmismatch : order (p^j) ≠ order (p^(j+1))) :
    order (p^(j+1)) ≠ order (p^(j+1+1)) := by
  obtain ⟨B,hB⟩ := return_order (p^j)
  have nz : reduce p B ≠ 0 :=
    (difference_entry hp.pos hB).not.mp (order_mismatch hmismatch)
  obtain ⟨C,hC⟩ := OMA.PentanacciLift.raised_linear B p j hp hj hlevel
  have hnext : (companion ℤ)^order (p^(j+1)) =
      1+((p^(j+1):ℕ):Mat ℤ)*(B+(p:Mat ℤ)*C) := by
    rw [exact_factor hp hj hmismatch,mul_comm,pow_mul,hB,hC]
  have next_nz : reduce p (B+(p:Mat ℤ)*C) ≠ 0 := by
    simpa [map_add,map_mul,ZMod.natCast_self] using nz
  intro same
  have yes : (unitAt (p^(j+1+1)))^order (p^(j+1)) = 1 := by
    rw [same]
    exact pow_orderOf_eq_one _
  exact next_nz ((difference_entry hp.pos hnext).1 yes)

private theorem chain {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hlevel : p ≠ 2 ∨ 2 ≤ j)
    (hstart : order (p^j) ≠ order (p^(j+1))) : ∀ t : ℕ,
      order (p^(j+t)) = p^t * order (p^j) ∧
      order (p^(j+t)) ≠ order (p^(j+t+1)) := by
  intro t
  induction t with
  | zero => simp [hstart]
  | succ t ih =>
    have hnew : 1 ≤ j+t := by omega
    have hlevel' : p ≠ 2 ∨ 2 ≤ j+t := by omega
    constructor
    · rw [show j+(t+1)=j+t+1 by omega, exact_factor hp hnew ih.2, ih.1, pow_succ']
      rw [mul_assoc]
    · exact maintain hp hnew hlevel' ih.2

private theorem twelfth :
    (companion ℤ)^12 = !![61, 92, 108, 116, 120;
      120, 181, 212, 228, 236;
      236, 356, 417, 448, 464;
      464, 700, 820, 881, 912;
      912, 1376, 1612, 1732, 1793] := by
  have doubled : (companion ℤ)^2 = !![0, 0, 1, 0, 0;
      0, 0, 0, 1, 0;
      0, 0, 0, 0, 1;
      1, 1, 1, 1, 1;
      1, 2, 2, 2, 2] := by decide +kernel
  have fourth : (companion ℤ)^4 = !![0, 0, 0, 0, 1;
      1, 1, 1, 1, 1;
      1, 2, 2, 2, 2;
      2, 3, 4, 4, 4;
      4, 6, 7, 8, 8] := by
    rw [show (companion ℤ)^4 = (companion ℤ)^2*(companion ℤ)^2 from pow_add _ 2 2,doubled]
    decide +kernel
  have eighth : (companion ℤ)^8 = !![4, 6, 7, 8, 8;
      8, 12, 14, 15, 16;
      16, 24, 28, 30, 31;
      31, 47, 55, 59, 61;
      61, 92, 108, 116, 120] := by
    rw [show (companion ℤ)^8 = (companion ℤ)^4*(companion ℤ)^4 from pow_add _ 4 4,fourth]
    decide +kernel
  rw [show (companion ℤ)^12 = (companion ℤ)^8*(companion ℤ)^4 from pow_add _ 8 4,eighth,fourth]
  decide +kernel

private theorem twelve_four : (unitAt 4)^12 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  change (reduce 4 (companion ℤ))^12 = 1
  rw [← map_pow,twelfth]
  decide +kernel

private theorem twelve_eight : (unitAt 8)^12 ≠ 1 := by
  rw [ne_eq,Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one]
  change (reduce 8 (companion ℤ))^12 ≠ 1
  rw [← map_pow,twelfth]
  decide +kernel

private theorem second_nontrivial : order 4 ≠ order 8 := by
  intro same
  have hd : order 4 ∣ 12 := orderOf_dvd_iff_pow_eq_one.2 twelve_four
  rw [same] at hd
  exact twelve_eight (orderOf_dvd_iff_pow_eq_one.1 hd)

private theorem order_growth (p : ℕ) (hp : p.Prime) (hmismatch : order p ≠ order (p^2))
    (k : ℕ) (hk : 0 < k) : order (p^k) = p^(k-1)*order p := by
  have hfirst : order (p^1) ≠ order (p^(1+1)) := by simpa only [pow_one] using hmismatch
  by_cases htwo : p = 2
  · subst p
    by_cases high : 2 ≤ k
    · have start : order (2^2) ≠ order (2^(2+1)) := second_nontrivial
      have mul2 : order (2^2) = 2 * order 2 := by
        simpa only [pow_one] using exact_factor Nat.prime_two (j := 1) (by decide) hfirst
      have hh := (chain Nat.prime_two (j:=2) (by decide) (Or.inr (by decide)) start (k-2)).1
      rw [show 2+(k-2)=k by omega, mul2,← mul_assoc,← pow_succ,
        show k-2+1=k-1 by omega] at hh
      exact hh
    · have h : k=1 := by omega
      simp [h]
  · have h := (chain hp (j:=1) (by decide) (Or.inl htwo) hfirst (k-1)).1
    simpa only [show 1+(k-1)=k by omega,pow_one] using h

theorem growth (p : ℕ) (hp : p.Prime) (hd : a p ≠ a (p^2)) :
    ∀ k : ℕ, 0 < k → a (p^k) = p^(k-1)*a p := by
  intro k hk
  have eq (j : ℕ) : a (p^j) = order (p^j) := by
    let : NeZero (p^j) := ⟨(pow_pos hp.pos j).ne'⟩
    exact period_order _
  have first : a p = order p := by simpa only [pow_one] using eq 1
  rw [first, eq 2] at hd
  rw [eq k,first]
  exact order_growth p hp hd k hk

end OMA.PentanacciOrder

theorem OMA.solution : OMA.R_oeis_a106303_R1.H2 := OMA.PentanacciOrder.growth