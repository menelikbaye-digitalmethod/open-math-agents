import OMAStatements.S_oeis_a259782
import Mathlib

namespace OMA.R_oeis_a259782_R1
open OMA.S_oeis_a259782 (sequence)
open Matrix

/-- Packed width-nine frontier transfer over F₃. Each state occupies three bits. The empty-state coefficient counts bandwidth-nine derangements. The integer recurrence has nonzero constant term and hence propagates backwards. -/
def H1 : Prop :=
  let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n
  let span := fun (s : ℕ) => (1 <<< (3*s))-1
  let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))
  let full := span 262144
  let ones := copies 1 1 18
  let swaps := (List.range 17).reverse.map fun i =>
    let a := mask i; let b := mask (i+1)
    (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)
  let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)
  let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))
  let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)
  let advance := fun (w : ℕ) =>
    let u := swaps.foldl (fun z (a,b,c,s) =>
      (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w
    let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u
    moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))
                                q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v
  (∃ c : Fin 24566 → ℤ, c 0 ≠ 0 ∧ ∀ n : ℕ, (sequence (n+24566) : ℤ) =
      ∑ j : Fin 24566, c j * (sequence (n+j.val) : ℤ)) ∧
    ∀ i : ℕ, ((advance^[i] 1 % 8 : ℕ) : ZMod 3) = (sequence i : ZMod 3)

/-- The Hankel matrix of the empty-state coefficients has full rank modulo three. -/
def H2 : Prop :=
  let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n
  let span := fun (s : ℕ) => (1 <<< (3*s))-1
  let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))
  let full := span 262144
  let ones := copies 1 1 18
  let swaps := (List.range 17).reverse.map fun i =>
    let a := mask i; let b := mask (i+1)
    (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)
  let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)
  let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))
  let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)
  let advance := fun (w : ℕ) =>
    let u := swaps.foldl (fun z (a,b,c,s) =>
      (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w
    let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u
    moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))
                                q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v
  (Matrix.of fun i j : Fin 24566 => ((advance^[i.val+j.val] 1 % 8 : ℕ) : ZMod 3)).det ≠ 0

theorem global_of_eventual {K : Type*} [Field K] (a : Nat → K)
    {d : Nat} (hd : 0 < d) (c : Fin d → K) (hc : c ⟨0,hd⟩ ≠ 0)
    (hupper : ∀ n, a (n+d) = ∑ j : Fin d, c j * a (n+j.val))
    {r N : Nat} (b : Fin r → K)
    (hevent : ∀ n, N ≤ n → a (n+r) = ∑ j : Fin r, b j * a (n+j.val)) :
    ∀ n, a (n+r) = ∑ j : Fin r, b j * a (n+j.val) := by
  let w := fun n => a (n+r) - ∑ j : Fin r, b j * a (n+j.val)
  have hrec (n : Nat) : w (n+d) = ∑ i : Fin d, c i * w (n+i.val) := by
    change a (n+d+r) - ∑ j : Fin r, b j * a (n+d+j.val) =
      ∑ i : Fin d, c i * (a (n+i.val+r) - ∑ j : Fin r, b j * a (n+i.val+j.val))
    rw [show n+d+r = (n+r)+d by omega,hupper (n+r)]
    have heq (j : Fin r) :
        a (n+d+j.val) = ∑ i : Fin d, c i * a (n+j.val+i.val) := by
      rw [show n+d+j.val = (n+j.val)+d by omega,hupper (n+j.val)]
    simp only [heq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show n+r+i.val = n+i.val+r by omega]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show n+j.val+i.val = n+i.val+j.val by omega]
      ring
  have hzero (t : Nat) : ∀ n, N ≤ n+t → w n = 0 := by
    induction t with
    | zero =>
        intro n h
        exact sub_eq_zero.mpr (hevent n (by simpa using h))
    | succ t ih =>
        intro n hn
        have hout := ih (n+d) (by omega)
        apply (mul_eq_zero.mp ?_).resolve_left hc
        have hs : (∑ i : Fin d, c i * w (n+i.val)) = c ⟨0,hd⟩ * w n := by
          classical
          rw [Finset.sum_eq_single (⟨0,hd⟩ : Fin d)]
          · simp
          · intro i _ hi
            have hpos : 0 < i.val :=
              Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            rw [ih (n+i.val) (by omega),mul_zero]
          · simp
        rw [hrec,hs] at hout
        exact hout
  intro n
  exact sub_eq_zero.mp (hzero N n (by omega))

theorem order_ge_of_hankel {K : Type*} [Field K] (a : Nat → K) {d r : Nat}
    (hdet : (Matrix.of fun i j : Fin d => a (i.val+j.val)).det ≠ 0)
    (b : Fin r → K) (hrec : ∀ n, a (n+r) = ∑ j : Fin r, b j * a (n+j.val)) :
    d ≤ r := by
  classical
  by_contra h
  have hr : r < d := by omega
  let z : Fin d := ⟨r,hr⟩
  let castIndex (i : Fin r) : Fin d := ⟨i.val, i.isLt.trans hr⟩
  let v : Fin d → K :=
    (Pi.single z 1 : Fin d → K) - ∑ j : Fin r, (Pi.single (castIndex j) (b j) : Fin d → K)
  have hv : v z = 1 := by
    have hs : (∑ j : Fin r, (Pi.single (castIndex j) (b j) : Fin d → K) z) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply Pi.single_eq_of_ne
      intro he
      have hval := congrArg Fin.val he
      change r = j.val at hval
      have := j.isLt
      omega
    simp [v, Finset.sum_apply, hs]
  have hk : (Matrix.of fun i j : Fin d => a (i.val+j.val)) *ᵥ v = 0 := by
    dsimp only [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_single]
    funext i
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, Matrix.of_apply, z, castIndex,
      sub_eq_zero, Pi.smul_apply, op_smul_eq_mul, Matrix.col, Matrix.transpose_apply,
      mul_one, mul_comm] using hrec i.val
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hk
  rw [hz,Pi.zero_apply] at hv
  exact zero_ne_one hv

theorem det_hankel_rat_of_mod_three (a : Nat → Int) {d : Nat}
    (h : (Matrix.of (fun i j : Fin d => (a (i.val+j.val) : ZMod 3))).det ≠ 0) :
    (Matrix.of (fun i j : Fin d => (a (i.val+j.val) : ℚ))).det ≠ 0 := by
  intro hq
  have hz : (Matrix.of fun i j : Fin d => a (i.val+j.val)).det = 0 := by
    have hm := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun i j : Fin d => a (i.val+j.val))
    have he : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j : Fin d => a (i.val+j.val)) =
        Matrix.of (fun i j : Fin d => (a (i.val+j.val) : ℚ)) := rfl
    rw [he, hq] at hm
    change ((Matrix.of fun i j : Fin d => a (i.val+j.val)).det : ℚ) = 0 at hm
    exact_mod_cast hm
  apply h
  have hm := RingHom.map_det (Int.castRingHom (ZMod 3)) (Matrix.of fun i j : Fin d => a (i.val+j.val))
  have he : (Int.castRingHom (ZMod 3)).mapMatrix (Matrix.of fun i j : Fin d => a (i.val+j.val)) =
      Matrix.of (fun i j : Fin d => (a (i.val+j.val) : ZMod 3)) := rfl
  rw [he,hz,map_zero] at hm
  exact hm.symm


theorem assemble (a : ℕ → ZMod 3) (hu : (∃ c : Fin 24566 → ℤ, c 0 ≠ 0 ∧ ∀ n : ℕ, (sequence (n+24566) : ℤ) =
      ∑ j : Fin 24566, c j * (sequence (n+j.val) : ℤ)))
    (hm : ∀ i, a i = (sequence i : ZMod 3))
    (hrank : (Matrix.of fun i j : Fin 24566 => a (i.val+j.val)).det ≠ 0) :
    type_of% @OMA.S_oeis_a259782.main := by
  have hrat := det_hankel_rat_of_mod_three (fun i => (sequence i : ℤ))
    (d:=24566) (by simpa only [hm,Int.cast_natCast] using hrank)
  obtain ⟨c,hc,recInt⟩ := hu
  let coeff : Fin 24566 → ℚ := fun j => c j
  have hcq : coeff 0 ≠ 0 := by dsimp only [coeff]; exact_mod_cast hc
  have recQ (n : Nat) : (sequence (n+24566) : ℚ) = ∑ j, coeff j * (sequence (n+j.val) : ℚ) := by
    dsimp only [coeff]
    exact_mod_cast recInt n
  constructor
  · exact ⟨coeff, fun n _ => recQ n⟩
  · intro r N h
    obtain ⟨b,hb⟩ := h
    have hglobal := global_of_eventual (fun n => (sequence n : ℚ))
      (d:=24566) (by decide) coeff hcq recQ b hb
    exact order_ge_of_hankel (fun n => (sequence n : ℚ)) (d:=24566) (by simpa only [Int.cast_natCast] using hrat) b hglobal


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259782.main := by
  intro ⟨hu, hm⟩ hrank
  exact assemble _ hu hm hrank

end OMA.R_oeis_a259782_R1
