import OMAStatements.S_oeis_a228005

/-!
The determinant evaluation follows the binomial and Vandermonde factorization of
Grinberg, Sun and Zhao, arXiv:2007.06453, Theorem 1.3. The full-size determinant
uses the binomial factorization of Sun, arXiv:1308.2900, Lemma 2.1.
-/

namespace Proof_S_oeis_a228005

open Finset Matrix
open scoped BigOperators Nat
open OMA.S_oeis_a228005 (detS detD a)

private lemma binomial {R : Type*} [CommSemiring R] (n : ℕ) (u v : R) :
    (u + v) ^ n = ∑ k : Fin (n + 1), u ^ (k : ℕ) * v ^ (n - k) * (n.choose k : R) := by
  exact (add_pow u v n).trans
    (Fin.sum_univ_eq_sum_range (fun k => u ^ k * v ^ (n - k) * (n.choose k : R)) _).symm

private lemma binomial_last {R : Type*} [CommSemiring R] (n : ℕ) (u v : R) :
    (u + v) ^ n =
      (∑ k : Fin n, u ^ (k : ℕ) * v ^ (n - k) * (n.choose k : R)) + u ^ n := by
  rw [binomial, Fin.sum_univ_castSucc]
  simp

private lemma translated_det {R : Type*} [CommRing R] (n : ℕ)
    (x y : Fin (n + 1) → R) (c : R) :
    (Matrix.of fun i j => (x i + (y j + c)) ^ n).det =
      (Matrix.of fun i j => (x i + y j) ^ n).det := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R := .of fun i k => x i ^ (n - k)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := diagonal fun k => (n.choose k : R)
  have factor (z : Fin (n + 1) → R) :
      (Matrix.of fun i j => (x i + z j) ^ n) = (U * B) * (vandermonde z)ᵀ := by
    ext i j
    rw [Matrix.of_apply, add_comm, binomial, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [show B = diagonal (fun k : Fin (n + 1) => (n.choose k : R)) from rfl,
      Matrix.mul_diagonal]
    simp only [U, Matrix.of_apply, Matrix.transpose_apply, vandermonde_apply]
    ac_rfl
  rw [factor (fun j => y j + c), factor y]
  simp only [det_mul, det_transpose, det_vandermonde_add]

private lemma folded_det {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (x : Fin n → K) (hx : ∀ i, x i ^ n = 1) (c d : K) :
    (Matrix.of fun i j => (x i + (d * x j + c)) ^ n).det =
      (vandermonde fun i => (x i)⁻¹).det *
        ((1 - (-c) ^ n + d ^ n) * ∏ k : Fin n, (n.choose k : K)) *
          (vandermonde fun j => d * x j + c).det := by
  let : NeZero n := ⟨hn.ne'⟩
  let y : Fin n → K := fun j => d * x j + c
  let V := vandermonde fun i => (x i)⁻¹
  let W := (vandermonde y)ᵀ
  let B : Matrix (Fin n) (Fin n) K :=
    .of fun k j => (n.choose k : K) * y j ^ (k : ℕ) + if k = 0 then y j ^ n else 0
  have h0 : ((0 : Fin n) : ℕ) = 0 := Fin.val_zero _
  have hx0 (i : Fin n) : x i ≠ 0 := by
    intro h
    simpa [h, hn.ne'] using hx i
  have hA : (Matrix.of fun i j => (x i + y j) ^ n) = V * B := by
    ext i j
    have hmul : x i * (y j * (x i)⁻¹ + 1) = x i + y j := by
      rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (hx0 i), mul_one, add_comm]
    rw [Matrix.of_apply, ← hmul, mul_pow, hx, one_mul, binomial_last, mul_pow,
      inv_pow, hx, inv_one, mul_one, Matrix.mul_apply]
    simp only [V, B, Matrix.of_apply, vandermonde_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, one_pow, mul_one]
      ring
    · rw [Finset.sum_eq_single (0 : Fin n)]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
  let C : Matrix (Fin n) (Fin n) K := .of fun k l =>
    if k = 0 then (if l = 0 then 1 + d ^ n else 0) - (-c) ^ (n - l) * (n.choose l : K)
    else if k = l then (n.choose k : K) else 0
  have hB : B = C * W := by
    ext k j
    simp only [B, Matrix.of_apply, Matrix.mul_apply, C, W, Matrix.transpose_apply,
      vandermonde_apply]
    by_cases hk : k = 0
    · subst k
      simp only [if_true, h0, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      have hs :
          (∑ l : Fin n, if l = 0 then (1 + d ^ n) * y j ^ (l : ℕ) else 0) = 1 + d ^ n := by
        simp
      have hy : y j + -c = d * x j := by simp [y]
      have hpow := binomial_last n (y j) (-c)
      rw [hy, mul_pow, hx, mul_one] at hpow
      rw [hs, show (∑ l : Fin n, (-c) ^ (n - l) * (n.choose l : K) * y j ^ (l : ℕ)) =
          ∑ l : Fin n, y j ^ (l : ℕ) * (-c) ^ (n - l) * (n.choose l : K) by
        apply Finset.sum_congr rfl
        intro l _
        ac_rfl]
      linear_combination -hpow
    · simp only [if_neg hk, add_zero, ite_mul, zero_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
  have hC : C.det = (1 - (-c) ^ n + d ^ n) * ∏ k : Fin n, (n.choose k : K) := by
    rw [det_of_isUpperTriangular (M := C)]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n)),
        ← Finset.mul_prod_erase Finset.univ (fun k : Fin n => (n.choose k : K))
          (Finset.mem_univ (0 : Fin n))]
      simp only [C, Matrix.of_apply, if_true, h0, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, one_mul, add_sub_right_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    · intro i j hji
      have hi : i ≠ 0 := by
        intro h
        subst i
        exact (not_lt_of_ge (Fin.zero_le j)) hji
      have hij : i ≠ j := ne_of_gt hji
      simp [C, hi, hij]
  change (Matrix.of fun i j => (x i + y j) ^ n).det = _
  rw [hA, hB, det_mul, det_mul, hC, ← mul_assoc, det_transpose]

private lemma prime_split (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    p = 2 * ((p - 1) / 2) + 1 := by
  have ho := (Fact.out (p := p.Prime)).odd_of_ne_two hp
  obtain ⟨k, hk⟩ := ho
  omega

private lemma cast_detS (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (c d : ℤ) :
    (detS p c d : ZMod p) =
      (Matrix.of fun i j : Fin ((p - 1) / 2) =>
        (((i.val : ZMod p) + 1) ^ 2 + ((d : ZMod p) * ((j.val : ZMod p) + 1) ^ 2 + c)) ^
          ((p - 1) / 2)).det := by
  unfold detS
  rw [Int.cast_det]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, legendreSym.eq_pow, Matrix.of_apply]
  have h := prime_split p hp
  have hn : p / 2 = (p - 1) / 2 := by omega
  rw [hn]
  push_cast
  rw [add_assoc]

private lemma cast_detD (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (c d : ℤ) :
    (detD p k c d : ZMod p) =
      (Matrix.of fun i j : Fin ((p + 1) / 2) =>
        ((i.val : ZMod p) ^ k + ((d : ZMod p) * (j.val : ZMod p) ^ k + c)) ^
          ((p - 1) / 2)).det := by
  unfold detD
  rw [Int.cast_det]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, legendreSym.eq_pow, Matrix.of_apply]
  have h := prime_split p hp
  have hn : p / 2 = (p - 1) / 2 := by omega
  rw [hn]
  push_cast
  rw [add_assoc]

private lemma detD_modEq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (c d : ℤ) :
    detD p k c d ≡ detD p k 0 d [ZMOD p] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [cast_detD p hp, cast_detD p hp]
  have h := prime_split p hp
  have hsize : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
  rw [hsize]
  simp only [Int.cast_zero, add_zero]
  exact translated_det _ _ _ _

private def pairCount (n : ℕ) : ℕ := ∑ i : Fin n, (i : ℕ)

private lemma pairCount_succ (n : ℕ) : pairCount (n + 1) = pairCount n + n := by
  simp [pairCount, Fin.sum_univ_castSucc]

private lemma cast_nat_inj {p u v : ℕ} (hu : u < p) (hv : v < p)
    (h : (u : ZMod p) = v) : u = v := by
  simpa only [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv]
    using congrArg ZMod.val h

private lemma cast_nat_ne_zero {p u : ℕ} (hpos : 0 < u) (hlt : u < p) :
    (u : ZMod p) ≠ 0 := by
  intro h
  exact hpos.ne' (cast_nat_inj hlt (hpos.trans hlt) (by simpa using h))

private def squareNodes (p : ℕ) (i : Fin ((p - 1) / 2)) : ZMod p :=
  ((i.val : ZMod p) + 1) ^ 2

private lemma squareNodes_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (i : Fin ((p - 1) / 2)) : squareNodes p i ^ ((p - 1) / 2) = 1 := by
  have hi := i.isLt
  have h := prime_split p hp
  have hz := cast_nat_ne_zero (p := p) (u := i.val + 1) (by omega) (by omega)
  unfold squareNodes
  have he : ((i.val + 1 : ℕ) : ZMod p) = (i.val : ZMod p) + 1 := by push_cast; rfl
  rw [← he, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hz

private lemma squareNodes_inj (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Function.Injective (squareNodes p) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have h := prime_split p hp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with he | he
  · have he' : ((i.val + 1 : ℕ) : ZMod p) = (j.val + 1 : ℕ) := by simpa using he
    have hh := cast_nat_inj (by omega) (by omega) he'
    exact Fin.ext (by omega)
  · have hz := cast_nat_ne_zero (p := p) (u := (i.val + 1) + (j.val + 1))
      (by omega) (by omega)
    apply False.elim
    apply hz
    push_cast
    rw [he, neg_add_cancel]

private lemma vandermonde_pair_pow (p n : ℕ) [Fact p.Prime] (hp : p = 2 * n + 1)
    (x : Fin n → ZMod p) (hx : ∀ i, x i ^ n = 1) (hinj : Function.Injective x)
    (hn : 0 < n) (c d : ZMod p) :
    ((vandermonde fun i => (x i)⁻¹).det * (vandermonde fun j => d * x j + c).det) ^ n =
      ((-d) ^ n) ^ pairCount n := by
  have hx0 (i : Fin n) : x i ≠ 0 := by
    intro h
    simpa [h, hn.ne'] using hx i
  have hpair (i j : Fin n) (hij : i ≠ j) :
      (((x j)⁻¹ - (x i)⁻¹) * ((d * x j + c) - (d * x i + c))) ^ n = (-d) ^ n := by
    have he : ((x j)⁻¹ - (x i)⁻¹) * ((d * x j + c) - (d * x i + c)) =
        (-d) * (x j - x i) ^ 2 / (x i * x j) := by
      field_simp [hx0 i, hx0 j]
      ring
    have hz : x j - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hinj.ne hij))
    rw [he, div_pow, mul_pow, mul_pow, hx, hx, mul_one, div_one, ← pow_mul,
      show 2 * n = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hz, mul_one]
  simp only [det_vandermonde]
  simp_rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  calc
    _ = ∏ i : Fin n, ∏ j ∈ Ioi i, (-d) ^ n := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j hj
      exact hpair i j (ne_of_lt (Finset.mem_Ioi.mp hj))
    _ = _ := by
      simp_rw [Finset.prod_const, Fin.card_Ioi]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      calc
        _ = ∑ i : Fin n, (i.rev : ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Fin.val_rev]
          omega
        _ = pairCount n := Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i : ℕ))

private lemma cast_factorial_ne_zero (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m < p) :
    (m.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out (p := p.Prime)).dvd_factorial]
  exact not_le_of_gt hm

private lemma half_factorial_sq (p n : ℕ) [Fact p.Prime] (hp : p = 2 * n + 1)
    (he : Even n) : (n.factorial : ZMod p) ^ 2 = -1 := by
  have hw := ZMod.wilsons_lemma p
  have hf (m : ℕ) : (m.factorial : ZMod p) = ∏ i ∈ range m, ((i + 1 : ℕ) : ZMod p) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  rw [show p - 1 = n + n by omega, hf, Finset.prod_range_add, ← hf] at hw
  have hupper :
      (∏ i ∈ range n, ((n + i + 1 : ℕ) : ZMod p)) = (-1) ^ n * (n.factorial : ZMod p) := by
    calc
      _ = ∏ i ∈ range n, ((n + (n - 1 - i) + 1 : ℕ) : ZMod p) :=
        (Finset.prod_range_reflect (fun i => ((n + i + 1 : ℕ) : ZMod p)) n).symm
      _ = ∏ i ∈ range n, (-1 : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hsum : (n + (n - 1 - i) + 1) + (i + 1) = p := by omega
        have hc := congrArg (fun u : ℕ => (u : ZMod p)) hsum
        rw [Nat.cast_add, ZMod.natCast_self] at hc
        linear_combination hc
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← hf]
  rw [hupper, he.neg_one_pow, one_mul] at hw
  simpa only [pow_two] using hw

private lemma binom_product_pow (p n : ℕ) [Fact p.Prime] (hp : p = 2 * n + 1) (hn : 0 < n) :
    (∏ k : Fin n, (n.choose k : ZMod p)) ^ n = if Even n then (2 : ZMod p) ^ n else 1 := by
  let P : ZMod p := ∏ k : Fin (n + 1), (k.val.factorial : ZMod p)
  let f : ZMod p := n.factorial
  have hf : f ≠ 0 := cast_factorial_ne_zero p (by omega)
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact cast_factorial_ne_zero p (by have := k.isLt; omega)
  have hpow (z : ZMod p) (hz : z ≠ 0) : z ^ n * z ^ n = 1 := by
    rw [← pow_add, show n + n = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hz
  have hflip : (∏ k : Fin (n + 1), ((n - k.val).factorial : ZMod p)) = P := by
    exact (Fin.prod_univ_eq_prod_range (fun k => ((n - k).factorial : ZMod p)) _).trans
      ((Finset.prod_flip (fun k => (k.factorial : ZMod p))).trans
        (Fin.prod_univ_eq_prod_range (fun k => (k.factorial : ZMod p)) _).symm)
  have hchoose :
      (∏ k : Fin (n + 1), (n.choose k : ZMod p)) = ∏ k : Fin n, (n.choose k : ZMod p) := by
    rw [Fin.prod_univ_castSucc]
    simp
  have hprod : (∏ k : Fin n, (n.choose k : ZMod p)) * (P * P) = f ^ (n + 1) := by
    calc
      _ = (∏ k : Fin (n + 1), (n.choose k : ZMod p)) *
          ((∏ k : Fin (n + 1), (k.val.factorial : ZMod p)) *
           ∏ k : Fin (n + 1), ((n - k.val).factorial : ZMod p)) := by rw [hchoose, hflip]
      _ = ∏ k : Fin (n + 1), f := by
        simp only [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro k _
        have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
        simpa only [Nat.cast_mul, mul_assoc] using
          congrArg (fun m : ℕ => (m : ZMod p)) (Nat.choose_mul_factorial_mul_factorial hk)
      _ = _ := by simp
  have hB := congrArg (fun z : ZMod p => z ^ n) hprod
  simp only [mul_pow, hpow P hP, mul_one] at hB
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hB
  rw [hB]
  split
  · rename_i he
    have he' : ∃ k : ℕ, n = 2 * k := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k, by omega⟩
    obtain ⟨k, hk⟩ := he'
    have hB' : (f ^ n) ^ (n + 1) = f ^ n := by
      rw [pow_succ, congrArg (fun m : ℕ => (f ^ n) ^ m) hk,
        pow_mul, pow_two, hpow f hf, one_pow, one_mul]
    rw [hB']
    have hs : f ^ 2 = -1 := half_factorial_sq p n hp he
    have hone : (1 + f) ^ 2 = 2 * f := by linear_combination hs
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using (cast_nat_ne_zero (p := p) (u := 2) (by decide) (by omega))
    have hnf : 1 + f ≠ 0 := by
      intro hz
      have hh : (0 : ZMod p) = 2 * f := by simpa [hz] using hone
      exact (mul_ne_zero h2 hf) hh.symm
    have hF := congrArg (fun z : ZMod p => z ^ n) hone
    rw [← pow_mul, show 2 * n = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hnf, mul_pow] at hF
    calc
      f ^ n = (2 ^ n * f ^ n) * f ^ n := by rw [← hF, one_mul]
      _ = 2 ^ n := by rw [mul_assoc, hpow f hf, mul_one]
  · rename_i he
    have ho : ∃ k : ℕ, n + 1 = 2 * k := ⟨(n + 1) / 2, by
      have h : n % 2 ≠ 0 := by simpa [Nat.even_iff] using he
      omega⟩
    obtain ⟨k, hk⟩ := ho
    rw [hk, pow_mul, pow_two, hpow f hf, one_pow]

private lemma neg_one_pow_mod {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ n = (-1 : R) ^ (n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  simp

private lemma pairCount_parity (n : ℕ) : pairCount n % 2 = n / 2 % 2 := by
  induction n with
  | zero => simp [pairCount]
  | succ n ih =>
    rw [pairCount_succ, Nat.add_mod, ih]
    omega

private lemma two_pow_sign (p n : ℕ) [Fact p.Prime] (hp : p = 2 * n + 1) (hne : p ≠ 2) :
    (2 : ZMod p) ^ n = (-1) ^ (pairCount n + n) := by
  have h : p / 2 = n := by omega
  have ht := legendreSym.eq_pow p 2
  rw [h, Int.cast_ofNat] at ht
  rw [← ht, legendreSym.at_two hne]
  have hpar : (pairCount n + n) % 2 = (n / 2 + n) % 2 := by
    rw [Nat.add_mod (pairCount n), pairCount_parity, ← Nat.add_mod]
  have hp2 : p % 2 = 1 := by omega
  have hp8 : p % 8 = 2 * (n % 4) + 1 := by omega
  have hn4 : (n / 2 + n) % 2 = (n % 4 / 2 + n % 4) % 2 := by omega
  rw [ZMod.χ₈_nat_eq_if_mod_eight, neg_one_pow_mod, hpar, hn4, hp2, hp8]
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> simp [hr]

private lemma detS_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (c d : ℤ) :
    (detS p c d : ZMod p) ^ ((p - 1) / 2) =
      (-(legendreSym p d : ZMod p)) ^ pairCount ((p - 1) / 2) *
        (1 - (-1) ^ ((p - 1) / 2) * (legendreSym p c : ZMod p) +
          (legendreSym p d : ZMod p)) ^ ((p - 1) / 2) := by
  let n := (p - 1) / 2
  have h : p = 2 * n + 1 := prime_split p hp
  have hpn := (Fact.out (p := p.Prime)).two_le
  have hn : 0 < n := by omega
  have hhalf : p / 2 = n := by omega
  rw [cast_detS p hp]
  change (Matrix.of fun i j => (squareNodes p i + ((d : ZMod p) * squareNodes p j + c)) ^ n).det
    ^ n = _
  rw [folded_det hn (squareNodes p) (squareNodes_pow p hp)]
  have hr (u v w z : ZMod p) : u * (v * w) * z = (u * z) * w * v := by ring
  rw [hr, mul_pow, mul_pow,
    vandermonde_pair_pow p n h (squareNodes p) (squareNodes_pow p hp) (squareNodes_inj p hp) hn,
    binom_product_pow p n h hn]
  simp only [legendreSym.eq_pow, hhalf]
  rw [neg_pow (d : ZMod p) n, neg_pow (c : ZMod p) n]
  have hs :
      (((-1 : ZMod p) ^ n * (d : ZMod p) ^ n) ^ pairCount n) *
          (if Even n then (2 : ZMod p) ^ n else 1) = (-(d : ZMod p) ^ n) ^ pairCount n := by
    rcases Nat.even_or_odd n with he | ho
    · rw [if_pos he, he.neg_one_pow, one_mul, two_pow_sign p n h hp, pow_add,
        he.neg_one_pow, mul_one, neg_pow ((d : ZMod p) ^ n)]
      exact mul_comm _ _
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho), mul_one, ho.neg_one_pow, neg_one_mul]
  rw [hs]

private lemma eq_of_cast_legendre (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {u v : ℤ}
    (h : (legendreSym p u : ZMod p) = (legendreSym p v : ZMod p)) :
    legendreSym p u = legendreSym p v := by
  have hp2 := (Fact.out (p := p.Prime)).two_le
  have htwo : (2 : ZMod p) ≠ 0 := by
    simpa using (cast_nat_ne_zero (p := p) (u := 2) (by decide) (by omega))
  have hvals (z : ℤ) : legendreSym p z = 0 ∨ legendreSym p z = 1 ∨ legendreSym p z = -1 := by
    by_cases hz : (z : ZMod p) = 0
    · exact Or.inl ((legendreSym.eq_zero_iff p z).mpr hz)
    · exact Or.inr (legendreSym.eq_one_or_neg_one p hz)
  rcases hvals u with hu | hu | hu <;> rcases hvals v with hv | hv | hv <;>
    rw [hu, hv] at h ⊢ <;> try rfl
  all_goals
    push_cast at h
    exfalso
    first
    | exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination h)
    | exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination -h)
    | exact htwo (by linear_combination h)
    | exact htwo (by linear_combination -h)

private lemma legendre_of_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {u v : ℤ}
    (h : (u : ZMod p) ^ ((p - 1) / 2) = (v : ZMod p) ^ ((p - 1) / 2)) :
    legendreSym p u = legendreSym p v := by
  have hsplit := prime_split p hp
  have hn : p / 2 = (p - 1) / 2 := by omega
  apply eq_of_cast_legendre p hp
  simpa only [legendreSym.eq_pow, hn] using h

private lemma detS_nonsquare (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (c d : ℤ)
    (hd : legendreSym p d = -1) :
    legendreSym p (detS p c d) = legendreSym p (legendreSym p c) := by
  apply legendre_of_pow p hp
  rw [detS_pow p hp, hd]
  push_cast
  simp only [neg_neg, one_pow, one_mul]
  let n := (p - 1) / 2
  have hsign : (-((-1 : ZMod p) ^ n)) ^ n = 1 := by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, he.neg_one_pow]
    · rw [ho.neg_one_pow, neg_neg, one_pow]
  have heq (z : ZMod p) : 1 - (-1) ^ n * z + -1 = (-((-1) ^ n)) * z := by ring
  change (1 - (-1 : ZMod p) ^ n * (legendreSym p c : ZMod p) + -1) ^ n = _
  rw [heq, mul_pow, hsign, one_mul]

private lemma detS_square (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (c d : ℤ)
    (hd : legendreSym p d = 1) :
    legendreSym p (detS p c d) = legendreSym p (-2 * (2 - legendreSym p (-c))) := by
  let n := (p - 1) / 2
  have hsplit : p = 2 * n + 1 := prime_split p hp
  have hn : p / 2 = n := by omega
  have hsign : (-2 : ZMod p) ^ n = (-1) ^ pairCount n := by
    have hsq : (-1 : ZMod p) ^ n * (-1) ^ n = 1 := by
      rw [← pow_add, show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow]
    rw [neg_pow, two_pow_sign p n hsplit hp, pow_add]
    calc
      _ = ((-1 : ZMod p) ^ n * (-1) ^ n) * (-1) ^ pairCount n := by ac_rfl
      _ = _ := by rw [hsq, one_mul]
  have hc : (legendreSym p (-c) : ZMod p) = (-1) ^ n * (legendreSym p c : ZMod p) := by
    simp only [legendreSym.eq_pow, hn, Int.cast_neg, neg_pow (c : ZMod p) n]
  apply legendre_of_pow p hp
  rw [detS_pow p hp, hd]
  push_cast
  change (-1 : ZMod p) ^ pairCount n *
    (1 - (-1) ^ n * (legendreSym p c : ZMod p) + 1) ^ n =
      (-2 * (2 - (legendreSym p (-c) : ZMod p))) ^ n
  rw [← hc, mul_pow, hsign]
  congr 2
  ring

private lemma detS_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (a p) = legendreSym p (2 * (-1) ^ ((p - 1) / 2) - 4) := by
  unfold a
  rw [detS_square p hp 1 1 (legendreSym.at_one p)]
  apply congrArg (quadraticChar (ZMod p))
  have h := prime_split p hp
  have hn : p / 2 = (p - 1) / 2 := by omega
  push_cast
  rw [legendreSym.eq_pow, hn]
  push_cast
  ring

end Proof_S_oeis_a228005

theorem OMA.solution : type_of% @OMA.S_oeis_a228005.main := by
  intro p inst hp
  refine ⟨Proof_S_oeis_a228005.detS_one p hp, ?_, ?_⟩
  · intro c d _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hc hd
      rw [Proof_S_oeis_a228005.detS_nonsquare p hp c d hd, hc, legendreSym.at_one]
    · intro hc hd
      rw [Proof_S_oeis_a228005.detS_nonsquare p hp c d hd, hc]
    · intro hc hd
      rw [Proof_S_oeis_a228005.detS_square p hp c d hd, hc]
      norm_num
    · intro hc hd
      rw [Proof_S_oeis_a228005.detS_square p hp c d hd, hc]
      norm_num
  · intro k _ d _ c
    exact Proof_S_oeis_a228005.detD_modEq p hp k c d
