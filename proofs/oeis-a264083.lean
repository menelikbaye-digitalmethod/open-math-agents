import OMAStatements.S_oeis_a264083
import Mathlib

/-!
# OEIS A264083: for odd primes p, the number of orthogonal 3 x 3 matrices over Z/p^k is a(p)*p^(3k-3)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. It suffices that every orthogonal matrix modulo p^k has exactly p^3 orthogonal lifts modulo p^(k+1).
Take an integer representative A with A*A^T = I + p^k*C, C symmetric. The lifts are A + p^k*X with X
modulo p, and (A + p^k X)(A + p^k X)^T = I + p^k (C + X A^T + A X^T) modulo p^(k+1), since 2k >=
k+1. As A is invertible modulo p with inverse A^T, Y = X A^T is a bijective change of the nine
variables, and the condition is Y + Y^T = -C modulo p. Because 2 is invertible, the three diagonal
entries of Y are determined, and each of the three off-diagonal pairs has one equation Y_ij + Y_ji =
-C_ij with p solutions: p^3 lifts. Induction on k gives a(p^k) = a(p)*p^(3(k-1)).
-/

open OMA.S_oeis_a264083

namespace OMA.A264083Proof

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Orth (R : Type) [CommRing R] := {A : Mat R // A * A.transpose = 1}

section Lifting
variable {R S : Type} [CommRing R] [CommRing S]
variable (q : R →+* S)

lemma map_trans (A : Mat R) : q.mapMatrix A.transpose = (q.mapMatrix A).transpose := rfl

lemma map_orth {A : Mat R} (h : A * A.transpose = 1) :
    q.mapMatrix A * (q.mapMatrix A).transpose = 1 := by
  rw [← map_trans, ← map_mul, h, map_one]

lemma ker_matrix_mul
    (h : ∀ x y : R, q x = 0 → q y = 0 → x * y = 0)
    {A B : Mat R} (hA : q.mapMatrix A = 0) (hB : q.mapMatrix B = 0) :
    A * B = 0 := by
  ext i j
  change ∑ l, A i l * B l j = 0
  apply Finset.sum_eq_zero
  intro l _
  exact h _ _ (congr_fun (congr_fun hA i) l) (congr_fun (congr_fun hB l) j)

lemma orth_lift
    (hs : Function.Surjective q)
    (hz : ∀ x y : R, q x = 0 → q y = 0 → x * y = 0)
    (t : R) (ht : 2 * t = 1)
    (B : Mat S) (hB : B * B.transpose = 1) :
    ∃ A : Mat R, A * A.transpose = 1 ∧ q.mapMatrix A = B := by
  classical
  choose a ha using fun i j => hs (B i j)
  let A : Mat R := a
  have hA : q.mapMatrix A = B := by ext i j; exact ha i j
  let E : Mat R := A * A.transpose - 1
  have hE : q.mapMatrix E = 0 := by
    simp only [E, map_sub, map_mul, map_trans, hA, hB, map_one, sub_self]
  have hEE : E * E = 0 := ker_matrix_mul q hz hE hE
  have hEt : E.transpose = E := by
    simp [E, Matrix.transpose_sub, Matrix.transpose_mul]
  let C : Mat R := 1 - t • E
  have hCt : C.transpose = C := by simp [C, hEt, Matrix.transpose_sub]
  have hCE : C * (1 + E) * C = 1 := by
    simp only [C, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hEE, smul_zero, sub_zero,
      add_zero]
    have hh : t • E + t • E = E := by
      rw [← add_smul, ← two_mul, ht, one_smul]
    calc
      _ = 1 + (E - (t • E + t • E)) := by abel
      _ = 1 := by rw [hh, sub_self, add_zero]
  refine ⟨C * A, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hCt]
    calc
      C * A * (A.transpose * C) = C * (A * A.transpose) * C := by noncomm_ring
      _ = C * (1 + E) * C := by congr 2; dsimp [E]; abel
      _ = 1 := hCE
  · have hqC : q.mapMatrix C = 1 := by
      ext i j
      have he := congr_fun (congr_fun hE i) j
      change q (E i j) = 0 at he
      change q ((1 : Mat R) i j - t * E i j) = (1 : Mat S) i j
      simp only [map_sub, map_mul, he, mul_zero, sub_zero]
      exact congr_fun (congr_fun (map_one q.mapMatrix) i) j
    rw [map_mul, hqC, hA, one_mul]

end Lifting

section Counting
variable {R S : Type} [CommRing R] [CommRing S]
variable (q : R →+* S)

abbrev SkewKer := {D : Mat R // q.mapMatrix D = 0 ∧ D + D.transpose = 0}

def skew (x : Fin 3 → R) : Mat R :=
  !![0, x 0, x 1; -x 0, 0, x 2; -x 1, -x 2, 0]

lemma skew_trans (x : Fin 3 → R) : skew x + (skew x).transpose = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, Matrix.transpose_apply]

lemma skew_ker (x : Fin 3 → {r : R // q r = 0}) :
    q.mapMatrix (skew (fun i => (x i).1)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, RingHom.mapMatrix_apply,
    Matrix.map_apply, (x 0).2, (x 1).2, (x 2).2]

lemma skew_reconstruct (t : R) (ht : 2 * t = 1) (D : Mat R)
    (hD : D + D.transpose = 0) :
    skew ![D 0 1, D 0 2, D 1 2] = D := by
  have hd (i : Fin 3) : D i i = 0 := by
    have h := congr_fun (congr_fun hD i) i
    change D i i + D i i = 0 at h
    calc
      D i i = (2 * t) * D i i := by rw [ht, one_mul]
      _ = t * (D i i + D i i) := by ring
      _ = 0 := by rw [h, mul_zero]
  have ho (i j : Fin 3) : -D i j = D j i := by
    have h := congr_fun (congr_fun hD i) j
    change D i j + D j i = 0 at h
    exact neg_eq_iff_add_eq_zero.mpr h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, hd, ho]

lemma skew_card (t : R) (ht : 2 * t = 1) :
    Nat.card (SkewKer q) = Nat.card {r : R // q r = 0} ^ 3 := by
  let e : (Fin 3 → {r : R // q r = 0}) ≃ SkewKer q :=
    { toFun := fun x => ⟨skew (fun i => (x i).1), skew_ker q x,
        skew_trans _⟩
      invFun := fun D => ![
        ⟨D.1 0 1, congr_fun (congr_fun D.2.1 0) 1⟩,
        ⟨D.1 0 2, congr_fun (congr_fun D.2.1 0) 2⟩,
        ⟨D.1 1 2, congr_fun (congr_fun D.2.1 1) 2⟩]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := by
        intro D
        apply Subtype.ext
        exact skew_reconstruct t ht D.1 D.2.2 }
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_fin]

lemma orth_mul {A B : Mat R} (hA : A * A.transpose = 1)
    (hB : B * B.transpose = 1) :
    (A * B) * (A * B).transpose = 1 := by
  rw [Matrix.transpose_mul]
  calc
    A * B * (B.transpose * A.transpose) = A * (B * B.transpose) * A.transpose := by
      noncomm_ring
    _ = 1 := by rw [hB, mul_one, hA]

lemma orth_transpose {A : Mat R} (hA : A * A.transpose = 1) :
    A.transpose * A = 1 := mul_eq_one_comm.mp hA

lemma ker_orth_iff
    (hz : ∀ x y : R, q x = 0 → q y = 0 → x * y = 0)
    {D : Mat R} (hD : q.mapMatrix D = 0) :
    (1 + D) * (1 + D).transpose = 1 ↔ D + D.transpose = 0 := by
  have hDt : q.mapMatrix D.transpose = 0 := by rw [map_trans, hD]; rfl
  have hDD := ker_matrix_mul q hz hD hDt
  have he : (1 + D) * (1 + D).transpose = 1 + (D + D.transpose) := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add,
      one_mul, mul_one, hDD, add_zero]
    abel
  rw [he]
  exact add_eq_left

def orthMap (A : Orth R) : Orth S := ⟨q.mapMatrix A.1, map_orth q A.2⟩

lemma fiber_card
    (hz : ∀ x y : R, q x = 0 → q y = 0 → x * y = 0)
    (B : Orth S) (C : Mat R) (hC : C * C.transpose = 1)
    (hqC : q.mapMatrix C = B.1) :
    Nat.card {A : Orth R // orthMap q A = B} = Nat.card (SkewKer q) := by
  let f : SkewKer q → {A : Orth R // orthMap q A = B} := fun D =>
    ⟨⟨(1 + D.1) * C, orth_mul ((ker_orth_iff q hz D.2.1).mpr D.2.2) hC⟩,
      by apply Subtype.ext
         change q.mapMatrix ((1 + D.1) * C) = B.1
         rw [map_mul, map_add, map_one, D.2.1, add_zero, hqC, one_mul]⟩
  have back (A : {A : Orth R // orthMap q A = B}) :
      q.mapMatrix (A.1.1 * C.transpose - 1) = 0 ∧
        (A.1.1 * C.transpose - 1) + (A.1.1 * C.transpose - 1).transpose = 0 := by
    have hqA : q.mapMatrix A.1.1 = B.1 := congrArg Subtype.val A.2
    have hD : q.mapMatrix (A.1.1 * C.transpose - 1) = 0 := by
      rw [map_sub, map_mul, map_trans, hqA, hqC, B.2, map_one, sub_self]
    refine ⟨hD, (ker_orth_iff q hz hD).mp ?_⟩
    have he : 1 + (A.1.1 * C.transpose - 1) = A.1.1 * C.transpose := by abel
    rw [he]
    apply orth_mul A.1.2
    simpa only [Matrix.transpose_transpose] using orth_transpose hC
  let g : {A : Orth R // orthMap q A = B} → SkewKer q :=
    fun A => ⟨A.1.1 * C.transpose - 1, back A⟩
  have hgf (D : SkewKer q) : g (f D) = D := by
    apply Subtype.ext
    change (1 + D.1) * C * C.transpose - 1 = D.1
    rw [mul_assoc, hC, mul_one]
    abel
  have hfg (A : {A : Orth R // orthMap q A = B}) : f (g A) = A := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 + (A.1.1 * C.transpose - 1)) * C = A.1.1
    have he : 1 + (A.1.1 * C.transpose - 1) = A.1.1 * C.transpose := by abel
    rw [he, mul_assoc, orth_transpose hC, mul_one]
  exact Nat.card_congr { toFun := g, invFun := f, left_inv := hfg, right_inv := hgf }

lemma orth_card_step [Finite R] [Finite S]
    (hs : Function.Surjective q)
    (hz : ∀ x y : R, q x = 0 → q y = 0 → x * y = 0)
    (t : R) (ht : 2 * t = 1) :
    Nat.card (Orth R) = Nat.card (Orth S) * Nat.card {r : R // q r = 0} ^ 3 := by
  classical
  let : Fintype (Orth S) := Fintype.ofFinite _
  have hc (B : Orth S) :
      Nat.card {A : Orth R // orthMap q A = B} = Nat.card {r : R // q r = 0} ^ 3 := by
    obtain ⟨C, hC, hqC⟩ := orth_lift q hs hz t ht B.1 B.2
    rw [fiber_card q hz B C hC hqC, skew_card q t ht]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (orthMap q)), Nat.card_sigma]
  simp_rw [hc]
  simp [Nat.card_eq_fintype_card]

lemma ring_kernel_card (hs : Function.Surjective q) :
    Nat.card {r : R // q r = 0} * Nat.card S = Nat.card R := by
  have hi : q.toAddMonoidHom.ker.index = Nat.card S :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q.toAddMonoidHom hs).toEquiv
  have hc := q.toAddMonoidHom.ker.card_mul_index
  rw [hi] at hc
  exact hc

end Counting

def reduction (p k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) _

lemma reduction_square (p k : ℕ) (hp : p ≠ 0) (hk : 1 ≤ k)
    (x y : ZMod (p ^ (k + 1)))
    (hx : reduction p k x = 0) (hy : reduction p k y = 0) : x * y = 0 := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast] at hx
  rw [← ZMod.natCast_zmod_val y, map_natCast] at hy
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx
  obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hy
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  rw [hu, hv]
  have hd : p ^ (k + 1) ∣ p ^ (k + k) := pow_dvd_pow p (by omega)
  obtain ⟨w, hw⟩ := hd
  refine ⟨w * (u * v), ?_⟩
  calc
    p ^ k * u * (p ^ k * v) = p ^ (k + k) * (u * v) := by rw [pow_add]; ring
    _ = p ^ (k + 1) * (w * (u * v)) := by rw [hw]; ring

lemma reduction_kernel_card (p k : ℕ) (hp : p ≠ 0) :
    Nat.card {r : ZMod (p ^ (k + 1)) // reduction p k r = 0} = p := by
  have h := ring_kernel_card (reduction p k) (ZMod.ringHom_surjective _)
  simp only [Nat.card_zmod, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hp) k)
    (h.trans (Nat.mul_comm _ _))

lemma step (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) :
    a (p ^ (k + 1)) = a (p ^ k) * p ^ 3 := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu : IsUnit (2 : ZMod (p ^ (k + 1))) := by
    apply (ZMod.isUnit_iff_coprime 2 _).mpr
    exact (hp.odd_of_ne_two hodd).coprime_two_left.pow_right _
  change Nat.card (Orth (ZMod (p ^ (k + 1)))) = Nat.card (Orth (ZMod (p ^ k))) * p ^ 3
  rw [orth_card_step (reduction p k) (ZMod.ringHom_surjective _)
    (reduction_square p k hp.ne_zero hk) (2 : ZMod (p ^ (k + 1)))⁻¹
    (ZMod.mul_inv_of_unit _ hu), reduction_kernel_card p k hp.ne_zero]

end OMA.A264083Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264083.main := by
  intro p hp hodd k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk
    by_cases h : k = 0
    · subst k
      simp
    · have hk' : 1 ≤ k := by omega
      rw [OMA.A264083Proof.step p hp hodd k hk', ih hk']
      have he : 3 * (k + 1) - 3 = (3 * k - 3) + 3 := by omega
      rw [he, pow_add, mul_assoc]
