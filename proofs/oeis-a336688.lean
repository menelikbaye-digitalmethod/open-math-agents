import OMAStatements.S_oeis_a336688
import Mathlib

/-!
# OEIS A336688: for primes q < p dividing the Wendt determinant W(p), the full power of q in W(p) is 1 modulo p

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let C be the circulant matrix, D = |det C|, e the exponent of q in D. (1) p divides binomial(p, j)
for 0 < j < p, so C is the identity modulo p, det C = 1 mod p, D is not 0 and e >= 1. (2) q does not
divide 2^p - 1: otherwise the order of 2 modulo q divides p and q - 1 < p, so it is 1. (3) Let K be
the kernel of C on (Z/q^m)^p with m > e; it has exactly q^e elements (diagonalize C by integer row
and column operations, or compare with the cokernel of C on Z^p, which has D elements). (4) The
cyclic shift P commutes with C (C is a polynomial in P) and so permutes K, with P^p = 1. A fixed
point is a constant vector c, and C c = (2^p - 1) c, so c = 0 by (2). (5) The orbits of P on K have
size 1 or p and only 0 is fixed, so q^e = |K| = 1 mod p; q^e >= 2 gives k >= 1.
-/

open OMA.S_oeis_a336688

namespace OMA.A336688Proof

lemma matrix_mod_prime (p : ℕ) (hp : p.Prime) :
    (wendtMatrix p).map (Int.castRingHom (ZMod p)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp [wendtMatrix]
  · have hidx : (j.val + p - i.val) % p ≠ 0 := by
      have hi := i.isLt
      have hj := j.isLt
      have hn := hp.pos
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      intro hz
      by_cases hle : i.val ≤ j.val
      · rw [show j.val + p - i.val = j.val - i.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hz
        omega
    have hd := hp.dvd_choose_self hidx
      (Nat.mod_lt _ hp.pos)
    simpa [wendtMatrix, Matrix.one_apply, hij] using
      (ZMod.natCast_eq_zero_iff _ p).mpr hd

lemma det_ne_zero (p : ℕ) (hp : p.Prime) : (wendtMatrix p).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hm := congrArg Matrix.det (matrix_mod_prime p hp)
  change ((Int.castRingHom (ZMod p)).mapMatrix (wendtMatrix p)).det = _ at hm
  rw [← RingHom.map_det, h] at hm
  simp at hm

lemma abs_ne_zero (p : ℕ) (hp : p.Prime) : wendtAbs p ≠ 0 := by
  simpa [wendtAbs] using det_ne_zero p hp

lemma small_prime_not_dvd (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    ¬ q ∣ 2 ^ p - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  intro hd
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    have hle : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub hle, Nat.cast_pow] at h
    norm_num at h ⊢
    exact sub_eq_zero.mp h
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    simp [h, hp.ne_zero] at hpow
  have hd1 := orderOf_dvd_of_pow_eq_one hpow
  have hd2 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
  have ho : orderOf (2 : ZMod q) = 1 := by
    rcases (Nat.dvd_prime hp).mp hd1 with h | h
    · exact h
    · rw [h] at hd2
      have hq2 := hq.two_le
      have := Nat.le_of_dvd (by omega : 0 < q - 1) hd2
      omega
  have heq := orderOf_eq_one_iff.mp ho
  have hone : (1 : ZMod q) = 0 := by linear_combination heq
  exact one_ne_zero hone

lemma card_cokernel {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : C.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ (Matrix.toLin' C).range) = C.det.natAbs := by
  let f := Matrix.toLin' C
  let e := LinearEquiv.ofInjective f (Matrix.mulVec_injective_of_det_ne_zero hC)
  have h := Submodule.natAbs_det_equiv f.range e
  have he : f.range.subtype ∘ₗ (e.toAddEquiv.toAddMonoidHom).toIntLinearMap = f := by
    ext x i
    rfl
  change (LinearMap.det (f.range.subtype ∘ₗ
    (e.toAddEquiv.toAddMonoidHom).toIntLinearMap)).natAbs = _ at h
  rw [he] at h
  simpa [f] using h.symm

lemma primary_card_modEq {G : Type*} [CommGroup G] [Finite G]
    (p q a : ℕ) [Fact p.Prime] [Fact q.Prime] (hqa : q.Coprime a)
    (f : G →* G) (hf : ∀ x, f^[p] x = x)
    (hfix : ∀ x, f x = x → x ^ a = 1) :
    q ^ (Nat.card G).factorization q ≡ 1 [MOD p] := by
  classical
  let P : Sylow q G := Classical.choice inferInstance
  let _ := Sylow.unique_of_normal P inferInstance
  have hstable : ∀ x ∈ P, f x ∈ P := by
    obtain ⟨Q, hQ⟩ := (P.isPGroup'.map f).exists_le_sylow
    have he : Q = P := Subsingleton.elim _ _
    subst Q
    intro x hx
    exact hQ ⟨x, hx, rfl⟩
  let g : Function.End P := fun x => ⟨f x, hstable x x.property⟩
  have hg_iter (n : ℕ) (x : P) : (g^[n] x).val = f^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', g] using congrArg f ih
  have hg : g ^ p ^ 1 = 1 := by
    rw [pow_one]
    funext x
    apply Subtype.ext
    change (g^[p] x).val = x.val
    rw [hg_iter, hf]
  let _ : Fintype P := Fintype.ofFinite P
  have hmod := Equiv.Perm.card_fixedPoints_modEq hg
  have hzero (x : Function.fixedPoints g) : x.val = 1 := by
    have hx : f x.val.val = x.val.val := congrArg Subtype.val x.property
    have hxa : x.val ^ a = 1 := Subtype.ext (hfix x.val.val hx)
    have hc := P.isPGroup'.orderOf_coprime hqa x.val
    have hd := orderOf_dvd_of_pow_eq_one hxa
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc (dvd_refl _) hd)
  have hcard : Fintype.card (Function.fixedPoints g) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨1, ?_⟩, ?_⟩
    · apply Subtype.ext
      exact map_one f
    · intro x
      exact Subtype.ext (hzero x)
  rw [hcard] at hmod
  simpa only [← Nat.card_eq_fintype_card, P.card_eq_multiplicity] using hmod

open scoped Fin.NatCast

lemma matrix_entry (n : ℕ) [NeZero n] (i j : Fin n) :
    wendtMatrix n i j = (n.choose (j - i).val : ℤ) := by
  unfold wendtMatrix
  congr 2
  simp only [Fin.sub_def]
  congr 1
  omega

def shift (n : ℕ) [NeZero n] (a : Fin n) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun v i := v (i + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_commutes (n : ℕ) [NeZero n] (a : Fin n) (v : Fin n → ℤ) :
    (Matrix.toLin' (wendtMatrix n)) (shift n a v) =
      shift n a ((Matrix.toLin' (wendtMatrix n)) v) := by
  ext i
  change (∑ j, wendtMatrix n i j * v (j + a)) =
    ∑ j, wendtMatrix n (i + a) j * v j
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro j
  simp [matrix_entry]

abbrev lattice (n : ℕ) := (Matrix.toLin' (wendtMatrix n)).range
abbrev cokernel (n : ℕ) := (Fin n → ℤ) ⧸ lattice n

def qshift (n : ℕ) [NeZero n] (a : Fin n) : cokernel n →ₗ[ℤ] cokernel n :=
  (lattice n).mapQ (lattice n) (shift n a) (by
    rintro v ⟨w, rfl⟩
    exact ⟨shift n a w, shift_commutes n a w⟩)

lemma qshift_mk (n : ℕ) [NeZero n] (a : Fin n) (v : Fin n → ℤ) :
    qshift n a ((lattice n).mkQ v) = (lattice n).mkQ (shift n a v) := rfl

lemma qshift_add (n : ℕ) [NeZero n] (a b : Fin n) (x : cokernel n) :
    qshift n a (qshift n b x) = qshift n (a + b) x := by
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    change (lattice n).mkQ (shift n a (shift n b v)) =
      (lattice n).mkQ (shift n (a + b) v)
    congr 1
    ext i
    simp [shift, add_assoc]

lemma qshift_zero (n : ℕ) [NeZero n] (x : cokernel n) : qshift n 0 x = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    change (lattice n).mkQ (shift n 0 v) = (lattice n).mkQ v
    congr 1
    ext i
    simp [shift]

lemma qshift_iter (n : ℕ) [NeZero n] (k : ℕ) (x : cokernel n) :
    (qshift n 1)^[k] x = qshift n (Nat.cast k) x := by
  induction k with
  | zero => simpa using (qshift_zero n x).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, qshift_add]
    simp [Nat.cast_add, add_comm]

lemma qshift_period (n : ℕ) [NeZero n] (x : cokernel n) :
    (qshift n 1)^[n] x = x := by
  rw [qshift_iter, Fin.natCast_self, qshift_zero]

lemma row_sum (n : ℕ) [NeZero n] (i : Fin n) :
    ∑ j, wendtMatrix n i j = (2 ^ n - 1 : ℕ) := by
  have hs : ∑ j : Fin n, (n.choose j.val : ℤ) = (2 ^ n - 1 : ℕ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range]
    congr 1
    have h := Nat.sum_range_choose n
    rw [Finset.sum_range_succ, Nat.choose_self] at h
    omega
  rw [← hs]
  apply Fintype.sum_equiv (Equiv.subRight i)
  intro j
  exact matrix_entry n i j

lemma constant_range (n : ℕ) [NeZero n] (c : ℤ) :
    (fun _ : Fin n => (2 ^ n - 1 : ℕ) * c : Fin n → ℤ) ∈ lattice n := by
  refine ⟨fun _ => c, ?_⟩
  ext i
  change (∑ j, wendtMatrix n i j * c) = _
  rw [← Finset.sum_mul, row_sum]

lemma sum_shift (n : ℕ) [NeZero n] (v : Fin n → ℤ) :
    (∑ a : Fin n, shift n a v) = fun _ => ∑ j, v j := by
  ext i
  simp only [Finset.sum_apply, shift, LinearMap.coe_mk, AddHom.coe_mk]
  apply Fintype.sum_equiv (Equiv.addLeft i)
  intro j
  rfl

lemma fixed_annihilated (n : ℕ) [NeZero n] (x : cokernel n)
    (hx : qshift n 1 x = x) : ((2 ^ n - 1) * n) • x = 0 := by
  have hiter (k : ℕ) : (qshift n 1)^[k] x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hx]
  have hall (a : Fin n) : qshift n a x = x := by
    have ha : (Nat.cast a.val : Fin n) = a := by
      apply Fin.ext
      simp
    simpa only [qshift_iter, ha] using hiter a.val
  have hsum : ∑ a : Fin n, qshift n a x = n • x := by
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_smul, ← hsum]
  refine Submodule.Quotient.induction_on (lattice n) x ?_
  intro v
  change (2 ^ n - 1) • (∑ a : Fin n, qshift n a ((lattice n).mkQ v)) = 0
  simp only [qshift_mk, ← map_sum, ← map_nsmul, sum_shift]
  apply (Submodule.Quotient.mk_eq_zero (lattice n)).mpr
  change (fun _ : Fin n => (2 ^ n - 1) • (∑ j, v j)) ∈ lattice n
  simpa only [nsmul_eq_mul] using constant_range n (∑ j, v j)

lemma prime_power_modEq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    q ^ (wendtAbs p).factorization q ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (cokernel p) = wendtAbs p :=
    card_cokernel (wendtMatrix p) (det_ne_zero p hp)
  have : Finite (cokernel p) := Nat.finite_of_card_ne_zero (hcard ▸ abs_ne_zero p hp)
  have hcop : q.Coprime ((2 ^ p - 1) * p) := by
    apply Nat.Coprime.mul_right
    · exact hq.coprime_iff_not_dvd.mpr (small_prime_not_dvd p q hp hq hqp)
    · apply hq.coprime_iff_not_dvd.mpr
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      omega
  have hm := primary_card_modEq (G := Multiplicative (cokernel p)) p q
    ((2 ^ p - 1) * p) hcop (qshift p 1).toAddMonoidHom.toMultiplicative
    (fun x => qshift_period p x)
    (fun x hx => fixed_annihilated p x hx)
  have htag : Nat.card (Multiplicative (cokernel p)) = Nat.card (cokernel p) :=
    Nat.card_congr Multiplicative.toAdd
  rwa [htag, hcard] at hm

end OMA.A336688Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a336688.main := by
  intro p hp q hq hqp hqd
  have he := hq.factorization_pos_of_dvd (OMA.A336688Proof.abs_ne_zero p hp) hqd
  have hpow : 1 < q ^ (wendtAbs p).factorization q :=
    one_lt_pow₀ hq.one_lt (Nat.ne_of_gt he)
  have hm := OMA.A336688Proof.prime_power_modEq p q hp hq hqp
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add (Nat.le_of_lt hpow)).mp hm.symm
  refine ⟨k, ?_, ?_⟩
  · by_contra h
    have : k = 0 := by omega
    rw [this, Nat.mul_zero, Nat.add_zero] at hk
    omega
  · simpa [Nat.mul_comm, Nat.add_comm] using hk
