import OMAStatements.S_mo_459941

/-! Specialization from a single universal matrix with integer polynomial
entries. The hook-content formula determines the same rank in every
characteristic; a maximal-minor identity over the universal ring therefore
applies simultaneously in characteristic zero and in every prime characteristic. -/

namespace OMA.R_mo_459941_R1

open OMA.S_mo_459941

noncomputable section

private lemma map_schur {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) :
    (schurMap B lam r).map f = schurMap C lam r := by
  classical
  ext i j
  simp only [Matrix.map_apply, schurMap, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp

private lemma map_tensor {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {s r : ℕ} (lam : Fin s → ℕ) (A : Matrix (Fin r) (Fin r) B) :
    (tensor lam A).map f = tensor lam (A.map f) := by
  classical
  ext i j
  simp [tensor, Matrix.map_apply]

private lemma map_minor {B C u v : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {k : ℕ} (A : Matrix u v B) (I : Fin k → u) (J : Fin k → v) :
    f (A.submatrix I J).det = ((A.map f).submatrix I J).det :=
  f.map_det (A.submatrix I J)

private lemma column_repeat_zero {s r : ℕ} (lam : Fin s → ℕ) (u : RowCount lam r)
    (w : Word lam r) {a b : Box lam} (hab : a ≠ b) (hcol : a.2.val = b.2.val)
    (hw : w a = w b) : schurMap ℤ lam r u w = 0 := by
  classical
  let e := Equiv.swap a b
  let term (p : Equiv.Perm (Box lam)) : ℤ :=
    if (∀ x : Box lam, (p x).2.val = x.2.val) ∧ rowCount (w ∘ p) = u
    then (Equiv.Perm.sign p : ℤ) else 0
  have preserved {T : Type} (f : Box lam → T) (hf : f a = f b) (x : Box lam) :
      f (e x) = f x := by
    by_cases ha : x = a
    · subst x
      exact (congrArg f (Equiv.swap_apply_left a b)).trans hf.symm
    by_cases hb : x = b
    · subst x
      exact (congrArg f (Equiv.swap_apply_right a b)).trans hf
    exact congrArg f (Equiv.swap_apply_of_ne_of_ne ha hb)
  have ce (x : Box lam) : (e x).2.val = x.2.val :=
    preserved (T := ℕ) (fun y : Box lam => y.2.val) hcol x
  have we (x : Box lam) : w (e x) = w x := preserved w hw x
  have negate (p : Equiv.Perm (Box lam)) : term (e * p) = -term p := by
    have comp : w ∘ ⇑(e * p) = w ∘ ⇑p := funext (fun x => we (p x))
    simp only [term, Equiv.Perm.mul_apply, ce, comp, map_mul, e, Equiv.Perm.sign_swap hab,
      Units.val_neg, neg_one_mul]
    split <;> simp
  have negsum : (∑ p, term p) = -(∑ p, term p) := calc
    _ = ∑ p, term (e * p) := (Equiv.sum_comp (Equiv.mulLeft e) term).symm
    _ = _ := by simp only [negate, Finset.sum_neg_distrib]
  change (∑ p, term p) = 0
  omega

private lemma oversized_zero {s r : ℕ} (lam : Fin s → ℕ) (ha : Antitone lam)
    (i : Fin s) (hri : r ≤ i.val) (hne : 0 < lam i) : schurMap ℤ lam r = 0 := by
  classical
  let cell (j : Fin (r + 1)) : Box lam :=
    ⟨⟨j.val, by omega⟩, ⟨0, hne.trans_le (ha (by exact_mod_cast (show j.val ≤ i.val by omega)))⟩⟩
  ext u w
  obtain ⟨j, k, hjk, hword⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => w (cell j)) (by simp)
  have hc : cell j ≠ cell k := fun he => hjk (Fin.ext (congrArg (fun z : Box lam => z.1.val) he))
  exact column_repeat_zero lam u w hc rfl hword

/-- Prove the hook-content rank theorem for the characteristic-free Schur map. -/
def H1 : Prop := ∀ (K : Type) [Field K] (r s : ℕ), 0 < r →
  ∀ (lam : Fin s → ℕ), Antitone lam → (∀ i, r ≤ i.val → lam i = 0) →
    ((schurMap K lam r).rank : ℤ) * (∏ b : Box lam, (hook lam b : ℤ)) =
        ∏ b : Box lam, ((r : ℤ) + (b.2.val : ℤ) - (b.1.val : ℤ))

/-- Determine the determinant exponent and prove the identity for the matrix of
indeterminates over Z only. The indexing rank is computed over Q. -/
def H2 : Prop := ∀ (r s : ℕ), 0 < r → ∀ (lam : Fin s → ℕ), Antitone lam → (∀ i, r ≤ i.val → lam i = 0) →
  let R := (schurMap ℚ lam r).rank
  let n := ∑ i, lam i
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ
  let Y := schurMap (MvPolynomial (Fin r × Fin r) ℤ) lam r
  r ∣ n * R ∧ ∀ (I : Fin R → RowCount lam r) (J : Fin R → Word lam r),
    ((Y * tensor lam X).submatrix I J).det =
      X.det ^ (n * R / r) * (Y.submatrix I J).det

theorem main : H1 → H2 → type_of% @OMA.S_mo_459941.main := by
  classical
  intro hRank hGeneric K _ r s hr lam hLam
  by_cases hfit : ∀ i, r ≤ i.val → lam i = 0
  swap
  · push Not at hfit
    obtain ⟨i, hri, hi⟩ := hfit
    have hz := oversized_zero lam hLam i hri (Nat.pos_of_ne_zero hi)
    have hK : schurMap K lam r = 0 := by
      rw [← map_schur (Int.castRingHom K) lam r, hz]
      ext
      simp
    let row : Fin s := ⟨r, by omega⟩
    have hp : 0 < lam row := (Nat.pos_of_ne_zero hi).trans_le (hLam (show row ≤ i from hri))
    let b : Box lam := ⟨row, ⟨0,hp⟩⟩
    have hc : (∏ x : Box lam, ((r : ℤ) + (x.2.val : ℤ) - (x.1.val : ℤ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (by simp [b, row])
    simp [hK, hc]
  have rankEq := hRank K r s hr lam hLam hfit
  have rankQ := hRank ℚ r s hr lam hLam hfit
  have hHook (b : Box lam) : (hook lam b : ℤ) ≠ 0 := by
    have := b.2.isLt
    unfold hook
    exact_mod_cast (show lam b.1 - b.2.val +
      (Finset.univ.filter (fun i : Fin s => b.1 < i ∧ b.2.val < lam i)).card ≠ 0 by omega)
  have heq : (schurMap K lam r).rank = (schurMap ℚ lam r).rank := by
    have e := mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun b _ => hHook b))
      (rankEq.trans rankQ.symm)
    exact_mod_cast e
  refine ⟨rankEq, ?_⟩
  rw [heq]
  obtain ⟨hdiv, hident⟩ := hGeneric r s hr lam hLam hfit
  refine ⟨hdiv, ?_⟩
  intro A _ I J
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ
  let f : MvPolynomial (Fin r × Fin r) ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) (fun ij => A ij.1 ij.2)
  have hX : X.map f = A := Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom K) A
  have eq := congrArg f (hident I J)
  have hdet : f X.det = A.det := by
    rw [f.map_det]
    exact congrArg Matrix.det hX
  simpa only [map_mul, map_pow, map_minor, Matrix.map_mul, map_schur, map_tensor,
    hdet, hX, X] using eq

end

end OMA.R_mo_459941_R1
