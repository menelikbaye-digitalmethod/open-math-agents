import OMAStatements.S_mo_368072

/-!
# The two digits of the Domb Hankel determinant

The reduction proves the determinant identity modulo p by converting the
normalized Hankel matrix into a circulant. The remaining arithmetic splits
into the truncated sum evaluation of Mao and Liu (arXiv:2112.00511, Theorem
1.1) and the second digit of the difference. In each hypothesis,
a is an integer representative of the inverse of 4 modulo p².

Earlier project notes #483810 and #550101 identified the Lucas approach
and checked small determinants.

Credit: @saphitv
-/

namespace OMA.R_mo_368072_R1
open OMA.S_mo_368072 Matrix

/-- The weighted Domb sum evaluated to the precision needed here. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∀ a : ℤ, 4*a ≡ 1 [ZMOD (p:ℤ)^2] →
    let S := ∑ k ∈ Finset.range p, domb k * a^k
    (∀ x y : ℤ, (p:ℤ) = x^2 + 3*y^2 → S ≡ 4*x^2-2*p [ZMOD (p:ℤ)^2]) ∧
    (p % 3 = 2 → S ≡ 0 [ZMOD (p:ℤ)^2])

/-- The first-order correction after removing the signed weighted sum.
The proof below establishes exact divisibility of the numerator by p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∀ a : ℤ, 4*a ≡ 1 [ZMOD (p:ℤ)^2] →
    let S := ∑ k ∈ Finset.range p, domb k * a^k
    (p:ℤ) ∣ (hankelDet p - jacobiSym (-1) p * S) / p

variable {p : ℕ} [Fact p.Prime]

/-- Lucas reduction for exactly the Domb indices that cross the Hankel boundary. -/
theorem wrap (s : ℕ) (hs : s < p) : (domb (p+s) : ZMod p) = 4 * (domb s : ZMod p) := by
  let c (p n k : ℕ) : ZMod p := n.choose k

  have lucas (a b x y : ℕ) (hx : x < p) (hy : y < p) :
      c p (a*p+x) (b*p+y) = c p x y * c p a b := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div (n := a*p+x) (k := b*p+y) (p := p))
    rw [Nat.mul_comm a p,Nat.mul_comm b p,Nat.mul_add_div (Fact.out : p.Prime).pos,Nat.mul_add_div (Fact.out : p.Prime).pos] at h
    push_cast at h
    rw [Nat.mul_comm a p,Nat.mul_comm b p]
    simpa [c,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
      Nat.mul_add_div (Fact.out : p.Prime).pos, Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy] using h

  have center (k : ℕ) (hk : k < p) :
      c p (2*(p+k)) (p+k) = 2 * c p (2*k) k := by
    by_cases h : 2*k < p
    · have e := lucas 2 1 (2*k) k h hk
      simpa [mul_add, mul_comm (c p (2*k) k),c] using e
    · let r := 2*k-p
      have hr : r < k := by dsimp [r]; omega
      have h₁ := lucas 3 1 r k (hr.trans hk) hk
      have h₂ := lucas 1 0 r k (hr.trans hk) hk
      have z : c p r k = 0 := by simp [c,Nat.choose_eq_zero_of_lt hr]
      rw [z,zero_mul] at h₁ h₂
      have a : 3*p+r = 2*(p+k) := by dsimp [r]; omega
      have b : 1*p+r = 2*k := by dsimp [r]; omega
      rw [a] at h₁
      rw [b] at h₂
      simp only [Nat.zero_add] at h₂
      simpa [h₂] using h₁

  let term (p n k : ℕ) : ZMod p :=
    c p n k ^2 * c p (2*k) k * c p (2*(n-k)) (n-k)

  have sum_term (n : ℕ) : (domb n : ZMod p) = ∑ k ∈ Finset.range (n+1), term p n k := by
    simp [domb,term,c]
  have below {k : ℕ} (hk : k < p) :
      c p (p+s) k = c p s k := by simpa [c] using lucas 1 0 s k hs hk
  have above {k : ℕ} (hk : k < p) :
      c p (p+s) (p+k) = c p s k := by simpa [c] using lucas 1 1 s k hs hk
  -- Split the defining sum at p. Both surviving parts give twice the smaller sum.
  have left {k : ℕ} (hk : k ≤ s) : term p (p+s) k = 2 * term p s k := by
    dsimp only [term]
    rw [below (hk.trans_lt hs), show p+s-k=p+(s-k) by omega,center _ (by omega)]
    ring
  have right {k : ℕ} (hk : k ≤ s) : term p (p+s) (p+k) = 2 * term p s k := by
    dsimp only [term]
    rw [above (hk.trans_lt hs),center _ (hk.trans_lt hs),show p+s-(p+k)=s-k by omega]
    ring
  rw [sum_term,sum_term,show p+s+1=p+(s+1) by omega,Finset.sum_range_add]
  have z : ∑ k ∈ Finset.range p, term p (p+s) k =
      ∑ k ∈ Finset.range (s+1), term p (p+s) k := by
    symm
    apply Finset.sum_subset (Finset.range_mono hs)
    intro k hk hnot
    have h := below (Finset.mem_range.mp hk)
    have hsk : s < k := by simp at hnot; omega
    simp [term,h,c,Nat.choose_eq_zero_of_lt hsk]
  rw [z,Finset.sum_congr rfl (fun k hk => left (by simpa using Finset.mem_range.mp hk)),
    Finset.sum_congr rfl (fun k hk => right (by simpa using Finset.mem_range.mp hk)),← Finset.mul_sum]
  ring

/-- In characteristic p, the determinant of a circulant of order p is its row sum. -/
theorem det_circ (v : ZMod p → ZMod p) : (Matrix.circulant v).det = ∑ i, v i := by
  let shift (t : ZMod p) : Matrix (ZMod p) (ZMod p) (ZMod p) := Matrix.of fun i j => if i = t+j then 1 else 0

  have shift_mul (a b : ZMod p) : shift a * shift b = shift (a+b) := by
    ext i j
    simp [shift,Matrix.mul_apply, mul_ite,add_assoc]

  have shift_zero : shift (0 : ZMod p) = 1 := by
    ext i j
    simp [shift,Matrix.one_apply]

  have shift_pow (a : ZMod p) (k : ℕ) : (shift a)^k = shift (k • a) := by
    induction k with
    | zero => simp [shift_zero]
    | succ k ih => rw [pow_succ,ih,shift_mul,succ_nsmul]

  have charpower (s : Finset (ZMod p)) (v : ZMod p → ZMod p) :
      (∑ i ∈ s, v i • shift i)^p = (∑ i ∈ s, v i) • (1 : Matrix (ZMod p) (ZMod p) (ZMod p)) := by
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | @insert a s ha ih =>
      have hc : Commute (v a • shift a) (∑ i ∈ s,v i • shift i) := by
        apply Commute.sum_right
        intro b _
        change _ * _ = _ * _
        simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,shift_mul]
        rw [add_comm a b,mul_comm (v a) (v b)]
      rw [Finset.sum_insert ha,Finset.sum_insert ha,add_pow_char_of_commute _ hc,ih,smul_pow,
        shift_pow, ZMod.pow_card, nsmul_eq_mul, ZMod.natCast_self, zero_mul,shift_zero,add_smul]
  have e : Matrix.circulant v = ∑ i, v i • shift i := by
    ext i j
    simp [Matrix.circulant_apply,Matrix.sum_apply,shift,
      ← sub_eq_iff_eq_add,smul_eq_mul,mul_ite]
  have h := congrArg Matrix.det (charpower Finset.univ v)
  simpa [← e,Matrix.det_pow,Matrix.det_smul,ZMod.card,ZMod.pow_card] using h


private theorem val_fin (i : Fin p) : ((ZMod.finEquiv p) i).val = i.val := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ => rfl

private theorem four_ne (hp : 3 < p) : (4 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 4 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<4) h
    have he : p = 4 := by omega
    have prime := (Fact.out : p.Prime)
    rw [he] at prime
    contradiction
  exact_mod_cast (ZMod.natCast_eq_zero_iff 4 p).not.mpr h

/-- The determinant and the signed truncated sum have the same first base-p digit. -/
theorem determinant (hp : 3 < p) :
    (hankelDet p : ZMod p) = (jacobiSym (-1) p : ZMod p) *
      ∑ k ∈ Finset.range p, (domb k : ZMod p) / 4^k := by
  let v (x : ZMod p) : ZMod p := (domb x.val : ZMod p) / 4^x.val
  have scaled (i j : ZMod p) :
      (domb (i.val+j.val) : ZMod p) = 4^i.val * v (i+j) * 4^j.val := by
    have hn := four_ne hp
    have li := ZMod.val_lt i
    have lj := ZMod.val_lt j
    by_cases h : i.val+j.val < p
    · dsimp only [v]
      rw [ZMod.val_add_of_lt h,pow_add]
      field_simp
    · let s := i.val+j.val-p
      have hs : s < p := by dsimp [s]; omega
      have e : i.val+j.val = p+s := by dsimp [s]; omega
      dsimp only [v]
      rw [ZMod.val_add i j,e,Nat.add_mod_left, Nat.mod_eq_of_lt hs,wrap _ hs]
      have eqp : (4:ZMod p)^i.val * 4^j.val = 4*4^s := by
        rw [← pow_add,e,pow_add,ZMod.pow_card]
      field_simp
      linear_combination (domb s : ZMod p) * (-eqp)

  have det_scale :
      (∏ i : ZMod p, (4:ZMod p)^i.val)^2 = 1 := by
    have e := Fintype.prod_equiv (ZMod.finEquiv p).toEquiv
      (fun i : Fin p => (4:ZMod p)^i.val) (fun i : ZMod p => (4:ZMod p)^i.val)
      (fun i => by rw [show ((ZMod.finEquiv p).toEquiv i).val = i.val from val_fin i])
    rw [← e, Fin.prod_univ_eq_prod_range, Finset.prod_pow_eq_pow_sum, ← pow_mul,
      Finset.sum_range_id_mul_two, Nat.mul_comm p (p-1),pow_mul,ZMod.pow_card_sub_one_eq_one (four_ne hp),one_pow]
  have neg_sign : ((Equiv.Perm.sign (Equiv.neg (ZMod p)) : ℤˣ) : ℤ) = jacobiSym (-1) p := by
    have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have htwo : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr (by intro d; have := Nat.le_of_dvd (by decide : 0<2) d; omega)
    have fix (x : Function.fixedPoints (Equiv.neg (ZMod p))) : x.val = 0 := by
      have h : -x.val = x.val := x.property
      apply (mul_eq_zero.mp (show (2:ZMod p)*x.val=0 by linear_combination -h)).resolve_left htwo
    have : Unique (Function.fixedPoints (Equiv.neg (ZMod p))) :=
      { default := ⟨0,neg_zero⟩, uniq := fun x => Subtype.ext (fix x) }
    rw [Equiv.Perm.sign_of_pow_two_eq_one (show (Equiv.neg (ZMod p))^2=1 by ext x; exact neg_neg x),
      ZMod.card,Fintype.card_unique,jacobiSym.at_neg_one odd,ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp odd)]
    push_cast
    have ho := Nat.odd_iff.mp odd
    congr 1
    omega
  let H : Matrix (ZMod p) (ZMod p) (ZMod p) := Matrix.of fun i j => (domb (i.val+j.val) : ZMod p)
  let d := Matrix.diagonal (fun i : ZMod p => (4:ZMod p)^i.val)
  let C := (Matrix.circulant v).submatrix id (Equiv.neg (ZMod p))
  have he : H = d*C*d := by
    ext i j
    simpa [H,d,C,Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.circulant_apply] using scaled i j
  have ere : (hankelDet p : ZMod p) = H.det := by
    rw [← Matrix.det_submatrix_equiv_self (ZMod.finEquiv p).toEquiv H]
    unfold hankelDet
    change (Int.castRingHom (ZMod p)) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [H, val_fin, Matrix.submatrix]
  have es : ∑ i : ZMod p, v i = ∑ k ∈ Finset.range p,(domb k : ZMod p)/4^k := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
    intro i
    simp [v,val_fin]
  rw [ere,he,Matrix.det_mul,Matrix.det_mul,show C.det = _ from Matrix.det_permute' _ _,
    det_circ,es]
  simp only [d,Matrix.det_diagonal,neg_sign]
  linear_combination (jacobiSym (-1) p : ZMod p) *
    (∑ k ∈ Finset.range p,(domb k : ZMod p)/4^k) * det_scale

theorem main : H1 → H2 → type_of% @OMA.S_mo_368072.main := by
  intro hsum hdigit p prime hp
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega : p ≠ 2)
  let a : ℤ := -(k:ℤ)*((k:ℤ)+1)
  have he : (p:ℤ) = 2*(k:ℤ)+1 := by exact_mod_cast hk
  have ha : 4*a ≡ 1 [ZMOD (p:ℤ)^2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1,?_⟩
    dsimp [a]
    rw [he]
    ring
  let S := ∑ i ∈ Finset.range p, domb i*a^i
  have h4 : (4:ZMod p)*(a:ZMod p) = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (ha.of_dvd (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)))
    push_cast at h
    exact h
  have digit0 : (p:ℤ) ∣ hankelDet p - jacobiSym (-1) p * S := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [sub_eq_zero, determinant hp]
    congr 1
    dsimp [S]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have inv : (a:ZMod p) = (4:ZMod p)⁻¹ := by
      field_simp [four_ne hp]
      simpa [mul_comm] using h4
    rw [inv, inv_pow, div_eq_mul_inv]
  have hmul := Int.ediv_mul_cancel digit0
  obtain ⟨t,ht⟩ := hdigit p prime hp a ha
  change (hankelDet p - jacobiSym (-1) p * S) / p = (p:ℤ)*t at ht
  rw [ht] at hmul
  have eqn : jacobiSym (-1) p*S ≡ hankelDet p [ZMOD (p:ℤ)^2] :=
    Int.modEq_iff_dvd.mpr ⟨t, by rw [← hmul]; ring⟩
  obtain ⟨splitCase,inertCase⟩ := hsum p prime hp a ha
  constructor
  · intro x y hxy
    exact eqn.symm.trans ((splitCase x y hxy).mul_left _)
  · intro h
    simpa using eqn.symm.trans ((inertCase h).mul_left (jacobiSym (-1) p))

end OMA.R_mo_368072_R1
