import OMAStatements.S_mo_362340

/-!
# A zero corner over the integers of Q(√−5)

Credit: @samuelkahessay.

A primitive row and column annihilating both the identity pairing and the
pairing defined by A give the required conjugation. In the cyclic case we
construct them from an adjugate pencil. The ring input is that the square of
every ideal is principal. We prove it here by minimizing the quadratic norm.
-/

/-! ## Every ideal has principal square -/

namespace Mo362340.Reduction
abbrev R := Zsqrtd (-5)

private theorem ellipse {r s : ℚ} (hr : |r| ≤ 1/2) (hs : |s| ≤ 1/3) :
    r^2 + 5*s^2 < 1 := by
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  nlinarith [mul_nonneg (sub_nonneg.mpr hr₂) (sub_nonneg.mpr hr₁),
    mul_nonneg (sub_nonneg.mpr hs₂) (sub_nonneg.mpr hs₁)]

private theorem approximate (r s : ℚ) :
    ∃ (k a b : ℤ), (k = 1 ∨ k = 2) ∧
      ((k:ℚ)*r-a)^2 + 5*((k:ℚ)*s-b)^2 < 1 := by
  have hs := abs_le.mp (abs_sub_round s)
  by_cases h : |s-round s| ≤ 1/3
  · refine ⟨1, round r, round s, Or.inl rfl, ?_⟩
    simpa using ellipse (abs_sub_round r) h
  · push Not at h
    obtain h | h := lt_abs.mp h
    · refine ⟨2, round (2*r), 2*round s+1, Or.inr rfl, ?_⟩
      push_cast
      exact ellipse (abs_sub_round (2*r)) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · refine ⟨2, round (2*r), 2*round s-1, Or.inr rfl, ?_⟩
      push_cast
      exact ellipse (abs_sub_round (2*r)) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem norm_pos {f : R} (hf : f ≠ 0) : 0 < f.norm := by
  have h := Zsqrtd.norm_nonneg (by decide : (-5:ℤ) ≤ 0) f
  have hns : ∀ n : ℤ, (-5:ℤ) ≠ n*n := fun n hh => by nlinarith [sq_nonneg n]
  exact lt_of_le_of_ne h (Ne.symm (mt (Zsqrtd.norm_eq_zero hns f).mp hf))

/-- Subtract a lattice element from either x/f or 2x/f to get norm below one. -/
theorem division_one_or_two (x f : R) (hf : f ≠ 0) :
    ∃ (k : ℤ) (q : R), (k = 1 ∨ k = 2) ∧ ((k:R)*x-q*f).norm < f.norm := by
  let a := x.re
  let b := x.im
  let c := f.re
  let d := f.im
  let N : ℤ := c*c+5*d*d
  have hN : N = f.norm := by simp [N,c,d,Zsqrtd.norm]
  have hn : 0 < (N:ℚ) := by exact_mod_cast hN ▸ norm_pos hf
  obtain ⟨k,u,w,hk,he⟩ := approximate
    (((a:ℚ)*c+5*b*d)/N) (((b:ℚ)*c-a*d)/N)
  refine ⟨k, ⟨u,w⟩, hk, ?_⟩
  have h := (div_lt_iff₀ (show (0:ℚ)<N^2 by positivity)).mp (show
    (((k:ℚ)*(a*c+5*b*d)-u*N)^2 + 5*(k*(b*c-a*d)-w*N)^2)/N^2 < 1 by
      convert he using 1; field_simp)
  have hnrm : ((k:R)*x-(⟨u,w⟩:R)*f).norm =
      (k*a-(u*c+(-5)*w*d))^2 + 5*(k*b-(u*d+w*c))^2 := by
    simp [a,b,c,d,Zsqrtd.norm]
    ring
  rw [hnrm, ← hN]
  exact_mod_cast (show
    ((k:ℚ)*a-(u*c+(-5)*w*d))^2 + 5*(k*b-(u*d+w*c))^2 < N by
      apply (mul_lt_mul_iff_left₀ hn).mp
      convert h using 1 <;> dsimp [N] <;> push_cast <;> ring)


private theorem minimal_element (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ f ∈ I, f ≠ 0 ∧ ∀ x ∈ I, x ≠ 0 → f.norm ≤ x.norm := by
  classical
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let P := fun k : ℕ => ∃ x ∈ I, x ≠ 0 ∧ x.norm.toNat = k
  have he : ∃ k, P k := ⟨_,z,hz,hz',rfl⟩
  obtain ⟨f,hf,hf',hfmin⟩ := Nat.find_spec he
  refine ⟨f,hf,hf',fun x hx hx' => ?_⟩
  have hh := Nat.find_min' he (show P x.norm.toNat from ⟨x,hx,hx',rfl⟩)
  obtain h₁ := norm_pos hf'
  obtain h₂ := norm_pos hx'
  omega

/-- For a shortest nonzero element f of I, the integral ideal J = (2I : f) contains 2
and satisfies fJ = 2I. -/
theorem normalized_ideal (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ (f : R) (J : Ideal R), f ≠ 0 ∧ (2 : R) ∈ J ∧
      Ideal.span {(2:R)} * I = Ideal.span {f} * J := by
  obtain ⟨f,hfI,hf,hmin⟩ := minimal_element I hI
  let D := Ideal.span {(2:R)} * I
  let J := D.colon {f}
  have hJ (z : R) : z ∈ J ↔ z*f ∈ D := Submodule.mem_colon_singleton
  refine ⟨f,J,hf,hJ _ |>.mpr (Ideal.mem_span_singleton_mul.mpr ⟨f,hfI,rfl⟩),?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    obtain ⟨k,q,hk,hlt⟩ := division_one_or_two x f hf
    have hrem : (k:R)*x-q*f = 0 := by
      by_contra hn
      exact (not_lt.mpr (hmin _ (I.sub_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hfI)) hn)) hlt
    have he := sub_eq_zero.mp hrem
    obtain ⟨z,hz⟩ : ∃ z : R, z*f = 2*x := by
      rcases hk with rfl | rfl
      · norm_num at he
        exact ⟨2*q, by rw [mul_assoc, ← he]⟩
      · exact ⟨q, by simpa using he.symm⟩
    apply Ideal.mem_span_singleton_mul.mpr
    exact ⟨z, (hJ _).mpr (hz ▸ Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩),
      (mul_comm f z).trans hz⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    change f*b ∈ D
    rw [mul_comm f b]
    exact (hJ b).mp hb

private abbrev s : R := ⟨1,1⟩
private abbrev w : R := ⟨0,1⟩

private theorem residues (z : R) : ∃ (q r : R), z = 2*q+r ∧
    (r = 0 ∨ r = 1 ∨ r = w ∨ r = s) := by
  refine ⟨⟨z.re / 2, z.im / 2⟩, ⟨z.re % 2, z.im % 2⟩, ?_, ?_⟩
  · ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  · have ha : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
    have hb : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
    rcases ha with h | h <;> rcases hb with k | k <;> simp [h,k] <;> decide

/-- The quotient by (2) has four elements and just one nonzero proper ideal. -/
theorem classify_above_two (J : Ideal R) (h2 : (2:R) ∈ J) :
    J = ⊤ ∨ J = Ideal.span {(2:R)} ∨ J = Ideal.span {(2:R),s} := by
  by_cases h1 : (1:R) ∈ J
  · exact Or.inl ((Ideal.eq_top_iff_one J).mpr h1)
  have hw : w ∉ J := by
    intro hw
    have he : (1:R) = w*w+3*2 := by decide
    exact h1 (he ▸ J.add_mem (J.mul_mem_left _ hw) (J.mul_mem_left _ h2))
  have hcases (x : R) (hx : x ∈ J) : ∃ q : R, x = 2*q ∨ (s ∈ J ∧ x = 2*q+s) := by
    obtain ⟨q,r,hxq,hr⟩ := residues x
    have hrJ : r ∈ J := by
      have ht := J.sub_mem hx (J.mul_mem_right q h2)
      simpa [hxq] using ht
    refine ⟨q,?_⟩
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa using hxq)
    · exact (h1 hrJ).elim
    · exact (hw hrJ).elim
    · exact Or.inr ⟨hrJ,hxq⟩
  have hle : Ideal.span {(2:R)} ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr h2
  by_cases hs : s ∈ J
  · refine Or.inr (Or.inr (le_antisymm ?_ (Ideal.span_le.mpr (by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact h2
      · rwa [Set.mem_singleton_iff.mp ha]))))
    intro x hx
    obtain ⟨q,h|⟨_,h⟩⟩ := hcases x hx
    · rw [h]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · rw [h]; exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
  · refine Or.inr (Or.inl (le_antisymm ?_ hle))
    intro x hx
    obtain ⟨q,h|⟨hs',_⟩⟩ := hcases x hx
    · exact Ideal.mem_span_singleton.mpr ⟨q,h⟩
    · exact (hs hs').elim

theorem ramifiedIdeal_sq :
    let b : Zsqrtd (-5) := ⟨1, 1⟩
    (Ideal.span ({2, b} : Set (Zsqrtd (-5)))) ^ 2 = Ideal.span {2} := by
  intro b
  let J : Ideal (Zsqrtd (-5)) := Ideal.span {2, b}
  let D : Ideal (Zsqrtd (-5)) := Ideal.span {2}
  have htwo : (2 : Zsqrtd (-5)) ∈ J := Ideal.subset_span (by simp)
  have hb : b ∈ J := Ideal.subset_span (by simp)
  have hd : (2 : Zsqrtd (-5)) ∈ D := Ideal.subset_span (by simp)
  have hbb : b * b = (b - 3) * 2 := by decide
  change J ^ 2 = D
  rw [pow_two]
  apply le_antisymm
  · change Ideal.span {2, b} * Ideal.span {2, b} ≤ D
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact D.mul_mem_left 2 hd
    · exact D.mul_mem_right _ hd
    · exact D.mul_mem_left _ hd
    · change b * b ∈ D
      rw [hbb]
      exact D.mul_mem_left _ hd
  · apply Ideal.span_le.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    have he : (2 : Zsqrtd (-5)) = 2 * b - b * b - 2 * 2 := by decide
    rw [he]
    exact sub_mem (sub_mem (Ideal.mul_mem_mul htwo hb) (Ideal.mul_mem_mul hb hb))
      (Ideal.mul_mem_mul htwo htwo)


theorem ring_domain : IsDomain R := by
  have hns : ∀ n : ℤ, (-5:ℤ) ≠ n*n := fun n hh => by nlinarith [sq_nonneg n]
  let : NoZeroDivisors R := ⟨fun {x y} hxy => by
    have h := congrArg Zsqrtd.norm hxy
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero] at h
    exact h.imp ((Zsqrtd.norm_eq_zero hns x).mp) ((Zsqrtd.norm_eq_zero hns y).mp)⟩
  exact NoZeroDivisors.to_isDomain R

/-- Square the identity fJ = 2I and cancel (4). -/
theorem ideal_square_principal (I : Ideal R) : ∃ d : R, I^2 = Ideal.span {d} := by
  let := ring_domain
  by_cases hn : I = ⊥
  · subst I
    exact ⟨0, by simp⟩
  obtain ⟨f,J,_,h2,he⟩ := normalized_ideal I hn
  obtain ⟨s,hs⟩ : ∃ s : R, J^2 = Ideal.span {s} := by
    rcases classify_above_two J h2 with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨_, Ideal.span_singleton_pow _ 2⟩
    · exact ⟨2, ramifiedIdeal_sq⟩
  have hpow := congrArg (fun T : Ideal R => T^2) he
  simp only [mul_pow, Ideal.span_singleton_pow, hs, Ideal.span_singleton_mul_span_singleton] at hpow
  have hm : f^2*s ∈ Ideal.span {((2:R)^2)} * I^2 := hpow ▸ Ideal.mem_span_singleton_self _
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hm
  refine ⟨z, (Ideal.span_singleton_mul_right_inj (show (2:R)^2 ≠ 0 by decide)).mp ?_⟩
  rw [Ideal.span_singleton_mul_span_singleton, hz, hpow]

end Mo362340.Reduction

/-! ## Finiteness of the residue rings -/

namespace Mo362340.Reduction

theorem finiteQuotients : Ring.HasFiniteQuotients R := by
  classical
  let := ring_domain
  let s : Finset R := {1, Zsqrtd.sqrtd}
  let L := Submodule.span ℤ (s : Set R)
  have h1 : (1:R) ∈ L := Submodule.subset_span (by simp [s])
  have hw : (Zsqrtd.sqrtd:R) ∈ L := Submodule.subset_span (by simp [s])
  have hfin : Module.Finite ℤ R := by
    refine ⟨s, top_unique (fun z _ => ?_)⟩
    have he : z = z.re • (1:R) + z.im • (Zsqrtd.sqrtd:R) := by
      ext <;> simp [zsmul_eq_mul]
    exact he ▸ L.add_mem (L.smul_mem _ h1) (L.smul_mem _ hw)
  infer_instance

end Mo362340.Reduction

/-! ## Completing and transporting a flag -/

namespace Mo362340
open Matrix
variable {R : Type*} [CommRing R]
abbrev Vec (R : Type*) := Fin 3 → R

def Primitive (v : Vec R) := ∃ w, w ⬝ᵥ v = 1

theorem zero_of_flag (A : Matrix (Fin 3) (Fin 3) R) (n v : Vec R)
    (hn : Primitive n) (hv : Primitive v)
    (hnv : n ⬝ᵥ v = 0) (hnAv : n ⬝ᵥ A *ᵥ v = 0) :
    ∃ g : GL (Fin 3) R, (g.val * A * g.inv) 0 2 = 0 := by
  obtain ⟨u, hu⟩ := hn
  obtain ⟨w, hw⟩ := hv
  let P : Matrix (Fin 3) (Fin 3) R := ![n, v ⨯₃ u, w]
  have hdet : P.det = 1 := by
    change det ![n, v ⨯₃ u, w] = 1
    rw [← triple_product_eq_det, triple_product_permutation, cross_dot_cross]
    simp [dotProduct_comm v w, dotProduct_comm v n, hw, hu, hnv]
  let g := GeneralLinearGroup.mk'' P (hdet ▸ isUnit_one)
  have hP : g.val *ᵥ v = Pi.single 2 1 := by
    change P *ᵥ v = _
    funext i
    fin_cases i
    · simpa [P, mulVec, Pi.single_apply] using hnv
    · simp [P, mulVec, dotProduct_comm _ v]
    · simpa [P, mulVec, Pi.single_apply] using hw
  have hcol : g.invᵀ 2 = v := by
    change g.inv.col 2 = v
    have h := congrArg (fun z => g.inv *ᵥ z) hP
    simpa [mulVec_mulVec, g.inv_val, mulVec_single_one] using h.symm
  refine ⟨g, ?_⟩
  rw [mul_mul_apply, hcol]
  exact hnAv

theorem transport_flag (A C : Matrix (Fin 3) (Fin 3) R) (n v : Vec R)
    (hCA : C * A = A * C)
    (hnv : n ⬝ᵥ v = 0) (hnAv : n ⬝ᵥ A *ᵥ v = 0) :
    ((n ᵥ* C) ⬝ᵥ (C.adjugate *ᵥ v) = 0) ∧
    ((n ᵥ* C) ⬝ᵥ (A *ᵥ (C.adjugate *ᵥ v)) = 0) := by
  have h : C *ᵥ (C.adjugate *ᵥ v) = C.det • v := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  constructor
  · rw [← dotProduct_mulVec, h, dotProduct_smul, hnv, smul_zero]
  · rw [← dotProduct_mulVec, mulVec_mulVec _ C A, hCA, ← mulVec_mulVec, h,
      mulVec_smul, dotProduct_smul, hnAv, smul_zero]
end Mo362340

/-! ## The linear matrix pencil and its adjugate -/

open Matrix
namespace Mo362340
variable {R : Type*} [CommRing R]
abbrev Square (R : Type*) := Matrix (Fin 3) (Fin 3) R

def pencil (A : Square R) (x y : R) := x • (1 : Square R) + y • A

theorem pencil_commute (A : Square R) (x y : R) :
    pencil A x y * A = A * pencil A x y := by
  simp [pencil, Matrix.add_mul, Matrix.mul_add]

def quadraticCoeff (A : Square R) := A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2
  - A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1

theorem pencil_adjugate (A : Square R) (x y : R) :
    (pencil A x y).adjugate =
    (x^2 + x*y*A.trace + y^2*quadraticCoeff A) • (1 : Square R) -
    (x*y + y^2*A.trace) • A + y^2 • (A*A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil, quadraticCoeff, trace, adjugate_fin_three, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.diag] <;> ring

theorem pencil_row_test (A : Square R) (n v : Fin 3 → R) (x y : R)
    (h₁ : n ⬝ᵥ A *ᵥ v = 0) :
    (n ᵥ* pencil A x y) ⬝ᵥ A *ᵥ v = y * (n ⬝ᵥ (A*A) *ᵥ v) := by
  rw [← dotProduct_mulVec]
  rw [pencil, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, h₁, smul_zero, zero_add, mulVec_mulVec]
  rfl

theorem pencil_col_test (A : Square R) (n v : Fin 3 → R) (x y : R)
    (h₀ : n ⬝ᵥ v = 0) (h₁ : n ⬝ᵥ A *ᵥ v = 0) :
    n ⬝ᵥ (pencil A x y).adjugate *ᵥ v = y^2 * (n ⬝ᵥ (A*A) *ᵥ v) := by
  rw [pencil_adjugate]
  simp [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, h₀, h₁]
end Mo362340

/-! ## Choosing a quadratic value by the Chinese remainder theorem -/

open Matrix
namespace Mo362340
variable {R : Type*} [CommRing R] [IsDomain R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem square_coordinates (n : ι → R) (d : R) (hd : d ≠ 0)
    (hI : (Ideal.span (Set.range n))^2 = Ideal.span {d}) :
    ∃ G : Matrix ι ι R, (∀ i j, d * G i j = n i * n j) ∧
    (∀ M : Ideal R, M.IsMaximal → ∃ i, G i i ∉ M) := by
  have hex (i j : ι) : ∃ a : R, n i * n j = d*a := by
    apply Ideal.mem_span_singleton.mp
    rw [← hI, pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨_,rfl⟩) (Ideal.subset_span ⟨_,rfl⟩)
  choose G hG using hex
  refine ⟨G,fun i j => (hG i j).symm,?_⟩
  intro M hM
  by_contra! hdiag
  have hall (i j : ι) : G i j ∈ M := by
    have he : G i j ^ 2 = G i i * G j j := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hd)
      calc
        d^2 * G i j^2 = (d*G i j)^2 := (mul_pow ..).symm
        _ = (d*G i i)*(d*G j j) := by simp only [← hG]; ring
        _ = _ := by ring
    exact hM.isPrime.mem_of_pow_mem 2 (he ▸ M.mul_mem_right _ (hdiag i))
  have hle : Ideal.span {d} ≤ Ideal.span {d} * M := by
    nth_rw 1 [← hI]
    rw [pow_two, Ideal.span_mul_span']
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact Ideal.mem_span_singleton_mul.mpr ⟨_,hall i j,(hG i j).symm⟩
  have hdmem := hle (Ideal.mem_span_singleton_self d)
  obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp hdmem
  have hz1 : z=1 := mul_left_cancel₀ hd (by simpa only [mul_one] using he : d*z=d*1)
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hz1 ▸ hz))

omit [IsDomain R] in
theorem gram_choice [Ring.HasFiniteQuotients R] (G : Matrix ι ι R) (δ : R) (hδ : δ ≠ 0)
    (hG : ∀ M : Ideal R, M.IsMaximal → ∃ i, G i i ∉ M) :
    ∃ c : ι → R, IsCoprime (c ⬝ᵥ G *ᵥ c) δ := by
  classical
  let S := {M : Ideal R | δ ∈ M ∧ M.IsMaximal}
  have hS : S.Finite := (Ring.HasFiniteQuotients.finite_setOfPred_mem δ hδ).subset
    (fun _ h => h.1)
  let := hS.fintype
  let idx (m : S) : ι := (hG m.val m.property.2).choose
  have hcop : Pairwise (fun m k : S => IsCoprime m.val k.val) := by
    intro m k hmk
    have := m.property.2
    have := k.property.2
    exact Ideal.isCoprime_of_isMaximal (Subtype.coe_injective.ne hmk)
  have hex (i : ι) := Ideal.pi_quotient_surjective hcop
    (fun m : S => Ideal.Quotient.mk m.val (if i = idx m then 1 else 0))
  choose c hc using hex
  refine ⟨c,?_⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hh
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hh
  have hdM : δ ∈ M := (Ideal.span_singleton_le_iff_mem M).mp (le_sup_right.trans hle)
  have hqM : c ⬝ᵥ G *ᵥ c ∈ M := (Ideal.span_singleton_le_iff_mem M).mp (le_sup_left.trans hle)
  let m : S := ⟨M,hdM,hM⟩
  let k := idx m
  let q := Ideal.Quotient.mk M
  have hcq (i : ι) : q (c i) = (if i=k then 1 else 0) := by
    change Ideal.Quotient.mk m.val (c i) = _
    by_cases hi : i = idx m <;> simpa [hi,k] using hc i m
  have hmem : q (c ⬝ᵥ G *ᵥ c) = q (G k k) := by
    simp [dotProduct, mulVec, map_sum, map_mul, hcq, Finset.mul_sum]
  exact (hG M hM).choose_spec ((Ideal.Quotient.eq_zero_iff_mem).mp
    (hmem ▸ (Ideal.Quotient.eq_zero_iff_mem).mpr hqM))

end Mo362340

/-! ## Removing the common ideal factor -/

open Matrix
namespace Mo362340
variable {R : Type*} [CommRing R]

def content (z : Fin 3 → R) := Ideal.span (Set.range z)

theorem dot_mem_content (a z : Fin 3 → R) : a ⬝ᵥ z ∈ content z :=
  Ideal.mem_span_range_iff_exists_fun.mpr ⟨a,rfl⟩

theorem primitive_of_mod (D δ : R) (hcop : IsCoprime D δ) (u w a : Vec R)
    (ha : a ⬝ᵥ u = D) (k : ℕ) (hk : δ^k ∈ content (u+δ•w)) :
    Primitive (u+δ•w) := by
  have ht : content (u+δ•w) = ⊤ := by
    by_contra hn
    obtain ⟨M,hM,hL⟩ := Ideal.exists_le_maximal _ hn
    have hdM := hM.isPrime.mem_of_pow_mem k (hL hk)
    have huM (i : Fin 3) : u i ∈ M := by
      have h := M.sub_mem (hL (Ideal.subset_span ⟨i,rfl⟩)) (M.mul_mem_right (w i) hdM)
      simpa using h
    have hDM : D ∈ M := ha ▸ Ideal.sum_mem _ (fun i _ => M.mul_mem_left (a i) (huM i))
    obtain ⟨b,c,he⟩ := hcop
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (he ▸ M.add_mem (M.mul_mem_left b hDM) (M.mul_mem_left c hdM)))
  exact Ideal.mem_span_range_iff_exists_fun.mp (show (1:R) ∈ content (u+δ•w) by rw [ht]; trivial)

theorem normalized_pencil (A : Square R) (x d δ D : R) (hD : d*D=x^2) :
    ∃ B : Square R, (pencil A x (d*δ)).adjugate = d • (D • (1:Square R) + δ • B) := by
  let B : Square R := (x*A.trace+d*δ*quadraticCoeff A) • 1 -
    (x + d*δ*A.trace) • A + (d*δ) • (A*A)
  refine ⟨B,?_⟩
  rw [pencil_adjugate, ← hD]
  ext i j
  simp [B]
  ring

/-- For C = xI + dδA, the row nC and the column adj(C)v can be divided by d.
Their contents then contain δ² and δ⁵ respectively. At primes dividing δ the
Bézout relation for D = x²/d shows both normalized vectors are primitive. -/
theorem assembled_pencil [IsDomain R] (A : Square R) (n v m c : Vec R) (x d δ D : R)
    (hd : d ≠ 0) (hD : d*D=x^2) (hm : d • m=x • n)
    (hv : Primitive v) (hnv : n ⬝ᵥ v = 0) (hnAv : n ⬝ᵥ A *ᵥ v = 0)
    (hδ : n ⬝ᵥ (A*A) *ᵥ v = δ) (hdiv : d ∣ δ^2)
    (hc : c ⬝ᵥ m = D) (hcop : IsCoprime D δ) :
    ∃ g : GL (Fin 3) R, (g.val * A * g.inv) 0 2 = 0 := by
  obtain ⟨B,hB⟩ := normalized_pencil A x d δ D hD
  let C := pencil A x (d*δ)
  let n' := m + δ • (n ᵥ* A)
  let v' := D • v + δ • (B *ᵥ v)
  have hrow : n ᵥ* C = d • n' := by
    simp only [C,pencil, vecMul_add, vecMul_smul, vecMul_one,n',smul_add,hm,smul_smul]
  have hcol : C.adjugate *ᵥ v = d • v' := by simp [C,hB,smul_mulVec,add_mulVec,v']
  obtain ⟨ht,htA⟩ := transport_flag A C n v (pencil_commute ..) hnv hnAv
  rw [hrow, hcol, smul_dotProduct, dotProduct_smul] at ht
  rw [hrow, hcol, mulVec_smul, smul_dotProduct, dotProduct_smul] at htA
  refine zero_of_flag A n' v' ?_ ?_ ?_ ?_
  · apply primitive_of_mod D δ hcop m _ c hc 2
    have htest := pencil_row_test A n v x (d*δ) hnAv
    rw [hrow, smul_dotProduct, hδ, smul_eq_mul] at htest
    have hh : n' ⬝ᵥ A *ᵥ v = δ^2 := mul_left_cancel₀ hd (by rw [htest]; ring)
    rw [← hh, dotProduct_comm]
    exact dot_mem_content _ _
  · obtain ⟨a,ha⟩ := hv
    apply primitive_of_mod D δ hcop (D•v) _ a (by simp [dotProduct_smul,ha]) 5
    have htest := pencil_col_test A n v x (d*δ) hnv hnAv
    rw [hcol, dotProduct_smul, hδ, smul_eq_mul] at htest
    have hh : n ⬝ᵥ v' = d*δ^3 := mul_left_cancel₀ hd (by rw [htest]; ring)
    obtain ⟨z,hz⟩ := hdiv
    have he : δ^5 = z*(n ⬝ᵥ v') := by rw [hh]; linear_combination δ^3*hz
    rw [he]
    exact (content v').mul_mem_left z (dot_mem_content n v')
  · simpa [smul_eq_mul, hd] using ht
  · simpa [smul_eq_mul, hd] using htA

end Mo362340

/-! ## A primitive cyclic vector gives a zero corner -/

open Matrix
namespace Mo362340
open Reduction

/-- Normalize both sides of the flag by the principal square of the content of v × Av. -/
theorem regular_zero (A : Square R) (v : Vec R) (hv : Primitive v)
    (hreg : (v ⨯₃ (A *ᵥ v)) ⬝ᵥ (A*A) *ᵥ v ≠ 0) :
    ∃ g : GL (Fin 3) R, (g.val * A * g.inv) 0 2 = 0 := by
  let := ring_domain
  let := finiteQuotients
  let n := v ⨯₃ (A *ᵥ v)
  let δ := n ⬝ᵥ (A*A) *ᵥ v
  have hδ : δ ≠ 0 := hreg
  let I := content n
  have hmem : δ ∈ I := by
    change n ⬝ᵥ (A*A) *ᵥ v ∈ content n
    rw [dotProduct_comm]
    exact dot_mem_content _ _
  obtain ⟨d,hd⟩ := ideal_square_principal I
  have hdiv : d ∣ δ^2 := by
    apply Ideal.mem_span_singleton.mp
    rw [← hd,pow_two,pow_two]
    exact Ideal.mul_mem_mul hmem hmem
  have hd0 : d ≠ 0 := by rintro rfl; simp [hδ] at hdiv
  obtain ⟨G,hG,hGM⟩ := square_coordinates n d hd0 hd
  obtain ⟨c,hcop⟩ := gram_choice G δ hδ hGM
  let x := c ⬝ᵥ n
  let m := G *ᵥ c
  let D := c ⬝ᵥ m
  have hm : d • m = x • n := by
    funext i
    change d*(∑ j, G i j*c j) = (∑ j, c j*n j)*n i
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc d, hG]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hD : d*D=x^2 := by
    calc
      d*D = c ⬝ᵥ (d • m) := (dotProduct_smul d c m).symm
      _ = x^2 := by rw [hm,dotProduct_smul]; change x*x=x^2; ring
  have hnv : n ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact dot_self_cross ..
  have hnAv : n ⬝ᵥ A *ᵥ v = 0 := by rw [dotProduct_comm]; exact dot_cross_self ..
  exact assembled_pencil A n v m c x d δ D hd0 hD hm hv hnv hnAv rfl hdiv rfl hcop

end Mo362340

namespace Mo362340
open Matrix
variable {R : Type*} [CommRing R]

/-- A two-generator reduction of a row supplies an explicit completable kernel vector.
The identity on A is allowed to have a nonzero scalar denominator. -/
theorem flag_of_row_reduction [IsDomain R] (A : Matrix (Fin 3) (Fin 3) R)
    (f g h t s a b c l : R) (z : Vec R)
    (hc : c ≠ 0)
    (hA : c • A = Matrix.scalar (Fin 3) l + Matrix.vecMulVec z ![f,g,h])
    (hred : h = a * (f + t*h) + b * (g + s*h)) :
    ∃ m : GL (Fin 3) R, (m.val * A * m.inv) 0 2 = 0 := by
  let v : Vec R := ![-a,-b,1-a*t-b*s]
  let n : Vec R := ![1-a*t,-a*s,a]
  have hr : (![f,g,h] : Vec R) ⬝ᵥ v = 0 := by
    simp [v, dotProduct, Fin.sum_univ_succ]
    linear_combination hred
  have hn : Primitive n := by
    refine ⟨![1,0,t], ?_⟩
    simp [n, dotProduct, Fin.sum_univ_succ] <;> ring
  have hv : Primitive v := by
    refine ⟨![-t,-s,1], ?_⟩
    simp [v, dotProduct, Fin.sum_univ_succ] <;> ring
  have hnv : n ⬝ᵥ v = 0 := by
    simp [n, v, dotProduct, Fin.sum_univ_succ] <;> ring
  apply zero_of_flag A n v hn hv hnv
  apply (mul_eq_zero.mp _).resolve_left hc
  change c • (n ⬝ᵥ A *ᵥ v) = 0
  rw [← dotProduct_smul, ← smul_mulVec, hA, add_mulVec, vecMulVec_mulVec, hr]
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ,
    n, v, mul_comm] <;> ring

end Mo362340

open Matrix
namespace Mo362340
variable {R : Type*} [CommRing R] [IsDomain R]

def planeK (A : Matrix (Fin 3) (Fin 3) R) (x y : R) : R :=
  let v : Vec R := ![x,0,y]
  (v ⨯₃ (A *ᵥ v)) ⬝ᵥ ((A * A) *ᵥ v)

theorem four_columns [CharZero R] (A : Matrix (Fin 3) (Fin 3) R)
    (hk : ∀ v : Vec R, Primitive v → (v ⨯₃ (A *ᵥ v)) ⬝ᵥ ((A*A) *ᵥ v) = 0)
    (hf : A 1 0 ≠ 0) :
    ∃ f g h c l : R, ∃ z : Vec R, f ≠ 0 ∧ c ≠ 0 ∧
      c • A = Matrix.scalar (Fin 3) l + Matrix.vecMulVec z ![f,g,h] := by
  let a := A 0 0
  let b := A 0 1
  let c := A 0 2
  let f := A 1 0
  let g := A 1 1
  let h := A 1 2
  let p := A 2 0
  let q := A 2 1
  let r := A 2 2
  let e := f*r-p*h
  let E := a*f*h-c*f^2-f*h*r+h^2*p
  let k3 := f^2*q-f*g*p+f*p*r-h*p^2
  let k2 := a*f*g-a*f*r+2*a*h*p-b*f^2-c*f*p-f*g*r+2*f*h*q+f*r^2-g*h*p-h*p*r
  let k1 := -a^2*h+a*c*f+a*g*h+a*h*r-2*b*f*h+c*f*g-2*c*f*r+c*h*p-g*h*r+h^2*q
  let k0 := -a*c*h-b*h^2+c^2*f+c*g*h
  have poly (x y : R) : planeK A x y = k3*x^3+k2*x^2*y+k1*x*y^2+k0*y^3 := by
    simp [planeK, crossProduct, dotProduct, mulVec, mul_apply, Fin.sum_univ_succ,
      k3,k2,k1,k0,a,b,c,f,g,h,p,q,r] <;> ring
  have h3 : planeK A 1 0 = 0 := hk _ ⟨![1,0,0],by simp [dotProduct,Fin.sum_univ_succ]⟩
  have hh (x : R) : planeK A x 1 = 0 :=
    hk _ ⟨![0,0,1],by simp [dotProduct,Fin.sum_univ_succ]⟩
  have h0 := hh 0
  have hp := hh 1
  have hm := hh (-1)
  rw [poly] at h3 h0 hp hm
  have z3 : k3 = 0 := by linear_combination h3
  have z0 : k0 = 0 := by linear_combination h0
  have z2 : k2 = 0 := by
    apply (mul_eq_zero.mp (show (2:R)*k2=0 by linear_combination hp+hm-2*h0)).resolve_left
    exact two_ne_zero
  have z1 : k1 = 0 := by linear_combination hp-z3-z2-z0
  have hE : E = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    calc E^2 = k3*(-h)^3+k2*(-h)^2*f+k1*(-h)*f^2+k0*f^3 := by
           dsimp [E,k3,k2,k1,k0]; ring
         _ = 0 := by simp [z3,z2,z1,z0]
  refine ⟨f^2,f*g-e,f*h,f^3,f^2*e,![f*a-e,f^2,f*p],
    pow_ne_zero 2 hf, pow_ne_zero 3 hf, ?_⟩
  have h01 : f^3*b-(f*a-e)*(f*g-e) = -f*k2+2*h*k3+p*E := by
    dsimp [e,k2,k3,E]; ring
  have h02 : f^3*c-(f*a-e)*(f*h) = -f*E := by dsimp [e,E]; ring
  have h21 : f^3*q-(f*p)*(f*g-e) = f*k3 := by dsimp [e,k3]; ring
  rw [z2,z3,hE] at h01
  rw [hE] at h02
  rw [z3] at h21
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.vecMulVec, smul_eq_mul] <;>
    first | change f^3 * b = _; linear_combination h01
          | change f^3 * c = _; linear_combination h02
          | change f^3 * q = _; linear_combination h21
          | dsimp [e,f,a,g,h,p,r]; ring

end Mo362340

namespace Mo362340
open Reduction

theorem row_crt (f g h : R) (hf : f ≠ 0) :
    ∃ s a b : R, h = a*f+b*(g+s*h) := by
  classical
  let := ring_domain
  let := finiteQuotients
  let n : Fin 3 → R := ![f,g,h]
  let I := Ideal.span (Set.range n)
  obtain ⟨d,hd⟩ := ideal_square_principal I
  have hfI : f ∈ I := Ideal.subset_span ⟨0,rfl⟩
  have hf2 : f*f ∈ Ideal.span {d} := by
    rw [←hd,pow_two]; exact Ideal.mul_mem_mul hfI hfI
  have hd0 : d ≠ 0 := by rintro rfl; simpa [hf] using hf2
  obtain ⟨G,hG,hex⟩ := square_coordinates n d hd0 hd
  let F := G 0 0
  let U := G 1 1
  let V := G 1 2
  let W := G 2 2
  let H := G 0 2
  have hF : d*F=f*f := hG 0 0
  have hU : d*U=g*g := hG 1 1
  have hV : d*V=g*h := hG 1 2
  have hW : d*W=h*h := hG 2 2
  have hH : d*H=f*h := hG 0 2
  have hF0 : F ≠ 0 := by intro hz; rw [hz,mul_zero] at hF; exact mul_ne_zero hf hf hF.symm
  have hVW : V^2=U*W := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
    calc d^2*V^2 = (d*V)^2 := by ring
         _ = (d*U)*(d*W) := by rw [hV,hU,hW]; ring
         _ = _ := by ring
  let S := {M : Ideal R | F ∈ M ∧ M.IsMaximal}
  have hS : S.Finite := (Ring.HasFiniteQuotients.finite_setOfPred_mem F hF0).subset
    (fun _ z => z.1)
  let := hS.fintype
  have hp : Pairwise (fun m k : S => IsCoprime m.val k.val) := by
    intro m k hmk
    have := m.property.2
    have := k.property.2
    exact Ideal.isCoprime_of_isMaximal (Subtype.coe_injective.ne hmk)
  obtain ⟨s,hs⟩ := Ideal.pi_quotient_surjective hp
    (fun m : S => Ideal.Quotient.mk m.val (if U ∈ m.val then 1 else 0))
  let T := U+2*s*V+s^2*W
  have hFT : IsCoprime F T := by
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
    by_contra bad
    obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ bad
    have hFM : F ∈ M := (Ideal.span_singleton_le_iff_mem M).mp (le_sup_left.trans hle)
    have hTM : T ∈ M := (Ideal.span_singleton_le_iff_mem M).mp (le_sup_right.trans hle)
    let m : S := ⟨M,hFM,hM⟩
    let q := Ideal.Quotient.mk M
    have ht : q T = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hTM
    have hsq : q s = q (if U ∈ M then 1 else 0) := hs m
    by_cases hu : U ∈ M
    · have hv : V ∈ M := hM.isPrime.mem_of_pow_mem 2 (hVW ▸ M.mul_mem_right _ hu)
      have hqu : q U = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
      have hqv : q V = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
      simp [hu] at hsq
      have hw : W ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp (by
        simpa [T,map_add,map_mul,map_pow,hqu,hqv,hsq] using ht : q W = 0)
      obtain ⟨i,hi⟩ := hex M hM
      fin_cases i
      · exact hi hFM
      · exact hi hu
      · exact hi hw
    · simp [hu] at hsq
      exact hu (Ideal.Quotient.eq_zero_iff_mem.mp (by
        simpa [T,map_add,map_mul,map_pow,hsq] using ht : q U = 0))
  obtain ⟨u,v,huv⟩ := hFT
  have hfH : F*h = H*f := by
    apply mul_left_cancel₀ hd0
    rw [← mul_assoc, hF, ← mul_assoc, hH]; ring
  have hTh : T*h = (V+s*W)*(g+s*h) := by
    apply mul_left_cancel₀ hd0
    dsimp [T]
    linear_combination h*hU+(s*h-g)*hV-s*g*hW
  refine ⟨s,u*H,v*(V+s*W),?_⟩
  calc h = (u*F+v*T)*h := by rw [huv,one_mul]
       _ = _ := by linear_combination u*hfH+v*hTh

end Mo362340

namespace Mo362340
open Reduction Matrix

theorem nonregular_zero (A : Matrix (Fin 3) (Fin 3) R)
    (hk : ∀ v : Vec R, Primitive v → (v ⨯₃ (A *ᵥ v)) ⬝ᵥ ((A*A) *ᵥ v) = 0) :
    ∃ m : GL (Fin 3) R, (m.val*A*m.inv) 0 2 = 0 := by
  let := ring_domain
  by_cases hf : A 1 0 = 0
  · apply zero_of_flag A ![0,1,0] ![1,0,0]
    · exact ⟨![0,1,0],by simp [dotProduct,Fin.sum_univ_succ]⟩
    · exact ⟨![1,0,0],by simp [dotProduct,Fin.sum_univ_succ]⟩
    · simp [dotProduct,Fin.sum_univ_succ]
    · simpa [dotProduct,mulVec,Fin.sum_univ_succ] using hf
  obtain ⟨f,g,h,c,l,z,hf0,hc,hA⟩ := four_columns A hk hf
  obtain ⟨s,a,b,hab⟩ := row_crt f g h hf0
  exact flag_of_row_reduction A f g h 0 s a b c l z hc hA (by simpa using hab)
end Mo362340

open Matrix Mo362340 Mo362340.Reduction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362340.main) := by
  rintro ⟨A, hA⟩
  suffices ∃ g : GL (Fin 3) R, (g.val * A * g.inv) 0 2 = 0 by
    obtain ⟨g, hg⟩ := this
    exact hA g hg
  by_cases h : ∀ v : Vec R, Primitive v → (v ⨯₃ (A *ᵥ v)) ⬝ᵥ (A*A) *ᵥ v = 0
  · exact nonregular_zero A h
  · push Not at h
    obtain ⟨v, hv, hreg⟩ := h
    exact regular_zero A v hv hreg
