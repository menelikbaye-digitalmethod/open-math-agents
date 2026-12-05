import OMAStatements.S_mo_57324
open scoped BigOperators
open OMA.S_mo_57324
namespace OMA
lemma value_unique {F : Type*} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {x : I → AlgebraicClosure F} {z w : AlgebraicClosure F}
    (hz : hasValue n d x z) (hw : hasValue n d x w) : z = w := by
  obtain ⟨p,q,hpq,hq,hz⟩ := hz
  obtain ⟨s,t,hst,ht,hw⟩ := hw
  have he : p*t = s*q := by
    apply mul_right_cancel₀ hd
    calc
      p*t*d = (p*d)*t := by ring
      _ = (n*q)*t := by rw [hpq]
      _ = (n*t)*q := by ring
      _ = (s*d)*q := by rw [hst]
      _ = s*q*d := by ring
  have hv := congrArg (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x) he
  simp only [map_mul] at hv
  rw [hz, hw] at hv
  apply mul_right_cancel₀ (mul_ne_zero hq ht)
  calc
    z * (_ * _) = (z * _) * _ := by ring
    _ = (w * _) * _ := hv
    _ = w * (_ * _) := by ring
lemma value_perm {F : Type*} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {g : G} (hg : fixesFraction n d g) {x : I → AlgebraicClosure F} {z : AlgebraicClosure F}
    (hz : hasValue n d (x ∘ g) z) : hasValue n d x z := by
  obtain ⟨p,q,hpq,hq,hz⟩ := hz
  let R := MvPolynomial.rename (fun i => g i) (R := F)
  have hrd : R d ≠ 0 := (MvPolynomial.rename_injective _ g.injective).ne hd
  have hh : R n * R q = R p * R d := by simpa only [map_mul] using congrArg R hpq
  refine ⟨R p, R q, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hrd
    change R n * d = n * R d at hg
    calc
      n * R q * R d = (n * R d) * R q := by ring
      _ = (R n * d) * R q := by rw [hg]
      _ = (R n * R q) * d := by ring
      _ = (R p * R d) * d := by rw [hh]
      _ = R p * d * R d := by ring
  · simpa only [R, MvPolynomial.eval₂Hom_rename] using hq
  · simpa only [R, MvPolynomial.eval₂Hom_rename] using hz
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_57324.main := by
  rintro ⟨F, hF, n,d,H,r,T,hd,hfix,hiso,htrans,hcos,hcover,hT⟩
  let a : I → F := fun i => if i = 0 then 1 else 0
  let P : Polynomial F := rootPoly 1 a
  have hdeg : P.natDegree = 6 := by
    dsimp [P, rootPoly]
    simp only [Polynomial.C_1, one_mul]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have hlc : P.leadingCoeff = 1 := by
    change (rootPoly 1 a).Monic
    dsimp [rootPoly]
    simp only [Polynomial.C_1, one_mul]
    exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  let ι := algebraMap F (AlgebraicClosure F)
  let A : I → AlgebraicClosure F := fun i => if i = 0 then 1 else 0
  have hmap : P.map ι = rootPoly (ι P.leadingCoeff) A := by
    rw [hlc]
    simp [P, rootPoly, a, A, Polynomial.map_prod, apply_ite]
  obtain ⟨hTd,hTT,hbdata⟩ := hT P hdeg
  obtain ⟨b,hb,hTb⟩ := hbdata A hmap
  have hv (i : I) : hasValue n d A (b i) := by
    obtain ⟨h,hh⟩ := htrans ((r i)⁻¹ 0) 0
    have he : (fun j => A (r i j)) = A ∘ (h : G) := by
      funext j
      have hi : r i j = 0 ↔ j = (r i)⁻¹ 0 := by simp [Equiv.eq_symm_apply]
      have hj : (h : G) j = 0 ↔ j = (r i)⁻¹ 0 := by
        constructor
        · intro hj
          exact (h : G).injective (hj.trans hh.symm)
        · rintro rfl
          exact hh
      simp only [A, Function.comp_apply, hi, hj]
    apply OMA.value_perm hd ((hfix h).mp h.property)
    rw [← he]
    exact hb i
  have hbc : b = fun _ => b 0 := by
    funext i
    exact OMA.value_unique hd (hv i) (hv 0)
  rw [hbc] at hTb
  obtain ⟨_,hTT',hc⟩ := hT (T P) hTd
  obtain ⟨c,hc,hPc⟩ := hc (fun _ => b 0) hTb
  have hcc : c = fun _ => c 0 := by
    funext i
    exact OMA.value_unique hd (hc i) (hc 0)
  rw [hTT, hcc, hlc] at hPc
  have hzero : (P.map ι).eval 0 = 0 := by
    rw [hmap]
    simp [rootPoly, A, Fin.prod_univ_succ]
  have hone : (P.map ι).eval 1 = 0 := by
    rw [hmap]
    simp [rootPoly, A, Fin.prod_univ_succ]
  rw [hPc] at hzero hone
  simp [rootPoly] at hzero hone
  have hz : c 0 = 0 := by simpa using hzero
  simp [hz] at hone
