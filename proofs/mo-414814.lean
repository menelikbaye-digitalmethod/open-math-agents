import OMAStatements.S_mo_414814

noncomputable section

namespace PeriodsProof

open OMA.S_mo_414814 IsCyclotomicExtension Polynomial Module
open scoped BigOperators Cyclotomic

abbrev A := Ambient
local instance cyc : IsCyclotomicExtension {(17:ℕ)} ℚ A := CyclotomicField.isCyclotomicExtension 17 ℚ
abbrev z : A := zeta 17 ℚ A
lemma hz : IsPrimitiveRoot z 17 := zeta_spec 17 ℚ A
lemma irr : Irreducible (cyclotomic 17 ℚ) := cyclotomic.irreducible_rat (n := 17) (by decide)
def gal : (A ≃ₐ[ℚ] A) ≃* (ZMod 17)ˣ := autEquivPow A irr
def negAut : A ≃ₐ[ℚ] A := gal.symm (-1)
def three : (ZMod 17)ˣ := ZMod.unitOfCoprime 3 (by decide)
def H := Subgroup.zpowers negAut
def L := IntermediateField.fixedField H

def power (i : ZMod 17) : A := z^i.val
def c (i : ZMod 17) : A := power i + power (-i)

lemma power_cast (k : ℕ) : power (k:ZMod 17) = z^k := by
  rw [power,ZMod.val_natCast]
  exact (congrArg (fun n => z^(k%n)) hz.eq_orderOf).trans (pow_mod_orderOf z k)
lemma power_add (i j : ZMod 17) : power (i+j) = power i * power j := by
  rw [← ZMod.natCast_zmod_val i,← ZMod.natCast_zmod_val j,← Nat.cast_add]
  rw [power_cast,power_cast,power_cast,pow_add]

lemma action (g : (ZMod 17)ˣ) (i : ZMod 17) : gal.symm g (power i) = power (g.val*i) := by
  have h := hz.autToPow_spec ℚ (gal.symm g)
  change z ^ ((gal (gal.symm g) : (ZMod 17)ˣ) : ZMod 17).val = _ at h
  rw [gal.apply_symm_apply] at h
  rw [power,map_pow,← h,← pow_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val g.val,← ZMod.natCast_zmod_val i,← Nat.cast_mul,power_cast]

lemma action_c (g : (ZMod 17)ˣ) (i : ZMod 17) : gal.symm g (c i) = c (g.val*i) := by
  rw [c,map_add,action,action,mul_neg,c]

lemma neg_c (i : ZMod 17) : c (-i) = c i := by simp [c,add_comm]
lemma cmul (i j : ZMod 17) : c i*c j = c (i+j)+c (i-j) := by
  simp only [c,sub_eq_add_neg,neg_add,neg_neg,power_add]
  ring

lemma mem (i : ZMod 17) : c i ∈ L := by
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro g hg
  have hfix : negAut ∈ MulAction.stabilizer (A ≃ₐ[ℚ] A) (c i) := by
    change gal.symm (-1) (c i) = c i
    rw [action_c]
    simpa using neg_c i
  exact (Subgroup.zpowers_le.mpr hfix) hg

def elt (i : ZMod 17) : L := ⟨c i,mem i⟩

instance normalH : H.Normal where
  conj_mem x hx g := by
    have comm : g*x = x*g := gal.injective (by simp [mul_comm])
    simpa [comm,mul_assoc] using hx

local instance galA : IsGalois ℚ A := IsCyclotomicExtension.isGalois {17} ℚ A
instance galoisL : IsGalois ℚ L := IsGalois.of_fixedField_normal_subgroup H
lemma dimA : finrank ℚ A = 16 := by
  rw [IsCyclotomicExtension.finrank A irr]
  decide
lemma dimL : finrank ℚ L = 8 := by
  have hn : orderOf negAut = 2 := by
    apply orderOf_eq_prime
    · apply gal.injective
      simp [negAut]
    · intro h
      have h' := congrArg (fun g => ((gal g : (ZMod 17)ˣ) : ZMod 17)) h
      have hh : (-1 : ZMod 17) = 1 := by simpa [negAut] using h'
      exact (by decide : (-1 : ZMod 17) ≠ 1) hh
  have hf : finrank L A = 2 := (IntermediateField.finrank_fixedField_eq_card H).trans ((Nat.card_zpowers _).trans hn)
  have ht := finrank_mul_finrank ℚ L A
  rw [hf,dimA] at ht
  omega

lemma independent : LinearIndependent ℚ (fun i : Fin 8 => elt (index i)) := by
  classical
  let p := hz.powerBasis ℚ
  have dp : p.dim = 16 := p.finrank.symm.trans dimA
  let lo := fun i : Fin 8 => (⟨i.val,by rw [dp]; omega⟩ : Fin p.dim)
  let hi := fun i : Fin 8 => (⟨15-i.val,by rw [dp]; omega⟩ : Fin p.dim)
  have e (i : Fin 8) : c (index i) = z*(p.basis (lo i)+p.basis (hi i)) := by
    simp only [p.basis_eq_pow,lo,hi]
    rw [show p.gen = z from hz.powerBasis_gen ℚ]
    have hneg : -(index i) = ((16-i.val:ℕ):ZMod 17) := by
      fin_cases i <;> decide
    change power (index i) + power (-index i) = _
    rw [hneg,power_cast]
    rw [show index i = ((i.val+1:ℕ):ZMod 17) by simp [index],power_cast]
    change z^(i.val+1)+z^(16-i.val) = z*(z^i.val+z^(15-i.val))
    rw [show 16-i.val = (15-i.val)+1 by omega,pow_succ,pow_succ]
    ring
  apply Fintype.linearIndependent_iff.mpr
  intro b h j
  have h' := congrArg (fun v : L => (v:A)) h
  change ((∑ i : Fin 8, b i • elt (index i) : L):A) = 0 at h'
  push_cast at h'
  change ∑ i : Fin 8, b i • c (index i) = 0 at h'
  have factor (i : Fin 8) : b i • c (index i) = z * (b i • (p.basis (lo i)+p.basis (hi i))) := by
    rw [e]
    exact (map_rat_smul (AddMonoidHom.mulLeft z) (b i) _).symm
  simp only [factor] at h'
  rw [← Finset.mul_sum] at h'
  have hz0 := hz.ne_zero (by decide : 17 ≠ 0)
  have hsum := (mul_eq_zero.mp h').resolve_left hz0
  let R := p.basis.coord (lo j)
  have coeff := congrArg R hsum
  have diff (i : Fin 8) : hi i ≠ lo j := fun h => by
    have := congrArg Fin.val h
    dsimp [hi,lo] at this
    omega
  have inj : Function.Injective lo := fun _ _ h => Fin.ext (congrArg (fun v : Fin p.dim => v.val) h)
  rw [map_sum,map_zero] at coeff
  have term (i : Fin 8) : R (b i • (p.basis (lo i)+p.basis (hi i))) = if j=i then b i else 0 := by
    change (p.basis.coord (lo j)) (b i • (p.basis (lo i)+p.basis (hi i))) = _
    rw [map_smul,map_add]
    simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    simp [diff,inj.eq_iff,eq_comm]
  simpa only [term,Finset.sum_ite_eq,Finset.mem_univ,if_true] using coeff

def sigma := AlgEquiv.restrictNormalHom L (gal.symm three)

lemma sigma_elt (i : ZMod 17) : sigma (elt i) = elt (3*i) := by
  apply Subtype.ext
  exact ((gal.symm three).restrictNormal_commutes L (elt i)).trans (action_c three i)

lemma generator (τ : L ≃ₐ[ℚ] L) : ∃ n : ℕ, τ = sigma^n := by
  obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective A τ
  have all : ∀ i : ZMod 17, i ≠ 0 → ∃ k : Fin 16, (3:ZMod 17)^k.val = i := by decide
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have nz : (gal g).val ≠ 0 := by
    intro h0
    have hh := (gal g).val_inv
    rw [h0,zero_mul] at hh
    exact (by decide : (0:ZMod 17) ≠ 1) hh
  obtain ⟨k,hk⟩ := all (gal g).val nz
  have h : g = (gal.symm three)^k.val := by
    apply gal.injective
    rw [map_pow,gal.apply_symm_apply]
    apply Units.ext
    exact hk.symm
  exact ⟨k.val,by rw [h,map_pow]; rfl⟩

lemma total : ∑ i : Fin 8, elt (index i) = -1 := by
  apply Subtype.ext
  push_cast
  have geo := hz.geom_sum_eq_zero (by decide : 1 < 17)
  change (∑ i : Fin 8, c (index i)) = -1
  simp only [Fin.sum_univ_eight,c,power,index] 
  change (z^1+z^16)+(z^2+z^15)+(z^3+z^14)+(z^4+z^13)+(z^5+z^12)+(z^6+z^11)+(z^7+z^10)+(z^8+z^9) = -1
  norm_num [Finset.sum_range_succ] at geo
  linear_combination geo

end PeriodsProof

end

open PeriodsProof OMA.S_mo_414814 Module in
theorem OMA.solution : type_of% @OMA.S_mo_414814.main := by
  classical
  let B := basisOfLinearIndependentOfCardEqFinrank independent
    (show Fintype.card (Fin 8) = finrank ℚ L by rw [Fintype.card_fin,dimL])
  have hB (i : Fin 8) : B i = elt (index i) := by
    change basisOfLinearIndependentOfCardEqFinrank _ _ i = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hm (i j) : elt i*elt j = elt (i+j)+elt (i-j) := Subtype.ext (cmul i j)
  refine ⟨L,galoisL,dimL,sigma,elt,B,generator,hB,?_,?_,?_,hm,sigma_elt,?_⟩
  · apply Subtype.ext
    change c 0 = 2
    simp [c,power]
    ring
  · simpa only [hB] using total
  · exact fun i => Subtype.ext (neg_c i)
  · intro b
    dsimp only
    rw [map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,map_rat_smul,hB,sigma_elt]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_smul_comm,hm]
