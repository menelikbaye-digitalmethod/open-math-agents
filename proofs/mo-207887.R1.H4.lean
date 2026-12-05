import OMAReductions.R_mo_207887_R1

/-!
# Permutation words on nilpotent groups

For a central c, replacing the unknown z by z*c adds the factor c^d
to the value of the word, where d is the signed exponent of the unknown.
Induction through the central quotient lifts both injectivity and
surjectivity whenever the power map g ↦ g^d has a uniform inverse power.
Coprimality with group order suffices in finite nilpotent groups.
Universally over all nilpotent groups the exact condition is d = 1 or -1.
Credit @Oceanswave
-/
namespace WordNilpotent
open OMA.S_mo_207887

def exponent (w : FreeGroup (Fin 3)) : ℤ :=
  (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd

private theorem eval_mul {G : Type} [Group G] (w v : FreeGroup (Fin 3)) (a b c : G) :
    eval (w*v) a b c=eval w a b c*eval v a b c := map_mul _ _ _
private theorem eval_inv {G : Type} [Group G] (w : FreeGroup (Fin 3)) (a b c : G) :
    eval w⁻¹ a b c=(eval w a b c)⁻¹ := map_inv _ _
private theorem exp_add (w v : FreeGroup (Fin 3)) : exponent (w*v)=exponent w+exponent v :=
  congrArg Multiplicative.toAdd (eval_mul ..)
private theorem exp_neg (w : FreeGroup (Fin 3)) : exponent w⁻¹= -exponent w :=
  congrArg Multiplicative.toAdd (eval_inv ..)

private theorem twist {G : Type} [Group G] (a b x c : G) (central : c∈Subgroup.center G)
    (w : FreeGroup (Fin 3)) : eval w a b (x*c)=eval w a b x*c^(exponent w) := by
  have center (y : G) (n : ℤ) : Commute y (c^n) :=
    (show Commute y c from Subgroup.mem_center_iff.mp central y).zpow_right n
  induction w using FreeGroup.induction_on with
  | C1 => simp [eval,exponent]
  | of j => fin_cases j <;> simp [eval,exponent]
  | inv_of j ih =>
    rw [eval_inv,eval_inv,exp_neg,ih,mul_inv_rev,zpow_neg]
    exact (center _ _).inv_right.symm.eq
  | mul u v hu hv =>
    rw [eval_mul,eval_mul,exp_add,zpow_add,hu,hv]
    calc _ = eval u a b x*(c^exponent u*eval v a b x)*c^exponent v := by group
         _ = _ := by rw [(center _ _).symm.eq]; group

private theorem map_eval {F G : Type} [Group F] [Group G] (π : F →* G)
    (w : FreeGroup (Fin 3)) (a b t : F) :
    π (eval w a b t)=eval w (π a) (π b) (π t) := by
  have h : π.comp (FreeGroup.lift ![a,b,t]) = FreeGroup.lift ![π a,π b,π t] := by
    apply FreeGroup.ext_hom
    intro i;fin_cases i <;> simp
  exact DFunLike.congr_fun h w

/-- On a nilpotent group a word gives a permutation in its last variable
whenever that variable's total exponent has a uniform inverse as a power map. -/
theorem word_bijective (w : FreeGroup (Fin 3)) (e : ℤ) (G : Type) [Group G] [Group.IsNilpotent G]
    (power : ∀ g : G, g^(exponent w*e)=g) (x y : G) : Function.Bijective (eval w x y) := by
  revert x y
  revert power
  apply Group.nilpotent_center_quotient_ind G
    (P := fun G _ _ => (∀ g : G, g^(exponent w*e)=g) → ∀ x y : G, Function.Bijective (eval w x y))
  · intro G inst trivial _ _ _
    exact ⟨fun _ _ _ => Subsingleton.elim ..,fun z => ⟨z,Subsingleton.elim ..⟩⟩
  · intro G inst nil ih power x y
    let π := QuotientGroup.mk' (Subgroup.center G)
    have qpower (a : G ⧸ Subgroup.center G) : a^(exponent w*e)=a := by
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ a
      simpa only [map_zpow] using congrArg π (power b)
    have bij := ih qpower (π x) (π y)
    constructor
    · intro a b eq
      have image : π a=π b := bij.1 (by simpa only [←map_eval] using congrArg π eq)
      let c := a⁻¹*b
      have cent : c∈Subgroup.center G := (QuotientGroup.eq_one_iff _).mp
        (show π c=1 by simp [c,image])
      have t := twist x y a c cent w
      have ac : a*c=b := by simp [c]
      rw [ac,←eq] at t
      have kill : c^(exponent w)=1 := mul_left_cancel (by simpa using t.symm :
        eval w x y a*c^exponent w=eval w x y a*1)
      have cn : c=1 := by
        rw [←power c,zpow_mul,kill,one_zpow]
      simpa [cn] using ac
    · intro z
      obtain ⟨t,ht⟩ := bij.2 (π z)
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ t
      let f := eval w x y a
      have eq : π f=π z := (map_eval π w x y a).trans ht
      let c := f⁻¹*z
      have cent : c∈Subgroup.center G := (QuotientGroup.eq_one_iff _).mp
        (show π c=1 by simp [c,eq])
      refine ⟨a*c^e,?_⟩
      rw [twist _ _ _ _ ((Subgroup.center G).zpow_mem cent e),←zpow_mul,mul_comm e,power c]
      change f*(f⁻¹*z)=z
      group

end WordNilpotent

theorem OMA.solution : OMA.R_mo_207887_R1.H4 := WordNilpotent.word_bijective
