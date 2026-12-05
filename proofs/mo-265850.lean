import OMAStatements.S_mo_265850

namespace OMA.Mo265850

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]

def pack (b : G → G → V) (h1 : ∀ x y z, b (x+y) z = b x z+b y z)
    (h2 : ∀ x y z, b x (y+z) = b x y+b x z) : G →+ G →+ V :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (b x) (h2 x)) (by
    intro x y; ext z; exact h1 x y z)

theorem triangular [Finite G] (B : G →+ G →+ V) (ha : ∀ t, B t t = 0)
    (hs : ∀ x y, B x y = -B y x) :
    ∃ S : G →+ G →+ V, ∀ x y, B x y = S x y-S y x := by
  classical
  obtain ⟨ι,inst,d,_,⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  letI : Fintype ι := inst
  let e : G ≃+ ((i : ι) → ZMod (d i)) := e₀.trans (DirectSum.addEquivProd _)
  let inc (i : ι) : ZMod (d i) →+ G :=
    e.symm.toAddMonoidHom.comp (AddMonoidHom.single (fun i => ZMod (d i)) i)
  let pr (i : ι) : G →+ G := (inc i).comp ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom)
  have decomp (x : G) : ∑ i, pr i x = x := by
    apply e.injective
    rw [map_sum]
    ext j
    simp [pr,inc,Finset.sum_apply]
  have diag (x y : G) (i : ι) : B (pr i x) (pr i y) = 0 := by
    obtain ⟨a,hea⟩ := ZMod.intCast_surjective (e x i)
    obtain ⟨b,heb⟩ := ZMod.intCast_surjective (e y i)
    change B (inc i (e x i)) (inc i (e y i)) = 0
    have ex : e x i = a • (1 : ZMod (d i)) := by simpa using hea.symm
    have ey : e y i = b • (1 : ZMod (d i)) := by simpa using heb.symm
    rw [ex,ey]
    simp only [map_zsmul,AddMonoidHom.zsmul_apply,ha,smul_zero]
  let ord := Fintype.equivFin ι
  let sig (x y : G) := ∑ i : ι, ∑ j : ι, if ord i < ord j then B (pr i x) (pr j y) else 0
  have h1 (x y z : G) : sig (x+y) z = sig x z + sig y z := by
    simp [sig,map_add,ite_add_zero,← Finset.sum_add_distrib]
  have h2 (x y z : G) : sig x (y+z) = sig x y + sig x z := by
    simp [sig,map_add,ite_add_zero,← Finset.sum_add_distrib]
  refine ⟨pack sig h1 h2,fun x y => ?_⟩
  change B x y = sig x y - sig y x
  have expand : B x y = ∑ i, ∑ j, B (pr i x) (pr j y) := by
    conv_lhs => rw [← decomp x,← decomp y]
    simp only [map_sum,AddMonoidHom.finsetSum_apply]
    exact Finset.sum_comm
  rw [expand]
  unfold sig
  nth_rw 3 [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  rcases lt_trichotomy (ord i) (ord j) with hl|he|hg
  · simp [hl,not_lt_of_ge hl.le]
  · have h := ord.injective he
    subst j; simp [diag]
  · simp [hg,not_lt_of_ge hg.le,hs (pr i x) (pr j y)]

def periods (B : G →+ G →+ V) : AddSubgroup G where
  carrier := {t | ∀ x, B (x+t) (x+t) = B x x}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb x; rw [← add_assoc,hb,ha]
  neg_mem' := by
    intro t ht x
    have h := ht (x + -t)
    simpa using h.symm

theorem remainder (T : AddSubgroup G) :
    ∃ ρ : G → T, ρ 0 = 0 ∧ ∀ x (t : T), ρ (x+(t:G)) = ρ x+t := by
  classical
  let π := QuotientAddGroup.mk' T
  have sur : Function.Surjective π := QuotientAddGroup.mk_surjective
  let sec := Function.surjInv sur
  have inv (q) : π (sec q) = q := Function.rightInverse_surjInv sur q
  let r (x : G) : T := ⟨x-sec (π x),by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π (x-sec (π x)) = 0
    rw [map_sub,inv,sub_self]⟩
  refine ⟨fun x => r x-r 0,sub_self _,fun x t => ?_⟩
  have ht : π (t:G) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr t.property
  apply Subtype.ext
  change (x+(t:G)-sec (π (x+t)))-(r 0:G) = (x-sec (π x)-(r 0:G))+(t:G)
  rw [map_add,ht,add_zero]; abel

theorem relative [Finite G] (B : G →+ G →+ V) :
    ∃ K : G → G → V,
    (∀ x y z, x ∈ periods B ∨ y ∈ periods B ∨ z ∈ periods B →
      K x y + K (x+y) z = K y z + K x (y+z)) ∧
    (∀ x y, x ∈ periods B ∨ y ∈ periods B → B x y = K x y - K y x) := by
  let T := periods B
  have diag (t : T) : B (t:G) (t:G) = 0 := by simpa using t.property 0
  have anti (t : T) (g : G) : B (t:G) g = -B g (t:G) := by
    have h := t.property g
    simp only [map_add,AddMonoidHom.add_apply,diag] at h
    abel_nf at h ⊢
    grind
  let Bt := pack (fun (t s : T) => B (t:G) (s:G))
    (by intros; simp) (by intros; simp)
  obtain ⟨S,sk⟩ := triangular Bt diag (fun x y => anti x y)
  have sk' (u v : T) : B (u:G) (v:G) = S u v - S v u := sk u v
  obtain ⟨ρ,h0,shift⟩ := remainder T
  have rt (t : T) : ρ (t:G) = t := by simpa [h0] using shift 0 t
  let K (x y : G) := B x (ρ y : G) + S (ρ y) (ρ x) +
    S (ρ x+ρ y) (ρ (x+y)-ρ x-ρ y)
  have skK (x : G) (t : T) : B x (t:G) = K x t - K t x := by
    simp only [K,rt,shift,add_comm (t:G) x,add_sub_cancel_left,sub_self,map_zero,
      add_zero,sk' t (ρ x),map_add,map_sub,AddMonoidHom.add_apply]
    abel
  refine ⟨K,?_,?_⟩
  · intro x y z h
    rcases h with hx|hy|hz
    · let t : T := ⟨x,hx⟩
      change K (t:G) y + K ((t:G)+y) z = K y z + K (t:G) (y+z)
      simp only [K,add_comm (t:G) y,add_comm (t:G) (y+z),
        show y+(t:G)+z = (y+z)+(t:G) by abel,shift,rt,map_add,map_sub,
        AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddSubgroup.coe_add,sk' t]
      abel
    · let t : T := ⟨y,hy⟩
      change K x (t:G) + K (x+(t:G)) z = K (t:G) z + K x ((t:G)+z)
      simp only [K,add_comm (t:G) z,show x+(t:G)+z = (x+z)+(t:G) by abel,
        show x+(z+(t:G))=(x+z)+(t:G) by abel,shift,rt,map_add,map_sub,
        AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddSubgroup.coe_add]
      abel
    · let t : T := ⟨z,hz⟩
      change K x y + K (x+y) (t:G) = K y (t:G) + K x (y+(t:G))
      simp only [K,← add_assoc x y (t:G),shift,rt,map_add,map_sub,
        AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddSubgroup.coe_add]
      abel
  · intro x y h
    rcases h with hx|hy
    · let t : T := ⟨x,hx⟩
      change B (t:G) y = K t y - K y t
      rw [anti t y,skK y t]; abel
    · exact skK x ⟨y,hy⟩

end OMA.Mo265850

open OMA.Mo265850

theorem OMA.solution : type_of% @OMA.S_mo_265850.main := by
  intro G _ _ Ω h₁ h₂
  let B := pack (fun x y => Additive.ofMul (Ω x y))
    (fun x y z => congrArg Additive.ofMul (h₁ x y z))
    (fun x y z => congrArg Additive.ofMul (h₂ x y z))
  obtain ⟨K,hk,hs⟩ := relative B
  refine ⟨fun x y => (K x y).toMul,?_,?_⟩
  · intro x y z h; exact congrArg Additive.toMul (hk x y z h)
  · intro x y h; exact congrArg Additive.toMul (hs x y h)
