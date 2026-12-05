import OMAStatements.S_mo_132133
import Mathlib
open OMA.S_mo_132133
namespace Ex132
private def D (A : Rep) (p : Plane) := A.act p - LinearMap.id
private theorem commD (A : Rep) (p q : Plane) (v : A.V) : D A p (D A q v) = D A q (D A p v) := by
  have h := congrArg (fun f : A.V →ₗ[ℚ] A.V => f v) ((A.add_act p q).symm.trans ((congrArg A.act (add_comm p q)).trans (A.add_act q p)))
  simp [D] at *
  rw [h]; abel
private theorem natD {A B : Rep} (f : Hom A B) (p : Plane) (v : A.V) : f.toLinearMap (D A p v) = D B p (f.toLinearMap v) := by simp [D, f.eqv]
private abbrev x : Plane := (1,0)
private abbrev y : Plane := (0,1)
private abbrev K : Rep where
  V := ℚ
  act := fun _ => LinearMap.id
  zero_act := rfl
  add_act := by intros; rfl
  regular := fun v l => ⟨MvPolynomial.C (l v), by simp⟩
private abbrev E := ExtSeq K K
private def Obs (S : E) (c : ℚ) := ∃ r u v, S.e.toLinearMap r = (1:ℚ) ∧ S.d.toLinearMap u = D S.R x r ∧ S.d.toLinearMap v = D S.R y r ∧ D S.L x v - D S.L y u = S.i.toLinearMap c
private theorem push {S T : E} (h : Arrow S T) {c} : Obs S c → Obs T c := by
  obtain ⟨f,g,hi,hd,he⟩ := h
  rintro ⟨r,u,v,hr,hu,hv,hc⟩
  refine ⟨g.toLinearMap r,f.toLinearMap u,f.toLinearMap v, (he r).trans hr, ?_, ?_, ?_⟩
  · rw [← hd,hu,natD]
  · rw [← hd,hv,natD]
  · rw [← natD,← natD,← map_sub,hc,hi]
private theorem liftKer (S : E) {r} (h : S.e.toLinearMap r = 0) : ∃ z, S.d.toLinearMap z = r := by
  change r ∈ LinearMap.range S.d.toLinearMap
  rw [S.exR]; exact h
private theorem vanish (S : E) {u} (h : S.d.toLinearMap u = 0) (p : Plane) : D S.L p u = 0 := by
  have hh : u ∈ LinearMap.range S.i.toLinearMap := by rw [S.exL]; exact h
  obtain ⟨z,rfl⟩ := hh
  rw [← natD]; simp [D,K]
private theorem uniqueObs (S : E) {a b} (ha : Obs S a) (hb : Obs S b) : a = b := by
  obtain ⟨r,u,v,hr,hu,hv,ha⟩ := ha
  obtain ⟨s,t,w,hs,ht,hw,hb⟩ := hb
  obtain ⟨z,hz⟩ := liftKer S (r := r-s) (by simp [hr,hs])
  have H (p : Plane) (U T : S.L.V) (hU : S.d.toLinearMap U = D S.R p r) (hT : S.d.toLinearMap T = D S.R p s) (q : Plane) := vanish S (u := U-T-D S.L p z) (by simp [natD,hU,hT,hz]) q
  have h₁ := H y v w hv hw x
  have h₂ := H x u t hu ht y
  simp only [map_sub, sub_eq_zero] at h₁ h₂
  rw [commD S.L x y,← h₂] at h₁
  apply S.inj
  rw [← ha,← hb]
  linear_combination (norm := abel) h₁
private theorem allObs (S : E) : ∃ c, Obs S c := by
  obtain ⟨r,hr⟩ := S.surj (1:ℚ)
  have H (p : Plane) : S.e.toLinearMap (D S.R p r) = 0 := by rw [natD]; simp [D,K]
  obtain ⟨u,hu⟩ := liftKer S (H x)
  obtain ⟨v,hv⟩ := liftKer S (H y)
  have h : D S.L x v - D S.L y u ∈ LinearMap.ker S.d.toLinearMap := by
    change S.d.toLinearMap _ = 0
    simp [natD,hv,hu,commD S.R x y]
  rw [← S.exL] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,r,u,v,hr,hu,hv,hc.symm⟩
private abbrev shear (j : Fin 2) : Rep where
  V := ℚ × ℚ
  act := fun p => { toFun := fun v => (v.1 + (![p.1,p.2] j)*v.2,v.2), map_add' := by intros; ext <;> simp <;> ring, map_smul' := by intros; ext <;> simp <;> ring }
  zero_act := by apply LinearMap.ext; intro v; fin_cases j <;> simp
  add_act := by intro p q; apply LinearMap.ext; intro v; fin_cases j <;> simp <;> ring
  regular := by
    intro v l
    refine ⟨MvPolynomial.C (l v) + MvPolynomial.X j * MvPolynomial.C (v.2 * l (1,0)), ?_⟩
    intro p
    have H : (v.1 + ![p.1,p.2] j * v.2,v.2) = v + (![p.1,p.2] j * v.2) • ((1,0) : ℚ × ℚ) := by ext <;> simp
    change l (_,_) = _
    rw [H,map_add,map_smul]; simp; ring
private abbrev seq (j : Fin 2) : E where
  L := shear j
  R := shear 0
  i := { toLinearMap := LinearMap.inl ℚ ℚ ℚ, eqv := by intros; ext <;> simp [shear,K] }
  d := { toLinearMap := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ), eqv := by intros; ext <;> simp [shear] }
  e := { toLinearMap := LinearMap.snd ℚ ℚ ℚ, eqv := by intros; rfl }
  inj := fun _ _ h => congrArg Prod.fst h
  surj := fun z => ⟨(0,z),rfl⟩
  exL := by ext ⟨a,b⟩; change (∃ z : ℚ, (z,0) = (a,b)) ↔ ((b,0):ℚ × ℚ) = 0; simp [Prod.ext_iff,eq_comm]
  exR := by ext ⟨a,b⟩; change (∃ z : ℚ × ℚ, (z.2,0) = (a,b)) ↔ b = 0; simp [Prod.ext_iff,eq_comm]
private theorem inv {S T : E} (h : Relation.EqvGen Arrow S T) : Obs S 0 ↔ Obs T 0 := by
  induction h with
  | rel _ _ h =>
    refine ⟨push h,fun ht => ?_⟩
    obtain ⟨c,hc⟩ := allObs _
    exact (uniqueObs _ (push h hc) ht) ▸ hc
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij
end Ex132
open Ex132 in
theorem OMA.solution : type_of% @OMA.S_mo_132133.main := by
  refine ⟨K,K,Ex132.seq 0,Ex132.seq 1,?_⟩
  intro h
  have calcObs (j : Fin 2) : Obs (Ex132.seq j) (- (![0,1] j)) := by
    refine ⟨(0,1),(0,1),(0,0),rfl,?_,?_,?_⟩ <;> fin_cases j <;> simp [Ex132.seq,shear,D,K,LinearMap.snd,LinearMap.inl] <;> rfl
  have hh := uniqueObs _ ((inv h).mp (by simpa using calcObs 0)) (calcObs 1)
  norm_num at hh
