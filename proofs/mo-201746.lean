import OMAStatements.S_mo_201746
import Mathlib
open OMA.S_mo_201746 OMA.S_mo_201746.Gen
private def sym : Submodule ℂ T where
 carrier := {v | v.1.2 = v.2.1}
 zero_mem' := rfl
 add_mem' := by intro x y hx hy; change x.1.2 + y.1.2 = x.2.1 + y.2.1; rw [hx,hy]
 smul_mem' := by intro c x hx; change c*x.1.2 = c*x.2.1; rw [hx]
private def alt : Submodule ℂ T where
 carrier := {v | v.1.1 = 0 ∧ v.1.2 = -v.2.1 ∧ v.2.2 = 0}
 zero_mem' := by simp
 add_mem' := by rintro x y ⟨h,i,j⟩ ⟨k,l,m⟩; dsimp at *; simp [h,i,j,k,l,m]; ring
 smul_mem' := by rintro c x ⟨h,i,j⟩; dsimp at *; simp [h,i,j]
private theorem base {M : Type} [AddCommGroup M] [Module ℂ M] {a : ℂ} {op : Gen → M → M} {S : Submodule ℂ M} (h : stable a op S) (g) {x} (hx : x ∈ S) : op g x ∈ S := by simpa using h g 0 x hx
private theorem scaleBack {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M} {c : ℂ} {x : M} (hc : c ≠ 0) (h : c • x ∈ S) : x ∈ S := by simpa [smul_smul,hc] using S.smul_mem c⁻¹ h
private theorem sv (a : ℂ) : simplePart a act ⊤ := by
 refine ⟨top_ne_bot, by simp [stable], ?_⟩
 intro U _ h
 by_cases hz : U = ⊥
 · exact Or.inl hz
 right
 obtain ⟨⟨x,y⟩,hv,hn⟩ := (Submodule.ne_bot_iff U).mp hz
 have p : ((1,0):V) ∈ U := by
  by_cases hy : y = 0
  · subst y; apply scaleBack (c:=x) (by rintro rfl; exact hn rfl); simpa using hv
  · apply scaleBack (c:=y) hy; simpa [act] using base h E hv
 have q := base h F p
 apply top_unique
 rintro ⟨i,j⟩ _
 simpa [act] using U.add_mem (U.smul_mem i p) (U.smul_mem j q)
private theorem ss (a : ℂ) : simplePart a tens sym := by
 let p : T := ((1,0),(0,0)); let q : T := ((0,1),(1,0)); let d : T := ((0,0),(0,1))
 have hp : p ∈ sym := rfl
 refine ⟨fun e => ?_, ?_, ?_⟩
 · rw [e] at hp; simpa [p] using hp
 · intro g r v hv; apply sym.smul_mem; cases g <;> rfl
 · intro U le h; by_cases hz : U = ⊥
   · exact Or.inl hz
   right
   obtain ⟨⟨⟨x,y⟩,z,w⟩,hv,hn⟩ := (Submodule.ne_bot_iff U).mp hz
   have eq : y = z := le hv
   subst z
   have P : p ∈ U := by
    by_cases hw : w = 0
    · subst w; by_cases hy : y = 0
      · subst y; apply scaleBack (c:=x) (by rintro rfl; exact hn rfl); simpa [p] using hv
      · apply scaleBack (c:=y+y) (by intro h; apply hy; linear_combination h/2); simpa [p,tens] using base h E hv
    · apply scaleBack (c:=w+w) (by intro h; apply hw; linear_combination h/2); simpa [p,tens] using base h E (base h E hv)
   have Q : q ∈ U := by simpa [p,q,tens] using base h F P
   have D : d ∈ U := by apply scaleBack (c:=(2:ℂ)) (by norm_num); simpa [q,d,tens,one_add_one_eq_two] using base h F Q
   apply le_antisymm le; rintro ⟨⟨i,j⟩,k,l⟩ hm; have eq : j = k := hm; subst k
   simpa [p,q,d] using U.add_mem (U.add_mem (U.smul_mem i P) (U.smul_mem j Q)) (U.smul_mem l D)
private theorem sa (a : ℂ) : simplePart a tens alt := by
 let b : T := ((0,1),(-1,0)); have B : b ∈ alt := by change _ ∧ _ ∧ _; simp [b]
 refine ⟨fun e => ?_, ?_, ?_⟩
 · rw [e] at B; simpa [b] using B
 · rintro g r ⟨⟨x,y⟩,z,w⟩ ⟨hx,hy,hw⟩; dsimp at hx hy hw; subst x; subst y; subst w; apply alt.smul_mem; cases g <;> simp [alt,tens]
 · intro U le _; by_cases hz : U = ⊥
   · exact Or.inl hz
   right; obtain ⟨⟨⟨x,y⟩,z,w⟩,hv,hn⟩ := (Submodule.ne_bot_iff U).mp hz
   obtain ⟨hx,hy,hw⟩ := le hv; dsimp at hx hy hw; subst x; subst y; subst w
   have hb : b ∈ U := by apply scaleBack (c:= -z) (by simp; rintro rfl; apply hn; simp); simpa [b] using hv
   apply le_antisymm le; rintro ⟨⟨i,j⟩,k,l⟩ ⟨hi,hj,hl⟩; dsimp at hi hj hl; subst i; subst j; subst l; simpa [b] using U.smul_mem (-k) hb
private theorem comp : IsCompl sym alt := by
 constructor
 · rw [disjoint_iff_inf_le]; rintro ⟨⟨x,y⟩,z,w⟩ ⟨hs, hx,hy,hw⟩
   change y = z at hs
   dsimp at hx hy hw
   have hz : z = 0 := by linear_combination (hs-hy)/(-2)
   rw [hx,hs,hz,hw]; exact Submodule.zero_mem _
 · rw [codisjoint_iff_le_sup]; rintro ⟨⟨x,y⟩,z,w⟩ _; apply Submodule.mem_sup.mpr; refine ⟨((x,(y+z)/2),((y+z)/2,w)),rfl,((0,(y-z)/2),((z-y)/2,0)),?_,?_⟩
   · change _ ∧ _ ∧ _; constructor; rfl; constructor; ring; rfl
   · ext <;> dsimp <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_201746.main := by
 intro a _; refine ⟨by simp [Module.finrank_prod],sv a,by simp [act],by simp [act],?_,sym,alt,comp,ss a,sa a⟩
 intro h
 rcases h.2.2 sym le_top (ss a).2.1 with hz|ht
 · exact (ss a).1 hz
 · have hh : (((0,1),(-1,0)):T) ∈ sym := by rw [ht]; trivial
   change (1:ℂ) = -1 at hh
   norm_num at hh
