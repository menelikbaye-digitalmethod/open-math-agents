import OMAStatements.S_mo_264481

open Module Set Submodule
namespace DihedralLagrangians

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private abbrev G (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := V ≃ₗ[K] V
private abbrev B (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] V →ₗ[K] K

private def preserves (b : B K V) : Subgroup (G K V) where
  carrier := {g | ∀ x y, b (g x) (g y)=b x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun hf hg x y => (hf _ _).trans (hg x y)
  inv_mem' := by
    intro g hg x y
    simpa using (hg (g.symm x) (g.symm y)).symm

private def stabilizes (W : Submodule K V) : Subgroup (G K V) where
  carrier := {g | ∀ x, g x ∈ W ↔ x ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hf hg x => (hf _).trans (hg x)
  inv_mem' := by
    intro g hg x
    simpa using (hg (g.symm x)).symm

private theorem skew {b : B K V} (alt : ∀ x, b x x=0) (x y : V) :
    b x y = -b y x := by
  have H := alt (x+y)
  simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at H
  linear_combination H

private abbrev orb (u : G K V) (i : ℤ) (v : V) := (u^i) v
private theorem orb_zero (u : G K V) (x : V) : orb u 0 x = x := by rw [orb,zpow_zero]; rfl
private theorem orb_add (u : G K V) (i j : ℤ) (v : V) :
    orb u i (orb u j v)=orb u (i+j) v := by rw [orb,orb,orb,zpow_add]; rfl

private theorem reverse {a u : G K V} (r : SemiconjBy a u u⁻¹) (i : ℤ) (v : V) :
    a (orb u i v)=orb u (-i) (a v) := by
  have h := r.zpow_right i
  change a * u^i = (u⁻¹)^i*a at h
  rw [inv_zpow,← zpow_neg] at h
  exact DFunLike.congr_fun h v

private theorem shiftedReverse {a u : G K V} (r : SemiconjBy a u u⁻¹) (k : ℤ) :
    SemiconjBy (u^k*a) u u⁻¹ := by
  change (u^k*a)*u = u⁻¹*(u^k*a)
  rw [mul_assoc,r.eq,← mul_assoc,← mul_assoc]
  congr 1
  exact (Commute.self_zpow u k).symm.inv_right.eq

private theorem shiftedSquare {a u : G K V} (a2 : a*a=1) (r : SemiconjBy a u u⁻¹) (k : ℤ) :
    (u^k*a)*(u^k*a)=1 := by
  have h := (r.zpow_right k).eq
  rw [inv_zpow,← zpow_neg] at h
  calc
    _ = u^k*(a*u^k)*a := by group
    _ = _ := by rw [h]; simpa [mul_assoc,a2,← zpow_add]

private def eigen (g : G K V) (v : V) : Prop := g v=v ∨ g v = -v
private def good (a u : G K V) (v : V) : Prop := ∃ k : ℤ, eigen (u^k*a) v
private def vec (u : G K V) (v : V) (d : ℕ) (i : Fin d) : V := orb u i.val v
private def space (u : G K V) (v : V) (d : ℕ) : Submodule K V := span K (range (vec u v d))
private def isotropic (b : B K V) (W : Submodule K V) : Prop := ∀ x∈W,∀ y∈W,b x y=0

private theorem orbit_iso {b : B K V} (alt : ∀ x,b x x=0) (two : (2:K) ≠ 0)
    {a u : G K V} (ha : a ∈ preserves b) (hu : u ∈ preserves b) (rev : SemiconjBy a u u⁻¹)
    {v : V} (hv : good a u v) (i j : ℤ) : b (orb u i v) (orb u j v)=0 := by
  obtain ⟨k,hk⟩ := hv
  have re := shiftedReverse rev k
  have ps : u^k*a ∈ preserves b := (preserves b).mul_mem ((preserves b).zpow_mem hu _) ha
  have root (l : ℤ) : b v (orb u l v) = 0 := by
    have H := ps v (orb u l v)
    rw [reverse re l] at H
    have H' : b v (orb u (-l) v) = b v (orb u l v) := by
      rcases hk with h | h
      · rw [h] at H; exact H
      · rw [h] at H; simpa only [map_neg,LinearMap.neg_apply,neg_neg] using H
    have t := (show ∀ x y, b (orb u l x) (orb u l y)=b x y from (preserves b).zpow_mem hu l)
      v (orb u (-l) v)
    simp only [orb_add,add_neg_cancel,orb_zero] at t
    have neg := skew alt v (orb u l v)
    apply (mul_eq_zero.mp (show (2:K)*b v (orb u l v)=0 by linear_combination H'.symm + t.symm + neg)).resolve_left two
  have s := (show ∀ x y,b (orb u (-i) x) (orb u (-i) y)=b x y from (preserves b).zpow_mem hu (-i))
    (orb u i v) (orb u j v)
  simp only [orb_add,neg_add_cancel,orb_zero] at s
  exact s.symm.trans (root (-i+j))

private theorem space_iso {b : B K V} {u : G K V} {v : V} (d : ℕ)
    (H : ∀ i j:ℤ,b (orb u i v) (orb u j v)=0) : isotropic b (space u v d) := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact H _ _
    | zero => simp
    | add _ _ _ _ h h' => simp [h,h']
    | smul _ _ _ h => simp [h]
  | zero => simp
  | add _ _ _ _ h h' => simp [h,h']
  | smul _ _ _ h => simp [h]

private theorem stable_of_into [FiniteDimensional K V] (W : Submodule K V) (g : G K V)
    (h : ∀ x∈W,g x ∈ W) : g ∈ stabilizes W := by
  have le : W.map g.toLinearMap ≤ W := by rintro _ ⟨x,hx,rfl⟩; exact h x hx
  have eq := Submodule.eq_of_le_of_finrank_le le (g.finrank_map_eq W).ge
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,hy'⟩ := eq.symm ▸ hx
    exact g.injective hy' ▸ hy
  · exact h x

private theorem orbit_stable [FiniteDimensional K V] {a u : G K V} (rev : SemiconjBy a u u⁻¹)
    {v : V} (hv : good a u v) (d : ℕ) (ind : LinearIndependent K (vec u v d))
    (stop : ¬ LinearIndependent K (vec u v (d+1))) :
    u ∈ stabilizes (space u v d) ∧ a ∈ stabilizes (space u v d) := by
  classical
  have last : orb u d v ∈ space u v d := by
    by_contra h
    exact stop (linearIndependent_finSucc'.mpr ⟨ind,h⟩)
  have su : u ∈ stabilizes (space u v d) := by
    apply stable_of_into
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      change orb u 1 (orb u i.val v) ∈ _
      rw [orb_add]
      by_cases h : i.val+1<d
      · have E : (1:ℤ)+i.val = ((i.val+1:ℕ):ℤ) := by omega
        rw [E]; exact subset_span ⟨⟨i.val+1,h⟩,rfl⟩
      · have : (1:ℤ)+i.val = d := by have := i.isLt; omega
        rwa [this]
    | zero => simp
    | add _ _ _ _ h h' => simpa only [map_add] using add_mem h h'
    | smul c _ _ h => simpa only [map_smul] using (space u v d).smul_mem c h
  have sv : v ∈ space u v d := by
    by_cases h : d=0
    · subst d; simpa only [Nat.cast_zero,orb_zero] using last
    · exact (orb_zero u v) ▸ (subset_span (R:=K) (s:=range (vec u v d)) ⟨⟨0,Nat.pos_of_ne_zero h⟩,rfl⟩)
  have stable (i:ℤ) (x:V) (hx:x∈space u v d) : orb u i x ∈ space u v d :=
    (((stabilizes _).zpow_mem su i : u^i ∈ stabilizes _) x).mpr hx
  obtain ⟨k,hk⟩ := hv
  have av : a v ∈ space u v d := by
    have mem : orb u k (a v) ∈ space u v d := by
      change (u^k*a) v ∈ _
      rcases hk with h|h
      · rw [h]; exact sv
      · rw [h]; exact neg_mem sv
    exact (((stabilizes _).zpow_mem su k : u^k ∈ stabilizes _) (a v)).mp mem
  refine ⟨su,stable_of_into _ _ ?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact (reverse rev _ _).symm ▸ stable (-i.val) _ av
  | zero => simp
  | add _ _ _ _ h h' => simpa only [map_add] using add_mem h h'
  | smul c _ _ h => simpa only [map_smul] using (space u v d).smul_mem c h

private theorem realize [FiniteDimensional K V] {b : B K V}
    (nd : ∀ x,(∀ y,b x y=0) → x=0) (f : Module.Dual K V) : ∃ w,b w=f := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp : finrank K V = finrank K (Module.Dual K V))).mp _ f
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact nd x (fun y => DFunLike.congr_fun hx y)

private theorem choose_partner [FiniteDimensional K V] {b : B K V}
    (alt : ∀ x,b x x=0) (two : (2:K)≠0) (nd : ∀ x,(∀ y,b x y=0) → x=0)
    {a u : G K V} (ha : a ∈ preserves b) (hu : u ∈ preserves b)
    (a2 : a*a=1) (rev : SemiconjBy a u u⁻¹)
    {v : V} (hv : good a u v) (e : ℕ) (ind : LinearIndependent K (vec u v (e+1))) :
    ∃ w,good a u w ∧ b v w ≠ 0 ∧ ∀ i : ℕ, 0 < i → i ≤ e → b (orb u i v) w = 0 := by
  classical
  let T := span K (range (Fin.tail (vec u v (e+1))))
  have out := (linearIndependent_finSucc.mp ind).2
  obtain ⟨f,hf,hT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
  obtain ⟨w₀,h₀⟩ := realize nd f
  have non : b v w₀ ≠ 0 := by
    rw [skew alt v w₀,h₀,neg_ne_zero]
    simpa only [vec,Fin.val_zero,Nat.cast_zero,orb_zero] using hf
  have vanish (i:ℕ) (hi : 0 < i) (he : i ≤ e) : b (orb u i v) w₀ = 0 := by
    rw [skew alt _ w₀,h₀,neg_eq_zero]
    have hi' : i-1 < e := by omega
    have eq : Fin.tail (vec u v (e+1)) ⟨i-1,hi'⟩ = orb u i v := by
      change orb u (((i-1)+1:ℕ):ℤ) v=_
      rw [Nat.sub_add_cancel hi]
    have ht : orb u i v ∈ T := subset_span ⟨_,eq⟩
    exact (Submodule.mem_bot K).mp (hT ▸ (Submodule.mem_map_of_mem (p:=T) (f:=f) ht))
  obtain ⟨k,hk⟩ := hv
  let j : ℤ := (e+1:ℕ)+k
  let R : G K V := u^j*a
  have sq : R*R=1 := shiftedSquare a2 rev j
  have inv (x:V) : R (R x)=x := DFunLike.congr_fun sq x
  have ps : R∈preserves b := (preserves b).mul_mem ((preserves b).zpow_mem hu j) ha
  have flip (i:ℕ) (hi : 0 < i) (he : i ≤ e) : b (orb u i v) (R w₀)=0 := by
    rw [← ps (orb u i v) (R w₀),inv]
    have ex : R (orb u i v)=orb u ((e+1-i:ℕ):ℤ) ((u^k*a) v) := by
      change orb u j (a (orb u i v))=orb u _ (orb u k (a v))
      rw [reverse rev,orb_add,orb_add]
      congr 1
      dsimp [j]
      omega
    rw [ex]
    have z := vanish (e+1-i) (by omega) (by omega)
    rcases hk with h|h
    · rwa [h]
    · simpa only [h,map_neg,LinearMap.neg_apply,neg_eq_zero] using z
  by_cases h : b v (w₀+R w₀) ≠ 0
  · refine ⟨_,⟨j,Or.inl ?_⟩,h,fun i hi he => ?_⟩
    · change R (w₀+R w₀)=_; rw [map_add,inv,add_comm]
    · simp [vanish i hi he,flip i hi he]
  · push_neg at h
    refine ⟨w₀-R w₀,⟨j,Or.inr ?_⟩,?_,fun i hi he => ?_⟩
    · change R (w₀-R w₀)=_; rw [map_sub,inv,neg_sub]
    · intro z
      simp only [map_add,map_sub] at h z
      exact non ((mul_eq_zero.mp (show (2:K)*b v w₀=0 by linear_combination h+z)).resolve_left two)
    · simp [vanish i hi he,flip i hi he]

private def gram {ι : Type*} (b : B K V) (x y : ι → V) : Matrix ι ι K := fun i j => b (x i) (y j)

private theorem gram_det {b : B K V} {u : G K V} (hu : u ∈ preserves b) {v w : V} {e : ℕ}
    (c : b v w ≠ 0) (h : ∀ i : ℕ, 0 < i → i ≤ e → b (orb u i v) w = 0) :
    (gram b (vec u v (e+1)) (vec u w (e+1))).det ≠ 0 := by
  let M := gram b (vec u v (e+1)) (vec u w (e+1))
  have entry (i j : Fin (e+1)) (hji : j ≤ i) : M i j = b (orb u ((i.val-j.val:ℕ):ℤ) v) w := by
    have H := (show ∀ x y, b (orb u j.val x) (orb u j.val y) = b x y from (preserves b).zpow_mem hu (j.val:ℤ))
      (orb u ((i.val-j.val:ℕ):ℤ) v) w
    rw [orb_add] at H
    have E : (j.val:ℤ) + ((i.val-j.val:ℕ):ℤ) = i.val := by change j.val ≤ i.val at hji; omega
    rwa [E] at H
  have tri : M.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [entry _ _ hij.le]
    exact h _ (Nat.sub_pos_of_lt hij) (by have := i.isLt; omega)
  change M.det ≠ 0
  rw [Matrix.det_of_isUpperTriangular tri]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simpa only [entry i i le_rfl,Nat.sub_self,Nat.cast_zero,orb_zero] using c

private theorem gram_right {ι : Type*} [Fintype ι] [DecidableEq ι] {b : B K V} {x y : ι → V}
    (D : (gram b x y).det ≠ 0) {f : ι → K}
    (h : ∀ i,b (x i) (∑ j, f j • y j) = 0) : f = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero D
  funext i
  simpa [Matrix.mulVec,dotProduct,gram,mul_comm] using h i

private theorem gram_left {ι : Type*} [Fintype ι] [DecidableEq ι] {b : B K V} {x y : ι → V}
    (D : (gram b x y).det ≠ 0) {f : ι → K}
    (h : ∀ j,b (∑ i, f i • x i) (y j) = 0) : f = 0 := by
  apply Matrix.eq_zero_of_vecMul_eq_zero D
  funext j
  simpa [Matrix.vecMul,dotProduct,gram,LinearMap.sum_apply] using h j

private theorem gram_ind {ι : Type*} [Fintype ι] [DecidableEq ι] {b : B K V} {x y : ι → V}
    (D : (gram b x y).det ≠ 0) : LinearIndependent K y := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  exact congrFun (gram_right D (fun j => by rw [hf,map_zero])) i

private theorem gram_sep {ι : Type*} [Fintype ι] [DecidableEq ι] {b : B K V} {x y : ι → V}
    (D : (gram b x y).det ≠ 0) :
    (∀ z ∈ span K (range x), (∀ t ∈ span K (range y), b z t=0) → z=0) ∧
    (∀ z ∈ span K (range y), (∀ t ∈ span K (range x), b t z=0) → z=0) := by
  constructor
  · intro z hz h
    obtain ⟨f,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hz
    have E := gram_left D (fun j => h (y j) (subset_span ⟨_,rfl⟩))
    simp [E]
  · intro z hz h
    obtain ⟨f,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hz
    have E := gram_right D (fun i => h (x i) (subset_span ⟨_,rfl⟩))
    simp [E]

private theorem split_block [FiniteDimensional K V] {b : B K V} (alt : ∀ x,b x x=0)
    (two : (2:K)≠0) (nd : ∀ x,(∀ y,b x y=0) → x=0)
    {a u : G K V} (ha : a ∈ preserves b) (hu : u ∈ preserves b)
    (a2 : a*a=1) (rev : SemiconjBy a u u⁻¹) (pos : 0 < finrank K V) :
    ∃ X Y : Submodule K V, X ≠ ⊥ ∧ Disjoint X Y ∧ isotropic b X ∧ isotropic b Y ∧
      a ∈ stabilizes X ∧ u ∈ stabilizes X ∧ a ∈ stabilizes Y ∧ u ∈ stabilizes Y ∧
      Disjoint (X ⊔ Y) (LinearMap.BilinForm.orthogonal b (X ⊔ Y)) := by
  classical
  let P (d:ℕ) := ∃ v,good a u v ∧ LinearIndependent K (vec u v d)
  have ex : ∃ v:V,v ≠ 0 ∧ eigen a v := by
    obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
    by_cases h : x+a x = 0
    · exact ⟨x,hx,Or.inr (by linear_combination (norm := abel) h)⟩
    · refine ⟨_,h,Or.inl ?_⟩
      have H : a (a x)=x := DFunLike.congr_fun a2 x
      rw [map_add,H,add_comm]
  obtain ⟨x,hx,ex⟩ := ex
  have one : P 1 := by
    refine ⟨x,⟨0,by simpa only [zpow_zero,one_mul] using ex⟩,linearIndependent_unique_iff.mpr ?_⟩
    change orb u 0 x ≠ 0
    rwa [orb_zero]
  let d := Nat.findGreatest P (finrank K V)
  have bound {m:ℕ} (hm : P m) : m ≤ d := by
    obtain ⟨v,hv,ind⟩ := hm
    exact Nat.le_findGreatest (by simpa using ind.fintype_card_le_finrank) ⟨v,hv,ind⟩
  have posd := bound one
  obtain ⟨v,hv,ind⟩ : P d := Nat.findGreatest_spec pos one
  have stop (z:V) (hz:good a u z) : ¬ LinearIndependent K (vec u z (d+1)) :=
    fun h => (Nat.not_succ_le_self d) (bound ⟨z,hz,h⟩)
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt posd)
  change d=e+1 at he
  obtain ⟨w,hw,c,van⟩ := choose_partner alt two nd ha hu a2 rev hv e (by rwa [← he])
  have D : (gram b (vec u v d) (vec u w d)).det ≠ 0 := he.symm ▸ gram_det hu c van
  obtain ⟨uv,av⟩ := orbit_stable rev hv d ind (stop v hv)
  obtain ⟨uw,aw⟩ := orbit_stable rev hw d (gram_ind D) (stop w hw)
  let X := space u v d
  let Y := space u w d
  have ix : isotropic b X := space_iso d (orbit_iso alt two ha hu rev hv)
  have iy : isotropic b Y := space_iso d (orbit_iso alt two ha hu rev hw)
  obtain ⟨sx,sy⟩ := gram_sep D
  have dis : Disjoint X Y := by
    apply Submodule.disjoint_def.mpr
    intro z zx zy
    exact sx z zx (iy z zy)
  refine ⟨X,Y,?_,dis,ix,iy,av,uv,aw,uw,?_⟩
  · intro h
    have mem : v ∈ X := (orb_zero u v) ▸ (subset_span (R:=K) (s:=range (vec u v d)) ⟨⟨0,posd⟩,rfl⟩)
    have zv : v=0 := (Submodule.mem_bot K).mp (h ▸ mem)
    simp [zv] at c
  · apply Submodule.disjoint_def.mpr
    intro z hz ort
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    have zy : y=0 := sy y hy (by
      intro t ht
      have H := ort t ((le_sup_left : X ≤ X⊔Y) ht)
      change b t (x+y)=0 at H
      simpa only [map_add,ix t ht x hx,zero_add] using H)
    rw [zy,add_zero] at ort ⊢
    apply sx x hx
    intro t ht
    rw [skew alt x t,neg_eq_zero]
    exact ort t ((le_sup_right : Y ≤ X⊔Y) ht)

private theorem map_eq_of_stabilizes {W : Submodule K V} {g : G K V} (h : g∈stabilizes W) :
    W.map g.toLinearMap=W := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (h y).mpr hy
  · intro hx
    exact ⟨g.symm x,((stabilizes W).inv_mem h x).mpr hx,g.apply_symm_apply x⟩

private theorem stab_sup [FiniteDimensional K V] {X Y : Submodule K V} {g : G K V}
    (hx : g∈stabilizes X) (hy : g∈stabilizes Y) : g∈stabilizes (X⊔Y) := by
  apply stable_of_into
  rintro _ h
  obtain ⟨x,xX,y,yY,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.add_mem_sup ((hx x).mpr xX) ((hy y).mpr yY)

private theorem stab_orth [FiniteDimensional K V] {b : B K V} {H : Submodule K V} {g : G K V}
    (hb : g∈preserves b) (hg : g∈stabilizes H) : g∈stabilizes (LinearMap.BilinForm.orthogonal b H) := by
  apply stable_of_into
  intro x hx y hy
  have h := hb (g.symm y) x
  rw [g.apply_symm_apply] at h
  exact h.trans (hx _ (((stabilizes H).inv_mem hg y).mpr hy))

private theorem glue {X Y P Q : Submodule K V} (xy : Disjoint X Y) (pq : Disjoint P Q)
    (hc : IsCompl (X⊔Y) (P⊔Q)) : IsCompl (X⊔P) (Y⊔Q) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro z zl zr
    obtain ⟨x,hx,p,hp,hz⟩ := Submodule.mem_sup.mp zl
    obtain ⟨y,hy,q,hq,hw⟩ := Submodule.mem_sup.mp zr
    have eq : x-y=q-p := by rw [← hz] at hw; linear_combination (norm := abel) -hw
    have zero := Submodule.disjoint_def.mp hc.disjoint (x-y)
      ((X⊔Y).sub_mem ((le_sup_left : X≤X⊔Y) hx) ((le_sup_right : Y≤X⊔Y) hy))
      (eq ▸ (P⊔Q).sub_mem ((le_sup_right : Q≤P⊔Q) hq) ((le_sup_left : P≤P⊔Q) hp))
    have same := sub_eq_zero.mp zero
    have pl := sub_eq_zero.mp (eq ▸ zero)
    simpa [← hz,Submodule.disjoint_def.mp xy x hx (same.symm ▸ hy),
      Submodule.disjoint_def.mp pq p hp (pl ▸ hq)]
  · rw [codisjoint_iff]
    calc
      _ = (X⊔Y)⊔(P⊔Q) := by ac_rfl
      _ = ⊤ := hc.sup_eq_top

private theorem iso_glue {b : B K V} (alt : ∀ x,b x x=0) {X P : Submodule K V}
    (ix : isotropic b X) (ip : isotropic b P) (orth : ∀ x∈X,∀ p∈P,b x p=0) :
    isotropic b (X⊔P) := by
  intro z hz t ht
  obtain ⟨x,hx,p,hp,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨y,hy,q,hq,rfl⟩ := Submodule.mem_sup.mp ht
  have E : b p y = 0 := by rw [skew alt p y,orth y hy p hp,neg_zero]
  simp [ix x hx y hy,ip p hp q hq,orth x hx q hq,E]

private def Pair (b : B K V) (a t : G K V) : Prop :=
  ∃ X Y : Submodule K V, IsCompl X Y ∧ isotropic b X ∧ isotropic b Y ∧
    a ∈ stabilizes X ∧ t ∈ stabilizes X ∧ a ∈ stabilizes Y ∧ t ∈ stabilizes Y

private noncomputable def res (g : G K V) (C : Submodule K V) (hg : g∈stabilizes C) : G K C :=
  g.ofSubmodules C C (map_eq_of_stabilizes hg)

private theorem lift_stab [FiniteDimensional K V] {C : Submodule K V} {g : G K V}
    (hg : g∈stabilizes C) {P : Submodule K C} (hp : res g C hg∈stabilizes P) :
    g ∈ stabilizes (P.map C.subtype) := by
  apply stable_of_into
  rintro _ ⟨p,hp',rfl⟩
  exact ⟨res g C hg p,(hp p).mpr hp',rfl⟩

private theorem finish_block [FiniteDimensional K V] {b : B K V} (alt : ∀ x,b x x=0)
    {a t : G K V} {X Y : Submodule K V} (xy : Disjoint X Y)
    (ix : isotropic b X) (iy : isotropic b Y) (ax : a∈stabilizes X) (tx : t∈stabilizes X)
    (ay : a∈stabilizes Y) (ty : t∈stabilizes Y) (C : Submodule K V)
    (co : C=LinearMap.BilinForm.orthogonal b (X⊔Y))
    (hc : IsCompl (X⊔Y) C) (ac : a∈stabilizes C) (tc : t∈stabilizes C)
    (h : Pair (LinearMap.BilinForm.restrict b C) (res a C ac) (res t C tc)) : Pair b a t := by
  obtain ⟨P,Q,pq,ip,iq,ap,tp,aq,tq⟩ := h
  have dis : Disjoint (P.map C.subtype) (Q.map C.subtype) := by
    apply Submodule.disjoint_def.mpr
    rintro z ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩
    have hqp : q=p := C.subtype_injective eq
    simpa only [Submodule.disjoint_def.mp pq.disjoint p hp (hqp ▸ hq),map_zero]
  have tot : P.map C.subtype ⊔ Q.map C.subtype=C := by
    rw [← Submodule.map_sup,pq.sup_eq_top,Submodule.map_top,C.range_subtype]
  have liftiso (W : Submodule K C) (hw : isotropic (LinearMap.BilinForm.restrict b C) W) :
      isotropic b (W.map C.subtype) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact hw p hp q hq
  have cross (Z : Submodule K V) (hz : Z ≤ X⊔Y) (W : Submodule K C) :
      ∀ x∈Z,∀ p∈W.map C.subtype,b x p=0 := by
    rintro x hx _ ⟨p,_,rfl⟩
    have h : p.val ∈ LinearMap.BilinForm.orthogonal b (X⊔Y) := co ▸ p.property
    exact h x (hz hx)
  exact ⟨_,_,glue xy dis (tot.symm ▸ hc),
    iso_glue alt ix (liftiso _ ip) (cross _ le_sup_left _),
    iso_glue alt iy (liftiso _ iq) (cross _ le_sup_right _),
    stab_sup ax (lift_stab ac ap),stab_sup tx (lift_stab tc tp),
    stab_sup ay (lift_stab ac aq),stab_sup ty (lift_stab tc tq)⟩

universe v

private theorem recurse (two : (2:K)≠0) (N:ℕ) : ∀ {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V], finrank K V=N → ∀ (b : B K V), (∀ x,b x x=0) →
    LinearMap.Nondegenerate b → ∀ a t : G K V, a*a=1 → t*t=1 → a∈preserves b → t∈preserves b → Pair b a t := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ _ dim b alt nd a t a2 t2 pa pt
    by_cases pos : 0 < finrank K V
    · let u := a*t
      have pu : u ∈ preserves b := (preserves b).mul_mem pa pt
      have it : t⁻¹=t := inv_eq_of_mul_eq_one_right t2
      have ia : a⁻¹=a := inv_eq_of_mul_eq_one_right a2
      have rev : SemiconjBy a u u⁻¹ := by
        change a*(a*t)=(a*t)⁻¹*a
        rw [mul_inv_rev,ia,it,← mul_assoc,a2,one_mul,mul_assoc,a2,mul_one]
      obtain ⟨X,Y,nx,xy,ix,iy,ax,ux,ay,uy,dis⟩ := split_block alt two nd.1 pa pu a2 rev pos
      have at' : a*u=t := by change a*(a*t)=t; rw [← mul_assoc,a2,one_mul]
      have tx : t∈stabilizes X := at' ▸ (stabilizes X).mul_mem ax ux
      have ty : t∈stabilizes Y := at' ▸ (stabilizes Y).mul_mem ay uy
      let H := X⊔Y
      let C := LinearMap.BilinForm.orthogonal b H
      have refl : LinearMap.BilinForm.IsRefl b := by
        intro x y h
        rw [skew alt y x,h,neg_zero]
      have hc : IsCompl H C := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint refl).mpr dis
      have dc : Disjoint C (LinearMap.BilinForm.orthogonal b C) := by
        simpa only [C, LinearMap.BilinForm.orthogonal_orthogonal nd refl] using hc.disjoint.symm
      have nc := LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal b refl dc
      have ac : a∈stabilizes C := stab_orth pa (stab_sup ax ay)
      have tc : t∈stabilizes C := stab_orth pt (stab_sup tx ty)
      have lt : finrank K C < N := by
        have h1 := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nx)
        rw [finrank_bot] at h1
        have h2 := Submodule.finrank_mono (le_sup_left : X ≤ H)
        change finrank K X ≤ finrank K H at h2
        have h3 := Submodule.finrank_add_eq_of_isCompl hc
        omega
      apply finish_block alt xy ix iy ax tx ay ty C rfl hc ac tc
      apply ih _ lt rfl _ (fun x => alt x.val) nc (res a C ac) (res t C tc)
      · apply LinearEquiv.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun a2 x.val)
      · apply LinearEquiv.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun t2 x.val)
      · intro x y; exact pa x.val y.val
      · intro x y; exact pt x.val y.val
    · have zero (x:V) : x=0 := by
        by_contra hx
        exact pos (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩)
      have iso (W:Submodule K V) : isotropic b W := by
        intro x _ y _
        rw [zero y,map_zero]
      have stab (g:G K V) (W:Submodule K V) : g∈stabilizes W := by
        intro x
        rw [zero x,map_zero]
      exact ⟨⊥,⊤,isCompl_bot_top,iso _,iso _,stab _ _,stab _ _,stab _ _,stab _ _⟩

private theorem conclusion [FiniteDimensional K V] {b : B K V} (alt : ∀ x,b x x=0)
    (two : (2:K)≠0) (nd : ∀ x,(∀ y,b x y=0) → x=0)
    {a t : G K V} (a2 : a*a=1) (t2 : t*t=1) (pa : a∈preserves b) (pt : t∈preserves b)
    (n:ℕ) (dim : finrank K V=2*n) :
    ∃ X Y : Submodule K V, IsCompl X Y ∧ ∀ L : Submodule K V, (L=X ∨ L=Y) →
      finrank K L=n ∧ isotropic b L ∧ L.map a.toLinearMap=L ∧ L.map t.toLinearMap=L := by
  have nb : LinearMap.Nondegenerate b := ⟨nd,fun x h => nd x (fun y => by rw [skew alt x y,h y,neg_zero])⟩
  obtain ⟨X,Y,xy,ix,iy,ax,tx,ay,ty⟩ := recurse two _ rfl b alt nb a t a2 t2 pa pt
  have half (W : Submodule K V) (h : isotropic b W) : finrank K W ≤ n := by
    have le : W ≤ LinearMap.BilinForm.orthogonal b W := fun x hx y hy => h y hy x hx
    have H := Submodule.finrank_mono le
    rw [LinearMap.BilinForm.finrank_orthogonal nb,dim] at H
    omega
  have hx := half X ix
  have hy := half Y iy
  have s := Submodule.finrank_add_eq_of_isCompl xy
  refine ⟨X,Y,xy,?_⟩
  rintro L (rfl|rfl)
  · exact ⟨by omega,ix,map_eq_of_stabilizes ax,map_eq_of_stabilizes tx⟩
  · exact ⟨by omega,iy,map_eq_of_stabilizes ay,map_eq_of_stabilizes ty⟩

end DihedralLagrangians

theorem OMA.solution : type_of% @OMA.S_mo_264481.main := by
  intro F _ hF V _ _ _ n _ hdim b halt hnd s₁ s₂ hi₁ hi₂ hb₁ hb₂
  exact DihedralLagrangians.conclusion halt hF hnd (by simpa only [pow_two] using hi₁)
    (by simpa only [pow_two] using hi₂) hb₁ hb₂ n hdim
