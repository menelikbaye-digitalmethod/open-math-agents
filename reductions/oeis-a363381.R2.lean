import OMAStatements.S_oeis_a363381

namespace OMA.R_oeis_a363381_R2
open OMA.S_oeis_a363381 Finset Polynomial Matrix

/-- Composite odd boards have more than one congruence class of patterns. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n → ¬n.Prime →
  ¬∃ P : Finset Cell, IsPattern n P ∧ ∀ Q : Finset Cell, IsPattern n Q → Congruent P Q

/-- Residual primes. Every presentation of the prototype, in every finite
group of allowed orientations, must pass the squared determinant test. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2<p → ∀ P : Finset Cell, IsPattern p P →
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (s : G → Motion),
    s 1=⟨false,false,false⟩ → (∀ h g, s (h*g)=
      ⟨(s h).swap.xor (s g).swap,
       (s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),
       (s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩) →
    ∀ (m : Fin p → G) (v : Fin p → Cell),
    (∀ i,copy P (s (m i)) (v i) ⊆ board p) →
    (∀ i j,i≠j → copy P (s (m i)) (v i) ∩ copy P (s (m j)) (v j)=∅) →
    (∀ z,z∈board p → ∃ i,z∈copy P (s (m i)) (v i)) →
    (p:ℤ)^2 ∣ Matrix.det (fun h j : G =>
      ((univ.filter (fun i : Fin p => h*m i=j)).card:ℤ))) →
  (∃ y : ℤ,P=(range p).image (fun x : ℕ => ((x:ℤ),y))) ∨
  (∃ x : ℤ,P=(range p).image (fun y : ℕ => (x,(y:ℤ))))

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363381.main := by
  classical
  let folded {α : Type} (p : ℕ) (hp : 0<p) (S : Finset α) (f : α→ℕ) (i : Fin p) : ℕ :=
    (S.filter (fun a => (⟨f a%p,Nat.mod_lt _ hp⟩ : Fin p)=i)).card
  have histogram_one {α : Type} {p : ℕ} (hp : p.Prime) (S : Finset α) (f : α→ℕ)
      (mass : S.card=p) (div : cyclotomic p ℤ ∣ ∑ a∈S,(X : ℤ[X])^(f a)) (i : Fin p) :
      folded p hp.pos S f i=1 := by
    classical
    let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/p)
    have primitive : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    obtain ⟨w,hw⟩ := (primitive.minpoly_dvd_cyclotomic hp.pos).trans div
    have vanish : aeval ζ (∑ a∈S,(X : ℤ[X])^(f a))=0 := by
      rw [hw,map_mul,minpoly.aeval,zero_mul]
    let g (a : α) : Fin p := ⟨f a%p,Nat.mod_lt _ hp.pos⟩
    let h (j : Fin p) := folded p hp.pos S f j
    have fourier : ∑ j : Fin p, ((h j : ℤ):ℂ)*ζ^j.val = 0 := by
      calc
        _ = ∑ j : Fin p, ∑ _a ∈ S.filter (fun a => g a=j), ζ^j.val := by
          simp [h,folded,g,nsmul_eq_mul]
        _ = ∑ a ∈ S, ζ^(g a).val := Finset.sum_fiberwise' S g (fun j => ζ^j.val)
        _ = ∑ a ∈ S, ζ^(f a) := by
          apply sum_congr rfl
          intro a _
          change ζ^(f a%p)=_
          rw [primitive.eq_orderOf,pow_mod_orderOf]
        _ = 0 := by simpa using vanish
    have flat := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp primitive (fun j => (h j : ℤ))).mp fourier
    have same (j : Fin p) : h j=h i := by exact_mod_cast flat j i
    have total : ∑ j : Fin p, h j = p := by
      simpa [h,folded,g,mass] using Finset.sum_card_fiberwise_eq_card_filter S univ g
    calc
      folded p hp.pos S f i = h i := rfl
      _ = 1 := by
        have eq : p * h i=p*1 := by simpa [same,mass] using total
        exact Nat.eq_of_mul_eq_mul_left hp.pos eq
  have colliding_projection {α : Type} {p : ℕ} (hp : p.Prime) (S : Finset α)
      (f : α→ℕ) (mass : S.card=p) {a b : α} (ha : a∈S) (hb : b∈S)
      (ne : a≠b) (collide : f a%p=f b%p) :
      ¬cyclotomic p ℤ ∣ ∑ z∈S,(X : ℤ[X])^(f z) := by
    classical
    intro dv
    let g (z : α) : Fin p := ⟨f z%p,Nat.mod_lt _ hp.pos⟩
    have eq : g b=g a := Fin.ext collide.symm
    have sub : ({a,b}:Finset α) ⊆ S.filter (fun z => g z=g a) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨ha,rfl⟩
      · exact mem_filter.mpr ⟨hb,eq⟩
    have wide := card_le_card sub
    have one := histogram_one hp S f mass dv (g a)
    change (S.filter (fun z => g z=g a)).card=1 at one
    simp [ne,one] at wide
  let rowBar (p : ℕ) (y : ℤ) : Finset Cell := (range p).image (fun x : ℕ => ((x : ℤ),y))
  let columnBar (p : ℕ) (x : ℤ) : Finset Cell := (range p).image (fun y : ℕ => (x,(y : ℤ)))
  let boardBounds (p : ℕ) (S : Finset Cell) : Prop :=
    ∀ a∈S, 0≤a.1 ∧ a.1<(p:ℤ) ∧ 0≤a.2 ∧ a.2<(p:ℤ)
  have bounds_of_board {p : ℕ} {S : Finset Cell}
      (inside : S ⊆ ((range p).product (range p)).image
        (fun a : ℕ×ℕ => ((a.1:ℤ),(a.2:ℤ)))) : boardBounds p S := by
    intro a ha
    obtain ⟨⟨u,v⟩,uv,rfl⟩ := mem_image.mp (inside ha)
    obtain ⟨hu,hv⟩ := mem_product.mp uv
    simp only [mem_range] at hu hv
    dsimp
    omega
  have skew_cells {p : ℕ} {S : Finset Cell} (mass : S.card=p)
      (bounds : boardBounds p S) (noRow : ∀ y,S≠rowBar p y) (noColumn : ∀ x,S≠columnBar p x)
      (pos : 0<p) : ∃ a∈S, ∃ b∈S, a.1≠b.1 ∧ a.2≠b.2 := by
    have nonempty : S.Nonempty := card_pos.mp (mass ▸ pos)
    obtain ⟨a,ha⟩ := nonempty
    have varyX : ∃ b∈S, b.1≠a.1 := by
      by_contra! same
      apply noColumn a.1
      apply eq_of_subset_of_card_le
      · intro x hx
        have bx := bounds x hx
        exact mem_image.mpr ⟨x.2.toNat,mem_range.mpr (by omega),Prod.ext (same x hx).symm (by omega)⟩
      · exact (card_image_le.trans (by simp [mass]))
    obtain ⟨b,hb,bx⟩ := varyX
    by_contra! apart
    have byeq := apart b hb a ha bx
    apply noRow a.2
    apply eq_of_subset_of_card_le
    · intro x hx
      have row : x.2=a.2 := by
        by_cases xx : x.1=a.1
        · exact (apart x hx b hb (by simpa [xx] using bx.symm)).trans byeq
        · exact apart x hx a ha xx
      have bp := bounds x hx
      exact mem_image.mpr ⟨x.1.toNat,mem_range.mpr (by omega),Prod.ext (by omega) row.symm⟩
    · exact (card_image_le.trans (by simp [mass]))
  let projectedExponent (c : ℕ) (a : Cell) : ℕ := a.1.toNat+c*a.2.toNat
  have bad_slope {p : ℕ} (hp : p.Prime) {S : Finset Cell} (bounds : boardBounds p S)
      {a b : Cell} (ha : a∈S) (hb : b∈S) (dx : a.1≠b.1) (dy : a.2≠b.2) :
      ∃ c : ℕ, 0<c ∧ c<p ∧ projectedExponent c a%p=projectedExponent c b%p := by
    let _ : Fact p.Prime := ⟨hp⟩
    have aa := bounds a ha
    have bb := bounds b hb
    have inj' (x y : ℤ) (hx : 0≤x) (hy : 0≤y) (xp : x<(p:ℤ)) (yp : y<(p:ℤ))
        (eq : (x.toNat : ZMod p)=y.toNat) : x=y := by
      have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
      rw [Nat.mod_eq_of_lt (by omega : x.toNat<p),Nat.mod_eq_of_lt (by omega : y.toNat<p)] at he
      omega
    have xne : (b.1.toNat : ZMod p)-a.1.toNat≠0 := sub_ne_zero.mpr
      (fun eq => dx (inj' _ _ bb.1 aa.1 bb.2.1 aa.2.1 eq).symm)
    have yne : (a.2.toNat : ZMod p)-b.2.toNat≠0 := sub_ne_zero.mpr
      (fun eq => dy (inj' _ _ aa.2.2.1 bb.2.2.1 aa.2.2.2 bb.2.2.2 eq))
    let C : ZMod p := ((b.1.toNat : ZMod p)-a.1.toNat)/(a.2.toNat-b.2.toNat)
    have cn : C≠0 := div_ne_zero xne yne
    refine ⟨C.val,Nat.pos_of_ne_zero (fun zero => cn (by simpa using congrArg (fun n : ℕ => (n:ZMod p)) zero)),
      ZMod.val_lt C,?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simp only [projectedExponent,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    have relation : C*((a.2.toNat:ZMod p)-b.2.toNat)=(b.1.toNat:ZMod p)-a.1.toNat :=
      div_mul_cancel₀ _ yne
    linear_combination relation
  have nonbar_projection {p : ℕ} (hp : p.Prime) (S : Finset Cell) (mass : S.card=p)
      (bounds : boardBounds p S) (noRow : ∀ y,S≠rowBar p y) (noColumn : ∀ x,S≠columnBar p x) :
      ∃ c : ℕ, 0<c ∧ c<p ∧ ¬cyclotomic p ℤ ∣ ∑ a∈S,(X : ℤ[X])^(projectedExponent c a) := by
    obtain ⟨a,ha,b,hb,dx,dy⟩ := skew_cells mass bounds noRow noColumn hp.pos
    obtain ⟨c,pos,lt,collide⟩ := bad_slope hp bounds ha hb dx dy
    exact ⟨c,pos,lt,colliding_projection hp S _ mass ha hb (fun e => dx (congrArg Prod.fst e)) collide⟩
  let mask (c : ℕ) (P : Finset (ℕ × ℕ)) : ℤ[X] :=
    ∑ z ∈ P, X^(z.1+c*z.2)
  have square_mask (p c : ℕ) [Fact p.Prime] :
      mask c (range p ×ˢ range p) =
        cyclotomic p ℤ * expand ℤ c (cyclotomic p ℤ) := by
    rw [cyclotomic_prime]
    simp only [mask, Finset.sum_product, pow_add, map_sum, map_pow, expand_X, ← pow_mul]
    simp only [sum_mul, mul_sum]
    exact Finset.sum_comm
  have cyclotomic_dvd_expand {p c : ℕ} [Fact p.Prime] (cop : c.Coprime p) :
      cyclotomic p ℤ ∣ expand ℤ c (cyclotomic p ℤ) := by
    have hp := (Fact.out : Nat.Prime p).pos
    have prim := Complex.isPrimitiveRoot_exp _ hp.ne'
    rw [cyclotomic_eq_minpoly prim hp]
    apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral hp)
    rw [← eval_map_algebraMap, map_expand, expand_eval, ← IsRoot.def,
        ← cyclotomic_eq_minpoly prim hp, map_cyclotomic, @isRoot_cyclotomic_iff]
    exact prim.pow_of_coprime c cop
  have square_factor {p c : ℕ} [Fact p.Prime] (cop : c.Coprime p) :
      cyclotomic p ℤ ^ 2 ∣ mask c (range p ×ˢ range p) := by
    rw [square_mask,pow_two]
    exact mul_dvd_mul_left _ (cyclotomic_dvd_expand cop)
  have projected_count {ι : Type} [Fintype ι] [DecidableEq ι]
      {p c : ℕ} [Fact p.Prime] (cop : c.Coprime p)
      (M : Matrix ι ι ℤ[X]) (tiles units : ι → ℤ[X]) (i : ι)
      (nonvanishing : ¬cyclotomic p ℤ ∣ tiles i)
      (part : M *ᵥ tiles = mask c (range p ×ˢ range p) • units) :
      (p:ℤ)^2 ∣ (M.map (eval 1)).det := by
    obtain ⟨w,hw⟩ := square_factor cop
    have at_i := congrFun (congrArg (fun v => M.adjugate *ᵥ v) part) i
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at at_i
    change M.det * tiles i = mask c (range p ×ˢ range p) * _ at at_i
    have rel : IsRelPrime (cyclotomic p ℤ) (tiles i) :=
      (cyclotomic.irreducible (Fact.out : Nat.Prime p).pos).isRelPrime_iff_not_dvd.mpr nonvanishing
    have prod : (cyclotomic p ℤ)^2 ∣ M.det * tiles i := by
      rw [at_i,hw]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have powrel : IsRelPrime (cyclotomic p ℤ ^ 2) (tiles i) := rel.pow_left
    have dv := powrel.dvd_of_dvd_mul_right prod
    obtain ⟨q,hq⟩ := dv
    refine ⟨q.eval 1,?_⟩
    change ((evalRingHom (1:ℤ)).mapMatrix M).det = _
    rw [← RingHom.map_det]
    simpa [eval_one_cyclotomic_prime] using congrArg (evalRingHom (1:ℤ)) hq
  let shifts {G I : Type} [Group G] [DecidableEq G] [Fintype I]
      (orient : I → G) (offset : G → I → ℕ) (h j : G) : ℤ[X] :=
    ∑ i, if h*orient i=j then X^(offset h i) else 0
  have shift_count {G I : Type} [Group G] [DecidableEq G] [Fintype I]
      (orient : I → G) (offset : G → I → ℕ) (h j : G) :
      (shifts orient offset h j).eval 1 =
        ((univ.filter (fun i => h*orient i=j)).card:ℤ) := by
    classical
    simp [shifts,Finset.sum_ite,Polynomial.eval_finsetSum]
  have rows_of_tiling {G I T B : Type} [Group G] [DecidableEq G] [Fintype G]
      [Fintype I] [Fintype T] [Fintype B]
      (orient : I → G) (offset : G → I → ℕ) (common : ℕ)
      (tileWeight : G → T → ℕ) (boardWeight : B → ℕ)
      (cover : G → I × T ≃ B)
      (move : ∀ h i z, common + boardWeight (cover h (i,z)) =
        offset h i + tileWeight (h*orient i) z) :
      (shifts orient offset) *ᵥ (fun j => ∑ z, (X:ℤ[X])^(tileWeight j z)) =
        (∑ b, (X:ℤ[X])^(boardWeight b)) • (fun _ => X^common) := by
    classical
    funext h
    change (∑ j, shifts orient offset h j * ∑ z, (X:ℤ[X])^(tileWeight j z)) =
      (∑ b, (X:ℤ[X])^(boardWeight b)) * X^common
    calc
      _ = ∑ i, ∑ z, (X:ℤ[X])^(offset h i + tileWeight (h*orient i) z) := by
        simp only [shifts,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        simp [ite_mul,Finset.mul_sum,pow_add]
      _ = ∑ w : I × T, (X:ℤ[X])^(common+boardWeight (cover h w)) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro z _
        rw [move]
      _ = ∑ b, (X:ℤ[X])^(common + boardWeight b) :=
        (cover h).sum_comp (fun b => (X:ℤ[X])^(common + boardWeight b))
      _ = _ := by simp [pow_add,Finset.mul_sum,mul_comm]
  let coord {p : ℕ} (b : (Fin p × Fin p)) : ℤ × ℤ := (b.1.val,b.2.val)
  let weight {p : ℕ} (c : ℕ) (b : (Fin p × Fin p)) : ℕ := b.1.val+c*b.2.val
  let linWeight (c : ℕ) (z : ℤ × ℤ) : ℤ := z.1+c*z.2
  have cast_weight {p : ℕ} (c : ℕ) (b : (Fin p × Fin p)) :
      (weight c b : ℤ)=linWeight c (coord b) := by simp [weight,linWeight,coord]
  have board_sum (p c : ℕ) :
      (∑ b : (Fin p × Fin p), (X:ℤ[X])^(weight c b)) = mask c (range p ×ˢ range p) := by
    rw [Fintype.sum_prod_type]
    simp only [mask,sum_product,weight]
    simp_rw [← Fin.sum_univ_eq_sum_range]
  have tiling_determinant {G : Type} [Group G] [Fintype G] [DecidableEq G]
      {p : ℕ} (hp : p.Prime) (P : Finset Cell) (mass : P.card=p)
      (bounds : boardBounds p P) (noRow : ∀ y, P≠rowBar p y)
      (noCol : ∀ x, P≠columnBar p x)
      (place : P → (Fin p × Fin p)) (coordinates : ∀ z,coord (place z)=z.val)
      (act : G → Equiv.Perm ((Fin p × Fin p))) (identity : ∀ z,act 1 z=z)
      (compose : ∀ h g z, act h (act g z)=act (h*g) z)
      (linear : G → Cell → Cell)
      (affine : ∀ h u v, coord (act h u)-coord (act h v)=linear h (coord u-coord v))
      (orient : Fin p → G) (shift : Fin p → Cell)
      (cover : Fin p × P ≃ (Fin p × Fin p))
      (copies : ∀ i z, coord (cover (i,z))-coord (act (orient i) (place z))=shift i) :
      (p:ℤ)^2 ∣ Matrix.det (fun h j : G =>
        ((univ.filter (fun i : Fin p => h*orient i=j)).card:ℤ)) := by
    classical
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨c,cp,small,miss⟩ := nonbar_projection hp P mass bounds noRow noCol
    have cop : c.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt cp small)).symm
    let delta (h : G) (i : Fin p) := linWeight c (linear h (shift i))
    let K := ∑ v : G × Fin p, (delta v.1 v.2).natAbs
    let off (h : G) (i : Fin p) := ((K:ℤ)+delta h i).toNat
    have offset_eq (h : G) (i : Fin p) : (off h i:ℤ) = (K:ℤ)+delta h i := by
      have lim : (delta h i).natAbs ≤ K := Finset.single_le_sum (f := fun v : G × Fin p =>
        (delta v.1 v.2).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ (h,i))
      dsimp [off]
      omega
    let w (j : G) (z : P) := weight c (act j (place z))
    have mv (h : G) (i : Fin p) (z : P) :
        K+weight c ((cover.trans (act h)) (i,z))=off h i+w (h*orient i) z := by
      have geom := affine h (cover (i,z)) (act (orient i) (place z))
      rw [compose,copies] at geom
      have dx := congrArg Prod.fst geom
      have dy := congrArg Prod.snd geom
      change (coord _).1 - (coord _).1 = (linear h (shift i)).1 at dx
      change (coord _).2 - (coord _).2 = (linear h (shift i)).2 at dy
      apply Nat.cast_injective (R:=ℤ)
      simp only [Nat.cast_add,offset_eq,w,cast_weight,Equiv.trans_apply,delta,linWeight]
      linear_combination dx+(c:ℤ)*dy
    have part := rows_of_tiling orient off K w (weight c) (fun h => cover.trans (act h)) mv
    rw [board_sum] at part
    have tile_miss : ¬ cyclotomic p ℤ ∣ ∑ z : P, (X:ℤ[X])^(w 1 z) := by
      have ident (z : P) : w 1 z = projectedExponent c z.val := by
        dsimp [w]
        rw [identity]
        have v := coordinates z
        have dx := congrArg Prod.fst v
        have dy := congrArg Prod.snd v
        simp only [coord] at dx dy
        simp [weight,projectedExponent,←dx,←dy]
      rw [← Finset.sum_attach P (fun a => (X:ℤ[X])^(projectedExponent c a))] at miss
      simpa only [ident,Finset.univ_eq_attach] using miss
    have dv := projected_count cop (shifts orient off) _ _ (1:G) tile_miss part
    convert dv using 2
    apply congrArg Matrix.det
    apply Matrix.ext
    intro h j
    exact (shift_count orient off h j).symm
  let composeMotion (a b : Motion) : Motion :=
    ⟨a.swap.xor b.swap, a.negx.xor (if a.swap then b.negy else b.negx),
      a.negy.xor (if a.swap then b.negx else b.negy)⟩
  let boardMove {p : ℕ} (m : Motion) : Equiv.Perm ((Fin p × Fin p)) :=
    let swap := if m.swap then Equiv.prodComm (Fin p) (Fin p) else Equiv.refl _
    let x := if m.negx then Fin.revPerm else Equiv.refl (Fin p)
    let y := if m.negy then Fin.revPerm else Equiv.refl (Fin p)
    swap.trans (Equiv.prodCongr x y)
  have board_comp {p : ℕ} (a b : Motion) (z : (Fin p × Fin p)) :
      boardMove a (boardMove b z)=boardMove (composeMotion a b) z := by
    rcases a with ⟨sa,xa,ya⟩
    rcases b with ⟨sb,xb,yb⟩
    cases sa <;> cases xa <;> cases ya <;> cases sb <;> cases xb <;> cases yb <;>
      ext <;> simp [boardMove,composeMotion]
  let origin (p : ℕ) (m : Motion) : Cell :=
    (if m.negx then (p:ℤ)-1 else 0, if m.negy then (p:ℤ)-1 else 0)
  have board_formula {p : ℕ} (m : Motion) (z : (Fin p × Fin p)) :
      coord (boardMove m z)=m.move (coord z)+origin p m := by
    obtain ⟨x,y⟩ := z
    have hx := x.isLt
    have hy := y.isLt
    rcases m with ⟨s,a,b⟩
    cases s <;> cases a <;> cases b <;> apply Prod.ext <;>
      simp [boardMove,coord,origin,Motion.move,Fin.val_rev] <;> omega
  have linear_sub (m : Motion) (u v : Cell) :
      m.move u-m.move v=m.move (u-v) := by
    rcases m with ⟨s,a,b⟩
    cases s <;> cases a <;> cases b <;> ext <;> simp [Motion.move] <;> abel
  have move_inj (m : Motion) : Function.Injective m.move := by
    rcases m with ⟨s,a,b⟩
    cases s <;> cases a <;> cases b <;> rintro ⟨x,y⟩ ⟨z,w⟩ eq <;>
      simpa [Motion.move,Prod.ext_iff,and_comm] using eq
  have point_bounds {p : ℕ} {a : Cell} (mem : a∈board p) :
      0 ≤ a.1 ∧ a.1 < (p:ℤ) ∧ 0 ≤ a.2 ∧ a.2 < (p:ℤ) := by
    exact bounds_of_board (S:=board p) (fun _ h=>h) a mem
  let locate {p : ℕ} (a : Cell) (mem : a∈board p) : (Fin p × Fin p) :=
    have h := point_bounds mem
    (⟨a.1.toNat,by omega⟩,⟨a.2.toNat,by omega⟩)
  have located {p : ℕ} (a : Cell) (mem : a∈board p) :
      coord (locate a mem)=a := by
    have h := point_bounds mem
    ext <;> simp [coord,locate] <;> omega
  have coord_mem {p : ℕ} (z : (Fin p × Fin p)) : coord z ∈ board p :=
    Finset.mem_image.mpr ⟨(z.1.val,z.2.val),by simp,rfl⟩
  have coord_inj (p : ℕ) : Function.Injective (@coord p) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have dx := congrArg Prod.fst eq
    have dy := congrArg Prod.snd eq
    change (a.val:ℤ)=(c.val:ℤ) at dx
    change (b.val:ℤ)=(d.val:ℤ) at dy
    exact Prod.ext (Fin.ext (by exact_mod_cast dx)) (Fin.ext (by exact_mod_cast dy))
  have official_counts {G : Type} [Group G] [Fintype G] [DecidableEq G]
      {p : ℕ} (hp : p.Prime) (P : Finset Cell) (mass : P.card=p) (inside : P⊆board p)
      (noRow : ∀ y,P≠rowBar p y) (noCol : ∀ x,P≠columnBar p x)
      (sym : G → Motion) (identity : sym 1=⟨false,false,false⟩)
      (comp : ∀ h g,sym (h*g)=composeMotion (sym h) (sym g))
      (orient : Fin p → G) (v : Fin p → Cell)
      (fits : ∀ i,copy P (sym (orient i)) (v i) ⊆ board p)
      (apart : ∀ i j,i≠j → copy P (sym (orient i)) (v i) ∩ copy P (sym (orient j)) (v j)=∅)
      (fills : ∀ z,z∈board p → ∃ i,z∈copy P (sym (orient i)) (v i)) :
      (p:ℤ)^2 ∣ Matrix.det (fun h j : G =>
        ((univ.filter (fun i : Fin p => h*orient i=j)).card:ℤ)) := by
    classical
    let place (z : P) := locate z.val (inside z.property)
    let cell (i : Fin p) (z : P) := (sym (orient i)).move z.val+v i
    have member (i : Fin p) (z : P) : cell i z∈copy P (sym (orient i)) (v i) :=
      mem_image.mpr ⟨z.val,z.property,rfl⟩
    let f (w : Fin p × P) := locate (cell w.1 w.2) (fits _ (member ..))
    have inject : Function.Injective f := by
      rintro ⟨i,z⟩ ⟨j,w⟩ eq
      have same := congrArg coord eq
      change coord (locate (cell i z) (fits i (member i z))) =
        coord (locate (cell j w) (fits j (member j w))) at same
      simp only [located] at same
      by_cases ij : i=j
      · subst j
        have zz : z=w := Subtype.ext (move_inj _ (add_right_cancel same))
        rw [zz]
      · have inter := mem_inter.mpr ⟨member i z,same ▸ member j w⟩
        rw [apart i j ij] at inter
        simp at inter
    have surj : Function.Surjective f := by
      intro b
      obtain ⟨i,mem⟩ := fills _ (coord_mem b)
      obtain ⟨a,ha,eq⟩ := mem_image.mp mem
      refine ⟨(i,⟨a,ha⟩),coord_inj p ?_⟩
      exact (located (cell i ⟨a,ha⟩) (fits i (member i ⟨a,ha⟩))).trans eq
    let e := Equiv.ofBijective f ⟨inject,surj⟩
    refine tiling_determinant hp P mass (bounds_of_board inside) noRow noCol place
      (fun z => located z.val (inside z.property)) (fun h => boardMove (sym h))
      (fun z => by rw [identity]; rfl)
      (fun h g z => by rw [comp]; exact board_comp ..)
      (fun h => (sym h).move) ?_ orient (fun i => v i-origin p (sym (orient i))) e ?_
    · intro h u w
      rw [board_formula,board_formula,←linear_sub]
      abel
    · intro i z
      change coord (locate (cell i z) (fits i (member i z))) - _ = _
      rw [located (cell i z) (fits i (member i z)),board_formula]
      dsimp only [place,cell]
      rw [located z.val (inside z.property)]
      abel
  have horizontal_pattern {n : ℕ} (pos : 0<n) : IsPattern n (rowBar n 0) := by
    classical
    let motion : Motion := ⟨false,false,false⟩
    have cell (i : ℤ) (z : Cell) :
        z∈copy (rowBar n 0) motion (0,i) ↔ ∃ x : ℕ,x<n ∧ z=((x:ℤ),i) := by
      simp only [copy,rowBar,Finset.image_image,mem_image,mem_range]
      constructor
      · rintro ⟨x,lt,rfl⟩
        exact ⟨x,lt,by simp [motion,Motion.move]⟩
      · rintro ⟨x,lt,rfl⟩
        exact ⟨x,lt,by simp [motion,Motion.move]⟩
    have inBoard (x y : ℕ) (hx : x<n) (hy : y<n) : ((x:ℤ),(y:ℤ))∈board n :=
      mem_image.mpr ⟨(x,y),by simp [hx,hy],rfl⟩
    refine ⟨?_,?_,fun _=>motion,fun i=>(0,(i.val:ℤ)),?_,?_,?_⟩
    · simp only [rowBar]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h
        have e := congrArg Prod.fst h
        change (a:ℤ)=(b:ℤ) at e
        exact_mod_cast e
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact inBoard x 0 (mem_range.mp hx) pos
    · intro i z hz
      obtain ⟨x,hx,rfl⟩ := (cell _ _).mp hz
      exact inBoard x i.val hx i.isLt
    · intro i j ne
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨x,hx,ex⟩ := (cell _ _).mp (mem_inter.mp hz).1
      obtain ⟨y,hy,ey⟩ := (cell _ _).mp (mem_inter.mp hz).2
      have e := congrArg Prod.snd (ex.symm.trans ey)
      change (i.val:ℤ)=(j.val:ℤ) at e
      exact ne (Fin.ext (by exact_mod_cast e))
    · intro z hz
      obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp mem
      exact ⟨⟨y,mem_range.mp hy⟩,(cell _ _).mpr ⟨x,mem_range.mp hx,rfl⟩⟩
  have straight_congruent (n : ℕ) (P : Finset Cell)
      (bar : (∃ y,P=rowBar n y) ∨ ∃ x,P=columnBar n x) : Congruent (rowBar n 0) P := by
    rcases bar with ⟨t,rfl⟩|⟨t,rfl⟩
    · refine ⟨⟨false,false,false⟩,(0,t),?_⟩
      simp [copy,rowBar,Finset.image_image,Motion.move,Function.comp_def]
    · refine ⟨⟨true,false,false⟩,(t,0),?_⟩
      simp [copy,rowBar,columnBar,Finset.image_image,Motion.move,Function.comp_def]
  let H1 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n → ¬n.Prime →
    ¬∃ P : Finset Cell, IsPattern n P ∧ ∀ Q : Finset Cell, IsPattern n Q → Congruent P Q
  let H2 : Prop := ∀ p : ℕ, p.Prime → 2<p → ∀ P : Finset Cell, IsPattern p P →
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (s : G → Motion),
      s 1=⟨false,false,false⟩ → (∀ h g, s (h*g)=
        ⟨(s h).swap.xor (s g).swap,
         (s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),
         (s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩) →
      ∀ (m : Fin p → G) (v : Fin p → Cell),
      (∀ i,copy P (s (m i)) (v i) ⊆ board p) →
      (∀ i j,i≠j → copy P (s (m i)) (v i) ∩ copy P (s (m j)) (v j)=∅) →
      (∀ z,z∈board p → ∃ i,z∈copy P (s (m i)) (v i)) →
      (p:ℤ)^2 ∣ Matrix.det (fun h j : G =>
        ((univ.filter (fun i : Fin p => h*m i=j)).card:ℤ))) →
    (∃ y : ℤ,P=(range p).image (fun x : ℕ => ((x:ℤ),y))) ∨
    (∃ x : ℤ,P=(range p).image (fun y : ℕ => (x,(y:ℤ))))
  have main : H1 → H2 → type_of% @OMA.S_oeis_a363381.main := by
    classical
    intro composite residual p odd large
    constructor
    · intro hp
      refine ⟨rowBar p 0,horizontal_pattern (by omega),?_⟩
      intro P pat
      apply straight_congruent
      by_contra nonbar
      have row : ∀ y,P≠rowBar p y := fun y h=>nonbar (Or.inl ⟨y,h⟩)
      have col : ∀ x,P≠columnBar p x := fun x h=>nonbar (Or.inr ⟨x,h⟩)
      apply nonbar
      apply residual p hp (by omega) P pat
      intro G _ _ _ s id comp m v fits apart fills
      exact official_counts hp P pat.1 pat.2.1 row col s id comp m v fits apart fills
    · intro unique
      by_contra np
      exact composite p odd large np unique
  intro composite residual p odd large
  constructor
  · intro hp
    refine ⟨rowBar p 0,horizontal_pattern (by omega),?_⟩
    intro P pat
    apply straight_congruent
    by_contra nonbar
    have row : ∀ y,P≠rowBar p y := fun y h=>nonbar (Or.inl ⟨y,h⟩)
    have col : ∀ x,P≠columnBar p x := fun x h=>nonbar (Or.inr ⟨x,h⟩)
    apply nonbar
    apply residual p hp (by omega) P pat
    intro G _ _ _ s id comp m v fits apart fills
    exact official_counts hp P pat.1 pat.2.1 row col s id comp m v fits apart fills
  · intro unique
    by_contra np
    exact composite p odd large np unique

end OMA.R_oeis_a363381_R2
