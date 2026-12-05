import OMAReductions.R_Erdos97_erdos_97_variants_k_equidistant_R1

open EuclideanGeometry

namespace GeoRacer

noncomputable def X (a b u v : ℝ) := (a*u+b*v)/(a^2+b^2)
noncomputable def Y (a b u v : ℝ) := (a*v-b*u)/(a^2+b^2)

theorem recover (a b u v : ℝ) (h : 0 < a^2+b^2) :
    a*X a b u v-b*Y a b u v=u ∧ b*X a b u v+a*Y a b u v=v := by
  constructor <;> unfold X Y <;> field_simp <;> ring

theorem length (a b u v t w : ℝ) (h : 0 < a^2+b^2) :
    (X a b u v-X a b t w)^2+(Y a b u v-Y a b t w)^2 =
      ((u-t)^2+(v-w)^2)/(a^2+b^2) := by
  unfold X Y
  field_simp
  ring

theorem dd (p q : ℝ²) : dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq,sq_abs]

theorem affine_sum {ι : Type} [Fintype ι] (w x y : ι → ℝ) (a b c : ℝ)
    (hw : ∑ j,w j=1) : ∑ j, w j*(a*x j+b*y j+c) =
      a*(∑ j,w j*x j)+b*(∑ j,w j*y j)+c := by
  calc
    _ = ∑ j, (a*(w j*x j)+b*(w j*y j)+w j*c) := Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,hw,one_mul]

theorem bary {n : ℕ} (A : Finset ℝ²) (p : Fin n → ℝ²) (hp : ∀ i,p i ∈ A)
    (hinj : Function.Injective p) (hc : ConvexIndep (A : Set ℝ²))
    (i : Fin n) (w : Fin n → ℝ) (hw : ∀ j, 0≤w j) (hs : ∑ j,w j=1) (h0 : w i=0)
    (H : ∀ t : Fin 2, ∑ j,w j*(p j t)=p i t) : False := by
  classical
  let s := Finset.univ.erase i
  have sum_eq (T : Type) [AddCommMonoid T] (f : Fin n → T) (hz : f i=0) :
      ∑ j ∈ s,f j = ∑ j,f j := by
    simpa only [s,hz,add_zero] using Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ i)
  have mem (j : Fin n) (hj : j ∈ s) : p j ∈ convexHull ℝ ((A : Set ℝ²) \ {p i}) := by
    apply subset_convexHull
    exact ⟨hp j, fun h => (Finset.mem_erase.mp hj).1 (hinj h)⟩
  have hmem := (convex_convexHull ℝ ((A : Set ℝ²) \ {p i})).sum_mem
    (fun j (_ : j ∈ s) => hw j) ((sum_eq ℝ w h0).trans hs) mem
  rw [sum_eq (ℝ²) (fun j => w j • p j) (by simp [h0])] at hmem
  have eqv : (∑ j, w j • p j)=p i := by
    apply PiLp.ext
    intro t
    let L : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) t
    change L (∑ j,w j • p j)=L (p i)
    simpa only [map_sum,map_smul,smul_eq_mul] using (show ∑ j, w j * L (p j) = L (p i) from H t)
  exact hc (p i) (hp i) (eqv ▸ hmem)

def Ban (k : ℕ) := ∀ (n : ℕ) (hn : k+1≤n) (x y s : Fin n → ℝ),
    x ⟨0,by omega⟩=0 → y ⟨0,by omega⟩=0 →
    (∀ h : 1<n, x ⟨1,h⟩=1 ∧ y ⟨1,h⟩=0) →
    s ⟨0,by omega⟩=1 → (∀ i,0<s i) →
    (∀ i j, i≠j → x i≠x j ∨ y i≠y j) →
    (∀ i, ∀ w : Fin n → ℝ, (∀ j,0≤w j) → (∑ j,w j=1) → w i=0 →
      (∑ j,w j*x j)≠x i ∨ (∑ j,w j*y j)≠y i) →
    ¬ ∀ i, k ≤ (Finset.univ.filter fun j : Fin n => (x i-x j)^2+(y i-y j)^2=s i).card

theorem fromBan (k : ℕ) (hk : 1≤k) (ban : Ban k) (A : Finset ℝ²)
    (hne : A.Nonempty) (hc : ConvexIndep (A : Set ℝ²)) (prop : Erdos97.HasNEquidistantProperty k A) : False := by
  classical
  choose R hR hcard using (fun p : ↥A => prop p.val p.property)
  obtain ⟨u,hu⟩ := hne
  have hN : k+1≤A.card := by
    let v : ↥A := ⟨u,hu⟩
    have sub : (A.filter fun q => dist u q=R v) ⊆ A.erase u := by
      intro q hq
      obtain ⟨hA,he⟩ := Finset.mem_filter.mp hq
      apply Finset.mem_erase.mpr
      exact ⟨fun eq => by subst q; exact lt_irrefl _ ((dist_self u ▸ he).symm.trans_lt (hR v)),hA⟩
    have hle := (hcard v).trans (Finset.card_le_card sub)
    rw [Finset.card_erase_of_mem hu] at hle
    omega
  let i0 : Fin A.card := ⟨0,by omega⟩
  let i1 : Fin A.card := ⟨1,by omega⟩
  have hn01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0,i1] at this
  let e0 : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0<k) (hcard (e0 i0)))
  obtain ⟨hqA,hqD⟩ := Finset.mem_filter.mp hq
  let q' : ↥A := ⟨q,hqA⟩
  have hneq : e0 i0 ≠ q' := by
    intro h
    have qv : (e0 i0).val=q := congrArg Subtype.val h
    rw [← qv,dist_self] at hqD
    exact (hR (e0 i0)).ne' hqD.symm
  let e := e0.trans (Equiv.swap (e0 i1) q')
  have e00 : e i0 = e0 i0 := Equiv.swap_apply_of_ne_of_ne (fun h => hn01 (e0.injective h)) hneq
  have e11 : e i1=q' := Equiv.swap_apply_left _ _
  let p (i : Fin A.card) : ℝ² := (e i).val
  have pinj : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have hD : dist (p i0) (p i1)=R (e i0) := by simpa only [p,e00,e11] using hqD
  let U (i : Fin A.card) := p i 0-p i0 0
  let V (i : Fin A.card) := p i 1-p i0 1
  let a := U i1
  let b := V i1
  have ds : a^2+b^2=R (e i0)^2 := by
    rw [← hD,dd]
    dsimp [a,b,U,V]
    ring
  have dpos : 0<a^2+b^2 := ds ▸ sq_pos_of_pos (hR _)
  let x (i : Fin A.card) := X a b (U i) (V i)
  let y (i : Fin A.card) := Y a b (U i) (V i)
  let s (i : Fin A.card) := R (e i)^2/(a^2+b^2)
  have back (i : Fin A.card) :
      p i 0=a*x i+(-b)*y i+p i0 0 ∧ p i 1=b*x i+a*y i+p i0 1 := by
    have h := recover a b (U i) (V i) dpos
    change a*x i-b*y i=p i 0-p i0 0 ∧ b*x i+a*y i=p i 1-p i0 1 at h
    constructor <;> linarith [h.1,h.2]
  apply ban A.card hN x y s
  · simp [x,X,U,V,i0]
  · simp [y,Y,U,V,i0]
  · intro h
    change x i1=1 ∧ y i1=0
    change (a*a+b*b)/(a^2+b^2)=1 ∧ (a*b-b*a)/(a^2+b^2)=0
    constructor <;> field_simp <;> ring
  · change (R (e i0))^2/(a^2+b^2)=1
    rw [← ds,div_self dpos.ne']
  · exact fun i => div_pos (sq_pos_of_pos (hR _)) dpos
  · intro i j h
    by_contra! eqv
    have h0 : p i 0=p j 0 := by rw [(back i).1,(back j).1,eqv.1,eqv.2]
    have h1 : p i 1=p j 1 := by rw [(back i).2,(back j).2,eqv.1,eqv.2]
    exact h (pinj (PiLp.ext (fun t => by fin_cases t <;> assumption)))
  · intro i w hw hs hz
    by_contra! eqv
    apply bary A p (fun j => (e j).property) pinj hc i w hw hs hz
    intro t
    fin_cases t
    · change (∑ j,w j*p j 0)=p i 0
      calc
        _ = ∑ j,w j*(a*x j+(-b)*y j+p i0 0) := Finset.sum_congr rfl (fun j _ => by rw [← (back j).1])
        _ = _ := by rw [affine_sum _ _ _ _ _ _ hs,eqv.1,eqv.2,← (back i).1]
    · change (∑ j,w j*p j 1)=p i 1
      calc
        _ = ∑ j,w j*(b*x j+a*y j+p i0 1) := Finset.sum_congr rfl (fun j _ => by rw [← (back j).2])
        _ = _ := by rw [affine_sum _ _ _ _ _ _ hs,eqv.1,eqv.2,← (back i).2]
  · intro i
    let D := A.filter (fun q => dist (p i) q = R (e i))
    let f (q : ↥D) := e.symm ⟨q.val,(Finset.mem_filter.mp q.property).1⟩
    have val (q : ↥D) : p (f q)=q.val := congrArg Subtype.val (e.apply_symm_apply _)
    apply (hcard (e i)).trans
    change D.card ≤ _
    rw [← Finset.card_attach (s:=D)]
    apply Finset.card_le_card_of_injOn f
    · intro q _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have distq : dist (p i) (p (f q))=R (e i) := (val q) ▸ (Finset.mem_filter.mp q.property).2
      rw [show (x i-x (f q))^2+(y i-y (f q))^2 = _ from length a b (U i) (V i) (U (f q)) (V (f q)) dpos]
      change _=(R (e i))^2/(a^2+b^2)
      rw [← distq,dd]
      dsimp [U,V]
      ring
    · intro q _ r _ he
      apply Subtype.ext
      exact (val q).symm.trans ((congrArg p he).trans (val r))

end GeoRacer

theorem OMA.solution : OMA.R_Erdos97_erdos_97_variants_k_equidistant_R1.H1 := by
  rintro ⟨k,hk,hb⟩
  refine ⟨k,fun A hA hc he => GeoRacer.fromBan k hk ?_ A hA hc he⟩
  intro n hn x y s h0 h0' h1 hs hpos hi hw
  obtain ⟨h1x,h1y⟩ := h1 (by omega)
  exact hb n hn x y s h0 h0' h1x h1y hs hpos hi hw
