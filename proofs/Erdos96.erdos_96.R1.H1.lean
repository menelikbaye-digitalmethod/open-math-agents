import OMAReductions.R_Erdos96_erdos_96_R1
open EuclideanGeometry

namespace GeoRacer

theorem dd (p q : ℝ²) : dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq,sq_abs]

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

end GeoRacer
open Filter Asymptotics
namespace GeoRacer

theorem count_pairs {n : ℕ} (A : Finset ℝ²) (e : Fin n ≃ ↥A)
    (x y : Fin n → ℝ)
    (distances : ∀ i j, dist ((e i).val) ((e j).val)^2=(x i-x j)^2+(y i-y j)^2) :
    unitDistNum A ≤ ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1<p.2 ∧ (x p.1-x p.2)^2+(y p.1-y p.2)^2=1).card := by
  classical
  unfold unitDistNum
  apply Finset.card_le_card_of_surjOn (fun p : Fin n × Fin n => s((e p.1).val,(e p.2).val))
  intro q hq
  obtain ⟨hA,hD⟩ := Finset.mem_filter.mp hq
  have he : s(q.out.1,q.out.2)=q := q.out_eq
  rw [← he] at hA
  obtain ⟨hu,hv⟩ := Finset.mk_mem_sym2_iff.mp hA
  let i := e.symm ⟨q.out.1,hu⟩
  let j := e.symm ⟨q.out.2,hv⟩
  have ei : (e i).val=q.out.1 := congrArg Subtype.val (e.apply_symm_apply _)
  have ej : (e j).val=q.out.2 := congrArg Subtype.val (e.apply_symm_apply _)
  have h1 : dist (e i).val (e j).val=1 := by rwa [ei,ej]
  have hn : i ≠ j := by intro h; rw [h,dist_self] at h1; norm_num at h1
  have mk (u v : Fin n) (hlt : u<v) (hd : dist (e u).val (e v).val=1) :
      (u,v) ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
        p.1<p.2 ∧ (x p.1-x p.2)^2+(y p.1-y p.2)^2=1) := by
    apply Finset.mem_filter.mpr
    refine ⟨by simp,hlt,?_⟩
    rw [← distances,hd]
    norm_num
  rcases lt_or_gt_of_ne hn with hij|hji
  · refine ⟨(i,j),mk i j hij h1,?_⟩
    simpa only [ei,ej] using he
  · refine ⟨(j,i),mk j i hji ((dist_comm _ _).trans h1),?_⟩
    simpa only [ei,ej] using (Sym2.eq_swap.trans he)

end GeoRacer

theorem OMA.solution : OMA.R_Erdos96_erdos_96_R1.H1 := by
  classical
  rintro ⟨C,hC⟩
  refine isBigO_iff.2 ⟨(C:ℝ),eventually_atTop.2 ⟨1,fun n hn => ?_⟩⟩
  have hb : Erdos96.maxConvexUnitDistances n ≤ C*n := by
    apply csSup_le'
    rintro m ⟨A,hA,hc,rfl⟩
    subst n
    let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let p (i : Fin A.card) : ℝ² := (e i).val
    let j0 : Fin A.card := ⟨0,by omega⟩
    let x (i : Fin A.card) := p i 0-p j0 0
    let y (i : Fin A.card) := p i 1-p j0 1
    have pinj : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
    apply (GeoRacer.count_pairs A e x y ?_).trans (hC A.card hn x y (by simp [x,j0]) (by simp [y,j0]) ?_ ?_)
    · intro i j
      rw [GeoRacer.dd]
      dsimp [x,y,p]
      ring
    · intro i j h
      by_contra! eqv
      apply h
      apply pinj
      apply PiLp.ext
      intro t
      fin_cases t
      · exact sub_left_inj.mp eqv.1
      · exact sub_left_inj.mp eqv.2
    · intro i w hw hs hz
      by_contra! eqv
      apply GeoRacer.bary A p (fun j => (e j).property) pinj hc i w hw hs hz
      intro t
      have sumcoord (l : Fin 2) (eqw : (∑ j,w j*(p j l-p j0 l))=p i l-p j0 l) :
          ∑ j,w j*p j l=p i l := by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul] at eqw
        linarith
      fin_cases t
      · exact sumcoord 0 eqv.1
      · exact sumcoord 1 eqv.2
  simpa only [Real.norm_eq_abs, Nat.abs_cast] using (show (Erdos96.maxConvexUnitDistances n : ℝ) ≤ (C:ℝ)*n by exact_mod_cast hb)
