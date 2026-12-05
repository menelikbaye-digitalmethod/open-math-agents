import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1
import Mathlib
/-! Hyperplane concentration for singular ordered samples. -/

open scoped Matrix
open Matrix
namespace SingularRows

variable {ι W : Type} [DecidableEq ι] [Fintype ι] (v : W → ι → ℝ)

def erased (i : ι) (y : {j : ι // j ≠ i} → W) : Matrix ι ι ℝ :=
  Matrix.of fun j => if h : j = i then 0 else v (y ⟨j,h⟩)

lemma erased_singular (i : ι) (y : {j : ι // j ≠ i} → W) :
    (erased v i y).det = 0 :=
  det_eq_zero_of_row_eq_zero i (by simp [erased])

noncomputable def normal (i : ι) (y : {j : ι // j ≠ i} → W) : ι → ℝ :=
  (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose

lemma pivot (x : ι → W) (h : (Matrix.of fun i j => v (x i) j).det = 0) :
    ∃ i, dotProduct (v (x i)) (normal v i fun j => x j.val) = 0 := by
  let A := Matrix.of fun i j => v (x i) j
  obtain ⟨c, hc, hleft⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hz
    exact hc (funext hz)
  let y : {j : ι // j ≠ i} → W := fun j => x j.val
  let a := normal v i y
  have hz : erased v i y *ᵥ a = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose_spec.2
  have hoff (j : ι) (hj : j ≠ i) : (A *ᵥ a) j = 0 := by
    simpa [Matrix.mulVec, erased, hj, A, y] using congrFun hz j
  have hsum : ∑ j, c j * (A *ᵥ a) j = 0 := by
    change c ⬝ᵥ (A *ᵥ a) = 0
    rw [dotProduct_mulVec, show c ᵥ* A = 0 from hleft, zero_dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hoff j hj]) (by simp)] at hsum
  exact ⟨i,(mul_eq_zero.mp hsum).resolve_left hi⟩
end SingularRows

namespace SingularRows
open scoped Matrix
open Matrix Finset
variable {ι W : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι] [Fintype W]
variable (v : W → ι → ℝ)
open scoped Classical in
lemma packing (δ : ℝ) (hδ : 0 < δ)
    (mass : δ * (Fintype.card W : ℝ) ^ Fintype.card ι ≤
        ((univ.filter (fun x : ι → W => (Matrix.of fun i j => v (x i) j).det = 0)).card : ℝ)) :
    ∃ a : ι → ℝ, a ≠ 0 ∧
      δ / Fintype.card ι * Fintype.card W ≤
       ((univ.filter fun p => dotProduct (v p) a = 0).card : ℝ) := by
  classical
  let n := Fintype.card ι
  let m := Fintype.card W
  let T := δ / n * m
  let E (i : ι) := univ.filter fun x : ι → W =>
    dotProduct (v (x i)) (normal v i fun j => x j.val) = 0
  by_contra! hn
  by_cases hm : m = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have ha : (fun _ : ι => (1:ℝ)) ≠ 0 := fun h => by simpa using congrFun h i
    have hh := hn _ ha
    change Fintype.card W = 0 at hm
    simp [hm] at hh
    exact (Nat.cast_nonneg _).not_gt hh
  have hmain : (univ.filter (fun x : ι → W => (Matrix.of fun i j => v (x i) j).det = 0)) ⊆ univ.biUnion E := by
    intro x hx
    obtain ⟨i, hi⟩ := pivot v x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hcard := (card_le_card hmain).trans (card_biUnion_le)
  have each (i : ι) : ((E i).card : ℝ) < m ^ (n-1) * T := by
    let r (x : ι → W) (j : {j : ι // j ≠ i}) := x j.val
    let F (y : {j : ι // j ≠ i} → W) := univ.filter fun p => dotProduct (v p) (normal v i y) = 0
    have hf (y : {j : ι // j ≠ i} → W) :
        (((E i).filter fun x => r x = y).card : ℝ) < T := by
      have hle : ((E i).filter fun x => r x = y).card ≤ (F y).card := by
        apply card_le_card_of_injOn (fun x => x i)
        · intro x hx
          obtain ⟨hx, hy⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_univ _, hy ▸ (mem_filter.mp hx).2⟩
        · intro x hx z hz h
          apply (Equiv.funSplitAt i W).injective
          exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
      exact (Nat.cast_le.mpr hle).trans_lt (hn _ (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose_spec.1)
    have hcount := card_eq_sum_card_fiberwise (s := E i) (t := univ) (f := r) (fun _ _ => mem_univ _)
    have : Nonempty W := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hm)
    rw [hcount, Nat.cast_sum]
    calc
      _ < ∑ _y : {j : ι // j ≠ i} → W, T :=
        sum_lt_sum_of_nonempty univ_nonempty fun y _ => hf y
      _ = _ := by simp [m,n,Fintype.card_subtype_compl]
  have H : δ * (m : ℝ)^n < ∑ _i : ι, (m:ℝ)^(n-1)*T :=
    (mass.trans (show _ ≤ ∑ i, ((E i).card : ℝ) by exact_mod_cast hcard)).trans_lt
      (by simpa using sum_lt_sum_of_nonempty univ_nonempty (fun i _ => each i))
  have hnpos : 0 < n := Fintype.card_pos
  have hnreal : (n:ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hexp : (m:ℝ) ^ n = (m:ℝ)^(n-1)*m := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  rw [hexp] at H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  change δ * ((m:ℝ)^(n-1)*m) < (n:ℝ)*((m:ℝ)^(n-1)*(δ/n*m)) at H
  have heq : (n:ℝ)*((m:ℝ)^(n-1)*(δ/n*m)) = δ * ((m:ℝ)^(n-1)*m) := by
    field_simp
  rw [heq] at H
  exact (lt_irrefl _ H)
end SingularRows

/- SingularRows packing from the @Rexarrior archives #77038.H2, #76544.H2,
#74805.H3; hyperplane sampling approach of @cristian-frunze (#71415). Target by @bennybuoy. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1.H2 := by
  classical
  intro E _ _ _ A S v c hc hS m mass
  let d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let row (p : ↥S) (j : Fin d) := v p.val (b j)
  have ev (p : ↥S) (a : Fin d → ℝ) : v p.val (b.equivFun.symm a) = dotProduct (row p) a := by
    simp [Module.Basis.equivFun_symm_apply,dotProduct,row,mul_comm] <;> rfl
  let bad := Finset.univ.filter (fun u : Fin m → ↥S =>
    ¬ Function.Injective (fun x : E => fun j => v (u j).val x))
  let sing := Finset.univ.filter (fun u : Fin d → ↥S =>
    (Matrix.of (fun i j => row (u i) j)).det = 0)
  have drop (u : Fin m → ↥S) (hu : u ∈ bad) : (fun i : Fin d => u i.succ) ∈ sing := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Matrix.exists_mulVec_eq_zero_iff.mp ?_⟩
    have hh := (Finset.mem_filter.mp hu).2
    simp only [Function.Injective,not_forall] at hh
    obtain ⟨x,y,h⟩ := hh
    have he : (fun j => v (u j).val x) = (fun j => v (u j).val y) ∧ x ≠ y := by tauto
    refine ⟨b.equivFun (x-y),fun h0 => he.2 (sub_eq_zero.mp (b.equivFun.map_eq_zero_iff.mp h0)),?_⟩
    funext i
    change dotProduct (row (u i.succ)) (b.equivFun (x-y)) = 0
    rw [← ev,b.equivFun.symm_apply_apply,map_sub,sub_eq_zero]
    exact congrFun he.1 i.succ
  have card : bad.card ≤ S.card * sing.card := by
    rw [← Finset.card_attach (s := S),← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun u : Fin m → ↥S => (u 0,fun i : Fin d => u i.succ))
    · exact fun u hu => Finset.mem_product.mpr ⟨Finset.mem_attach ..,drop u hu⟩
    · intro u _ w _ h
      funext j
      exact Fin.cases (congrArg Prod.fst h) (fun i => congrFun (congrArg Prod.snd h) i) j
  have pos : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hs : c*(S.card:ℝ)^d ≤ sing.card := by
    apply le_of_mul_le_mul_right (a := (S.card:ℝ)) _ pos
    have h := mass.trans (Nat.cast_le.mpr card)
    dsimp only [m] at h
    rw [pow_succ,Nat.cast_mul] at h
    nlinarith
  by_cases hd : d=0
  · have emp : sing = ∅ := by
      have : IsEmpty (Fin d) := ⟨fun i => by have := i.isLt; omega⟩
      apply Finset.filter_eq_empty_iff.mpr
      intro u _
      simp
    simp [emp,hd] at hs
    linarith
  have : NeZero d := ⟨hd⟩
  obtain ⟨a,ha,h⟩ := SingularRows.packing row c hc (by simpa [sing] using hs)
  refine ⟨b.equivFun.symm a,fun h => ha (b.equivFun.symm.map_eq_zero_iff.mp h),?_⟩
  have hfrac : c / (m : ℝ) ≤ c / (d : ℝ) := by
    apply div_le_div_of_nonneg_left hc.le (by exact_mod_cast Nat.pos_of_ne_zero hd)
    exact_mod_cast Nat.le_succ d
  apply (mul_le_mul_of_nonneg_right hfrac pos.le).trans
  simp only [Fintype.card_fin,Fintype.card_coe] at h
  apply h.trans
  exact_mod_cast Finset.card_le_card_of_injOn (fun p : ↥S => p.val) (fun p hp =>
    Finset.mem_filter.mpr ⟨p.property,(ev p a).trans (Finset.mem_filter.mp hp).2⟩) Subtype.val_injective.injOn
