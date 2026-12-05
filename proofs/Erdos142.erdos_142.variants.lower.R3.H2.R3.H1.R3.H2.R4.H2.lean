import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4
import Mathlib

/-! Arithmetic covers with multiplicity. The positions of a progression in a free set
form another free set. Counting incidences gives the bound for any finite collection
of progressions. Equal adjacent blocks give the tripling inequality of this step.
The affine fiber argument extends the translation used in the earlier proof by
@Louis454545 (#63064). @MartinFoxy provided the first proof of this step (#53907). -/
namespace Erdos142Cover
open Finset Erdos142

private theorem fiber {S : Finset ℕ} {k : ℕ} (free : (S : Set ℕ).IsAPOfLengthFree k)
    (a d L : ℕ) (pos : 0 < d) :
    ((Icc 1 L).filter (fun t => a+d*t∈S)).card ≤ r k L := by
  let f := fun t : ℕ => a+d*t
  have inj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel e)
  apply le_csSup
  · refine ⟨L,?_⟩
    rintro _ ⟨T,sub,_,rfl⟩
    simpa using card_le_card sub
  · refine ⟨_,filter_subset _ _,?_,rfl⟩
    rintro T sub ⟨b,e,sz,eq⟩
    apply free (f '' T) (by rintro _ ⟨x,h,rfl⟩; exact (mem_filter.mp (sub h)).2)
    refine ⟨f b,d*e,?_,?_⟩
    · rwa [ENat.card_image_of_injective _ _ inj]
    · rw [eq]
      ext x
      simp only [Set.mem_image,Set.mem_ofPred_eq,nsmul_eq_mul]
      constructor
      · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
        exact ⟨i,hi,by dsimp [f]; ring⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨_,⟨i,hi,rfl⟩,by dsimp [f]; ring⟩

/-- Each covered point has at least m incidences, counted with the index of its progression. -/
theorem progression_cover {ι : Type*} (J : Finset ι) (a d L : ι → ℕ) (k N m : ℕ)
    (hm : 0 < m) (hd : ∀ i∈J, 0 < d i)
    (covered : ∀ x∈Icc 1 N, m≤((J.sigma (fun i => Icc 1 (L i))).filter
      (fun p => a p.1 + d p.1 * p.2 = x)).card) :
    r k N * m ≤ ∑ i∈J, r k (L i) := by
  apply (Nat.le_div_iff_mul_le hm).mp
  apply csSup_le'
  rintro _ ⟨S,sub,free,rfl⟩
  apply (Nat.le_div_iff_mul_le hm).mpr
  let U := J.sigma (fun i => Icc 1 (L i))
  let f := fun p : (i : ι) × ℕ => a p.1+d p.1*p.2
  calc
    S.card*m = ∑ _x∈S, m := by simp
    _ ≤ ∑ x∈S, (U.filter (fun p => f p=x)).card := sum_le_sum (fun x hx => covered x (sub hx))
    _ = (U.filter (fun p => f p∈S)).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ = ∑ i∈J, ((Icc 1 (L i)).filter (fun t => a i+d i*t∈S)).card := by
      simp only [U,f,filter_sigma,card_sigma]
    _ ≤ _ := sum_le_sum (fun i hi => fiber free _ _ _ (hd i hi))

theorem equal_blocks (k b M : ℕ) : r k (b*M)≤b*r k M := by
  have cover := progression_cover (range b) (·*M) (fun _ => 1) (fun _ => M) k (b*M) 1
    (by decide) (by simp)
  simp only [Nat.mul_one,sum_const,card_range,nsmul_eq_mul] at cover
  apply cover
  intro x hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  have pos : 0<M := by by_contra! h; simp [show M=0 by omega] at hi; omega
  let j := (x-1)/M
  let t := (x-1)%M+1
  have h := Nat.div_add_mod (x-1) M
  have rem := Nat.mod_lt (x-1) pos
  apply card_pos.mpr
  refine ⟨⟨j,t⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr ?_,mem_Icc.mpr ?_⟩,?_⟩⟩
  · exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  · dsimp [t]
    omega
  · dsimp [j,t]
    rw [Nat.mul_comm M] at h
    omega
end Erdos142Cover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4.H2 :=
  Erdos142Cover.equal_blocks 4 3
