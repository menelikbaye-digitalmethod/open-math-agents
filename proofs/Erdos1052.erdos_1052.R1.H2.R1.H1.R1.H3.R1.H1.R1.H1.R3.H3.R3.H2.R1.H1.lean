import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H2_R1
import Mathlib

namespace RaySupport
open Finset
theorem finite_support {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (f m : ℕ → ℕ) (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (k : ℕ) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
    let U := (range k).biUnion (fun i => (m i).primeFactors)
    (∀ i ≤ k, f i ∈ P) → U.card ≤ S.card+L.card ∧ ∀ i < k, f i ∉ U := by
  classical
  intro P S L U pre
  have sh {j : ℕ} (hj : j ≤ k) : f j+1 ∣ 2*n := by
    obtain ⟨hp,_,hs⟩ := mem_filter.mp (pre j hj)
    have d := dvd_prod_of_mem (fun p => 1+p^n.factorization p) hp
    rwa [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up,hs,pow_one,add_comm 1] at d
  have at_edge {r : ℕ} (hr : r ∈ U) :
      ∃ i < k, r ∈ (m i).primeFactors ∧ r ∣ f (i+1)+1 := by
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hr
    exact ⟨i,mem_range.mp hi,hm,(edge i) ▸ (Nat.dvd_of_mem_primeFactors hm).mul_right _⟩
  have unq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent up
  have off (j : ℕ) (hj : j < k) : f j ∉ U := by
    intro hr
    obtain ⟨i,hi,hm,hd⟩ := at_edge hr
    have dj : f j ∣ f (j+1)+1 := ⟨m j,(edge j).trans (Nat.mul_comm ..)⟩
    have eq := unq _ (pre j (by omega)) _ (pre (i+1) (by omega))
      _ (pre (j+1) (by omega)) hd dj
    have e : i=j := Nat.add_right_cancel (inc.injective eq)
    subst i
    obtain ⟨fp,ft,fe⟩ := mem_filter.mp (pre j (by omega))
    have prime := Nat.prime_of_mem_primeFactors fp
    have nc : ¬f j ∣ 2 := fun d => ft ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
    have square : (f j)^2 ∣ f (j+1)+1 := by
      rw [edge,sq]
      exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors hm) (dvd_refl _)
    have bad := (prime.pow_dvd_iff_le_factorization up.2.ne').mp
      (((prime.coprime_iff_not_dvd.mpr nc).pow_left 2).dvd_of_dvd_mul_left (square.trans (sh (by omega))))
    omega
  let C := P ∩ U
  let Q := P \ L
  have choice (p : ℕ) (hp : p ∈ Q) : ∃ c ∈ P \ C, c ∣ p+1 := by
    obtain ⟨hp,hl⟩ := mem_sdiff.mp hp
    have child : ∃ c ∈ P, c ∣ p+1 := by
      by_contra! bad
      exact hl (mem_filter.mpr ⟨hp,bad⟩)
    obtain ⟨c,hc,hd⟩ := child
    by_cases hh : c ∈ U
    · obtain ⟨i,hi,_,hm⟩ := at_edge hh
      have eq := unq c hc p hp _ (pre (i+1) (by omega)) hd hm
      exact ⟨f i,mem_sdiff.mpr ⟨pre i (by omega),fun a => off i hi (mem_inter.mp a).2⟩,
        eq ▸ ⟨m i,(edge i).trans (Nat.mul_comm ..)⟩⟩
    · exact ⟨c,mem_sdiff.mpr ⟨hc,fun a => hh (mem_inter.mp a).2⟩,hd⟩
  choose! g hg dg using choice
  have nonempty : P.Nonempty := ⟨f 0,pre 0 (Nat.zero_le _)⟩
  let top := P.max' nonempty
  have topmem : top ∈ P := max'_mem _ _
  have top_free (p : ℕ) (hp : p ∈ P) : ¬top ∣ p+1 := by
    intro hd
    obtain ⟨mt,nt,_⟩ := mem_filter.mp topmem
    obtain ⟨mp,np,_⟩ := mem_filter.mp hp
    have pt := Nat.prime_of_mem_primeFactors mt
    have rise := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pt nt
      (Nat.prime_of_mem_primeFactors mp) np hd
    have cap : p ≤ top := le_max' _ _ hp
    have := pt.two_le
    omega
  have topoutside : top ∈ P \ C := by
    refine mem_sdiff.mpr ⟨topmem,fun hit => ?_⟩
    obtain ⟨i,hi,_,d⟩ := at_edge (mem_inter.mp hit).2
    exact top_free _ (pre (i+1) (by omega)) d
  have match_bound : Q.card ≤ ((P \ C).erase top).card := by
    apply card_le_card_of_injOn g
    · intro p hp
      exact mem_erase.mpr ⟨fun e => top_free p (mem_sdiff.mp hp).1 (e ▸ dg p hp),hg p hp⟩
    · intro p hp q hq eq
      apply unq (g p) (mem_sdiff.mp (hg p hp)).1 p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 (dg p hp)
      rw [eq]
      exact dg q hq
  have cle : C.card < L.card := by
    have cl := card_le_card (show C ⊆ P from inter_subset_left)
    have ll := card_le_card (show L ⊆ P from filter_subset _ _)
    have pos := card_pos.mpr (show (P \ C).Nonempty from ⟨top,topoutside⟩)
    rw [card_erase_of_mem topoutside] at match_bound
    simp only [Q,card_sdiff_of_subset (show L ⊆ P from filter_subset _ _),
      card_sdiff_of_subset (show C ⊆ P from inter_subset_left)] at match_bound pos
    omega
  have cover : U ⊆ insert 2 (S ∪ C) := by
    intro r hr
    by_cases rt : r=2
    · exact mem_insert.mpr (.inl rt)
    obtain ⟨i,hi,hm,hd⟩ := at_edge hr
    have prime := Nat.prime_of_mem_primeFactors hm
    have nr : ¬r ∣ 2 := fun d => rt ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
    have rn := (prime.dvd_mul.mp (hd.trans (sh (by omega)))).resolve_left nr
    have mem := Nat.mem_primeFactors.mpr ⟨prime,rn,up.2.ne'⟩
    apply mem_insert_of_mem
    by_cases simple : n.factorization r=1
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem,rt,simple⟩,hr⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,rt,simple⟩)
  have a := card_le_card cover
  have b := card_insert_le 2 (S ∪ C)
  have d := card_union_le S C
  exact ⟨by omega,off⟩

end RaySupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H2_R1.H1 := by
  intro n up f m inc edge k
  exact RaySupport.finite_support up f m inc edge k
