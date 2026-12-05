import OMAReductions.R_Erdos340_erdos_340_R1_H2_R1
import Mathlib.Data.Finset.Powerset

/-! Oriented certificates for the missing integers in the Mian–Chowla sequence.
The induction on the greedy algorithm follows the invariant from the project's
accepted proof of the cubic bound by @NoahPuckett-IO (PR 380), and records the witnesses at the stage
at which each integer was first skipped. -/

namespace Erdos340Certificates
open Finset

private lemma greedy_rejection (x : ℕ) (hx : 1 ≤ x) (notmem : x ∉ Set.range greedySidon) :
    ∃ c ∈ Set.range greedySidon, ∃ a ∈ Set.range greedySidon, ∃ b ∈ Set.range greedySidon,
      1 ≤ c ∧ c<a ∧ a≤b ∧ b<x ∧ x+c=a+b := by
  let A (k : ℕ) := (greedySidon.aux k).1.1
  let g := greedySidon
  have inv (k : ℕ) : g k ∈ A k ∧ (∀ a ∈ A k, 1 ≤ a ∧ a ≤ g k) ∧
      (A k : Set ℕ) ⊆ Set.range g ∧ k+1 ≤ g k ∧
      (∀ y : ℕ, 1 ≤ y → y < g k → y ∉ A k →
        ∃ c ∈ A k, ∃ a ∈ A k, ∃ b ∈ A k, c<a ∧ a≤b ∧ b<y ∧ y+c=a+b) := by
    induction k with
    | zero =>
      simp [A,g,greedySidon,greedySidon.aux]
      exact ⟨⟨0,rfl⟩,fun _ _ _ => by omega⟩
    | succ k ih =>
      obtain ⟨hm,bound,sub,growth,reject⟩ := ih
      have ne : (A k).Nonempty := ⟨g k,hm⟩
      have max : (A k).max' ne = g k := le_antisymm (max'_le _ _ _ fun a ha => (bound a ha).2) (le_max' _ _ hm)
      have next : A (k+1)=A k ∪ {g (k+1)} := rfl
      let s := greedySidon.go (A k) (greedySidon.aux k).1.2 (g k+1)
      have gs : g (k+1)=s.val := by
        change (greedySidon.go _ _ (if h : (A k).Nonempty then (A k).max' h + 1 else g k)).1 = _
        rw [dif_pos ne,max]
      have go := s.property
      rw [←gs] at go
      have incl {d : ℕ} (h : d ∈ A k) : d ∈ A (k+1) := by rw [next]; exact mem_union_left _ h
      refine ⟨by rw [next]; simp,?_,?_,by omega,?_⟩
      · intro a ha
        rw [next,mem_union,mem_singleton] at ha
        rcases ha with ha|rfl
        · have := bound a ha; omega
        · omega
      · intro a ha
        change a ∈ A (k+1) at ha
        rw [next,mem_union,mem_singleton] at ha
        exact ha.elim (fun h => sub h) (fun h => ⟨k+1,h.symm⟩)
      · intro y hy low miss
        have miss0 : y ∉ A k := fun h => miss (incl h)
        rcases lt_or_ge y (g k) with earlier|later
        · obtain ⟨c,hc,a,ha,b,hb,order⟩ := reject y hy earlier miss0
          exact ⟨c,incl hc,a,incl ha,b,incl hb,order⟩
        · have later' : g k+1 ≤ y := lt_of_le_of_ne later (fun h => miss0 (h ▸ hm))
          have invalid : ¬ IsSidon ((A k : Set ℕ) ∪ {y}) := by
            intro ok
            simp only [gs,s,greedySidon.go,dif_pos ne] at low
            exact Nat.find_min _ low ⟨later',miss0,by simpa using ok⟩
          rw [Set.IsSidon.insert (greedySidon.aux k).1.2] at invalid
          push Not at invalid
          obtain ⟨_,c,hc,a,ha,h⟩ := invalid
          have cl := bound c hc
          have al := bound a ha
          obtain ⟨b,hb,eq⟩ := h (by omega)
          have bl := bound b hb
          rcases le_total a b with hab|hba
          · exact ⟨c,incl hc,a,incl ha,b,incl hb,by omega,hab,by omega,eq⟩
          · exact ⟨c,incl hc,b,incl hb,a,incl ha,by omega,hba,by omega,by omega⟩
  obtain ⟨_,bound,sub,large,reject⟩ := inv x
  obtain ⟨c,hc,a,ha,b,hb,ord⟩ := reject x hx (by omega) (fun h => notmem (sub h))
  exact ⟨c,sub hc,a,sub ha,b,sub hb,(bound c hc).1,ord⟩

private def smallest (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0
private lemma smallest_cons (c : ℕ) (S : Finset ℕ) (h : ∀ a ∈ S, c ≤ a) : smallest (insert c S)=c := by
  have ne : (insert c S).Nonempty := ⟨c,mem_insert_self ..⟩
  rw [smallest,dif_pos ne]
  exact le_antisymm (min'_le _ _ (mem_insert_self ..))
    (le_min' _ _ _ (fun a ha => (mem_insert.mp ha).elim (fun e => e.ge) (h a)))

/-- Every skipped integer has an earlier ordered certificate, encoded either by
a two-element set (its larger element is repeated) or by a three-element set. -/
theorem prefix_bound (N : ℕ) :
    let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
    N ≤ m + m.choose 2 + m.choose 3 := by
  classical
  let T := Set.range greedySidon ∩ Set.Icc 1 N
  let A := (Set.finite_Icc 1 N |>.subset (show T ⊆ Set.Icc 1 N from Set.inter_subset_right)).toFinset
  have mem (x : ℕ) : x ∈ A ↔ x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ N := by simp [A,T]
  let pair (s : Finset ℕ) := 2*(∑ i ∈ s,i)-3*smallest s
  let triple (s : Finset ℕ) := (∑ i ∈ s,i)-2*smallest s
  have cover : Icc 1 N ⊆ (A ∪ (A.powersetCard 2).image pair) ∪ (A.powersetCard 3).image triple := by
    intro x hx
    obtain ⟨pos,lim⟩ := mem_Icc.mp hx
    by_cases keep : x ∈ Set.range greedySidon
    · exact mem_union_left _ (mem_union_left _ ((mem x).mpr ⟨keep,pos,lim⟩))
    obtain ⟨c,hc,a,ha,b,hb,cp,ca,ab,bx,eq⟩ := greedy_rejection x pos keep
    have hcA := (mem c).mpr ⟨hc,cp,by omega⟩
    have haA := (mem a).mpr ⟨ha,by omega,by omega⟩
    have hbA := (mem b).mpr ⟨hb,by omega,by omega⟩
    have cb : c ≠ b := by omega
    by_cases same : a=b
    · subst b
      apply mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨{c,a},?_,?_⟩))
      · apply mem_powersetCard.mpr
        exact ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hcA,haA],by simp [ca.ne]⟩
      · have mn : smallest {c,a}=c := smallest_cons _ _ (by simpa using ca.le)
        simp only [pair,mn,sum_insert (by simpa using ca.ne : c ∉ ({a} : Finset ℕ)),sum_singleton]
        omega
    · apply mem_union_right _ (mem_image.mpr ⟨{c,a,b},?_,?_⟩)
      · apply mem_powersetCard.mpr
        exact ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hcA,haA,hbA],by simp [ca.ne,cb,same]⟩
      · have mn : smallest {c,a,b}=c := smallest_cons _ _ (by simp [ca.le,show c≤b by omega])
        simp only [triple,mn,sum_insert (by simp [ca.ne,cb] : c ∉ ({a,b} : Finset ℕ)),
          sum_insert (by simpa using same : a ∉ ({b} : Finset ℕ)),sum_singleton]
        omega
  have bound := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have p := card_image_le (s:=A.powersetCard 2) (f:=pair)
  have q := card_image_le (s:=A.powersetCard 3) (f:=triple)
  rw [card_powersetCard] at p q
  have card : A.card=T.ncard := (Set.ncard_eq_toFinset_card T ((Set.finite_Icc 1 N).subset Set.inter_subset_right)).symm
  change N ≤ T.ncard + T.ncard.choose 2 + T.ncard.choose 3
  rw [←card]
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at bound
  omega

/-- The oriented certificates give an exact polynomial version of the cubic
bound, with no unspecified constant or asymptotic error. -/
theorem six_prefix_bound (N : ℕ) :
    let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
    6*N ≤ m^3 + 5*m := by
  have polynomial (m : ℕ) : 2*m.choose 2 + m = m^2 ∧
      6*(m+m.choose 2+m.choose 3) = m^3 + 5*m := by
    induction m with
    | zero => decide
    | succ m ih =>
      have two : (m+1).choose 2 = m+m.choose 2 := by rw [Nat.choose_succ_succ']; simp
      have three : (m+1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ' m 2
      rw [two,three]
      constructor <;> nlinarith only [ih.1,ih.2]
  let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
  exact (Nat.mul_le_mul_left 6 (prefix_bound N)).trans_eq (polynomial m).2

end Erdos340Certificates

-- Credit: @Aranduil
theorem OMA.solution : OMA.R_Erdos340_erdos_340_R1_H2_R1.H1 := Erdos340Certificates.six_prefix_bound

namespace Erdos340Multiplicity
open Finset

end Erdos340Multiplicity
namespace Erdos340Multiplicity
open Finset

end Erdos340Multiplicity
namespace Erdos340Multiplicity
open Finset

end Erdos340Multiplicity
