import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
A digon settles the conclusion immediately. At outdegree one a periodic
orbit of a successor function gives the required cycle. Otherwise keep
exactly r outgoing edges at each vertex. A proper reachable set is closed
under outgoing edges, so the degree bound survives restriction and the
cycle bound only gets smaller. Double counting shows that an oriented
graph of minimum outdegree r still has order greater than 2r.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1

open Finset Function
open OMA.S_opg_caccetta_haggkvist_conjecture

private def Oriented {V : Type} (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ G.Adj v u

private def Strong {V : Type} (G : Digraph V) : Prop :=
  ∀ u v, Relation.ReflTransGen G.Adj u v

private theorem map_cycle {V W : Type} {G : Digraph V} {D : Digraph W} {k : ℕ}
    (f : V → W) (hf : Injective f) (hmap : ∀ u v, G.Adj u v → D.Adj (f u) (f v))
    (hc : HasDirectedCycleOfLength G k) : HasDirectedCycleOfLength D k := by
  obtain ⟨hk,c,hc,he⟩ := hc
  exact ⟨hk,f ∘ c,hf.comp hc,fun i => hmap _ _ (he i)⟩

private theorem digon {V : Type} {G : Digraph V} {u v : V}
    (hne : u ≠ v) (huv : G.Adj u v) (hvu : G.Adj v u) :
    HasDirectedCycleOfLength G 2 := by
  let c : Fin 2 → V := ![u,v]
  have h₀ : (finRotate 2) 0 = 1 := by decide
  have h₁ : (finRotate 2) 1 = 0 := by decide
  refine ⟨by decide,c,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c]
  · intro i
    fin_cases i
    · change G.Adj (c 0) (c ((finRotate 2) 0))
      simpa [c,h₀] using huv
    · change G.Adj (c 1) (c ((finRotate 2) 1))
      simpa [c,h₁] using hvu

private theorem cycle_of_successor {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hl : ∀ v, ¬ G.Adj v v) (f : V → V) (hf : ∀ v, G.Adj v (f v)) :
    ∃ k ≤ Fintype.card V, HasDirectedCycleOfLength G k := by
  classical
  let start : V := Classical.choice inferInstance
  have repeated : ∃ i j : ℕ, i < j ∧ f^[i] start = f^[j] start := by
    have h : ¬ Injective (fun n : ℕ => f^[n] start) := not_injective_infinite_finite _
    unfold Injective at h
    push Not at h
    obtain ⟨i,j,e,hn⟩ := h
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ⟨i,j,hlt,e⟩
    · exact ⟨j,i,hlt,e.symm⟩
  obtain ⟨i,j,hij,heq⟩ := repeated
  let x := f^[i] start
  have hp : IsPeriodicPt f (j-i) x := by
    change f^[j-i] (f^[i] start) = f^[i] start
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  let k := minimalPeriod f x
  have hk : 0 < k := IsPeriodicPt.minimalPeriod_pos (Nat.sub_pos_of_lt hij) hp
  have hper : f^[k] x = x := isPeriodicPt_minimalPeriod f x
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have he : k = 1 := by omega
    have he' : f x = x := by simpa [he] using hper
    exact hl x (by simpa only [he'] using hf x)
  let c (i : Fin k) := f^[i.val] x
  refine ⟨k,minimalPeriod_le_card,hk₂,c,?_,?_⟩
  · intro i j e
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt e)
  · intro i
    letI := i.neZero
    have next : (finRotate k i).val = (i.val+1)%k := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    change G.Adj (f^[i.val] x) (f^[(finRotate k i).val] x)
    rw [next]
    by_cases he : i.val+1 < k
    · rw [Nat.mod_eq_of_lt he, iterate_succ_apply']
      exact hf _
    · have he' : i.val+1 = k := by have := i.isLt; omega
      rw [he', Nat.mod_self, iterate_zero_apply]
      have hx : f (f^[i.val] x) = x :=
        (iterate_succ_apply' (f := f) i.val x).symm.trans (by
          change f^[i.val+1] x = x
          rwa [he'])
      simpa only [hx] using hf (f^[i.val] x)

private theorem sparse_order {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r : ℕ} (ho : Oriented G) (hd : ∀ v, r ≤ outdegree G v) :
    2*r < Fintype.card V := by
  classical
  let incoming (v : V) := univ.filter (fun w => G.Adj w v)
  have at_vertex (v : V) : outdegree G v + (incoming v).card ≤ Fintype.card V-1 := by
    let outgoing := univ.filter fun w => G.Adj v w
    have hd' : Disjoint outgoing (incoming v) := by
      apply Finset.disjoint_left.mpr
      intro w hw hwi
      exact ho v w (mem_filter.mp hw).2 (mem_filter.mp hwi).2
    have hsub : outgoing ∪ incoming v ⊆ univ.erase v := by
      intro w hw
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro he
      subst v
      rcases mem_union.mp hw with hv | hv
      · exact ho w w (mem_filter.mp hv).2 (mem_filter.mp hv).2
      · exact ho w w (mem_filter.mp hv).2 (mem_filter.mp hv).2
    change outgoing.card + (incoming v).card ≤ Fintype.card V - 1
    rw [← card_union_of_disjoint hd']
    simpa [card_erase_of_mem (mem_univ v)] using card_le_card hsub
  have balance : (∑ v, outdegree G v) = ∑ v, (incoming v).card := by
    simpa [outdegree,incoming,bipartiteAbove,bipartiteBelow] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V)) (t := univ) G.Adj)
  have lower : r * Fintype.card V ≤ ∑ v, outdegree G v := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := (univ : Finset V)) (fun v _ => hd v))
  have upper : (∑ v, outdegree G v) + (∑ v, (incoming v).card) ≤
      (Fintype.card V-1)*Fintype.card V := by
    rw [← sum_add_distrib]
    simpa [Nat.mul_comm] using (sum_le_sum (s := (univ : Finset V)) (fun v _ => at_vertex v))
  have hmul : (2*r)*Fintype.card V ≤ (Fintype.card V-1)*Fintype.card V := by
    calc
      _ = r*Fintype.card V + r*Fintype.card V := by ring
      _ ≤ _ := (Nat.add_le_add lower (balance ▸ lower)).trans upper
  have h := Nat.le_of_mul_le_mul_right hmul (Fintype.card_pos (α := V))
  have hpos := Fintype.card_pos (α := V)
  omega

/-- The remaining outdegree-two case, with strong connectivity and exact degree. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    Oriented G → Strong G → (∀ v, outdegree G v = 2) → 4 < Fintype.card V →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ)/2⌉₊ ∧ HasDirectedCycleOfLength G k

/-- The remaining out-regular case at degree at least three. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    3 ≤ r → Oriented G → Strong G → (∀ v, outdegree G v = r) → 2*r < Fintype.card V →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ)/r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2.H2 := by
  intro h₁ h₂ V _ _ G _ r hr hl hd hsize
  classical
  have trim_and_restrict :
      ∀ (n : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
        Fintype.card V = n → 2 ≤ r → Oriented G → (∀ v, r ≤ outdegree G v) →
        ∃ k, k ≤ ⌈(Fintype.card V : ℚ)/r⌉₊ ∧ HasDirectedCycleOfLength G k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ r hn hr ho hd
      classical
      have trim (v : V) : ∃ S ⊆ univ.filter (G.Adj v), S.card = r :=
        exists_subset_card_eq (hd v)
      choose neighbors hsub hcard using trim
      let D : Digraph V := ⟨fun v w => w ∈ neighbors v⟩
      letI : DecidableRel D.Adj := fun v w => (neighbors v).decidableMem w
      have hDG (v w : V) (h : D.Adj v w) : G.Adj v w := (mem_filter.mp (hsub v h)).2
      have hdo : Oriented D := fun v w h h' => ho v w (hDG v w h) (hDG w v h')
      have degree (v : V) : outdegree D v = r := by
        unfold outdegree
        convert hcard v using 1
        congr 1
        ext w
        simp [D]
      have search : ∃ k, k ≤ ⌈(Fintype.card V : ℚ)/r⌉₊ ∧ HasDirectedCycleOfLength D k := by
        by_cases connected : Strong D
        · have hsize := sparse_order D hdo (fun v => (degree v).ge)
          by_cases he : r = 2
          · subst r
            exact h₁ V D hdo connected degree (by omega)
          · exact h₂ V D r (by omega) hdo connected degree hsize
        · unfold Strong at connected
          push Not at connected
          obtain ⟨u,v,huv⟩ := connected
          let S : Set V := {x | Relation.ReflTransGen D.Adj u x}
          let W := ↥S
          letI : Fintype W := Fintype.ofFinite W
          letI : Nonempty W := ⟨⟨u,Relation.ReflTransGen.refl⟩⟩
          let E : Digraph W := ⟨fun x y => D.Adj x.val y.val⟩
          letI : DecidableRel E.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
          let embed : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
          have smaller : Fintype.card W < Fintype.card V := by
            apply Fintype.card_lt_of_injective_not_surjective embed embed.injective
            intro hs
            obtain ⟨z,hz⟩ := hs v
            exact huv (hz ▸ z.property)
          have heo : Oriented E := fun x y => hdo x.val y.val
          have hedeg (x : W) : r ≤ outdegree E x := by
            have same : ((univ.filter (E.Adj x)).map embed) = univ.filter (D.Adj x.val) := by
              ext y
              simp only [mem_map,mem_filter,mem_univ,true_and]
              constructor
              · rintro ⟨z,hz,rfl⟩
                exact hz
              · intro hy
                have hyS : y ∈ S := Relation.ReflTransGen.tail x.property hy
                exact ⟨⟨y,hyS⟩,hy,rfl⟩
            have eqdegree : outdegree E x = outdegree D x.val := by
              simpa [outdegree] using congrArg Finset.card same
            exact (eqdegree.trans (degree x.val)).ge
          obtain ⟨k,hk,hcycle⟩ := ih (Fintype.card W) (by omega) W E r rfl hr heo hedeg
          have hmono : ⌈(Fintype.card W : ℚ)/r⌉₊ ≤ ⌈(Fintype.card V : ℚ)/r⌉₊ :=
            Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast smaller.le) (by positivity))
          exact ⟨k,hk.trans hmono,map_cycle embed embed.injective (fun _ _ h => h) hcycle⟩
      obtain ⟨k,hk,hc⟩ := search
      exact ⟨k,hk,map_cycle id injective_id hDG hc⟩
  by_cases h : ∃ u v, G.Adj u v ∧ G.Adj v u
  · obtain ⟨u,v,huv,hvu⟩ := h
    have hne : u ≠ v := by rintro rfl; exact hl u huv
    have hb : (2 : ℚ) ≤ (Fintype.card V : ℚ)/r := by
      apply (le_div_iff₀ (by exact_mod_cast (by omega : 0 < r))).mpr
      exact_mod_cast hsize.le
    exact ⟨2,by exact_mod_cast hb.trans (Nat.le_ceil _),digon hne huv hvu⟩
  have ho : Oriented G := fun u v huv hvu => h ⟨u,v,huv,hvu⟩
  by_cases he : r = 1
  · subst r
    have exist (v : V) : ∃ w, G.Adj v w := by
      obtain ⟨w,hw⟩ := card_pos.mp (hd v)
      exact ⟨w,(mem_filter.mp hw).2⟩
    choose f hf using exist
    obtain ⟨k,hk,hc⟩ := cycle_of_successor G hl f hf
    exact ⟨k,by simpa using hk,hc⟩
  exact trim_and_restrict (Fintype.card V) V G r rfl (by omega) ho hd

end OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1
