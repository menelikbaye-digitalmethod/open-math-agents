import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2

/-!
# Sparse antineighborhoods in Ramsey (4,5)-graphs of order 24

The complete list is due to Angeltveit and McKay, arXiv:1703.08768,
Section 3 and Table 1.  This reduction instead uses edge and triangle
incidences in pointed graphs. Its small-graph input is the minimum edge
count in Ramsey (4,4)-graphs of order 14.
-/

namespace SmallEleven
open Finset
open scoped BigOperators

private theorem incident_bijection {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) (hv : v∈s) :
    ((s.filter (G.Adj v))).card = ((((G.cliqueFinset 2).filter (· ⊆ s))).filter (v∈·)).card := by
  refine Finset.card_nbij (fun x => ({v,x} : Finset V)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨xs,edge⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr
      ⟨?_,by simp [edge.ne]⟩,?_⟩,by simp⟩
    · simpa [SimpleGraph.isClique_pair,edge.ne] using edge
    · simp [insert_subset_iff,hv,xs]
  · intro x hx y hy eqn
    have xx := (Finset.mem_filter.mp hx).2.ne
    have yy := (Finset.mem_filter.mp hy).2.ne
    have eq := congrArg (fun e : Finset V => e.erase v) eqn
    simpa [xx,yy,Ne.symm xx,Ne.symm yy] using eq
  · intro e he
    obtain ⟨insideE,hvE⟩:= Finset.mem_filter.mp he
    obtain ⟨cl,sub⟩:= Finset.mem_filter.mp insideE
    have c := G.mem_cliqueFinset_iff.mp cl
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp c.card_eq
    have ab := c.isClique (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ne
    rcases Finset.mem_insert.mp hvE with rfl|h
    · exact ⟨b,Finset.mem_filter.mpr ⟨sub (by simp),ab⟩,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨a,Finset.mem_filter.mpr ⟨sub (by simp),ab.symm⟩,Finset.pair_comm ..⟩

private theorem degree_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    ∑x∈s, (s.filter (G.Adj x)).card = (((G.cliqueFinset 2).filter (· ⊆ s))).card*2 := by
  have eq (e : Finset V) (he : e∈((G.cliqueFinset 2).filter (· ⊆ s))) : (s.filter (·∈e)).card=2 := by
    have sub := (Finset.mem_filter.mp he).2
    have filter : s.filter (·∈e)=e := by ext x; simp [and_iff_right_of_imp (fun hx => sub hx)]
    rw [filter]
    exact (G.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp he).1).card_eq
  calc
    _ = ∑x∈s, ((((G.cliqueFinset 2).filter (· ⊆ s))).filter (x∈·)).card := Finset.sum_congr rfl (incident_bijection G s)
    _ = ∑e∈((G.cliqueFinset 2).filter (· ⊆ s)), (s.filter (·∈e)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (x:V) (e:Finset V) => x∈e)
    _ = _ := Finset.sum_const_nat eq

private theorem common_cap {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {s t : Finset V} (red : G.CliqueFreeOn s 4) (blue : Gᶜ.CliqueFreeOn s 4)
    {a b : V} (ha : a∈s) (hb : b∈s) (ab : Gᶜ.Adj a b) (sub : t⊆s)
    (both : ∀z∈t, Gᶜ.Adj a z ∧ Gᶜ.Adj b z) : t.card ≤ 3 := by
  have step := (show Gᶜ.CliqueFreeOn s (3+1) from blue).of_succ Gᶜ ha
  have step2 := (show Gᶜ.CliqueFreeOn _ (2+1) from step).of_succ Gᶜ (a:=b) ⟨hb,ab⟩
  have pair := (SimpleGraph.cliqueFreeOn_two Gᶜ).mp step2
  have cl : G.IsClique (t:Set V) := by
    intro x hx y hy ne
    have ex := both x hx
    have ey := both y hy
    have nh := pair (show x∈_ from ⟨⟨sub hx,ex.1⟩,ex.2⟩)
      (show y∈_ from ⟨⟨sub hy,ey.1⟩,ey.2⟩) ne
    by_contra bad
    exact nh ((G.compl_adj ..).mpr ⟨ne,bad⟩)
  by_contra! big
  obtain ⟨w,wt,ws⟩ := Finset.exists_subset_card_eq (s:=t) (show 4≤t.card by omega)
  exact red (t:=w) (fun _ h => sub (wt h)) ⟨cl.subset wt,ws⟩

private theorem local_row {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s H : Finset V} {v z : V} (red : G.CliqueFreeOn s 4)
    (blue : Gᶜ.CliqueFreeOn s 4) (hv : v∈s) (sub : H⊆s)
    (anti : ∀x∈H,Gᶜ.Adj v x) (hz : z∈H) :
    H.card ≤ (H.filter (G.Adj z)).card + 4 := by
  let N := (H.filter (G.Adj z))
  let R := H.erase z \ N
  have subN : N⊆H.erase z := by
    intro x hx
    obtain ⟨xh,edge⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨edge.ne.symm,xh⟩
  have cap : R.card≤3 := by
    apply common_cap G red blue hv (sub hz) (anti z hz)
    · intro x hx
      exact sub (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
    · intro x hx
      obtain ⟨xx,n⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨ne,xh⟩ := Finset.mem_erase.mp xx
      exact ⟨anti x xh,(G.compl_adj _ _).mpr ⟨ne.symm,fun e => n (Finset.mem_filter.mpr ⟨xh,e⟩)⟩⟩
  have cc : R.card+N.card=(H.erase z).card := Finset.card_sdiff_add_card_eq_card subN
  rw [Finset.card_erase_of_mem hz] at cc
  change H.card≤N.card+4
  omega

private theorem deg_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {s t : Finset V} (sub : s⊆t) (x : V) : (s.filter (G.Adj x)).card ≤ (t.filter (G.Adj x)).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ sub)

private theorem covered_degree {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s H : Finset V} (sub : H⊆s) (z a : V) (ha : a∈s)
    (outside : a∉H) (adj : G.Adj a z) : (H.filter (G.Adj z)).card+1 ≤ (s.filter (G.Adj z)).card := by
  let N := (H.filter (G.Adj z))
  have na : a∉N := fun ha => outside (Finset.mem_filter.mp ha).1
  have incl : insert a N ⊆ (s.filter (G.Adj z)) := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_filter.mpr ⟨ha,adj.symm⟩,Finset.filter_subset_filter _ sub⟩
  have h := Finset.card_le_card incl
  rwa [Finset.card_insert_of_notMem na] at h

private theorem nonedge_in_three {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s A : Finset V} {v : V} (red : G.CliqueFreeOn s 4) (hv : v∈s)
    (inc : ∀x∈A, x∈s ∧ G.Adj v x) (size : A.card=3) :
    ∃a∈A, ∃b∈A, Gᶜ.Adj a b := by
  by_contra! no
  have free := (show G.CliqueFreeOn s (3+1) from red).of_succ G hv
  apply free (t:=A) (fun _ h => inc _ h)
  refine ⟨?_,size⟩
  intro a ha b hb ne
  by_contra bad
  exact no a ha b hb ((G.compl_adj ..).mpr ⟨ne,bad⟩)

private theorem count_covered {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s H : Finset V} (red : G.CliqueFreeOn s 4)
    (blue : Gᶜ.CliqueFreeOn s 4) (sub : H⊆s) {a b : V} (ha : a∈s) (hb : b∈s)
    (outa : a∉H) (outb : b∉H) (ab : Gᶜ.Adj a b) :
    H.card≤(H.filter (fun z=>G.Adj a z ∨ G.Adj b z)).card+3 := by
  let C := H.filter (fun z=>G.Adj a z ∨ G.Adj b z)
  have cc : (H \ C).card≤3 := by
    apply common_cap G red blue ha hb ab
    · intro x hx
      exact sub (Finset.mem_sdiff.mp hx).1
    · intro x hx
      obtain ⟨hx,nc⟩ := Finset.mem_sdiff.mp hx
      have none : ¬(G.Adj a x ∨ G.Adj b x) := fun h => nc (Finset.mem_filter.mpr ⟨hx,h⟩)
      exact ⟨(G.compl_adj ..).mpr ⟨fun eq => outa (eq ▸ hx),fun h => none (Or.inl h)⟩,
        (G.compl_adj ..).mpr ⟨fun eq => outb (eq ▸ hx),fun h => none (Or.inr h)⟩⟩
  have sum := Finset.card_sdiff_add_card_eq_card (show C⊆H from Finset.filter_subset ..)
  change H.card≤C.card+3
  omega

theorem edge_floor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (size : s.card=11)
    (red : G.CliqueFreeOn s 4) (blue : Gᶜ.CliqueFreeOn s 4) : 19≤(((G.cliqueFinset 2).filter (· ⊆ s))).card := by
  by_contra! small
  obtain ⟨v,hv,min⟩ := s.exists_min_image (fun j => (s.filter (G.Adj j)).card) (Finset.card_pos.mp (by omega))
  let A := (s.filter (G.Adj v))
  let H := s.erase v \ A
  have memA {a} (h:a∈A) : a∈s ∧ G.Adj v a := Finset.mem_filter.mp h
  have Aincl : A⊆s.erase v := fun x hx => Finset.mem_erase.mpr ⟨(memA hx).2.ne.symm,(memA hx).1⟩
  have Hsub : H⊆s := fun x hx => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
  have anti (x) (hx:x∈H) : Gᶜ.Adj v x := by
    obtain ⟨h,na⟩ := Finset.mem_sdiff.mp hx
    exact (G.compl_adj ..).mpr ⟨(Finset.mem_erase.mp h).1.symm, fun ed => na (Finset.mem_filter.mpr ⟨Hsub hx,ed⟩)⟩
  have dis (x) (h:x∈A) : x∉H := fun hx => (Finset.mem_sdiff.mp hx).2 h
  have dv : (s.filter (G.Adj v)).card=A.card := rfl
  have hc : H.card+A.card=10 := by
    simpa [H,Finset.card_erase_of_mem hv,size] using Finset.card_sdiff_add_card_eq_card Aincl
  have all := degree_sum G s
  have minsum := s.card_nsmul_le_sum (fun j => (s.filter (G.Adj j)).card) ((s.filter (G.Adj v)).card) min
  simp only [nsmul_eq_mul,Nat.cast_id,size,dv] at minsum
  change 11*A.card≤∑x∈s,(s.filter (G.Adj x)).card at minsum
  have few : A.card≤3 := by omega
  have aSum : A.card*A.card≤∑x∈A,(s.filter (G.Adj x)).card := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using A.card_nsmul_le_sum (fun j => (s.filter (G.Adj j)).card) A.card (fun x hx => min x (memA hx).1)
  have pieces : (∑x∈H,(s.filter (G.Adj x)).card)+(∑x∈A,(s.filter (G.Adj x)).card)+A.card=(((G.cliqueFinset 2).filter (· ⊆ s))).card*2 := by
    change (∑x∈s.erase v \ A,(s.filter (G.Adj x)).card)+_+_=_
    rw [Finset.sum_sdiff Aincl,←dv,Finset.sum_erase_add s _ hv,all]
  have base (z) (hz:z∈H) : H.card≤(H.filter (G.Adj z)).card+4 := local_row G red blue hv Hsub anti hz
  by_cases tight : A.card=3
  · have seven : H.card=7 := by omega
    obtain ⟨a,ha,b,hb,ab⟩ := nonedge_in_three G red hv (fun x hx => memA hx) tight
    let P (x:V) := G.Adj a x ∨ G.Adj b x
    have more : H.card≤(H.filter P).card+3 := count_covered G red blue Hsub (memA ha).1 (memA hb).1
      (dis a ha) (dis b hb) ab
    have row (x) (hx:x∈H) : 3+(if P x then 1 else 0)≤(s.filter (G.Adj x)).card := by
      have low := base x hx
      split
      · rename_i hit
        rcases hit with aa|bb
        · have plus := covered_degree G Hsub x a (memA ha).1 (dis a ha) aa
          omega
        · have plus := covered_degree G Hsub x b (memA hb).1 (dis b hb) bb
          omega
      · have mono := deg_mono G Hsub x
        omega
    have hs := Finset.sum_le_sum row
    rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.card_filter] at hs
    simp only [nsmul_eq_mul,seven] at hs
    change 21+(H.filter P).card≤∑x∈H,(s.filter (G.Adj x)).card at hs
    rw [tight] at aSum pieces
    omega
  · have low (x) (hx:x∈H) : H.card-4≤(s.filter (G.Adj x)).card := by
      have := base x hx
      have := deg_mono G Hsub x
      omega
    have hs := H.card_nsmul_le_sum (fun j => (s.filter (G.Adj j)).card) (H.card-4) low
    simp only [nsmul_eq_mul,Nat.cast_id] at hs
    change H.card*(H.card-4)≤∑x∈H,(s.filter (G.Adj x)).card at hs
    have options : A.card=0 ∨ A.card=1 ∨ A.card=2 := by omega
    rcases options with d|d|d
    all_goals
      rw [d] at hc aSum pieces
      have hs' := hs
      first | rw [show H.card=10 by omega] at hs' | rw [show H.card=9 by omega] at hs' | rw [show H.card=8 by omega] at hs'
      omega

end SmallEleven

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1

open Finset
open scoped BigOperators

namespace Counting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_through (k : ℕ) :
    ∑ v : V, (((G.cliqueFinset k).filter (v ∈ ·))).card = (G.cliqueFinset k).card * k := by
  rw [← Finset.sum_const_nat (m := k) (s := G.cliqueFinset k) (f := fun s => s.card)
    (fun s hs => (G.mem_cliqueFinset_iff.mp hs).card_eq)]
  simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (v : V) (s : Finset V) => v ∈ s)
      (s := Finset.univ) (t := G.cliqueFinset k)

theorem through_eq_inside_neighbors (v : V) (k : ℕ) :
    (((G.cliqueFinset (k + 1)).filter (v ∈ ·))).card = (((G.cliqueFinset k).filter (· ⊆ (G.neighborFinset v)))).card := by
  refine Finset.card_bij' (fun s _ => s.erase v) (fun s _ => insert v s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hs
    have h := G.mem_cliqueFinset_iff.mp hm
    refine Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr (by simpa using h.erase_of_mem hv), ?_⟩
    intro x hx
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact (G.mem_neighborFinset _ _).2 (h.isClique hv hmem hne.symm)
  · intro s hs
    obtain ⟨hm, hsub⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr ((G.mem_cliqueFinset_iff.mp hm).insert
      (fun x hx => (G.mem_neighborFinset _ _).mp (hsub hx))), Finset.mem_insert_self ..⟩
  · intro s hs
    exact Finset.insert_erase (Finset.mem_filter.mp hs).2
  · intro s hs
    exact Finset.erase_insert (fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp ((Finset.mem_filter.mp hs).2 h)))

theorem sum_inside_neighbors (k : ℕ) :
    ∑ v : V, (((G.cliqueFinset k).filter (· ⊆ (G.neighborFinset v)))).card =
      (G.cliqueFinset (k + 1)).card * (k + 1) := by
  simp_rw [← through_eq_inside_neighbors]
  exact sum_through G _
theorem inside_one (s : Finset V) : (((G.cliqueFinset 1).filter (· ⊆ s))).card = s.card := by
  symm
  refine Finset.card_nbij (i := fun v => ({v} : Finset V)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr (G.isNClique_one.mpr ⟨_, rfl⟩),
      Finset.singleton_subset_iff.mpr hx⟩
  · intro x _ y _ h
    simpa using h
  · intro c hc
    obtain ⟨hm, sub⟩ := Finset.mem_filter.mp hc
    obtain ⟨v, rfl⟩ := G.isNClique_one.mp (G.mem_cliqueFinset_iff.mp hm)
    exact ⟨v, sub (by simp), rfl⟩

theorem through_two (v : V) : (((G.cliqueFinset 2).filter (v ∈ ·))).card = G.degree v := by
  rw [show 2 = 1 + 1 by decide, through_eq_inside_neighbors, inside_one, G.card_neighborFinset_eq_degree]

theorem sum_degrees_eq : ∑ v, G.degree v = (G.cliqueFinset 2).card * 2 := by
  simpa only [through_two] using sum_through G 2

theorem edge_ends_weight (w : V → ℕ) :
    ∑ e ∈ G.cliqueFinset 2, (∑ x ∈ e, w x) = ∑ v, (G.degree v) * w v := by
  have h (s : Finset V) : (Finset.univ : Finset V).filter (· ∈ s) = s := by ext; simp
  have it := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
    (fun (s : Finset V) (v : V) => v ∈ s) (s := G.cliqueFinset 2) (t := Finset.univ)
    (f := fun _ v => w v)
  simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, h, ← through_two] using it

theorem edge_balance (s : Finset V) (hs : s ∈ G.cliqueFinset 2) :
    (Finset.univ.filter (fun v => s ⊆ (G.neighborFinset v)ᶜ)).card + (∑ x ∈ s, G.degree x) =
    Fintype.card V + (Finset.univ.filter (fun v => s ⊆ G.neighborFinset v)).card := by
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (G.mem_cliqueFinset_iff.mp hs).card_eq
  have no : Finset.univ.filter (fun v => ({a,b} : Finset V) ⊆ (G.neighborFinset v)ᶜ) =
      (G.neighborFinset a ∪ G.neighborFinset b)ᶜ := by
    ext x
    simp [Finset.insert_subset_iff, SimpleGraph.adj_comm]
  have both : Finset.univ.filter (fun v => ({a,b} : Finset V) ⊆ G.neighborFinset v) =
      G.neighborFinset a ∩ G.neighborFinset b := by
    ext x
    simp [Finset.insert_subset_iff, SimpleGraph.adj_comm]
  rw [no, both, Finset.sum_pair ne]
  have hu := Finset.card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  have hc := Finset.card_compl_add_card (G.neighborFinset a ∪ G.neighborFinset b)
  simp only [G.card_neighborFinset_eq_degree] at hu
  omega

theorem sum_anti_add_degree_square :
    (∑ v : V, (((G.cliqueFinset 2).filter (· ⊆ (G.neighborFinset v)ᶜ))).card) + ∑ v : V, (G.degree v)^2 =
      Fintype.card V * (G.cliqueFinset 2).card + 3 * (G.cliqueFinset 3).card := by
  have swap (A : V → Finset V) : (∑ s ∈ G.cliqueFinset 2, (Finset.univ.filter (fun v => s ⊆ A v)).card) =
      ∑ v, (((G.cliqueFinset 2).filter (· ⊆ (A v)))).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (s : Finset V) (v : V) => s ⊆ A v)
  have h := Finset.sum_congr (s₁ := G.cliqueFinset 2) rfl (edge_balance G)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, edge_ends_weight, swap, swap,
    sum_inside_neighbors] at h
  simpa [pow_two, Nat.mul_comm] using h
theorem anti_edges_eq (v : V) : ((G.cliqueFinset 2).filter (· ⊆ (G.neighborFinset v)ᶜ)) =
    ((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v))) := by
  rw [G.neighborFinset_compl]
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs, sub⟩
    refine ⟨hs, fun x hx => Finset.mem_sdiff.mpr ⟨sub hx, ?_⟩⟩
    simp only [Finset.mem_singleton]
    rintro rfl
    have hc := G.mem_cliqueFinset_iff.mp hs
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hc.card_eq
    obtain he | he := Finset.mem_insert.mp hx
    · subst a
      exact (Finset.mem_compl.mp (sub (by simp : b ∈ ({x,b} : Finset V))))
        ((G.mem_neighborFinset _ _).mpr (hc.isClique (by simp) (by simp) ne))
    · obtain rfl : x = b := Finset.mem_singleton.mp he
      exact (Finset.mem_compl.mp (sub (by simp : a ∈ ({a,x} : Finset V))))
        ((G.mem_neighborFinset _ _).mpr (hc.isClique (by simp) (by simp) ne.symm))
  · rintro ⟨hs,sub⟩
    exact ⟨hs, fun x hx => (Finset.mem_sdiff.mp (sub hx)).1⟩

theorem anti_alternative (size : Fintype.card V = 24)
    (noexcess : (G.cliqueFinset 3).card ≤ (G.cliqueFinset 2).card) :
    (∃ v, 2*((((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card + G.degree v ^ 2) < 27*G.degree v) ∨
    (∀ v, 2*((((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card + G.degree v ^ 2) = 27*G.degree v) := by
  have mass := sum_anti_add_degree_square G
  simp_rw [anti_edges_eq G, size] at mass
  let f (v : V) := 2*((((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card + G.degree v ^ 2)
  let g (v : V) := 27*G.degree v
  have le : ∑ v, f v ≤ ∑ v, g v := by
    simp only [f, g, ← Finset.mul_sum, Finset.sum_add_distrib, sum_degrees_eq, mass]
    omega
  change (∃ v, f v < g v) ∨ ∀ v, f v = g v
  by_cases h : ∃v, f v < g v
  · exact Or.inl h
  right
  have hge (v) : g v ≤ f v := le_of_not_gt (fun hv => h ⟨v,hv⟩)
  intro v
  apply le_antisymm _ (hge v)
  by_contra! hl
  have ss := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (fun w _ => hge w) ⟨v, Finset.mem_univ _, hl⟩
  omega
theorem cut_balance (s : Finset V) :
    (∑ v ∈ s, G.degree v) + (((G.cliqueFinset 2).filter (· ⊆ sᶜ))).card =
      (G.cliqueFinset 2).card + (((G.cliqueFinset 2).filter (· ⊆ s))).card := by
  let w (v : V) := if v ∈ s then 1 else 0
  have wt := edge_ends_weight G w
  have h (e : Finset V) (he : e ∈ G.cliqueFinset 2) :
      (∑ x ∈ e, w x) + (if e ⊆ sᶜ then 1 else 0) = 1 + (if e ⊆ s then 1 else 0) := by
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (G.mem_cliqueFinset_iff.mp he).card_eq
    by_cases a ∈ s <;> by_cases b ∈ s <;> simp [w, *, Finset.insert_subset_iff, Finset.sum_pair ne]
  have sm := Finset.sum_congr (s₁ := G.cliqueFinset 2) rfl h
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, wt,
    ← Finset.card_filter] at sm
  simpa [w, Finset.sum_ite_irrel, Finset.sum_filter] using sm

theorem regular_boundary (size : Fintype.card V = 24)
    (boundary : ∀ v, G.degree v = 10 ∧ (((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card = 35) :
    (G.cliqueFinset 2).card = 120 ∧ ∀v, (((G.cliqueFinset 2).filter (· ⊆ (G.neighborFinset v)))).card = 15 := by
  have dg (v) := (boundary v).1
  have e := sum_degrees_eq G
  simp [dg, size] at e
  have edges : (G.cliqueFinset 2).card = 120 := by omega
  refine ⟨edges, fun v => ?_⟩
  have h := cut_balance G (G.neighborFinset v)
  rw [anti_edges_eq, (boundary v).2, edges] at h
  simp [dg, G.card_neighborFinset_eq_degree] at h
  omega
theorem inside_mono {s t : Finset V} (h : s ⊆ t) (k : ℕ) : ((G.cliqueFinset k).filter (· ⊆ s)) ⊆ ((G.cliqueFinset k).filter (· ⊆ t)) := by
  intro e he
  obtain ⟨hm,sub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hm,sub.trans h⟩

theorem sum_inside_within (s : Finset V) (d k : ℕ) (hkd : k ≤ d) :
    ∑ w ∈ s.powersetCard d, (((G.cliqueFinset k).filter (· ⊆ w))).card =
      (((G.cliqueFinset k).filter (· ⊆ s))).card * (s.card-k).choose (d-k) := by
  have coeff (t : Finset V) (ht : t ∈ ((G.cliqueFinset k).filter (· ⊆ s))) :
      ((s.powersetCard d).filter (t ⊆ ·)).card = (s.card-k).choose (d-k) := by
    obtain ⟨hm,sub⟩ := Finset.mem_filter.mp ht
    have hc := (G.mem_cliqueFinset_iff.mp hm).card_eq
    rw [Finset.card_filter_powersetCard_subset t s d sub (hc ▸ hkd), hc]
  calc
    _ = ∑ w ∈ s.powersetCard d, ((((G.cliqueFinset k).filter (· ⊆ s))).filter (· ⊆ w)).card := by
      apply Finset.sum_congr rfl
      intro w hw
      have ws := (Finset.mem_powersetCard.mp hw).1
      congr 1
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1,h.2.trans ws⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    _ = ∑ t ∈ ((G.cliqueFinset k).filter (· ⊆ s)), ((s.powersetCard d).filter (t ⊆ ·)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (w t : Finset V) => t ⊆ w)
    _ = _ := Finset.sum_const_nat coeff

omit [Fintype V] in
private theorem hit_family (F : Finset (Finset V)) (hne : ∀ e ∈ F, e.Nonempty) :
    ∃ U : Finset V, U.card ≤ F.card ∧ ∀ e ∈ F, ∃x∈e, x∈U := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert e F h ih =>
    obtain ⟨x,hx⟩ := hne e (by simp)
    obtain ⟨U, sz, cover⟩ := ih fun f hf => hne f (Finset.mem_insert_of_mem hf)
    refine ⟨insert x U, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h]
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right sz 1)
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact ⟨x,hx,Finset.mem_insert_self ..⟩
      obtain ⟨y,hy,hy'⟩ := cover f hf
      exact ⟨y,hy,Finset.mem_insert_of_mem hy'⟩

theorem three_independence_floor (s : Finset V) (h : Gᶜ.CliqueFreeOn s 4) :
    s.card ≤ (((G.cliqueFinset 2).filter (· ⊆ s))).card + 3 := by
  classical
  obtain ⟨U,sz,hit⟩ := hit_family (((G.cliqueFinset 2).filter (· ⊆ s))) (fun e he => Finset.card_pos.mp
    (by rw [(G.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp he).1).card_eq]; decide))
  have n : (s \ U).card ≤ 3 := by
    by_contra! hn
    obtain ⟨t,ts,ht⟩ := Finset.exists_subset_card_eq (s := s \ U) (show 4 ≤ _ by omega)
    apply h (t := t) (fun x hx => (Finset.mem_sdiff.mp (ts hx)).1)
    refine ⟨?_,ht⟩
    intro x hx y hy ne
    refine (G.compl_adj x y).mpr ⟨ne, fun adj => ?_⟩
    have eg : ({x,y} : Finset V) ∈ ((G.cliqueFinset 2).filter (· ⊆ s)) := by
      apply Finset.mem_filter.mpr
      constructor
      · apply G.mem_cliqueFinset_iff.mpr
        constructor
        · simpa [SimpleGraph.isClique_pair, ne] using adj
        · simp [ne]
      · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp (ts hx)).1,
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (ts hy)).1⟩
    obtain ⟨z,hz,zu⟩ := hit _ eg
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (Finset.mem_sdiff.mp (ts hx)).2 zu
    obtain rfl := Finset.mem_singleton.mp hz
    exact (Finset.mem_sdiff.mp (ts hy)).2 zu
  have su := Finset.card_le_card (show s ⊆ (s \ U) ∪ U from by
    intro x hx
    by_cases mem : x ∈ U
    · exact Finset.mem_union_right _ mem
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,mem⟩))
  have un := Finset.card_union_le (s \ U) U
  omega

theorem lift_fourteen {s : Finset V} (size : 15 ≤ s.card)
    (floor : ∀ u ⊆ s, u.card = 14 → 41 ≤ (((G.cliqueFinset 2).filter (· ⊆ u))).card) : 48 ≤ (((G.cliqueFinset 2).filter (· ⊆ s))).card := by
  obtain ⟨x,xs,hx⟩ := Finset.exists_subset_card_eq size
  have low (t) (ht : t ∈ x.powersetCard 14) : 41 ≤ (((G.cliqueFinset 2).filter (· ⊆ t))).card :=
    floor t ((Finset.mem_powersetCard.mp ht).1.trans xs) (Finset.mem_powersetCard.mp ht).2
  have h := Finset.card_nsmul_le_sum (x.powersetCard 14) (fun t => (((G.cliqueFinset 2).filter (· ⊆ t))).card) 41 low
  rw [sum_inside_within G _ _ _ (by decide), Finset.card_powersetCard, hx] at h
  norm_num at h
  have mono := Finset.card_le_card (inside_mono G xs 2)
  omega
theorem inside_eq_induced (s : Finset V) (k : ℕ) : (((G.cliqueFinset k).filter (· ⊆ s))).card =
    ((G.induce (s : Set V)).cliqueFinset k).card := by
  symm
  apply Finset.card_nbij (i := fun t => t.map (Function.Embedding.subtype (· ∈ s)))
  · intro t ht
    exact Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr
      ((G.isNClique_induce_iff _ _ _).mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)), Finset.map_subtype_subset t⟩
  · exact Set.injOn_of_injective (Finset.map_injective _)
  · intro t ht
    obtain ⟨hc,sub⟩ := Finset.mem_filter.mp ht
    have eq : (t.subtype (· ∈ s)).map (Function.Embedding.subtype (· ∈ s)) = t := by
      exact (Finset.subtype_map ..).trans (Finset.filter_eq_self.mpr sub)
    refine ⟨t.subtype (· ∈ s), SimpleGraph.mem_cliqueFinset_iff.mpr ?_,eq⟩
    rw [G.isNClique_induce_iff]
    change G.IsNClique k ((t.subtype (· ∈ s)).map (Function.Embedding.subtype (· ∈ s)))
    rw [eq]
    exact G.mem_cliqueFinset_iff.mp hc
theorem two_small_ramsey (size : Fintype.card V = 24)
    (forbid : G.CliqueFree 4) (indep : Gᶜ.CliqueFree 5)
    (eleven : ∀ s : Finset V, s.card = 11 → G.CliqueFreeOn s 4 → Gᶜ.CliqueFreeOn s 4 →
      19 ≤ (((G.cliqueFinset 2).filter (· ⊆ s))).card) (fourteen : ∀ s : Finset V, s.card = 14 → G.CliqueFreeOn s 4 → Gᶜ.CliqueFreeOn s 4 →
      41 ≤ (((G.cliqueFinset 2).filter (· ⊆ s))).card)
    (noexcess : (G.cliqueFinset 3).card ≤ (G.cliqueFinset 2).card) :
    (∃ v, G.degree v = 10 ∧ (((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card ≤ 34) ∨
    (∃ v, G.degree v = 11 ∧ (((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card ≤ 27) ∨
    ((G.cliqueFinset 2).card = 120 ∧ ∀ v, G.degree v = 10 ∧
      (((G.cliqueFinset 2).filter (· ⊆ (G.neighborFinset v)))).card = 15 ∧
      (((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card = 35) := by
  have classify (v : V) :
      let d := G.degree v
      let A := (((G.cliqueFinset 2).filter (· ⊆ (Gᶜ.neighborFinset v)))).card
      (2*(A+d^2) < 27*d → (d=10 ∧ A≤34) ∨ (d=11 ∧ A≤27)) ∧
      (2*(A+d^2) = 27*d → d=10 ∧ A=35) := by
    let s := Gᶜ.neighborFinset v
    have card : s.card = 23-G.degree v := by
      simp only [s, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_compl, size]
    have free : Gᶜ.CliqueFreeOn s 4 := by
      intro t ht hc
      exact indep _ (hc.insert fun x hx => (Gᶜ.mem_neighborFinset v x).mp (ht hx))
    let d := G.degree v
    let A := (((G.cliqueFinset 2).filter (· ⊆ s))).card
    change (2*(A+d^2) < 27*d → (d=10 ∧ A≤34) ∨ (d=11 ∧ A≤27)) ∧
      (2*(A+d^2) = 27*d → d=10 ∧ A=35)
    change s.card = 23-d at card
    have bad (h : 27*d < 2*(A+d^2)) :
        (2*(A+d^2) < 27*d → (d=10 ∧ A≤34) ∨ (d=11 ∧ A≤27)) ∧
        (2*(A+d^2) = 27*d → d=10 ∧ A=35) := by omega
    by_cases hd : d≤8
    · have f : 48 ≤ A := lift_fourteen G (by omega : 15 ≤ s.card) (fun t ts ht =>
        fourteen t ht forbid.cliqueFreeOn (fun _ hq => free (fun x hx => ts (hq hx))))
      apply bad
      interval_cases d <;> omega
    by_cases hd9 : d=9
    · have f : 41 ≤ A := fourteen s (by omega) forbid.cliqueFreeOn free
      apply bad
      rw [hd9]
      omega
    by_cases hd10 : d=10
    · rw [hd10]; omega
    by_cases hd11 : d=11
    · rw [hd11]; omega
    by_cases hd12 : d=12
    · have f : 19 ≤ A := eleven s (by omega) forbid.cliqueFreeOn free
      apply bad
      rw [hd12]; omega
    by_cases hd13 : d=13
    · have f := three_independence_floor G s free
      change s.card ≤ A+3 at f
      apply bad
      rw [hd13]; omega
    apply bad
    have hi : 14 ≤ d := by omega
    nlinarith [Nat.mul_le_mul_right d hi]
  rcases anti_alternative G size noexcess with ⟨v,h⟩ | h
  · rcases (classify v).1 h with b | b
    · exact Or.inl ⟨v,b⟩
    · exact Or.inr (Or.inl ⟨v,b⟩)
  · have eqs := fun v => (classify v).2 (h v)
    obtain ⟨ec, qq⟩ := regular_boundary G size eqs
    exact Or.inr (Or.inr ⟨ec,fun v => ⟨(eqs v).1,qq v,(eqs v).2⟩⟩)

end Counting

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 14 → G.CliqueFree 4 → Gᶜ.CliqueFree 4 → 41 ≤ (G.cliqueFinset 2).card

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    ∀ v, let d := G.degree v
    let b := ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card
    (d = 10 ∧ b ≤ 34 ∨ d = 11 ∧ b ≤ 27) →
      (G.cliqueFinset 2).card < (G.cliqueFinset 3).card

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) → False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2.H1 := by
  intro fourteen exceptional rigid G _ red blue
  by_contra! noexcess
  have floor (s : Finset (Fin 24)) (sz : s.card = 14) (hc : G.CliqueFreeOn s 4)
      (hi : Gᶜ.CliqueFreeOn s 4) : 41 ≤ (((G.cliqueFinset 2).filter (· ⊆ s))).card := by
    rw [Counting.inside_eq_induced]
    apply fourteen (G.induce (s : Set (Fin 24))) (by simpa using sz) ((G.cliqueFree_induce_iff _ _).mpr hc)
    have eq : (G.induce (s : Set (Fin 24)))ᶜ = Gᶜ.induce (s : Set (Fin 24)) := by
      ext a b
      change (a ≠ b ∧ ¬G.Adj a.val b.val) ↔ (a.val ≠ b.val ∧ ¬G.Adj a.val b.val)
      simp
    rw [eq]
    exact (Gᶜ.cliqueFree_induce_iff _ _).mpr hi
  rcases Counting.two_small_ramsey G (by simp) red blue (SmallEleven.edge_floor G) floor noexcess with
    ⟨v,h⟩ | ⟨v,h⟩ | ⟨_,links⟩
  · exact noexcess.not_gt (exceptional G red blue v (Or.inl h))
  · exact noexcess.not_gt (exceptional G red blue v (Or.inr h))
  · exact rigid G red blue (fun v => ⟨(links v).1,(links v).2.1⟩)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1
