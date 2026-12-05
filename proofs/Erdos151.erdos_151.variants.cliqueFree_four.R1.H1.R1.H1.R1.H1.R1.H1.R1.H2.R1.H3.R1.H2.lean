import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases

/-! Proof of e(3,7; 20) >= 44. Reuses 16-vertex (3,6) framework from merged Erdos151 proof (@Deldor14 et al.). -/

section SixteenVertices
/-! Building on the R(3,7) reduction and on the extremal method of Graver and
Yackel (1968), we classify rooted graphs by their independent neighbourhoods.
In a six-regular counterexample the sixteen non-neighbours of a root have
at most 33 edges. Counting quadrilaterals yields a root whose non-neighbour graph has minimum
degree at most three. Bit masks classify the extensions on thirteen bases.
For each candidate, assign integer weights to its independent five-sets.
Each five-set misses the contacts of at most one neighbour of the root,
yet every contact set misses more than a sixth of the total weight.
Graph relabellings and all finite inequalities are checked by the kernel.
The incidence-sum argument follows @TheWaler's R(3,9) reduction. -/
open SimpleGraph
namespace OMA.RamseyFinite

private def bits : List Bool → Nat
  | [] => 0
  | b::bs => 2 * bits bs + b.toNat

private theorem bits_lt (b : List Bool) : bits b < 2 ^ b.length := by
  induction b with
  | nil => decide
  | cons a l ih => cases a <;> simp [bits, pow_succ] <;> omega

private theorem bits_append (a b : List Bool) : bits (a ++ b) = bits a + 2 ^ a.length * bits b := by
  induction a with
  | nil => simp [bits]
  | cons c a ih => simp [bits, ih, pow_succ]; ring

private theorem bits_replicate_false (n : Nat) : bits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, ih]

private theorem bits_replicate_true (n : Nat) : bits (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, pow_succ]; omega

private def encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → List Nat
  | [] => []
  | v::vs => bits (vs.map fun x => decide (G.Adj v x)) :: encode G vs

private def shifted : List Nat → List Nat
  | [] => []
  | s::ss => 2 ^ ss.length * s :: shifted ss

private def attach (blocks base : List Nat) : List Nat :=
  (2 ^ blocks.length - 1) :: (shifted blocks ++ base)

private theorem contacts {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (front base : List V) (hi : ∀ x ∈ front, ∀ y ∈ front, ¬ G.Adj x y) :
    encode G (front ++ base) =
      shifted (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) ++ encode G base := by
  induction front with
  | nil => rfl
  | cons a as ih =>
    have nh (x) (hx : x∈as) := hi a (by simp) x (by simp [hx])
    have nils : as.map (fun x => decide (G.Adj a x)) = List.replicate as.length false := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [nh b hb]⟩
    simp [encode, shifted, bits_append, nils, bits_replicate_false,
      ih (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))]

private theorem root_encoding {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (front base : List V) (hfront : ∀ x∈front, G.Adj r x)
    (hbase : ∀ x∈base, ¬ G.Adj r x) (ht : G.CliqueFree 3) :
    encode G (r::front++base) = attach
      (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) (encode G base) := by
  have hf : front.map (fun x => decide (G.Adj r x)) = List.replicate front.length true := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hfront b hb]⟩
  have hb : base.map (fun x => decide (G.Adj r x)) = List.replicate base.length false := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hbase b hb]⟩
  have hi (x) (hx : x ∈ front) (y) (hy : y ∈ front) (h : G.Adj x y) : False :=
    G.isIndepSet_neighborSet_of_triangleFree ht r (hfront x hx) (hfront y hy) h.ne h
  simp [encode, attach, bits_append, hf, hb, bits_replicate_false, contacts G front base hi]
  have := bits_replicate_true front.length
  omega

private def mark {V : Type*} [DecidableEq V] (vs : List V) (s : Finset V) : Nat :=
  bits (vs.map fun x => decide (x ∈ s))

private theorem bit_form (b : Bool) (n : Nat) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> simp [Nat.bit, Nat.two_mul]

private theorem and_mask {V : Type*} (vs : List V) (f g : V → Bool) :
    bits (vs.map f) &&& bits (vs.map g) = 0 ↔ ∀ x ∈ vs, f x = true → g x = false := by
  induction vs with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [List.map_cons, bits, ← bit_form, Nat.land_bit, List.forall_mem_cons]
    rw [bit_form]
    cases f a <;> cases g a <;> simp [ih]

private def ind0 (p : Nat × Nat) : Nat × Nat := (2*p.1,p.2)
private def ind1 (p : Nat × Nat) : Nat × Nat := (2*p.1+1,p.2+1)

private def inds : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | m::rows =>
    let t := inds rows
    t.map ind0 ++ (t.filter fun p => m &&& p.1 == 0).map ind1

private theorem mark_congr {V : Type*} [DecidableEq V] (vs : List V) (s t : Finset V)
    (h : ∀ x∈vs, x∈s ↔ x∈t) : mark vs s = mark vs t := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun x hx => by simp only [h x hx])

private theorem inds_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) {p : Nat × Nat} (hp : p ∈ inds (encode G vs)) :
    ∃ S : Finset V, S ⊆ vs.toFinset ∧ Gᶜ.IsClique (S : Set V) ∧ p = (mark vs S,S.card) := by
  induction vs generalizing p with
  | nil =>
    simp [encode,inds] at hp
    exact ⟨∅,by simp,by simp,by simp [hp,mark,bits]⟩
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,⟨hq,hd⟩,rfl⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      exact ⟨S,by simpa using hS.trans (Finset.subset_insert a _),hI,by simp [ind0,mark,bits,ha]⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      have hz := (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈S))).mp (beq_iff_eq.mp hd)
      have hi : Gᶜ.IsClique (insert a S : Finset V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem ha]
        refine ⟨hI,fun x hx => ⟨?_,?_⟩⟩
        · exact fun e => ha (e ▸ hx)
        · intro adj
          have := hz x (List.mem_toFinset.mp (hS hx)) (by simpa using adj)
          exact (of_decide_eq_false this) hx
      have hm := mark_congr l (insert a S) S (by intro x hx; simp [show x ≠ a from fun e => hn'.1 (e ▸ hx)])
      refine ⟨insert a S, by simpa using Finset.insert_subset_insert a hS, hi, ?_⟩
      simp [ind1,mark,bits,Finset.card_insert_of_notMem ha] at hm ⊢
      omega

private theorem inds_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) (S : Finset V) (hS : S ⊆ vs.toFinset) (hI : Gᶜ.IsClique (S : Set V)) :
    (mark vs S,S.card) ∈ inds (encode G vs) := by
  induction vs generalizing S with
  | nil =>
    have e : S=∅ := Finset.subset_empty.mp (by simpa using hS)
    simp [e,encode,inds,mark,bits]
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter]
    by_cases ha : a ∈ S
    · let T := S.erase a
      have hT : T ⊆ l.toFinset := by
        intro x hx
        have m := Finset.mem_erase.mp hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS m.2))
        exact List.mem_toFinset.mpr (h.resolve_left m.1)
      have hI' := hI.subset (show (T : Set V) ⊆ (S : Set V) from Finset.erase_subset ..)
      have hmark := mark_congr l S T (by intro x hx; simp [T,show x≠a from fun e => hn'.1 (e ▸ hx)])
      have hcard : T.card + 1 = S.card := Finset.card_erase_add_one ha
      right
      refine ⟨(mark l T,T.card),⟨ih hn'.2 T hT hI', ?_⟩,?_⟩
      · apply beq_iff_eq.mpr
        apply (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈T))).mpr
        intro x _ hx
        apply decide_eq_false
        intro hm
        have hmem := Finset.mem_erase.mp hm
        exact (hI ha hmem.2 hmem.1.symm).2 (of_decide_eq_true hx)
      · simp [ind1,mark,bits,ha,hcard] at hmark ⊢
        omega
    · have hT : S ⊆ l.toFinset := by
        intro x hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS hx))
        exact List.mem_toFinset.mpr (h.resolve_left (fun e => ha (e ▸ hx)))
      exact Or.inl ⟨_,ih hn'.2 S hT hI,by simp [ind0,mark,bits,ha]⟩


private def countBits : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => (x%2) + countBits n (x/2)

private def bump (m : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x+m%2)::bump (m/2) xs

private def degrees : List Nat → List Nat
  | [] => []
  | m::ms => countBits ms.length m :: bump m (degrees ms)

private def sizeAt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (x : V) :=
  (vs.filter fun y => decide (G.Adj x y)).length

private theorem half_step (x : Nat) : (2*x+1)/2=x := by omega

private theorem count_map {V : Type*} (vs : List V) (f : V → Bool) :
    countBits vs.length (bits (vs.map f)) = (vs.filter f).length := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    cases ha : f a <;> simp [countBits,bits,ha,ih,half_step]
    omega

private theorem bump_map {V : Type*} (vs : List V) (f : V → Bool) (d : V → Nat) :
    bump (bits (vs.map f)) (vs.map d) = vs.map (fun x => d x + (f x).toNat) := by
  induction vs with
  | nil => rfl
  | cons a l ih => cases ha : f a <;> simp [bump,bits,ha,ih,half_step]

private theorem encode_length {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    (encode G vs).length=vs.length := by induction vs with | nil => rfl | cons a as ih => simp [encode,ih]

private theorem degrees_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    degrees (encode G vs) = vs.map (sizeAt G vs) := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    simp only [encode,degrees,encode_length,count_map,ih,bump_map,List.map_cons,List.cons.injEq]
    refine ⟨by simp [sizeAt], List.map_congr_left ?_⟩
    intro x _
    by_cases h : G.Adj a x <;> simp [sizeAt,h,G.adj_comm x a]

private theorem sizeAt_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {vs : List V} (hn : vs.Nodup) (x : V) :
    sizeAt G vs x = (vs.toFinset.filter (G.Adj x)).card := by
  have h := List.toFinset_filter vs (fun y => decide (G.Adj x y))
  simp only [decide_eq_true_eq] at h
  rw [← h, List.toFinset_card_of_nodup (hn.filter _)]
  rfl


private def Small {V : Type*} (G : SimpleGraph V) (A : Finset V) (k : Nat) :=
  ∀ I ⊆ A, Gᶜ.IsClique (I : Set V) → I.card < k

private theorem row_mark {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (base : List V) (x : V) :
    bits (base.map fun y => decide (G.Adj x y)) = mark base (base.toFinset.filter (G.Adj x)) := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun y hy => by simp [hy])

private theorem neighbors_small {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (x : V) :
    Gᶜ.IsClique ((A.filter (G.Adj x) : Finset V) : Set V) := by
  rw [G.isClique_compl]
  intro y hy z hz hn
  exact G.isIndepSet_neighborSet_of_triangleFree ht x (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hn

private theorem degrees_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (k : Nat) (hs : Small G A k)
    (l : List V) (hn : l.Nodup) (hsub : l.toFinset ⊆ A) :
    (degrees (encode G l)).all (· < k) = true := by
  rw [degrees_encode, List.all_eq_true]
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  simp only [decide_eq_true_eq, sizeAt_finset G hn]
  exact hs _ ((Finset.filter_subset _ _).trans hsub) (neighbors_small G ht _ x)

private def okContacts (k : Nat) (isets : List (Nat × Nat)) (cs : List Nat) : Bool :=
  isets.all fun p => p.2 + (cs.filter fun v => v &&& p.1 == 0).length < k

private theorem ok_contacts {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k : Nat) (hs : Small G A k) (front base : List V)
    (hn : (front++base).Nodup) (hsub : (front++base).toFinset ⊆ A)
    (hi : Gᶜ.IsClique (front.toFinset : Set V)) :
    okContacts k (inds (encode G base)) (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) := by
  rw [okContacts,List.all_eq_true]
  intro q hq
  obtain ⟨hh,hb,hd⟩ := List.nodup_append.mp hn
  obtain ⟨S,hS,hI,rfl⟩ := inds_sound G base hb hq
  let pred (v : V) : Bool := bits (base.map fun y => decide (G.Adj v y)) &&& mark base S == 0
  let F := front.filter pred
  have hF (x) (hx : x∈F) : x∈front := (List.mem_filter.mp hx).1
  have sep (x) (hx : x∈F) (y) (hy : y∈S) : Gᶜ.Adj x y := by
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_toFinset.mp (hS hy)
    have neq : x ≠ y := hd x hx'.1 y hy'
    exact ⟨neq,fun ha => by
      have e := (and_mask base (fun z => decide (G.Adj x z)) (fun z => decide (z ∈ S))).mp
        (beq_iff_eq.mp hx'.2) y hy' (by simpa using ha)
      exact of_decide_eq_false e hy⟩
  have sub : F.toFinset ∪ S ⊆ A := by
    apply Finset.union_subset
    · exact fun x hx => hsub (by simp [hF x (List.mem_toFinset.mp hx)])
    · exact fun x hx => hsub (by simp [List.mem_toFinset.mp (hS hx)])
  have together : Gᶜ.IsClique ((F.toFinset ∪ S : Finset V) : Set V) := by
    rw [Finset.coe_union, SimpleGraph.IsClique, Set.pairwise_union]
    refine ⟨hi.subset ?_,hI,?_⟩
    · exact fun x hx => List.mem_toFinset.mpr (hF x (List.mem_toFinset.mp hx))
    · intro x hx y hy _
      exact ⟨sep x (List.mem_toFinset.mp hx) y hy,(sep x (List.mem_toFinset.mp hx) y hy).symm⟩
  have dis : Disjoint F.toFinset S := Finset.disjoint_left.mpr fun x hx hy =>
    (sep x (List.mem_toFinset.mp hx) x hy).ne rfl
  have w := hs _ sub together
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup (hh.filter _)] at w
  simp only [decide_eq_true_eq,List.filter_map,List.length_map]
  change S.card + F.length < k
  simpa only [F, Nat.add_comm S.card] using w


private theorem bit_and {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) &&& bits (l.map g) = bits (l.map fun x => f x && g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.land_bit,ih]

private theorem bit_or {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) ||| bits (l.map g) = bits (l.map fun x => f x || g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.lor_bit,ih]

private def compat (I : List (Nat × Nat)) (a : Nat) := bits (I.map fun p => a &&& p.1 == 0)
private def universal (I : List (Nat × Nat)) := bits (I.map fun _=>true)
private def threshold (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) :=
  bits (I.map fun p => decide (k≤p.2 + (acc.filter fun a => a &&& p.1 == 0).length+j))

private theorem saturated (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) (h : k≤j) :
    threshold k I acc j=universal I := by
  unfold threshold universal
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [decide_eq_true_eq]; omega

private theorem threshold_cons (k : Nat) (I : List (Nat × Nat)) (a : Nat) (acc : List Nat) (j : Nat) :
    threshold k I (a::acc) j = threshold k I acc j ||| (compat I a &&& threshold k I acc (j+1)) := by
  unfold threshold compat
  rw [bit_and,bit_or]
  congr 1
  apply List.map_congr_left
  intro p _
  apply Bool.eq_iff_iff.mpr
  by_cases e : a &&& p.1=0 <;> simp [e] <;> omega

private def cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j => threshold k I acc j :: cells k I acc n (j+1)

private def tick (u m : Nat) : List Nat → List Nat
  | [] => []
  | a::as => (a ||| (m &&& as.headD u)) :: tick u m as

private theorem tick_cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a n j : Nat) (h : k ≤ j+n) :
    tick (universal I) (compat I a) (cells k I acc n j) = cells k I (a::acc) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [cells,tick,List.cons.injEq]
    refine ⟨?_,ih (j+1) (by omega)⟩
    rw [threshold_cons]
    cases n with
    | zero => simp [cells,saturated k I acc (j+1) (by omega)]
    | succ n => rfl

private theorem can_add (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a : Nat)
    (h : okContacts k I (a::acc)) : compat I a &&& threshold k I acc 1=0 := by
  apply (and_mask I _ _).mpr
  intro p hp e
  have b := List.all_eq_true.mp h p hp
  simp only [List.filter_cons,e,if_true,List.length_cons,decide_eq_true_eq] at b
  apply decide_eq_false
  omega

private def traverse (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool) :
    Nat → Nat → List (Nat × Nat) → List Nat → List (List (Nat × Nat))
  | 0,_,acc,_ => if ending acc then [acc] else []
  | fuel+1,lo,acc,st => opts.flatMap fun a =>
    if lo ≤ a.1 && a.2 &&& st.headD u == 0 then
      traverse opts u ending fuel a.1 (a::acc) (tick u a.2 st) else []

private theorem traverse_complete (opts : List (Nat × Nat)) (I : List (Nat × Nat)) (k : Nat) (hk : 0<k)
    (ending : List (Nat × Nat) → Bool) (next acc : List (Nat × Nat)) (lo : Nat)
    (hc : ∀ a∈next,a∈opts) (vals : ∀ a∈next,a.2=compat I a.1)
    (hl : ∀ a∈next,lo≤a.1) (hs : next.Pairwise (fun a b => a.1 ≤ b.1))
    (hg : ∀ u w,next=u++w → okContacts k I ((u.reverse++acc).map Prod.fst)) (hf : ending (next.reverse++acc)) :
    next.reverse++acc ∈ traverse opts (universal I) ending next.length lo acc (cells k I (acc.map Prod.fst) k 1) := by
  induction next generalizing acc lo with
  | nil => simpa [traverse,hf] using hf
  | cons a rest ih =>
    simp only [List.length_cons,traverse,List.mem_flatMap]
    refine ⟨a,hc a (by simp),?_⟩
    have hd : (cells k I (acc.map Prod.fst) k 1).headD (universal I)=threshold k I (acc.map Prod.fst) 1 := by
      cases k with | zero => omega | succ k => rfl
    have an := vals a (by simp)
    have allow := can_add k I (acc.map Prod.fst) a.1 (by simpa using hg [a] rest rfl)
    simp only [hl a (by simp),decide_true,Bool.true_and,an,hd,allow,beq_self_eq_true,if_true,tick_cells k I (acc.map Prod.fst) a.1 k 1 (by omega)]
    simpa [List.append_assoc] using ih (a::acc) a.1 (fun x hx => hc x (by simp [hx]))
      (fun x hx => vals x (by simp [hx])) (List.pairwise_cons.mp hs).1 (List.pairwise_cons.mp hs).2
      (by intro u w h; simpa [List.append_assoc] using hg (a::u) w (by simp [h]))
      (by simpa [List.append_assoc] using hf)


private def contactsOf {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (base front : List V) :=
  front.map fun x => bits (base.map fun y => decide (G.Adj x y))

private def usable (k d : Nat) (base : List Nat) : List Nat :=
  ((inds base).filter fun p => d ≤ p.2+1 && p.2+1 < k).map Prod.fst

private def guardRows (k : Nat) (base : List Nat) (isets : List (Nat × Nat)) (cs : List Nat) :=
  okContacts k isets cs && (degrees (shifted cs ++ base)).all (·<k)

private def tagged (k d : Nat) (base : List Nat) :=
  (usable k d base).map fun x => (x,compat (inds base) x)

private def assemble (_k d : Nat) (base : List Nat) (opts : List (Nat × Nat)) (bits0 : Nat) (lims : List Nat) :=
  let ending := fun cs : List (Nat × Nat) => (degrees (attach (cs.reverse.map Prod.fst) base)).all (d≤·)
  (traverse opts bits0 ending d 0 [] lims).map (fun cs => attach (cs.reverse.map Prod.fst) base)

private def grow (k d : Nat) (base : List Nat) : List (List Nat) :=
  assemble k d base (tagged k d base) (universal (inds base)) (cells k (inds base) [] k 1)

private theorem grow_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    encode G (r::front++base) ∈ grow k d (encode G base) := by
  let cs := contactsOf G base front
  have split := root_encoding G r front base ha hb ht
  change encode G (r::front++base) = attach cs (encode G base) at split
  have hbnd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1
  have hc (s) (mem : s ∈ cs) : s ∈ usable k d (encode G base) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    let S := base.toFinset.filter (G.Adj x)
    have row := inds_complete G base hbnd S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    have m := hcount x hx
    rw [sizeAt_finset G hbnd] at m
    change bits (base.map fun y => decide (G.Adj x y)) ∈ _
    rw [row_mark]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨row,by simpa [S] using m⟩,rfl⟩
  have guard_ (u w : List Nat) (h : cs=u++w) : guardRows k (encode G base) (inds (encode G base)) u := by
    let sl := front.take u.length
    have hu : contactsOf G base sl = u := by
      change (front.take u.length).map _=u
      rw [List.map_take, show front.map _=u++w from h, List.take_left]
    have ssub := (List.take_sublist u.length front).append (List.Sublist.refl base)
    have nodup : (sl++base).Nodup := (List.nodup_cons.mp hn).2.sublist ssub
    have sub : (sl++base).toFinset ⊆ A := by
      intro x hx
      rw [← hall]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (ssub.subset (List.mem_toFinset.mp hx)))
    have ha' (x) (hx : x∈sl) := ha x ((List.take_sublist u.length front).subset hx)
    have indep : Gᶜ.IsClique (sl.toFinset : Set V) := by
      rw [G.isClique_compl]
      intro x hx y hy hxy
      exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x (List.mem_toFinset.mp hx)) (ha' y (List.mem_toFinset.mp hy)) hxy
    have em := contacts G sl base (by intro x hx y hy adj; exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x hx) (ha' y hy) adj.ne adj)
    change encode G (sl++base)=shifted (contactsOf G base sl)++encode G base at em
    rw [← hu]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok_contacts G A k hs sl base nodup sub indep,?_⟩
    rw [← em]
    exact degrees_bound G ht A k hs _ nodup sub
  have final_ : (degrees (attach cs (encode G base))).all (d≤·) = true := by
    rw [← split,degrees_encode,List.all_eq_true]
    intro n hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    simpa only [decide_eq_true_eq,sizeAt_finset G hn,hall] using hmin x (hall ▸ List.mem_toFinset.mpr hx)
  have csl : cs.length=d := by simp [cs,contactsOf,hd]
  let base' := encode G base
  let tag (x : Nat) := (x,compat (inds base') x)
  let ts := cs.map tag
  have ret (ss : List Nat) : (ss.map tag).map Prod.fst = ss := by simp [tag,Function.comp_def]
  have tg (a) (ma : a∈ts) : a ∈ tagged k d base' := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
    exact List.mem_map.mpr ⟨x,hc x hx,rfl⟩
  have gg (u w : List (Nat × Nat)) (h : ts=u++w) : okContacts k (inds base') (u.reverse.map Prod.fst) := by
    let sl := cs.take u.length
    have split_ : cs=sl++cs.drop u.length := (List.take_append_drop u.length cs).symm
    have hu : sl.map tag=u := by
      change (cs.take u.length).map tag=u
      rw [List.map_take,show cs.map tag=u++w from h,List.take_left]
    have gh := Bool.and_eq_true_iff.mp (guard_ sl (cs.drop u.length) split_)
    rw [← hu,List.map_reverse,ret]
    simpa [okContacts] using gh.1
  have tslen : ts.length=d := by simp [ts,csl]
  have tsord : ts.Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_map.mpr horder
  rw [split]
  apply List.mem_map.mpr
  refine ⟨ts.reverse,?_,by simp [ts,ret]⟩
  have hk : 0<k := hs ∅ (by simp) (by simp)
  simpa only [List.append_nil,tslen,List.map_nil] using traverse_complete (tagged k d base') (inds base') k hk
    (fun u => (degrees (attach (u.reverse.map Prod.fst) base')).all (d≤·)) ts [] 0 tg
    (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; rfl) (by simp) tsord
    (by simpa using gg) (by simpa only [List.append_nil,List.reverse_reverse,ts,ret,base'] using final_)

private def levels (norm : List Nat → List Nat) : Nat → Nat → Nat → List (List Nat)
  | 0,_,_ => []
  | k+1,n,cap => if n=0 then [[]] else
    ((List.range (min cap (min k (n-1)) + 1)).flatMap fun d =>
      (levels norm k (n-1-d) (k-1)).flatMap fun base => (grow (k+1) d base).map norm).eraseDups

private theorem sorted_neigh {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (base : List V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset=N ∧ (contactsOf G base l).Pairwise (·≤·) := by
  let key (x : V) := bits (base.map fun y => decide (G.Adj x y))
  let ord (a b : V) := decide (key a ≤ key b)
  let l := N.toList.mergeSort ord
  have h := List.mergeSort_perm N.toList ord
  refine ⟨l,h.nodup_iff.mpr N.nodup_toList,?_,?_⟩
  · ext x
    simp [l]
  · have htr (a b c) : ord a b → ord b c → ord a c := by simp only [ord,decide_eq_true_eq]; omega
    have htot (a b) : ord a b || ord b a := by simp [ord,le_total]
    have sort_ := List.pairwise_mergeSort htr htot N.toList
    apply List.pairwise_map.mpr
    simpa only [ord,decide_eq_true_eq] using sort_

private theorem levels_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (norm : List Nat → List Nat)
    (hnorm : ∀ l : List V, ∃ l' : List V, l'.Perm l ∧ encode G l'=norm (encode G l))
    (k : Nat) (A : Finset V) (cap : Nat) (hs : Small G A k)
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap) :
    ∃ vs : List V, vs.Nodup ∧ vs.toFinset=A ∧ encode G vs ∈ levels norm k A.card cap := by
  induction k generalizing A cap with
  | zero => have h := hs ∅ (by simp) (by simp); simp at h
  | succ k ih =>
    by_cases empty : A=∅
    · subst A; exact ⟨[],by simp,by simp,by simp [encode,levels]⟩
    have non := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨r,hr,hmin⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) non
    let N := A.filter (G.Adj r)
    let B := A \ insert r N
    let d := N.card
    have hNr : r∉N := by simp [N]
    have hNA : N⊆A := Finset.filter_subset ..
    have hBA : B⊆A := Finset.sdiff_subset
    have hu' : d≤cap := by obtain ⟨x,hx,hh⟩ := hu non; exact (hmin x hx).trans hh
    have hdk : d≤k := Nat.le_of_lt_succ (hs N hNA (neighbors_small G ht A r))
    have hBcard : B.card + d + 1 = A.card := by
      have hh := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hr hNA)
      rw [Finset.card_insert_of_notMem hNr] at hh
      omega
    have rB : r∉B := by simp [B]
    have hbase (x) (hx : x∈B) : ¬G.Adj r x := by
      have h := Finset.mem_sdiff.mp hx
      exact fun ha => h.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.1,ha⟩))
    have noK : Small G B k := by
      intro S hS hI
      have rn : r∉S := fun h => rB (hS h)
      have indep : Gᶜ.IsClique (insert r S : Finset V) := by
        rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
        exact ⟨hI,fun x hx => ⟨fun e => rn (e ▸ hx),hbase x (hS hx)⟩⟩
      have hh := hs (insert r S) (Finset.insert_subset hr (hS.trans hBA)) indep
      rw [Finset.card_insert_of_notMem rn] at hh
      omega
    obtain ⟨base,hbn,hb,cls⟩ := ih B (k-1) noK (by
      rintro ⟨x,hx⟩
      have mm := noK (B.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht B x)
      exact ⟨x,hx,by omega⟩)
    obtain ⟨front,hfn,hf,sorted_⟩ := sorted_neigh G N base
    have ha (x) (hx : x∈front) : G.Adj r x := (Finset.mem_filter.mp (hf ▸ List.mem_toFinset.mpr hx)).2
    have hnot (x) (hx : x∈base) := hbase x (hb ▸ List.mem_toFinset.mpr hx)
    have dl : front.length=d := by rw [← List.toFinset_card_of_nodup hfn,hf]
    have nodup : (r::front++base).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · change r ∉ front++base
        rw [List.mem_append,not_or]
        exact ⟨fun h => hNr (hf ▸ List.mem_toFinset.mpr h), fun h => rB (hb ▸ List.mem_toFinset.mpr h)⟩
      · exact List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
    have cover : (r::front++base).toFinset=A := by
      ext x
      simp only [List.toFinset_cons,List.toFinset_append,hf,hb,B,Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
      have h1 : x=r → x∈A := fun h => h ▸ hr
      have h2 : x∈N → x∈A := fun h => hNA h
      grind
    have hcount (x) (hx : x∈front) : d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1 := by
      have xN : x∈N := hf ▸ List.mem_toFinset.mpr hx
      have adj := ha x hx
      have eq : A.filter (G.Adj x)=insert r (B.filter (G.Adj x)) := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_sdiff,B]
        constructor
        · rintro ⟨yA,xy⟩
          by_cases yr : y=r
          · exact Or.inl yr
          · exact Or.inr ⟨⟨yA,not_or.mpr ⟨yr,fun yN => G.isIndepSet_neighborSet_of_triangleFree ht r adj (Finset.mem_filter.mp yN).2 xy.ne xy⟩⟩,xy⟩
        · rintro (rfl|⟨⟨yA,_⟩,xy⟩)
          · exact ⟨hr,adj.symm⟩
          · exact ⟨yA,xy⟩
      have mm := hmin x (hNA xN)
      have mx := hs (A.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht A x)
      have rn : r∉B.filter (G.Adj x) := fun h => rB (Finset.mem_filter.mp h).1
      rw [eq,Finset.card_insert_of_notMem rn] at mm mx
      rw [sizeAt_finset G hbn,hb]
      exact ⟨mm,mx⟩
    have grown := grow_complete G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    obtain ⟨l,hperm,heq⟩ := hnorm (r::front++base)
    refine ⟨l,hperm.nodup_iff.mpr nodup,?_,?_⟩
    · rw [← cover]
      ext x
      exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
    · rw [heq,levels,if_neg (Finset.card_ne_zero.mpr non)]
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      refine ⟨d,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨encode G base,?_,List.mem_map.mpr ⟨_,grown,rfl⟩⟩⟩
      simpa only [show A.card-1-d=B.card by omega] using cls


private def swapAt {α : Type*} : Nat → List α → List α
  | 0,x::y::xs => y::x::xs
  | i+1,x::xs => x::swapAt i xs
  | _,l => l

private theorem swap_perm {α : Type*} (i : Nat) (l : List α) : (swapAt i l).Perm l := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l with | nil => rfl | cons b l => exact List.Perm.swap a b l
  | succ i ih => cases l with | nil => rfl | cons a l => exact List.Perm.cons a (ih l)

private def exchange : Nat → Nat → Nat
  | 0,x => 4*(x/4)+2*(x%2)+((x/2)%2)
  | i+1,x => 2*exchange i (x/2)+x%2

private theorem bits_swap (i : Nat) (l : List Bool) (h : i+2≤l.length) :
    bits (swapAt i l)=exchange i (bits l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a,b,l,rfl⟩ : ∃ a b t,l=a::b::t := by cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    cases a <;> cases b <;> simp [swapAt,bits,exchange] <;> omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have e := ih t (by simp at h; omega)
      cases a <;> simp [swapAt,bits,exchange,half_step,e]

private theorem swap_map {α β : Type*} (f : α→β) (i : Nat) (l : List α) :
    (swapAt i l).map f=swapAt i (l.map f) := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l <;> rfl
  | succ i ih => cases l with | nil => rfl | cons a l => simp [swapAt,ih]

private def swapCode : Nat → List Nat → List Nat
  | 0,p::q::rs => (p%2+2*q)::(p/2)::rs
  | i+1,p::rs => exchange i p :: swapCode i rs
  | _,l => l

private theorem swap_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Nat) (l : List V) (h : i+2≤l.length) : encode G (swapAt i l) = swapCode i (encode G l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a,b,t,rfl⟩ : ∃ a b t,l=a::b::t := by cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    by_cases adj : G.Adj a b <;> simp [swapAt,swapCode,encode,bits,adj,G.adj_comm b a,Nat.add_comm]
    omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have hi : i+2≤t.length := by simp at h; omega
      simp only [swapAt,encode,swap_map,swapCode,List.cons.injEq]
      exact ⟨bits_swap i _ (by simpa using hi),ih t hi⟩

private def relabel (swaps rows : List Nat) :=
  swaps.foldl (fun l i => if i+2≤l.length then swapCode i l else l) rows

private theorem relabel_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (swaps : List Nat) (l : List V) : ∃ l', l'.Perm l ∧ encode G l'=relabel swaps (encode G l) := by
  induction swaps generalizing l with
  | nil => exact ⟨l,.refl _,rfl⟩
  | cons i is ih =>
    by_cases hi : i+2≤l.length
    · obtain ⟨t,ht,he⟩ := ih (swapAt i l)
      exact ⟨t,ht.trans (swap_perm ..),by simpa [relabel,encode_length,hi,swap_encode G i l hi] using he⟩
    · simpa [relabel,encode_length,hi] using ih l


private theorem degrees_length (g : List Nat) : (degrees g).length=g.length := by
  have step (xs : List Nat) (m : Nat) : (bump m xs).length=xs.length := by
    induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,ih]
  induction g with | nil => rfl | cons a g ih => simp [degrees,step,ih]

private theorem bump_sum (xs : List Nat) (m : Nat) : (bump m xs).sum=xs.sum+countBits xs.length m := by
  induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,countBits,ih]; omega

private def edges_ : List Nat → Nat
  | [] => 0
  | m::t => countBits t.length m + edges_ t

private theorem energy (rows : List Nat) : (degrees rows).sum=2*edges_ rows := by
  induction rows with
  | nil => rfl
  | cons m t ih => simp [degrees,edges_,bump_sum,degrees_length,ih]; omega

private theorem count_shift (n a j : Nat) : countBits (j+n) (2^j*a)=countBits n a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2^(j+1)*a=2*(2^j*a) := by rw [pow_succ]; ring
    rw [Nat.succ_add,countBits,e]
    simp [ih]

private theorem count_full (d n : Nat) : countBits (d+n) (2^d-1)=d := by
  induction d with
  | zero =>
    have h (t : Nat) : countBits t 0=0 := by induction t with | zero => rfl | succ k ih => simp [countBits,ih]
    simp [h]
  | succ d ih =>
    have hp : 0 < 2^d := Nat.two_pow_pos _
    have split : 2^(d+1)-1=2*(2^d-1)+1 := by rw [pow_succ]; omega
    rw [Nat.succ_add,countBits,split,half_step,ih]
    omega

private theorem shifted_length (xs : List Nat) : (shifted xs).length=xs.length := by
  induction xs with | nil => rfl | cons a xs ih => simp [shifted,ih]

private theorem edges_attached (xs b : List Nat) : edges_ (attach xs b) =
    xs.length + (xs.map (countBits b.length)).sum + edges_ b := by
  have h (ls : List Nat) : edges_ (shifted ls++b)=(ls.map (countBits b.length)).sum+edges_ b := by
    induction ls with
    | nil => simp [shifted]
    | cons a ls ih => simp [shifted,edges_,shifted_length,count_shift,ih,Nat.add_assoc]
  simp [attach,edges_,shifted_length,count_full,h,Nat.add_assoc]


private def weighted (cost : Nat × Nat → Nat) (xs : List (Nat × Nat)) := (xs.map cost).sum

private theorem trace_size (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool)
    (cost : Nat × Nat → Nat) (floor : Nat) (positive : ∀ a∈opts,floor≤cost a)
    (n lo : Nat) (acc : List (Nat × Nat)) (st : List Nat) {xs : List (Nat × Nat)}
    (hx : xs∈traverse opts u ending n lo acc st) :
    xs.length = acc.length+n ∧ weighted cost acc+n*floor≤weighted cost xs := by
  induction n generalizing lo acc st with
  | zero =>
    simp only [traverse] at hx
    split at hx
    · obtain rfl := List.mem_singleton.mp hx
      simp
    · contradiction
  | succ n ih =>
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hx
    split at mem
    · obtain ⟨lh,wh⟩ := ih _ _ _ mem
      have h := positive a ha
      simp only [List.length_cons,weighted,List.map_cons,List.sum_cons] at lh wh ⊢
      rw [Nat.succ_mul]
      omega
    · contradiction

private def trimmed (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool)
    (cost : Nat × Nat → Nat) (floor : Nat) : Nat → Nat → Nat → List (Nat × Nat) → List Nat → List (List (Nat × Nat))
  | 0,_,_,acc,_ => if ending acc then [acc] else []
  | n+1,lo,budget,acc,st => if (n+1)*floor≤budget then opts.flatMap fun a =>
    if lo≤a.1 && a.2 &&& st.headD u == 0 && cost a ≤ budget then
      trimmed opts u ending cost floor n a.1 (budget-cost a) (a::acc) (tick u a.2 st) else []
    else []

private theorem trace_trim (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool)
    (cost : Nat × Nat → Nat) (floor : Nat) (positive : ∀ a∈opts,floor≤cost a)
    (n lo budget : Nat) (acc : List (Nat × Nat)) (st : List Nat) {xs : List (Nat × Nat)}
    (hx : xs∈traverse opts u ending n lo acc st) (hw : weighted cost xs≤budget+weighted cost acc) :
    xs∈trimmed opts u ending cost floor n lo budget acc st := by
  induction n generalizing lo budget acc st with
  | zero => exact hx
  | succ n ih =>
    have needed := (trace_size opts u ending cost floor positive _ _ _ _ hx).2
    have enough : (n+1)*floor ≤ budget := by omega
    simp only [trimmed,if_pos enough,List.mem_flatMap]
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hx
    split at mem
    next hok =>
      have lower := (trace_size opts u ending cost floor positive _ _ _ _ mem).2
      have e : weighted cost (a::acc)=cost a+weighted cost acc := rfl
      rw [e] at lower
      have haff : cost a≤budget := by omega
      refine ⟨a,ha,?_⟩
      simp only [hok,Bool.true_and,haff,decide_true,if_true]
      exact ih _ (budget-cost a) _ _ mem (by rw [e]; omega)
    next => contradiction

private def costAt (b : List Nat) (a : Nat × Nat) := countBits b.length a.1
private def cutGrow (d edgeBound : Nat) (base : List Nat) (opts : List (Nat × Nat)) (u : Nat) (lims : List Nat) :=
  let ending := fun cs : List (Nat × Nat) => (degrees (attach (cs.reverse.map Prod.fst) base)).all (d≤·)
  (trimmed opts u ending (costAt base) (d-1) d 0 (edgeBound-edges_ base-d) [] lims).map
    (fun cs => attach (cs.reverse.map Prod.fst) base)

private theorem cut_contains {k d edgeBound : Nat} {base : List Nat} {opts : List (Nat × Nat)} {u : Nat} {lims g : List Nat}
    (minimum : ∀ a∈opts,d-1≤costAt base a)
    (hg : g∈assemble k d base opts u lims) (he : edges_ g ≤ edgeBound) :
    g∈cutGrow d edgeBound base opts u lims := by
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hg
  have sz := (trace_size opts u _ (costAt base) (d-1) minimum _ _ _ _ hx).1
  have ln : xs.length=d := by simpa using sz
  rw [edges_attached] at he
  have sum' : ((xs.reverse.map Prod.fst).map (countBits base.length)).sum = weighted (costAt base) xs := by
    simp [weighted,List.map_reverse,List.sum_reverse,Function.comp_def]
    rfl
  rw [sum'] at he
  simp only [List.length_map,List.length_reverse,ln] at he
  apply List.mem_map.mpr
  refine ⟨xs,trace_trim _ _ _ _ _ minimum _ _ _ _ _ hx ?_,rfl⟩
  change weighted (costAt base) xs ≤ edgeBound-edges_ base-d+0
  omega


private theorem point_weight (b : List Nat) {a : Nat × Nat} (ha : a∈inds b) :
    countBits b.length a.1=a.2 := by
  induction b generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp ha; rfl
  | cons m b ih =>
    simp only [inds,List.mem_append,List.mem_map,List.mem_filter] at ha
    rcases ha with ⟨t,ht,rfl⟩|⟨t,⟨ht,_⟩,rfl⟩
    · simp [ind0,countBits,ih ht]
    · simp [ind1,countBits,half_step,ih ht]; omega
private theorem tag_floor (k d : Nat) (b : List Nat) (a : Nat × Nat) (ha : a∈tagged k d b) :
    d-1 ≤ costAt b a := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,hh,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ht,sz⟩ := List.mem_filter.mp hh
  have ds := of_decide_eq_true (Bool.and_eq_true_iff.mp sz).1
  change d-1≤countBits b.length t.1
  rw [point_weight b ht]
  omega
private theorem parent_low {k d bound : Nat} {b g : List Nat} (hg : g∈grow k d b) (he : edges_ g≤bound) :
    edges_ b+d*(d-1)+d≤bound := by
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hg
  have ⟨len,wt⟩ := trace_size _ _ _ (costAt b) (d-1) (tag_floor k d b) _ _ _ _ hx
  have e : xs.length=d := by simpa using len
  rw [edges_attached] at he
  have sum' : ((xs.reverse.map Prod.fst).map (countBits b.length)).sum=weighted (costAt b) xs := by
    simp [weighted,List.map_reverse,List.sum_reverse,Function.comp_def]
    rfl
  simp only [List.length_map,List.length_reverse,e,sum'] at he
  change 0+d*(d-1)≤weighted (costAt b) xs at wt
  omega

private def fives (b : List Nat) := ((inds b).filter (fun p=>p.2==5)).map Prod.fst
private def score (W : List (Nat × Nat)) (x : Nat) := ((W.filter (fun w => x &&& w.1 == 0)).map Prod.snd).sum
private theorem score_row (w : Nat × Nat) (W : List (Nat × Nat)) (cs : List Nat) :
    (cs.map (score (w::W))).sum =
    (cs.filter (fun x => x &&& w.1 == 0)).length*w.2 + (cs.map (score W)).sum := by
  induction cs with
  | nil => simp
  | cons x cs ih =>
    by_cases e : x &&& w.1 = 0
    · simp [score,e,Nat.succ_mul] at ih ⊢
      omega
    · simp [score,e] at ih ⊢
      omega

private theorem pack_bound (b cs : List Nat) (W : List (Nat × Nat))
    (valid : ∀ w∈W,w.1∈fives b) (good : okContacts 7 (inds b) cs=true) :
    (cs.map (score W)).sum ≤ (W.map Prod.snd).sum := by
  induction W with
  | nil =>
    have e : score [] = fun _ => 0 := rfl
    simp [e]
  | cons w W ih =>
    have sub := ih (fun q hq => valid q (.tail _ hq))
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (valid w (.head _))
    obtain ⟨ht,sz⟩ := List.mem_filter.mp ht
    have sz' : t.2=5 := beq_iff_eq.mp sz
    have n := of_decide_eq_true (List.all_eq_true.mp good t ht)
    rw [eq,sz'] at n
    have le1 : (cs.filter (fun x => x &&& w.1 == 0)).length≤1 := by omega
    have lh := Nat.mul_le_mul_right w.2 le1
    rw [score_row]
    simp only [Nat.one_mul,List.map_cons,List.sum_cons] at lh ⊢
    omega

def Extension (k d : Nat) (b cs : List Nat) : Prop :=
  cs.length = d ∧ (∀ x ∈ cs, x ∈ usable k d b) ∧ okContacts k (inds b) cs = true ∧ cs.Pairwise (·≤·) ∧ (degrees (attach cs b)).all (d≤·)=true
theorem graphExtension {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    ∃ cs, Extension k d (encode G base) cs ∧ encode G (r::front++base) = attach cs (encode G base) := by
  let cs := contactsOf G base front
  have split := root_encoding G r front base ha hb ht
  change encode G (r::front++base) = attach cs (encode G base) at split
  have hbnd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1
  have hc (s) (mem : s ∈ cs) : s ∈ usable k d (encode G base) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    let S := base.toFinset.filter (G.Adj x)
    have row := inds_complete G base hbnd S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    have m := hcount x hx
    rw [sizeAt_finset G hbnd] at m
    change bits (base.map fun y => decide (G.Adj x y)) ∈ _
    rw [row_mark]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨row,by simpa [S] using m⟩,rfl⟩
  have guard_ (u w : List Nat) (h : cs=u++w) : guardRows k (encode G base) (inds (encode G base)) u := by
    let sl := front.take u.length
    have hu : contactsOf G base sl = u := by
      change (front.take u.length).map _=u
      rw [List.map_take, show front.map _=u++w from h, List.take_left]
    have ssub := (List.take_sublist u.length front).append (List.Sublist.refl base)
    have nodup : (sl++base).Nodup := (List.nodup_cons.mp hn).2.sublist ssub
    have sub : (sl++base).toFinset ⊆ A := by
      intro x hx
      rw [← hall]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (ssub.subset (List.mem_toFinset.mp hx)))
    have ha' (x) (hx : x∈sl) := ha x ((List.take_sublist u.length front).subset hx)
    have indep : Gᶜ.IsClique (sl.toFinset : Set V) := by
      rw [G.isClique_compl]
      intro x hx y hy hxy
      exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x (List.mem_toFinset.mp hx)) (ha' y (List.mem_toFinset.mp hy)) hxy
    have em := contacts G sl base (by intro x hx y hy adj; exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x hx) (ha' y hy) adj.ne adj)
    change encode G (sl++base)=shifted (contactsOf G base sl)++encode G base at em
    rw [← hu]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok_contacts G A k hs sl base nodup sub indep,?_⟩
    rw [← em]
    exact degrees_bound G ht A k hs _ nodup sub
  have final_ : (degrees (attach cs (encode G base))).all (d≤·)=true := by
    rw [← split,degrees_encode,List.all_eq_true]
    intro n hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    simpa only [decide_eq_true_eq,sizeAt_finset G hn,hall] using hmin x (hall ▸ List.mem_toFinset.mpr hx)
  exact ⟨cs, ⟨by simp [cs,contactsOf,hd], hc,
    (Bool.and_eq_true_iff.mp (guard_ cs [] (by simp))).1, horder, final_⟩, split⟩

theorem rootSplitting {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (norm : List Nat → List Nat)
    (hnorm : ∀ l : List V, ∃ l' : List V, l'.Perm l ∧ encode G l'=norm (encode G l))
    (k : Nat) (A : Finset V) (non : A.Nonempty) (cap : Nat) (hs : Small G A (k+1))
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap) :
    ∃ (vs : List V) (d : Nat) (b cs : List Nat), vs.Nodup ∧ vs.toFinset=A ∧ d≤cap ∧
      b∈levels norm k (A.card-1-d) (k-1) ∧ Extension (k+1) d b cs ∧ attach cs b∈grow (k+1) d b ∧
      encode G vs=attach cs b ∧ ∃ B : Finset V, B.card = A.card - 1 - d ∧ Small G B k := by
    obtain ⟨r,hr,hmin⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) non
    let N := A.filter (G.Adj r)
    let B := A \ insert r N
    let d := N.card
    have hNr : r∉N := by simp [N]
    have hNA : N⊆A := Finset.filter_subset ..
    have hBA : B⊆A := Finset.sdiff_subset
    have hu' : d≤cap := by obtain ⟨x,hx,hh⟩ := hu non; exact (hmin x hx).trans hh
    have hdk : d≤k := Nat.le_of_lt_succ (hs N hNA (neighbors_small G ht A r))
    have hBcard : B.card + d + 1 = A.card := by
      have hh := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hr hNA)
      rw [Finset.card_insert_of_notMem hNr] at hh
      omega
    have rB : r∉B := by simp [B]
    have hbase (x) (hx : x∈B) : ¬G.Adj r x := by
      have h := Finset.mem_sdiff.mp hx
      exact fun ha => h.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.1,ha⟩))
    have noK : Small G B k := by
      intro S hS hI
      have rn : r∉S := fun h => rB (hS h)
      have indep : Gᶜ.IsClique (insert r S : Finset V) := by
        rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
        exact ⟨hI,fun x hx => ⟨fun e => rn (e ▸ hx),hbase x (hS hx)⟩⟩
      have hh := hs (insert r S) (Finset.insert_subset hr (hS.trans hBA)) indep
      rw [Finset.card_insert_of_notMem rn] at hh
      omega
    obtain ⟨base,hbn,hb,cls⟩ := levels_complete G ht norm hnorm k B (k-1) noK (by
      rintro ⟨x,hx⟩
      have mm := noK (B.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht B x)
      exact ⟨x,hx,by omega⟩)
    obtain ⟨front,hfn,hf,sorted_⟩ := sorted_neigh G N base
    have ha (x) (hx : x∈front) : G.Adj r x := (Finset.mem_filter.mp (hf ▸ List.mem_toFinset.mpr hx)).2
    have hnot (x) (hx : x∈base) := hbase x (hb ▸ List.mem_toFinset.mpr hx)
    have dl : front.length=d := by rw [← List.toFinset_card_of_nodup hfn,hf]
    have nodup : (r::front++base).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · change r ∉ front++base
        rw [List.mem_append,not_or]
        exact ⟨fun h => hNr (hf ▸ List.mem_toFinset.mpr h), fun h => rB (hb ▸ List.mem_toFinset.mpr h)⟩
      · exact List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
    have cover : (r::front++base).toFinset=A := by
      ext x
      simp only [List.toFinset_cons,List.toFinset_append,hf,hb,B,Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
      have h1 : x=r → x∈A := fun h => h ▸ hr
      have h2 : x∈N → x∈A := fun h => hNA h
      grind
    have hcount (x) (hx : x∈front) : d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1 := by
      have xN : x∈N := hf ▸ List.mem_toFinset.mpr hx
      have adj := ha x hx
      have eq : A.filter (G.Adj x)=insert r (B.filter (G.Adj x)) := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_sdiff,B]
        constructor
        · rintro ⟨yA,xy⟩
          by_cases yr : y=r
          · exact Or.inl yr
          · exact Or.inr ⟨⟨yA,not_or.mpr ⟨yr,fun yN => G.isIndepSet_neighborSet_of_triangleFree ht r adj (Finset.mem_filter.mp yN).2 xy.ne xy⟩⟩,xy⟩
        · rintro (rfl|⟨⟨yA,_⟩,xy⟩)
          · exact ⟨hr,adj.symm⟩
          · exact ⟨yA,xy⟩
      have mm := hmin x (hNA xN)
      have mx := hs (A.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht A x)
      have rn : r∉B.filter (G.Adj x) := fun h => rB (Finset.mem_filter.mp h).1
      rw [eq,Finset.card_insert_of_notMem rn] at mm mx
      rw [sizeAt_finset G hbn,hb]
      exact ⟨mm,mx⟩
    obtain ⟨cs,hcs,enc⟩ := graphExtension G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    have gg := grow_complete G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    rw [enc] at gg
    exact ⟨r::front++base, d, encode G base, cs, nodup, cover, hu', by simpa only [show A.card-1-d=B.card by omega] using cls, hcs, gg, enc, B, by omega, noK⟩

theorem classify_by_extension {V : Type*} [DecidableEq V] (norm : List Nat → List Nat) (atlas : List (List Nat))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnorm : ∀ l : List V,
      ∃ v,v.Perm l ∧ encode G v=norm (encode G l))
    (classify : ∀ d≤3,2≤d → ∀ b∈levels norm 5 (15-d) 4,∀ cs,Extension 6 d b cs → attach cs b∈grow 6 d b →
      edges_ (attach cs b)≤33 → norm (attach cs b)∈atlas)
    (B : Finset V)
    (bc : B.card=16) (internal : (∑ x∈B,(B.filter (G.Adj x)).card)≤66)
    (ht : G.CliqueFree 3) (small : Small G B 6)
    (low : B.Nonempty → ∃ x∈B,(B.filter (G.Adj x)).card≤3)
    (smallFive : ∀ S : Finset V, Small G S 5 → S.card ≤ 13) :
    ∃ base : List V, base.Nodup ∧ base.toFinset=B ∧ encode G base∈atlas := by
  classical
  obtain ⟨vs,d,b,cs,hv,cover,hd,hb,ex,gg,enc,S,hS,hs⟩ := rootSplitting G ht norm hnorm 5 B
    (Finset.card_pos.mp (by omega)) 3 small low
  have re : (degrees (encode G vs)).sum=∑ x∈B,(B.filter (G.Adj x)).card := by
    have eq : degrees (encode G vs)=vs.map (fun x => (B.filter (G.Adj x)).card) := by
      rw [degrees_encode]
      apply List.map_congr_left
      intro x _
      rw [sizeAt_finset G hv,cover]
    rw [eq,← List.sum_toFinset _ hv,cover]
  have htri : edges_ (attach cs b)≤33 := by rw [enc,energy] at re; omega
  obtain ⟨ordered,hperm,he⟩ := hnorm vs
  refine ⟨ordered,hperm.nodup_iff.mpr hv,?_,?_⟩
  · rw [← cover]
    ext x
    exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
  · rw [he,enc]
    have dmin := smallFive S hs
    apply classify d hd (by omega) b _ cs ex gg htri
    simpa only [bc] using hb

private structure Move where
  source : List Nat
  target : List Nat
  swaps : List Nat
  verify : relabel swaps source = target
  sameEdges : edges_ source = edges_ target
private def decodeRows : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,z => (z % 2^n) :: decodeRows n (z / 2^n)
private def nibbles : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,z => (z%16)::nibbles n (z/16)
private def trivialMove : Move := ⟨[], [], [], rfl, rfl⟩

private def keyRows (xs : List Nat) := xs.foldl (fun n x => (65599 * n + x) % 4294967291) 0

-- Hashes select candidates. The source comparison in norm2 also checks for collisions.
private structure PackedMove where
  key : Nat
  source : Nat
  targetIndex : Nat
  swapCount : Nat
  swapCode : Nat

private def moveValid (n : Nat) (targets : Array Nat) (x : PackedMove) : Bool :=
  let source := decodeRows n x.source
  let target := decodeRows n (targets[x.targetIndex]?.getD 0)
  (relabel (nibbles x.swapCount x.swapCode) source == target) && (edges_ source == edges_ target)

private structure Orbit (n : Nat) (targets : Array Nat) where
  moves : Array PackedMove
  valid : moves.all (moveValid n targets) = true

private def findMove (moves : Array PackedMove) (key : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => moves.size
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match moves[mid]? with
      | none => moves.size
      | some x =>
        if key < x.key then findMove moves key fuel lo mid
        else if x.key < key then findMove moves key fuel (mid + 1) hi
        else mid
    else moves.size
termination_by structural fuel => fuel

private def orbitMove {n : Nat} {targets : Array Nat} (orbit : Orbit n targets) (key : Nat) : Move :=
  let index := findMove orbit.moves key 6 0 orbit.moves.size
  if h : index < orbit.moves.size then
    let x := orbit.moves[index]
    have valid := Bool.and_eq_true_iff.mp (Array.all_eq_true.mp orbit.valid index h)
    ⟨decodeRows n x.source, decodeRows n (targets[x.targetIndex]?.getD 0),
      nibbles x.swapCount x.swapCode, beq_iff_eq.mp valid.1, beq_iff_eq.mp valid.2⟩
  else trivialMove

private def lookupOrbit {n : Nat} {targets : Array Nat} (k : Nat) : List (Nat × Orbit n targets) → Move
  | [] => trivialMove
  | (_, orbit) :: rest =>
    match rest with
    | [] => orbitMove orbit k
    | (next, _) :: _ => if k < next then orbitMove orbit k else lookupOrbit k rest
termination_by structural rows => rows

private def orbitTargets4 : Array Nat := #[
    0x29]

private def orbit4_0 : Orbit 4 orbitTargets4 :=
  ⟨#[⟨0x2f88f3bb, 0x31, 0, 1, 0x2⟩], by decide +kernel⟩

private def orbit4 : List (Nat × Orbit 4 orbitTargets4) :=
    [(0x2f88f3bb, orbit4_0)]

private def orbitTargets7 : Array Nat := #[
    0x191981, 0x14c883, 0x10d283, 0x191841, 0x14cc83,
    0x14ca83]

private def orbit7_0 : Orbit 7 orbitTargets7 :=
  ⟨#[⟨0x679f4c9, 0x191c41, 0, 4, 0x4523⟩, ⟨0x6cbb84b, 0x14cc03, 1, 5, 0x23450⟩,
    ⟨0x8ab5aad, 0x14c283, 1, 11, 0x32341230123⟩, ⟨0x14c70dfc, 0x191a41, 0, 2, 0x42⟩,
    ⟨0x1518d17e, 0x14ca03, 2, 12, 0x234512012345⟩, ⟨0x24b051a2, 0x191c81, 0, 6, 0x453234⟩,
    ⟨0x29d45961, 0x19c203, 1, 15, 0x434523451230123⟩, ⟨0x414a8408, 0x191881, 3, 2, 0x42⟩,
    ⟨0x51256a35, 0x19a083, 1, 18, 0x434523451234012345⟩, ⟨0x6f6a2487, 0x191b01, 0, 8, 0x45342345⟩,
    ⟨0x72ae89e4, 0x19ca03, 4, 13, 0x3423451230123⟩, ⟨0x7db73dba, 0x191901, 3, 4, 0x4523⟩,
    ⟨0x8c12a280, 0x14d483, 5, 7, 0x5453451⟩, ⟨0x8d74355c, 0x10cb03, 2, 2, 0x51⟩,
    ⟨0x9a5fbbb3, 0x14d283, 5, 12, 0x545342123012⟩, ⟨0x9c3f5e15, 0x14c903, 2, 8, 0x52312012⟩,
    ⟨0xa2adccc5, 0x19c303, 4, 10, 0x3234123012⟩, ⟨0xa8acd4e6, 0x14d083, 1, 16, 0x3423451234501234⟩,
    ⟨0xb0fae5f8, 0x19c103, 1, 16, 0x4345234512301234⟩, ⟨0xbf71092a, 0x199083, 1, 19, 0x4345234512345012345⟩,
    ⟨0xe2d9cb3b, 0x19b083, 4, 16, 0x3423451234012345⟩, ⟨0xe84397eb, 0x191c01, 3, 8, 0x45342345⟩,
    ⟨0xf690b11e, 0x191a01, 3, 6, 0x453234⟩, ⟨0xf9d5167b, 0x19c903, 4, 14, 0x34234512301234⟩], by decide +kernel⟩

private def orbit7 : List (Nat × Orbit 7 orbitTargets7) :=
    [(0x679f4c9, orbit7_0)]

private def orbitTargets8 : Array Nat := #[
    0xc8cc103, 0xc8d2603]

private def orbit8_0 : Orbit 8 orbitTargets8 :=
  ⟨#[⟨0x3516055c, 0xc8e4803, 0, 6, 0x564345⟩, ⟨0x5a7cd088, 0xc8e0c03, 0, 9, 0x564534561⟩,
    ⟨0x78b32d61, 0xc8e2c03, 1, 8, 0x56453456⟩, ⟨0x926f7a64, 0xc8d2203, 0, 2, 0x53⟩,
    ⟨0x96e98a3a, 0xc8e4c03, 1, 10, 0x6564563456⟩, ⟨0xb50c23a0, 0xc8e2403, 0, 4, 0x5634⟩,
    ⟨0xcd8ae691, 0xc8e4903, 1, 4, 0x6453⟩, ⟨0xe5f5e60f, 0xc8e2603, 1, 2, 0x64⟩], by decide +kernel⟩

private def orbit8 : List (Nat × Orbit 8 orbitTargets8) :=
    [(0x3516055c, orbit8_0)]

private def orbitTargets12 : Array Nat := #[
    0x3233040e45240c007, 0x3233040e45840c007, 0x3234980e261862007, 0x3233040e45040c007, 0x3233040e45248c007,
    0x3234980e24c40c007, 0x3233032631889400f, 0x3233040e25848c007, 0x3234980e2618c2007, 0x3234980e261842007]

private def orbit12_0 : Orbit 12 orbitTargets12 :=
  ⟨#[⟨0x79e819, 0x3233040e4618c0007, 0, 27, 0x9a89789a6789a56789a456789a2⟩, ⟨0xc47db3, 0x3233040e2618c0007, 1, 27, 0x9a89789a6789a56789a456789a2⟩,
    ⟨0x38448c0, 0x3234980e5224c2007, 2, 29, 0xa9a89a7896789a56789a456789a12⟩, ⟨0x89e3e88, 0x3233040e25840c007, 0, 3, 0xa82⟩,
    ⟨0x8e8d422, 0x3233040e05840c007, 3, 3, 0xa82⟩, ⟨0x13dbd503, 0x3233040e492484007, 1, 32, 0x9a89789a678567845634523123450123⟩,
    ⟨0x14f22115, 0x3233040e45848c007, 4, 36, 0xa86453456789a23456789a1230123456789a⟩, ⟨0x15874c49, 0x3233040e05848c007, 0, 36, 0xa86453456789a23456789a1230123456789a⟩,
    ⟨0x1751cedf, 0x3234980e5224c0007, 5, 28, 0xa9a89a7896789a56789a456789a2⟩, ⟨0x1addeb62, 0x3233040e4a24c4007, 4, 34, 0xa896745345678923456789a10123456789⟩,
    ⟨0x1cdc718f, 0x3234980e461892007, 2, 3, 0x975⟩, ⟨0x1db06cf7, 0x2991074a89489800f, 6, 33, 0xa9786756345623456789123456789a012⟩,
    ⟨0x25b39e4d, 0x3233040e411882007, 3, 26, 0x9a89789a678956789a45678912⟩, ⟨0x2eab7181, 0x3233040e4a24c2007, 7, 26, 0x9a89789a6789a56789a456789a⟩,
    ⟨0x4197de9d, 0x3234980e4618c2007, 8, 3, 0x975⟩, ⟨0x4278f7a0, 0x3233040e4a24c0007, 0, 29, 0xa9a89a789a6789a56789a456789a2⟩,
    ⟨0x44b861eb, 0x3233040e41248c007, 1, 27, 0x9a89789a678956789a456789212⟩, ⟨0x455896d0, 0x3233040e4a248c007, 7, 6, 0xa86421⟩,
    ⟨0x4cfc13b5, 0x3234980e45240c007, 5, 3, 0x975⟩, ⟨0x53e527b5, 0x3233040e452484007, 0, 21, 0x9a8678943456234101234⟩,
    ⟨0x54fb73c7, 0x3233040e41848c007, 0, 27, 0x9a89789a678956789a456789212⟩, ⟨0x556564bc, 0x3234980e4618c0007, 4, 42, 0xa89a78675678456783456782345671234560123456⟩,
    ⟨0x55affa56, 0x3234980e2618c0007, 4, 43, 0xa89a786756784567834567892345671234501234567⟩, ⟨0x5d3f2591, 0x3234980e45840c007, 4, 47, 0xa89786756789a4567893456782345678123456780123456⟩,
    ⟨0x5d89bb2b, 0x3234980e25840c007, 4, 48, 0xa89786756789a45678934567234567812345678901234567⟩, ⟨0x5dd450c5, 0x3234980e05840c007, 1, 19, 0x9a89789a54534523450⟩,
    ⟨0x62e48f44, 0x3233040e498812007, 1, 2, 0x64⟩, ⟨0x63546fab, 0x3233040e198812007, 0, 5, 0xa8642⟩,
    ⟨0x6379ba78, 0x3233040e098812007, 3, 5, 0xa8642⟩, ⟨0x665d25e4, 0x3233040e461882007, 0, 32, 0xa8645345678923456789a10123456789⟩,
    ⟨0x6b37707e, 0x3233040e1a04c4007, 0, 23, 0x9a896789a45345234120123⟩, ⟨0x6f83076b, 0x3233040e498892007, 4, 38, 0xa8967453456789a23456789a1230123456789a⟩], by decide +kernel⟩

private def orbit12_1 : Orbit 12 orbitTargets12 :=
  ⟨#[⟨0x6ff2e7d2, 0x3233040e198892007, 7, 2, 0x64⟩, ⟨0x7018329f, 0x3233040e098892007, 0, 38, 0xa8967453456789a23456789a1230123456789a⟩,
    ⟨0x7f04f69d, 0x3233040e1a04c2007, 1, 32, 0x9a878967856745634523412345601234⟩, ⟨0x811e43cd, 0x3233040e2608c4007, 1, 30, 0x9a8789678567456345234123450123⟩,
    ⟨0x8e22e79d, 0x3233032629889800f, 6, 6, 0xa82312⟩, ⟨0x92d27cbc, 0x3233040e1a04c0007, 3, 26, 0x9a89789a6789a56789a456789a⟩,
    ⟨0x93ee7a67, 0x3233040e412484007, 3, 28, 0xa9a89a789a678956789a45678912⟩, ⟨0x948eaf4c, 0x3233040e4a2484007, 0, 34, 0xa896745345678923456789a10123456789⟩,
    ⟨0x94ebc9ec, 0x3233040e2608c2007, 0, 25, 0x9a896789a4534562341201234⟩, ⟨0x95dcdd63, 0x3234980e2610c2007, 9, 28, 0xa9a89a7896789a56789a456789a1⟩,
    ⟨0x99a30c40, 0x3234980e4628c2007, 2, 27, 0xa989a789a6789a56789456789a1⟩, ⟨0x9ce5b86a, 0x3234980e45040c007, 0, 16, 0x9a87894534523450⟩,
    ⟨0xa28b221d, 0x3233040e490812007, 3, 2, 0x64⟩, ⟨0xa5a0f8e4, 0x3233040e491882007, 0, 19, 0x9a86789434523410123⟩,
    ⟨0xa8b9500b, 0x3233040e2608c0007, 3, 28, 0xa9a89a789a6789a56789a456789a⟩, ⟨0xa9aa6382, 0x3234980e2610c0007, 0, 28, 0xa8978456789a3456789234567890⟩,
    ⟨0xad70925f, 0x3234980e4628c0007, 5, 26, 0xa989a789a6789a56789456789a⟩, ⟨0xaf8c5a1d, 0x3233040e458892007, 7, 26, 0x9a89789a678956789a45678912⟩,
    ⟨0xbb48a287, 0x3234980e461882007, 9, 3, 0x975⟩, ⟨0xc4a5bc82, 0x3233040e49248c007, 4, 3, 0x641⟩,
    ⟨0xc7f0f4e7, 0x3233040e461892007, 7, 4, 0xa821⟩, ⟨0xd4e8ce5e, 0x3233040e49848c007, 7, 28, 0xa9a89a789a678956789a45678912⟩,
    ⟨0xd8dedbd6, 0x3233040e4618c4007, 7, 28, 0xa9a89a789a6789a56789a456789a⟩, ⟨0xd9297170, 0x3233040e2618c4007, 4, 7, 0xa864212⟩,
    ⟨0xdcd6e0dd, 0x3234980e24840c007, 0, 13, 0x9a78453452340⟩, ⟨0xe5aa4b96, 0x3233040e451882007, 1, 34, 0x9a89789a67856784563452312345601234⟩,
    ⟨0xe7bdf95f, 0x3234980e1a04c0007, 1, 23, 0x8456789a345678923456780⟩, ⟨0xe98cb0f5, 0x3234980e4608c2007, 9, 27, 0xa989a789a6789a56789456789a1⟩,
    ⟨0xecac61f5, 0x3233040e4618c2007, 4, 32, 0xa8645345678923456789a10123456789⟩, ⟨0xecf6f78f, 0x3233040e2618c2007, 4, 4, 0xa821⟩,
    ⟨0xef95accf, 0x3233040e418892007, 0, 29, 0xa9a89a789a678956789a456789212⟩, ⟨0xfa964fc0, 0x3233040e491812007, 0, 2, 0x64⟩], by decide +kernel⟩

private def orbit12_2 : Orbit 12 orbitTargets12 :=
  ⟨#[⟨0xfd5a3714, 0x3234980e4608c0007, 0, 27, 0xa89a7456789a345678923456780⟩], by decide +kernel⟩

private def orbit12 : List (Nat × Orbit 12 orbitTargets12) :=
    [(0x79e819, orbit12_0), (0x6ff2e7d2, orbit12_1), (0xfd5a3714, orbit12_2)]

private def orbitTargets13 : Array Nat := #[
    0x3233040e4a24c223000f]

private def orbit13_0 : Orbit 13 orbitTargets13 :=
  ⟨#[⟨0x75f6ee0f, 0x3233040e4618c424800f, 0, 2, 0x75⟩], by decide +kernel⟩

private def orbit13 : List (Nat × Orbit 13 orbitTargets13) :=
    [(0x75f6ee0f, orbit13_0)]

private def orbitTargets16 : Array Nat := #[
    0xc8cc103916103001e4112088420007, 0xc8cc10392893088c003d0820060003, 0xc8cc103914103001cc8430401c0007, 0xc8cc103914103001d204c8410c0007, 0xc8cc103914103001e30488401c0007,
    0xc8cc103914103001cc842441180007, 0xc8cc103914103001d244c841080007, 0xc8cc103914103001cc0430401c0007, 0xc8cc103914903001e00588401c0007, 0xc8cc103914103001e20588401c0007,
    0xc8cc103914103001e20488401c0007, 0xc8cc103914903001e18580400c0007, 0xc8cc103914103001e30484401c0007, 0xc8cc103914103001d204c8401c0007, 0xc8cc103914103001cc8420401c0007,
    0xc8cc103914103001e304c0401c0007, 0xc8cc103914903001e0858840140007, 0xc8cc103914103001cc4430401c0007, 0xc8cc103914903001e2098280420007, 0xc8cc103914103001cc8424401c0007,
    0xc8cc10392893088c003c03c0010003, 0xc8cc103914103001e30580401c0007, 0xc8cc103914103001d244c901080007, 0xc8cc103914103001e24488401c0007, 0xc8cc103914103001cc902381020007,
    0xc8cc103914103001e204c8401c0007, 0xc8cc103914103001d204c9010c0007, 0xc8cc103914903001e10580401c0007, 0xc8cc103914103001cc842381020007, 0xc8cc103914903001e08580401c0007,
    0xc8cc103914903001e0098280c20007, 0xc8cc103914903001e1818801240007, 0xc8cc103914903001e1058844040007, 0xc8cc103916103001d20448410c0007, 0xc8cc103914903001e10580440c0007,
    0xc8cc103914903001e0198080c20007]

private def orbit16_0 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0xf9c184, 0xc8cc103916103001e20a084c100007, 0, 5, 0xec621⟩, ⟨0x482c763, 0xc8cc10392893088c003c1900220003, 1, 28, 0xdecdbcde9789a678545678345678⟩,
    ⟨0x5a8fbb5, 0xc8cc103916103001e4111848040007, 2, 85, 0xedecdebcdeabc9abc89a786789a56789abc456789abc3456789abc23456789abc1234567890123456789a⟩, ⟨0x5e5a0e2, 0xc8cc103914103001e24a090c400007, 3, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩,
    ⟨0x63204f3, 0xc8cc10392893088c003e200c080003, 1, 57, 0xdebabc9abcde89abcd786789abc56789abc456789abcde3456789abc1⟩, ⟨0x7a99613, 0xc8cc103914103001e0198280c20007, 4, 16, 0xdecbcd8978967842⟩,
    ⟨0x7b23fa9, 0xc8cc103914903001e3008384020007, 5, 100, 0xdecdbcdeabcd9abcde89abcde789abcde67856789abc456789abcd34567823456789abcd123456789abcde0123456789abcd⟩, ⟨0x7fc8e80, 0xc8cc10392893088c003d1800220003, 1, 36, 0xcbcde9abcd8789abc6789abc567843456789⟩,
    ⟨0x823fa85, 0xc8cc10392893088c003e2400480003, 1, 42, 0xcbcde9abcde89a789abc6789ab567894563456789a⟩, ⟨0x8e7d7fe, 0xc8cc103914103001cc902441180007, 6, 75, 0xecdbc89abcde789abc6789abcde4563456789abcd234567123456789abcde0123456789abcd⟩,
    ⟨0x900ea5e, 0xc8cc103914103001cc8024411c0007, 2, 39, 0xecabc989abc789abc6789abc56789456789a212⟩, ⟨0x90b6314, 0xc8cc103914103001e3008444180007, 7, 68, 0xdecdabcde8789a67854567893456789abcd23456789abcde1234560123456789abcd⟩,
    ⟨0x970068d, 0xc8cc103914903001e0098288420007, 8, 67, 0xedecdbcdabcde9abcd89abcde789abcde67856789abcd42345123456789abcde012⟩, ⟨0x9ad742a, 0xc8cc103914103001e30188440c0007, 9, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0xbf88518, 0xc8cc103914103001d204c8010c0007, 10, 37, 0xecabc989abc789abc6789abc56789456789a1⟩, ⟨0xcbd2cc6, 0xc8cc103914903001e2018284420007, 11, 54, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc12⟩,
    ⟨0xd047d34, 0xc8cc103914103001d044c181880007, 12, 58, 0xecdab8789abc6789abc5456789a345678923456123456789a012345678⟩, ⟨0xd22c0fc, 0xc8cc10392893088c003c8420840003, 1, 28, 0xedcdeabcd8786789567894534567⟩,
    ⟨0xd493b18, 0xc8cc103916103001e4090280c20007, 4, 78, 0xdecbcdabc9ab89a789a656789abc456789abc3456789abc23456789abc1234567890123456789a⟩, ⟨0xdb444bb, 0xc8cc103914103001e182048c500007, 5, 35, 0xdecdbcdeabc9abc89a789656789a4567821⟩,
    ⟨0xde786b9, 0xc8cc103914103001e186008c100007, 7, 78, 0xdecdbcdeabcde9abcde89abcde789abcde656789abc4567834562345678123456789abcd012345⟩, ⟨0xe708857, 0xc8cc103914103001e31104440c0007, 13, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩,
    ⟨0xfd525ef, 0xc8cc10392893088c003e4048800003, 1, 54, 0xdbcab9abcde89abcd789a6789abc56789ab456789abcd3456789ab⟩, ⟨0xfff015e, 0xc8cc103914103001e3008b04220007, 12, 44, 0xecdeabc8789678545678934567892345678123401234⟩,
    ⟨0x104a80fa, 0xc8cc103914103001e0818a01240007, 14, 34, 0xdecdbcdeabc9abc89a789656789a456782⟩, ⟨0x10eaf40f, 0xc8cc103914103001e4111808240007, 7, 35, 0xdecabcd8789678545673456234512340123⟩,
    ⟨0x11f785dc, 0xc8cc103916103001e204c801140007, 3, 79, 0xedcdebcdeabc9abc89a7678956789a4567893456789abcde23456789abc1234560123456789abcd⟩, ⟨0x135a1887, 0xc8cc103914103001e24a090c100007, 13, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩,
    ⟨0x1407d25a, 0xc8cc103914103001e3018444080007, 14, 54, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc12⟩, ⟨0x174b57ff, 0xc8cc103916103001e0198080c20007, 4, 80, 0xdecdbcdeabc9abc89a789a656789abc456789abc3456789abc23456789ab1234567890123456789a⟩,
    ⟨0x1798c033, 0xc8cc103914103001e4818a01240007, 2, 34, 0xdecdbcdeabc9abc89a789656789a456782⟩, ⟨0x19104b22, 0xc8cc103914103001d244c801180007, 15, 37, 0xecabc989abc789abc6789abc56789456789a1⟩], by decide +kernel⟩

private def orbit16_1 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0x1a00df06, 0xc8cc103914903001e1818840240007, 16, 43, 0xedecdebcdabcde9ab89abc6789a5456783452345670⟩, ⟨0x1f58a4f4, 0xc8cc10392893088c003e3004080003, 1, 45, 0xecdbab9abc89ab789abc6789a567456789abc3456789a⟩,
    ⟨0x2000ca42, 0xc8cc103914103001e300c444180007, 17, 68, 0xdecdabcde8789a67854567893456789abcd23456789abcde1234560123456789abcd⟩, ⟨0x202b0057, 0xc8cc10392893088c003e008c200003, 1, 44, 0xebc9ab89789abc6789abc56789abcde453456789abc1⟩,
    ⟨0x219d5d7a, 0xc8cc103914103001e4192088420007, 3, 16, 0xdecbcd8978967842⟩, ⟨0x23b53f4b, 0xc8cc103914103001d044c901880007, 15, 34, 0xdecdbcdeabcd9abcde87856789abcd4512⟩,
    ⟨0x268fb678, 0xc8cc10392893088c003c2440480003, 1, 24, 0xdecbcd789675674567834567⟩, ⟨0x26ecf4ad, 0xc8d2603893103001e10580400c0007, 18, 36, 0xecdbc89abcde789abcd6789abcd534523450⟩,
    ⟨0x2710d847, 0xc8cc10392893088c003cc041800003, 1, 43, 0xabc989abc789abcd678956789ab456789a3456789ab⟩, ⟨0x2c3a8918, 0xc8cc10392893088c003e4008180003, 1, 45, 0xedcbcabcd9a89abc6789a56789abc456789abcde34561⟩,
    ⟨0x2d4eedb6, 0xc8cc103914103001cc8030411c0007, 19, 39, 0xecabc989abc789abc6789abc56789456789a212⟩, ⟨0x2f2d80cc, 0xc8cc103914103001e3018446080007, 19, 54, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc12⟩,
    ⟨0x30555bb5, 0xc8cc103914103001e4190080c20007, 14, 15, 0xdecbcd897896784⟩, ⟨0x30a86e47, 0xc8cc10392893088c003d3202000003, 20, 43, 0xecbc9abc8789abc6789ab56789abcd45673456789ab⟩,
    ⟨0x31221f0b, 0xc8cc103914103001d044c9010c0007, 21, 34, 0xdecdbcdeabcd9abcde87856789abcd4512⟩, ⟨0x316c740e, 0xc8cc103914103001cc0430411c0007, 5, 39, 0x8978967843456789a2345612345678012345678⟩,
    ⟨0x33e5ca3b, 0xc8cc103916103001e0098280c20007, 2, 77, 0xdecbcdabc9ab89a789a656789abc456789abc3456789abc23456789ab1234567890123456789a⟩, ⟨0x35240c26, 0xc8cc103916103001cc802441180007, 22, 75, 0xecdbc89abcde789abc6789abcde4563456789abcd234567123456789abcde0123456789abcd⟩,
    ⟨0x3539a520, 0xc8cc10392893088c003e40c8000003, 20, 37, 0xecdb9789abcd656456789abcde3456789abcd⟩, ⟨0x35839e8b, 0xc8cc103914103001e1918801240007, 23, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩,
    ⟨0x36494806, 0xc8cc103914103001e244c801180007, 12, 67, 0xdecabcd89789a67854567893456789abcd23456789abcde1234560123456789abcd⟩, ⟨0x36b9526a, 0xc8cc103916103001d30440401c0007, 6, 48, 0xdecdabcde9abcde8978956789abcde45673423456789ab01⟩,
    ⟨0x38f18e3e, 0xc8cc103914103001e4192488400007, 6, 16, 0xdecbcd8978967842⟩, ⟨0x38fe176e, 0xc8cc103914103001e4112488420007, 4, 35, 0xeca89789abcd6789abcde56456789abcd12⟩,
    ⟨0x390cad76, 0xc8cc10392893088c003cc400840003, 1, 54, 0xecdebca9abcde89abcde789abc6789abcde56456789a3456789abc⟩, ⟨0x392c3da8, 0xc8cc103914103001e20488411c0007, 3, 37, 0xecabc989abc789abc6789abc56789456789a1⟩,
    ⟨0x3951a058, 0xc8cc10392893088c003e1084200003, 1, 39, 0xedcdebabcd9abcde8789abcd5678456789abc34⟩, ⟨0x3bd00f4c, 0xc8cc103914103001e4192080c20007, 13, 16, 0xdecbcd8978967842⟩,
    ⟨0x3e9cea30, 0xc8cc103914103001cc803301220007, 17, 38, 0xa8789678545678934567892345678123401234⟩, ⟨0x3fbc1f33, 0xc8cc103914103001e4112488500007, 12, 35, 0xeca89789abcd6789abcde56456789abcd12⟩,
    ⟨0x40a0545d, 0xc8cc103914103001e20a084c100007, 10, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩, ⟨0x40bb9cb5, 0xc8cc103914103001e24a180c100007, 2, 59, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde⟩], by decide +kernel⟩

private def orbit16_2 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0x4521602d, 0xc8cc10392893088c003e4820100003, 20, 37, 0xdecbc89abcde789a6789abc56789abcde3456⟩, ⟨0x454f8e8e, 0xc8cc103914103001e4111848040007, 14, 35, 0xeca89789abcd6789abcde56456789abcd12⟩,
    ⟨0x46593f05, 0xc8cc10392893088c003c1820120003, 1, 35, 0xdecbcdabcd9ab89ab7896789a5674345678⟩, ⟨0x46cec743, 0xc8cc103914103001e30180440c0007, 10, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0x48c47273, 0xc8cc10392893088c003c1180210003, 1, 32, 0xdcdbcdab9ab789abcd6789abcd456734⟩, ⟨0x4a04cdc5, 0xc8cc103914103001e40a184c100007, 12, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩,
    ⟨0x4b907ece, 0xc8cc10392893088c003e000c180003, 20, 42, 0xec9789abcde6785678456789abcde3456789abcde1⟩, ⟨0x4c1a1f83, 0xc8cc103914103001e4091848140007, 5, 43, 0xdec89789a6789453456789abcd23451234567012345⟩,
    ⟨0x4c88ae1d, 0xc8cc103914103001e4812488500007, 6, 43, 0xdec89a789ab674534567823456789abcd1234012345⟩, ⟨0x4cefcdf1, 0xc8cc103914103001e4090280c20007, 7, 15, 0xdecbcd897896784⟩,
    ⟨0x4dcc14e5, 0xc8cc103914103001d304c8010c0007, 23, 37, 0xecabc989abc789abc6789abc56789456789a1⟩, ⟨0x4f00894a, 0xc8cc103914103001d244c801880007, 12, 37, 0xecabc989abc789abc6789abc56789456789a1⟩,
    ⟨0x4f348e46, 0xc8cc103914103001e24a080c140007, 24, 35, 0xdecdbcdeabc9abc89a789656789a4567821⟩, ⟨0x514c3c86, 0xc8cc103914103001e186008c500007, 6, 34, 0xdecdbcdeabc9abc89a789656789a456781⟩,
    ⟨0x5155ae4b, 0xc8cc10392893088c003d1820020003, 20, 26, 0xdcdebcd89a789abcd678956783⟩, ⟨0x51afde26, 0xc8cc10392893088c003c4801300003, 1, 44, 0xdba9abc89abc7896789abc56789ab4567893456789a1⟩,
    ⟨0x521e10c7, 0xc8cc103914103001e1818a01240007, 19, 34, 0xdecdbcdeabc9abc89a789656789a456782⟩, ⟨0x52c7bf2b, 0xc8cc103914103001e300c0441c0007, 12, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0x52d0d964, 0xc8cc103914103001e4911801240007, 12, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩, ⟨0x548f9ad6, 0xc8cc10392893088c003e00cc000003, 1, 38, 0xedcbcabcd89ab678956789abcd456789abcd34⟩,
    ⟨0x54d23096, 0xc8cc10392893088c003c0820160003, 1, 27, 0xdcdebcd89a789abcd6789567831⟩, ⟨0x56f1ead8, 0xc8cc103914103001e0198080c20007, 10, 16, 0xdecbcd8978967842⟩,
    ⟨0x576c8827, 0xc8cc103914103001e3018444480007, 13, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩, ⟨0x579be45e, 0xc8cc103914103001e3008384020007, 7, 81, 0xdecdbcdeabcde9abcde89abcde789abc67856789ab456789a3456723456789123456789a012345678⟩,
    ⟨0x586a8188, 0xc8cc103914103001e4092280c20007, 12, 82, 0xdeab89789abc6789abcde567456789abcd3456789abc23456789abc123456789abcde0123456789abc⟩, ⟨0x5932864f, 0xc8cc10392893088c003c4901200003, 1, 39, 0xedcdebcdabc9ab89a789656789456789a345678⟩,
    ⟨0x5a4f52df, 0xc8cc103914903001e4018848140007, 16, 40, 0x9678456789abcde3456789abcde23456789ab012⟩, ⟨0x5aa4a4a0, 0xc8cc103914903001e30480401c0007, 5, 66, 0xdecdbcdabcde9abc89a789656789abcd456783456789a234567812345012345678⟩,
    ⟨0x5af9908c, 0xc8cc103914103001e4191808240007, 5, 16, 0xdecbcd8978967841⟩, ⟨0x5c6d690a, 0xc8cc103914103001d244c8010c0007, 4, 37, 0xecabc989abc789abc6789abc56789456789a1⟩,
    ⟨0x5cd1b28a, 0xc8cc103914103001d204c8011c0007, 25, 37, 0xecabc989abc789abc6789abc56789456789a1⟩, ⟨0x5e402a11, 0xc8cc103914103001e4198080c20007, 25, 16, 0xdecbcd8978967842⟩], by decide +kernel⟩

private def orbit16_3 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0x5e582c97, 0xc8cc103914103001e4112088c20007, 25, 35, 0xeca89789abcd6789abcde56456789abcd12⟩, ⟨0x5e6cc7e8, 0xc8cc103914103001e192048c100007, 12, 39, 0xdecdabcde897896785645673456234512340123⟩,
    ⟨0x5e85da48, 0xc8cc103914103001e182048c140007, 6, 42, 0xec89abcde789abcd6789abcd434562345123450123⟩, ⟨0x6043900b, 0xc8cc10392893088c003d1002220003, 1, 31, 0xedecabcd9a789a56789abcd45678931⟩,
    ⟨0x6046c886, 0xc8cc103914103001e0918809240007, 26, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde1⟩, ⟨0x60d69264, 0xc8cc103914103001d044c101880007, 7, 35, 0xdecdbcdeabcd9abcde87856789abcd45212⟩,
    ⟨0x61e4c353, 0xc8cc103914103001e20488441c0007, 26, 37, 0xecabc989abc789abc6789abc56789456789a1⟩, ⟨0x61f475b5, 0xc8cc103914103001e30180460c0007, 23, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0x629e7454, 0xc8cc103914103001e2192046400007, 9, 37, 0xecabc989abc789abc6789abc56789456789a2⟩, ⟨0x64e0ffcc, 0xc8cc103914103001e3018444180007, 2, 54, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc12⟩,
    ⟨0x657bfc15, 0xc8cc10392893088c003c8400c40003, 1, 44, 0xdebcab9abc89abc76789abc56789abc4567834567891⟩, ⟨0x66435c54, 0xc8cc103914103001e186018c100007, 21, 59, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde⟩,
    ⟨0x66958c81, 0xc8cc10392893088c003c1980200003, 20, 24, 0xdecbcd789675674567834567⟩, ⟨0x6989c2a5, 0xc8d2603893103001e106018c000007, 18, 41, 0xdbc8786756789abcde3456789abcd23456789abc0⟩,
    ⟨0x6ae7b67c, 0xc8cc103916103001e30480401c0007, 6, 47, 0xdecdabcde9abcde8978956789abcd4563423456789abc01⟩, ⟨0x6b149e32, 0xc8cc103914903001e24a080c100007, 19, 49, 0xedcdebcdabc9ab89a78967895678945673456234512340123⟩,
    ⟨0x6cf1728f, 0xc8cc103914903001e182048c400007, 27, 39, 0xdecdabcde897896785645673456234512340123⟩, ⟨0x6f56dd2a, 0xc8cc103914103001e186048c100007, 15, 59, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde⟩,
    ⟨0x6f6b4ba0, 0xc8cc103914103001e4811a01240007, 17, 34, 0xdecdbcdeabc9abc89a789656789a456782⟩, ⟨0x6f7310d6, 0xc8cc103914103001d844c101880007, 5, 68, 0xdecdbcde989a789a674563456789abcde23456789abcde12345670123456789abcde⟩,
    ⟨0x70b22d05, 0xc8cc103914103001cc048381820007, 6, 69, 0xdecdbcde989789678945345678923456789abcde123456789abcde0123456789abcde⟩, ⟨0x715784e4, 0xc8d2603893103001e4010848140007, 18, 49, 0xdcbabc8789ab656789abcde43456789abcde23456789ab012⟩,
    ⟨0x738c5d14, 0xc8cc103914103001e0098280c20007, 7, 77, 0xdecbcdabc9ab89a789a656789abc456789abc3456789abc23456789ab1234567890123456789a⟩, ⟨0x74ca9eff, 0xc8cc103914103001cc802441180007, 7, 39, 0xa87896785645678934567892345678123401234⟩,
    ⟨0x75ac5d5b, 0xc8cc103914103001e4112488c00007, 15, 35, 0xeca89789abcd6789abcde56456789abcd12⟩, ⟨0x76732100, 0xc8cc103914903001e4090848140007, 27, 81, 0xdeab8789abc6789abcde567456789abcd3456789abc23456789abc123456789abcde0123456789abc⟩,
    ⟨0x78471eac, 0xc8cc10392893088c003e0820120003, 1, 29, 0xedecdebcdeabcd9abcde89abcd456⟩, ⟨0x787888e1, 0xc8cc103914103001e4912088420007, 26, 16, 0xdecbcd8978967842⟩,
    ⟨0x79ff2e48, 0xc8cc103914103001e2112446400007, 21, 37, 0xecabc989abc789abc6789abc56789456789a2⟩, ⟨0x7a0aaf6e, 0xc8cc103914103001e204c8011c0007, 13, 37, 0xecabc989abc789abc6789abc56789456789a1⟩,
    ⟨0x7a3a3cf8, 0xc8cc103914103001e3110444080007, 14, 33, 0xdecdbcdeabcd9abcde87856789abcd451⟩, ⟨0x7a46d2e5, 0xc8cc103914903001e101884c040007, 16, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩], by decide +kernel⟩

private def orbit16_4 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0x7a65ea34, 0xc8cc103914903001e182048c100007, 21, 39, 0xdecdabcde897896785645673456234512340123⟩, ⟨0x7ada9c4d, 0xc8cc103914103001e4098280c20007, 15, 16, 0xdecbcd8978967842⟩,
    ⟨0x7aed577f, 0xc8cc10392893088c003cc440800003, 20, 36, 0xcbcde9abcd8789abc6789abc567843456789⟩, ⟨0x7b57b00e, 0xc8cc103916103001e24a080c100007, 2, 49, 0xedcdebcdabc9ab89a78967895678945673456234512340123⟩,
    ⟨0x7bcb62f8, 0xc8cc103914103001e2110444480007, 10, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩, ⟨0x7ce13ac2, 0xc8cc103914103001e0818a09240007, 24, 62, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde212⟩,
    ⟨0x7d29dae1, 0xc8cc103914903001e4910801240007, 17, 48, 0xdecdbcdeabc9abc89a789656789456734562345612340123⟩, ⟨0x7dcb2ad1, 0xc8cc103914103001e4910a01240007, 15, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩,
    ⟨0x80c8475c, 0xc8cc103914103001e4118088c20007, 13, 35, 0xeca89789abcd6789abcde56456789abcd12⟩, ⟨0x83b48d70, 0xc8cc103916103001cc802381020007, 28, 102, 0xdecdbcdeabcd9abcde89abcde789abcde67856789abcd456789abcde34567823456789abcd123456789abcde0123456789abcd⟩,
    ⟨0x84050a2a, 0xc8cc103914103001e20a084c500007, 3, 35, 0xdecdbcdeabc9abc89a789656789a4567812⟩, ⟨0x84a6c5da, 0xc8cc10392893088c003e2024080003, 1, 39, 0xa897896789abcde56789abcd4563456789abcde⟩,
    ⟨0x85b4f08f, 0xc8cc103914103001e3112444080007, 24, 53, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc2⟩, ⟨0x865ac971, 0xc8cc103914903001e3008844140007, 27, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0x8746168f, 0xc8cc103914103001e2112444480007, 26, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩, ⟨0x87a51c43, 0xc8cc103914903001e4112088420007, 23, 95, 0xdecbcdeabc9abcd89abc789abcde67856789ab456789abcd3456789abc23456789ab123456789abcde0123456789abc⟩,
    ⟨0x88466c33, 0xc8cc103914103001e4112288420007, 23, 35, 0xeca89789abcd6789abcde56456789abcd12⟩, ⟨0x88908ad2, 0xc8cc103916103001d244c801080007, 6, 56, 0xecdabc9abcde89abcd789abc56789abcde456789abc3456789a23450⟩,
    ⟨0x89f35905, 0xc8cc10392893088c003e208c000003, 1, 66, 0xedcdebcdeabcde9abcde89abcde789678956789abcde456789abcd3456789abcde⟩, ⟨0x8a975df9, 0xc8cc10392893088c003e4008900003, 1, 59, 0xedcdebcdabcde9abcd89abcde76756789abcde456789abc3456789abcd1⟩,
    ⟨0x8aa8fc10, 0xc8cc103916103001e182048c100007, 15, 39, 0xdecdabcde897896785645673456234512340123⟩, ⟨0x8ad2894f, 0xc8cc103914103001cc848381020007, 24, 37, 0xecabc989abc789abc6789abc56789456789a2⟩,
    ⟨0x8c55d151, 0xc8cc10392893088c003c24200c0003, 1, 37, 0xdecdbcdabcde9ab89abc78967895645634567⟩, ⟨0x8d6cecbd, 0xc8cc103916103001e4910801240007, 2, 48, 0xdecdbcdeabc9abc89a789656789456734562345612340123⟩,
    ⟨0x8eb54013, 0xc8cc103914103001e4850a01240007, 12, 59, 0xecdab89789abcd6789abcde56456783456782345123456789abcd012345⟩, ⟨0x8f5e2b0b, 0xc8cc103914103001e4191848040007, 28, 15, 0xdecbcd897896784⟩,
    ⟨0x8fccb9a5, 0xc8cc103914103001e4912488400007, 22, 16, 0xdecbcd8978967842⟩, ⟨0x9115384f, 0xc8cc103914103001e24a084c100007, 25, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩,
    ⟨0x915738b7, 0xc8cc103914903001e3018844040007, 8, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩, ⟨0x91c4b226, 0xc8cc103914103001e4190480c20007, 19, 15, 0xdecbcd897896784⟩,
    ⟨0x92bfe753, 0xc8cc103914903001e4058840140007, 11, 37, 0xedecdebcdeabcd9abcde89abcd54534562340⟩, ⟨0x955feb6a, 0xc8cc103914103001e3110446080007, 2, 33, 0xdecdbcdeabcd9abcde87856789abcd451⟩], by decide +kernel⟩

private def orbit16_5 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0x9628bc00, 0xc8cc103914103001e4111848140007, 19, 35, 0xeca89789abcd6789abcde56456789abcd12⟩, ⟨0x96f1116a, 0xc8cc103914103001e2110446480007, 4, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩,
    ⟨0x97a7f4b5, 0xc8cc103914103001e30180441c0007, 4, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩, ⟨0x981c7820, 0xc8cc103914103001e4118488c00007, 12, 69, 0xdecabcd8789abc67895456789abc3456789abc23456789abc1234567890123456789a⟩,
    ⟨0x99c44d1d, 0xc8cc103914903001e4810a01240007, 12, 47, 0xdecdbcdeabc9abc89a78965678945673456234512340123⟩, ⟨0x9b08fdf1, 0xc8cc10392893088c003c4821100003, 1, 34, 0xedecdeabcde897678956789a4567345678⟩,
    ⟨0x9b44f1ec, 0xc8cc103914103001e482248c100007, 19, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩, ⟨0x9cebd3ac, 0xc8cc103914103001d044c901080007, 7, 65, 0xdecdbcdeabcd9abcde89abcd78967856789456789345678923456789123401234⟩,
    ⟨0x9d289c0e, 0xc8cc103914103001e3108444180007, 5, 33, 0xdecdbcdeabcd9abcde87856789abcd451⟩, ⟨0x9d41ae6e, 0xc8cc103914103001e30084441c0007, 15, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0x9d64b1e3, 0xc8cc103914103001e4490280c20007, 17, 15, 0xdecbcd897896784⟩, ⟨0x9dd91158, 0xc8cc103914903001e3018084420007, 29, 54, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc12⟩,
    ⟨0x9ef94d07, 0xc8cc103914903001e4112488400007, 17, 94, 0xdecdbcdabcd9ab89abc789abcde67856789ab456789abcd3456789abc23456789ab123456789abcde0123456789abc⟩, ⟨0xa1d31051, 0xc8cc10392893088c003cc001900003, 1, 49, 0xeabcde9ab89abcde789ab67856789abc456789ab3456789a1⟩,
    ⟨0xa21dd213, 0xc8cc103914103001e186008c140007, 22, 35, 0xeca89789abcd6789abcde56456789abcd21⟩, ⟨0xa319f906, 0xc8cc10392893088c003e3084000003, 20, 43, 0xebc9ab89789abc6789abc56789abcde453456789abc⟩,
    ⟨0xa32a74fe, 0xc8cc103914103001e4910841240007, 21, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩, ⟨0xa3c66a04, 0xc8cc103914903001e0918801240007, 23, 45, 0xdecbcdabc9ab89a789656789456734562345612340123⟩,
    ⟨0xa44ab39f, 0xc8cc103914103001d304c0401c0007, 12, 82, 0xea89789abcde6789abcde56456789abcde345678923456789abcde123456789abcd0123456789abcde⟩, ⟨0xa467b9f4, 0xc8cc103914103001e0918a01240007, 25, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩,
    ⟨0xa75ca61e, 0xc8cc10392893088c003c8440c00003, 1, 41, 0xedecdebcdeabc9abc89a786785678945678934567⟩, ⟨0xa7efbc3b, 0xc8cc103914103001e40a1848140007, 6, 68, 0xedecbcd989786789abc453456789abc23456789abcde123456789ab0123456789abc⟩,
    ⟨0xa8250b54, 0xc8cc103914103001e3118444080007, 28, 32, 0xdecdbcdeabcd9abcde87856789abcd45⟩, ⟨0xa83e1db4, 0xc8cc103914103001e30184440c0007, 25, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0xa85e4ad5, 0xc8cc103914103001e4822488500007, 5, 68, 0xdecdbcd989abc789ab678453456789abcde23456789ab123456789a0123456789abc⟩, ⟨0xa955b87a, 0xc8cc10392893088c003cc101800003, 1, 45, 0xcabc9a89ab789abcde6756789ab456789ab3456789abc⟩,
    ⟨0xa99cafd6, 0xc8cc10392893088c003d1022020003, 1, 35, 0xdab8976789abcde56789abc43456789abcd⟩, ⟨0xa9a07a3c, 0xc8cc103914103001e186018c040007, 26, 35, 0xeca89789abcd6789abcde56456789abcd21⟩,
    ⟨0xa9b63154, 0xc8cc103914103001e2118444480007, 3, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩, ⟨0xaa075ef9, 0xc8cc103916103001e4810a01240007, 4, 47, 0xdecdbcdeabc9abc89a78965678945673456234512340123⟩,
    ⟨0xaa8e4955, 0xc8cc103914103001e30480401c0007, 7, 75, 0xdecdbcdabc9ab89a789656789a4567893456789abcde23456789abc1234560123456789abcd⟩, ⟨0xaaaf49ff, 0xc8cc10392893088c003e4020180003, 1, 58, 0xdecbcdeabcd9abcde89abcd789abcde6789abcd56745673456789abcde⟩], by decide +kernel⟩

private def orbit16_6 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0xab88521e, 0xc8cc103914103001d844c901080007, 6, 53, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc2⟩, ⟨0xae12b150, 0xc8cc103914103001e3048444180007, 6, 50, 0xcbc989abcd789abcde6789a456345678923451234567801234⟩,
    ⟨0xaedacaf5, 0xc8cc10392893088c003c2640400003, 20, 28, 0xdecdbcde9789a678545678345678⟩, ⟨0xaf3c5ee3, 0xc8cc103916103001e4112488400007, 2, 52, 0xedecdebcdeabc9abc89a78678956789456734562345612340123⟩,
    ⟨0xaf627401, 0xc8cc103914903001e1018844240007, 11, 50, 0xeabc989abc789abc456789abcd3456789a23456789abcde012⟩, ⟨0xafcabf67, 0xc8cc10392893088c003e2420080003, 20, 30, 0xdcdebc9a89a789abcde6789a567345⟩,
    ⟨0xaffbdd2a, 0xc8cc10392893088c003e4088100003, 1, 41, 0xec9789abcde6785678456789abcde3456789abcde⟩, ⟨0xb0896a5a, 0xc8cc103914903001e186008c400007, 8, 42, 0xedecbca9a89a789a6789a5423456789abcde123401⟩,
    ⟨0xb1afbfd6, 0xc8cc103914103001d044c101980007, 17, 35, 0xdecdbcdeabcd9abcde87856789abcd45212⟩, ⟨0xb1d4bbf3, 0xc8cc103914103001e4911808240007, 6, 75, 0xedcdebcde989abcde789a6789abcde4563456789abc23456789a123456789abc0123456789a⟩,
    ⟨0xb4097be0, 0xc8cc103916103001e0918801240007, 4, 45, 0xdecbcdabc9ab89a789656789456734562345612340123⟩, ⟨0xb551cf36, 0xc8cc103914103001e0858a01240007, 13, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩,
    ⟨0xb7c46f7f, 0xc8cc103916103001d20448401c0007, 3, 104, 0xedcdebcdeabcd9abcde89abcde786789abcde56789abcd456789abcde3456789abcde2345678123456789abcd0123456789abcde⟩, ⟨0xb815a167, 0xc8cc10392893088c003d0022060003, 1, 38, 0xdcdebcdabcde9abc89789a6789456789abcd31⟩,
    ⟨0xb821208e, 0xc8cc103914103001e30480411c0007, 6, 37, 0xecabc989abc789abc6789abc56789456789a1⟩, ⟨0xb8614149, 0xc8cc103914103001e0198480c20007, 23, 16, 0xdecbcd8978967842⟩,
    ⟨0xb90f2096, 0xc8cc103914103001e3058444080007, 24, 32, 0xdecdbcdeabcd9abcde87856789abcd45⟩, ⟨0xb921be5a, 0xc8cc103914903001e3008444180007, 6, 70, 0xedecdebcdabcde9abc89a7678956789abcd45678345678923456789a12345012345678⟩,
    ⟨0xbafe42e7, 0xc8cc103914103001e24a080c100007, 14, 59, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde⟩, ⟨0xbb2fbdfe, 0xc8d2603893103001e4090280420007, 18, 42, 0xedcdbabc89abcde789abc6789abcde543423456780⟩,
    ⟨0xbd9ef2c5, 0xc8cc103914103001e3110444480007, 25, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩, ⟨0xbdfde1ff, 0xc8cc103914903001e186008c100007, 30, 53, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc2⟩,
    ⟨0xc060dc40, 0xc8cc103914903001e0818a01240007, 19, 44, 0xdecbcdabc9ab89a78965678945673456234512340123⟩, ⟨0xc081bd7d, 0xc8cc103914903001e4110848140007, 31, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0xc1014f55, 0xc8cc103914903001e4111808240007, 12, 94, 0xdecbcdabcd9ab89abc789abcde67856789ab456789abcd3456789abc23456789abc123456789abcde0123456789abc⟩, ⟨0xc1a29f45, 0xc8cc103914103001e4111a08240007, 17, 35, 0xdecabcd8789678545673456234512340123⟩,
    ⟨0xc1bd04fe, 0xc8cc103914903001e0058844140007, 32, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩, ⟨0xc35b2049, 0xc8cc103914103001cc802381020007, 14, 38, 0xecabc989abc789abc6789abc56789456789a12⟩,
    ⟨0xc388a4a0, 0xc8cc103914103001e0198088c20007, 3, 35, 0xeca89789abcd6789abcde56456789abcd12⟩, ⟨0xc4014106, 0xc8cc103914103001e0498280c20007, 12, 16, 0xdecbcd8978967842⟩,
    ⟨0xc41e2da0, 0xc8cc103914903001e3018444080007, 24, 58, 0xecdabc9abcde89abcd789abc6789abc56789abcde4345623456789abc0⟩, ⟨0xc462bc4f, 0xc8cc103914103001e44a180c100007, 17, 73, 0xdecdabcde89789abc678956456789abc3456789abc23456789abc1234567890123456789a⟩], by decide +kernel⟩

private def orbit16_7 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0xc55c89ae, 0xc8cc10392893088c003d00200e0003, 1, 38, 0xdecbcda989abcde7896789abcd56789abcd341⟩, ⟨0xc5808a28, 0xc8cc103914903001e186018c000007, 18, 53, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc2⟩,
    ⟨0xc5d9ff75, 0xc8cc103914103001e2190444480007, 9, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩, ⟨0xc65dae26, 0xc8cc103914103001e20a184c100007, 4, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩,
    ⟨0xc6ab3fd6, 0xc8cc103914103001e4118809240007, 21, 36, 0xeca89789abcd6789abcde56456789abcd212⟩, ⟨0xc6ac9f41, 0xc8cc10392893088c003e4808100003, 1, 43, 0xecbc9abc8789abc6789ab56789abcd45673456789ab⟩,
    ⟨0xc8371dab, 0xc8cc103914103001d244c801080007, 7, 100, 0xdecdbcdabcde9abc89abcde789abcde6756789abcd456789abcde3456789abcde2345678123456789abcd0123456789abcde⟩, ⟨0xc9c70421, 0xc8cc103914103001e0918841240007, 9, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩,
    ⟨0xca053fb5, 0xc8cc10392893088c003e0024180003, 1, 40, 0xcdebcdabcde9abcd8789ab678456789abcde3451⟩, ⟨0xca0be8b9, 0xc8cc10392893088c003d3002020003, 1, 43, 0xecdebcabc9abc89ab789abc67895456789ab3456789⟩,
    ⟨0xca4f8ee9, 0xc8cc103914103001e182048c100007, 7, 74, 0xdecdabcde89789abc6789567456789abc3456789abc23456789abc1234567890123456789a⟩, ⟨0xcadac151, 0xc8cc10392893088c003d8020060003, 1, 50, 0xdecbcdeabc9abcde89abc789abcde6789abc5453456789abcd⟩,
    ⟨0xcb136a6a, 0xc8cc103914103001e3110444180007, 19, 33, 0xdecdbcdeabcd9abcde87856789abcd451⟩, ⟨0xcc51f23a, 0xc8cc103916103001d204c8010c0007, 3, 82, 0xedcdebcdeabc9abc89a7678956789a4567893456789abcde23456789abcd12345670123456789abcde⟩,
    ⟨0xcca4906a, 0xc8cc103914103001e2110444580007, 23, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩, ⟨0xcd137f96, 0xc8cc103914103001e4910801240007, 7, 48, 0xdecdbcdeabc9abc89a789656789456734562345612340123⟩,
    ⟨0xce361e6f, 0xc8cc103916103001e244c801100007, 6, 55, 0xecdabc9abcde89abcd789abc56789abcd456789ab3456789a234560⟩, ⟨0xce40f3db, 0xc8cc103916103001e186008c100007, 2, 82, 0xedcdebcdabc9ab89a7896789a56789abc456789abc3456789abc23456789ab1234567890123456789a⟩,
    ⟨0xcf51d2e0, 0xc8cc10392893088c003e008c100003, 1, 38, 0xecdb9789abcd656456789abcde3456789abcd1⟩, ⟨0xd0a3ee1c, 0xc8cc103916103001e0818a01240007, 2, 44, 0xdecbcdabc9ab89a78965678945673456234512340123⟩,
    ⟨0xd1191411, 0xc8cc103916103001e2048841140007, 33, 3, 0xec6⟩, ⟨0xd1446131, 0xc8cc103916103001e4111808240007, 15, 36, 0xdecabcd87896785456734562345612340123⟩,
    ⟨0xd1b44b2c, 0xc8cc10392893088c003c04201c0003, 1, 31, 0xdcdebc9a89a789abcde6789a5673451⟩, ⟨0xd3eff81b, 0xc8cc103914903001cc0430401c0007, 6, 100, 0xedcdebcdeabcd9abcde89abcde786789abcde56789abc456789abcd3456789abcd234567123456789abcde0123456789abcd⟩,
    ⟨0xd4bd8d57, 0xc8cc103914103001e21a084c100007, 9, 60, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2⟩, ⟨0xd4d69fb7, 0xc8cc103914103001e20a084c140007, 26, 35, 0xdecdbcdeabc9abc89a789656789a4567812⟩,
    ⟨0xd78ec0f8, 0xc8cc103914103001e4112088420007, 10, 35, 0xeca89789abcd6789abcde56456789abcd12⟩, ⟨0xda990a72, 0xc8cc103914103001e2198080c20007, 9, 16, 0xdecbcd8978967842⟩,
    ⟨0xdaec003d, 0xc8cc103914103001e31180440c0007, 3, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩, ⟨0xdbafc1b5, 0xc8cc103914903001e20488401c0007, 26, 101, 0xedcdebcdeabcd9abcde89abcde786789abcde56789abcd456789abcde3456789abcde234567123456789abc0123456789abcd⟩,
    ⟨0xdcb0ba72, 0xc8cc10392893088c003d04200c0003, 1, 29, 0xdecdbcdeabcde9abcde89abcde654⟩, ⟨0xdd0000f3, 0xc8cc10392893088c003e2004480003, 1, 35, 0xedecabc9a8978956789abcde456789a3451⟩], by decide +kernel⟩

private def orbit16_8 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0xddd5087e, 0xc8cc10392893088c003e00201a0003, 1, 38, 0xdecbc89abcde789a6789abc56789abcde34561⟩, ⟨0xdde85199, 0xc8cc10392893088c003cc801100003, 1, 56, 0xecdbcabc9abcde89abcde789abc6789abcd5678456789ab3456789ab⟩,
    ⟨0xdedce9b7, 0xc8cc103914103001e486208c100007, 23, 59, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde⟩, ⟨0xe02316dc, 0xc8cc103914103001e0098288c20007, 6, 35, 0xeca89789abcd6789abcde56456789abcd12⟩,
    ⟨0xe06bb6fb, 0xc8cc103914903001e4190080c20007, 19, 99, 0xedcdebcdeabc9abcd89abc7896789abcde56789ab456789abcd3456789abc23456789abc123456789abcde0123456789abc⟩, ⟨0xe10d06eb, 0xc8cc103914103001e4190280c20007, 2, 15, 0xdecbcd897896784⟩,
    ⟨0xe22ef215, 0xc8cc10392893088c003d8420040003, 20, 37, 0xdecbcda989abcde7896789abcd56789abcd34⟩, ⟨0xe43309f7, 0xc8cc103916103001cc0430401c0007, 22, 65, 0xdecdbcde9897896789434567823456789abcd123456789abcde0123456789abcd⟩,
    ⟨0xe47db1fe, 0xc8cc103914103001d244c101880007, 6, 47, 0xdcb89789abcd67456345678923456789a12345012345678⟩, ⟨0xe4af0c6a, 0xc8cc10392893088c003c24004c0003, 1, 40, 0xedebcdeabc989abcd6789abcde56789a45673451⟩,
    ⟨0xe5302e39, 0xc8cc10392893088c003cc001840003, 1, 43, 0xeabcde989abcd789a656789abc456789abc34567891⟩, ⟨0xe56af9c2, 0xc8cc10392893088c003cc901000003, 20, 42, 0xcbcde9abcde89a789abc6789ab567894563456789a⟩,
    ⟨0xe6395672, 0xc8cc103914103001e4911848040007, 24, 15, 0xdecbcd897896784⟩, ⟨0xe701e972, 0xc8cc103914103001e4111848240007, 2, 35, 0xeca89789abcd6789abcde56456789abcd12⟩,
    ⟨0xe98e87e0, 0xc8cc103914903001e2048844140007, 34, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩, ⟨0xe9adf1d2, 0xc8cc103914103001e4810a01240007, 7, 34, 0xdecdbcdeabc9abc89a789656789a456782⟩,
    ⟨0xeb33c7c3, 0xc8cc103914103001e41a1848040007, 24, 34, 0xeca89789abcd6789abcde56456789abcd2⟩, ⟨0xeba2565d, 0xc8cc103914103001e4922488400007, 6, 59, 0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde⟩,
    ⟨0xebb91d58, 0xc8cc103914103001e3108384020007, 6, 33, 0xdecdbcdeabcd9abcde87856789abcd452⟩, ⟨0xebd6157f, 0xc8cc103914103001e30580440c0007, 26, 34, 0xdecdbcdeabcd9abcde87856789abcd4521⟩,
    ⟨0xebf2d391, 0xc8cc103916103001e20488401c0007, 3, 101, 0xedcdebcdeabcd9abcde89abcde786789abcde56789abcd456789abcde3456789abcde234567123456789abc0123456789abcd⟩, ⟨0xedc5011e, 0xc8cc103914103001d044c901180007, 12, 34, 0xdecdbcdeabcd9abcde87856789abcd4512⟩,
    ⟨0xee4fca46, 0xc8cc10392893088c003d2202400003, 1, 39, 0xedcdeabc9abcde789abcde56789456789ab3456⟩, ⟨0xeee2f1bc, 0xc8cc103914103001e4112488400007, 7, 94, 0xdecdbcdabcd9ab89abc789abcde67856789ab456789abcd3456789abc23456789ab123456789abcde0123456789abc⟩,
    ⟨0xef1c6636, 0xc8cc103914903001cc8420401c0007, 24, 18, 0xa987653456789a2301⟩, ⟨0xf0aec8d7, 0xc8cc103916103001e4190080c20007, 2, 81, 0xdecdbcdeabc9abc89a789a656789abc456789abc3456789abc23456789abc1234567890123456789a⟩,
    ⟨0xf0b6afa3, 0xc8cc103914903001e20a084c100007, 35, 52, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc⟩, ⟨0xf2790758, 0xc8cc10392893088c003c2240410003, 1, 38, 0xdcdbcdab9abc89789abc6789abcde456783456⟩,
    ⟨0xf3b00eb9, 0xc8cc103914103001e0918801240007, 10, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩, ⟨0xf5293942, 0xc8cc10392893088c003e0420180003, 1, 8, 0xeca85645⟩,
    ⟨0xf565e9d4, 0xc8cc103914903001e4111848040007, 19, 97, 0xdecdbcdeabc9abcd89abc789abcde67856789ab456789abcd3456789abc23456789abc123456789abcde0123456789abc⟩, ⟨0xf6e52289, 0xc8cc103914903001e30180440c0007, 26, 70, 0xedecdebcdabcde9abc89abcd7867895678945673456723456789a12345678012345678⟩], by decide +kernel⟩

private def orbit16_9 : Orbit 16 orbitTargets16 :=
  ⟨#[⟨0xf7337cae, 0xc8cc103914103001e2098280c20007, 21, 16, 0xdecbcd8978967842⟩, ⟨0xfafe4df2, 0xc8cc103914103001e4918801240007, 4, 33, 0xdecdbcdeabc9abc89a789656789a45678⟩,
    ⟨0xfb0fda55, 0xc8cc103914103001e4118849040007, 9, 36, 0xeca89789abcd6789abcde56456789abcd212⟩, ⟨0xfca3329a, 0xc8cc103914103001e3048384020007, 22, 36, 0xecabc989abc789abc6789abc56789456789a⟩,
    ⟨0xfd001f35, 0xc8cc10392893088c003c1800320003, 1, 38, 0xedecbcdeabc9a89abc6789abcd567894567831⟩, ⟨0xfd062937, 0xc8cc103914903001e4090280c20007, 21, 82, 0xdeab89789abc6789abcde567456789abcd3456789abc23456789abc123456789abcde0123456789abc⟩,
    ⟨0xfe62f8b4, 0xc8cc103914103001e24a080c500007, 28, 35, 0xdecdbcdeabc9abc89a789656789a4567821⟩, ⟨0xfeb104df, 0xc8cc103914103001e30088441c0007, 21, 55, 0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212⟩,
    ⟨0xff5f7812, 0xc8cc103916103001cc8420401c0007, 28, 79, 0xdecdbcdeabc9abc89a789656789a4567893456789abcd234567123456789abcde0123456789abcd⟩], by decide +kernel⟩

private def orbit16 : List (Nat × Orbit 16 orbitTargets16) :=
    [(0xf9c184, orbit16_0), (0x1a00df06, orbit16_1), (0x4521602d, orbit16_2), (0x5e582c97, orbit16_3),
    (0x7a65ea34, orbit16_4), (0x9628bc00, orbit16_5), (0xab88521e, orbit16_6), (0xc55c89ae, orbit16_7),
    (0xddd5087e, orbit16_8), (0xf7337cae, orbit16_9)]

private def pickMove (g : List Nat) : Move :=
  let k := keyRows g
  match g.length with
  | 4 => lookupOrbit k orbit4
  | 7 => lookupOrbit k orbit7
  | 8 => lookupOrbit k orbit8
  | 12 => lookupOrbit k orbit12
  | 13 => lookupOrbit k orbit13
  | 16 => lookupOrbit k orbit16
  | _ => trivialMove

private def norm2 (g : List Nat) := if 33<edges_ g then g else
  let move := pickMove g
  if g=move.source then move.target else g
private theorem norm2_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) :
    ∃ t, t.Perm l ∧ encode G t=norm2 (encode G l) := by
  unfold norm2
  split
  · exact ⟨l,List.Perm.refl _,rfl⟩
  dsimp only
  split
  next e =>
    let m := pickMove (encode G l)
    obtain ⟨t,perm,eq⟩ := relabel_real G m.swaps l
    refine ⟨t,perm,eq.trans ?_⟩
    change relabel m.swaps (encode G l) = m.target
    have root : encode G l = m.source := e
    exact (congrArg (relabel m.swaps) root).trans m.verify
  next => exact ⟨l,List.Perm.refl _,rfl⟩




private theorem norm2_edges (g : List Nat) : edges_ (norm2 g) = edges_ g := by
  unfold norm2
  split
  · rfl
  dsimp only
  split
  next same => exact (pickMove g).sameEdges.symm.trans (congrArg edges_ same.symm)
  next => rfl

-- A root of degree d uses d edges itself and at least d-1 additional edges per neighbor.
private def rootCost (d : Nat) := d * (d - 1) + d

private def boundedGrow (k d bound : Nat) (base : List Nat) :=
  let sets := inds base
  cutGrow d bound base (tagged k d base) (universal sets) (cells k sets [] k 1)

private def levelsBelow : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, _, _, _ => []
  | k + 1, n, cap, bound => if n = 0 then [[]] else
    ((List.range (min cap (min k (n - 1)) + 1)).flatMap fun d =>
      if rootCost d ≤ bound then
        (levelsBelow k (n - 1 - d) (k - 1) (bound - rootCost d)).flatMap fun base =>
          (boundedGrow (k + 1) d bound base).map norm2
      else []).eraseDups

private theorem levelsBelow_complete {k n cap bound : Nat} {g : List Nat}
    (hg : g ∈ levels norm2 k n cap) (he : edges_ g ≤ bound) : g ∈ levelsBelow k n cap bound := by
  induction k generalizing n cap bound g with
  | zero => simp [levels] at hg
  | succ k ih =>
    by_cases hn : n = 0
    · simpa [levels, levelsBelow, hn] using hg
    simp only [levels, hn, if_false, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at hg
    simp only [levelsBelow, hn, if_false, List.mem_eraseDups, List.mem_flatMap]
    obtain ⟨d, hd, base, hb, rows, hr, rfl⟩ := hg
    rw [norm2_edges] at he
    have hparent := parent_low hr he
    have hcost : rootCost d ≤ bound := by unfold rootCost; omega
    have hbase : edges_ base ≤ bound - rootCost d := by unfold rootCost; omega
    have hrows : rows ∈ boundedGrow (k + 1) d bound base := cut_contains (tag_floor _ _ _) hr he
    refine ⟨d, hd, ?_⟩
    simp only [if_pos hcost, List.mem_flatMap, List.mem_map]
    exact ⟨base, ih hb hbase, rows, hrows, rfl⟩


private def atlas : List (List Nat) := [[3,2,30,15,560,388,274,146,3,2,6,3,2,2,1,0],
  [3,12,2113,15,560,388,274,146,3,2,6,3,2,2,1,0],
  [7,56,258,801,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,290,801,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,386,769,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,386,785,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,386,801,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,1058,2241,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,1090,2177,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,1090,2193,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,1090,2241,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,1538,2241,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,1602,1153,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,1602,2177,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,3074,2241,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,56,3138,2177,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,516,284,801,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,516,284,804,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,528,1602,1169,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,528,1608,1169,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,536,1602,1153,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,536,1608,1153,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,560,290,801,7,24,130,145,3,2,6,3,2,2,1,0],
  [7,24,3074,2145,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,40,3138,2081,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,56,3074,2081,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,56,3074,2113,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,56,3138,2049,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,132,3092,2178,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,388,3076,2054,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,388,3092,2050,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,584,3136,2144,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,2056,3138,2113,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,2072,3074,2113,7,24,146,145,3,2,6,3,2,2,1,0],
  [7,536,578,1153,7,24,194,145,3,2,6,3,2,2,1,0],
  [7,4228,2308,2308,7,24,194,145,3,2,6,3,2,2,1,0],
  [15,4144,3076,2194,1170,3,2,6,3,2,6,3,2,2,1,0],
  [15,2192,2084,2180,1153,3,2,70,3,2,6,3,2,2,1,0],
  [15,2192,2084,2180,1161,3,2,70,3,2,6,3,2,2,1,0],
  [15,2192,2084,2180,1169,3,2,70,3,2,6,3,2,2,1,0],
  [15,2192,2340,2180,1153,3,2,70,3,2,6,3,2,2,1,0],
  [15,2192,3108,2180,1153,3,2,70,3,2,6,3,2,2,1,0],
  [15,2192,2084,2082,1092,3,34,68,3,2,6,3,2,2,1,0],
  [15,2192,2084,2082,1094,3,34,68,3,2,6,3,2,2,1,0]]

structure TrioAtom where
  mask : Nat
  cost : Nat
  miss4 : Nat
  miss3 : Nat
  later : Nat
deriving Inhabited
structure TriFeature where
  subset : Nat
  blocked : Nat
deriving Inhabited

def tableBits {α : Type*} (xs : List α) (pred : α → Bool) := bits (xs.map pred)
def missWord (sets : List Nat) (x : Nat) := tableBits sets (fun s=>x &&& s == 0)
def allowedPair (a b : TrioAtom) := decide (a.mask≤b.mask) && (a.miss4 &&& b.miss4 == 0)
def fitMask (xs : List TrioAtom) (k : Nat) := tableBits xs (fun a=>decide (a.cost≤k))

-- Construct the pruning masks from independent sets so the certificate stores only the chosen witnesses.
private def trioBaseAtoms (base quads triangles : List Nat) : List TrioAtom :=
  (usable 6 3 base).map fun m =>
    TrioAtom.mk m (countBits base.length m) (missWord quads m) (missWord triangles m) 0

private def makeTrioAtoms (base quads triangles : List Nat) : List TrioAtom :=
  let atoms := trioBaseAtoms base quads triangles
  atoms.map fun a => { a with later := tableBits atoms (allowedPair a) }

private def makeTriFeatures (atoms : List TrioAtom) (triangles : List Nat) : Array TriFeature :=
  (triangles.map fun s => TriFeature.mk s (tableBits atoms fun a => a.mask &&& s == 0)).toArray

private def makeTrioCosts (atoms : List TrioAtom) (budget : Nat) : Array Nat :=
  ((List.range (budget + 1)).map (fitMask atoms)).toArray

private def independentMasks (base : List Nat) (size : Nat) (masks : List Nat) : Bool :=
  let sets := inds base
  masks.all fun m => sets.contains (m, size)

def removeHits (fs : Array TriFeature) : Nat → Nat → Nat → Nat
  | 0,_,pool => pool
  | t+1,sel,pool => if sel=0 || pool=0 then pool else
    let i := sel.log2
    let bad := (fs[i]?.getD default).blocked
    removeHits fs t (sel % (2^i)) (pool ^^^ (pool &&& bad))

def eachBit (fn : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => true
  | s+1,pool => if pool=0 then true else
    let i := pool.log2
    fn i && eachBit fn s (pool % (2^i))

def trioTest (as_ : List TrioAtom) (fs : Array TriFeature) (costs : Array Nat) (budget : Nat)
    (done_ : Nat → Nat → Nat → Bool) :=
  as_.all fun x => as_.all fun y =>
    if allowedPair x y && (x.cost+y.cost≤budget) then
      let pool := x.later &&& y.later &&& costs[budget-x.cost-y.cost]?.getD 0
      let live := removeHits fs fs.size (x.miss3 &&& y.miss3) pool
      eachBit (fun k=> done_ x.mask y.mask (as_[k]?.getD default).mask) as_.length live
    else true

theorem testbit_of_get {α : Type*} (xs : List α) (fn : α→Bool) (i : Nat) {a : α}
    (h : xs[i]?=some a) : (tableBits xs fn).testBit i=fn a := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst a; cases e : fn x <;> simp [tableBits,bits,e,Nat.testBit]
    | succ i =>
      have he := ih i (by simpa using h)
      change (2*bits (xs.map fn)+(fn x).toNat).testBit (i+1)=fn a
      rw [Nat.testBit_add_one]
      cases hh : fn x <;> simpa [hh,half_step,tableBits] using he

theorem visit_hits (fn : Nat → Bool) (n pool i : Nat) (hi : pool.testBit i=true)
    (sz : pool<2^n) (h : eachBit fn n pool=true) : fn i=true := by
  induction n generalizing pool with
  | zero =>
    have e : pool=0 := by simpa using sz
    simp [e] at hi
  | succ n ih =>
    have nz : pool≠0 := by intro e; simp [e] at hi
    simp only [eachBit,nz,if_false,Bool.and_eq_true_iff] at h
    by_cases e : i=pool.log2
    · simpa [e] using h.1
    have upper : i≤pool.log2 := by
      by_contra! hn
      have lt : pool<2^i := (Nat.lt_log2_self (n:=pool)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow lt] at hi
    have logle : pool.log2≤n := by
      by_contra! hn
      have lp := Nat.log2_self_le nz
      have mono := Nat.pow_le_pow_right (n:=2) (by decide) (show n+1≤pool.log2 by omega)
      omega
    apply ih (pool % 2^pool.log2)
    · simp [Nat.testBit_mod_two_pow,show i<pool.log2 by omega,hi]
    · exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) logle)
    · exact h.2

theorem remove_keeps (fs : Array TriFeature) (fuel sel pool j : Nat)
    (bit : pool.testBit j=true)
    (safe : ∀ i,sel.testBit i=true → ((fs[i]?.getD default).blocked).testBit j=false) :
    (removeHits fs fuel sel pool).testBit j=true := by
  induction fuel generalizing sel pool with
  | zero => exact bit
  | succ fuel ih =>
    simp only [removeHits]
    split
    · exact bit
    next h =>
      have nz : sel≠0 := by intro e; simp [e] at h
      have v := safe sel.log2 (Nat.testBit_log2 nz)
      apply ih
      · simp [Nat.testBit_xor,Nat.testBit_and,bit,v]
      · intro i hi
        apply safe i
        simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true_iff] at hi
        exact hi.2

def trioValidated (b : List Nat) (as_ : List TrioAtom) (quads : List Nat) (fs : Array TriFeature)
    (costs : Array Nat) (budget : Nat) :=
  (quads.all (fun s=>decide ((s,4)∈inds b))) &&
  (fs.toList.all (fun f=> decide ((f.subset,3)∈inds b) && (f.blocked == tableBits as_ (fun z=>z.mask &&& f.subset == 0)))) &&
  (as_.all (fun a=>a.cost == countBits b.length a.mask && a.miss4 == missWord quads a.mask &&
    a.miss3 == missWord (fs.toList.map TriFeature.subset) a.mask && a.later == tableBits as_ (allowedPair a))) &&
  ((List.range (budget+1)).all (fun k=>decide (costs[k]?=some (fitMask as_ k)))) &&
  ((usable 6 3 b).all (fun x=>decide (x∈as_.map TrioAtom.mask)))

private theorem madeTrioValidated (b quads triangles : List Nat) (budget : Nat)
    (hq : independentMasks b 4 quads = true) (ht : independentMasks b 3 triangles = true) :
    let atoms := makeTrioAtoms b quads triangles
    trioValidated b atoms quads (makeTriFeatures atoms triangles) (makeTrioCosts atoms budget) budget = true := by
  have triMem (m) (hm : m ∈ triangles) : (m, 3) ∈ inds b :=
    List.contains_iff_mem.mp (List.all_eq_true.mp ht m hm)
  have quadMem (m) (hm : m ∈ quads) : (m, 4) ∈ inds b :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hq m hm)
  simp only [trioValidated, Bool.and_eq_true]
  refine ⟨⟨⟨⟨List.all_eq_true.mpr (fun m hm => decide_eq_true (quadMem m hm)), ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro f hf
    simp only [makeTriFeatures, List.toList_toArray] at hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (triMem m hm), beq_self_eq_true _⟩
  · apply List.all_eq_true.mpr
    intro a ha
    simp only [makeTrioAtoms, List.mem_map] at ha
    obtain ⟨baseAtom, hb, rfl⟩ := ha
    have fields := List.mem_map.mp hb
    obtain ⟨m, _, rfl⟩ := fields
    simp [makeTriFeatures, makeTrioAtoms, tableBits, allowedPair, List.map_map, Function.comp_def]
    rfl
  · apply List.all_eq_true.mpr
    intro k hk
    have bound := List.mem_range.mp hk
    simp [makeTrioCosts, List.getElem?_map, List.getElem?_range bound]
  · apply List.all_eq_true.mpr
    intro m hm
    simp only [makeTrioAtoms, trioBaseAtoms, List.map_map, Function.comp_def, List.map_id_fun', id_eq]
    exact decide_eq_true hm

theorem pair_lim (I : List (Nat × Nat)) (Q cs : List Nat)
    (qok : ∀ s∈Q,(s,4)∈I) (ok : okContacts 6 I cs=true) :
    cs.Pairwise (fun x y=>missWord Q x &&& missWord Q y = 0) := by
  rw [List.pairwise_iff_forall_sublist]
  intro x y sub
  apply (and_mask Q _ _).mpr
  intro m hm hx
  by_contra! hy
  have yhit : (y &&& m == 0)=true := by simpa using hy
  have a := of_decide_eq_true (List.all_eq_true.mp ok (m,4) (qok m hm))
  have b := (sub.filter (p:=fun z=> z &&& m == 0)).length_le
  simp [hx,yhit] at b
  change 4+(cs.filter (fun z=> z &&& m == 0)).length < 6 at a
  omega

theorem trioTest_sound (b : List Nat) (as_ : List TrioAtom) (Q : List Nat) (fs : Array TriFeature)
    (costs : Array Nat) (budget : Nat) (done_ : Nat→Nat→Nat→Bool)
    (verified : trioValidated b as_ Q fs costs budget=true)
    (passed : trioTest as_ fs costs budget done_=true)
    (x y z : Nat) (inc : ∀ t∈[x,y,z],t∈usable 6 3 b)
    (ord : [x,y,z].Pairwise (·≤·)) (ok : okContacts 6 (inds b) [x,y,z]=true)
    (small : countBits b.length x+countBits b.length y+countBits b.length z≤budget) : done_ x y z=true := by
  obtain ⟨vleft,cover⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨vhead,costOK⟩ := Bool.and_eq_true_iff.mp vleft
  obtain ⟨vf,atomsOK⟩ := Bool.and_eq_true_iff.mp vhead
  obtain ⟨quadsOK,triOK⟩ := Bool.and_eq_true_iff.mp vf
  have get_ (t) (ht : t∈[x,y,z]) : ∃ a∈as_,a.mask=t := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp cover t (inc t ht)))
  obtain ⟨a,ha,rfl⟩ := get_ x (by simp)
  obtain ⟨c,hc,rfl⟩ := get_ y (by simp)
  obtain ⟨e,he,rfl⟩ := get_ z (by simp)
  obtain ⟨j,hj⟩ : ∃ j,as_[j]?=some e := List.mem_iff_getElem?.mp he
  have rec_ (w) (hw : w∈as_) := List.all_eq_true.mp atomsOK w hw
  have A := rec_ a ha
  have C := rec_ c hc
  have E := rec_ e he
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at A C E
  have pairs := pair_lim (inds b) Q [a.mask,c.mask,e.mask] (fun s hs=>of_decide_eq_true (List.all_eq_true.mp quadsOK s hs)) ok
  simp [List.pairwise_cons] at pairs ord
  have ac : allowedPair a c=true := by simp [allowedPair,ord,pairs,A.1.1.2,C.1.1.2]
  have ae : allowedPair a e=true := by simp [allowedPair,ord,pairs,A.1.1.2,E.1.1.2]
  have ce : allowedPair c e=true := by simp [allowedPair,ord,pairs,C.1.1.2,E.1.1.2]
  have enough : a.cost+c.cost+e.cost≤budget := by simpa [A.1.1.1,C.1.1.1,E.1.1.1] using small
  have hk : budget-a.cost-c.cost ∈ List.range (budget+1) := List.mem_range.mpr (by omega)
  have costeq := of_decide_eq_true (List.all_eq_true.mp costOK _ hk)
  have inner := List.all_eq_true.mp (List.all_eq_true.mp passed a ha) c hc
  simp only [ac,Bool.true_and,show a.cost+c.cost≤budget by omega,decide_true,if_true,costeq,Option.getD_some] at inner
  have inpool : (a.later &&& c.later &&& fitMask as_ (budget-a.cost-c.cost)).testBit j=true := by
    rw [A.2,C.2]
    simp only [Nat.testBit_and,Bool.and_eq_true_iff]
    exact ⟨⟨(testbit_of_get _ _ _ hj).trans ae,(testbit_of_get _ _ _ hj).trans ce⟩,
      (testbit_of_get _ _ _ hj).trans (decide_eq_true (by omega))⟩
  have alive := remove_keeps fs fs.size (a.miss3 &&& c.miss3) _ j inpool (by
    intro i hi
    cases hh : fs[i]? with
    | none => change (0:Nat).testBit j=false; simp
    | some f =>
      have fl : fs.toList[i]?=some f := by simpa using hh
      have hmem : f∈fs.toList := List.mem_iff_getElem?.mpr ⟨i,fl⟩
      obtain ⟨fi,mask⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp triOK _ hmem)
      simp only [A.1.2,C.1.2,Nat.testBit_and,Bool.and_eq_true_iff] at hi
      have si : (fs.toList.map TriFeature.subset)[i]?=some f.subset := by simp [List.getElem?_map,fl]
      have ax := (testbit_of_get _ _ _ si).symm.trans hi.1
      have cx := (testbit_of_get _ _ _ si).symm.trans hi.2
      simp only [Option.getD_some,beq_iff_eq.mp mask,testbit_of_get _ _ _ hj]
      apply Bool.eq_false_iff.mpr
      intro ex
      have h := of_decide_eq_true (List.all_eq_true.mp ok (f.subset,3) (of_decide_eq_true fi))
      simp [show (a.mask &&& f.subset == 0)=true from ax,show (c.mask &&& f.subset == 0)=true from cx,ex] at h)
  have cnt : (removeHits fs fs.size (a.miss3 &&& c.miss3) (a.later &&& c.later &&& fitMask as_ (budget-a.cost-c.cost))) < 2^as_.length := by
    have bound (fs : Array TriFeature) (n s p : Nat) : removeHits fs n s p≤p := by
      induction n generalizing s p with
      | zero => rfl
      | succ n ih =>
        simp only [removeHits]
        split
        · rfl
        · apply le_trans (ih _ _)
          apply Nat.le_of_testBit
          intro i hi
          by_contra! hh
          simp [Nat.testBit_xor,Nat.testBit_and,hh] at hi
    apply (bound ..).trans_lt
    apply Nat.lt_of_le_of_lt Nat.and_le_right
    simpa [fitMask,tableBits] using bits_lt (as_.map fun o=>decide (o.cost≤budget-a.cost-c.cost))
  have answer := visit_hits _ _ _ _ alive cnt inner
  simpa [hj] using answer

theorem triExtension (norm : List Nat→List Nat) (atlas : List (List Nat))
    (b : List Nat) (as_ : List TrioAtom) (Q : List Nat) (fs : Array TriFeature)
    (costs : Array Nat) (budget : Nat) (known : List (List Nat))
    (bound : 33-edges_ b-3 = budget)
    (valid : trioValidated b as_ Q fs costs budget=true)
    (run : trioTest as_ fs costs budget (fun x y z=> decide ([x,y,z]∈known))=true)
    (close : known.all (fun cs=>decide (norm (attach cs b)∈atlas))=true)
    {cs : List Nat} (ex : Extension 6 3 b cs) (he : edges_ (attach cs b)≤33) :
    norm (attach cs b)∈atlas := by
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z,cs=[x,y,z] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three cs ex.1⟩
  have en := edges_attached [x,y,z] b
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at en
  have cost : countBits b.length x+countBits b.length y+countBits b.length z≤budget := by omega
  have k := trioTest_sound b as_ Q fs costs budget _ valid run x y z ex.2.1 ex.2.2.2.1 ex.2.2.1 cost
  exact of_decide_eq_true (List.all_eq_true.mp close [x,y,z] (of_decide_eq_true k))
private abbrev B2_0 : List Nat := [15,560,388,274,146,3,2,6,3,2,2,1,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem B2_0ok {g : List Nat} (hg : g ∈ grow 6 2 B2_0) (he : edges_ g ≤ 33) : norm2 g ∈ atlas := by
  have checked : (boundedGrow 6 2 33 B2_0).all (fun x => (atlas.contains (norm2 x))) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked g (cut_contains (tag_floor _ _ _) hg he))

private structure TrioCase where
  base : List Nat
  quads : List Nat
  triangles : List Nat
  known : List (List Nat)
  quadsOK : independentMasks base 4 quads = true
  trianglesOK : independentMasks base 3 triangles = true
  passes :
    let atoms := makeTrioAtoms base quads triangles
    let budget := 33 - edges_ base - 3
    trioTest atoms (makeTriFeatures atoms triangles) (makeTrioCosts atoms budget) budget
      (fun x y z => decide ([x, y, z] ∈ known)) = true
  closes : known.all (fun cs => decide (norm2 (attach cs base) ∈ atlas)) = true

private theorem TrioCase.complete (case_ : TrioCase) {cs : List Nat}
    (ex : Extension 6 3 case_.base cs) (he : edges_ (attach cs case_.base) ≤ 33) :
    norm2 (attach cs case_.base) ∈ atlas :=
  triExtension norm2 atlas case_.base _ case_.quads _ _ _ case_.known rfl
    (madeTrioValidated _ _ _ _ case_.quadsOK case_.trianglesOK) case_.passes case_.closes ex he


set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T0 : TrioCase :=
  ⟨[7,24,130,145,3,2,6,3,2,2,1,0],
    [1224,1576,1128,2244,2340,804,2148,204,556,108,1554,2322,786,2194,1170,1546,1162,2310,774,2182,526,142,2241,1217,1569,2337,801,2145,1121,1553,2321,785,2193,1169],
    [2240, 1216, 1568, 2336, 800, 2144, 1120, 1552, 2320, 784, 2192, 1168, 1544, 1160, 1096, 200, 1064, 552, 104, 2308, 772, 2180, 2116, 196, 2084, 548, 292, 100, 524, 140, 76, 44, 1538, 2306, 770, 2178, 1154, 2066, 1042, 530, 274, 146, 1034, 522, 138, 2054, 518, 262, 134, 14, 1537, 2305, 769, 2177, 1153, 2113, 1089, 193, 2081, 1057, 545, 289, 97, 2065, 1041, 529, 273, 145],
    [[14,129,801], [14,145,801], [14,193,769], [14,193,785], [14,193,801], [14,513,2241], [14,529,2241], [14,545,2177],
     [14,545,2193], [14,545,2241], [14,769,1217], [14,769,2241], [14,801,1153], [14,801,2177], [14,1537,2241], [14,1569,2177],
     [97,1026,2310], [97,1034,2306], [97,1034,2310], [97,1034,2322], [97,1042,2310], [97,1154,2310], [97,1162,2306], [97,1538,2054],
     [97,1538,2182], [97,1538,2310], [97,1546,2050], [97,1546,2054], [97,1546,2066], [97,1546,2178], [97,1546,2306], [97,1554,2054],
     [129,142,800], [129,142,801], [129,142,804], [129,526,801], [132,800,1169], [132,801,1169], [132,804,1041], [132,804,1169],
     [132,804,1553], [134,800,1153], [134,800,1169], [134,800,1217], [134,801,1153], [134,804,1041], [134,804,1153], [140,145,800],
     [140,145,801], [140,145,804], [140,800,1169], [140,800,2193], [140,804,1041], [142,145,800], [142,193,769], [142,193,800],
     [142,513,2241], [142,545,2177], [142,800,1153], [142,800,2177], [145,204,800], [146,1056,2340], [146,1057,2340], [146,1064,2336],
     [146,1064,2337], [146,1064,2340], [146,1120,2340], [146,1128,2336], [146,1568,2084], [146,1568,2148], [146,1568,2340], [146,1569,2084],
     [146,1576,2080], [146,1576,2081], [146,1576,2084], [146,1576,2144], [146,1576,2336], [193,526,769], [196,772,1041], [196,772,1169],
     [196,772,1553], [196,774,1041], [196,800,1169], [196,804,1041], [204,772,1041], [513,526,2240], [513,526,2241], [513,526,2244],
     [516,1041,2244], [516,1169,2244], [516,1553,2240], [516,1553,2241], [516,1553,2244], [518,1041,2244], [518,1537,2240], [518,1537,2241],
     [518,1537,2244], [518,1553,2240], [518,1569,2240], [524,529,2240], [524,529,2241], [524,529,2244], [524,785,2240], [524,1041,2244],
     [524,1553,2240], [526,529,2240], [526,545,2177], [526,545,2240], [526,769,2240], [526,1537,2240], [529,556,2240], [548,1041,2180],
     [548,1041,2182], [548,1041,2244], [548,1169,2180], [548,1553,2180], [548,1553,2240], [556,1041,2180], [772,1041,2244], [772,1553,2240],
     [774,1537,2240], [800,1153,2182], [800,1169,2180], [804,1041,2180], [1026,1121,2308], [1026,1121,2310], [1026,1121,2340], [1026,2145,2310],
     [1034,1121,2306], [1034,1121,2308], [1034,2145,2306], [1042,1120,2308], [1042,1120,2310], [1042,1120,2340], [1042,1121,2308], [1042,1128,2308],
     [1056,1170,2308], [1056,1170,2310], [1056,1170,2340], [1056,2194,2340], [1057,1154,2308], [1057,1154,2310], [1057,1154,2340], [1057,1162,2308],
     [1057,1170,2308], [1064,1170,2308], [1064,1170,2336], [1064,2194,2336], [1120,1170,2308], [1120,1554,2308], [1121,1154,2308], [1121,1538,2054],
     [1121,1538,2308], [1121,1546,2050], [1154,1569,2308], [1170,1568,2084], [1170,1568,2308], [1170,1576,2080], [1538,2054,2145], [1544,2050,2145],
     [1544,2054,2145], [1544,2066,2144], [1544,2066,2145], [1544,2066,2148], [1544,2080,2194], [1544,2081,2178], [1544,2081,2182], [1544,2081,2194],
     [1544,2084,2194], [1544,2144,2194], [1544,2144,2322], [1544,2145,2178], [1544,2145,2306], [1544,2178,2337], [1544,2194,2336], [1546,2050,2145],
     [1546,2066,2144], [1546,2080,2194], [1546,2081,2178], [1568,2084,2194], [1576,2050,2145], [1576,2066,2144], [1576,2080,2194], [1576,2081,2178]],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T1 : TrioCase :=
  ⟨[7,24,146,145,3,2,6,3,2,2,1,0],
    [1224,1576,1128,2340,804,2148,556,108,1554,2322,786,2194,1170,1546,1162,2310,774,526,2241,1217,1569,2337,801,2145,1121,1553,2321,785,2193,1169],
    [2240, 1216, 1568, 2336, 800, 2144, 1120, 1552, 2320, 784, 2192, 1168, 1544, 1160, 1096, 200, 1064, 552, 104, 2308, 772, 2116, 2084, 548, 292, 100, 524, 76, 44, 1538, 2306, 770, 2178, 1154, 2066, 1042, 530, 274, 146, 1034, 522, 138, 2054, 518, 262, 14, 1537, 2305, 769, 2177, 1153, 2113, 1089, 193, 2081, 1057, 545, 289, 97, 2065, 1041, 529, 273, 145],
    [[6,1537,2145], [10,1569,2081], [10,1569,2305], [14,129,801], [14,193,769], [14,513,2241], [14,545,2177], [14,1537,2081],
     [14,1537,2113], [14,1569,2049], [18,1569,2144], [33,1546,2178], [97,1026,2310], [97,1034,2306], [97,1538,2054], [97,1546,2050],
     [146,1056,2340], [146,1064,2336], [146,1568,2084], [146,1568,2144], [146,1576,2080], [513,526,2240], [514,1569,2113], [514,1569,2240],
     [516,1553,2240], [518,1537,2113], [518,1537,2240], [522,545,2177], [522,545,2240], [522,1569,2049], [524,529,2240], [530,1569,2112],
     [545,1538,2240], [545,1546,2176], [1026,1121,2308], [1034,1057,2306], [1034,1057,2308], [1034,1569,2304], [1042,1120,2308], [1056,1170,2308],
     [1057,1154,2308], [1057,1546,2050], [1536,2054,2145], [1538,1569,2112], [1544,2050,2145], [1544,2066,2144], [1544,2080,2194], [1544,2081,2178],
     [1568,2050,2145], [1568,2066,2144]],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T2 : TrioCase :=
  ⟨[7,24,194,145,3,2,6,3,2,2,1,0],
    [1224,1576,1128,2244,2340,2148,204,108,1554,2322,786,2194,1170,1546,1162,2310,2182,142,2241,1217,1569,2337,801,2145,1121,1553,2321,785,2193,1169],
    [2240, 1216, 1568, 2336, 800, 2144, 1120, 1552, 2320, 784, 2192, 1168, 1544, 1160, 1096, 200, 1064, 552, 104, 2308, 2180, 2116, 196, 2084, 292, 100, 140, 76, 44, 1538, 2306, 770, 2178, 1154, 2066, 1042, 530, 274, 146, 1034, 522, 138, 2054, 262, 134, 14, 1537, 2305, 769, 2177, 1153, 2113, 1089, 193, 2081, 1057, 545, 289, 97, 2065, 1041, 529, 273, 145],
    [[14,129,801], [14,193,769], [14,257,1217], [14,289,1153], [14,513,2241], [14,545,2177], [97,1026,2310], [97,1034,2306],
     [97,1538,2054], [97,1546,2050], [129,142,800], [132,800,1169], [134,289,1153], [134,800,1153], [136,800,2193], [138,545,2177],
     [138,800,2177], [140,145,800], [146,1056,2340], [146,1064,2336], [146,1568,2084], [146,1576,2080], [1026,1121,2308], [1042,1120,2308],
     [1056,1170,2308], [1057,1154,2308], [1544,2050,2145], [1544,2066,2144], [1544,2080,2194], [1544,2081,2178]],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T3 : TrioCase :=
  ⟨[7,280,146,145,3,2,6,3,2,2,1,0],
    [1224,1576,1128,2340,804,2148,556,108,2322,786,2194,2310,774,526,2241,1217,1569,2337,801,2145,1121,1553,2321,785,2193,1169],
    [2240, 1216, 1568, 2336, 800, 2144, 1120, 1552, 2320, 784, 2192, 1168, 1544, 1160, 1096, 200, 1064, 552, 104, 2308, 772, 2116, 2084, 548, 292, 100, 524, 76, 44, 2306, 770, 2178, 2066, 530, 274, 146, 522, 138, 2054, 518, 262, 14, 1537, 2305, 769, 2177, 1153, 2113, 1089, 193, 2081, 1057, 545, 289, 97, 2065, 1041, 529, 273, 145],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T4 : TrioCase :=
  ⟨[7,280,194,137,3,2,6,3,2,2,1,0],
    [1576,808,1128,2244,2340,2148,300,108,2322,786,2194,778,2310,2182,270,2241,1217,1569,2337,801,2145,1121,1553,2321,785,2193,1169],
    [2240, 1216, 1568, 2336, 800, 2144, 1120, 1552, 2320, 784, 2192, 1168, 1544, 776, 1096, 1064, 552, 296, 104, 2308, 2180, 2116, 196, 2084, 292, 100, 268, 76, 44, 2306, 770, 2178, 2066, 530, 274, 146, 522, 266, 2054, 262, 134, 14, 1537, 2305, 769, 2177, 1153, 2113, 1089, 193, 2081, 1057, 545, 289, 97, 2065, 1041, 529, 273, 145],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T5 : TrioCase :=
  ⟨[7,24,98,137,3,12,9,3,2,2,1,0],
    [840,2212,1188,2148,1068,108,1554,2322,786,2194,1170,1546,778,2182,1158,1038,2369,833,2209,1185,2145,1553,2321,785,2193,1169],
    [2368, 832, 2208, 1184, 2144, 1552, 2320, 784, 2192, 1168, 1544, 776, 584, 328, 1064, 104, 2180, 1156, 2116, 2084, 1060, 164, 100, 1036, 76, 44, 1538, 2306, 770, 2178, 1154, 2066, 1042, 530, 274, 146, 1034, 522, 266, 2054, 1030, 134, 14, 1537, 2305, 769, 2177, 1153, 2113, 577, 321, 2081, 1057, 161, 97, 2065, 1041, 529, 273, 145],
    [[6,1537,2113], [33,1034,2306], [1034,1057,2304], [1536,2054,2113]],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T6 : TrioCase :=
  ⟨[7,132,268,137,3,12,9,3,2,2,1,0],
    [840,1556,788,1172,1548,780,2370,2210,1186,2146,330,1066,106,1158,1038,270,2369,833,2209,1185,2145,1553,2321,785,2193,1169],
    [2368, 832, 2208, 1184, 2144, 1552, 2320, 784, 2192, 1168, 1544, 776, 584, 328, 1064, 104, 1540, 772, 1156, 1044, 532, 276, 148, 1036, 524, 268, 2306, 2178, 1154, 2114, 322, 2082, 1058, 162, 98, 1034, 266, 74, 42, 1030, 262, 134, 14, 1537, 2305, 769, 2177, 1153, 2113, 577, 321, 2081, 1057, 161, 97, 2065, 1041, 529, 273, 145],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T7 : TrioCase :=
  ⟨[7,196,268,137,3,12,9,3,2,2,1,0],
    [840,1556,788,1172,1548,780,2210,1186,2146,1066,106,1158,1038,2369,833,2209,1185,2145,1553,2321,785,2193,1169],
    [2368, 832, 2208, 1184, 2144, 1552, 2320, 784, 2192, 1168, 1544, 776, 584, 328, 1064, 104, 1540, 772, 1156, 1044, 532, 276, 148, 1036, 524, 268, 2178, 1154, 2114, 2082, 1058, 162, 98, 1034, 74, 42, 1030, 134, 14, 1537, 2305, 769, 2177, 1153, 2113, 577, 321, 2081, 1057, 161, 97, 2065, 1041, 529, 273, 145],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T8 : TrioCase :=
  ⟨[7,388,258,134,3,12,9,3,2,2,1,0],
    [1560,792,1176,836,1188,1548,780,1164,2370,2210,2146,326,166,102,270,142,2369,833,2209,1185,2145,1553,2321,785,2193,1169],
    [2368, 832, 2208, 1184, 2144, 1552, 2320, 784, 2192, 1168, 1544, 776, 1160, 1048, 536, 280, 152, 1540, 772, 1156, 580, 324, 1060, 164, 100, 1036, 524, 268, 140, 2306, 2178, 2114, 322, 2082, 162, 98, 266, 138, 262, 134, 70, 38, 14, 1537, 2305, 769, 2177, 1153, 2113, 577, 321, 2081, 1057, 161, 97, 2065, 1041, 529, 273, 145],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T9 : TrioCase :=
  ⟨[7,388,268,137,3,12,9,3,2,2,1,0],
    [840,1556,788,1172,1548,780,2370,2210,2146,330,106,270,2369,833,2209,1185,2145,1553,2321,785,2193,1169],
    [2368, 832, 2208, 1184, 2144, 1552, 2320, 784, 2192, 1168, 1544, 776, 584, 328, 1064, 104, 1540, 772, 1156, 1044, 532, 276, 148, 1036, 524, 268, 2306, 2178, 2114, 322, 2082, 162, 98, 266, 74, 42, 262, 134, 14, 1537, 2305, 769, 2177, 1153, 2113, 577, 321, 2081, 1057, 161, 97, 2065, 1041, 529, 273, 145],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T10 : TrioCase :=
  ⟨[15,296,196,140,73,1,6,3,2,2,1,0],
    [1232,1576,808,1560,2244,212,778,538,2310,2118,86,270,30,2241,1217,1569,2337,801,2209,1185],
    [2240, 1216, 1568, 2336, 800, 2208, 1184, 1552, 1168, 1104, 208, 1544, 776, 1064, 552, 296, 1048, 536, 2308, 2180, 2116, 196, 148, 84, 268, 28, 2306, 770, 2114, 530, 82, 522, 266, 26, 2054, 262, 70, 22, 14, 1537, 2305, 769, 2177, 1153, 2113, 1089, 193, 2081, 1057, 545, 289, 161],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def T11 : TrioCase :=
  ⟨[15,352,196,146,82,3,10,10,1,0,1,0],
    [1424,1328,1176,404,204,156,2626,2594,586,2118,78,30,1409,2625,2593,1569,2337,1313],
    [1408, 2624, 2592, 1568, 2336, 1312, 1296, 1168, 400, 1072, 304, 1544, 1160, 584, 200, 1048, 152, 2308, 388, 2116, 196, 276, 148, 140, 76, 28, 2562, 2114, 578, 2082, 546, 50, 522, 74, 26, 2054, 70, 22, 14, 2561, 1537, 2305, 1281, 1153, 385, 2113, 577, 193, 2081, 1057, 545, 289],
    [],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def viable2 : List (List Nat) := [[15,560,388,274,146,3,2,6,3,2,2,1,0]]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem allsmall2 : (levelsBelow 5 13 4 29).all (fun b => viable2.contains b) = true := by decide +kernel


private theorem bybase2 {b g : List Nat} (hb : b∈levels norm2 5 13 4) (hg : g∈grow 6 2 b) (he : edges_ g≤33) : norm2 g∈atlas := by
  have hparent := parent_low hg he
  have inBudget : edges_ b ≤ 29 := by omega
  have allowed := List.contains_iff_mem.mp (List.all_eq_true.mp allsmall2 b (levelsBelow_complete hb inBudget))
  simp only [viable2,List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl
  · exact B2_0ok hg he


private def viable3 : List (List Nat) := [[7,24,130,145,3,2,6,3,2,2,1,0],[7,24,146,145,3,2,6,3,2,2,1,0],[7,24,194,145,3,2,6,3,2,2,1,0],[7,280,146,145,3,2,6,3,2,2,1,0],[7,280,194,137,3,2,6,3,2,2,1,0],[7,24,98,137,3,12,9,3,2,2,1,0],[7,132,268,137,3,12,9,3,2,2,1,0],[7,196,268,137,3,12,9,3,2,2,1,0],[7,388,258,134,3,12,9,3,2,2,1,0],[7,388,268,137,3,12,9,3,2,2,1,0],[15,296,196,140,73,1,6,3,2,2,1,0],[15,352,196,146,82,3,10,10,1,0,1,0]]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem allsmall3 : (levelsBelow 5 12 4 24).all (fun b => viable3.contains b) = true := by decide +kernel


private theorem bybase3 {b cs : List Nat} (hb : b∈levels norm2 5 12 4) (ex : Extension 6 3 b cs) (hg : attach cs b∈grow 6 3 b) (he : edges_ (attach cs b)≤33) : norm2 (attach cs b)∈atlas := by
  have hparent := parent_low hg he
  have inBudget : edges_ b ≤ 24 := by omega
  have allowed := List.contains_iff_mem.mp (List.all_eq_true.mp allsmall3 b (levelsBelow_complete hb inBudget))
  simp only [viable3,List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T0.complete ex he
  · exact T1.complete ex he
  · exact T2.complete ex he
  · exact T3.complete ex he
  · exact T4.complete ex he
  · exact T5.complete ex he
  · exact T6.complete ex he
  · exact T7.complete ex he
  · exact T8.complete ex he
  · exact T9.complete ex he
  · exact T10.complete ex he
  · exact T11.complete ex he


private theorem classify16 (d : Nat) (hd : d≤3) (dmin : 2≤d) (b : List Nat) (hb : b∈levels norm2 5 (15-d) 4)
    (cs : List Nat) (ex : Extension 6 d b cs) (hg : attach cs b∈grow 6 d b) (he : edges_ (attach cs b)≤33) :
    norm2 (attach cs b)∈atlas := by
  interval_cases d
  · exact bybase2 hb hg he
  · exact bybase3 hb ex hg he
open Finset
private def unpackW (g : List Nat) (p : Nat) : List (Nat × Nat) :=
  let fs:=fives g
  (fs.zip (nibbles fs.length p)).filter (fun x => x.2 != 0)
private def scoreBudget (W : List (Nat × Nat)) (c n : Nat) (x : Nat) : Nat :=
  score W x+c*countBits n x
private def scoreFrom (x : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (m, weight) :: rest, acc => scoreFrom x rest (if x &&& m == 0 then acc + weight else acc)

private theorem scoreFrom_eq (W : List (Nat × Nat)) (x acc : Nat) :
    scoreFrom x W acc = acc + score W x := by
  induction W generalizing acc with
  | nil => simp [scoreFrom, score]
  | cons w W ih =>
    rcases w with ⟨m, weight⟩
    by_cases h : (x &&& m == 0) = true
    · simp [scoreFrom, score, h, ih, Nat.add_assoc]
    · simp [scoreFrom, score, h, ih]

private def weightCheckBudget (b : List Nat) (W : List (Nat × Nat)) (c numA budget lo : Nat) : Bool :=
  let sets := inds b
  let fiveMasks := (sets.filter (fun p => p.2 == 5)).map Prod.fst
  W.all (fun w => fiveMasks.contains w.1) &&
  sets.all (fun p => lo ≤ scoreFrom p.1 W (c * p.2)) &&
  decide ((W.map Prod.snd).sum + c * budget < numA * lo)
private theorem pack_lower_budget (cs : List Nat) (W : List (Nat × Nat)) (c n lo : Nat)
    (h : ∀ x ∈ cs,lo ≤ scoreBudget W c n x) :
    cs.length*lo ≤ (cs.map (score W)).sum+c*(cs.map (countBits n)).sum:=by
  induction cs with
  | nil => simp
  | cons x cs ih =>
    have hh:=ih (fun y hy => h y (.tail _ hy))
    have hx:=h x (.head _)
    simp only [scoreBudget,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.mul_add] at hx hh ⊢
    omega
private theorem no_packing_budget (b cs : List Nat) (W : List (Nat × Nat)) (c numA budget lo : Nat)
    (cert : weightCheckBudget b W c numA budget lo=true)
    (len : cs.length=numA)
    (hbud : (cs.map (countBits b.length)).sum ≤ budget)
    (mem : ∀ x ∈ cs,∃ k,(x,k) ∈ inds b)
    (good : okContacts 7 (inds b) cs=true) : False:=by
  obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp cert
  obtain ⟨valid,each⟩:=Bool.and_eq_true_iff.mp both
  have up := pack_bound b cs W (fun w hw => List.contains_iff_mem.mp (List.all_eq_true.mp valid w hw)) good
  have low := pack_lower_budget cs W c b.length lo (fun x hx => by
    obtain ⟨k, hk⟩ := mem x hx
    have estimate := of_decide_eq_true (List.all_eq_true.mp each (x, k) hk)
    simpa only [scoreFrom_eq, scoreBudget, point_weight b hk, Nat.add_comm] using estimate)
  rw [len] at low
  have ht:=of_decide_eq_true total
  have hc_mul : c*(cs.map (countBits b.length)).sum ≤ c*budget:=Nat.mul_le_mul_left c hbud
  omega
private theorem atlas_edges_ge_32 : atlas.all (fun g => decide (32 ≤ edges_ g))=true:=by
  decide +kernel
private theorem atlas_len : atlas.length=44:=by decide
private def atlas3W (g : List Nat) (p : Nat) : List (Nat × Nat):=if p==0 then (fives g).map (fun s => (s,1)) else unpackW g p
private def atlas3Spec : List (Nat × Nat × Nat × Nat):=[(0,11,56,0),(1,34,183,0x5222563347305453421332222342340223133325363426476720217755820318253225b6752316152415),(2,38,197,0x43433232433323145351144263212302413233410112213303339324496423233224242344620441433493436702),(3,29,144,0x2243223120121201201116414231120121451263143113295333411124243232343221233441245622),(4,53,264,0x2264444640664312545221406261222204652472165022322551f3276741ba7051030266978523255612568e2254),(5,31,157,0x324433241122230221233111423020021123532110234554642333204342421233434421123532463334),(6,29,143,0x2243134231232213212214216131111311533202311124116216553123514110232220444441133944),(7,29,146,0x2143314321213220112242304142112114621312443224537233212343441231341341133362363533),(8,38,206,0x33633134331344324332322233322311317343331431463446344777436123236343a63656333344376445),(9,28,148,0x335221322013221112123621322102111142360337143734343312334442314333543234673333),(10,29,146,0x23531232201322113121232140230213116411214213212331571412464532114213165541331856),(11,29,142,0x2042222421322111512002303041011213521212124131214513324146632321200546322245562245),(12,28,143,0x22231311312421112051021231301113303531325115231334724353241461326633142228362123),(13,29,150,0x22322222122312024220124032231411215434136114131351374621152471343354421436262323),(14,29,145,0x21342222202121114313201031321113038622415231152333531117441532311614621243815234),(15,29,146,0x3123123131222311242201112321121213831521431513122644253215651653631170324263),(16,11,54,0),(17,25,121,0x212111020121511120110211415111112121233111031122114442311910110111136322264211146485),(18,26,124,0x434322111121312110111211012021101011340311111122334444202111011221341116624a34223164),(19,27,138,0x215324111111611110121331117011413041652111021111101112432211111331027444255655564364),(20,28,140,0x423222133243311221311221313031112155340143102445821430321222324a34532424323244),(21,28,141,0x2112031111326131212211113152224121a3320121214211142211442153414576435444262333),(22,27,135,0x554411222123411111111321123011012211442112112123766431213102012131311140343541254846),(23,25,128,0x121533120256416111102121120002335231211312132113324352344111441411209646532402),(24,24,121,0x311013444212401522110134201321333313111231230211134433612221203126667331251124),(25,29,151,0x232322111335414312311124111232352111211331323334364734323116346284666443334),(26,27,134,0x114421121144423111101132221105442111151121010514433216441411325638414343211332),(27,25,125,0x12312131121461143100014341111235211420221204150334422224221073a633123102342121),(28,28,140,0x311011142222423613532152111112426123034101100612624340135312371228362521133135),(29,30,154,0x1122122112344343134222323311035346311211285653351131211325232178640343534333),(30,29,147,0x101312021243541343314211031446344220211006236535323232254233536730132322421436),(31,27,139,0x212013220121221113431243541416231104311013433220214318443315314165844422331331),(32,10,50,0),(33,10,50,0),(34,10,50,0),(35,10,49,0),(36,28,148,0x10132533321222321132025222432b3443231216164133433283164220215b4261414634),(37,7,46,0),(38,9,46,0),(39,11,50,0),(40,10,48,0),(41,10,48,0),(42,7,46,0),(43,10,48,0)]
private def checkAtlas3Item (x : Nat × Nat × Nat × Nat) : Bool:=match atlas[x.1]? with | none => false | some g => weightCheckBudget g (atlas3W g x.2.2.2) x.2.1 3 (40 - edges_ g) x.2.2.1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlas3_b0 : (atlas3Spec.take 11).all checkAtlas3Item=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlas3_b1 : ((atlas3Spec.drop 11).take 11).all checkAtlas3Item=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlas3_b2 : ((atlas3Spec.drop 22).take 11).all checkAtlas3Item=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlas3_b3 : (atlas3Spec.drop 33).all checkAtlas3Item=true:=by decide +kernel
private theorem atlas3_idx_ok : (List.range 44).all (fun i => atlas3Spec.any (fun x => x.1==i))=true:=by decide
private theorem atlas_all_has_3cert (g : List Nat) (hg : g ∈ atlas) :
    ∃ W c lo,weightCheckBudget g W c 3 (40 - edges_ g) lo=true:=by
  have hall : atlas3Spec.all checkAtlas3Item=true:=by
    have hsplit : atlas3Spec=atlas3Spec.take 11++(atlas3Spec.drop 11).take 11 ++
        (atlas3Spec.drop 22).take 11++atlas3Spec.drop 33:=by
      have h1:=List.take_append_drop 11 atlas3Spec
      have h2:=List.take_append_drop 11 (atlas3Spec.drop 11)
      have h3:=List.take_append_drop 11 (atlas3Spec.drop 22)
      simp only [List.drop_drop] at h2 h3
      rw [← h3] at h2; rw [← h2] at h1; simpa [List.append_assoc] using h1.symm
    rw [hsplit,List.all_append,List.all_append,List.all_append]
    simp [atlas3_b0,atlas3_b1,atlas3_b2,atlas3_b3]
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hg
  have h44 : i < 44:=by rw [← atlas_len]; exact hi
  have hmem:=List.all_eq_true.mp atlas3_idx_ok i (List.mem_range.mpr h44)
  obtain ⟨x,hx_mem,hx_eq⟩:=List.any_eq_true.mp hmem
  have hchk:=List.all_eq_true.mp hall x hx_mem
  simp only [checkAtlas3Item,beq_iff_eq.mp hx_eq,List.getElem?_eq_getElem hi] at hchk
  exact ⟨atlas3W atlas[i] x.2.2.2,x.2.1,x.2.2.1,hchk⟩
private def subMask : Nat→List Nat→Option (List Nat)
  | _,[] => some []
  | m,d :: ds =>
    if m % 2==1 then
      if d==0 then none
      else (subMask (m / 2) ds).map ((d - 1) :: ·)
    else (subMask (m / 2) ds).map (d :: ·)
private theorem subMask_bump (m : Nat) (ds : List Nat) :
    subMask m (bump m ds)=some ds:=by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    simp only [bump,subMask]
    by_cases h : m % 2=1
    · simp [h,ih]
    · have h0 : m % 2=0:=by omega
      simp [h0,ih]
private def diffMask : List Nat→List Nat→Option Nat
  | [],[] => some 0
  | b :: bs,t :: ts =>
    if t==b then (diffMask bs ts).map (2*·)
    else if t==b+1 then (diffMask bs ts).map (2*·+1)
    else none
  | _,_ => none
private theorem diffMask_bump (m : Nat) (ds : List Nat) (hm : m < 2 ^ ds.length) :
    diffMask ds (bump m ds)=some m:=by
  induction ds generalizing m with
  | nil =>
    simp only [List.length_nil,pow_zero] at hm
    have hm0 : m=0:=by omega
    subst hm0; rfl
  | cons d ds ih =>
    simp only [List.length_cons,pow_succ'] at hm
    have hlt : m / 2 < 2 ^ ds.length:=by omega
    simp only [bump,diffMask]
    by_cases h : m % 2=1
    · have hne : d+1≠d:=by omega
      simp only [h,beq_iff_eq,hne,↓reduceIte,ih (m / 2) hlt,Option.map_some]
      congr 1; omega
    · have h0 : m % 2=0:=by omega
      simp only [h0,Nat.add_zero,beq_self_eq_true,↓reduceIte,ih (m / 2) hlt,Option.map_some]
      congr 1; omega
private def addAll : List Nat→List Nat→List Nat
  | [],ds => ds
  | c :: cs,ds => bump c (addAll cs ds)
private theorem bump_shift_append (m : Nat) (xs ys : List Nat) :
    bump (2 ^ xs.length*m) (xs++ys)=xs++bump m ys:=by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    have hmul : 2 ^ (xs.length+1)*m=2*(2 ^ xs.length*m):=by rw [pow_succ']; ring
    have hmod : (2 ^ (xs.length+1)*m) % 2=0:=by rw [hmul]; omega
    have hdiv : (2 ^ (xs.length+1)*m) / 2=2 ^ xs.length*m:=by rw [hmul]; omega
    simp only [List.cons_append,List.length_cons,bump,hmod,Nat.add_zero,hdiv]
    rw [ih]
private theorem degrees_shifted_append (cs b : List Nat) :
    (degrees (shifted cs++b)).drop cs.length=addAll cs (degrees b):=by
  induction cs with
  | nil => simp [shifted,addAll]
  | cons c cs ih =>
    let xs:=(degrees (shifted cs++b)).take cs.length
    let ys:=(degrees (shifted cs++b)).drop cs.length
    have hlen : (degrees (shifted cs++b)).length=cs.length+b.length:=by
      rw [degrees_length,List.length_append,shifted_length]
    have hxs_len : xs.length=cs.length:=by simp [xs,List.length_take,hlen]
    have hsplit : degrees (shifted cs++b)=xs++ys:=(List.take_append_drop cs.length _).symm
    change (countBits (shifted cs++b).length (2 ^ cs.length*c) ::
      bump (2 ^ cs.length*c) (degrees (shifted cs++b))).drop (cs.length+1)=bump c (addAll cs (degrees b))
    rw [List.drop_succ_cons,hsplit,← hxs_len,bump_shift_append,List.drop_append_of_le_length (le_refl _)]
    simp [ys,ih]
private theorem degrees_attach_drop (cs b : List Nat) :
    (degrees (attach cs b)).drop (cs.length+1)=addAll cs (degrees b):=by
  have hlen : (degrees (shifted cs++b)).length=cs.length+b.length:=by
    rw [degrees_length,List.length_append,shifted_length]
  have htake_len : ((degrees (shifted cs++b)).take cs.length).length=cs.length:=by
    rw [List.length_take]; omega
  have hdiv : ∀ (k : Nat) (l1 l2 : List Nat),l1.length=k →
      (bump (2 ^ k - 1) (l1++l2)).drop k=l2:=by
    intro k
    induction k with
    | zero =>
      intro l1 l2 hl1
      cases l1 with
      | nil =>
        have h0 : ∀ l : List Nat,bump 0 l=l:=by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [bump,ih]
        simp [h0]
      | cons _ _ => simp at hl1
    | succ k ih =>
      intro l1 l2 hl1
      cases l1 with
      | nil => simp at hl1
      | cons x l1 =>
        have hpow : 1 ≤ 2 ^ k:=Nat.one_le_two_pow
        have hd : (2 ^ (k+1) - 1) / 2=2 ^ k - 1:=by rw [pow_succ']; omega
        simp only [List.cons_append,bump,List.drop_succ_cons,hd]
        exact ih l1 l2 (by simpa using hl1)
  simp only [attach,degrees,List.drop_succ_cons]
  have hsplit : degrees (shifted cs++b) =
      (degrees (shifted cs++b)).take cs.length++(degrees (shifted cs++b)).drop cs.length :=
    (List.take_append_drop cs.length _).symm
  rw [hsplit,hdiv cs.length _ _ htake_len,degrees_shifted_append]
private def fitsRem (rem : Nat) : List Nat→List Nat→Bool
  | [],[] => true
  | b :: bs,t :: ts => (Nat.ble b t&&Nat.ble t (b+rem))&&fitsRem rem bs ts
  | _,_ => false
private def mustHit (rem m : Nat) : List Nat→List Nat→Bool
  | [],[] => true
  | b :: bs,t :: ts =>
    ((Nat.ble b t&&Nat.ble t (b+rem))&&(!(t==b+rem)||m % 2==1))&&mustHit rem (m / 2) bs ts
  | _,_ => false
private theorem fitsRem_addAll (cs ds : List Nat) :
    fitsRem cs.length ds (addAll cs ds)=true:=by
  induction cs generalizing ds with
  | nil =>
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.length_nil,addAll,fitsRem,Bool.and_eq_true,Nat.ble_eq] at ih ⊢
      exact ⟨⟨le_refl d,by omega⟩,ih⟩
  | cons c cs ih =>
    have hstep : ∀ (rem m : Nat) (bs ts : List Nat),
        fitsRem rem bs ts=true→fitsRem (rem+1) bs (bump m ts)=true:=by
      intro rem m bs ts h
      induction bs generalizing m ts with
      | nil => cases ts <;> simp_all [fitsRem,bump]
      | cons b bs ihb =>
        cases ts with
        | nil => simp [fitsRem] at h
        | cons t ts =>
          simp only [fitsRem,Bool.and_eq_true,Nat.ble_eq] at h
          simp only [bump,fitsRem,Bool.and_eq_true,Nat.ble_eq]
          exact ⟨⟨by omega,by omega⟩,ihb (m / 2) ts h.2⟩
    simpa [addAll] using hstep cs.length c ds (addAll cs ds) (ih ds)
private theorem mustHit_addAll (c : Nat) (cs ds : List Nat) :
    mustHit (cs.length+1) c ds (bump c (addAll cs ds))=true:=by
  have hfit:=fitsRem_addAll cs ds
  have hstep : ∀ (rem m : Nat) (bs ts : List Nat),
      fitsRem rem bs ts=true→mustHit (rem+1) m bs (bump m ts)=true:=by
    intro rem m bs ts h
    induction bs generalizing m ts with
    | nil => cases ts <;> simp_all [fitsRem,mustHit,bump]
    | cons b bs ihb =>
      cases ts with
      | nil => simp [fitsRem] at h
      | cons t ts =>
        simp only [fitsRem,Bool.and_eq_true,Nat.ble_eq] at h
        simp only [bump,mustHit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
          beq_eq_false_iff_ne,beq_iff_eq,Nat.ble_eq]
        refine ⟨⟨⟨by omega,by omega⟩,?_⟩,ihb (m / 2) ts h.2⟩
        by_cases hm : m % 2=1
        · exact Or.inr hm
        · exact Or.inl (by omega)
  exact hstep cs.length c ds (addAll cs ds) hfit
-- A vertex at the maximum remaining deficit must be in every remaining contact.
private def coverDemand (rem : Nat) : List Nat → List Nat → Nat
  | b :: bs, t :: ts => Nat.bit (t == b + rem) (coverDemand rem bs ts)
  | _, _ => 0

private theorem coverDemand_selected (rem m : Nat) (bs ts : List Nat)
    (h : mustHit rem m bs ts = true) : m &&& coverDemand rem bs ts = coverDemand rem bs ts := by
  induction bs generalizing m ts with
  | nil => cases ts <;> simp [coverDemand]
  | cons b bs ih =>
    cases ts with
    | nil => simp [coverDemand]
    | cons t ts =>
      simp only [mustHit, Bool.and_eq_true_iff, Bool.or_eq_true_iff, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq] at h
      have tail := ih (m / 2) ts h.2
      have head : m = Nat.bit (m % 2 == 1) (m / 2) := by
        rw [bit_form]
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] <;> omega
      simp only [coverDemand]
      conv_lhs => rw [head]
      rw [Nat.land_bit, tail]
      rcases h.1.2 with notRequired | hit
      · simp [beq_eq_false_iff_ne.mpr notRequired]
      · simp [hit]

private def coversFromAux (demand : Nat) (next : List Nat→List Nat→List (List Nat))
    (tgt : List Nat) : List Nat→List (List Nat)
  | [] => []
  | c :: rest =>
    let take:=if c &&& demand == demand then
      match subMask c tgt with
      | some tgt' => (next (c :: rest) tgt').map (c :: ·)
      | none => []
    else []
    take++coversFromAux demand next tgt rest
private def coversFrom : Nat→List Nat→List Nat→List Nat→List (List Nat)
  | 0,_,base_d,tgt => if tgt==base_d then [[]] else []
  | 1,opts,base_d,tgt =>
    match diffMask base_d tgt with
    | some c => if opts.any (·==c) then [[c]] else []
    | none => []
  | rem+2,opts,base_d,tgt =>
    if !fitsRem (rem+2) base_d tgt then []
    else coversFromAux (coverDemand (rem+2) base_d tgt) (fun o t => coversFrom (rem+1) o base_d t) tgt opts
private theorem coversFrom_complete (rem : Nat) (opts : List Nat) (base_d : List Nat)
    (cs : List Nat) (hlen : cs.length=rem)
    (hmem : ∀ x ∈ cs,x ∈ opts)
    (hsort_opts : opts.Pairwise (· ≤ ·))
    (hsort_cs : cs.Pairwise (· ≤ ·))
    (hbound : ∀ x ∈ cs,x < 2 ^ base_d.length) :
    cs ∈ coversFrom rem opts base_d (addAll cs base_d):=by
  induction rem generalizing opts cs with
  | zero =>
    cases cs with | nil => simp [coversFrom,addAll] | cons _ _ => simp at hlen
  | succ rem ih =>
    cases rem with
    | zero =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
        cases cs' with
        | nil =>
          have hc_lt:=hbound c (by simp)
          have hc_mem:=hmem c (by simp)
          have hany : opts.any (·==c)=true:=List.any_eq_true.mpr ⟨c,hc_mem,beq_self_eq_true c⟩
          simp [coversFrom,addAll,diffMask_bump c base_d hc_lt,hany]
        | cons _ _ => simp at hlen
    | succ rem =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
        have hfit : fitsRem (rem+2) base_d (addAll (c :: cs') base_d)=true:=by
          have:=fitsRem_addAll (c :: cs') base_d; simpa [hlen] using this
        simp only [coversFrom,hfit,Bool.not_true,Bool.false_eq_true,↓reduceIte]
        induction opts with
        | nil => exact (List.not_mem_nil (hmem c (by simp))).elim
        | cons o rest iho =>
          have ho_pair:=List.pairwise_cons.mp hsort_opts
          have hc_pair:=List.pairwise_cons.mp hsort_cs
          have hc_in:=hmem c (by simp)
          simp only [List.mem_cons] at hc_in
          simp only [coversFromAux,List.mem_append]
          rcases hc_in with rfl | hc_rest
          · left
            have hmh : mustHit (rem+2) c base_d (bump c (addAll cs' base_d))=true:=by
              have:=mustHit_addAll c cs' base_d
              have hl' : cs'.length+1=rem+2:=by simpa using hlen
              rwa [hl'] at this
            have selected := coverDemand_selected _ _ _ _ hmh
            simp only [addAll, selected, beq_self_eq_true, ↓reduceIte, subMask_bump, List.mem_map]
            refine ⟨cs',ih (c :: rest) cs' (by simpa using hlen)
              (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hsort_opts hc_pair.2
              (fun x hx => hbound x (List.mem_cons_of_mem _ hx)),rfl⟩
          · right
            have hmem' : ∀ x ∈ c :: cs',x ∈ rest:=by
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hc_rest
              · have hx_in:=hmem x (List.mem_cons_of_mem _ hx)
                simp only [List.mem_cons] at hx_in
                rcases hx_in with rfl | hxr
                · have h1:=ho_pair.1 c hc_rest; have h2:=hc_pair.1 x hx
                  have heq : x=c:=by omega
                  subst heq; exact hc_rest
                · exact hxr
            exact iho ho_pair.2 hmem'
private def sortNat (xs : List Nat) := xs.insertionSort (· ≤ ·)

private theorem sortNat_perm (xs : List Nat) : (sortNat xs).Perm xs :=
  List.perm_insertionSort _ xs

private theorem sortNat_pairwise (xs : List Nat) : (sortNat xs).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ xs

private def sortedThrees (b : List Nat) : List Nat :=
  sortNat (((inds b).filter (fun p => p.2==3)).map Prod.fst)
private def sortedFours (b : List Nat) : List Nat :=
  sortNat (((inds b).filter (fun p => p.2==4)).map Prod.fst)
private theorem root_split_base {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (B : Finset V) (small : Small G B 6) (r : V) (hr : r ∈ B)
    (hrest_c : (B \ insert r (B.filter (G.Adj r))).card=11) :
    let N:=B.filter (G.Adj r)
    let rest:=B \ insert r N
    (∃ base0 : List V,base0.Nodup∧base0.toFinset=rest∧encode G base0 ∈ levels norm2 5 11 4) ∧
    (∀ (base_l : List V),base_l.Nodup→base_l.toFinset=rest →
      ∀ u ∈ N,sizeAt G base_l u+1=(B.filter (G.Adj u)).card) ∧
    (∀ (front base : List V),front.Nodup→base.Nodup→front.toFinset=N→base.toFinset=rest →
      (r :: front++base).Nodup∧(r :: front++base).toFinset=B ∧
      (∀ u ∈ front,G.Adj r u)∧(∀ z ∈ base,¬ G.Adj r z) ∧
      Gᶜ.IsClique (front.toFinset : Set V) ∧
      (2*edges_ (encode G base)+2*(∑ u ∈ N,(B.filter (G.Adj u)).card) =
        ∑ z ∈ B,(B.filter (G.Adj z)).card)):=by
  classical
  intro N rest
  have hNr : r∉N:=by simp [N]
  have hr_not_rest : r∉rest:=by simp [rest]
  have hrest_sub : rest⊆B:=sdiff_subset
  have hbase_nadj : ∀ z ∈ rest,¬ G.Adj r z:=fun z hz ha =>
    (mem_sdiff.mp hz).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,ha⟩))
  have no5 : Small G rest 5:=by
    intro S hS hI
    have rn : r∉S:=fun h => hr_not_rest (hS h)
    have indep : Gᶜ.IsClique (insert r S : Finset V):=by
      rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
      exact ⟨hI,fun z hz => ⟨fun e => rn (e ▸ hz),hbase_nadj z (hS hz)⟩⟩
    have hh:=small (insert r S) (insert_subset hr (hS.trans hrest_sub)) indep
    rw [card_insert_of_notMem rn] at hh; omega
  have hcnt : ∀ (base_l : List V),base_l.Nodup→base_l.toFinset=rest →
      ∀ u ∈ N,sizeAt G base_l u+1=(B.filter (G.Adj u)).card:=by
    intro base_l hbnl hblset u huN
    have hru : G.Adj r u:=(mem_filter.mp huN).2
    have hsplit : B.filter (G.Adj u)=insert r (rest.filter (G.Adj u)):=by
      ext z; simp only [mem_filter,mem_insert,rest,N,mem_sdiff]
      constructor
      · intro ⟨hzB,huz⟩
        by_cases hzr : z=r
        · exact Or.inl hzr
        · refine Or.inr ⟨⟨hzB,?_⟩,huz⟩
          intro hmem; rcases hmem with rfl | ⟨_,hrz⟩
          · exact hzr rfl
          · exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hru,hrz,huz⟩)
      · rintro (rfl | ⟨⟨hzB,_⟩,huz⟩)
        · exact ⟨hr,hru.symm⟩
        · exact ⟨hzB,huz⟩
    have hr_not : r∉rest.filter (G.Adj u):=fun h => hr_not_rest (mem_filter.mp h).1
    rw [hsplit,card_insert_of_notMem hr_not,sizeAt_finset G hbnl,hblset]
  refine ⟨?_,hcnt,?_⟩
  · obtain ⟨base0,hbn0,hb_set0,hblvl0⟩:=levels_complete G ht norm2 (norm2_real G) 5 rest 4 no5 (by
      rintro ⟨z,hz⟩
      have mm:=no5 (rest.filter (G.Adj z)) (Finset.filter_subset ..) (neighbors_small G ht rest z)
      exact ⟨z,hz,by omega⟩)
    rw [hrest_c] at hblvl0
    exact ⟨base0,hbn0,hb_set0,hblvl0⟩
  · intro front base hfn hbn hf_set hb_set
    have ha : ∀ u ∈ front,G.Adj r u:=fun u hu => (mem_filter.mp (hf_set ▸ List.mem_toFinset.mpr hu)).2
    have hnot : ∀ z ∈ base,¬ G.Adj r z:=fun z hz => hbase_nadj z (hb_set ▸ List.mem_toFinset.mpr hz)
    have hnodup : (r :: front++base).Nodup:=by
      apply List.nodup_cons.mpr
      refine ⟨?_,List.nodup_append.mpr ⟨hfn,hbn,fun u hu z hz e => hnot z hz (e ▸ ha u hu)⟩⟩
      change r∉front++base; rw [List.mem_append,not_or]
      exact ⟨fun h => hNr (hf_set ▸ List.mem_toFinset.mpr h),fun h => hr_not_rest (hb_set ▸ List.mem_toFinset.mpr h)⟩
    have hcover : (r :: front++base).toFinset=B:=by
      ext z; simp only [List.toFinset_cons,List.toFinset_append,mem_insert,mem_union,hf_set,hb_set,rest,N,mem_sdiff,mem_filter]
      by_cases hzr : z=r
      · subst hzr; simp [hr]
      · by_cases hzB : z ∈ B
        · by_cases hrz : G.Adj r z <;> simp [hzr,hzB,hrz]
        · simp [hzr,hzB]
    have hfi : Gᶜ.IsClique (front.toFinset : Set V):=by
      rw [G.isClique_compl]; intro a ha' b' hb' hab
      exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha a (List.mem_toFinset.mp ha')) (ha b' (List.mem_toFinset.mp hb')) hab
    refine ⟨hnodup,hcover,ha,hnot,hfi,?_⟩
    let cs:=contactsOf G base front
    have henc : encode G (r :: front++base)=attach cs (encode G base):=root_encoding G r front base ha hnot ht
    have hsum_vs : (degrees (encode G (r :: front++base))).sum=∑ z ∈ B,(B.filter (G.Adj z)).card:=by
      have eq : degrees (encode G (r :: front++base))=(r :: front++base).map (fun z => (B.filter (G.Adj z)).card):=by
        rw [degrees_encode]; apply List.map_congr_left; intro z _; rw [sizeAt_finset G hnodup,hcover]
      rw [eq,← List.sum_toFinset _ hnodup,hcover]
    have hen:=energy (encode G (r :: front++base))
    rw [hsum_vs,henc] at hen
    have hea:=edges_attached cs (encode G base)
    have hfl : cs.length=N.card:=by simp [cs,contactsOf,← List.toFinset_card_of_nodup hfn,hf_set]
    have hsum_cs : (cs.map (countBits (encode G base).length)).sum+N.card=∑ u ∈ N,(B.filter (G.Adj u)).card:=by
      have hmap : cs.map (countBits (encode G base).length)=front.map (fun u => sizeAt G base u):=by
        simp only [cs,contactsOf,List.map_map]; apply List.map_congr_left; intro u _
        simp only [Function.comp_def,encode_length,count_map]; rfl
      rw [hmap,← List.sum_toFinset _ hfn,hf_set]
      have hadd1:=sum_congr (s₁:=N) (s₂:=N) rfl (fun u hu => hcnt base hbn hb_set u hu)
      rw [sum_add_distrib] at hadd1; simp only [sum_const,smul_eq_mul,mul_one] at hadd1
      exact hadd1
    omega
private def R11_0 : List Nat:=[3,128,146,3,2,6,3,2,2,1,0]
private def R11_1 : List Nat:=[3,64,140,3,2,6,3,2,2,1,0]
private def R11_2 : List Nat:=[3,192,144,3,2,6,3,2,2,1,0]
private def R11_3 : List Nat:=[3,192,130,3,2,6,3,2,2,1,0]
private def R11_4 : List Nat:=[3,132,129,3,2,6,3,2,2,1,0]
private def R11_5 : List Nat:=[3,68,136,3,2,6,3,2,2,1,0]
private def reps11_16 : List (List Nat):=[R11_0,R11_1,R11_2,R11_3,R11_4,R11_5]
private def moves11_16 : List (List Nat × List Nat):=[([3,128,146,3,2,6,3,2,2,1,0],[]),([3,128,145,3,2,6,3,2,2,1,0],nibbles 2 0x35),([3,64,140,3,2,6,3,2,2,1,0],[]),([3,192,144,3,2,6,3,2,2,1,0],[]),([3,192,136,3,2,6,3,2,2,1,0],nibbles 20 0x2346789123780126715),([3,192,132,3,2,6,3,2,2,1,0],nibbles 18 0x234678912378012671),([3,192,130,3,2,6,3,2,2,1,0],[]),([3,192,129,3,2,6,3,2,2,1,0],nibbles 2 0x35),([3,32,76,3,2,6,3,2,2,1,0],nibbles 2 0x79),([3,16,50,3,2,6,3,2,2,1,0],nibbles 24 0x456789345678456734564534),([3,144,144,3,2,6,3,2,2,1,0],nibbles 17 0x2346891237801265),([3,8,49,3,2,6,3,2,2,1,0],nibbles 26 0x45678934567845673456345343),([3,136,144,3,2,6,3,2,2,1,0],nibbles 15 0x234689123780126),([3,24,48,3,2,6,3,2,2,1,0],nibbles 33 0x456789345678456734562451340231201),([3,4,137,3,2,6,3,2,2,1,0],nibbles 26 0x45678934567845673456345343),([3,4,73,3,2,6,3,2,2,1,0],nibbles 28 0x3456789345678345673456345343),([3,132,144,3,2,6,3,2,2,1,0],nibbles 3 0x179),([3,132,129,3,2,6,3,2,2,1,0],[]),([3,68,136,3,2,6,3,2,2,1,0],[]),([3,196,128,3,2,6,3,2,2,1,0],nibbles 3 0x179),([3,36,72,3,2,6,3,2,2,1,0],nibbles 2 0x79),([3,12,129,3,2,6,3,2,2,1,0],nibbles 26 0x45678934567845673456345343),([3,12,65,3,2,6,3,2,2,1,0],nibbles 28 0x3456789345678345673456345343),([3,12,33,3,2,6,3,2,2,1,0],nibbles 30 0x12345678901234567801234567146),([3,12,17,3,2,6,3,2,2,1,0],nibbles 28 0x1234567890123456780123457146),([3,12,9,3,2,6,3,2,2,1,0],nibbles 26 0x45678934567845673456345343),([3,2,134,3,2,6,3,2,2,1,0],nibbles 24 0x456789345678456734564534),([3,2,70,3,2,6,3,2,2,1,0],nibbles 26 0x34567893456783456734564534),([3,130,144,3,2,6,3,2,2,1,0],nibbles 5 0x13579),([3,130,130,3,2,6,3,2,2,1,0],nibbles 2 0x35),([3,66,132,3,2,6,3,2,2,1,0],nibbles 2 0x35),([3,194,128,3,2,6,3,2,2,1,0],nibbles 5 0x13579),([3,34,68,3,2,6,3,2,2,1,0],nibbles 4 0x3579),([3,18,130,3,2,6,3,2,2,1,0],nibbles 24 0x456789345678456734564534),([3,18,66,3,2,6,3,2,2,1,0],nibbles 26 0x34567893456783456734564534),([3,18,34,3,2,6,3,2,2,1,0],nibbles 32 0x1234567890123456780123456714635),([3,18,18,3,2,6,3,2,2,1,0],nibbles 30 0x123456789012345678012345714635),([3,128,144,3,12,9,3,2,2,1,0],nibbles 15 0x23456783765432),([3,64,136,3,12,9,3,2,2,1,0],nibbles 14 0x2345685765432),([3,192,128,3,12,9,3,2,2,1,0],nibbles 20 0x23467891236780126716),([3,8,9,3,12,9,3,2,2,1,0],nibbles 31 0x345678934567834567345634523423),([3,4,17,3,12,9,3,2,2,1,0],nibbles 28 0x345678945678345674563453423),([3,2,6,3,12,9,3,2,2,1,0],nibbles 27 0x12345678912345678012345674)]
private def R11_15 : List Nat:=[3,128,144,3,2,6,3,2,2,1,0]
private def moves11_15 : List (List Nat × List Nat):=[([3,128,144,3,2,6,3,2,2,1,0],[]),([3,192,128,3,2,6,3,2,2,1,0],nibbles 3 0x179),([3,4,9,3,2,6,3,2,2,1,0],nibbles 26 0x45678934567845673456345343),([3,2,6,3,2,6,3,2,2,1,0],nibbles 24 0x456789345678456734564534)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem all_11_covered : (levelsBelow 5 11 4 16).all (fun b =>
    (decide (edges_ b ≠ 16) || moves11_16.any (fun p => p.1 == b)) &&
    (decide (edges_ b ≠ 15) || moves11_15.any (fun p => p.1 == b))) = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem moves11_16_valid :
    moves11_16.all (fun p => decide (relabel p.2 p.1 ∈ reps11_16))=true:=by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_rep0_ok :
    (coversFrom 4 (sortedThrees R11_0) (degrees R11_0) (List.replicate 11 4)).all
      (fun cs => !okContacts 6 (inds R11_0) cs||decide (cs ∈ ([[73,266,529,1058]] : List (List Nat))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_rep1_ok :
    (coversFrom 4 (sortedThrees R11_1) (degrees R11_1) (List.replicate 11 4)).all
      (fun cs => !okContacts 6 (inds R11_1) cs)=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_rep2_ok :
    (coversFrom 4 (sortedThrees R11_2) (degrees R11_2) (List.replicate 11 4)).all
      (fun cs => !okContacts 6 (inds R11_2) cs)=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_rep3_ok :
    (coversFrom 4 (sortedThrees R11_3) (degrees R11_3) (List.replicate 11 4)).all
      (fun cs => !okContacts 6 (inds R11_3) cs)=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_rep4_ok :
    (coversFrom 4 (sortedThrees R11_4) (degrees R11_4) (List.replicate 11 4)).all
      (fun cs => !okContacts 6 (inds R11_4) cs)=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_rep5_ok :
    (coversFrom 4 (sortedThrees R11_5) (degrees R11_5) (List.replicate 11 4)).all
      (fun cs => !okContacts 6 (inds R11_5) cs||decide (cs ∈ ([[14,521,560,1153],[49,518,521,1160],[138,521,548,1041]] : List (List Nat))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_3ext_0_0 :
    let g:=attach [73,266,529,1058] R11_0
    weightCheckBudget g ((fives g).map (fun s => (s,1))) 7 3 8 46=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_3ext_5_0 :
    let g:=attach [14,521,560,1153] R11_5
    weightCheckBudget g ((fives g).map (fun s => (s,1))) 7 3 8 46=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_3ext_5_1 :
    let g:=attach [49,518,521,1160] R11_5
    weightCheckBudget g ((fives g).map (fun s => (s,1))) 7 3 8 46=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem reg4_3ext_5_2 :
    let g:=attach [138,521,548,1041] R11_5
    weightCheckBudget g ((fives g).map (fun s => (s,1))) 7 3 8 46=true:=by decide +kernel
private theorem rep11_16_has_3cert (b : List Nat) (hb : b ∈ reps11_16) (cs : List Nat)
    (hcov : cs ∈ coversFrom 4 (sortedThrees b) (degrees b) (List.replicate 11 4))
    (hok : okContacts 6 (inds b) cs=true) :
    let g:=attach cs b
    weightCheckBudget g ((fives g).map (fun s => (s,1))) 7 3 8 46=true:=by
  simp only [reps11_16,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · have h:=List.all_eq_true.mp reg4_rep0_ok cs hcov
    simp only [hok,Bool.not_true,Bool.false_or,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact reg4_3ext_0_0
  · have h:=List.all_eq_true.mp reg4_rep1_ok cs hcov; simp [hok] at h
  · have h:=List.all_eq_true.mp reg4_rep2_ok cs hcov; simp [hok] at h
  · have h:=List.all_eq_true.mp reg4_rep3_ok cs hcov; simp [hok] at h
  · have h:=List.all_eq_true.mp reg4_rep4_ok cs hcov; simp [hok] at h
  · have h:=List.all_eq_true.mp reg4_rep5_ok cs hcov
    simp only [hok,Bool.not_true,Bool.false_or,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact reg4_3ext_5_0
    · exact reg4_3ext_5_1
    · exact reg4_3ext_5_2
private theorem four_reg_16_has_3cert {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (B : Finset V) (bc : B.card=16) (small : Small G B 6)
    (hreg : ∀ x ∈ B,(B.filter (G.Adj x)).card=4) :
    ∃ base : List V,base.Nodup∧base.toFinset=B ∧
      weightCheckBudget (encode G base) ((fives (encode G base)).map (fun s => (s,1))) 7 3 8 46=true:=by
  classical
  obtain ⟨r,hr⟩:=card_pos.mp (show 0 < B.card by omega)
  let N:=B.filter (G.Adj r)
  let rest:=B \ insert r N
  have hNc : N.card=4:=hreg r hr
  have hrest_c : rest.card=11:=by
    have hh:=card_sdiff_add_card_eq_card (insert_subset hr (Finset.filter_subset (G.Adj r) B))
    rw [card_insert_of_notMem (by simp [N])] at hh; change rest.card+(N.card+1)=B.card at hh; omega
  obtain ⟨⟨base0,hbn0,hb_set0,hblvl0⟩,hcnt,hfb⟩:=root_split_base G ht B small r hr hrest_c
  obtain ⟨front0,hfn0,hf_set0,_⟩:=sorted_neigh G N base0
  obtain ⟨_,_,_,_,_,he_eq0⟩:=hfb front0 base0 hfn0 hbn0 hf_set0 hb_set0
  have he_b0 : edges_ (encode G base0)=16:=by
    change 2*edges_ (encode G base0)+2*(∑ u ∈ N,(B.filter (G.Adj u)).card)=∑ z ∈ B,(B.filter (G.Adj z)).card at he_eq0
    have hB64 : (∑ z ∈ B,(B.filter (G.Adj z)).card)=64:=by
      calc _=∑ _z ∈ B,4:=sum_congr rfl hreg
        _=64:=by simp [bc]
    have hN16 : (∑ u ∈ N,(B.filter (G.Adj u)).card)=16:=by
      calc _=∑ _u ∈ N,4:=sum_congr rfl (fun u hu => hreg u (Finset.filter_subset _ _ hu))
        _=16:=by simp [hNc]
    omega
  have hcov_m := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_11_covered (encode G base0)
      (levelsBelow_complete hblvl0 (show edges_ (encode G base0) ≤ 16 by omega)))).1
  simp only [Bool.or_eq_true,decide_eq_true_eq,he_b0,ne_eq,not_true_eq_false,false_or] at hcov_m
  obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp hcov_m
  have hp_rep : relabel p.2 (encode G base0) ∈ reps11_16:=by
    rw [← beq_iff_eq.mp hp_eq]; exact of_decide_eq_true (List.all_eq_true.mp moves11_16_valid p hp_mem)
  obtain ⟨base,hperm,hbase_enc⟩:=relabel_real G p.2 base0
  have hbn : base.Nodup:=hperm.nodup_iff.mpr hbn0
  have hb_set : base.toFinset=rest:=by rw [show rest=base0.toFinset from hb_set0.symm]; ext z; exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
  have hbl : base.length=11:=by rw [← List.toFinset_card_of_nodup hbn,hb_set,hrest_c]
  have hbrep : encode G base ∈ reps11_16:=by rwa [hbase_enc]
  obtain ⟨front,hfn,hf_set,hsorted⟩:=sorted_neigh G N base
  obtain ⟨hnodup,hcover,ha,hnot,hfront_ind,_⟩:=hfb front base hfn hbn hf_set hb_set
  have hfl : front.length=4:=by rw [← List.toFinset_card_of_nodup hfn,hf_set,hNc]
  let vs:=r :: front++base
  let b:=encode G base
  let cs:=contactsOf G base front
  have henc : encode G vs=attach cs b:=root_encoding G r front base ha hnot ht
  have hcs_len : cs.length=4:=by simp [cs,contactsOf,hfl]
  have hdeg_vs : degrees (encode G vs)=List.replicate 16 4:=by
    rw [degrees_encode]; apply List.eq_replicate_iff.mpr
    refine ⟨by simp [vs,hfl,hbl],fun d hd => ?_⟩
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hd
    rw [sizeAt_finset G hnodup,hcover]; exact hreg x (hcover ▸ List.mem_toFinset.mpr hx)
  have hadd : addAll cs (degrees b)=List.replicate 11 4:=by
    have hd:=degrees_attach_drop cs b; rw [← henc,hdeg_vs,hcs_len] at hd; simpa using hd.symm
  have hcs_in_opts : ∀ c ∈ cs,c ∈ sortedThrees b:=by
    intro c hc; obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hc
    let S:=base.toFinset.filter (G.Adj x)
    have hxN : x ∈ N:=hf_set ▸ List.mem_toFinset.mpr hx
    have hSc : S.card=3:=by
      have hc1:=hcnt base hbn hb_set x hxN; have hr1:=hreg x (Finset.filter_subset _ _ hxN)
      rw [sizeAt_finset G hbn] at hc1; dsimp only [S]; omega
    have hind:=inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    rw [show bits (base.map fun y => decide (G.Adj x y))=mark base S from row_mark G base x]
    apply (sortNat_perm _).mem_iff.mpr; apply List.mem_map.mpr
    exact ⟨(mark base S,3),List.mem_filter.mpr ⟨by simpa [hSc] using hind,by simp⟩,rfl⟩
  have hcs_cov : cs ∈ coversFrom 4 (sortedThrees b) (degrees b) (List.replicate 11 4):=by
    rw [← hadd]
    refine coversFrom_complete 4 (sortedThrees b) (degrees b) cs hcs_len hcs_in_opts (sortNat_pairwise _) hsorted ?_
    intro c hc; obtain ⟨x,_,rfl⟩:=List.mem_map.mp hc
    rw [degrees_length,encode_length]; simpa [List.length_map] using bits_lt (base.map fun y => decide (G.Adj x y))
  have hok : okContacts 6 (inds b) cs=true :=
    ok_contacts G B 6 small front base (List.nodup_cons.mp hnodup).2 (by
      intro x hx; rw [← hcover]; simp only [List.cons_append,List.toFinset_cons,mem_insert]; exact Or.inr hx) hfront_ind
  exact ⟨vs,hnodup,hcover,by rw [henc]; exact rep11_16_has_3cert b hbrep cs hcs_cov hok⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem moves11_15_valid :
    moves11_15.all (fun p => decide (relabel p.2 p.1=R11_15))=true:=by
  decide +kernel
private def M33_0 : List Nat:=[15,584,2116,540,1074,3,128,144,3,2,6,3,2,2,1,0]
private def M33_1 : List Nat:=[15,584,2116,2116,270,3,128,146,3,2,6,3,2,2,1,0]
private def M33_2 : List Nat:=[15,584,1064,2116,561,3,128,146,3,2,6,3,2,2,1,0]
private def M33_3 : List Nat:=[15,584,1064,1058,1122,3,128,146,3,2,6,3,2,2,1,0]
private def M33_4 : List Nat:=[15,584,1064,2116,785,3,128,146,3,2,6,3,2,2,1,0]
private def M33_5 : List Nat:=[15,1104,2084,2082,550,3,68,136,3,2,6,3,2,2,1,0]
private def reps_m33 : List (List Nat):=[M33_0,M33_1,M33_2,M33_3,M33_4,M33_5]
private def moves33_A : List (List Nat × List Nat):=[([270,1074,73,529],nibbles 4 0x2312),([270,1097,50,529],nibbles 23 0xdecbcd789a6785678323123),([278,1073,74,521],nibbles 21 0xdecbcd789678567323123),([278,1098,49,521],nibbles 6 0xa82312),([777,1073,22,74],nibbles 19 0xdcba98789abcd523123),([777,1098,22,49],nibbles 24 0xdecabcd8789a678567832312),([785,1074,14,73],nibbles 22 0xdecabcd878967856732312),([785,1097,14,50],nibbles 21 0xdcbab989789abcd523123)]
private def moves33_B_0 : List (List Nat × List Nat):=[([270,73,529,1058],nibbles 3 0x321),([1097,14,50,769],nibbles 48 0xeca8789abcd6789abcde56789abcd4345623451234501234),([1074,73,266,529],nibbles 55 0xdecdebcdeabcde989abcde78956434523456123456789abcd012345),([1097,50,266,529],nibbles 53 0xecdeb789abcde6789ab56789abc45678932345678912301234567),([561,73,266,1058],nibbles 3 0x321),([1122,73,266,529],nibbles 3 0x321),([394,73,529,1058],nibbles 55 0xdecdebcdeabcde989abcde78956434562345123456789abcd012345),([785,73,266,1058],nibbles 3 0x321),([1097,50,266,769],nibbles 75 0xecdbab9abcd89abc789a6789abcde56789a456789abc323456789ab1234567890123456789a),([585,266,529,1058],nibbles 84 0xedecdebcdeabc9abcde89abc7896789abc56789abc43456789abc23456789a123456789ab0123456789a),([1097,266,529,1058],nibbles 54 0xecdeb9789abcde6789ab56789abc43456789234567891201234567)]
private def moves33_B_5 : List (List Nat × List Nat):=[([561,14,521,1153],nibbles 61 0xecdbab9abc89ab789abc678956789ab45673456789abc2312345678012345),([1161,49,518,521],nibbles 76 0xecdbabc9abcde89abcde789abc678956789abcd45673456789ab234123456789abcde0123456),([550,138,521,1041],nibbles 3 0x321),([1162,49,518,521],nibbles 20 0xa8645634562341201234),([142,521,548,1041],nibbles 29 0xdecdbcdeabcd9abcde89abcd63212),([564,14,521,1153],nibbles 45 0xdecdbcdeabcde9abcde89abcde6456345234123401234),([526,49,521,1160],nibbles 56 0xecbc9abc8789abc678956789ab43456789abc2345612345678012345),([1161,14,521,560],nibbles 82 0xecdbabc9abcde89abcd789abc6789abc56789abc456789a3456789abc2345123456789ab0123456789),([564,138,521,1041],nibbles 21 0xecdebc789678567323123),([1169,14,521,560],nibbles 34 0xecdeabc864567893456789231201234567),([550,49,521,1160],nibbles 76 0xecdbcab9abcde89abcde789abc678956789abcd43456723456789ab123456789abcde0123456),([1073,138,521,548],nibbles 38 0xdecdbcdabcde9abc89abcd7896789567323123),([585,14,560,1153],nibbles 45 0xdecdbcdeabcde9abcde89abcde4345623456123401234),([585,49,518,1160],nibbles 18 0xa84345623451201234),([585,138,548,1041],nibbles 56 0xdecdbcdabcde9abcd89abcde7896789a567843456234512345601234),([142,521,560,1153],nibbles 61 0xecdba9abc89ab789abc678956789ab43456723456789abc12345678012345),([1169,138,521,548],nibbles 44 0xdecbcdeabc9abc89a789abcde6789abc56789abcd321),([777,14,560,1153],nibbles 45 0xdecdbcdeabcde9abcde89abcde4345623456123401234),([777,49,518,1160],nibbles 18 0xa84345623451201234),([777,138,548,1041],nibbles 64 0xdecbcdeabc9abcd89ab789abcde6789abcd56789abcde4345623451234501234),([526,521,560,1153],nibbles 69 0xecbcde9abcd89a789abc678956789abcd43456789ab23456123456789abcde0123456),([561,518,521,1160],nibbles 75 0xebcde9abcde89a789abc6789abc56789abc43456789abc23456789123456789ab0123456789),([1073,518,521,1160],nibbles 69 0xecdebab9abc89ab789abcde6789ab56789abc4345678923456789a123456012345678),([1162,521,548,1041],nibbles 37 0xdecbcd9789abcd6789abcde56789abcd32123)]
private theorem m33_0_ok : weightCheckBudget M33_0 (unpackW M33_0 0x110211120100121111111111001125101011101311311020003302002102051030203111) 10 3 7 54=true:=by decide +kernel
private theorem m33_1_ok : weightCheckBudget M33_1 ((fives M33_1).map (fun s => (s,1))) 11 3 7 50=true:=by decide +kernel
private theorem m33_2_ok : weightCheckBudget M33_2 ((fives M33_2).map (fun s => (s,1))) 10 3 7 48=true:=by decide +kernel
private theorem m33_3_ok : weightCheckBudget M33_3 ((fives M33_3).map (fun s => (s,1))) 9 3 7 46=true:=by decide +kernel
private theorem m33_4_ok : weightCheckBudget M33_4 ((fives M33_4).map (fun s => (s,1))) 10 3 7 48=true:=by decide +kernel
private theorem m33_5_ok : weightCheckBudget M33_5 ((fives M33_5).map (fun s => (s,1))) 10 3 7 48=true:=by decide +kernel
private theorem m33_has_3cert (g : List Nat) (hg : g ∈ reps_m33) :
    ∃ W c lo,weightCheckBudget g W c 3 7 lo=true:=by
  simp only [reps_m33,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨unpackW M33_0 0x110211120100121111111111001125101011101311311020003302002102051030203111,10,54,m33_0_ok⟩
  · exact ⟨(fives M33_1).map (fun s => (s,1)),11,50,m33_1_ok⟩
  · exact ⟨(fives M33_2).map (fun s => (s,1)),10,48,m33_2_ok⟩
  · exact ⟨(fives M33_3).map (fun s => (s,1)),9,46,m33_3_ok⟩
  · exact ⟨(fives M33_4).map (fun s => (s,1)),10,48,m33_4_ok⟩
  · exact ⟨(fives M33_5).map (fun s => (s,1)),10,48,m33_5_ok⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem m33_caseA_ok :
    (sortedFours R11_15).all (fun c3 =>
      (sortedFours R11_15).all (fun c4 =>
        if !Nat.ble c3 c4 then true else
        match subMask c3 (List.replicate 11 4) with
        | none => true
        | some t1 =>
          match subMask c4 t1 with
          | none => true
          | some t2 =>
            (coversFrom 2 (sortedThrees R11_15) (degrees R11_15) t2).all (fun cs2 =>
              !okContacts 6 (inds R11_15) (c3 :: c4 :: cs2) ||
              moves33_A.any (fun p => p.1==(c3 :: c4 :: cs2)))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem moves33_A_valid :
    moves33_A.all (fun p => decide (relabel p.2 (attach p.1 R11_15) ∈ reps_m33))=true:=by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem m33_caseB_rep0_ok :
    (List.range 11).all (fun yi =>
      let tgt:=(List.replicate 11 4).set yi 5
      (sortedFours R11_0).all (fun c4 =>
        match subMask c4 tgt with
        | none => true
        | some tgt' =>
          (coversFrom 3 (sortedThrees R11_0) (degrees R11_0) tgt').all (fun cs3 =>
            !okContacts 6 (inds R11_0) (c4 :: cs3)||moves33_B_0.any (fun p => p.1==(c4 :: cs3)))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem moves33_B_0_valid :
    moves33_B_0.all (fun p => decide (relabel p.2 (attach p.1 R11_0) ∈ reps_m33))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem m33_caseB_rep1_ok :
    (List.range 11).all (fun yi =>
      let tgt:=(List.replicate 11 4).set yi 5
      (sortedFours R11_1).all (fun c4 =>
        match subMask c4 tgt with
        | none => true
        | some tgt' =>
          (coversFrom 3 (sortedThrees R11_1) (degrees R11_1) tgt').all (fun cs3 =>
            !okContacts 6 (inds R11_1) (c4 :: cs3))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem m33_caseB_rep2_ok :
    (List.range 11).all (fun yi =>
      let tgt:=(List.replicate 11 4).set yi 5
      (sortedFours R11_2).all (fun c4 =>
        match subMask c4 tgt with
        | none => true
        | some tgt' =>
          (coversFrom 3 (sortedThrees R11_2) (degrees R11_2) tgt').all (fun cs3 =>
            !okContacts 6 (inds R11_2) (c4 :: cs3))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem m33_caseB_rep3_ok :
    (List.range 11).all (fun yi =>
      let tgt:=(List.replicate 11 4).set yi 5
      (sortedFours R11_3).all (fun c4 =>
        match subMask c4 tgt with
        | none => true
        | some tgt' =>
          (coversFrom 3 (sortedThrees R11_3) (degrees R11_3) tgt').all (fun cs3 =>
            !okContacts 6 (inds R11_3) (c4 :: cs3))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem m33_caseB_rep4_ok :
    (List.range 11).all (fun yi =>
      let tgt:=(List.replicate 11 4).set yi 5
      (sortedFours R11_4).all (fun c4 =>
        match subMask c4 tgt with
        | none => true
        | some tgt' =>
          (coversFrom 3 (sortedThrees R11_4) (degrees R11_4) tgt').all (fun cs3 =>
            !okContacts 6 (inds R11_4) (c4 :: cs3))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem m33_caseB_rep5_ok :
    (List.range 11).all (fun yi =>
      let tgt:=(List.replicate 11 4).set yi 5
      (sortedFours R11_5).all (fun c4 =>
        match subMask c4 tgt with
        | none => true
        | some tgt' =>
          (coversFrom 3 (sortedThrees R11_5) (degrees R11_5) tgt').all (fun cs3 =>
            !okContacts 6 (inds R11_5) (c4 :: cs3)||moves33_B_5.any (fun p => p.1==(c4 :: cs3)))))=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem moves33_B_5_valid :
    moves33_B_5.all (fun p => decide (relabel p.2 (attach p.1 R11_5) ∈ reps_m33))=true:=by decide +kernel
private theorem m33_caseB_has_moves (b : List Nat) (hb : b ∈ reps11_16) (yi : Nat) (hyi : yi < 11)
    (c4 : Nat) (hc4 : c4 ∈ sortedFours b) (tgt' : List Nat)
    (hsub : subMask c4 ((List.replicate 11 4).set yi 5)=some tgt')
    (cs3 : List Nat) (hcov : cs3 ∈ coversFrom 3 (sortedThrees b) (degrees b) tgt')
    (hok : okContacts 6 (inds b) (c4 :: cs3)=true) :
    ∃ mv : List Nat,relabel mv (attach (c4 :: cs3) b) ∈ reps_m33:=by
  simp only [reps11_16,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · have h1:=List.all_eq_true.mp m33_caseB_rep0_ok yi (List.mem_range.mpr hyi)
    have h2:=List.all_eq_true.mp h1 c4 hc4; rw [hsub] at h2
    have h3:=List.all_eq_true.mp h2 cs3 hcov
    simp only [hok,Bool.not_true,Bool.false_or] at h3
    obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp h3
    have hp1 : p.1=c4 :: cs3:=beq_iff_eq.mp hp_eq
    have hp_val:=of_decide_eq_true (List.all_eq_true.mp moves33_B_0_valid p hp_mem)
    rw [hp1] at hp_val; exact ⟨p.2,hp_val⟩
  · have h1:=List.all_eq_true.mp m33_caseB_rep1_ok yi (List.mem_range.mpr hyi)
    have h2:=List.all_eq_true.mp h1 c4 hc4; rw [hsub] at h2
    have h3:=List.all_eq_true.mp h2 cs3 hcov; simp [hok] at h3
  · have h1:=List.all_eq_true.mp m33_caseB_rep2_ok yi (List.mem_range.mpr hyi)
    have h2:=List.all_eq_true.mp h1 c4 hc4; rw [hsub] at h2
    have h3:=List.all_eq_true.mp h2 cs3 hcov; simp [hok] at h3
  · have h1:=List.all_eq_true.mp m33_caseB_rep3_ok yi (List.mem_range.mpr hyi)
    have h2:=List.all_eq_true.mp h1 c4 hc4; rw [hsub] at h2
    have h3:=List.all_eq_true.mp h2 cs3 hcov; simp [hok] at h3
  · have h1:=List.all_eq_true.mp m33_caseB_rep4_ok yi (List.mem_range.mpr hyi)
    have h2:=List.all_eq_true.mp h1 c4 hc4; rw [hsub] at h2
    have h3:=List.all_eq_true.mp h2 cs3 hcov; simp [hok] at h3
  · have h1:=List.all_eq_true.mp m33_caseB_rep5_ok yi (List.mem_range.mpr hyi)
    have h2:=List.all_eq_true.mp h1 c4 hc4; rw [hsub] at h2
    have h3:=List.all_eq_true.mp h2 cs3 hcov
    simp only [hok,Bool.not_true,Bool.false_or] at h3
    obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp h3
    have hp1 : p.1=c4 :: cs3:=beq_iff_eq.mp hp_eq
    have hp_val:=of_decide_eq_true (List.all_eq_true.mp moves33_B_5_valid p hp_mem)
    rw [hp1] at hp_val; exact ⟨p.2,hp_val⟩
private theorem mindeg4_16_33_has_3cert {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (B : Finset V) (bc : B.card=16) (small : Small G B 6)
    (hge4 : ∀ x ∈ B,4 ≤ (B.filter (G.Adj x)).card)
    (h66 : (∑ x ∈ B,(B.filter (G.Adj x)).card)=66) :
    ∃ (base : List V) (W : List (Nat × Nat)) (c lo : Nat),
      base.Nodup∧base.toFinset=B∧weightCheckBudget (encode G base) W c 3 7 lo=true:=by
  classical
  have hle5 : ∀ z ∈ B,(B.filter (G.Adj z)).card ≤ 5:=fun z _ => by
    have:=small (B.filter (G.Adj z)) (Finset.filter_subset ..) (neighbors_small G ht B z); omega
  let B5:=B.filter (fun z => (B.filter (G.Adj z)).card=5)
  have hB5c : B5.card=2:=by
    have h1 : ∀ z ∈ B,(B.filter (G.Adj z)).card=4+if (B.filter (G.Adj z)).card=5 then 1 else 0:=by
      intro z hz; have:=hge4 z hz; have:=hle5 z hz; split_ifs <;> omega
    have h2:=sum_congr (s₁:=B) (s₂:=B) rfl h1
    simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,bc] at h2
    change (∑ x ∈ B,(B.filter (G.Adj x)).card)=16*4+B5.card at h2; omega
  obtain ⟨x,y,hxy,hB5eq⟩:=card_eq_two.mp hB5c
  have hx5_m : x ∈ B5:=by rw [hB5eq]; simp
  have hy5_m : y ∈ B5:=by rw [hB5eq]; simp
  have hxB : x ∈ B:=(mem_filter.mp hx5_m).1
  have hyB : y ∈ B:=(mem_filter.mp hy5_m).1
  have hx5 : (B.filter (G.Adj x)).card=5:=(mem_filter.mp hx5_m).2
  have hy5 : (B.filter (G.Adj y)).card=5:=(mem_filter.mp hy5_m).2
  have hother4 : ∀ z ∈ B,z≠x→z≠y→(B.filter (G.Adj z)).card=4:=by
    intro z hz hzx hzy; have:=hge4 z hz; have:=hle5 z hz
    by_contra hne4; have hz5 : z ∈ B5:=mem_filter.mpr ⟨hz,by omega⟩
    rw [hB5eq] at hz5; simp [hzx,hzy] at hz5
  have herase_pos : 0 < ((B.filter (G.Adj x)).erase y).card:=by
    by_cases hym : y ∈ B.filter (G.Adj x)
    · rw [card_erase_of_mem hym,hx5]; omega
    · rw [Finset.erase_eq_of_notMem hym,hx5]; omega
  obtain ⟨r,hr_er⟩:=card_pos.mp herase_pos
  have hry_ne : r≠y:=(mem_erase.mp hr_er).1
  have hrB : r ∈ B:=(mem_filter.mp (mem_erase.mp hr_er).2).1
  have hxr : G.Adj x r:=(mem_filter.mp (mem_erase.mp hr_er).2).2
  have hr4 : (B.filter (G.Adj r)).card=4:=hother4 r hrB hxr.ne.symm hry_ne
  let N:=B.filter (G.Adj r)
  let rest:=B \ insert r N
  have hNB : N⊆B:=Finset.filter_subset ..
  have hNc : N.card=4:=hr4
  have hxN : x ∈ N:=mem_filter.mpr ⟨hxB,hxr.symm⟩
  have hrest_sub : rest⊆B:=sdiff_subset
  have hrest_c : rest.card=11:=by
    have hh:=card_sdiff_add_card_eq_card (insert_subset hrB hNB)
    rw [card_insert_of_notMem (by simp [N])] at hh; change rest.card+(N.card+1)=B.card at hh; omega
  obtain ⟨⟨base0,hbn0,hb_set0,hblvl0⟩,hcnt_N,hfb⟩:=root_split_base G ht B small r hrB hrest_c
  obtain ⟨front0,hfn0,hf_set0,_⟩:=sorted_neigh G N base0
  obtain ⟨_,_,_,_,_,he_eq0⟩:=hfb front0 base0 hfn0 hbn0 hf_set0 hb_set0
  by_cases hry : G.Adj r y
  · have hyN : y ∈ N:=mem_filter.mpr ⟨hyB,hry⟩
    have hNsum18 : (∑ u ∈ N,(B.filter (G.Adj u)).card)=18:=by
      have h1 : ∀ u ∈ N,(B.filter (G.Adj u)).card=4+(if u=x then 1 else 0)+(if u=y then 1 else 0):=by
        intro u hu
        by_cases hux : u=x
        · subst hux; simp [hxy,hx5]
        · by_cases huy : u=y
          · subst huy; simp [hxy.symm,hy5]
          · simp [hux,huy,hother4 u (hNB hu) hux huy]
      have h2:=sum_congr (s₁:=N) (s₂:=N) rfl h1
      simp only [sum_add_distrib,sum_const,smul_eq_mul,hNc,Finset.sum_ite_eq',hxN,hyN,↓reduceIte] at h2; omega
    have he_b0 : edges_ (encode G base0)=15:=by
      change 2*edges_ (encode G base0)+2*(∑ u ∈ N,(B.filter (G.Adj u)).card)=∑ z ∈ B,(B.filter (G.Adj z)).card at he_eq0
      omega
    have hcov_m := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_11_covered (encode G base0)
      (levelsBelow_complete hblvl0 (show edges_ (encode G base0) ≤ 16 by omega)))).2
    simp only [Bool.or_eq_true,decide_eq_true_eq,he_b0,ne_eq,not_true_eq_false,false_or] at hcov_m
    obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp hcov_m
    have hp_rep : relabel p.2 (encode G base0)=R11_15:=by
      rw [← beq_iff_eq.mp hp_eq]; exact of_decide_eq_true (List.all_eq_true.mp moves11_15_valid p hp_mem)
    obtain ⟨base,hperm,hbase_enc⟩:=relabel_real G p.2 base0
    have hbn : base.Nodup:=hperm.nodup_iff.mpr hbn0
    have hb_set : base.toFinset=rest:=by rw [show rest=base0.toFinset from hb_set0.symm]; ext z; exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
    have hbl : base.length=11:=by rw [← List.toFinset_card_of_nodup hbn,hb_set,hrest_c]
    have hb_eq : encode G base=R11_15:=hbase_enc.trans hp_rep
    let N2:=(N.erase x).erase y
    have hN2c : N2.card=2:=by rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hyN⟩),card_erase_of_mem hxN,hNc]
    obtain ⟨f4,hf4n,hf4_set,hf4_sort⟩:=sorted_neigh G ({x,y} : Finset V) base
    obtain ⟨f3,hf3n,hf3_set,hf3_sort⟩:=sorted_neigh G N2 base
    let front:=f4++f3
    have hdisj_f : Disjoint ({x,y} : Finset V) N2:=by
      rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [mem_insert,mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact (mem_erase.mp (mem_erase.mp hz2).2).1 rfl
      · exact (mem_erase.mp hz2).1 rfl
    have hun_f : ({x,y} : Finset V)∪N2=N:=by
      ext z; simp only [N2,mem_union,mem_insert,mem_singleton,mem_erase]
      constructor
      · rintro ((rfl | rfl) | ⟨_,_,hzN⟩); exact hxN; exact hyN; exact hzN
      · intro hzN
        by_cases hzx : z=x
        · exact Or.inl (Or.inl hzx)
        · by_cases hzy : z=y
          · exact Or.inl (Or.inr hzy)
          · exact Or.inr ⟨hzy,hzx,hzN⟩
    have hfn : front.Nodup:=List.nodup_append.mpr ⟨hf4n,hf3n,fun a ha b hb e =>
      Finset.disjoint_left.mp hdisj_f (hf4_set ▸ List.mem_toFinset.mpr ha) (e ▸ hf3_set ▸ List.mem_toFinset.mpr hb)⟩
    have hf_set : front.toFinset=N:=by rw [List.toFinset_append,hf4_set,hf3_set,hun_f]
    have hf4_len : f4.length=2:=by rw [← List.toFinset_card_of_nodup hf4n,hf4_set,card_pair hxy]
    have hf3_len : f3.length=2:=by rw [← List.toFinset_card_of_nodup hf3n,hf3_set,hN2c]
    have hfl : front.length=4:=by simp [front,hf4_len,hf3_len]
    obtain ⟨hnodup,hcover,ha,hnot,hfront_ind,_⟩:=hfb front base hfn hbn hf_set hb_set
    let vs:=r :: front++base
    let cs:=contactsOf G base front
    have henc : encode G vs=attach cs R11_15:=by rw [← hb_eq]; exact root_encoding G r front base ha hnot ht
    obtain ⟨v3,v4,hf4_eq⟩ : ∃ v3 v4,f4=[v3,v4]:=by
      cases f4 with | nil => simp at hf4_len | cons a t => cases t with | nil => simp at hf4_len | cons b t2 => cases t2 with | nil => exact ⟨a,b,rfl⟩ | cons _ _ => simp at hf4_len
    let c3:=bits (base.map fun z => decide (G.Adj v3 z))
    let c4:=bits (base.map fun z => decide (G.Adj v4 z))
    let cs2:=contactsOf G base f3
    have hcs_eq : cs=c3 :: c4 :: cs2:=by simp [cs,front,hf4_eq,contactsOf,c3,c4,cs2]
    have hc3_le_c4 : c3 ≤ c4:=by rw [hf4_eq] at hf4_sort; simp [contactsOf] at hf4_sort; exact hf4_sort
    have hf4_in_sort : ∀ v ∈ f4,bits (base.map fun z => decide (G.Adj v z)) ∈ sortedFours R11_15:=by
      intro v hv
      let S:=base.toFinset.filter (G.Adj v)
      have hv_in : v ∈ ({x,y} : Finset V):=hf4_set ▸ List.mem_toFinset.mpr hv
      have hvN : v ∈ N:=hun_f ▸ mem_union_left N2 hv_in
      have hv5 : (B.filter (G.Adj v)).card=5:=by
        simp only [mem_insert,mem_singleton] at hv_in
        rcases hv_in with rfl | rfl
        · exact hx5
        · exact hy5
      have hSc : S.card=4:=by have hc1:=hcnt_N base hbn hb_set v hvN; rw [sizeAt_finset G hbn] at hc1; dsimp only [S]; omega
      have hind:=inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ v)
      rw [hb_eq] at hind; rw [row_mark G base v]
      apply (sortNat_perm _).mem_iff.mpr; apply List.mem_map.mpr
      exact ⟨(mark base S,4),List.mem_filter.mpr ⟨by simpa [hSc] using hind,by simp⟩,rfl⟩
    have hc3_in : c3 ∈ sortedFours R11_15:=hf4_in_sort v3 (by rw [hf4_eq]; simp)
    have hc4_in : c4 ∈ sortedFours R11_15:=hf4_in_sort v4 (by rw [hf4_eq]; simp)
    have hdeg_drop : (degrees (encode G vs)).drop 5=List.replicate 11 4:=by
      rw [degrees_encode]
      have hdp : ((r :: front++base).map (sizeAt G vs)).drop 5=base.map (sizeAt G vs):=by
        rw [List.map_append,List.drop_append_of_le_length (by simp [hfl])]; simp [hfl]
      change ((r :: front++base).map (sizeAt G vs)).drop 5=_; rw [hdp]
      apply List.eq_replicate_iff.mpr; refine ⟨by simp [hbl],fun d hd => ?_⟩
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hd; rw [sizeAt_finset G hnodup,hcover]
      have hzR : z ∈ rest:=hb_set ▸ List.mem_toFinset.mpr hz
      exact hother4 z (hrest_sub hzR) (fun h => (mem_sdiff.mp hzR).2 (mem_insert_of_mem (h ▸ hxN)))
        (fun h => (mem_sdiff.mp hzR).2 (mem_insert_of_mem (h ▸ hyN)))
    have hadd : addAll cs (degrees R11_15)=List.replicate 11 4:=by
      have hd:=degrees_attach_drop cs R11_15
      rw [← henc,show cs.length+1=5 by simp [cs,contactsOf,hfl],hdeg_drop] at hd; exact hd.symm
    have hsub1 : subMask c3 (List.replicate 11 4)=some (bump c4 (addAll cs2 (degrees R11_15))):=by rw [← hadd,hcs_eq]; exact subMask_bump c3 _
    have hsub2 : subMask c4 (bump c4 (addAll cs2 (degrees R11_15)))=some (addAll cs2 (degrees R11_15)):=subMask_bump c4 _
    have hcs2_in : ∀ c ∈ cs2,c ∈ sortedThrees R11_15:=by
      intro c hc; obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hc
      let S:=base.toFinset.filter (G.Adj u)
      have huN2 : u ∈ N2:=hf3_set ▸ List.mem_toFinset.mpr hu
      have huN : u ∈ N:=hun_f ▸ mem_union_right _ huN2
      have hSc : S.card=3:=by
        have hc1:=hcnt_N base hbn hb_set u huN
        have h4:=hother4 u (hNB huN) (mem_erase.mp (mem_erase.mp huN2).2).1 (mem_erase.mp huN2).1
        rw [sizeAt_finset G hbn] at hc1; dsimp only [S]; omega
      have hind:=inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ u)
      rw [hb_eq] at hind; rw [row_mark G base u]
      apply (sortNat_perm _).mem_iff.mpr; apply List.mem_map.mpr
      exact ⟨(mark base S,3),List.mem_filter.mpr ⟨by simpa [hSc] using hind,by simp⟩,rfl⟩
    have hcs2_cov : cs2 ∈ coversFrom 2 (sortedThrees R11_15) (degrees R11_15) (addAll cs2 (degrees R11_15)):=by
      refine coversFrom_complete 2 (sortedThrees R11_15) (degrees R11_15) cs2 (by simp [cs2,contactsOf,hf3_len])
        hcs2_in (sortNat_pairwise _) hf3_sort ?_
      intro c hc; obtain ⟨u,_,rfl⟩:=List.mem_map.mp hc
      rw [degrees_length,← hb_eq,encode_length]; simpa [List.length_map] using bits_lt (base.map fun z => decide (G.Adj u z))
    have hok : okContacts 6 (inds R11_15) (c3 :: c4 :: cs2)=true:=by
      rw [← hcs_eq,← hb_eq]
      exact ok_contacts G B 6 small front base (List.nodup_cons.mp hnodup).2 (by
        intro z hz; rw [← hcover]; simp only [List.cons_append,List.toFinset_cons,mem_insert]; exact Or.inr hz) hfront_ind
    have hm1:=List.all_eq_true.mp m33_caseA_ok c3 hc3_in
    have hm2:=List.all_eq_true.mp hm1 c4 hc4_in
    have hble : Nat.ble c3 c4=true:=Nat.ble_eq.mpr hc3_le_c4
    simp only [hble,Bool.not_true,Bool.false_eq_true,↓reduceIte,hsub1,hsub2] at hm2
    have hm3:=List.all_eq_true.mp hm2 cs2 hcs2_cov
    simp only [hok,Bool.not_true,Bool.false_or] at hm3
    obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp hm3
    have hrep_m33 : relabel p.2 (encode G vs) ∈ reps_m33:=by
      rw [henc,hcs_eq,← beq_iff_eq.mp hp_eq]; exact of_decide_eq_true (List.all_eq_true.mp moves33_A_valid p hp_mem)
    obtain ⟨vs',hperm_vs,hvs_enc⟩:=relabel_real G p.2 vs
    obtain ⟨W,c,lo,hcert⟩:=m33_has_3cert (encode G vs') (by rwa [hvs_enc])
    refine ⟨vs',W,c,lo,hperm_vs.nodup_iff.mpr hnodup,?_,hcert⟩
    rw [← hcover]; ext z; exact List.mem_toFinset.trans (hperm_vs.mem_iff.trans List.mem_toFinset.symm)
  · have hy_notN : y∉N:=fun h => hry (mem_filter.mp h).2
    have hy_rest : y ∈ rest:=mem_sdiff.mpr ⟨hyB,by simp [hry_ne.symm,hy_notN]⟩
    have hNsum17 : (∑ u ∈ N,(B.filter (G.Adj u)).card)=17:=by
      have h1 : ∀ u ∈ N,(B.filter (G.Adj u)).card=4+(if u=x then 1 else 0):=by
        intro u hu
        by_cases hux : u=x
        · subst hux; simp [hx5]
        · simp [hux,hother4 u (hNB hu) hux (fun h => hy_notN (h ▸ hu))]
      have h2:=sum_congr (s₁:=N) (s₂:=N) rfl h1
      simp only [sum_add_distrib,sum_const,smul_eq_mul,hNc,Finset.sum_ite_eq',hxN,↓reduceIte] at h2; omega
    have he_b0 : edges_ (encode G base0)=16:=by
      change 2*edges_ (encode G base0)+2*(∑ u ∈ N,(B.filter (G.Adj u)).card)=∑ z ∈ B,(B.filter (G.Adj z)).card at he_eq0
      omega
    have hcov_m := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_11_covered (encode G base0)
      (levelsBelow_complete hblvl0 (show edges_ (encode G base0) ≤ 16 by omega)))).1
    simp only [Bool.or_eq_true,decide_eq_true_eq,he_b0,ne_eq,not_true_eq_false,false_or] at hcov_m
    obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp hcov_m
    have hp_rep : relabel p.2 (encode G base0) ∈ reps11_16:=by
      rw [← beq_iff_eq.mp hp_eq]; exact of_decide_eq_true (List.all_eq_true.mp moves11_16_valid p hp_mem)
    obtain ⟨base,hperm,hbase_enc⟩:=relabel_real G p.2 base0
    have hbn : base.Nodup:=hperm.nodup_iff.mpr hbn0
    have hb_set : base.toFinset=rest:=by rw [show rest=base0.toFinset from hb_set0.symm]; ext z; exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
    have hbl : base.length=11:=by rw [← List.toFinset_card_of_nodup hbn,hb_set,hrest_c]
    have hbrep : encode G base ∈ reps11_16:=by rwa [hbase_enc]
    obtain ⟨f3,hf3n,hf3_set,hf3_sort⟩:=sorted_neigh G (N.erase x) base
    let front:=x :: f3
    have hfn : front.Nodup:=List.nodup_cons.mpr ⟨fun h => (mem_erase.mp (hf3_set ▸ List.mem_toFinset.mpr h)).1 rfl,hf3n⟩
    have hf_set : front.toFinset=N:=by rw [List.toFinset_cons,hf3_set,Finset.insert_erase hxN]
    have hf3_len : f3.length=3:=by rw [← List.toFinset_card_of_nodup hf3n,hf3_set,card_erase_of_mem hxN,hNc]
    have hfl : front.length=4:=by simp [front,hf3_len]
    obtain ⟨hnodup,hcover,ha,hnot,hfront_ind,_⟩:=hfb front base hfn hbn hf_set hb_set
    let vs:=r :: front++base
    let b:=encode G base
    let c4:=bits (base.map fun z => decide (G.Adj x z))
    let cs3:=contactsOf G base f3
    let cs:=c4 :: cs3
    have henc : encode G vs=attach cs b:=root_encoding G r front base ha hnot ht
    obtain ⟨yi,hyi_lt,hyi_eq⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp (hb_set.symm ▸ hy_rest))
    have hyi : yi < 11:=by omega
    have hdeg_drop : (degrees (encode G vs)).drop 5=(List.replicate 11 4).set yi 5:=by
      rw [degrees_encode]
      have hdp : ((r :: front++base).map (sizeAt G vs)).drop 5=base.map (sizeAt G vs):=by
        rw [List.map_append,List.drop_append_of_le_length (by simp [hfl])]; simp [hfl]
      change ((r :: front++base).map (sizeAt G vs)).drop 5=_; rw [hdp]
      apply List.ext_getElem
      · simp [hbl]
      · intro i hi1 _; simp only [List.getElem_map]; rw [sizeAt_finset G hnodup,hcover]
        have hi_lt : i < base.length:=by simpa using hi1
        have hzR : base[i]'hi_lt ∈ rest:=hb_set ▸ List.mem_toFinset.mpr (List.getElem_mem hi_lt)
        have hzx : base[i]'hi_lt≠x:=fun h => (mem_sdiff.mp hzR).2 (mem_insert_of_mem (h ▸ hxN))
        by_cases hiy : i=yi
        · subst hiy; rw [hyi_eq,hy5,List.getElem_set_self]
        · have hzy : base[i]'hi_lt≠y:=fun h => hiy (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hbn) (show base[(⟨i,hi_lt⟩ : Fin base.length)]=base[(⟨yi,hyi_lt⟩ : Fin base.length)] from h.trans hyi_eq.symm)))
          rw [hother4 _ (hrest_sub hzR) hzx hzy,List.getElem_set_ne (Ne.symm hiy),List.getElem_replicate]
    have hadd : addAll cs (degrees b)=(List.replicate 11 4).set yi 5:=by
      have hd:=degrees_attach_drop cs b
      rw [← henc,show cs.length+1=5 by simp [cs,cs3,contactsOf,hf3_len],hdeg_drop] at hd; exact hd.symm
    have hsub : subMask c4 ((List.replicate 11 4).set yi 5)=some (addAll cs3 (degrees b)):=by rw [← hadd]; exact subMask_bump c4 _
    have hc4_in : c4 ∈ sortedFours b:=by
      let S:=base.toFinset.filter (G.Adj x)
      have hSc : S.card=4:=by have hc1:=hcnt_N base hbn hb_set x hxN; rw [sizeAt_finset G hbn] at hc1; dsimp only [S]; omega
      have hind:=inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ x)
      rw [show c4=mark base S from row_mark G base x]
      apply (sortNat_perm _).mem_iff.mpr; apply List.mem_map.mpr
      exact ⟨(mark base S,4),List.mem_filter.mpr ⟨by simpa [hSc] using hind,by simp⟩,rfl⟩
    have hcs3_in : ∀ c ∈ cs3,c ∈ sortedThrees b:=by
      intro c hc; obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hc
      let S:=base.toFinset.filter (G.Adj u)
      have huEr : u ∈ N.erase x:=hf3_set ▸ List.mem_toFinset.mpr hu
      have huN : u ∈ N:=(mem_erase.mp huEr).2
      have hSc : S.card=3:=by
        have hc1:=hcnt_N base hbn hb_set u huN
        have h4:=hother4 u (hNB huN) (mem_erase.mp huEr).1 (fun h => hy_notN (h ▸ huN))
        rw [sizeAt_finset G hbn] at hc1; dsimp only [S]; omega
      have hind:=inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ u)
      rw [row_mark G base u]
      apply (sortNat_perm _).mem_iff.mpr; apply List.mem_map.mpr
      exact ⟨(mark base S,3),List.mem_filter.mpr ⟨by simpa [hSc] using hind,by simp⟩,rfl⟩
    have hcs3_cov : cs3 ∈ coversFrom 3 (sortedThrees b) (degrees b) (addAll cs3 (degrees b)):=by
      refine coversFrom_complete 3 (sortedThrees b) (degrees b) cs3 (by simp [cs3,contactsOf,hf3_len])
        hcs3_in (sortNat_pairwise _) hf3_sort ?_
      intro c hc; obtain ⟨u,_,rfl⟩:=List.mem_map.mp hc
      rw [degrees_length,encode_length]; simpa [List.length_map] using bits_lt (base.map fun z => decide (G.Adj u z))
    have hok : okContacts 6 (inds b) (c4 :: cs3)=true :=
      ok_contacts G B 6 small front base (List.nodup_cons.mp hnodup).2 (by
        intro z hz; rw [← hcover]; simp only [List.cons_append,List.toFinset_cons,mem_insert]; exact Or.inr hz) hfront_ind
    obtain ⟨mv,hmv_rep⟩:=m33_caseB_has_moves b hbrep yi hyi c4 hc4_in _ hsub cs3 hcs3_cov hok
    obtain ⟨vs',hperm_vs,hvs_enc⟩:=relabel_real G mv vs
    obtain ⟨W,c,lo,hcert⟩:=m33_has_3cert (encode G vs') (by rw [hvs_enc,henc]; exact hmv_rep)
    refine ⟨vs',W,c,lo,hperm_vs.nodup_iff.mpr hnodup,?_,hcert⟩
    rw [← hcover]; ext z; exact List.mem_toFinset.trans (hperm_vs.mem_iff.trans List.mem_toFinset.symm)
theorem sixteen_edges_ge_32 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (bc : B.card=16) (ht : G.CliqueFree 3) (small : Small G B 6)
    (smallFive : ∀ S : Finset V, Small G S 5 → S.card ≤ 13) :
    64 ≤ ∑ x ∈ B,(B.filter (G.Adj x)).card:=by
  by_contra! hlt
  have hlow : B.Nonempty→∃ x ∈ B,(B.filter (G.Adj x)).card ≤ 3:=by
    intro _; by_contra hall; push Not at hall
    have : 64 ≤ ∑ x ∈ B,(B.filter (G.Adj x)).card:=by
      calc 64=∑ _x ∈ B,4:=by simp [bc]
        _ ≤ _:=sum_le_sum (fun x hx => by have:=hall x hx; omega)
    omega
  obtain ⟨base,hbn,hb,hmem⟩:=classify_by_extension norm2 atlas G (norm2_real G) classify16 B bc (by omega) ht small hlow smallFive
  have hge32:=of_decide_eq_true (List.all_eq_true.mp atlas_edges_ge_32 _ hmem)
  have hsum : (degrees (encode G base)).sum=∑ x ∈ B,(B.filter (G.Adj x)).card:=by
    have eq : degrees (encode G base)=base.map (fun x => (B.filter (G.Adj x)).card):=by
      rw [degrees_encode]; apply List.map_congr_left; intro x _; rw [sizeAt_finset G hbn,hb]
    rw [eq,← List.sum_toFinset _ hbn,hb]
  have hen:=energy (encode G base); omega
private theorem no_budget_ext (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 7) (v : Fin 20)
    (base : List (Fin 20)) (hbn : base.Nodup) (hb : base.toFinset=Gᶜ.neighborFinset v)
    (W : List (Nat × Nat)) (c numA budget lo : Nat)
    (hv : G.degree v=numA)
    (hNsum : (∑ u ∈ G.neighborFinset v,G.degree u) ≤ budget+numA)
    (cert : weightCheckBudget (encode G base) W c numA budget lo=true) : False:=by
  classical
  let A : Finset (Fin 20):=Finset.univ
  let N:=G.neighborFinset v
  let B:=Gᶜ.neighborFinset v
  have hNc : N.card=numA:=by rw [G.card_neighborFinset_eq_degree,hv]
  have hbound : Small G A 7:=fun I _ hI => by by_contra! h; exact (hc.mono h) I ⟨hI,rfl⟩
  let front:=N.toList
  have hfn : front.Nodup:=Finset.nodup_toList N
  have hf : front.toFinset=N:=by ext x; simp [front]
  have hfl : front.length=numA:=by rw [← List.toFinset_card_of_nodup hfn,hf,hNc]
  have ha : ∀ x ∈ front,G.Adj v x:=fun x hx => (G.mem_neighborFinset v x).mp (show x ∈ N from hf ▸ List.mem_toFinset.mpr hx)
  have hnot : ∀ x ∈ base,¬ G.Adj v x:=fun x hx => ((Gᶜ.mem_neighborFinset v x).mp (hb ▸ List.mem_toFinset.mpr hx)).2
  have hfb_nodup : (front++base).Nodup:=List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
  let cs:=contactsOf G base front
  have hlen : cs.length=numA:=by simp [cs,contactsOf,hfl]
  have hmem : ∀ a ∈ cs,∃ k,(a,k) ∈ inds (encode G base):=by
    intro a ha'; obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha'
    let S:=base.toFinset.filter (G.Adj x)
    have hind:=inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    exact ⟨S.card,by rwa [← row_mark G base x] at hind⟩
  have hindep : Gᶜ.IsClique (front.toFinset : Set (Fin 20)):=by
    rw [G.isClique_compl]; intro x hx y hy hxy
    exact G.isIndepSet_neighborSet_of_triangleFree ht v (ha x (List.mem_toFinset.mp hx)) (ha y (List.mem_toFinset.mp hy)) hxy
  have hok : okContacts 7 (inds (encode G base)) cs=true :=
    ok_contacts G A 7 hbound front base hfb_nodup (subset_univ _) hindep
  have hbud : (cs.map (countBits (encode G base).length)).sum ≤ budget:=by
    have hmap : cs.map (countBits (encode G base).length)=front.map (fun x => (B.filter (G.Adj x)).card):=by
      simp only [cs,contactsOf,List.map_map]; apply List.map_congr_left; intro x _
      simp only [Function.comp_def,encode_length,count_map]
      change sizeAt G base x=(B.filter (G.Adj x)).card; rw [sizeAt_finset G hbn,hb]
    rw [hmap,← List.sum_toFinset _ hfn,hf]
    have hle1 : ∀ u ∈ N,(B.filter (G.Adj u)).card+1 ≤ G.degree u:=by
      intro u hu
      have hvu : G.Adj v u:=(G.mem_neighborFinset v u).mp hu
      have hv_notB : v∉B.filter (G.Adj u):=fun h => ((Gᶜ.mem_neighborFinset v v).mp (mem_filter.mp h).1).1 rfl
      have hsub : insert v (B.filter (G.Adj u))⊆G.neighborFinset u:=by
        intro y hy; rw [G.mem_neighborFinset]; simp only [mem_insert,mem_filter] at hy
        rcases hy with rfl | ⟨_,huy⟩
        · exact hvu.symm
        · exact huy
      have hc':=card_le_card hsub
      rw [card_insert_of_notMem hv_notB,G.card_neighborFinset_eq_degree] at hc'; omega
    have hsum_le:=sum_le_sum hle1
    rw [sum_add_distrib] at hsum_le; simp only [sum_const,smul_eq_mul,mul_one,hNc] at hsum_le
    change (∑ u ∈ N,G.degree u) ≤ budget+numA at hNsum
    omega
  exact no_packing_budget (encode G base) cs W c numA budget lo cert hlen hbud hmem hok
theorem sixteen_no_three_ext (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 7) (v : Fin 20)
    (hv3 : G.degree v=3)
    (hBle66 : (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) ≤ 66)
    (hBsum : (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ u ∈ G.neighborFinset v,G.degree u) ≤ 86)
    (smallFive : ∀ S : Finset (Fin 20), Small G S 5 → S.card ≤ 13) : False:=by
  classical
  let B:=Gᶜ.neighborFinset v
  have hBc : B.card=16:=by have h:=G.degree_compl v; change B.card=20 - 1 - G.degree v at h; omega
  have hsmallB : Small G B 6:=by
    intro S hS hI
    have hv_notS : v∉S:=fun hvS => ((Gᶜ.mem_neighborFinset v v).mp (hS hvS)).1 rfl
    have hind : Gᶜ.IsClique (insert v S : Finset (Fin 20)):=by
      rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem hv_notS]
      exact ⟨hI,fun x hx => (Gᶜ.mem_neighborFinset v x).mp (hS hx)⟩
    by_contra! h; exact (hc.mono (by rw [card_insert_of_notMem hv_notS]; omega)) (insert v S) ⟨hind,rfl⟩
  have hBle66' : (∑ x ∈ B,(B.filter (G.Adj x)).card) ≤ 66:=hBle66
  have hcert : ∃ (base : List (Fin 20)) (W : List (Nat × Nat)) (c lo : Nat),
      base.Nodup∧base.toFinset=B ∧
      weightCheckBudget (encode G base) W c 3 (40 - edges_ (encode G base)) lo=true:=by
    by_cases hlow : ∃ x ∈ B,(B.filter (G.Adj x)).card ≤ 3
    · obtain ⟨base,hbn,hb,hmem⟩:=classify_by_extension norm2 atlas G (norm2_real G) classify16 B hBc hBle66' ht hsmallB (fun _ => hlow) smallFive
      obtain ⟨W,c,lo,hcert⟩:=atlas_all_has_3cert _ hmem
      exact ⟨base,W,c,lo,hbn,hb,hcert⟩
    · push Not at hlow
      have hge4 : ∀ x ∈ B,4 ≤ (B.filter (G.Adj x)).card:=fun x hx => by have:=hlow x hx; omega
      have hge64 : 64 ≤ ∑ x ∈ B,(B.filter (G.Adj x)).card:=by
        calc 64=∑ _x ∈ B,4:=by simp [hBc]
          _ ≤ _:=sum_le_sum hge4
      have hevB : Even (∑ x ∈ B,(B.filter (G.Adj x)).card):=by
        let bl:=B.toList; have hbln:=Finset.nodup_toList B; have hbls : bl.toFinset=B:=by ext z; simp [bl]
        have hsum : (degrees (encode G bl)).sum=∑ x ∈ B,(B.filter (G.Adj x)).card:=by
          have eq : degrees (encode G bl)=bl.map (fun x => (B.filter (G.Adj x)).card):=by
            rw [degrees_encode]; apply List.map_congr_left; intro x _; rw [sizeAt_finset G hbln,hbls]
          rw [eq,← List.sum_toFinset _ hbln,hbls]
        have:=energy (encode G bl); exact ⟨edges_ (encode G bl),by omega⟩
      obtain ⟨kB,hkB⟩:=hevB
      rcases (show (∑ x ∈ B,(B.filter (G.Adj x)).card)=64∨(∑ x ∈ B,(B.filter (G.Adj x)).card)=66 by omega) with h64 | h66
      · have hreg : ∀ x ∈ B,(B.filter (G.Adj x)).card=4:=by
          intro x hx; by_contra hne4
          have hgt64 : 64 < ∑ y ∈ B,(B.filter (G.Adj y)).card:=by
            calc 64=∑ _y ∈ B,4:=by simp [hBc]
              _ < _:=sum_lt_sum hge4 ⟨x,hx,by have:=hge4 x hx; omega⟩
          omega
        obtain ⟨base,hbn,hb,hcert⟩:=four_reg_16_has_3cert G ht B hBc hsmallB hreg
        have he32 : edges_ (encode G base)=32:=by
          have eq : degrees (encode G base)=base.map (fun x => (B.filter (G.Adj x)).card):=by
            rw [degrees_encode]; apply List.map_congr_left; intro x _; rw [sizeAt_finset G hbn,hb]
          have:=energy (encode G base); rw [eq,← List.sum_toFinset _ hbn,hb,h64] at this; omega
        exact ⟨base,(fives (encode G base)).map (fun s => (s,1)),7,46,hbn,hb,by rw [he32]; exact hcert⟩
      · obtain ⟨base,W,c,lo,hbn,hb,hcert⟩:=mindeg4_16_33_has_3cert G ht B hBc hsmallB hge4 h66
        have he33 : edges_ (encode G base)=33:=by
          have eq : degrees (encode G base)=base.map (fun x => (B.filter (G.Adj x)).card):=by
            rw [degrees_encode]; apply List.map_congr_left; intro x _; rw [sizeAt_finset G hbn,hb]
          have:=energy (encode G base); rw [eq,← List.sum_toFinset _ hbn,hb,h66] at this; omega
        exact ⟨base,W,c,lo,hbn,hb,by rw [he33]; exact hcert⟩
  obtain ⟨base,W,c,lo,hbn,hb,cert⟩:=hcert
  have hBsum_eq : 2*edges_ (encode G base)=∑ x ∈ B,(B.filter (G.Adj x)).card:=by
    have eq : degrees (encode G base)=base.map (fun x => (B.filter (G.Adj x)).card):=by
      rw [degrees_encode]; apply List.map_congr_left; intro x _; rw [sizeAt_finset G hbn,hb]
    have:=energy (encode G base); rw [eq,← List.sum_toFinset _ hbn,hb] at this; exact this.symm
  change (∑ x ∈ B,(B.filter (G.Adj x)).card)+2*(∑ u ∈ G.neighborFinset v,G.degree u) ≤ 86 at hBsum
  exact no_budget_ext G ht hc v base hbn hb W c 3 (40 - edges_ (encode G base)) lo hv3 (by omega) cert
private def H15 : List Nat:=[153,2065,2305,289,36,257,1,1,1,1,1,1,1,1,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem H15_cert_ok :
    weightCheckBudget H15 (unpackW H15 0x1bcbfcf11ceebbb115123141ebe11bbbbbb21bef215115232eabbeb113521521034112510341325154) 39 4 14 257=true:=by decide +kernel
private def moves15_ext : List (List Nat × List Nat):=[([6,9,49],nibbles 39 0xdcdbcdab9a897864567893456789a2345123012),([6,17,73],nibbles 41 0xdcdbcdab9a897896456789a3456789a2345123012),([9,48,14],nibbles 38 0xd7678567845678345678923456789a12345012),([10,48,521],nibbles 47 0xdcdbcdabcd9878456789abc3456789a2345678123456012),([10,513,50],nibbles 52 0xdcdbcdabc9ab89a789456789a3456789ab23456789abc1234012),([17,72,22],nibbles 40 0xd767856784567893456789a23456789a12345012),([18,72,529],nibbles 49 0xdcdbcdabcd9878456789abc3456789a234567891234567012),([18,513,74],nibbles 54 0xdcdbcdabc9ab89a789a456789ab3456789ab23456789abc1234012)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem moves15_ext_valid :
    moves15_ext.all (fun p => decide (relabel p.2 (attach p.1 R11_15)=H15))=true:=by
  decide +kernel
private def fits34 : Nat→List Nat→Bool
  | _,[] => true
  | c,d :: ds =>
    let d':=d+c % 2
    (d'==3||d'==4)&&fits34 (c / 2) ds
private theorem fits34_eq (c : Nat) (ds : List Nat) :
    fits34 c ds=(bump c ds).all (fun d => d==3||d==4):=by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih => simp [fits34,bump,ih]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem rep11_15_exts_ok :
    let ind:=inds R11_15
    let ds:=degrees R11_15
    let twos:=(ind.filter (fun p => p.2==2)).map Prod.fst
    let threes:=(ind.filter (fun p => p.2==3)).map Prod.fst
    (twos.all fun c1 =>
      if !(bump c1 ds).all (fun d => Nat.ble d 4) then true else
      twos.all fun c2 =>
        if !Nat.ble c1 c2 then true else
        let ds12:=bump c2 (bump c1 ds)
        if !(ds12.all (fun d => Nat.ble d 4)) then true else
        threes.all fun c3 =>
          if !fits34 c3 ds12 then true else
          if !okContacts 6 ind [c1,c2,c3] then true else
          moves15_ext.any (fun p => p.1==[c1,c2,c3]))=true:=by
  decide +kernel
private theorem bump_comm (a b : Nat) (ds : List Nat) :
    bump a (bump b ds)=bump b (bump a ds):=by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih => simp only [bump,ih (a / 2) (b / 2)]; congr 1; omega
private theorem fifteen_25_has_4cert {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (B : Finset V) (bc : B.card=15) (small : Small G B 6)
    (h50 : (∑ x ∈ B,(B.filter (G.Adj x)).card)=50)
    (hall34 : ∀ x ∈ B,(B.filter (G.Adj x)).card=3∨(B.filter (G.Adj x)).card=4)
    (hr_ex : ∃ r ∈ B,(B.filter (G.Adj r)).card=3 ∧
      (∑ u ∈ B.filter (G.Adj r),(B.filter (G.Adj u)).card)=10) :
    ∃ base : List V,base.Nodup∧base.toFinset=B ∧
      weightCheckBudget (encode G base) (unpackW H15 0x1bcbfcf11ceebbb115123141ebe11bbbbbb21bef215115232eabbeb113521521034112510341325154) 39 4 14 257=true:=by
  classical
  obtain ⟨r,hrB,hr3,hNsum10⟩:=hr_ex
  let N:=B.filter (G.Adj r)
  let rest:=B \ insert r N
  have hN10 : (∑ u ∈ N,(B.filter (G.Adj u)).card)=10:=hNsum10
  have hNB : N⊆B:=Finset.filter_subset ..
  have hNc : N.card=3:=hr3
  have hrest_sub : rest⊆B:=sdiff_subset
  have hrest_c : rest.card=11:=by
    have hh:=card_sdiff_add_card_eq_card (insert_subset hrB hNB)
    rw [card_insert_of_notMem (by simp [N])] at hh; change rest.card+(N.card+1)=B.card at hh; omega
  obtain ⟨⟨base0,hbn0,hb_set0,hblvl0⟩,hcnt_N,hfb⟩:=root_split_base G ht B small r hrB hrest_c
  obtain ⟨front0,hfn0,hf_set0,_⟩:=sorted_neigh G N base0
  obtain ⟨_,_,_,_,_,he_eq0⟩:=hfb front0 base0 hfn0 hbn0 hf_set0 hb_set0
  have he_b0 : edges_ (encode G base0)=15:=by
    change 2*edges_ (encode G base0)+2*(∑ u ∈ N,(B.filter (G.Adj u)).card)=∑ z ∈ B,(B.filter (G.Adj z)).card at he_eq0
    omega
  have hcov_m := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_11_covered (encode G base0)
      (levelsBelow_complete hblvl0 (show edges_ (encode G base0) ≤ 16 by omega)))).2
  simp only [Bool.or_eq_true,decide_eq_true_eq,he_b0,ne_eq,not_true_eq_false,false_or] at hcov_m
  obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp hcov_m
  have hp_rep : relabel p.2 (encode G base0)=R11_15:=by
    rw [← beq_iff_eq.mp hp_eq]; exact of_decide_eq_true (List.all_eq_true.mp moves11_15_valid p hp_mem)
  obtain ⟨base,hperm,hbase_enc⟩:=relabel_real G p.2 base0
  have hbn : base.Nodup:=hperm.nodup_iff.mpr hbn0
  have hb_set : base.toFinset=rest:=by rw [show rest=base0.toFinset from hb_set0.symm]; ext z; exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
  have hb_eq : encode G base=R11_15:=hbase_enc.trans hp_rep
  let N4:=N.filter (fun u => (B.filter (G.Adj u)).card=4)
  let N3:=N.filter (fun u => (B.filter (G.Adj u)).card=3)
  have hN4c : N4.card=1:=by
    have h1 : ∀ u ∈ N,(B.filter (G.Adj u)).card=3+if (B.filter (G.Adj u)).card=4 then 1 else 0:=by
      intro u hu; rcases hall34 u (hNB hu) with h | h <;> simp [h]
    have h2:=sum_congr (s₁:=N) (s₂:=N) rfl h1
    simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hNc] at h2
    change (∑ u ∈ N,(B.filter (G.Adj u)).card)=3*3+N4.card at h2; omega
  have hN3_disj : Disjoint N3 N4:=by
    rw [Finset.disjoint_left]; intro u h1 h2; have:=(mem_filter.mp h1).2; have:=(mem_filter.mp h2).2; omega
  have hN_un : N3∪N4=N:=by
    ext u; simp only [N3,N4,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    · intro hu
      rcases hall34 u (hNB hu) with h3 | h4
      · exact Or.inl ⟨hu,h3⟩
      · exact Or.inr ⟨hu,h4⟩
  have hN3c : N3.card=2:=by have:=card_union_of_disjoint hN3_disj; rw [hN_un] at this; omega
  obtain ⟨u3,hu3_eq⟩:=card_eq_one.mp hN4c
  obtain ⟨f2,hf2n,hf2_set,hf2_sort⟩:=sorted_neigh G N3 base
  have hf2_len : f2.length=2:=by rw [← List.toFinset_card_of_nodup hf2n,hf2_set,hN3c]
  obtain ⟨u1,u2,hf2_eq⟩ : ∃ u1 u2,f2=[u1,u2]:=by
    cases f2 with | nil => simp at hf2_len | cons a t => cases t with | nil => simp at hf2_len | cons b t2 => cases t2 with | nil => exact ⟨a,b,rfl⟩ | cons _ _ => simp at hf2_len
  let front:=[u1,u2,u3]
  have hu3N4 : u3 ∈ N4:=by rw [hu3_eq]; simp
  have hu3N : u3 ∈ N:=(mem_filter.mp hu3N4).1
  have hu3_4 : (B.filter (G.Adj u3)).card=4:=(mem_filter.mp hu3N4).2
  have hu1N3 : u1 ∈ N3:=hf2_set ▸ List.mem_toFinset.mpr (by rw [hf2_eq]; simp)
  have hu2N3 : u2 ∈ N3:=hf2_set ▸ List.mem_toFinset.mpr (by rw [hf2_eq]; simp)
  have hu1N : u1 ∈ N:=(mem_filter.mp hu1N3).1
  have hu2N : u2 ∈ N:=(mem_filter.mp hu2N3).1
  have hu1_3 : (B.filter (G.Adj u1)).card=3:=(mem_filter.mp hu1N3).2
  have hu2_3 : (B.filter (G.Adj u2)).card=3:=(mem_filter.mp hu2N3).2
  have hfn : front.Nodup:=by
    have : front=f2++[u3]:=by rw [hf2_eq]; rfl
    rw [this]; refine List.nodup_append.mpr ⟨hf2n,List.nodup_singleton u3,fun a ha b hb e => ?_⟩
    have hbu3 : b=u3:=List.mem_singleton.mp hb
    subst hbu3; subst e
    exact Finset.disjoint_left.mp hN3_disj (hf2_set ▸ List.mem_toFinset.mpr ha) hu3N4
  have hf_set : front.toFinset=N:=by
    have : front=f2++[u3]:=by rw [hf2_eq]; rfl
    rw [this,List.toFinset_append,hf2_set]; ext z
    simp [← hN_un,← hu3_eq]
  obtain ⟨hnodup,hcover,ha,hnot,hfront_ind,_⟩:=hfb front base hfn hbn hf_set hb_set
  let vs:=r :: front++base
  let c1:=bits (base.map fun z => decide (G.Adj u1 z))
  let c2:=bits (base.map fun z => decide (G.Adj u2 z))
  let c3:=bits (base.map fun z => decide (G.Adj u3 z))
  let cs:=[c1,c2,c3]
  have henc : encode G vs=attach cs R11_15:=by rw [← hb_eq]; exact root_encoding G r front base ha hnot ht
  have hc1_le_c2 : c1 ≤ c2:=by rw [hf2_eq] at hf2_sort; simp [contactsOf] at hf2_sort; exact hf2_sort
  have hmem_ind : ∀ u ∈ N,∀ k,(B.filter (G.Adj u)).card=k+1 →
      bits (base.map fun z => decide (G.Adj u z)) ∈ ((inds R11_15).filter (fun p => p.2==k)).map Prod.fst:=by
    intro u hu k hk
    let S:=base.toFinset.filter (G.Adj u)
    have hSc : S.card=k:=by have hc1:=hcnt_N base hbn hb_set u hu; rw [sizeAt_finset G hbn] at hc1; dsimp only [S]; omega
    have hind:=inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ u)
    rw [hb_eq] at hind; rw [row_mark G base u]
    exact List.mem_map.mpr ⟨(mark base S,k),List.mem_filter.mpr ⟨by simpa [hSc] using hind,by simp⟩,rfl⟩
  have hc1_two:=hmem_ind u1 hu1N 2 hu1_3
  have hc2_two:=hmem_ind u2 hu2N 2 hu2_3
  have hc3_three:=hmem_ind u3 hu3N 3 hu3_4
  have hadd_all34 : (bump c3 (bump c2 (bump c1 (degrees R11_15)))).all (fun d => d==3||d==4)=true:=by
    have hcomm : bump c3 (bump c2 (bump c1 (degrees R11_15)))=addAll cs (degrees R11_15):=by
      simp only [cs,addAll]; rw [bump_comm c3 c2,bump_comm c3 c1,bump_comm c2 c1]
    rw [hcomm,← degrees_attach_drop cs R11_15,← henc]
    have hdp : (degrees (encode G vs)).drop 4=base.map (fun z => (B.filter (G.Adj z)).card):=by
      rw [degrees_encode]
      have h1 : ((r :: front++base).map (sizeAt G vs)).drop 4=base.map (sizeAt G vs):=by
        rw [List.map_append,List.drop_append_of_le_length (by simp [front])]; simp [front]
      change ((r :: front++base).map (sizeAt G vs)).drop 4=_; rw [h1]
      apply List.map_congr_left; intro z _; rw [sizeAt_finset G hnodup,hcover]
    change ((degrees (encode G vs)).drop 4).all _=true; rw [hdp]
    apply List.all_eq_true.mpr; intro d hd; obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hd
    rcases hall34 z (hrest_sub (hb_set ▸ List.mem_toFinset.mpr hz)) with h | h <;> simp [h]
  have hds12_le4 : (bump c2 (bump c1 (degrees R11_15))).all (fun d => Nat.ble d 4)=true:=by
    have hle_bump : ∀ (m : Nat) (l : List Nat),(bump m l).all (fun d => d==3||d==4)=true→l.all (fun d => Nat.ble d 4)=true:=by
      intro m l; induction l generalizing m with
      | nil => simp
      | cons d ds ih =>
        simp only [bump,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Nat.ble_eq]
        intro ⟨h1,h2⟩; exact ⟨by omega,ih (m / 2) h2⟩
    exact hle_bump c3 _ hadd_all34
  have hds1_le4 : (bump c1 (degrees R11_15)).all (fun d => Nat.ble d 4)=true:=by
    have hle_b : ∀ (m : Nat) (l : List Nat),(bump m l).all (fun d => Nat.ble d 4)=true→l.all (fun d => Nat.ble d 4)=true:=by
      intro m l; induction l generalizing m with
      | nil => simp
      | cons d ds ih =>
        simp only [bump,List.all_cons,Bool.and_eq_true,Nat.ble_eq]
        intro ⟨h1,h2⟩; exact ⟨by omega,ih (m / 2) h2⟩
    exact hle_b c2 _ hds12_le4
  have hok : okContacts 6 (inds R11_15) [c1,c2,c3]=true:=by
    rw [← hb_eq]; exact ok_contacts G B 6 small front base (List.nodup_cons.mp hnodup).2 (by
      intro z hz; rw [← hcover]; simp only [List.cons_append,List.toFinset_cons,mem_insert]; exact Or.inr hz) hfront_ind
  have hm1:=List.all_eq_true.mp rep11_15_exts_ok c1 hc1_two
  simp only [hds1_le4,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hm1
  have hm2:=List.all_eq_true.mp hm1 c2 hc2_two
  have hble12 : Nat.ble c1 c2=true:=Nat.ble_eq.mpr hc1_le_c2
  simp only [hble12,Bool.not_true,Bool.false_eq_true,↓reduceIte,hds12_le4] at hm2
  have hm3:=List.all_eq_true.mp hm2 c3 hc3_three
  have hfits : fits34 c3 (bump c2 (bump c1 (degrees R11_15)))=true:=by rw [fits34_eq]; exact hadd_all34
  simp only [hfits,hok,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hm3
  obtain ⟨p,hp_mem,hp_eq⟩:=List.any_eq_true.mp hm3
  have hp1 : p.1=cs:=beq_iff_eq.mp hp_eq
  have hrel_H15 : relabel p.2 (encode G vs)=H15:=by
    rw [henc,← hp1]; exact of_decide_eq_true (List.all_eq_true.mp moves15_ext_valid p hp_mem)
  obtain ⟨vs',hperm_vs,hvs_enc⟩:=relabel_real G p.2 vs
  refine ⟨vs',hperm_vs.nodup_iff.mpr hnodup,?_,?_⟩
  · rw [← hcover]; ext z; exact List.mem_toFinset.trans (hperm_vs.mem_iff.trans List.mem_toFinset.symm)
  · rw [hvs_enc,hrel_H15]; exact H15_cert_ok
theorem fifteen_25_no_four_ext (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 7) (v : Fin 20)
    (hv4 : G.degree v=4)
    (hNsum : (∑ u ∈ G.neighborFinset v,G.degree u) ≤ 18)
    (hB50 : (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card)=50)
    (hall34 : ∀ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card=3 ∨
      ((Gᶜ.neighborFinset v).filter (G.Adj x)).card=4)
    (hr_ex : ∃ r ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj r)).card=3 ∧
      (∑ u ∈ (Gᶜ.neighborFinset v).filter (G.Adj r),((Gᶜ.neighborFinset v).filter (G.Adj u)).card)=10) : False:=by
  classical
  let B:=Gᶜ.neighborFinset v
  have hBc : B.card=15:=by have h:=G.degree_compl v; change B.card=20 - 1 - G.degree v at h; omega
  have hsmallB : Small G B 6:=by
    intro S hS hI
    have hv_notS : v∉S:=fun hvS => ((Gᶜ.mem_neighborFinset v v).mp (hS hvS)).1 rfl
    have hind : Gᶜ.IsClique (insert v S : Finset (Fin 20)):=by
      rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem hv_notS]
      exact ⟨hI,fun x hx => (Gᶜ.mem_neighborFinset v x).mp (hS hx)⟩
    by_contra! h; exact (hc.mono (by rw [card_insert_of_notMem hv_notS]; omega)) (insert v S) ⟨hind,rfl⟩
  obtain ⟨base,hbn,hb,cert⟩:=fifteen_25_has_4cert G ht B hBc hsmallB hB50 hall34 hr_ex
  exact no_budget_ext G ht hc v base hbn hb (unpackW H15 0x1bcbfcf11ceebbb115123141ebe11bbbbbb21bef215115232eabbeb113521521034112510341325154) 39 4 14 257 hv4 hNsum cert
end OMA.RamseyFinite
end SixteenVertices
section ElementaryEdges
open Finset SimpleGraph
open scoped Classical
namespace OMA.RamseyEdges
private def NoIndep {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  Gᶜ.CliqueFree k
private lemma noIndep_iff_not_exists {n k : ℕ} (G : SimpleGraph (Fin n)) :
    Gᶜ.CliqueFree k ↔ ¬ ∃ s : Finset (Fin n),G.IsNIndepSet k s:=by
  constructor
  · rintro h ⟨s,hs⟩
    exact h s ⟨by rw [G.isClique_compl]; exact hs.isIndepSet,hs.card_eq⟩
  · intro h s hs
    apply h
    refine ⟨s,?_,hs.card_eq⟩
    rw [← G.isClique_compl]
    exact hs.isClique
private lemma deg_lt_of_noIndep {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k:=by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_,rfl⟩
  rw [G.coe_neighborFinset,G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree ht v
private lemma deg_sum_even {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Even (∑ x : Fin n,G.degree x):=by
  rw [G.sum_degrees_eq_twice_card_edges]
  exact ⟨G.edgeFinset.card,by ring⟩
private lemma nonnbr_card_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (Gᶜ.neighborFinset v).card+G.degree v+1=n:=by
  have h : (Gᶜ.neighborFinset v).card=Gᶜ.degree v:=rfl
  rw [h,G.degree_compl,Fintype.card_fin]
  have hle : G.degree v ≤ n - 1:=by
    have:=G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at this
    omega
  have hn : 0 < n:=Fin.pos v
  omega
private lemma nonnbr_edge_sum_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (v : Fin n) :
    let N:=G.neighborFinset v
    let B:=Gᶜ.neighborFinset v
    (∑ x ∈ B,(B.filter (G.Adj x)).card)+2*(∑ u ∈ N,G.degree u) =
      ∑ x : Fin n,G.degree x:=by
  intro N B
  have hdisj_vN : Disjoint ({v} : Finset (Fin n)) N:=by
    rw [Finset.disjoint_singleton_left]
    simp [N]
  have hdisj_vNB : Disjoint ({v}∪N) B:=by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h2:=(Gᶜ.mem_neighborFinset v x).mp hx2
    rcases mem_union.mp hx1 with hv | hn
    · exact h2.1 (mem_singleton.mp hv).symm
    · exact h2.2 ((G.mem_neighborFinset v x).mp hn)
  have huniv : ({v} : Finset (Fin n))∪N∪B=univ:=by
    ext x
    simp only [N,B,mem_union,mem_singleton,G.mem_neighborFinset,
      Gᶜ.mem_neighborFinset,compl_adj,mem_univ,iff_true]
    by_cases hxv : x=v
    · exact Or.inl (Or.inl hxv)
    · by_cases hadj : G.Adj v x
      · exact Or.inl (Or.inr hadj)
      · exact Or.inr ⟨Ne.symm hxv,hadj⟩
  have hsum_all :
      (∑ x : Fin n,G.degree x) =
        G.degree v+(∑ u ∈ N,G.degree u)+(∑ x ∈ B,G.degree x):=by
    rw [← huniv,sum_union hdisj_vNB,sum_union hdisj_vN,sum_singleton]
  have hB_split : ∀ x ∈ B,
      G.degree x=(B.filter (G.Adj x)).card+(N.filter (G.Adj x)).card:=by
    intro x hx
    have hxB:=(Gᶜ.mem_neighborFinset v x).mp hx
    have hdisj : Disjoint (B.filter (G.Adj x)) (N.filter (G.Adj x)):=by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact ((Gᶜ.mem_neighborFinset v y).mp (mem_filter.mp hy1).1).2
        ((G.mem_neighborFinset v y).mp (mem_filter.mp hy2).1)
    have heq : G.neighborFinset x=B.filter (G.Adj x)∪N.filter (G.Adj x):=by
      ext y
      simp only [B,N,mem_union,mem_filter,G.mem_neighborFinset,
        Gᶜ.mem_neighborFinset,compl_adj]
      constructor
      · intro hxy
        by_cases hyv : y=v
        · subst hyv
          exact (hxB.2 hxy.symm).elim
        · by_cases hvy : G.Adj v y
          · exact Or.inr ⟨hvy,hxy⟩
          · exact Or.inl ⟨⟨Ne.symm hyv,hvy⟩,hxy⟩
      · rintro (⟨_,hxy⟩ | ⟨_,hxy⟩) <;> exact hxy
    rw [← G.card_neighborFinset_eq_degree,heq,card_union_of_disjoint hdisj]
  have hsum_B :
      (∑ x ∈ B,G.degree x) =
        (∑ x ∈ B,(B.filter (G.Adj x)).card)+(∑ x ∈ B,(N.filter (G.Adj x)).card):=by
    rw [← sum_add_distrib]
    exact sum_congr rfl hB_split
  have hN_split : ∀ u ∈ N,
      G.degree u=1+(B.filter (G.Adj u)).card:=by
    intro u hu
    have hvu : G.Adj v u:=(G.mem_neighborFinset v u).mp hu
    have hv_notB : v∉B.filter (G.Adj u):=by
      intro h
      exact ((Gᶜ.mem_neighborFinset v v).mp (mem_filter.mp h).1).1 rfl
    have heq : G.neighborFinset u=insert v (B.filter (G.Adj u)):=by
      ext y
      simp only [B,mem_insert,mem_filter,G.mem_neighborFinset,
        Gᶜ.mem_neighborFinset,compl_adj]
      constructor
      · intro huy
        by_cases hyv : y=v
        · exact Or.inl hyv
        · refine Or.inr ⟨⟨Ne.symm hyv,?_⟩,huy⟩
          intro hvy
          exact ht _ (is3Clique_triple_iff.mpr ⟨hvu,hvy,huy⟩)
      · rintro (rfl | ⟨_,huy⟩)
        · exact hvu.symm
        · exact huy
    rw [← G.card_neighborFinset_eq_degree,heq,card_insert_of_notMem hv_notB]
    omega
  have hcross : (∑ x ∈ B,(N.filter (G.Adj x)).card)=∑ u ∈ N,(B.filter (G.Adj u)).card:=by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
    simp only [G.adj_comm]
  have hsum_N :
      (∑ u ∈ N,G.degree u)=N.card+∑ u ∈ N,(B.filter (G.Adj u)).card:=by
    calc (∑ u ∈ N,G.degree u)
        = ∑ u ∈ N,(1+(B.filter (G.Adj u)).card):=sum_congr rfl hN_split
      _=(∑ _u ∈ N,1)+∑ u ∈ N,(B.filter (G.Adj u)).card:=sum_add_distrib
      _=N.card+∑ u ∈ N,(B.filter (G.Adj u)).card:=by simp
  have hNcard : N.card=G.degree v:=G.card_neighborFinset_eq_degree v
  omega
private lemma sum_nbr_deg_eq_sum_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v : Fin n,∑ u ∈ G.neighborFinset v,G.degree u)=∑ u : Fin n,G.degree u*G.degree u:=by
  calc (∑ v : Fin n,∑ u ∈ G.neighborFinset v,G.degree u)
      = ∑ v : Fin n,∑ u : Fin n,if G.Adj v u then G.degree u else 0:=by
          refine sum_congr rfl fun v _ => ?_
          rw [G.neighborFinset_eq_filter,sum_filter]
    _=∑ u : Fin n,∑ v : Fin n,if G.Adj v u then G.degree u else 0:=sum_comm
    _=∑ u : Fin n,∑ v : Fin n,if G.Adj u v then G.degree u else 0:=by
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          simp only [G.adj_comm]
    _=∑ u : Fin n,(G.neighborFinset u).card*G.degree u:=by
          refine sum_congr rfl fun u _ => ?_
          rw [G.neighborFinset_eq_filter,← sum_filter,sum_const,smul_eq_mul]
    _=∑ u : Fin n,G.degree u*G.degree u:=by
          refine sum_congr rfl fun u _ => by rw [G.card_neighborFinset_eq_degree]
private lemma sum_nonnbr_edge_sum_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) :
    (∑ v : Fin n,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin n,G.degree v*G.degree v) =
      n*(∑ x : Fin n,G.degree x):=by
  rw [← sum_nbr_deg_eq_sum_sq G,mul_sum,← sum_add_distrib]
  calc (∑ v : Fin n,((∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
          2*∑ u ∈ G.neighborFinset v,G.degree u))
      = ∑ _v : Fin n,(∑ x : Fin n,G.degree x) :=
          sum_congr rfl (fun v _ => nonnbr_edge_sum_eq G ht v)
    _=n*(∑ x : Fin n,G.degree x):=by simp
private lemma induced_subset_props {n m k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (B : Finset (Fin n)) (hBc : B.card=m)
    (hBno : ∀ s : Finset (Fin n),s⊆B→¬ Gᶜ.IsNClique k s) :
    ∃ (H : SimpleGraph (Fin m)),H.CliqueFree 3∧Hᶜ.CliqueFree k ∧
      (∑ i : Fin m,H.degree i)=∑ x ∈ B,(B.filter (G.Adj x)).card:=by
  have hBeq : Fintype.card B=m:=by simpa [Fintype.card_coe] using hBc
  let e : Fin m ≃ B:=(Fintype.equivFinOfCardEq hBeq).symm
  let f : Fin m ↪ Fin n:=⟨fun i => (e i).val,fun i j hij => e.injective (Subtype.ext hij)⟩
  let H : SimpleGraph (Fin m):=G.comap f
  have hHtf : H.CliqueFree 3:=CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained ht
  have hHno : Hᶜ.CliqueFree k:=by
    intro s hs
    apply hBno (s.map f)
    · intro x hx
      obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
      exact (e i).property
    · refine ⟨?_,(Finset.card_map _).trans hs.card_eq⟩
      intro x hx y hy hxy
      obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hy
      have hij : i≠j:=fun h => hxy (congrArg f h)
      have hadj:=hs.isClique hi hj hij
      exact ⟨hxy,hadj.2⟩
  refine ⟨H,hHtf,hHno,?_⟩
  have h1 : ∀ i : Fin m,H.degree i=(B.filter (G.Adj (e i).val)).card:=by
    intro i
    rw [← H.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter]
    refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨(e j).property,(mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro y hy
      obtain ⟨hyB,hadj⟩:=mem_filter.mp hy
      refine ⟨e.symm ⟨y,hyB⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
      change G.Adj (e i).val (e (e.symm ⟨y,hyB⟩)).val
      simpa using hadj
  convert (calc (∑ i : Fin m,H.degree i)
      = ∑ i : Fin m,(B.filter (G.Adj (e i).val)).card:=sum_congr rfl (fun i _ => h1 i)
    _=∑ x : B,(B.filter (G.Adj x.val)).card :=
          Equiv.sum_comp e (fun x : B => (B.filter (G.Adj x.val)).card)
    _=∑ x ∈ B,(B.filter (G.Adj x)).card :=
          Finset.sum_coe_sort B (fun x => (B.filter (G.Adj x)).card))
private lemma nonnbr_no_clique {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : Gᶜ.CliqueFree (k+1)) (v : Fin n) :
    ∀ s : Finset (Fin n),s⊆Gᶜ.neighborFinset v→¬ Gᶜ.IsNClique k s:=by
  intro s hs hcl
  apply hc (insert v s)
  exact hcl.insert (fun w hw => (Gᶜ.mem_neighborFinset v w).mp (hs hw))
private lemma nonnbr_deg_sum_ge {n m k t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k+1)) (v : Fin n)
    (hcard : (Gᶜ.neighborFinset v).card=m)
    (hbound : ∀ H : SimpleGraph (Fin m),H.CliqueFree 3→Hᶜ.CliqueFree k →
      t ≤ ∑ i : Fin m,H.degree i) :
    t ≤ ∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card:=by
  obtain ⟨H,hHtf,hHno,hHeq⟩ :=
    induced_subset_props G ht (Gᶜ.neighborFinset v) hcard (nonnbr_no_clique G hc v)
  rw [← hHeq]
  exact hbound H hHtf hHno
private lemma nonnbr_card_lt {n m k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k+1)) (v : Fin n)
    (hram : ∀ H : SimpleGraph (Fin m),¬ (H.CliqueFree 3∧Hᶜ.CliqueFree k)) :
    (Gᶜ.neighborFinset v).card < m:=by
  by_contra! hle
  obtain ⟨B,hBsub,hBc⟩:=exists_subset_card_eq hle
  obtain ⟨H,hHtf,hHno,_⟩ :=
    induced_subset_props G ht B hBc (fun s hs => nonnbr_no_clique G hc v s (hs.trans hBsub))
  exact hram H ⟨hHtf,hHno⟩
private lemma r32 : ∀ G : SimpleGraph (Fin 3),¬ (G.CliqueFree 3∧Gᶜ.CliqueFree 2):=by
  rintro G ⟨ht,hc⟩
  have hd:=deg_lt_of_noIndep G ht hc 0
  have hB:=nonnbr_card_eq G 0
  have hpos : 0 < (Gᶜ.neighborFinset 0).card:=by omega
  obtain ⟨w,hw⟩:=card_pos.mp hpos
  have h0w : Gᶜ.Adj 0 w:=(Gᶜ.mem_neighborFinset 0 w).mp hw
  apply hc {0,w}
  refine ⟨?_,by simp [h0w.ne]⟩
  intro a ha b hb hab
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact h0w
  · exact h0w.symm
  · exact (hab rfl).elim
private lemma r33 : ∀ G : SimpleGraph (Fin 6),¬ (G.CliqueFree 3∧Gᶜ.CliqueFree 3):=by
  rintro G ⟨ht,hc⟩
  have hd:=deg_lt_of_noIndep G ht hc 0
  have hB:=nonnbr_card_lt G ht hc 0 r32
  have hsum:=nonnbr_card_eq G 0
  omega
private lemma e33_3 (G : SimpleGraph (Fin 3)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    2 ≤ ∑ x : Fin 3,G.degree x:=by
  by_contra! hlt
  have h0 : ∀ x : Fin 3,G.degree x=0:=by
    intro x
    have:=single_le_sum (f:=fun y : Fin 3 => G.degree y) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have hev:=deg_sum_even G
    obtain ⟨k,hk⟩:=hev
    omega
  apply hc Finset.univ
  refine ⟨?_,by simp⟩
  intro a _ b _ hab
  refine ⟨hab,fun hadj => ?_⟩
  have hpos : 0 < G.degree a:=by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨b,(G.mem_neighborFinset a b).mpr hadj⟩
  have:=h0 a
  omega
private lemma e33_4 (G : SimpleGraph (Fin 4)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    4 ≤ ∑ x : Fin 4,G.degree x:=by
  have h1 : ∀ x : Fin 4,1 ≤ G.degree x:=by
    intro x
    have hB:=nonnbr_card_lt G ht hc x r32
    have hsum:=nonnbr_card_eq G x
    omega
  calc 4=∑ _x : Fin 4,1:=by simp
    _ ≤ ∑ x : Fin 4,G.degree x:=sum_le_sum (fun x _ => h1 x)
private lemma e33_5 (G : SimpleGraph (Fin 5)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    10 ≤ ∑ x : Fin 5,G.degree x:=by
  have h2 : ∀ x : Fin 5,2 ≤ G.degree x:=by
    intro x
    have hB:=nonnbr_card_lt G ht hc x r32
    have hsum:=nonnbr_card_eq G x
    omega
  calc 10=∑ _x : Fin 5,2:=by simp
    _ ≤ ∑ x : Fin 5,G.degree x:=sum_le_sum (fun x _ => h2 x)
private lemma r34 : ∀ G : SimpleGraph (Fin 9),¬ (G.CliqueFree 3∧Gᶜ.CliqueFree 4):=by
  rintro G ⟨ht,hc⟩
  have h3 : ∀ x : Fin 9,G.degree x=3:=by
    intro x
    have hd:=deg_lt_of_noIndep G ht hc x
    have hB:=nonnbr_card_lt G ht hc x r33
    have hsum:=nonnbr_card_eq G x
    omega
  obtain ⟨k,hk⟩:=deg_sum_even G
  have hsum : ∑ x : Fin 9,G.degree x=27:=by simp [h3]
  omega
private lemma e34_4 (G : SimpleGraph (Fin 4)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    2 ≤ ∑ x : Fin 4,G.degree x:=by
  by_contra! hlt
  obtain ⟨k,hk⟩:=deg_sum_even G
  have h0 : ∀ x : Fin 4,G.degree x=0:=by
    intro x
    have:=single_le_sum (f:=fun y : Fin 4 => G.degree y) (fun _ _ => Nat.zero_le _) (mem_univ x)
    omega
  apply hc Finset.univ
  refine ⟨?_,by simp⟩
  intro a _ b _ hab
  refine ⟨hab,fun hadj => ?_⟩
  have hpos : 0 < G.degree a:=by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨b,(G.mem_neighborFinset a b).mpr hadj⟩
  have:=h0 a; omega
private lemma e34_5 (G : SimpleGraph (Fin 5)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    4 ≤ ∑ x : Fin 5,G.degree x:=by
  by_cases h0 : ∃ v : Fin 5,G.degree v=0
  · obtain ⟨v,hv⟩:=h0
    have hBc : (Gᶜ.neighborFinset v).card=4:=by have:=nonnbr_card_eq G v; omega
    have hBge:=nonnbr_deg_sum_ge G ht hc v hBc e33_4
    have hid:=nonnbr_edge_sum_eq G ht v
    omega
  · push Not at h0
    have h1 : ∀ x : Fin 5,1 ≤ G.degree x:=fun x => Nat.pos_of_ne_zero (h0 x)
    have hsum : 5 ≤ ∑ x : Fin 5,G.degree x:=by
      calc 5=∑ _x : Fin 5,1:=by simp
        _ ≤ ∑ x : Fin 5,G.degree x:=sum_le_sum (fun x _ => h1 x)
    omega
private lemma e34_6 (G : SimpleGraph (Fin 6)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    6 ≤ ∑ x : Fin 6,G.degree x:=by
  by_cases h0 : ∃ v : Fin 6,G.degree v=0
  · obtain ⟨v,hv⟩:=h0
    have hBc : (Gᶜ.neighborFinset v).card=5:=by have:=nonnbr_card_eq G v; omega
    have hBge:=nonnbr_deg_sum_ge G ht hc v hBc e33_5
    have hid:=nonnbr_edge_sum_eq G ht v
    omega
  · push Not at h0
    have h1 : ∀ x : Fin 6,1 ≤ G.degree x:=fun x => Nat.pos_of_ne_zero (h0 x)
    calc 6=∑ _x : Fin 6,1:=by simp
      _ ≤ ∑ x : Fin 6,G.degree x:=sum_le_sum (fun x _ => h1 x)
private lemma e34_7 (G : SimpleGraph (Fin 7)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    12 ≤ ∑ x : Fin 7,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 7,
      12 ≤ (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hB:=nonnbr_card_lt G ht hc v r33
    have hsum:=nonnbr_card_eq G v
    have hd_ge : 1 ≤ G.degree v:=by omega
    have hcases : G.degree v=1∨G.degree v=2∨G.degree v=3:=by omega
    rcases hcases with h1 | h2 | h3
    · have hBc : (Gᶜ.neighborFinset v).card=5:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e33_5
      rw [h1]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=4:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e33_4
      rw [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=3:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e33_3
      rw [h3]; omega
  have htot : 84 ≤ (∑ v : Fin 7,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 7,G.degree v*G.degree v):=by
    rw [mul_sum,← sum_add_distrib]
    calc 84=∑ _v : Fin 7,12:=by simp
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  omega
private lemma e34_8 (G : SimpleGraph (Fin 8)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    20 ≤ ∑ x : Fin 8,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 8,
      4*G.degree v+10 ≤
        (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hB:=nonnbr_card_lt G ht hc v r33
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=2∨G.degree v=3:=by omega
    rcases hcases with h2 | h3
    · have hBc : (Gᶜ.neighborFinset v).card=5:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e33_5
      rw [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=4:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e33_4
      rw [h3]; omega
  have htot : 4*(∑ v : Fin 8,G.degree v)+80 ≤
      (∑ v : Fin 8,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 8,G.degree v*G.degree v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    calc (∑ v : Fin 8,4*G.degree v)+80
        = ∑ v : Fin 8,(4*G.degree v+10):=by simp [sum_add_distrib]
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  omega
private lemma r35 : ∀ G : SimpleGraph (Fin 14),¬ (G.CliqueFree 3∧Gᶜ.CliqueFree 5):=by
  rintro G ⟨ht,hc⟩
  have hd:=deg_lt_of_noIndep G ht hc 0
  have hB:=nonnbr_card_lt G ht hc 0 r34
  have hsum:=nonnbr_card_eq G 0
  omega
theorem smallFive_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (S : Finset (Fin n)) (small : OMA.RamseyFinite.Small G S 5) : S.card ≤ 13 := by
  by_contra! hcard
  obtain ⟨B, hB, hsize⟩ := exists_subset_card_eq (show 14 ≤ S.card by omega)
  obtain ⟨H, htH, hcH, _⟩ := induced_subset_props (k := 5) G ht B hsize (fun I hI hcl =>
    (Nat.ne_of_lt (small I (hI.trans hB) hcl.1)) hcl.2)
  exact r35 H ⟨htH, hcH⟩

private lemma e35_8 (G : SimpleGraph (Fin 8)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    8 ≤ ∑ x : Fin 8,G.degree x:=by
  by_contra! hlt
  obtain ⟨k,hk⟩:=deg_sum_even G
  have hcard : G.edgeFinset.card ≤ 3:=by
    have:=G.sum_degrees_eq_twice_card_edges
    omega
  by_cases h0 : ∃ v : Fin 8,G.degree v=0
  · obtain ⟨v,hv⟩:=h0
    have hBc : (Gᶜ.neighborFinset v).card=7:=by have:=nonnbr_card_eq G v; omega
    have hBge:=nonnbr_deg_sum_ge G ht hc v hBc e34_7
    have hid:=nonnbr_edge_sum_eq G ht v
    omega
  · push Not at h0
    have h1 : ∀ x : Fin 8,1 ≤ G.degree x:=fun x => Nat.pos_of_ne_zero (h0 x)
    have h8 : 8 ≤ ∑ x : Fin 8,G.degree x:=by
      calc 8=∑ _x : Fin 8,1:=by simp
        _ ≤ ∑ x : Fin 8,G.degree x:=sum_le_sum (fun x _ => h1 x)
    omega
private lemma e35_9 (G : SimpleGraph (Fin 9)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    14 ≤ ∑ x : Fin 9,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 9,
      14 ≤ (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=0∨G.degree v=1∨G.degree v=2∨G.degree v=3∨G.degree v=4:=by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · have hBc : (Gᶜ.neighborFinset v).card=8:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_8
      rw [h0]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=7:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_7
      rw [h1]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=6:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_6
      rw [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=5:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_5
      rw [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=4:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_4
      rw [h4]; omega
  have htot : 126 ≤ (∑ v : Fin 9,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 9,G.degree v*G.degree v):=by
    rw [mul_sum,← sum_add_distrib]
    calc 126=∑ _v : Fin 9,14:=by simp
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  omega
private lemma e35_10 (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    20 ≤ ∑ x : Fin 10,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 10,
      20 ≤ (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hB:=nonnbr_card_lt G ht hc v r34
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=1∨G.degree v=2∨G.degree v=3∨G.degree v=4:=by omega
    rcases hcases with h1 | h2 | h3 | h4
    · have hBc : (Gᶜ.neighborFinset v).card=8:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_8
      rw [h1]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=7:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_7
      rw [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=6:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_6
      rw [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=5:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_5
      rw [h4]; omega
  have htot : 200 ≤ (∑ v : Fin 10,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 10,G.degree v*G.degree v):=by
    rw [mul_sum,← sum_add_distrib]
    calc 200=∑ _v : Fin 10,20:=by simp
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  omega
private lemma e35_11 (G : SimpleGraph (Fin 11)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    30 ≤ ∑ x : Fin 11,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 11,
      2*G.degree v+24 ≤
        (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hB:=nonnbr_card_lt G ht hc v r34
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=2∨G.degree v=3∨G.degree v=4:=by omega
    rcases hcases with h2 | h3 | h4
    · have hBc : (Gᶜ.neighborFinset v).card=8:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_8
      rw [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=7:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_7
      rw [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=6:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_6
      rw [h4]; omega
  have htot : 2*(∑ v : Fin 11,G.degree v)+264 ≤
      (∑ v : Fin 11,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 11,G.degree v*G.degree v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    calc (∑ v : Fin 11,2*G.degree v)+264
        = ∑ v : Fin 11,(2*G.degree v+24):=by simp [sum_add_distrib]
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  obtain ⟨k,hk⟩:=deg_sum_even G
  omega
private lemma e35_12 (G : SimpleGraph (Fin 12)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    40 ≤ ∑ x : Fin 12,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 12,
      6*G.degree v+20 ≤
        (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hB:=nonnbr_card_lt G ht hc v r34
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=3∨G.degree v=4:=by omega
    rcases hcases with h3 | h4
    · have hBc : (Gᶜ.neighborFinset v).card=8:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_8
      rw [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=7:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e34_7
      rw [h4]; omega
  have htot : 6*(∑ v : Fin 12,G.degree v)+240 ≤
      (∑ v : Fin 12,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 12,G.degree v*G.degree v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    calc (∑ v : Fin 12,6*G.degree v)+240
        = ∑ v : Fin 12,(6*G.degree v+20):=by simp [sum_add_distrib]
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  omega
private lemma e35_13 (G : SimpleGraph (Fin 13)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    52 ≤ ∑ x : Fin 13,G.degree x:=by
  have h4 : ∀ x : Fin 13,4 ≤ G.degree x:=by
    intro x
    have hB:=nonnbr_card_lt G ht hc x r34
    have hsum:=nonnbr_card_eq G x
    omega
  calc 52=∑ _x : Fin 13,4:=by simp
    _ ≤ ∑ x : Fin 13,G.degree x:=sum_le_sum (fun x _ => h4 x)
private lemma e36_14 (G : SimpleGraph (Fin 14)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    40 ≤ ∑ x : Fin 14,G.degree x:=by
  by_contra! hlt
  obtain ⟨k,hk⟩:=deg_sum_even G
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 14,
      (if G.degree v=2∨G.degree v=3 then 38 else 42) ≤
        (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=0∨G.degree v=1∨G.degree v=2 ∨
        G.degree v=3∨G.degree v=4∨G.degree v=5:=by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
    · have hBc : (Gᶜ.neighborFinset v).card=13:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_13
      simp [h0]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=12:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_12
      simp [h1]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=11:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_11
      simp [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=10:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_10
      simp [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=9:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_9
      simp [h4]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=8:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_8
      rw [h5]; norm_num
  have hpt38 : ∀ v : Fin 14,
      38 ≤ (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=fun v => by
    have:=hpt v; split_ifs at this <;> omega
  have htot : (∑ v : Fin 14,if G.degree v=2∨G.degree v=3 then 38 else 42) ≤
      14*(∑ x : Fin 14,G.degree x):=by
    rw [← hid,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun v _ => hpt v)
  have hge532 : 532 ≤ ∑ v : Fin 14,if G.degree v=2∨G.degree v=3 then 38 else 42:=by
    calc 532=∑ _v : Fin 14,38:=by simp
      _ ≤ _:=sum_le_sum (fun v _ => by split_ifs <;> omega)
  have hsum38 : ∑ x : Fin 14,G.degree x=38:=by omega
  have hall23 : ∀ v : Fin 14,G.degree v=2∨G.degree v=3:=by
    intro v
    by_contra hnot
    have hlt_v : 38 < if G.degree v=2∨G.degree v=3 then 38 else 42:=by simp [hnot]
    have hgt : 532 < ∑ x : Fin 14,if G.degree x=2∨G.degree x=3 then 38 else 42:=by
      calc 532=∑ _x : Fin 14,38:=by simp
        _ < _:=sum_lt_sum (fun x _ => by split_ifs <;> omega) ⟨v,mem_univ v,hlt_v⟩
    omega
  have hex2 : ∃ v : Fin 14,G.degree v=2:=by
    by_contra hno2
    push Not at hno2
    have h3 : ∀ x : Fin 14,G.degree x=3:=fun x => (hall23 x).resolve_left (hno2 x)
    have : ∑ x : Fin 14,G.degree x=42:=by simp [h3]
    omega
  have hnbr2 : ∀ v u : Fin 14,G.degree v=2→G.Adj v u→G.degree u=2:=by
    intro v u hv hvu
    have hBc : (Gᶜ.neighborFinset v).card=11:=by have:=nonnbr_card_eq G v; omega
    have hBge:=nonnbr_deg_sum_ge G ht hc v hBc e35_11
    have hvid:=nonnbr_edge_sum_eq G ht v
    have hNsum : ∑ w ∈ G.neighborFinset v,G.degree w ≤ 4:=by omega
    have hge2 : ∀ w ∈ G.neighborFinset v,2 ≤ G.degree w:=fun w _ => by
      rcases hall23 w with h | h <;> omega
    have hsum2 : ∑ _w ∈ G.neighborFinset v,2=4:=by
      simp [G.card_neighborFinset_eq_degree,hv]
    by_contra hu2
    have hu3 : 3 ≤ G.degree u:=by rcases hall23 u with h | h <;> omega
    have hgt4 : 4 < ∑ w ∈ G.neighborFinset v,G.degree w:=by
      rw [← hsum2]
      exact sum_lt_sum hge2 ⟨u,(G.mem_neighborFinset v u).mpr hvu,by omega⟩
    omega
  obtain ⟨v0,hv0⟩:=hex2
  have hN0c : (G.neighborFinset v0).card=2:=by rw [G.card_neighborFinset_eq_degree,hv0]
  obtain ⟨u1,u2,hu12,hN0eq⟩:=card_eq_two.mp hN0c
  have hv0u1 : G.Adj v0 u1:=(G.mem_neighborFinset v0 u1).mp (by rw [hN0eq]; simp)
  have hv0u2 : G.Adj v0 u2:=(G.mem_neighborFinset v0 u2).mp (by rw [hN0eq]; simp)
  have hu1_deg : G.degree u1=2:=hnbr2 v0 u1 hv0 hv0u1
  have hu2_deg : G.degree u2=2:=hnbr2 v0 u2 hv0 hv0u2
  have hnu12 : ¬ G.Adj u1 u2:=fun h => ht _ (is3Clique_triple_iff.mpr ⟨hv0u1,hv0u2,h⟩)
  let V2:=univ.filter (fun x : Fin 14 => G.degree x=2)
  let V3:=univ.filter (fun x : Fin 14 => G.degree x=3)
  have hV2c : V2.card=4:=by
    have hdisj : Disjoint V2 V3:=by
      rw [Finset.disjoint_left]; intro x h1 h2
      have:=(mem_filter.mp h1).2; have:=(mem_filter.mp h2).2; omega
    have hun : V2∪V3=univ:=by
      ext x; simp only [V2,V3,mem_union,mem_filter,mem_univ,true_and,iff_true]
      exact hall23 x
    have hc14 : V2.card+V3.card=14:=by
      have:=congrArg Finset.card hun; rw [card_union_of_disjoint hdisj] at this; simpa using this
    have hs38 : 2*V2.card+3*V3.card=38:=by
      have h:=hsum38
      rw [← hun,sum_union hdisj] at h
      have s2 : ∑ x ∈ V2,G.degree x=2*V2.card:=by
        calc ∑ x ∈ V2,G.degree x=∑ _x ∈ V2,2:=sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
          _=2*V2.card:=by simp [mul_comm]
      have s3 : ∑ x ∈ V3,G.degree x=3*V3.card:=by
        calc ∑ x ∈ V3,G.degree x=∑ _x ∈ V3,3:=sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
          _=3*V3.card:=by simp [mul_comm]
      omega
    omega
  have hV3c : V3.card=10:=by
    have hdisj : Disjoint V2 V3:=by
      rw [Finset.disjoint_left]; intro x h1 h2
      have:=(mem_filter.mp h1).2; have:=(mem_filter.mp h2).2; omega
    have hun : V2∪V3=univ:=by
      ext x; simp only [V2,V3,mem_union,mem_filter,mem_univ,true_and,iff_true]
      exact hall23 x
    have:=congrArg Finset.card hun; rw [card_union_of_disjoint hdisj] at this; simp at this; omega
  obtain ⟨W,hWV3,hWc⟩:=exists_subset_card_eq (show 9 ≤ V3.card by omega)
  have hW_has4 : ∃ I : Finset (Fin 14),I⊆W∧Gᶜ.IsNClique 4 I:=by
    by_contra hno4
    push Not at hno4
    obtain ⟨H,hHtf,hHno,_⟩:=induced_subset_props G ht W hWc hno4
    exact r34 H ⟨hHtf,hHno⟩
  obtain ⟨I,hIW,hIcl⟩:=hW_has4
  have hdisj_u : ∀ u ∈ ({u1,u2} : Finset (Fin 14)),∀ w ∈ I,¬ G.Adj u w:=by
    intro u hu w hw hadj
    have hu_deg : G.degree u=2:=by
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hw_deg : G.degree w=3:=(mem_filter.mp (hWV3 (hIW hw))).2
    have:=hnbr2 u w hu_deg hadj
    omega
  have hu1_notI : u1∉I:=fun h => by
    have:=(mem_filter.mp (hWV3 (hIW h))).2; omega
  have hu2_notI : u2∉I:=fun h => by
    have:=(mem_filter.mp (hWV3 (hIW h))).2; omega
  have hcl5 : Gᶜ.IsNClique 5 (insert u1 I):=hIcl.insert fun w hw =>
    ⟨fun h => hu1_notI (h ▸ hw),hdisj_u u1 (by simp) w hw⟩
  have hcl6 : Gᶜ.IsNClique 6 (insert u2 (insert u1 I)):=hcl5.insert fun w hw => by
    simp only [mem_insert] at hw
    rcases hw with rfl | hw
    · exact ⟨hu12.symm,fun h => hnu12 h.symm⟩
    · exact ⟨fun h => hu2_notI (h ▸ hw),hdisj_u u2 (by simp) w hw⟩
  exact hc _ hcl6
private lemma e36_15 (G : SimpleGraph (Fin 15)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    50 ≤ ∑ x : Fin 15,G.degree x:=by
  by_contra! hlt
  obtain ⟨k,hk⟩:=deg_sum_even G
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 15,
      (if G.degree v=2∨G.degree v=3 then 48 else 52) ≤
        (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hB:=nonnbr_card_lt G ht hc v r35
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=1∨G.degree v=2∨G.degree v=3∨G.degree v=4∨G.degree v=5:=by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · have hBc : (Gᶜ.neighborFinset v).card=13:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_13
      simp [h1]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=12:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_12
      simp [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=11:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_11
      simp [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=10:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_10
      simp [h4]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=9:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_9
      simp [h5]; omega
  have htot : (∑ v : Fin 15,if G.degree v=2∨G.degree v=3 then 48 else 52) ≤
      15*(∑ x : Fin 15,G.degree x):=by
    rw [← hid,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun v _ => hpt v)
  have hge720 : 720 ≤ ∑ v : Fin 15,if G.degree v=2∨G.degree v=3 then 48 else 52:=by
    calc 720=∑ _v : Fin 15,48:=by simp
      _ ≤ _:=sum_le_sum (fun v _ => by split_ifs <;> omega)
  have hsum48 : ∑ x : Fin 15,G.degree x=48:=by omega
  have hall23 : ∀ v : Fin 15,G.degree v=2∨G.degree v=3:=by
    intro v
    by_contra hnot
    have hlt_v : 48 < if G.degree v=2∨G.degree v=3 then 48 else 52:=by simp [hnot]
    have hgt : 720 < ∑ x : Fin 15,if G.degree x=2∨G.degree x=3 then 48 else 52:=by
      calc 720=∑ _x : Fin 15,48:=by simp
        _ < _:=sum_lt_sum (fun x _ => by split_ifs <;> omega) ⟨v,mem_univ v,hlt_v⟩
    omega
  have hle45 : ∑ x : Fin 15,G.degree x ≤ 45:=by
    calc ∑ x : Fin 15,G.degree x ≤ ∑ _x : Fin 15,3 :=
          sum_le_sum (fun x _ => by rcases hall23 x with h | h <;> omega)
      _=45:=by simp
  omega
/-- Target 2 closure given R(3,6)<=18,e(3,6;16)>=32,e(3,6;17)>=40,and no 4-nbr ext of (3,6;16,32). -/
private lemma tripartite_7_has_indep4 {V : Type*} [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (hQ : Q.CliqueFree 3)
    (X1 X2 X3 : Finset V)
    (h12 : Disjoint X1 X2) (h13 : Disjoint X1 X3) (h23 : Disjoint X2 X3)
    (hc1 : X1.card=2) (hc2 : X2.card=2) (hc3 : X3.card=3)
    (hi1 : ∀ a ∈ X1,∀ b ∈ X1,¬ Q.Adj a b)
    (hi2 : ∀ a ∈ X2,∀ b ∈ X2,¬ Q.Adj a b)
    (hi3 : ∀ a ∈ X3,∀ b ∈ X3,¬ Q.Adj a b)
    (he12 : (∑ x ∈ X1,(X2.filter (Q.Adj x)).card)=3)
    (he13 : (∑ x ∈ X1,(X3.filter (Q.Adj x)).card)=2)
    (he23 : (∑ x ∈ X2,(X3.filter (Q.Adj x)).card)=2) :
    ∃ I : Finset V,I⊆X1∪X2∪X3∧Qᶜ.IsNClique 4 I:=by
  by_cases h0 : ∃ v ∈ X1∪X2,(X3.filter (Q.Adj v)).card=0
  · obtain ⟨v,hv,hv0⟩:=h0
    have hv_not3 : v∉X3:=by
      intro hv3
      rcases mem_union.mp hv with h1 | h2
      · exact Finset.disjoint_left.mp h13 h1 hv3
      · exact Finset.disjoint_left.mp h23 h2 hv3
    refine ⟨insert v X3,?_,?_,?_⟩
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | hx3
      · exact mem_union_left X3 hv
      · exact mem_union_right _ hx3
    · rw [Finset.coe_insert,isClique_insert_of_notMem hv_not3]
      refine ⟨fun a ha b hb hab => ⟨hab,hi3 a ha b hb⟩,fun w hw => ⟨fun h => hv_not3 (h ▸ hw),fun hadj => ?_⟩⟩
      have:=card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hadj⟩⟩
      omega
    · rw [card_insert_of_notMem hv_not3,hc3]
  · push Not at h0
    have hall1 : ∀ v ∈ X1∪X2,1 ≤ (X3.filter (Q.Adj v)).card:=fun v hv => Nat.pos_of_ne_zero (h0 v hv)
    obtain ⟨a,b,hab,hX1⟩:=card_eq_two.mp hc1
    obtain ⟨c,d,hcd,hX2⟩:=card_eq_two.mp hc2
    have ha3 : (X3.filter (Q.Adj a)).card=1:=by
      have h1:=hall1 a (by rw [hX1]; simp)
      have h2:=hall1 b (by rw [hX1]; simp)
      rw [hX1,sum_pair hab] at he13; omega
    have hb3 : (X3.filter (Q.Adj b)).card=1:=by
      have h1:=hall1 a (by rw [hX1]; simp)
      have h2:=hall1 b (by rw [hX1]; simp)
      rw [hX1,sum_pair hab] at he13; omega
    have hc3' : (X3.filter (Q.Adj c)).card=1:=by
      have h1:=hall1 c (by rw [hX2]; simp)
      have h2:=hall1 d (by rw [hX2]; simp)
      rw [hX2,sum_pair hcd] at he23; omega
    have hd3' : (X3.filter (Q.Adj d)).card=1:=by
      have h1:=hall1 c (by rw [hX2]; simp)
      have h2:=hall1 d (by rw [hX2]; simp)
      rw [hX2,sum_pair hcd] at he23; omega
    obtain ⟨za,hza⟩:=card_eq_one.mp ha3
    obtain ⟨zb,hzb⟩:=card_eq_one.mp hb3
    obtain ⟨zc,hzc⟩:=card_eq_one.mp hc3'
    obtain ⟨zd,hzd⟩:=card_eq_one.mp hd3'
    have hza_m : za ∈ X3∧Q.Adj a za:=mem_filter.mp (by rw [hza]; simp)
    have hzb_m : zb ∈ X3∧Q.Adj b zb:=mem_filter.mp (by rw [hzb]; simp)
    have hzc_m : zc ∈ X3∧Q.Adj c zc:=mem_filter.mp (by rw [hzc]; simp)
    have hzd_m : zd ∈ X3∧Q.Adj d zd:=mem_filter.mp (by rw [hzd]; simp)
    have ha_only : ∀ w ∈ X3,Q.Adj a w→w=za:=fun w hw hadj => by
      have : w ∈ X3.filter (Q.Adj a):=mem_filter.mpr ⟨hw,hadj⟩
      rw [hza] at this; exact mem_singleton.mp this
    have hb_only : ∀ w ∈ X3,Q.Adj b w→w=zb:=fun w hw hadj => by
      have : w ∈ X3.filter (Q.Adj b):=mem_filter.mpr ⟨hw,hadj⟩
      rw [hzb] at this; exact mem_singleton.mp this
    have hc_only : ∀ w ∈ X3,Q.Adj c w→w=zc:=fun w hw hadj => by
      have : w ∈ X3.filter (Q.Adj c):=mem_filter.mpr ⟨hw,hadj⟩
      rw [hzc] at this; exact mem_singleton.mp this
    have hd_only : ∀ w ∈ X3,Q.Adj d w→w=zd:=fun w hw hadj => by
      have : w ∈ X3.filter (Q.Adj d):=mem_filter.mpr ⟨hw,hadj⟩
      rw [hzd] at this; exact mem_singleton.mp this
    by_cases hzab : za=zb
    · let R:=X3.erase za
      have hRc : R.card=2:=by rw [card_erase_of_mem hza_m.1,hc3]
      have hdisj_X1R : Disjoint X1 R:=Disjoint.mono_right (Finset.erase_subset za X3) h13
      refine ⟨X1∪R,?_,?_,?_⟩
      · intro x hx
        rcases mem_union.mp hx with hx1 | hxR
        · exact mem_union_left X3 (mem_union_left X2 hx1)
        · exact mem_union_right _ (mem_of_mem_erase hxR)
      · intro x hx y hy hxy
        refine ⟨hxy,fun hadj => ?_⟩
        simp only [mem_coe,mem_union] at hx hy
        rcases hx with hx1 | hxR <;> rcases hy with hy1 | hyR
        · exact hi1 x hx1 y hy1 hadj
        · have hy3:=mem_of_mem_erase hyR
          have hyne:=ne_of_mem_erase hyR
          rw [hX1] at hx1; simp only [mem_insert,mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact hyne (ha_only y hy3 hadj)
          · exact hyne ((hb_only y hy3 hadj).trans hzab.symm)
        · have hx3:=mem_of_mem_erase hxR
          have hxne:=ne_of_mem_erase hxR
          rw [hX1] at hy1; simp only [mem_insert,mem_singleton] at hy1
          rcases hy1 with rfl | rfl
          · exact hxne (ha_only x hx3 hadj.symm)
          · exact hxne ((hb_only x hx3 hadj.symm).trans hzab.symm)
        · exact hi3 x (mem_of_mem_erase hxR) y (mem_of_mem_erase hyR) hadj
      · rw [card_union_of_disjoint hdisj_X1R,hc1,hRc]
    · by_cases hzcd : zc=zd
      · let R:=X3.erase zc
        have hRc : R.card=2:=by rw [card_erase_of_mem hzc_m.1,hc3]
        have hdisj_X2R : Disjoint X2 R:=Disjoint.mono_right (Finset.erase_subset zc X3) h23
        refine ⟨X2∪R,?_,?_,?_⟩
        · intro x hx
          rcases mem_union.mp hx with hx2 | hxR
          · exact mem_union_left X3 (mem_union_right X1 hx2)
          · exact mem_union_right _ (mem_of_mem_erase hxR)
        · intro x hx y hy hxy
          refine ⟨hxy,fun hadj => ?_⟩
          simp only [mem_coe,mem_union] at hx hy
          rcases hx with hx2 | hxR <;> rcases hy with hy2 | hyR
          · exact hi2 x hx2 y hy2 hadj
          · have hy3:=mem_of_mem_erase hyR
            have hyne:=ne_of_mem_erase hyR
            rw [hX2] at hx2; simp only [mem_insert,mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact hyne (hc_only y hy3 hadj)
            · exact hyne ((hd_only y hy3 hadj).trans hzcd.symm)
          · have hx3:=mem_of_mem_erase hxR
            have hxne:=ne_of_mem_erase hxR
            rw [hX2] at hy2; simp only [mem_insert,mem_singleton] at hy2
            rcases hy2 with rfl | rfl
            · exact hxne (hc_only x hx3 hadj.symm)
            · exact hxne ((hd_only x hx3 hadj.symm).trans hzcd.symm)
          · exact hi3 x (mem_of_mem_erase hxR) y (mem_of_mem_erase hyR) hadj
        · rw [card_union_of_disjoint hdisj_X2R,hc2,hRc]
      · have hnonadj : ∃ u ∈ X1,∃ v ∈ X2,¬ Q.Adj u v ∧
            ∀ u' ∈ X1,∀ v' ∈ X2,(u'≠u∨v'≠v)→Q.Adj u' v':=by
          let pairs := X1 ×ˢ X2
          let edge : V × V → Prop := fun p => Q.Adj p.1 p.2
          letI : DecidablePred edge := fun p => inferInstanceAs (Decidable (Q.Adj p.1 p.2))
          have pairCount : pairs.card = 4 := by simp [pairs, hc1, hc2]
          have edgeCount : (pairs.filter edge).card = 3 := by
            simp only [pairs, edge, card_filter, sum_product] at he12 ⊢
            exact he12
          have nonedgeCount : (pairs.filter fun p => ¬ edge p).card = 1 := by
            have total := card_filter_add_card_filter_not (s := pairs) edge
            omega
          obtain ⟨⟨u, v⟩, missing⟩ := card_eq_one.mp nonedgeCount
          have hmem : (u, v) ∈ pairs.filter (fun p => ¬ edge p) := by simp [missing]
          obtain ⟨hpair, huv⟩ := mem_filter.mp hmem
          obtain ⟨hu, hv⟩ := mem_product.mp hpair
          refine ⟨u, hu, v, hv, huv, ?_⟩
          intro a ha b hb different
          by_contra hn
          have hmem' : (a, b) ∈ pairs.filter (fun p => ¬ edge p) :=
            mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hn⟩
          rw [missing, mem_singleton] at hmem'
          exact different.elim (fun h => h (congrArg Prod.fst hmem')) (fun h => h (congrArg Prod.snd hmem'))
        obtain ⟨u,hu1,v,hv2,hnuv,hrest⟩:=hnonadj
        have hu'_ex : ∃ u' ∈ X1,u'≠u:=by
          rw [hX1] at hu1 ⊢; simp only [mem_insert,mem_singleton] at hu1
          rcases hu1 with rfl | rfl
          · exact ⟨b,by simp,hab.symm⟩
          · exact ⟨a,by simp,hab⟩
        have hv'_ex : ∃ v' ∈ X2,v'≠v:=by
          rw [hX2] at hv2 ⊢; simp only [mem_insert,mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact ⟨d,by simp,hcd.symm⟩
          · exact ⟨c,by simp,hcd⟩
        obtain ⟨u',hu'1,hu'ne⟩:=hu'_ex
        obtain ⟨v',hv'2,hv'ne⟩:=hv'_ex
        have h_u'v : Q.Adj u' v:=hrest u' hu'1 v hv2 (Or.inl hu'ne)
        have h_uv' : Q.Adj u v':=hrest u hu1 v' hv'2 (Or.inr hv'ne)
        have h_u'v' : Q.Adj u' v':=hrest u' hu'1 v' hv'2 (Or.inl hu'ne)
        have h1_u : (X3.filter (Q.Adj u)).card=1:=by
          rw [hX1] at hu1; simp only [mem_insert,mem_singleton] at hu1
          rcases hu1 with rfl | rfl <;> assumption
        have h1_u' : (X3.filter (Q.Adj u')).card=1:=by
          rw [hX1] at hu'1; simp only [mem_insert,mem_singleton] at hu'1
          rcases hu'1 with rfl | rfl <;> assumption
        have h1_v : (X3.filter (Q.Adj v)).card=1:=by
          rw [hX2] at hv2; simp only [mem_insert,mem_singleton] at hv2
          rcases hv2 with rfl | rfl <;> assumption
        have h1_v' : (X3.filter (Q.Adj v')).card=1:=by
          rw [hX2] at hv'2; simp only [mem_insert,mem_singleton] at hv'2
          rcases hv'2 with rfl | rfl <;> assumption
        obtain ⟨zu,hzu⟩:=card_eq_one.mp h1_u
        obtain ⟨zu',hzu'⟩:=card_eq_one.mp h1_u'
        obtain ⟨zv,hzv⟩:=card_eq_one.mp h1_v
        obtain ⟨zv',hzv'⟩:=card_eq_one.mp h1_v'
        have hzu_m : zu ∈ X3∧Q.Adj u zu:=mem_filter.mp (by rw [hzu]; simp)
        have hzu'_m : zu' ∈ X3∧Q.Adj u' zu':=mem_filter.mp (by rw [hzu']; simp)
        have hzv_m : zv ∈ X3∧Q.Adj v zv:=mem_filter.mp (by rw [hzv]; simp)
        have hzv'_m : zv' ∈ X3∧Q.Adj v' zv':=mem_filter.mp (by rw [hzv']; simp)
        have hzu_ne_zu' : zu≠zu':=by
          intro heq
          rw [hX1] at hu1 hu'1; simp only [mem_insert,mem_singleton] at hu1 hu'1
          rcases hu1 with rfl | rfl <;> rcases hu'1 with rfl | rfl
          · exact hu'ne rfl
          · have h1 : zu=za:=ha_only zu hzu_m.1 hzu_m.2
            have h2 : zu'=zb:=hb_only zu' hzu'_m.1 hzu'_m.2
            exact hzab (h1.symm.trans (heq.trans h2))
          · have h1 : zu=zb:=hb_only zu hzu_m.1 hzu_m.2
            have h2 : zu'=za:=ha_only zu' hzu'_m.1 hzu'_m.2
            exact hzab (h2.symm.trans (heq.symm.trans h1))
          · exact hu'ne rfl
        have hzv_ne_zv' : zv≠zv':=by
          intro heq
          rw [hX2] at hv2 hv'2; simp only [mem_insert,mem_singleton] at hv2 hv'2
          rcases hv2 with rfl | rfl <;> rcases hv'2 with rfl | rfl
          · exact hv'ne rfl
          · have h1 : zv=zc:=hc_only zv hzv_m.1 hzv_m.2
            have h2 : zv'=zd:=hd_only zv' hzv'_m.1 hzv'_m.2
            exact hzcd (h1.symm.trans (heq.trans h2))
          · have h1 : zv=zd:=hd_only zv hzv_m.1 hzv_m.2
            have h2 : zv'=zc:=hc_only zv' hzv'_m.1 hzv'_m.2
            exact hzcd (h2.symm.trans (heq.symm.trans h1))
          · exact hv'ne rfl
        have hne1 : zu'≠zv:=fun h => hQ _ (is3Clique_triple_iff.mpr ⟨h_u'v,hzu'_m.2,h ▸ hzv_m.2⟩)
        have hne2 : zu≠zv':=fun h => hQ _ (is3Clique_triple_iff.mpr ⟨h_uv',hzu_m.2,h ▸ hzv'_m.2⟩)
        have hne3 : zu'≠zv':=fun h => hQ _ (is3Clique_triple_iff.mpr ⟨h_u'v',hzu'_m.2,h ▸ hzv'_m.2⟩)
        have hsub3 : ({zu,zu',zv'} : Finset V)⊆X3:=by
          intro x hx; simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hzu_m.1
          · exact hzu'_m.1
          · exact hzv'_m.1
        have hcard3 : ({zu,zu',zv'} : Finset V).card=3:=by
          simp [hzu_ne_zu',hne2,hne3]
        have hX3eq : ({zu,zu',zv'} : Finset V)=X3:=eq_of_subset_of_card_le hsub3 (by omega)
        have hzv_eq_zu : zv=zu:=by
          have hmem : zv ∈ ({zu,zu',zv'} : Finset V):=hX3eq ▸ hzv_m.1
          simp only [mem_insert,mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · rfl
          · exact (hne1 rfl).elim
          · exact (hzv_ne_zv' rfl).elim
        have huv_ne : u≠v:=fun h => Finset.disjoint_left.mp h12 hu1 (h ▸ hv2)
        have hu_only' : ∀ w ∈ X3,Q.Adj u w→w=zu:=fun w hw hadj => by
          have : w ∈ X3.filter (Q.Adj u):=mem_filter.mpr ⟨hw,hadj⟩
          rw [hzu] at this; exact mem_singleton.mp this
        have hv_only' : ∀ w ∈ X3,Q.Adj v w→w=zu:=fun w hw hadj => by
          have : w ∈ X3.filter (Q.Adj v):=mem_filter.mpr ⟨hw,hadj⟩
          rw [hzv,hzv_eq_zu] at this; exact mem_singleton.mp this
        have hne_u_zu' : u≠zu':=fun h => Finset.disjoint_left.mp h13 hu1 (h ▸ hzu'_m.1)
        have hne_u_zv' : u≠zv':=fun h => Finset.disjoint_left.mp h13 hu1 (h ▸ hzv'_m.1)
        have hne_v_zu' : v≠zu':=fun h => Finset.disjoint_left.mp h23 hv2 (h ▸ hzu'_m.1)
        have hne_v_zv' : v≠zv':=fun h => Finset.disjoint_left.mp h23 hv2 (h ▸ hzv'_m.1)
        refine ⟨{u,v,zu',zv'},?_,?_,?_⟩
        · intro x hx; simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact mem_union_left X3 (mem_union_left X2 hu1)
          · exact mem_union_left X3 (mem_union_right X1 hv2)
          · exact mem_union_right _ hzu'_m.1
          · exact mem_union_right _ hzv'_m.1
        · have hu1' : ¬ Q.Adj u zu' := fun h => hzu_ne_zu' (hu_only' _ hzu'_m.1 h).symm
          have hu2' : ¬ Q.Adj u zv' := fun h => hne2 (hu_only' _ hzv'_m.1 h).symm
          have hv1' : ¬ Q.Adj v zu' := fun h => hzu_ne_zu' (hv_only' _ hzu'_m.1 h).symm
          have hv2' : ¬ Q.Adj v zv' := fun h => hne2 (hv_only' _ hzv'_m.1 h).symm
          have hp : Qᶜ.IsClique ({zu', zv'} : Set V) :=
            isClique_pair.mpr (fun h => ⟨h, hi3 _ hzu'_m.1 _ hzv'_m.1⟩)
          have ht : Qᶜ.IsClique ({v, zu', zv'} : Set V) := hp.insert (by
            intro x hx hne
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact ⟨hne, hv1'⟩
            · exact ⟨hne, hv2'⟩)
          simpa only [coe_insert, coe_singleton] using ht.insert (a := u) (by
            intro x hx hne
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨hne, hnuv⟩
            · exact ⟨hne, hu1'⟩
            · exact ⟨hne, hu2'⟩)
        · simp [huv_ne,hne_u_zu',hne_u_zv',hne_v_zu',hne_v_zv',hne3]
private lemma fifteen_25_structure_fin (H : SimpleGraph (Fin 15)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 6)
    (h50 : (∑ x : Fin 15,H.degree x)=50) :
    (∀ x : Fin 15,H.degree x=3∨H.degree x=4) ∧
    ∃ r : Fin 15,H.degree r=3∧(∑ u ∈ H.neighborFinset r,H.degree u)=10:=by
  have hdeg_rng : ∀ v : Fin 15,2 ≤ H.degree v∧H.degree v ≤ 5:=by
    intro v
    have hd:=deg_lt_of_noIndep H ht hc v
    have hB:=nonnbr_card_lt H ht hc v r35
    have hsum:=nonnbr_card_eq H v
    have hne1 : H.degree v≠1:=by
      intro h1
      have hBc : (Hᶜ.neighborFinset v).card=13:=by omega
      have hge:=nonnbr_deg_sum_ge H ht hc v hBc e35_13
      have hid:=nonnbr_edge_sum_eq H ht v
      omega
    omega
  let S2:=univ.filter (fun v : Fin 15 => H.degree v=2)
  let S3:=univ.filter (fun v : Fin 15 => H.degree v=3)
  let S4:=univ.filter (fun v : Fin 15 => H.degree v=4)
  let S5:=univ.filter (fun v : Fin 15 => H.degree v=5)
  have hcard15 : S2.card+S3.card+S4.card+S5.card=15:=by
    have h1 : ∀ v : Fin 15,
        (if H.degree v=2 then 1 else 0)+(if H.degree v=3 then 1 else 0) +
        (if H.degree v=4 then 1 else 0)+(if H.degree v=5 then 1 else 0)=1:=by
      intro v; have:=hdeg_rng v; split_ifs <;> omega
    have h2:=sum_congr (s₁:=univ) (s₂:=univ) rfl (fun v _ => h1 v)
    simp only [sum_add_distrib,← card_filter,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h2
    exact h2
  have hdegsum : 2*S2.card+3*S3.card+4*S4.card+5*S5.card=50:=by
    have h1 : ∀ v : Fin 15,
        (if H.degree v=2 then 2 else 0)+(if H.degree v=3 then 3 else 0) +
        (if H.degree v=4 then 4 else 0)+(if H.degree v=5 then 5 else 0)=H.degree v:=by
      intro v; have:=hdeg_rng v; split_ifs <;> omega
    have h2:=sum_congr (s₁:=univ) (s₂:=univ) rfl (fun v _ => h1 v)
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at h2
    change S2.card*2+S3.card*3+S4.card*4+S5.card*5=∑ v : Fin 15,H.degree v at h2
    omega
  have havg : 48*S2.card+48*S3.card+52*S4.card+62*S5.card ≤ 750:=by
    have hid:=sum_nonnbr_edge_sum_eq H ht
    rw [h50] at hid
    have hpt : ∀ v : Fin 15,
        ((if H.degree v=2 then 48 else 0)+(if H.degree v=3 then 48 else 0) +
         (if H.degree v=4 then 52 else 0)+(if H.degree v=5 then 62 else 0)) ≤
        (∑ x ∈ Hᶜ.neighborFinset v,((Hᶜ.neighborFinset v).filter (H.Adj x)).card) +
        2*(H.degree v*H.degree v):=by
      intro v
      have hr:=hdeg_rng v
      have hsum:=nonnbr_card_eq H v
      have hcases : H.degree v=2∨H.degree v=3∨H.degree v=4∨H.degree v=5:=by omega
      rcases hcases with h2 | h3 | h4 | h5
      · have hBc : (Hᶜ.neighborFinset v).card=12:=by omega
        have hge:=nonnbr_deg_sum_ge H ht hc v hBc e35_12
        simp [h2]; omega
      · have hBc : (Hᶜ.neighborFinset v).card=11:=by omega
        have hge:=nonnbr_deg_sum_ge H ht hc v hBc e35_11
        simp [h3]; omega
      · have hBc : (Hᶜ.neighborFinset v).card=10:=by omega
        have hge:=nonnbr_deg_sum_ge H ht hc v hBc e35_10
        simp [h4]; omega
      · have hBc : (Hᶜ.neighborFinset v).card=9:=by omega
        have hge:=nonnbr_deg_sum_ge H ht hc v hBc e35_9
        simp [h5]; omega
    have hle:=sum_le_sum (fun v (_ : v ∈ univ) => hpt v)
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
      ← mul_sum] at hle
    change S2.card*48+S3.card*48+S4.card*52+S5.card*62 ≤ _ at hle
    omega
  have hS2_zero : S2.card=0:=by
    by_contra hne
    obtain ⟨v,hv⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
    have hv2 : H.degree v=2:=(mem_filter.mp hv).2
    have hBc : (Hᶜ.neighborFinset v).card=12:=by have:=nonnbr_card_eq H v; omega
    have hBge:=nonnbr_deg_sum_ge H ht hc v hBc e35_12
    have hvid:=nonnbr_edge_sum_eq H ht v
    have hNsum_v : ∑ u ∈ H.neighborFinset v,H.degree u ≤ 5:=by omega
    have hNcard_v : (H.neighborFinset v).card=2:=by rw [H.card_neighborFinset_eq_degree,hv2]
    have hex_u : ∃ u ∈ H.neighborFinset v,H.degree u=2:=by
      by_contra hno; push Not at hno
      have hge6 : 6 ≤ ∑ u ∈ H.neighborFinset v,H.degree u:=by
        calc 6=∑ _u ∈ H.neighborFinset v,3:=by simp [hNcard_v]
          _ ≤ _:=sum_le_sum (fun u hu => by have:=hdeg_rng u; have:=hno u hu; omega)
      omega
    obtain ⟨u,huN,hu2⟩:=hex_u
    have hvu : H.Adj v u:=(H.mem_neighborFinset v u).mp huN
    have hv_in_Nu : v ∈ H.neighborFinset u:=(H.mem_neighborFinset u v).mpr hvu.symm
    have hNcard_u : (H.neighborFinset u).card=2:=by rw [H.card_neighborFinset_eq_degree,hu2]
    have hBc_u : (Hᶜ.neighborFinset u).card=12:=by have:=nonnbr_card_eq H u; omega
    have hBge_u:=nonnbr_deg_sum_ge H ht hc u hBc_u e35_12
    have hvid_u:=nonnbr_edge_sum_eq H ht u
    have hNsum_u : ∑ w ∈ H.neighborFinset u,H.degree w ≤ 5:=by omega
    have herase_c : ((H.neighborFinset u).erase v).card=1:=by
      rw [card_erase_of_mem hv_in_Nu,hNcard_u]
    obtain ⟨w,hw_eq⟩:=card_eq_one.mp herase_c
    have hw_mem : w ∈ (H.neighborFinset u).erase v:=by rw [hw_eq]; simp
    have hwv_ne : w≠v:=(mem_erase.mp hw_mem).1
    have huw : H.Adj u w:=(H.mem_neighborFinset u w).mp (mem_erase.mp hw_mem).2
    have hw_deg_le3 : H.degree w ≤ 3:=by
      have hsp:=add_sum_erase (H.neighborFinset u) (fun z => H.degree z) hv_in_Nu
      rw [hw_eq,sum_singleton] at hsp
      omega
    have hvw_nadj : ¬ H.Adj v w:=fun hvw => ht _ (is3Clique_triple_iff.mpr ⟨hvu,hvw,huw⟩)
    let B:=Hᶜ.neighborFinset v
    have hwB : w ∈ B:=(Hᶜ.mem_neighborFinset v w).mpr ⟨hwv_ne.symm,hvw_nadj⟩
    have hu_notB : u∉B.filter (H.Adj w):=fun h =>
      ((Hᶜ.mem_neighborFinset v u).mp (mem_filter.mp h).1).2 hvu
    have hsub_w : insert u (B.filter (H.Adj w))⊆H.neighborFinset w:=by
      intro z hz
      rw [H.mem_neighborFinset]
      simp only [mem_insert,mem_filter] at hz
      rcases hz with rfl | ⟨_,hwz⟩
      · exact huw.symm
      · exact hwz
    have hw_Bdeg : (B.filter (H.Adj w)).card ≤ 2:=by
      have:=card_le_card hsub_w
      rw [card_insert_of_notMem hu_notB,H.card_neighborFinset_eq_degree] at this
      omega
    let R:=B \ insert w (B.filter (H.Adj w))
    have hRc : 9 ≤ R.card:=by
      have hsub_ins : insert w (B.filter (H.Adj w))⊆B :=
        insert_subset hwB (Finset.filter_subset ..)
      have hadd:=card_sdiff_add_card_eq_card hsub_ins
      have hw_nf : w∉B.filter (H.Adj w):=by simp
      rw [card_insert_of_notMem hw_nf] at hadd
      change R.card+((B.filter (H.Adj w)).card+1)=B.card at hadd
      have hBc' : B.card=12:=hBc
      omega
    obtain ⟨R9,hR9sub,hR9c⟩:=exists_subset_card_eq hRc
    have hR9no : ∀ s : Finset (Fin 15),s⊆R9→¬ Hᶜ.IsNClique 4 s:=by
      intro s hs hcl
      have hsR : s⊆R:=hs.trans hR9sub
      have hw_not_s : w∉s:=fun h => (mem_sdiff.mp (hsR h)).2 (mem_insert_self ..)
      have hv_not_ws : v∉insert w s:=by
        intro hv_in
        simp only [mem_insert] at hv_in
        rcases hv_in with rfl | hvs
        · exact hwv_ne rfl
        · exact ((Hᶜ.mem_neighborFinset v v).mp (mem_sdiff.mp (hsR hvs)).1).1 rfl
      have hcl5 : Hᶜ.IsNClique 5 (insert w s):=by
        apply hcl.insert
        intro z hz
        have hzR:=mem_sdiff.mp (hsR hz)
        refine ⟨fun heq => hw_not_s (heq ▸ hz),fun hadj => ?_⟩
        exact hzR.2 (mem_insert_of_mem (mem_filter.mpr ⟨hzR.1,hadj⟩))
      have hcl6 : Hᶜ.IsNClique 6 (insert v (insert w s)):=by
        apply hcl5.insert
        intro z hz
        simp only [mem_insert] at hz
        rcases hz with hzw | hzs
        · rw [hzw]; exact (Hᶜ.mem_neighborFinset v w).mp hwB
        · exact (Hᶜ.mem_neighborFinset v z).mp (mem_sdiff.mp (hsR hzs)).1
      exact hc (insert v (insert w s)) hcl6
    obtain ⟨K,hKtf,hKno,_⟩:=induced_subset_props H ht R9 hR9c hR9no
    exact r34 K ⟨hKtf,hKno⟩
  have hdeg_ge3 : ∀ v : Fin 15,3 ≤ H.degree v:=by
    intro v; by_contra hlt3
    have hv2 : H.degree v=2:=by have:=hdeg_rng v; omega
    have : 0 < S2.card:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv2⟩⟩
    omega
  have hS5_zero : S5.card=0:=by
    by_contra hne
    have hS5_1 : S5.card=1:=by omega
    have hS4_3 : S4.card=3:=by omega
    obtain ⟨x,hx⟩:=card_pos.mp (show 0 < S5.card by omega)
    have hx5 : H.degree x=5:=(mem_filter.mp hx).2
    have hNcard_x : (H.neighborFinset x).card=5:=by rw [H.card_neighborFinset_eq_degree,hx5]
    have hex_v : ∃ v ∈ H.neighborFinset x,H.degree v=3:=by
      by_contra hno; push Not at hno
      have hsub : H.neighborFinset x⊆S4:=by
        intro u hu
        have hxu : H.Adj x u:=(H.mem_neighborFinset x u).mp hu
        have hu_ne3:=hno u hu
        have hu_ge3:=hdeg_ge3 u
        have hu_le5:=(hdeg_rng u).2
        have hu_ne5 : H.degree u≠5:=by
          intro hu5
          have huS5 : u ∈ S5:=mem_filter.mpr ⟨mem_univ _,hu5⟩
          have hsub2 : ({x,u} : Finset (Fin 15))⊆S5:=by
            intro z hz; simp only [mem_insert,mem_singleton] at hz
            rcases hz with rfl | rfl; exact hx; exact huS5
          have:=card_le_card hsub2
          rw [card_pair hxu.ne] at this; omega
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      have:=card_le_card hsub
      omega
    obtain ⟨v,hvN,hv3⟩:=hex_v
    have hxv : H.Adj x v:=(H.mem_neighborFinset x v).mp hvN
    have hx_in_Nv : x ∈ H.neighborFinset v:=(H.mem_neighborFinset v x).mpr hxv.symm
    have hNcard_v : (H.neighborFinset v).card=3:=by rw [H.card_neighborFinset_eq_degree,hv3]
    have hNsum_ge11 : 11 ≤ ∑ u ∈ H.neighborFinset v,H.degree u:=by
      have hsp:=add_sum_erase (H.neighborFinset v) (fun u => H.degree u) hx_in_Nv
      have hrest : 6 ≤ ∑ u ∈ (H.neighborFinset v).erase x,H.degree u:=by
        calc 6=∑ _u ∈ (H.neighborFinset v).erase x,3:=by
              rw [sum_const,card_erase_of_mem hx_in_Nv,hNcard_v]; simp
          _ ≤ _:=sum_le_sum (fun u _ => hdeg_ge3 u)
      omega
    have hBc_v : (Hᶜ.neighborFinset v).card=11:=by have:=nonnbr_card_eq H v; omega
    have hBge_v:=nonnbr_deg_sum_ge H ht hc v hBc_v e35_11
    have hvid_v:=nonnbr_edge_sum_eq H ht v
    omega
  have hall34 : ∀ v : Fin 15,H.degree v=3∨H.degree v=4:=by
    intro v; have:=hdeg_ge3 v; have:=(hdeg_rng v).2
    by_contra hnot
    have hv5 : H.degree v=5:=by omega
    have : 0 < S5.card:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv5⟩⟩
    omega
  refine ⟨hall34,?_⟩
  have hex_edge : ∃ r ∈ S3,∃ w ∈ S4,H.Adj r w:=by
    by_contra hno; push Not at hno
    obtain ⟨w,hw⟩:=card_pos.mp (show 0 < S4.card by omega)
    have hw4 : H.degree w=4:=(mem_filter.mp hw).2
    have hsub : H.neighborFinset w⊆S4.erase w:=by
      intro u hu
      have hwu : H.Adj w u:=(H.mem_neighborFinset w u).mp hu
      refine mem_erase.mpr ⟨hwu.ne.symm,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rcases hall34 u with hu3 | hu4
      · exact (hno u (mem_filter.mpr ⟨mem_univ _,hu3⟩) w hw hwu.symm).elim
      · exact hu4
    have hcard_eq : (H.neighborFinset w).card=(S4.erase w).card:=by
      rw [H.card_neighborFinset_eq_degree,hw4,card_erase_of_mem hw]; omega
    have hNw_eq : H.neighborFinset w=S4.erase w:=eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨u,hu⟩:=card_pos.mp (show 0 < (H.neighborFinset w).card by rw [H.card_neighborFinset_eq_degree]; omega)
    have hwu : H.Adj w u:=(H.mem_neighborFinset w u).mp hu
    have huS4 : u ∈ S4:=(mem_erase.mp (hNw_eq ▸ hu)).2
    have hu4 : H.degree u=4:=(mem_filter.mp huS4).2
    have hNu_sub : H.neighborFinset u⊆{w}:=by
      intro z hz
      have huz : H.Adj u z:=(H.mem_neighborFinset u z).mp hz
      rw [mem_singleton]
      by_contra hzw
      have hzS4 : z ∈ S4:=by
        rcases hall34 z with hz3 | hz4
        · exact (hno z (mem_filter.mpr ⟨mem_univ _,hz3⟩) u huS4 huz.symm).elim
        · exact mem_filter.mpr ⟨mem_univ _,hz4⟩
      have hzNw : z ∈ H.neighborFinset w:=by
        rw [hNw_eq]; exact mem_erase.mpr ⟨hzw,hzS4⟩
      exact ht _ (is3Clique_triple_iff.mpr ⟨hwu,(H.mem_neighborFinset w z).mp hzNw,huz⟩)
    have:=card_le_card hNu_sub
    rw [H.card_neighborFinset_eq_degree,hu4,card_singleton] at this
    omega
  obtain ⟨r,hr,w,hw,hrw⟩:=hex_edge
  have hr3 : H.degree r=3:=(mem_filter.mp hr).2
  have hw4 : H.degree w=4:=(mem_filter.mp hw).2
  have hBc_r : (Hᶜ.neighborFinset r).card=11:=by have:=nonnbr_card_eq H r; omega
  have hBge_r:=nonnbr_deg_sum_ge H ht hc r hBc_r e35_11
  have hvid_r:=nonnbr_edge_sum_eq H ht r
  have hw_in_Nr : w ∈ H.neighborFinset r:=(H.mem_neighborFinset r w).mpr hrw
  have hNcard_r : (H.neighborFinset r).card=3:=by rw [H.card_neighborFinset_eq_degree,hr3]
  have hge10 : 10 ≤ ∑ u ∈ H.neighborFinset r,H.degree u:=by
    have hsp:=add_sum_erase (H.neighborFinset r) (fun u => H.degree u) hw_in_Nr
    have hrest : 6 ≤ ∑ u ∈ (H.neighborFinset r).erase w,H.degree u:=by
      calc 6=∑ _u ∈ (H.neighborFinset r).erase w,3:=by
            rw [sum_const,card_erase_of_mem hw_in_Nr,hNcard_r]; simp
        _ ≤ _:=sum_le_sum (fun u _ => hdeg_ge3 u)
    omega
  exact ⟨r,hr3,by omega⟩
private lemma e36_18_ge_90 (H : SimpleGraph (Fin 18)) (ht : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 6) :
    90 ≤ ∑ x : Fin 18,H.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq H ht
  have hpt : ∀ v : Fin 18,
      6*H.degree v+60 ≤
        (∑ x ∈ Hᶜ.neighborFinset v,((Hᶜ.neighborFinset v).filter (H.Adj x)).card) +
        2*(H.degree v*H.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep H ht hc v
    have hB:=nonnbr_card_lt H ht hc v r35
    have hsum:=nonnbr_card_eq H v
    have hcases : H.degree v=4∨H.degree v=5:=by omega
    rcases hcases with h4 | h5
    · have hBc : (Hᶜ.neighborFinset v).card=13:=by omega
      have hge:=nonnbr_deg_sum_ge H ht hc v hBc e35_13
      rw [h4]; omega
    · have hBc : (Hᶜ.neighborFinset v).card=12:=by omega
      have hge:=nonnbr_deg_sum_ge H ht hc v hBc e35_12
      rw [h5]; omega
  have htot : 6*(∑ v : Fin 18,H.degree v)+1080 ≤
      (∑ v : Fin 18,∑ x ∈ Hᶜ.neighborFinset v,((Hᶜ.neighborFinset v).filter (H.Adj x)).card) +
      2*(∑ v : Fin 18,H.degree v*H.degree v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    calc (∑ v : Fin 18,6*H.degree v)+1080
        = ∑ v : Fin 18,(6*H.degree v+60):=by simp [sum_add_distrib]
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  omega
theorem fifteen_25_structure_sub (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 7) (v : Fin 20)
    (hv4 : G.degree v=4)
    (hB50 : (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card)=50) :
    (∀ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card=3 ∨
      ((Gᶜ.neighborFinset v).filter (G.Adj x)).card=4) ∧
    ∃ r ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj r)).card=3 ∧
      (∑ u ∈ (Gᶜ.neighborFinset v).filter (G.Adj r),((Gᶜ.neighborFinset v).filter (G.Adj u)).card)=10:=by
  let B:=Gᶜ.neighborFinset v
  have hBc : B.card=15:=by have : B.card+G.degree v+1=20:=nonnbr_card_eq G v; omega
  have hBeq : Fintype.card B=15:=by simpa [Fintype.card_coe] using hBc
  let e : Fin 15 ≃ B:=(Fintype.equivFinOfCardEq hBeq).symm
  let f : Fin 15 ↪ Fin 20:=⟨fun i => (e i).val,fun i j hij => e.injective (Subtype.ext hij)⟩
  let H : SimpleGraph (Fin 15):=G.comap f
  have hHtf : H.CliqueFree 3:=CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained ht
  have hHno : Hᶜ.CliqueFree 6:=by
    intro s hs
    apply nonnbr_no_clique G hc v (s.map f)
    · intro x hx; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx; exact (e i).property
    · refine ⟨?_,(Finset.card_map _).trans hs.card_eq⟩
      intro x hx y hy hxy
      obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hy
      exact ⟨hxy,(hs.isClique hi hj (fun h => hxy (congrArg f h))).2⟩
  have hdeg_e : ∀ i : Fin 15,H.degree i=(B.filter (G.Adj (e i).val)).card:=by
    intro i; rw [← H.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter]
    refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨(e j).property,(mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
    · intro y hy; obtain ⟨hyB,hadj⟩:=mem_filter.mp hy
      refine ⟨e.symm ⟨y,hyB⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
      change G.Adj (e i).val (e (e.symm ⟨y,hyB⟩)).val; simpa using hadj
  have hH50 : (∑ i : Fin 15,H.degree i)=50:=by
    calc (∑ i : Fin 15,H.degree i)
        = ∑ i : Fin 15,(B.filter (G.Adj (e i).val)).card:=sum_congr rfl (fun i _ => hdeg_e i)
      _=∑ x : B,(B.filter (G.Adj x.val)).card:=Equiv.sum_comp e (fun x : B => (B.filter (G.Adj x.val)).card)
      _=∑ x ∈ B,(B.filter (G.Adj x)).card:=Finset.sum_coe_sort B (fun x => (B.filter (G.Adj x)).card)
      _=50:=hB50
  obtain ⟨hall34,r0,hr0_3,hr0_sum⟩:=fifteen_25_structure_fin H hHtf hHno hH50
  refine ⟨?_,(e r0).val,(e r0).property,?_,?_⟩
  · intro x hx; have h:=hall34 (e.symm ⟨x,hx⟩); rw [hdeg_e] at h; simpa using h
  · rw [← hdeg_e r0]; exact hr0_3
  · rw [← hr0_sum]
    refine Finset.sum_bij (fun u hu => e.symm ⟨u,(mem_filter.mp hu).1⟩) ?_ ?_ ?_ ?_
    · intro u hu; obtain ⟨huB,hadj⟩:=mem_filter.mp hu
      rw [H.mem_neighborFinset]; change G.Adj (e r0).val (e (e.symm ⟨u,huB⟩)).val; simpa using hadj
    · intro u1 hu1 u2 hu2 heq; have:=congrArg (fun k => (e k).val) heq; simpa using this
    · intro j hj; have hadj : G.Adj (e r0).val (e j).val:=(H.mem_neighborFinset r0 j).mp hj
      refine ⟨(e j).val,mem_filter.mpr ⟨(e j).property,hadj⟩,by simp⟩
    · intro u hu; rw [hdeg_e]; simp [B]
private lemma e36_13 (G : SimpleGraph (Fin 13)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    30 ≤ ∑ x : Fin 13,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 13,
      2*G.degree v+24 ≤
        (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=0∨G.degree v=1∨G.degree v=2 ∨
        G.degree v=3∨G.degree v=4∨G.degree v=5:=by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
    · have hBc : (Gᶜ.neighborFinset v).card=12:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_12
      rw [h0]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=11:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_11
      rw [h1]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=10:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_10
      rw [h2]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=9:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_9
      rw [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=8:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_8
      rw [h4]; omega
    · rw [h5]; omega
  have htot : 2*(∑ v : Fin 13,G.degree v)+312 ≤
      (∑ v : Fin 13,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 13,G.degree v*G.degree v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    calc (∑ v : Fin 13,2*G.degree v)+312
        = ∑ v : Fin 13,(2*G.degree v+24):=by simp [sum_add_distrib]
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  obtain ⟨k,hk⟩:=deg_sum_even G
  omega
private lemma e36_17_elem (G : SimpleGraph (Fin 17)) (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    76 ≤ ∑ x : Fin 17,G.degree x:=by
  have hid:=sum_nonnbr_edge_sum_eq G ht
  have hpt : ∀ v : Fin 17,
      8*G.degree v+40 ≤
        (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(G.degree v*G.degree v):=by
    intro v
    have hd:=deg_lt_of_noIndep G ht hc v
    have hB:=nonnbr_card_lt G ht hc v r35
    have hsum:=nonnbr_card_eq G v
    have hcases : G.degree v=3∨G.degree v=4∨G.degree v=5:=by omega
    rcases hcases with h3 | h4 | h5
    · have hBc : (Gᶜ.neighborFinset v).card=13:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_13
      rw [h3]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=12:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_12
      rw [h4]; omega
    · have hBc : (Gᶜ.neighborFinset v).card=11:=by omega
      have hge:=nonnbr_deg_sum_ge G ht hc v hBc e35_11
      rw [h5]; omega
  have htot : 8*(∑ v : Fin 17,G.degree v)+680 ≤
      (∑ v : Fin 17,∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2*(∑ v : Fin 17,G.degree v*G.degree v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    calc (∑ v : Fin 17,8*G.degree v)+680
        = ∑ v : Fin 17,(8*G.degree v+40):=by simp [sum_add_distrib]
      _ ≤ _:=sum_le_sum (fun v _ => hpt v)
  obtain ⟨k,hk⟩:=deg_sum_even G
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem e37_20_of_hyp
    (he36_16 : ∀ H : SimpleGraph (Fin 16),H.CliqueFree 3→Hᶜ.CliqueFree 6→64 ≤ ∑ x : Fin 16,H.degree x)
    (hno16_3ext : ∀ (G : SimpleGraph (Fin 20)),G.CliqueFree 3→Gᶜ.CliqueFree 7 →
      ∀ v : Fin 20,G.degree v=3 →
      (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) ≤ 66 →
      (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
        2*(∑ u ∈ G.neighborFinset v,G.degree u) ≤ 86→False)
    (hno15_4ext : ∀ (G : SimpleGraph (Fin 20)),G.CliqueFree 3→Gᶜ.CliqueFree 7 →
      ∀ v : Fin 20,G.degree v=4 →
      (∑ u ∈ G.neighborFinset v,G.degree u) ≤ 18 →
      (∑ x ∈ Gᶜ.neighborFinset v,((Gᶜ.neighborFinset v).filter (G.Adj x)).card)=50→False) :
    ∀ Q : SimpleGraph (Fin 20),Q.CliqueFree 3 →
      (∑ x : Fin 20,(univ.filter (Q.Adj x)).card) < 88 →
      ∃ s,Q.IsNIndepSet 7 s:=by
  intro Q hQ hsum_lt
  by_contra hc
  rw [← noIndep_iff_not_exists] at hc
  have hdeg_eq : ∀ x : Fin 20,(univ.filter (Q.Adj x)).card=Q.degree x:=fun x => by
    rw [← Q.neighborFinset_eq_filter,Q.card_neighborFinset_eq_degree]
  simp only [hdeg_eq] at hsum_lt
  obtain ⟨k,hk⟩:=deg_sum_even Q
  have hdeg_rng : ∀ v : Fin 20,2 ≤ Q.degree v∧Q.degree v ≤ 6:=by
    intro v
    have hd:=deg_lt_of_noIndep Q hQ hc v
    have hsum:=nonnbr_card_eq Q v
    have hge2 : 2 ≤ Q.degree v:=by
      by_contra hlt2
      have hBge18 : 18 ≤ (Qᶜ.neighborFinset v).card:=by omega
      obtain ⟨B18,hB18sub,hB18c⟩:=exists_subset_card_eq hBge18
      obtain ⟨H,hHtf,hHno,hHeq⟩ :=
        induced_subset_props Q hQ B18 hB18c (fun s hs => nonnbr_no_clique Q hc v s (hs.trans hB18sub))
      have h90:=e36_18_ge_90 H hHtf hHno
      have hle_all : (∑ x ∈ B18,(B18.filter (Q.Adj x)).card) ≤ ∑ x : Fin 20,Q.degree x:=by
        calc (∑ x ∈ B18,(B18.filter (Q.Adj x)).card)
            ≤ ∑ x ∈ B18,Q.degree x:=sum_le_sum (fun x _ => by
                rw [← Q.card_neighborFinset_eq_degree,Q.neighborFinset_eq_filter]
                exact card_le_card (Finset.filter_subset_filter _ (subset_univ _)))
          _ ≤ ∑ x ∈ univ,Q.degree x:=Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    omega
  let S2:=univ.filter (fun v : Fin 20 => Q.degree v=2)
  let S3:=univ.filter (fun v : Fin 20 => Q.degree v=3)
  let S4:=univ.filter (fun v : Fin 20 => Q.degree v=4)
  let S5:=univ.filter (fun v : Fin 20 => Q.degree v=5)
  let S6:=univ.filter (fun v : Fin 20 => Q.degree v=6)
  have hcard20 : S2.card+S3.card+S4.card+S5.card+S6.card=20:=by
    have h1 : ∀ v : Fin 20,
        (if Q.degree v=2 then 1 else 0)+(if Q.degree v=3 then 1 else 0) +
        (if Q.degree v=4 then 1 else 0)+(if Q.degree v=5 then 1 else 0) +
        (if Q.degree v=6 then 1 else 0)=1:=by
      intro v; have:=hdeg_rng v; split_ifs <;> omega
    have h2:=sum_congr (s₁:=univ) (s₂:=univ) rfl (fun v _ => h1 v)
    simp only [sum_add_distrib,← card_filter,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h2
    exact h2
  have hdegsum : 2*S2.card+3*S3.card+4*S4.card+5*S5.card+6*S6.card=∑ v : Fin 20,Q.degree v:=by
    have h1 : ∀ v : Fin 20,
        (if Q.degree v=2 then 2 else 0)+(if Q.degree v=3 then 3 else 0) +
        (if Q.degree v=4 then 4 else 0)+(if Q.degree v=5 then 5 else 0) +
        (if Q.degree v=6 then 6 else 0)=Q.degree v:=by
      intro v; have:=hdeg_rng v; split_ifs <;> omega
    have h2:=sum_congr (s₁:=univ) (s₂:=univ) rfl (fun v _ => h1 v)
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at h2
    change S2.card*2+S3.card*3+S4.card*4+S5.card*5+S6.card*6=∑ v : Fin 20,Q.degree v at h2
    omega
  have havg : 84*S2.card+82*S3.card+82*S4.card+90*S5.card+102*S6.card ≤
      20*(∑ v : Fin 20,Q.degree v):=by
    have hid:=sum_nonnbr_edge_sum_eq Q hQ
    rw [← hid,mul_sum,← sum_add_distrib]
    have hpt : ∀ v : Fin 20,
        ((if Q.degree v=2 then 84 else 0)+(if Q.degree v=3 then 82 else 0) +
         (if Q.degree v=4 then 82 else 0)+(if Q.degree v=5 then 90 else 0) +
         (if Q.degree v=6 then 102 else 0)) ≤
        (∑ x ∈ Qᶜ.neighborFinset v,((Qᶜ.neighborFinset v).filter (Q.Adj x)).card) +
        2*(Q.degree v*Q.degree v):=by
      intro v
      have hr:=hdeg_rng v
      have hsum:=nonnbr_card_eq Q v
      have hcases : Q.degree v=2∨Q.degree v=3∨Q.degree v=4∨Q.degree v=5∨Q.degree v=6:=by omega
      rcases hcases with h2 | h3 | h4 | h5 | h6
      · have hBc : (Qᶜ.neighborFinset v).card=17:=by omega
        have hge:=nonnbr_deg_sum_ge Q hQ hc v hBc e36_17_elem
        simp [h2]; omega
      · have hBc : (Qᶜ.neighborFinset v).card=16:=by omega
        have hge:=nonnbr_deg_sum_ge Q hQ hc v hBc he36_16
        simp [h3]; omega
      · have hBc : (Qᶜ.neighborFinset v).card=15:=by omega
        have hge:=nonnbr_deg_sum_ge Q hQ hc v hBc e36_15
        simp [h4]; omega
      · have hBc : (Qᶜ.neighborFinset v).card=14:=by omega
        have hge:=nonnbr_deg_sum_ge Q hQ hc v hBc e36_14
        simp [h5]; omega
      · have hBc : (Qᶜ.neighborFinset v).card=13:=by omega
        have hge:=nonnbr_deg_sum_ge Q hQ hc v hBc e36_13
        simp [h6]; omega
    have hle:=sum_le_sum (fun v (_ : v ∈ univ) => hpt v)
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hle
    change S2.card*84+S3.card*82+S4.card*82+S5.card*90+S6.card*102 ≤ _ at hle
    rw [sum_add_distrib]
    linarith
  have hS2_zero : S2.card=0:=by
    by_contra hne
    obtain ⟨v,hv⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
    have hv2 : Q.degree v=2:=(mem_filter.mp hv).2
    have hBc : (Qᶜ.neighborFinset v).card=17:=by have:=nonnbr_card_eq Q v; omega
    have hBge:=nonnbr_deg_sum_ge Q hQ hc v hBc e36_17_elem
    have hvid:=nonnbr_edge_sum_eq Q hQ v
    have hNsum : ∑ u ∈ Q.neighborFinset v,Q.degree u ≤ 5:=by omega
    have hNcard : (Q.neighborFinset v).card=2:=by rw [Q.card_neighborFinset_eq_degree,hv2]
    have hex_n2 : ∃ u ∈ Q.neighborFinset v,Q.degree u=2:=by
      by_contra hno
      push Not at hno
      have hge6 : 6 ≤ ∑ u ∈ Q.neighborFinset v,Q.degree u:=by
        calc 6=∑ _u ∈ Q.neighborFinset v,3:=by simp [hNcard]
          _ ≤ _:=sum_le_sum (fun u hu => by have:=hdeg_rng u; have:=hno u hu; omega)
      omega
    obtain ⟨u,huN,hu2⟩:=hex_n2
    have huv : u≠v:=(Q.ne_of_adj ((Q.mem_neighborFinset v u).mp huN)).symm
    have hsub : ({v,u} : Finset (Fin 20))⊆S2:=by
      intro x hx; simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact mem_filter.mpr ⟨mem_univ _,hu2⟩
    have hS2_ge2 : 2 ≤ S2.card:=by
      have:=card_le_card hsub; rw [card_pair huv.symm] at this; exact this
    omega
  have hdeg_ge3 : ∀ v : Fin 20,3 ≤ Q.degree v:=by
    intro v; by_contra hlt3
    have hv2 : Q.degree v=2:=by have:=hdeg_rng v; omega
    have : 0 < S2.card:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv2⟩⟩
    omega
  have hS3_zero : S3.card=0:=by
    by_contra hne
    have hS3_pos : 0 < S3.card:=Nat.pos_of_ne_zero hne
    have hS3_ge2 : 2 ≤ S3.card:=by
      obtain ⟨v,hv⟩:=card_pos.mp hS3_pos
      have hv3 : Q.degree v=3:=(mem_filter.mp hv).2
      have hBc : (Qᶜ.neighborFinset v).card=16:=by have:=nonnbr_card_eq Q v; omega
      have hBge:=nonnbr_deg_sum_ge Q hQ hc v hBc he36_16
      have hvid:=nonnbr_edge_sum_eq Q hQ v
      have hNsum : ∑ u ∈ Q.neighborFinset v,Q.degree u ≤ 11:=by omega
      have hNcard : (Q.neighborFinset v).card=3:=by rw [Q.card_neighborFinset_eq_degree,hv3]
      have hex_n3 : ∃ u ∈ Q.neighborFinset v,Q.degree u=3:=by
        by_contra hno; push Not at hno
        have hge12 : 12 ≤ ∑ u ∈ Q.neighborFinset v,Q.degree u:=by
          calc 12=∑ _u ∈ Q.neighborFinset v,4:=by simp [hNcard]
            _ ≤ _:=sum_le_sum (fun u hu => by have:=hdeg_ge3 u; have:=hno u hu; omega)
        omega
      obtain ⟨u,huN,hu3⟩:=hex_n3
      have huv : v≠u:=Q.ne_of_adj ((Q.mem_neighborFinset v u).mp huN)
      have hsub : ({v,u} : Finset (Fin 20))⊆S3:=by
        intro x hx; simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv
        · exact mem_filter.mpr ⟨mem_univ _,hu3⟩
      have:=card_le_card hsub; rw [card_pair huv] at this; exact this
    have hS3_le4 : S3.card ≤ 4:=by omega
    have hex_le2 : ∃ v ∈ S3,(S3.filter (Q.Adj v)).card ≤ 2:=by
      obtain ⟨v0,hv0⟩:=card_pos.mp hS3_pos
      by_cases hle : (S3.filter (Q.Adj v0)).card ≤ 2
      · exact ⟨v0,hv0,hle⟩
      · have hge3 : 3 ≤ (S3.filter (Q.Adj v0)).card:=by omega
        obtain ⟨u,hu⟩:=card_pos.mp (show 0 < (S3.filter (Q.Adj v0)).card by omega)
        have huS3 : u ∈ S3:=(mem_filter.mp hu).1
        have hv0u : Q.Adj v0 u:=(mem_filter.mp hu).2
        refine ⟨u,huS3,?_⟩
        have hdisj : Disjoint (S3.filter (Q.Adj u)) (S3.filter (Q.Adj v0)):=by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact hQ _ (is3Clique_triple_iff.mpr ⟨hv0u,(mem_filter.mp hw2).2,(mem_filter.mp hw1).2⟩)
        have hsub : S3.filter (Q.Adj u)∪S3.filter (Q.Adj v0)⊆S3 :=
          Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
        have hle4:=card_le_card hsub
        rw [card_union_of_disjoint hdisj] at hle4
        omega
    obtain ⟨v,hv,hv_le2⟩:=hex_le2
    have hv3 : Q.degree v=3:=(mem_filter.mp hv).2
    have hNcard : (Q.neighborFinset v).card=3:=by rw [Q.card_neighborFinset_eq_degree,hv3]
    have hNsum_ge10 : 10 ≤ ∑ u ∈ Q.neighborFinset v,Q.degree u:=by
      have h1 : ∀ u ∈ Q.neighborFinset v,4 ≤ Q.degree u+if Q.degree u=3 then 1 else 0:=by
        intro u _; have:=hdeg_ge3 u; split_ifs <;> omega
      have h2:=sum_le_sum h1
      simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hNcard] at h2
      have heq_f : (Q.neighborFinset v).filter (fun u => Q.degree u=3)=S3.filter (Q.Adj v):=by
        ext u; simp only [S3,mem_filter,Q.mem_neighborFinset,mem_univ,true_and]; exact and_comm
      rw [heq_f] at h2
      omega
    have hvid:=nonnbr_edge_sum_eq Q hQ v
    exact hno16_3ext Q hQ hc v hv3 (by omega) (by omega)
  have hdeg_ge4 : ∀ v : Fin 20,4 ≤ Q.degree v:=by
    intro v; by_contra hlt4
    have hv3 : Q.degree v=3:=by have:=hdeg_ge3 v; omega
    have : 0 < S3.card:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv3⟩⟩
    omega
  have hsum_rng : (∑ v : Fin 20,Q.degree v)=84∨(∑ v : Fin 20,Q.degree v)=86:=by omega
  have hS4_Bge52 : ∀ v ∈ S4,52 ≤ ∑ x ∈ Qᶜ.neighborFinset v,((Qᶜ.neighborFinset v).filter (Q.Adj x)).card:=by
    intro v hv
    have hv4 : Q.degree v=4:=(mem_filter.mp hv).2
    have hBc : (Qᶜ.neighborFinset v).card=15:=by have:=nonnbr_card_eq Q v; omega
    have hBge:=nonnbr_deg_sum_ge Q hQ hc v hBc e36_15
    have hvid:=nonnbr_edge_sum_eq Q hQ v
    have hevB : Even (∑ x ∈ Qᶜ.neighborFinset v,((Qᶜ.neighborFinset v).filter (Q.Adj x)).card):=by
      obtain ⟨m,hm⟩:=deg_sum_even Q
      refine ⟨m - ∑ u ∈ Q.neighborFinset v,Q.degree u,?_⟩
      omega
    obtain ⟨b,hb⟩:=hevB
    by_contra hlt52
    have hB50 : (∑ x ∈ Qᶜ.neighborFinset v,((Qᶜ.neighborFinset v).filter (Q.Adj x)).card)=50:=by omega
    exact hno15_4ext Q hQ hc v hv4 (by omega) hB50
  have hsum86 : ∑ v : Fin 20,Q.degree v=86:=by
    rcases hsum_rng with h84 | h86
    · exfalso
      let Hi:=univ.filter (fun v : Fin 20 => 5 ≤ Q.degree v)
      have hHi_c : Hi.card=S5.card+S6.card:=by
        have hdisj : Disjoint S5 S6:=by
          rw [Finset.disjoint_left]; intro x h1 h2
          have:=(mem_filter.mp h1).2; have:=(mem_filter.mp h2).2; omega
        have hun : Hi=S5∪S6:=by
          ext x; simp only [Hi,S5,S6,mem_union,mem_filter,mem_univ,true_and]
          have:=hdeg_rng x; omega
        rw [hun,card_union_of_disjoint hdisj]
      obtain ⟨w,hw⟩:=card_pos.mp (show 0 < Hi.card by omega)
      have hw5 : 5 ≤ Q.degree w:=(mem_filter.mp hw).2
      have hNsub : Q.neighborFinset w⊆Hi:=by
        intro v hvN
        have hwv : Q.Adj w v:=(Q.mem_neighborFinset w v).mp hvN
        by_contra hv_notHi
        have hv4 : Q.degree v=4:=by
          have:=hdeg_ge4 v; simp only [Hi,mem_filter,mem_univ,true_and] at hv_notHi; omega
        have hvS4 : v ∈ S4:=mem_filter.mpr ⟨mem_univ _,hv4⟩
        have hB52:=hS4_Bge52 v hvS4
        have hvid:=nonnbr_edge_sum_eq Q hQ v
        have hNcard : (Q.neighborFinset v).card=4:=by rw [Q.card_neighborFinset_eq_degree,hv4]
        have hge17 : 17 ≤ ∑ u ∈ Q.neighborFinset v,Q.degree u:=by
          have h1 : ∀ u ∈ Q.neighborFinset v,4 ≤ Q.degree u:=fun u _ => hdeg_ge4 u
          have hw_in : w ∈ Q.neighborFinset v:=(Q.mem_neighborFinset v w).mpr hwv.symm
          have hlt:=sum_lt_sum h1 ⟨w,hw_in,by omega⟩
          simp [hNcard] at hlt; omega
        omega
      have hle_Hi:=card_le_card hNsub
      rw [Q.card_neighborFinset_eq_degree] at hle_Hi
      omega
    · exact h86
  have hS4_no_S6 : ∀ v ∈ S4,∀ w ∈ S6,¬ Q.Adj v w:=by
    intro v hv w hw hvw
    have hv4 : Q.degree v=4:=(mem_filter.mp hv).2
    have hw6 : Q.degree w=6:=(mem_filter.mp hw).2
    have hB52:=hS4_Bge52 v hv
    have hvid:=nonnbr_edge_sum_eq Q hQ v
    have hNcard : (Q.neighborFinset v).card=4:=by rw [Q.card_neighborFinset_eq_degree,hv4]
    have hw_in : w ∈ Q.neighborFinset v:=(Q.mem_neighborFinset v w).mpr hvw
    have hge18 : 18 ≤ ∑ u ∈ Q.neighborFinset v,Q.degree u:=by
      have hsplit:=add_sum_erase (Q.neighborFinset v) (fun u => Q.degree u) hw_in
      have hrest : 12 ≤ ∑ u ∈ (Q.neighborFinset v).erase w,Q.degree u:=by
        calc 12=∑ _u ∈ (Q.neighborFinset v).erase w,4:=by
              rw [sum_const,card_erase_of_mem hw_in,hNcard]; simp
          _ ≤ _:=sum_le_sum (fun u _ => hdeg_ge4 u)
      omega
    omega
  have hS6_zero : S6.card=0:=by
    by_contra hne
    obtain ⟨w,hw⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
    have hw6 : Q.degree w=6:=(mem_filter.mp hw).2
    let Hi:=univ.filter (fun v : Fin 20 => 5 ≤ Q.degree v)
    have hHi_c : Hi.card=S5.card+S6.card:=by
      have hdisj : Disjoint S5 S6:=by
        rw [Finset.disjoint_left]; intro x h1 h2
        have:=(mem_filter.mp h1).2; have:=(mem_filter.mp h2).2; omega
      have hun : Hi=S5∪S6:=by
        ext x; simp only [Hi,S5,S6,mem_union,mem_filter,mem_univ,true_and]
        have:=hdeg_rng x; omega
      rw [hun,card_union_of_disjoint hdisj]
    have hNsub : Q.neighborFinset w⊆Hi.erase w:=by
      intro v hvN
      have hwv : Q.Adj w v:=(Q.mem_neighborFinset w v).mp hvN
      refine mem_erase.mpr ⟨hwv.ne.symm,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      by_contra hlt5
      have hv4 : Q.degree v=4:=by have:=hdeg_ge4 v; omega
      exact hS4_no_S6 v (mem_filter.mpr ⟨mem_univ _,hv4⟩) w hw hwv.symm
    have hle:=card_le_card hNsub
    have hwHi : w ∈ Hi:=mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [Q.card_neighborFinset_eq_degree,hw6,card_erase_of_mem hwHi] at hle
    omega
  have hS4_14 : S4.card=14:=by omega
  have hS5_6 : S5.card=6:=by omega
  have hall45 : ∀ v : Fin 20,Q.degree v=4∨Q.degree v=5:=by
    intro v; have:=hdeg_ge4 v; have:=hdeg_rng v
    by_contra hnot
    have hv6 : Q.degree v=6:=by omega
    have : 0 < S6.card:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv6⟩⟩
    omega
  have hS4_S5_le1 : ∀ v ∈ S4,(S5.filter (Q.Adj v)).card ≤ 1:=by
    intro v hv
    have hv4 : Q.degree v=4:=(mem_filter.mp hv).2
    have hB52:=hS4_Bge52 v hv
    have hvid:=nonnbr_edge_sum_eq Q hQ v
    have hNcard : (Q.neighborFinset v).card=4:=by rw [Q.card_neighborFinset_eq_degree,hv4]
    have h1 : ∀ u ∈ Q.neighborFinset v,Q.degree u=4+if Q.degree u=5 then 1 else 0:=by
      intro u _; rcases hall45 u with h | h <;> simp [h]
    have h2:=sum_congr (s₁:=Q.neighborFinset v) (s₂:=Q.neighborFinset v) rfl h1
    simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hNcard] at h2
    have heq_f : (Q.neighborFinset v).filter (fun u => Q.degree u=5)=S5.filter (Q.Adj v):=by
      ext u; simp only [S5,mem_filter,Q.mem_neighborFinset,mem_univ,true_and]; exact and_comm
    rw [heq_f] at h2
    omega
  have hS5_S5_le3 : ∀ w ∈ S5,(S5.filter (Q.Adj w)).card ≤ 3:=by
    intro w hw
    have hw5 : Q.degree w=5:=(mem_filter.mp hw).2
    have hBc : (Qᶜ.neighborFinset w).card=14:=by have:=nonnbr_card_eq Q w; omega
    have hBge:=nonnbr_deg_sum_ge Q hQ hc w hBc e36_14
    have hvid:=nonnbr_edge_sum_eq Q hQ w
    have hNcard : (Q.neighborFinset w).card=5:=by rw [Q.card_neighborFinset_eq_degree,hw5]
    have h1 : ∀ u ∈ Q.neighborFinset w,Q.degree u=4+if Q.degree u=5 then 1 else 0:=by
      intro u _; rcases hall45 u with h | h <;> simp [h]
    have h2:=sum_congr (s₁:=Q.neighborFinset w) (s₂:=Q.neighborFinset w) rfl h1
    simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hNcard] at h2
    have heq_f : (Q.neighborFinset w).filter (fun u => Q.degree u=5)=S5.filter (Q.Adj w):=by
      ext u; simp only [S5,mem_filter,Q.mem_neighborFinset,mem_univ,true_and]; exact and_comm
    rw [heq_f] at h2
    omega
  have hS5_degsum_ge16 : 16 ≤ ∑ w ∈ S5,(S5.filter (Q.Adj w)).card:=by
    have hsplit : ∀ w ∈ S5,(S5.filter (Q.Adj w)).card+(S4.filter (Q.Adj w)).card=5:=by
      intro w hw
      have hw5 : Q.degree w=5:=(mem_filter.mp hw).2
      have hdisj : Disjoint (S5.filter (Q.Adj w)) (S4.filter (Q.Adj w)):=by
        rw [Finset.disjoint_left]; intro u h1 h2
        have:=(mem_filter.mp (mem_filter.mp h1).1).2
        have:=(mem_filter.mp (mem_filter.mp h2).1).2; omega
      have hun : S5.filter (Q.Adj w)∪S4.filter (Q.Adj w)=Q.neighborFinset w:=by
        ext u; simp only [S5,S4,mem_union,mem_filter,Q.mem_neighborFinset,mem_univ,true_and]
        rcases hall45 u with h | h <;> simp [h]
      rw [← card_union_of_disjoint hdisj,hun,Q.card_neighborFinset_eq_degree,hw5]
    have hsum30 : (∑ w ∈ S5,(S5.filter (Q.Adj w)).card)+(∑ w ∈ S5,(S4.filter (Q.Adj w)).card)=30:=by
      rw [← sum_add_distrib]
      calc ∑ w ∈ S5,((S5.filter (Q.Adj w)).card+(S4.filter (Q.Adj w)).card)
          = ∑ _w ∈ S5,5:=sum_congr rfl hsplit
        _=30:=by simp [hS5_6]
    have hcross : (∑ w ∈ S5,(S4.filter (Q.Adj w)).card)=∑ v ∈ S4,(S5.filter (Q.Adj v)).card:=by
      simp only [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => by simp only [Q.adj_comm]
    have hle14 : (∑ v ∈ S4,(S5.filter (Q.Adj v)).card) ≤ 14:=by
      calc ∑ v ∈ S4,(S5.filter (Q.Adj v)).card ≤ ∑ _v ∈ S4,1:=sum_le_sum hS4_S5_le1
        _=14:=by simp [hS4_14]
    omega
  have hex_a1 : ∃ a1 ∈ S5,(S5.filter (Q.Adj a1)).card=3:=by
    by_contra hno
    push Not at hno
    have hle12 : ∑ w ∈ S5,(S5.filter (Q.Adj w)).card ≤ 12:=by
      calc ∑ w ∈ S5,(S5.filter (Q.Adj w)).card ≤ ∑ _w ∈ S5,2 :=
            sum_le_sum (fun w hw => by have:=hS5_S5_le3 w hw; have:=hno w hw; omega)
        _=12:=by simp [hS5_6]
    omega
  obtain ⟨a1,ha1,ha1_3⟩:=hex_a1
  let B5:=S5.filter (Q.Adj a1)
  let A5:=S5 \ B5
  have hB5c : B5.card=3:=ha1_3
  have hB5_sub : B5⊆S5:=Finset.filter_subset ..
  have hA5c : A5.card=3:=by
    have:=Finset.card_sdiff_of_subset hB5_sub; change A5.card=S5.card - B5.card at this; omega
  have ha1_A5 : a1 ∈ A5:=mem_sdiff.mpr ⟨ha1,fun h => Q.irrefl (mem_filter.mp h).2⟩
  have hB5_ind : ∀ x ∈ B5,∀ y ∈ B5,¬ Q.Adj x y:=fun x hx y hy hadj =>
    hQ _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,hadj⟩)
  have hA5_ind : ∀ x ∈ A5,∀ y ∈ A5,¬ Q.Adj x y:=by
    intro x hx y hy hxy
    have hxS5 : x ∈ S5:=(mem_sdiff.mp hx).1
    have hyS5 : y ∈ S5:=(mem_sdiff.mp hy).1
    have hx_ne : x≠a1:=fun h => by
      subst h; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyS5,hxy⟩)
    have hy_ne : y≠a1:=fun h => by
      subst h; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxS5,hxy.symm⟩)
    have hA5_eq : A5={a1,x,y}:=by
      have hsub : ({a1,x,y} : Finset (Fin 20))⊆A5:=by
        intro z hz; simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 : ({a1,x,y} : Finset (Fin 20)).card=3:=by simp [hx_ne.symm,hy_ne.symm,hxy.ne]
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    have hB_le2 : ∀ b ∈ B5,(S5.filter (Q.Adj b)).card ≤ 2:=by
      intro b hb
      have hsub : S5.filter (Q.Adj b)⊆{a1,x,y}:=by
        intro z hz
        obtain ⟨hzS5,hbz⟩:=mem_filter.mp hz
        by_contra hnot
        have hzB : z ∈ B5:=by
          have : z∉A5:=by rwa [hA5_eq]
          by_contra hznotB; exact this (mem_sdiff.mpr ⟨hzS5,hznotB⟩)
        exact hB5_ind b hb z hzB hbz
      have hnot_both : ¬ (x ∈ S5.filter (Q.Adj b)∧y ∈ S5.filter (Q.Adj b)):=by
        rintro ⟨h1,h2⟩
        exact hQ _ (is3Clique_triple_iff.mpr ⟨hxy,(mem_filter.mp h1).2.symm,(mem_filter.mp h2).2.symm⟩)
      by_cases hbx : x ∈ S5.filter (Q.Adj b)
      · have hby : y∉S5.filter (Q.Adj b):=fun h => hnot_both ⟨hbx,h⟩
        have hsub2 : S5.filter (Q.Adj b)⊆{a1,x}:=by
          intro z hz; have:=hsub hz; simp only [mem_insert,mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hby hz).elim
        exact le_trans (card_le_card hsub2) (Finset.card_le_two)
      · have hsub2 : S5.filter (Q.Adj b)⊆{a1,y}:=by
          intro z hz; have:=hsub hz; simp only [mem_insert,mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hbx hz).elim
          · exact Or.inr rfl
        exact le_trans (card_le_card hsub2) (Finset.card_le_two)
    have hxy_sum : (S5.filter (Q.Adj x)).card+(S5.filter (Q.Adj y)).card ≤ 5:=by
      have hdisj : Disjoint (B5.filter (Q.Adj x)) (B5.filter (Q.Adj y)):=by
        rw [Finset.disjoint_left]; intro b h1 h2
        exact hQ _ (is3Clique_triple_iff.mpr ⟨hxy,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩)
      have hB_le3 : (B5.filter (Q.Adj x)).card+(B5.filter (Q.Adj y)).card ≤ 3:=by
        rw [← card_union_of_disjoint hdisj]
        exact le_trans (card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))) (by omega)
      have hx_sub : S5.filter (Q.Adj x)⊆insert y (B5.filter (Q.Adj x)):=by
        intro z hz; obtain ⟨hzS5,hxz⟩:=mem_filter.mp hz
        by_cases hzy : z=y
        · exact mem_insert.mpr (Or.inl hzy)
        · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨?_,hxz⟩))
          by_contra hz_notB
          have hzA : z ∈ A5:=mem_sdiff.mpr ⟨hzS5,hz_notB⟩
          rw [hA5_eq] at hzA; simp only [mem_insert,mem_singleton] at hzA
          rcases hzA with rfl | rfl | rfl
          · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxS5,hxz.symm⟩)
          · exact Q.irrefl hxz
          · exact hzy rfl
      have hy_sub : S5.filter (Q.Adj y)⊆insert x (B5.filter (Q.Adj y)):=by
        intro z hz; obtain ⟨hzS5,hyz⟩:=mem_filter.mp hz
        by_cases hzx : z=x
        · exact mem_insert.mpr (Or.inl hzx)
        · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨?_,hyz⟩))
          by_contra hz_notB
          have hzA : z ∈ A5:=mem_sdiff.mpr ⟨hzS5,hz_notB⟩
          rw [hA5_eq] at hzA; simp only [mem_insert,mem_singleton] at hzA
          rcases hzA with rfl | rfl | rfl
          · exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyS5,hyz.symm⟩)
          · exact hzx rfl
          · exact Q.irrefl hyz
      have hx_le:=le_trans (card_le_card hx_sub) (Finset.card_insert_le ..)
      have hy_le:=le_trans (card_le_card hy_sub) (Finset.card_insert_le ..)
      omega
    have hdisj_AB : Disjoint A5 B5:=Finset.sdiff_disjoint
    have hun_AB : A5∪B5=S5:=Finset.sdiff_union_of_subset hB5_sub
    have hsum_le14 : ∑ w ∈ S5,(S5.filter (Q.Adj w)).card ≤ 14:=by
      have hsp : (∑ w ∈ S5,(S5.filter (Q.Adj w)).card) =
          (∑ a ∈ A5,(S5.filter (Q.Adj a)).card)+(∑ b ∈ B5,(S5.filter (Q.Adj b)).card):=by
        calc ∑ w ∈ S5,(S5.filter (Q.Adj w)).card
            = ∑ w ∈ A5∪B5,(S5.filter (Q.Adj w)).card:=by rw [hun_AB]
          _=_:=sum_union hdisj_AB
      have hBsum : ∑ b ∈ B5,(S5.filter (Q.Adj b)).card ≤ 6:=by
        calc ∑ b ∈ B5,(S5.filter (Q.Adj b)).card ≤ ∑ _b ∈ B5,2:=sum_le_sum hB_le2
          _=6:=by simp [hB5c]
      have hAsum : ∑ a ∈ A5,(S5.filter (Q.Adj a)).card ≤ 8:=by
        rw [hA5_eq,sum_insert (by simp [hx_ne.symm,hy_ne.symm]),sum_pair hxy.ne]
        omega
      omega
    omega
  have hA5_sum_ge8 : 8 ≤ ∑ a ∈ A5,(S5.filter (Q.Adj a)).card:=by
    have hdisj_AB : Disjoint A5 B5:=Finset.sdiff_disjoint
    have hun_AB : A5∪B5=S5:=Finset.sdiff_union_of_subset hB5_sub
    have hcross : (∑ a ∈ A5,(S5.filter (Q.Adj a)).card)=∑ b ∈ B5,(S5.filter (Q.Adj b)).card:=by
      have ha_eq : ∀ a ∈ A5,S5.filter (Q.Adj a)=B5.filter (Q.Adj a):=by
        intro a ha; ext u; simp only [mem_filter]
        constructor
        · intro ⟨huS5,hau⟩
          refine ⟨?_,hau⟩
          by_contra hu_notB; exact hA5_ind a ha u (mem_sdiff.mpr ⟨huS5,hu_notB⟩) hau
        · intro ⟨huB,hau⟩; exact ⟨hB5_sub huB,hau⟩
      have hb_eq : ∀ b ∈ B5,S5.filter (Q.Adj b)=A5.filter (Q.Adj b):=by
        intro b hb; ext u; simp only [mem_filter]
        constructor
        · intro ⟨huS5,hbu⟩
          exact ⟨mem_sdiff.mpr ⟨huS5,fun huB => hB5_ind b hb u huB hbu⟩,hbu⟩
        · intro ⟨huA,hbu⟩; exact ⟨(mem_sdiff.mp huA).1,hbu⟩
      rw [sum_congr rfl (fun a ha => congrArg Finset.card (ha_eq a ha)),
          sum_congr rfl (fun b hb => congrArg Finset.card (hb_eq b hb))]
      simp only [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => by simp only [Q.adj_comm]
    have hsp : (∑ w ∈ S5,(S5.filter (Q.Adj w)).card) =
        (∑ a ∈ A5,(S5.filter (Q.Adj a)).card)+(∑ b ∈ B5,(S5.filter (Q.Adj b)).card):=by
      calc ∑ w ∈ S5,(S5.filter (Q.Adj w)).card
          = ∑ w ∈ A5∪B5,(S5.filter (Q.Adj w)).card:=by rw [hun_AB]
        _=_:=sum_union hdisj_AB
    omega
  have hA5_e1 : (A5.erase a1).card=2:=by rw [card_erase_of_mem ha1_A5,hA5c]
  obtain ⟨p,q,hpq,hA5_er⟩:=card_eq_two.mp hA5_e1
  have hpA5 : p ∈ A5:=mem_of_mem_erase (by rw [hA5_er]; simp)
  have hqA5 : q ∈ A5:=mem_of_mem_erase (by rw [hA5_er]; simp)
  have hpa1 : p≠a1:=ne_of_mem_erase (by rw [hA5_er]; simp)
  have hqa1 : q≠a1:=ne_of_mem_erase (by rw [hA5_er]; simp)
  have hA5_pq : A5={a1,p,q}:=by
    rw [← Finset.insert_erase ha1_A5,hA5_er]
  have hpq_sum : (S5.filter (Q.Adj p)).card+(S5.filter (Q.Adj q)).card ≥ 5:=by
    rw [hA5_pq,sum_insert (by simp [hpa1.symm,hqa1.symm]),sum_pair hpq] at hA5_sum_ge8
    omega
  have hex_ord : ∃ a2 a3 : Fin 20,a2 ∈ A5∧a3 ∈ A5∧a1≠a2∧a1≠a3∧a2≠a3 ∧
      A5={a1,a2,a3}∧(S5.filter (Q.Adj a2)).card=3∧2 ≤ (S5.filter (Q.Adj a3)).card:=by
    have hp3:=hS5_S5_le3 p (mem_sdiff.mp hpA5).1
    have hq3:=hS5_S5_le3 q (mem_sdiff.mp hqA5).1
    by_cases hp_eq : (S5.filter (Q.Adj p)).card=3
    · exact ⟨p,q,hpA5,hqA5,hpa1.symm,hqa1.symm,hpq,hA5_pq,hp_eq,by omega⟩
    · refine ⟨q,p,hqA5,hpA5,hqa1.symm,hpa1.symm,hpq.symm,?_,by omega,by omega⟩
      rw [hA5_pq,Finset.pair_comm p q]
  obtain ⟨a2,a3,ha2_A5,ha3_A5,h12_ne,h13_ne,h23_ne,hA5_eq,ha2_3,ha3_ge2⟩:=hex_ord
  have ha2 : a2 ∈ S5:=(mem_sdiff.mp ha2_A5).1
  have ha3 : a3 ∈ S5:=(mem_sdiff.mp ha3_A5).1
  have ha3_le3 : (S5.filter (Q.Adj a3)).card ≤ 3:=hS5_S5_le3 a3 ha3
  let X1:=S4.filter (Q.Adj a1)
  let X2:=S4.filter (Q.Adj a2)
  let X3:=S4.filter (Q.Adj a3)
  let X:=X1∪X2∪X3
  let Y:=S4 \ X
  have hS4_split : ∀ w ∈ S5,(S5.filter (Q.Adj w)).card+(S4.filter (Q.Adj w)).card=5:=by
    intro w hw
    have hw5 : Q.degree w=5:=(mem_filter.mp hw).2
    have hdisj : Disjoint (S5.filter (Q.Adj w)) (S4.filter (Q.Adj w)):=by
      rw [Finset.disjoint_left]; intro u h1 h2
      have:=(mem_filter.mp (mem_filter.mp h1).1).2
      have:=(mem_filter.mp (mem_filter.mp h2).1).2; omega
    have hun : S5.filter (Q.Adj w)∪S4.filter (Q.Adj w)=Q.neighborFinset w:=by
      ext u; simp only [S5,S4,mem_union,mem_filter,Q.mem_neighborFinset,mem_univ,true_and]
      rcases hall45 u with h | h <;> simp [h]
    rw [← card_union_of_disjoint hdisj,hun,Q.card_neighborFinset_eq_degree,hw5]
  have hX1c : X1.card=2:=by have:=hS4_split a1 ha1; dsimp only [X1]; omega
  have hX2c : X2.card=2:=by have:=hS4_split a2 ha2; dsimp only [X2]; omega
  have hX3c : X3.card=5 - (S5.filter (Q.Adj a3)).card:=by have:=hS4_split a3 ha3; dsimp only [X3]; omega
  have hdisj_Xi : ∀ w1 ∈ S5,∀ w2 ∈ S5,w1≠w2→Disjoint (S4.filter (Q.Adj w1)) (S4.filter (Q.Adj w2)):=by
    intro w1 hw1 w2 hw2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvS4 : v ∈ S4:=(mem_filter.mp hv1).1
    have hsub : ({w1,w2} : Finset (Fin 20))⊆S5.filter (Q.Adj v):=by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hw1,(mem_filter.mp hv1).2.symm⟩
      · exact mem_filter.mpr ⟨hw2,(mem_filter.mp hv2).2.symm⟩
    have h2 : 2 ≤ (S5.filter (Q.Adj v)).card:=by
      have:=card_le_card hsub; rw [card_pair hne] at this; exact this
    have:=hS4_S5_le1 v hvS4; omega
  have h12 : Disjoint X1 X2:=hdisj_Xi a1 ha1 a2 ha2 h12_ne
  have h13 : Disjoint X1 X3:=hdisj_Xi a1 ha1 a3 ha3 h13_ne
  have h23 : Disjoint X2 X3:=hdisj_Xi a2 ha2 a3 ha3 h23_ne
  have hXc : X.card=X1.card+X2.card+X3.card:=by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13,h23⟩),card_union_of_disjoint h12]
  have hXsub : X⊆S4:=Finset.union_subset (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)) (Finset.filter_subset ..)
  have hYc : Y.card=14 - X.card:=by
    have:=Finset.card_sdiff_of_subset hXsub; change Y.card=S4.card - X.card at this; omega
  obtain ⟨WY,hWY,hWYc⟩:=exists_subset_card_eq (show 6 ≤ Y.card by omega)
  have hY_has3 : ∃ IY : Finset (Fin 20),IY⊆WY∧Qᶜ.IsNClique 3 IY:=by
    by_contra hno3; push Not at hno3
    obtain ⟨H,hHtf,hHno,_⟩:=induced_subset_props Q hQ WY hWYc hno3
    exact r33 H ⟨hHtf,hHno⟩
  obtain ⟨IY,hIY_sub,hIY_cl⟩:=hY_has3
  have hX1_must_hit_Y : 1 ≤ ∑ x ∈ X1,(Y.filter (Q.Adj x)).card:=by
    by_contra h0
    have hno_edge : ∀ x ∈ X1,∀ y ∈ Y,¬ Q.Adj x y:=by
      intro x hx y hy hxy
      have hpos : 0 < (Y.filter (Q.Adj x)).card:=card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩
      have hle:=single_le_sum (f:=fun z => (Y.filter (Q.Adj z)).card) (fun _ _ => Nat.zero_le _) hx
      omega
    let P:=X1∪({a2,a3} : Finset (Fin 20))
    have hdisj_X1A : Disjoint X1 ({a2,a3} : Finset (Fin 20)):=by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have h4 : Q.degree z=4:=(mem_filter.mp (mem_filter.mp hz1).1).2
      simp only [mem_insert,mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · have:=(mem_filter.mp ha2).2; omega
      · have:=(mem_filter.mp ha3).2; omega
    have hdisj_PIY : Disjoint P IY:=by
      rw [Finset.disjoint_left]; intro z hzP hzIY
      have hzY : z ∈ Y:=hWY (hIY_sub hzIY)
      rcases mem_union.mp hzP with hz1 | hzA
      · exact (mem_sdiff.mp hzY).2 (mem_union_left X3 (mem_union_left X2 hz1))
      · have h4 : Q.degree z=4:=(mem_filter.mp (mem_sdiff.mp hzY).1).2
        simp only [mem_insert,mem_singleton] at hzA
        rcases hzA with rfl | rfl
        · have:=(mem_filter.mp ha2).2; omega
        · have:=(mem_filter.mp ha3).2; omega
    apply hc (P∪IY)
    refine ⟨?_,?_⟩
    · intro u hu v hv huv
      refine ⟨huv,fun hadj => ?_⟩
      simp only [mem_coe,mem_union,P,mem_insert,mem_singleton] at hu hv
      have hno_a_Y : ∀ a ∈ ({a2,a3} : Finset (Fin 20)),∀ y ∈ Y,¬ Q.Adj a y:=by
        intro a ha y hy hay
        have hyS4 : y ∈ S4:=(mem_sdiff.mp hy).1
        have hy_notX : y∉X:=(mem_sdiff.mp hy).2
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hy_notX (mem_union_left X3 (mem_union_right X1 (mem_filter.mpr ⟨hyS4,hay⟩)))
        · exact hy_notX (mem_union_right _ (mem_filter.mpr ⟨hyS4,hay⟩))
      have hno_a_X1 : ∀ a ∈ ({a2,a3} : Finset (Fin 20)),∀ x ∈ X1,¬ Q.Adj a x:=by
        intro a ha x hx hax
        have hxS4 : x ∈ S4:=(mem_filter.mp hx).1
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.disjoint_left.mp h12 hx (mem_filter.mpr ⟨hxS4,hax⟩)
        · exact Finset.disjoint_left.mp h13 hx (mem_filter.mpr ⟨hxS4,hax⟩)
      rcases hu with (hu1 | huA) | huI <;> rcases hv with (hv1 | hvA) | hvI
      · exact hQ _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hu1).2,(mem_filter.mp hv1).2,hadj⟩)
      · exact hno_a_X1 v (by simpa using hvA) u hu1 hadj.symm
      · exact hno_edge u hu1 v (hWY (hIY_sub hvI)) hadj
      · exact hno_a_X1 u (by simpa using huA) v hv1 hadj
      · rcases huA with huA | huA <;> rcases hvA with hvA | hvA <;> rw [huA,hvA] at hadj
        · exact Q.irrefl hadj
        · exact hA5_ind a2 ha2_A5 a3 ha3_A5 hadj
        · exact hA5_ind a3 ha3_A5 a2 ha2_A5 hadj
        · exact Q.irrefl hadj
      · exact hno_a_Y u (by simpa using huA) v (hWY (hIY_sub hvI)) hadj
      · exact hno_edge v hv1 u (hWY (hIY_sub huI)) hadj.symm
      · exact hno_a_Y v (by simpa using hvA) u (hWY (hIY_sub huI)) hadj.symm
      · exact (hIY_cl.isClique huI hvI huv).2 hadj
    · rw [card_union_of_disjoint hdisj_PIY,card_union_of_disjoint hdisj_X1A,hX1c,card_pair h23_ne,hIY_cl.card_eq]
  have hX2_must_hit_Y : 1 ≤ ∑ x ∈ X2,(Y.filter (Q.Adj x)).card:=by
    by_contra h0
    have hno_edge : ∀ x ∈ X2,∀ y ∈ Y,¬ Q.Adj x y:=by
      intro x hx y hy hxy
      have hpos : 0 < (Y.filter (Q.Adj x)).card:=card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩
      have hle:=single_le_sum (f:=fun z => (Y.filter (Q.Adj z)).card) (fun _ _ => Nat.zero_le _) hx
      omega
    let P:=X2∪({a1,a3} : Finset (Fin 20))
    have hdisj_X2A : Disjoint X2 ({a1,a3} : Finset (Fin 20)):=by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have h4 : Q.degree z=4:=(mem_filter.mp (mem_filter.mp hz1).1).2
      simp only [mem_insert,mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · have:=(mem_filter.mp ha1).2; omega
      · have:=(mem_filter.mp ha3).2; omega
    have hdisj_PIY : Disjoint P IY:=by
      rw [Finset.disjoint_left]; intro z hzP hzIY
      have hzY : z ∈ Y:=hWY (hIY_sub hzIY)
      rcases mem_union.mp hzP with hz2 | hzA
      · exact (mem_sdiff.mp hzY).2 (mem_union_left X3 (mem_union_right X1 hz2))
      · have h4 : Q.degree z=4:=(mem_filter.mp (mem_sdiff.mp hzY).1).2
        simp only [mem_insert,mem_singleton] at hzA
        rcases hzA with rfl | rfl
        · have:=(mem_filter.mp ha1).2; omega
        · have:=(mem_filter.mp ha3).2; omega
    apply hc (P∪IY)
    refine ⟨?_,?_⟩
    · intro u hu v hv huv
      refine ⟨huv,fun hadj => ?_⟩
      simp only [mem_coe,mem_union,P,mem_insert,mem_singleton] at hu hv
      have hno_a_Y : ∀ a ∈ ({a1,a3} : Finset (Fin 20)),∀ y ∈ Y,¬ Q.Adj a y:=by
        intro a ha y hy hay
        have hyS4 : y ∈ S4:=(mem_sdiff.mp hy).1
        have hy_notX : y∉X:=(mem_sdiff.mp hy).2
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hy_notX (mem_union_left X3 (mem_union_left X2 (mem_filter.mpr ⟨hyS4,hay⟩)))
        · exact hy_notX (mem_union_right _ (mem_filter.mpr ⟨hyS4,hay⟩))
      have hno_a_X2 : ∀ a ∈ ({a1,a3} : Finset (Fin 20)),∀ x ∈ X2,¬ Q.Adj a x:=by
        intro a ha x hx hax
        have hxS4 : x ∈ S4:=(mem_filter.mp hx).1
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.disjoint_left.mp h12 (mem_filter.mpr ⟨hxS4,hax⟩) hx
        · exact Finset.disjoint_left.mp h23 hx (mem_filter.mpr ⟨hxS4,hax⟩)
      rcases hu with (hu2 | huA) | huI <;> rcases hv with (hv2 | hvA) | hvI
      · exact hQ _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hu2).2,(mem_filter.mp hv2).2,hadj⟩)
      · exact hno_a_X2 v (by simpa using hvA) u hu2 hadj.symm
      · exact hno_edge u hu2 v (hWY (hIY_sub hvI)) hadj
      · exact hno_a_X2 u (by simpa using huA) v hv2 hadj
      · rcases huA with huA | huA <;> rcases hvA with hvA | hvA <;> rw [huA,hvA] at hadj
        · exact Q.irrefl hadj
        · exact hA5_ind a1 ha1_A5 a3 ha3_A5 hadj
        · exact hA5_ind a3 ha3_A5 a1 ha1_A5 hadj
        · exact Q.irrefl hadj
      · exact hno_a_Y u (by simpa using huA) v (hWY (hIY_sub hvI)) hadj
      · exact hno_edge v hv2 u (hWY (hIY_sub huI)) hadj.symm
      · exact hno_a_Y v (by simpa using hvA) u (hWY (hIY_sub huI)) hadj.symm
      · exact (hIY_cl.isClique huI hvI huv).2 hadj
    · rw [card_union_of_disjoint hdisj_PIY,card_union_of_disjoint hdisj_X2A,hX2c,card_pair h13_ne,hIY_cl.card_eq]
  have hedge_lb : ∀ (ai aj : Fin 20) (hai : ai ∈ A5) (haj : aj ∈ A5) (hne : ai≠aj),
      (S5.filter (Q.Adj ai)).card=3 →
      let Xi:=S4.filter (Q.Adj ai)
      let Xj:=S4.filter (Q.Adj aj)
      (Xj.card=2→3 ≤ ∑ x ∈ Xi,(Xj.filter (Q.Adj x)).card) ∧
      (Xj.card=3→2 ≤ ∑ x ∈ Xi,(Xj.filter (Q.Adj x)).card):=by
    intro ai aj hai haj hne hai3 Xi Xj
    have haiS5 : ai ∈ S5:=(mem_sdiff.mp hai).1
    have hajS5 : aj ∈ S5:=(mem_sdiff.mp haj).1
    have hai5 : Q.degree ai=5:=(mem_filter.mp haiS5).2
    let Bi:=Qᶜ.neighborFinset ai
    have hBic : Bi.card=14:=by have : Bi.card+Q.degree ai+1=20:=nonnbr_card_eq Q ai; omega
    have hBi40 : (∑ x ∈ Bi,(Bi.filter (Q.Adj x)).card)=40:=by
      have hvid:=nonnbr_edge_sum_eq Q hQ ai
      change (∑ x ∈ Bi,(Bi.filter (Q.Adj x)).card)+2*(∑ u ∈ Q.neighborFinset ai,Q.degree u) =
        ∑ x : Fin 20,Q.degree x at hvid
      have hN5 : (Q.neighborFinset ai).card=5:=by rw [Q.card_neighborFinset_eq_degree,hai5]
      have hNsum : ∑ u ∈ Q.neighborFinset ai,Q.degree u=23:=by
        have h1 : ∀ u ∈ Q.neighborFinset ai,Q.degree u=4+if Q.degree u=5 then 1 else 0:=by
          intro u _; rcases hall45 u with h | h <;> simp [h]
        have h2:=sum_congr (s₁:=Q.neighborFinset ai) (s₂:=Q.neighborFinset ai) rfl h1
        simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hN5] at h2
        have heq_f : (Q.neighborFinset ai).filter (fun u => Q.degree u=5)=S5.filter (Q.Adj ai):=by
          ext u; simp only [S5,mem_filter,Q.mem_neighborFinset,mem_univ,true_and]; exact and_comm
        rw [heq_f,hai3] at h2; omega
      omega
    have hNai_B5 : B5⊆Q.neighborFinset ai:=by
      have hsubB5 : S5.filter (Q.Adj ai)⊆B5:=by
        intro z hz; obtain ⟨hzS5,haiz⟩:=mem_filter.mp hz
        by_contra hz_notB; exact hA5_ind ai hai z (mem_sdiff.mpr ⟨hzS5,hz_notB⟩) haiz
      have heqB5 : S5.filter (Q.Adj ai)=B5:=eq_of_subset_of_card_le hsubB5 (by omega)
      intro b hb; rw [← heqB5] at hb; exact (Q.mem_neighborFinset ai b).mpr (mem_filter.mp hb).2
    have hBi_aj : Bi.filter (Q.Adj aj)=Xj:=by
      ext u
      simp only [Bi,Xj,mem_filter,Qᶜ.mem_neighborFinset,compl_adj]
      constructor
      · intro ⟨⟨_,hnai⟩,haju⟩
        refine ⟨?_,haju⟩
        by_contra hu_notS4
        have huS5 : u ∈ S5:=by
          rcases hall45 u with h | h
          · exact (hu_notS4 (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
          · exact mem_filter.mpr ⟨mem_univ _,h⟩
        have huB5 : u ∈ B5:=by
          by_contra hu_notB; exact hA5_ind aj haj u (mem_sdiff.mpr ⟨huS5,hu_notB⟩) haju
        exact hnai ((Q.mem_neighborFinset ai u).mp (hNai_B5 huB5))
      · intro ⟨huS4,haju⟩
        refine ⟨⟨?_,?_⟩,haju⟩
        · intro heq; subst heq; have:=(mem_filter.mp huS4).2; omega
        · intro haiu
          exact Finset.disjoint_left.mp (hdisj_Xi ai haiS5 aj hajS5 hne) (mem_filter.mpr ⟨huS4,haiu⟩) (mem_filter.mpr ⟨huS4,haju⟩)
    have hu_split : ∀ u ∈ Xj,(Bi.filter (Q.Adj u)).card+(Xi.filter (Q.Adj u)).card=4:=by
      intro u hu
      have huS4 : u ∈ S4:=(mem_filter.mp hu).1
      have hu4 : Q.degree u=4:=(mem_filter.mp huS4).2
      have hdisj : Disjoint (Bi.filter (Q.Adj u)) (Xi.filter (Q.Adj u)):=by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact ((Qᶜ.mem_neighborFinset ai z).mp (mem_filter.mp hz1).1).2 (mem_filter.mp (mem_filter.mp hz2).1).2
      have hun : Bi.filter (Q.Adj u)∪Xi.filter (Q.Adj u)=Q.neighborFinset u:=by
        ext z; simp only [Bi,Xi,mem_union,mem_filter,Q.mem_neighborFinset,Qᶜ.mem_neighborFinset,compl_adj]
        constructor
        · rintro (⟨_,huz⟩ | ⟨_,huz⟩) <;> exact huz
        · intro huz
          by_cases hzai : z=ai
          · rw [hzai] at huz
            exact (Finset.disjoint_left.mp (hdisj_Xi ai haiS5 aj hajS5 hne)
              (mem_filter.mpr ⟨huS4,huz.symm⟩) hu).elim
          · by_cases haiz : Q.Adj ai z
            · right
              refine ⟨⟨?_,haiz⟩,huz⟩
              by_contra hz_notS4
              have hzS5 : z ∈ S5:=by
                rcases hall45 z with h | h
                · exact (hz_notS4 (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
                · exact mem_filter.mpr ⟨mem_univ _,h⟩
              have hne_z : z≠aj:=fun h => hA5_ind ai hai aj haj (h ▸ haiz)
              have hsub2 : ({aj,z} : Finset (Fin 20))⊆S5.filter (Q.Adj u):=by
                intro t ht; simp only [mem_insert,mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact mem_filter.mpr ⟨hajS5,(mem_filter.mp hu).2.symm⟩
                · exact mem_filter.mpr ⟨hzS5,huz⟩
              have h2 : 2 ≤ (S5.filter (Q.Adj u)).card:=by
                have:=card_le_card hsub2; rw [card_pair hne_z.symm] at this; exact this
              have:=hS4_S5_le1 u huS4; omega
            · exact Or.inl ⟨⟨Ne.symm hzai,haiz⟩,huz⟩
      rw [← card_union_of_disjoint hdisj,hun,Q.card_neighborFinset_eq_degree,hu4]
    have haj_Bi : aj ∈ Bi:=(Qᶜ.mem_neighborFinset ai aj).mpr ⟨hne,hA5_ind ai hai aj haj⟩
    have hBeq : Fintype.card Bi=14:=by simpa [Fintype.card_coe] using hBic
    let e : Fin 14 ≃ Bi:=(Fintype.equivFinOfCardEq hBeq).symm
    let f : Fin 14 ↪ Fin 20:=⟨fun i => (e i).val,fun i j hij => e.injective (Subtype.ext hij)⟩
    let H : SimpleGraph (Fin 14):=Q.comap f
    have hHtf : H.CliqueFree 3:=CliqueFree.comap (SimpleGraph.Embedding.comap f Q).isContained hQ
    have hHno : Hᶜ.CliqueFree 6:=by
      intro s hs
      apply nonnbr_no_clique Q hc ai (s.map f)
      · intro x hx; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx; exact (e i).property
      · refine ⟨?_,(Finset.card_map _).trans hs.card_eq⟩
        intro x hx y hy hxy
        obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
        obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hy
        exact ⟨hxy,(hs.isClique hi hj (fun h => hxy (congrArg f h))).2⟩
    have hHdeg : ∀ i : Fin 14,H.degree i=(Bi.filter (Q.Adj (e i).val)).card:=by
      intro i; rw [← H.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter]
      refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨(e j).property,(mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro y hy; obtain ⟨hyB,hadj⟩:=mem_filter.mp hy
        refine ⟨e.symm ⟨y,hyB⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
        change Q.Adj (e i).val (e (e.symm ⟨y,hyB⟩)).val; simpa using hadj
    have hHsum : ∑ i : Fin 14,H.degree i=40:=by
      calc ∑ i : Fin 14,H.degree i
          = ∑ i : Fin 14,(Bi.filter (Q.Adj (e i).val)).card:=sum_congr rfl (fun i _ => hHdeg i)
        _=∑ x : Bi,(Bi.filter (Q.Adj x.val)).card:=Equiv.sum_comp e (fun x : Bi => (Bi.filter (Q.Adj x.val)).card)
        _=∑ x ∈ Bi,(Bi.filter (Q.Adj x)).card:=Finset.sum_coe_sort Bi (fun x => (Bi.filter (Q.Adj x)).card)
        _=40:=hBi40
    let j0 : Fin 14:=e.symm ⟨aj,haj_Bi⟩
    have hj0_val : (e j0).val=aj:=by simp [j0]
    have hj0_deg : H.degree j0=Xj.card:=by rw [hHdeg,hj0_val,hBi_aj]
    have hN_sum_eq : (∑ u ∈ H.neighborFinset j0,H.degree u)=∑ u ∈ Xj,(Bi.filter (Q.Adj u)).card:=by
      refine Finset.sum_bij (fun i _ => (e i).val) ?_ ?_ ?_ ?_
      · intro i hi; rw [← hBi_aj]; refine mem_filter.mpr ⟨(e i).property,?_⟩
        have hadj : Q.Adj (e j0).val (e i).val:=(H.mem_neighborFinset j0 i).mp hi
        rwa [hj0_val] at hadj
      · intro i₁ _ i₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro u hu; rw [← hBi_aj] at hu; obtain ⟨huB,haju⟩:=mem_filter.mp hu
        refine ⟨e.symm ⟨u,huB⟩,(H.mem_neighborFinset j0 _).mpr ?_,by simp⟩
        change Q.Adj (e j0).val (e (e.symm ⟨u,huB⟩)).val; simpa [hj0_val] using haju
      · intro i _; exact hHdeg i
    have hHdel:=nonnbr_edge_sum_eq H hHtf j0
    have hcross_eq : (∑ x ∈ Xi,(Xj.filter (Q.Adj x)).card)=∑ u ∈ Xj,(Xi.filter (Q.Adj u)).card:=by
      simp only [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp only [Q.adj_comm]
    have hsum4 : (∑ u ∈ Xj,(Bi.filter (Q.Adj u)).card)+(∑ u ∈ Xj,(Xi.filter (Q.Adj u)).card)=4*Xj.card:=by
      rw [← sum_add_distrib]
      calc ∑ u ∈ Xj,((Bi.filter (Q.Adj u)).card+(Xi.filter (Q.Adj u)).card)
          = ∑ _u ∈ Xj,4:=sum_congr rfl hu_split
        _=4*Xj.card:=by simp [mul_comm]
    constructor
    · intro hXc2
      have hBc11 : (Hᶜ.neighborFinset j0).card=11:=by have:=nonnbr_card_eq H j0; omega
      have hBge:=nonnbr_deg_sum_ge H hHtf hHno j0 hBc11 e35_11
      omega
    · intro hXc3
      have hBc10 : (Hᶜ.neighborFinset j0).card=10:=by have:=nonnbr_card_eq H j0; omega
      have hBge:=nonnbr_deg_sum_ge H hHtf hHno j0 hBc10 e35_10
      omega
  have he12_ge3 : 3 ≤ ∑ x ∈ X1,(X2.filter (Q.Adj x)).card :=
    (hedge_lb a1 a2 ha1_A5 ha2_A5 h12_ne ha1_3).1 hX2c
  have hX1_deg3 : (∑ x ∈ X1,(X2.filter (Q.Adj x)).card)+(∑ x ∈ X1,(X3.filter (Q.Adj x)).card) +
      (∑ x ∈ X1,(Y.filter (Q.Adj x)).card)=6:=by
    have hpt : ∀ x ∈ X1,(X2.filter (Q.Adj x)).card+(X3.filter (Q.Adj x)).card+(Y.filter (Q.Adj x)).card=3:=by
      intro x hx
      have hxS4 : x ∈ S4:=(mem_filter.mp hx).1
      have hx4 : Q.degree x=4:=(mem_filter.mp hxS4).2
      have ha1x : Q.Adj a1 x:=(mem_filter.mp hx).2
      have hX1_ind : ∀ u ∈ X1,¬ Q.Adj x u:=fun u hu hxu =>
        hQ _ (is3Clique_triple_iff.mpr ⟨ha1x,(mem_filter.mp hu).2,hxu⟩)
      have hdisj_23 : Disjoint (X2.filter (Q.Adj x)) (X3.filter (Q.Adj x)) :=
        Disjoint.mono (Finset.filter_subset ..) (Finset.filter_subset ..) h23
      have hdisj_23Y : Disjoint (X2.filter (Q.Adj x)∪X3.filter (Q.Adj x)) (Y.filter (Q.Adj x)):=by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hz_notX:=(mem_sdiff.mp (mem_filter.mp hz2).1).2
        rcases mem_union.mp hz1 with h2 | h3
        · exact hz_notX (mem_union_left X3 (mem_union_right X1 (mem_filter.mp h2).1))
        · exact hz_notX (mem_union_right _ (mem_filter.mp h3).1)
      have ha1_not : a1∉X2.filter (Q.Adj x)∪X3.filter (Q.Adj x)∪Y.filter (Q.Adj x):=by
        intro h
        have ha1_in_S4 : a1 ∈ S4:=by
          rcases mem_union.mp h with h23' | hY'
          · rcases mem_union.mp h23' with h2 | h3
            · exact (mem_filter.mp (mem_filter.mp h2).1).1
            · exact (mem_filter.mp (mem_filter.mp h3).1).1
          · exact (mem_sdiff.mp (mem_filter.mp hY').1).1
        have:=(mem_filter.mp ha1).2; have:=(mem_filter.mp ha1_in_S4).2; omega
      have hun : insert a1 (X2.filter (Q.Adj x)∪X3.filter (Q.Adj x)∪Y.filter (Q.Adj x))=Q.neighborFinset x:=by
        ext z; simp only [mem_insert,mem_union,mem_filter,Q.mem_neighborFinset]
        constructor
        · rintro (rfl | ((⟨_,h⟩ | ⟨_,h⟩) | ⟨_,h⟩))
          · exact ha1x.symm
          · exact h
          · exact h
          · exact h
        · intro hxz
          by_cases hza1 : z=a1
          · exact Or.inl hza1
          · right
            have hzS4 : z ∈ S4:=by
              by_contra hz_notS4
              have hzS5 : z ∈ S5:=by
                rcases hall45 z with h | h
                · exact (hz_notS4 (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
                · exact mem_filter.mpr ⟨mem_univ _,h⟩
              have hsub2 : ({a1,z} : Finset (Fin 20))⊆S5.filter (Q.Adj x):=by
                intro t ht; simp only [mem_insert,mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact mem_filter.mpr ⟨ha1,ha1x.symm⟩
                · exact mem_filter.mpr ⟨hzS5,hxz⟩
              have h2 : 2 ≤ (S5.filter (Q.Adj x)).card:=by
                have:=card_le_card hsub2; rw [card_pair (Ne.symm hza1)] at this; exact this
              have:=hS4_S5_le1 x hxS4; omega
            by_cases hzX : z ∈ X
            · simp only [X,mem_union] at hzX
              rcases hzX with (hz1 | hz2) | hz3
              · exact (hX1_ind z hz1 hxz).elim
              · exact Or.inl (Or.inl ⟨hz2,hxz⟩)
              · exact Or.inl (Or.inr ⟨hz3,hxz⟩)
            · exact Or.inr ⟨mem_sdiff.mpr ⟨hzS4,hzX⟩,hxz⟩
      have hc:=congrArg Finset.card hun
      rw [card_insert_of_notMem ha1_not,card_union_of_disjoint hdisj_23Y,
          card_union_of_disjoint hdisj_23,Q.card_neighborFinset_eq_degree,hx4] at hc
      omega
    rw [← sum_add_distrib,← sum_add_distrib]
    calc ∑ x ∈ X1,((X2.filter (Q.Adj x)).card+(X3.filter (Q.Adj x)).card+(Y.filter (Q.Adj x)).card)
        = ∑ _x ∈ X1,3:=sum_congr rfl hpt
      _=6:=by simp [hX1c]
  have hX3_cases : X3.card=2∨X3.card=3:=by omega
  rcases hX3_cases with hX3_2 | hX3_3
  · -- Subcase (1a): K_{3,3} -> e(X1,X3) >= 3,contradicting e(X1,X2)+e(X1,X3)+e(X1,Y)=6!
    have he13_ge3 : 3 ≤ ∑ x ∈ X1,(X3.filter (Q.Adj x)).card :=
      (hedge_lb a1 a3 ha1_A5 ha3_A5 h13_ne ha1_3).1 hX3_2
    omega
  · -- Subcase (1b): K_{3,3} - e -> e(X1,X3) >= 2,e(X2,X3) >= 2,so e12=3,e13=2,e23=2!
    have he13_ge2 : 2 ≤ ∑ x ∈ X1,(X3.filter (Q.Adj x)).card :=
      (hedge_lb a1 a3 ha1_A5 ha3_A5 h13_ne ha1_3).2 hX3_3
    have he23_ge2 : 2 ≤ ∑ x ∈ X2,(X3.filter (Q.Adj x)).card :=
      (hedge_lb a2 a3 ha2_A5 ha3_A5 h23_ne ha2_3).2 hX3_3
    have hX2_deg3 : (∑ x ∈ X2,(X1.filter (Q.Adj x)).card)+(∑ x ∈ X2,(X3.filter (Q.Adj x)).card) +
        (∑ x ∈ X2,(Y.filter (Q.Adj x)).card)=6:=by
      have hpt : ∀ x ∈ X2,(X1.filter (Q.Adj x)).card+(X3.filter (Q.Adj x)).card+(Y.filter (Q.Adj x)).card=3:=by
        intro x hx
        have hxS4 : x ∈ S4:=(mem_filter.mp hx).1
        have hx4 : Q.degree x=4:=(mem_filter.mp hxS4).2
        have ha2x : Q.Adj a2 x:=(mem_filter.mp hx).2
        have hX2_ind : ∀ u ∈ X2,¬ Q.Adj x u:=fun u hu hxu =>
          hQ _ (is3Clique_triple_iff.mpr ⟨ha2x,(mem_filter.mp hu).2,hxu⟩)
        have hdisj_13 : Disjoint (X1.filter (Q.Adj x)) (X3.filter (Q.Adj x)) :=
          Disjoint.mono (Finset.filter_subset ..) (Finset.filter_subset ..) h13
        have hdisj_13Y : Disjoint (X1.filter (Q.Adj x)∪X3.filter (Q.Adj x)) (Y.filter (Q.Adj x)):=by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          have hz_notX:=(mem_sdiff.mp (mem_filter.mp hz2).1).2
          rcases mem_union.mp hz1 with h1 | h3
          · exact hz_notX (mem_union_left X3 (mem_union_left X2 (mem_filter.mp h1).1))
          · exact hz_notX (mem_union_right _ (mem_filter.mp h3).1)
        have ha2_not : a2∉X1.filter (Q.Adj x)∪X3.filter (Q.Adj x)∪Y.filter (Q.Adj x):=by
          intro h
          have ha2_in_S4 : a2 ∈ S4:=by
            rcases mem_union.mp h with h13' | hY'
            · rcases mem_union.mp h13' with h1 | h3
              · exact (mem_filter.mp (mem_filter.mp h1).1).1
              · exact (mem_filter.mp (mem_filter.mp h3).1).1
            · exact (mem_sdiff.mp (mem_filter.mp hY').1).1
          have:=(mem_filter.mp ha2).2; have:=(mem_filter.mp ha2_in_S4).2; omega
        have hun : insert a2 (X1.filter (Q.Adj x)∪X3.filter (Q.Adj x)∪Y.filter (Q.Adj x))=Q.neighborFinset x:=by
          ext z; simp only [mem_insert,mem_union,mem_filter,Q.mem_neighborFinset]
          constructor
          · rintro (rfl | ((⟨_,h⟩ | ⟨_,h⟩) | ⟨_,h⟩))
            · exact ha2x.symm
            · exact h
            · exact h
            · exact h
          · intro hxz
            by_cases hza2 : z=a2
            · exact Or.inl hza2
            · right
              have hzS4 : z ∈ S4:=by
                by_contra hz_notS4
                have hzS5 : z ∈ S5:=by
                  rcases hall45 z with h | h
                  · exact (hz_notS4 (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
                  · exact mem_filter.mpr ⟨mem_univ _,h⟩
                have hsub2 : ({a2,z} : Finset (Fin 20))⊆S5.filter (Q.Adj x):=by
                  intro t ht; simp only [mem_insert,mem_singleton] at ht
                  rcases ht with rfl | rfl
                  · exact mem_filter.mpr ⟨ha2,ha2x.symm⟩
                  · exact mem_filter.mpr ⟨hzS5,hxz⟩
                have h2 : 2 ≤ (S5.filter (Q.Adj x)).card:=by
                  have:=card_le_card hsub2; rw [card_pair (Ne.symm hza2)] at this; exact this
                have:=hS4_S5_le1 x hxS4; omega
              by_cases hzX : z ∈ X
              · simp only [X,mem_union] at hzX
                rcases hzX with (hz1 | hz2) | hz3
                · exact Or.inl (Or.inl ⟨hz1,hxz⟩)
                · exact (hX2_ind z hz2 hxz).elim
                · exact Or.inl (Or.inr ⟨hz3,hxz⟩)
              · exact Or.inr ⟨mem_sdiff.mpr ⟨hzS4,hzX⟩,hxz⟩
        have hc:=congrArg Finset.card hun
        rw [card_insert_of_notMem ha2_not,card_union_of_disjoint hdisj_13Y,
            card_union_of_disjoint hdisj_13,Q.card_neighborFinset_eq_degree,hx4] at hc
        omega
      rw [← sum_add_distrib,← sum_add_distrib]
      calc ∑ x ∈ X2,((X1.filter (Q.Adj x)).card+(X3.filter (Q.Adj x)).card+(Y.filter (Q.Adj x)).card)
          = ∑ _x ∈ X2,3:=sum_congr rfl hpt
        _=6:=by simp [hX2c]
    have h12_symm : (∑ x ∈ X1,(X2.filter (Q.Adj x)).card)=∑ x ∈ X2,(X1.filter (Q.Adj x)).card:=by
      simp only [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [Q.adj_comm]
    have he12_eq3 : (∑ x ∈ X1,(X2.filter (Q.Adj x)).card)=3:=by omega
    have he13_eq2 : (∑ x ∈ X1,(X3.filter (Q.Adj x)).card)=2:=by omega
    have he23_eq2 : (∑ x ∈ X2,(X3.filter (Q.Adj x)).card)=2:=by omega
    have hi1 : ∀ a ∈ X1,∀ b ∈ X1,¬ Q.Adj a b:=fun a ha b hb hab =>
      hQ _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,hab⟩)
    have hi2 : ∀ a ∈ X2,∀ b ∈ X2,¬ Q.Adj a b:=fun a ha b hb hab =>
      hQ _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,hab⟩)
    have hi3 : ∀ a ∈ X3,∀ b ∈ X3,¬ Q.Adj a b:=fun a ha b hb hab =>
      hQ _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,hab⟩)
    obtain ⟨IX,hIX_sub,hIX_cl⟩ :=
      tripartite_7_has_indep4 Q hQ X1 X2 X3 h12 h13 h23 hX1c hX2c hX3_3 hi1 hi2 hi3 he12_eq3 he13_eq2 he23_eq2
    have hdisj_B5IX : Disjoint B5 IX:=by
      rw [Finset.disjoint_left]; intro z hzB hzI
      have h5 : Q.degree z=5:=(mem_filter.mp (hB5_sub hzB)).2
      have h4 : Q.degree z=4:=(mem_filter.mp (hXsub (hIX_sub hzI))).2
      omega
    have hno_B5_X : ∀ b ∈ B5,∀ x ∈ X,¬ Q.Adj b x:=by
      intro b hb x hx hbx
      have hbS5 : b ∈ S5:=hB5_sub hb
      have hxS4 : x ∈ S4:=hXsub hx
      have hne_ba : ∀ a ∈ A5,b≠a:=fun a ha heq => (mem_sdiff.mp ha).2 (heq ▸ hb)
      simp only [X,mem_union] at hx
      rcases hx with (hx1 | hx2) | hx3
      · have hsub2 : ({a1,b} : Finset (Fin 20))⊆S5.filter (Q.Adj x):=by
          intro t ht; simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨ha1,(mem_filter.mp hx1).2.symm⟩
          · exact mem_filter.mpr ⟨hbS5,hbx.symm⟩
        have h2 : 2 ≤ (S5.filter (Q.Adj x)).card:=by
          have:=card_le_card hsub2; rw [card_pair (hne_ba a1 ha1_A5).symm] at this; exact this
        have:=hS4_S5_le1 x hxS4; omega
      · have hsub2 : ({a2,b} : Finset (Fin 20))⊆S5.filter (Q.Adj x):=by
          intro t ht; simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨ha2,(mem_filter.mp hx2).2.symm⟩
          · exact mem_filter.mpr ⟨hbS5,hbx.symm⟩
        have h2 : 2 ≤ (S5.filter (Q.Adj x)).card:=by
          have:=card_le_card hsub2; rw [card_pair (hne_ba a2 ha2_A5).symm] at this; exact this
        have:=hS4_S5_le1 x hxS4; omega
      · have hsub2 : ({a3,b} : Finset (Fin 20))⊆S5.filter (Q.Adj x):=by
          intro t ht; simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨ha3,(mem_filter.mp hx3).2.symm⟩
          · exact mem_filter.mpr ⟨hbS5,hbx.symm⟩
        have h2 : 2 ≤ (S5.filter (Q.Adj x)).card:=by
          have:=card_le_card hsub2; rw [card_pair (hne_ba a3 ha3_A5).symm] at this; exact this
        have:=hS4_S5_le1 x hxS4; omega
    apply hc (B5∪IX)
    refine ⟨?_,?_⟩
    · intro u hu v hv huv
      refine ⟨huv,fun hadj => ?_⟩
      simp only [mem_coe,mem_union] at hu hv
      rcases hu with huB | huI <;> rcases hv with hvB | hvI
      · exact hB5_ind u huB v hvB hadj
      · exact hno_B5_X u huB v (hIX_sub hvI) hadj
      · exact hno_B5_X v hvB u (hIX_sub huI) hadj.symm
      · exact (hIX_cl.isClique huI hvI huv).2 hadj
    · rw [card_union_of_disjoint hdisj_B5IX,hB5c,hIX_cl.card_eq]
end OMA.RamseyEdges
end ElementaryEdges

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  apply OMA.RamseyEdges.e37_20_of_hyp
  · intro H htf hcf
    have h := OMA.RamseyFinite.sixteen_edges_ge_32 H Finset.univ (by simp) htf (by
      intro S _ hI
      by_contra! hle
      exact (hcf.mono hle) S ⟨hI, rfl⟩) (OMA.RamseyEdges.smallFive_le H htf)
    convert h using 2 with x
    rw [← H.neighborFinset_eq_filter, H.card_neighborFinset_eq_degree]
  · intro G htf hcf v hv3 hBle66 hBsum
    exact OMA.RamseyFinite.sixteen_no_three_ext G htf hcf v hv3 hBle66 hBsum (OMA.RamseyEdges.smallFive_le G htf)
  · intro G htf hcf v hv4 hNsum hB50
    obtain ⟨hall34, hr_ex⟩ := OMA.RamseyEdges.fifteen_25_structure_sub G htf hcf v hv4 hB50
    exact OMA.RamseyFinite.fifteen_25_no_four_ext G htf hcf v hv4 hNsum hB50 hall34 hr_ex
